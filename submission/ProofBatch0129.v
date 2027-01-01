From Candidate Require Import ProofBatch0085 ProofBatch0103 ProofBatch0023 ProofBatch0014 ProofBatch0067 ProofBatch0058 ProofBatch0000 ProofBatch0024 ProofBatch0125 ProofBatch0040 ProofBatch0047 ProofBatch0011 ProofBatch0128 ProofBatch0095 ProofBatch0051 ProofBatch0057 ProofBatch0069 ProofBatch0070 ProofBatch0114 ProofBatch0068 ProofBatch0002 ProofBatch0022 ProofBatch0115 ProofBatch0120 ProofBatch0079 ProofBatch0105 ProofBatch0072 ProofBatch0093 ProofBatch0074 ProofBatch0112 ProofBatch0078 ProofBatch0054 ProofBatch0073 ProofBatch0063 ProofBatch0077 ProofBatch0090 ProofBatch0071 ProofBatch0089 ProofBatch0080 ProofBatch0097 ProofBatch0006 ProofBatch0035 ProofBatch0046 ProofBatch0076 ProofBatch0019 ProofBatch0007 ProofBatch0055 ProofBatch0020 ProofBatch0034 ProofBatch0001 ProofBatch0005 ProofBatch0039 ProofBatch0012 ProofBatch0013 ProofBatch0044 ProofBatch0053 ProofBatch0003 ProofBatch0021 ProofBatch0056 ProofBatch0036 ProofBatch0049 ProofBatch0038 ProofBatch0026 ProofBatch0032 ProofBatch0045 ProofBatch0042 ProofBatch0041 ProofBatch0061 ProofBatch0037 ProofBatch0062 ProofBatch0029 ProofBatch0059 ProofBatch0010 ProofBatch0028 ProofBatch0104 ProofBatch0025 ProofBatch0126 ProofBatch0127 ProofBatch0065 ProofBatch0075 ProofBatch0052 ProofBatch0113 ProofBatch0004 ProofBatch0124 ProofBatch0122 ProofBatch0092 ProofBatch0018 ProofBatch0111 ProofBatch0123 ProofBatch0081 ProofBatch0091 ProofBatch0086 ProofBatch0066 ProofBatch0121 ProofBatch0094 ProofBatch0096 ProofBatch0106 ProofBatch0060 ProofBatch0083 ProofBatch0101 ProofBatch0100 ProofBatch0084 ProofBatch0107 ProofBatch0099 ProofBatch0008 ProofBatch0098 ProofBatch0009 ProofBatch0088 ProofBatch0082 ProofBatch0118 ProofBatch0087 ProofBatch0043 ProofBatch0064 ProofBatch0030 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0108 ProofBatch0102 ProofBatch0110.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith Relations List.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module QcY3.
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
Import extra.
Import HostMemory.
Import Qhr QcD QbnB Qbmi Qag FrameIterationWork Qa3 Qcj Qbp QaP QQ Qac Qn9 QN Qat.
Import QcXD Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QqH.
  Theorem YibP(head:S)lower tx packet old:mapped head ->w2n tx<=w2n packet -> (exists ws,YbY head tx ws old) -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->exists ws item,Yay x ws item) ->YiZ9 head lower packet ->forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->forall ws item,Yay x ws item ->Yo7 tx old item.
Proof.
intros M C(w0&First)Ready Grow x Pr.
induction Pr as[|a b P IH On Step];intros Again Lt.
- intros w next(hp&_&_&_&_&New).
rewrite(YibM head tx hp w0 w old next First New).
intros p k _ _ _ Clear;exact Clear.
- pose proof(evaluate_clock _ _ _ _ Step)as Time;change(clock b<=clock a-1)in Time.
specialize(IH On ltac:(lia)).
destruct(Ready a P On ltac:(lia))as(ws&item&Cache).
intros w next New.
pose proof Cache as(hp&Ptr&_&_&_&K&_).
pose proof New as(_&_&_&_&_&Kw&_).
pose proof(path_mapped _ _ _ _ M(Yck head a P))as Ma.
pose proof(Yao _ _(proj1 ws_pointer_after_init) (YR,dec_clock a) (proj1 Ma)eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as<-.
destruct(classic(YgwF a b ws(Yo item)))as[Change|Same].
+destruct(Grow a b P On Step Again Lt hp ws item next Ptr Cache New Change)as(Fit&Carry).
intros p k L W Bound Clear.
exact(Carry p k L W ltac:(lia)(IH ws item Cache p k L W Bound Clear)).
+pose proof(descriptor_same a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache).
Qed.
End QcY3.
Module QYX.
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
Import QdO QcD QeB QlO QcF Qlp Qe9 QkD QN Qau Qat Qae QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QmH.
Definition YibQ(s:S)ceiling(owns:word 64->N->Prop)b len:=owns b len/\w2n b+len<=ceiling/\ forall ws item,Yay s ws item ->forall c k,YV item c k ->YU b len c k.
Lemma YibR s ceiling owns:Yga(YibQ s ceiling owns)s.
Proof. intros ws item L b len(_&_&Clear);exact(Clear ws item L). Qed.
  Theorem YibS s dir lo ceiling owns:YfH dir lo ceiling owns s ->YMW s dir ->YfH dir lo ceiling(YibQ s ceiling owns)s.
Proof.
intros(h&ps&rs&zs&ix&Ptr& (m&Old&Limit&Id&Live) &Span) (hp&parts&records&zones&index&Dir&Name&Ready&Clear).
pose proof(proj1 Dir)as H.
assert(U:forall u,Yn s u ->u=hp)by(intros u Hu;unfold Yn in Hu,H;rewrite H in Hu;now injection Hu).
pose proof(U h Ptr)as ->;pose proof(U m(proj1 Old))as ->;assert(ix=index).
{ refine(Yba s hp hp ix index(YaQ _ _ _ Live) (YaQ _ _ _ Ready)_);rewrite Name in Id;now injection Id. }
subst ix.
set(common:=fun v=>rs v/\records v).
pose proof(YhaF s hp dir ps rs zs parts records zones Old Dir)as Both.
assert(Back:forall b len,YeW s hp dir ps common zs b len ->YeW s hp dir ps rs zs b len/\YeW s hp dir parts records zones b len).
{ intros b len Piece;split.
- destruct Piece as[J|[([L _] &N)|(v&k& [L _] &Slot&N)]].
+now left.
+right;left;auto.
+right;right;exists v,k;auto.
- apply(YxF s s hp hp dir parts ps records zones Dir(fun _ _ _ _ _=>eq_refl)).
destruct Piece as[J|[([_ L] &N)|(v&k& [_ L] &Slot&N)]].
+now left.
+right;left;auto.
+right;right;exists v,k;auto. }
assert(Seen:Yr9 s dir ceiling ps common zs index).
{ exists hp;split;[exact Both|split;[split;[|exact(proj2 Limit)]|auto]].
intros b len Q;exact(proj1 Limit b len(proj1(Back b len Q))). }
exists hp,ps,common,zs,index;refine(conj H(conj Seen _)).
intros b len Q.
assert(Prev:YeW s hp dir ps rs zs b len \/YV index b len).
{ destruct Q as[D|D];[left;exact(proj1(Back b len D))|now right]. }
destruct(Span b len Prev)as(Own&Lo&End).
split;[|auto];split;[exact Own|split;[exact End|]].
intros ws item L;apply(Clear ws item L b len).
destruct Q as[D|D];[left;exact(proj2(Back b len D))|now right].
Qed.
End QYX.
Module QcY4.
Import QmH.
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
Import QdO QcD Qb5 QeB QlO Qlp Qe9 QkD QN Qau Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYX Qe5 QoW QQ.
  Lemma YibT(s t:S)dir hp top parts records zones index ws item:YMW s dir ->Yay s ws item ->Yay t ws item ->YcW s hp dir parts records zones ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) ->YaB s hp index ->mapped s ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall b len,YeW s hp dir parts records zones b len \/YV index b len ->forall a,YD b len a ->memory t a=memory s a) ->YMW t dir.
Proof.
intros Seed Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep.
pose proof(proj1 Dir)as H.
pose proof(YeDm _ _ _ _ _ _ _ Dir(N.le_refl _))as Limit.
assert(Fz:Yr9 s dir(w2n hp)parts records zones index).
{ exists hp;auto. }
assert(Any:YfH dir 0(w2n hp) (fun _ _=>True)s).
{ exists hp,parts,records,zones,index;refine(conj H(conj Fz _)).
intros b len P;split;[exact Logic.I|split;[lia|]].
destruct P as[D|D];[exact(proj1 Limit b len D)|exact(proj2 Limit index Name Ready b len D)]. }
pose proof(YibS s dir _ _ _ Any Seed)as Sel.
destruct(covered_step dir _ _ _ s t hp top parts records zones index Sel Fz M H Ptr Grow Dom Byte A I Keep)as(h&ps&rs&zs&ix&P& (m&D&L&N&R) &Span).
pose proof(proj1 D)as Q;unfold Yn in P,Q;rewrite P in Q;injection Q as<-.
exists h,ps,rs,zs,ix;refine(conj D(conj N(conj R _))).
intros w q Live b len Piece.
destruct(live_cache_unique t ws item w q After Live)as(-> & ->).
exact(YibR s(w2n hp) (fun _ _=>True)ws item Before b len(proj1(Span b len Piece))).
Qed.
End QcY4.
Module Q7R.
Import QpH Qab QmH.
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
Import QdO QcD Qb5 QeB QlO Qlp QN Qau Qat Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QYX QQ.
Import QcY4 QJK.
Lemma YibU(s t:S)dir hp top parts records zones index ws item:YkY s dir ->Yay s ws item ->Yay t ws item ->YcW s hp dir parts records zones ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo index)) ->YaB s hp index ->mapped s ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall b len,YeW s hp dir parts records zones b len \/YV index b len ->forall a,YD b len a ->memory t a=memory s a) ->YkY t dir.
Proof.
intros(Layout&Zones)Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep;split.
- exact(YibT s t dir hp top parts records zones index ws item Layout Before After Dir Name Ready M Ptr Grow Dom Byte A I Keep).
- exact(Yhba s t dir hp top parts records zones ws item Zones Before After Dir M Dom Byte Ptr Grow A(fun p len J=>Keep p len(or_introl J))).
Qed.
End Q7R.
Module QBj.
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
Import panLang.
Import QcD Qb5 Qev Ql7 Qag QeB FrameIterationWork Qa3 Qcj QaP QQ Qb7 Qac QpH Q7R Qe9 QlT Qla QkD QmO Qtx QGq QgQ Qau Qat QDx Qae.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YibV(s:S)dir area tx:Ydp s dir(Yc0 area tx) ->YSX s dir tx(dimword 64).
Proof.
intros(h&ps&rs&zs&D&_&_&Lists).
exists h,ps,rs,(YI5 zs(fun _ _=>Yc0 area tx)).
split;[exact(YhcA s h dir ps rs zs _ D Lists)|].
intros ad j b n Known[_(p&len& (Bound&_) &Lo&Hi)].
left;lia.
Qed.
Theorem YibW(Live:S->Prop)head dir(tx:word 64)high lo owns:mapped head ->YfH dir lo(w2n tx)owns head ->YSX head dir tx(dimword 64) ->YiZS Live head dir(w2n tx)high lo owns ->forall x,live_history Live head x ->Yam Yap x=true ->high+1<clock x ->YSX x dir tx(dimword 64).
Proof.
intros M Cover Seed Writes x Past;induction Past as[|a b P IH Prefix On Run La Lb];intros Again Time.
- destruct Seed as(h&ps&rs&zs&Dir&Gap).
exists h,ps,rs,zs;split;[exact(YuX head(Ydf head)h dir ps rs zs eq_refl Dir)|exact Gap].
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock b<=clock a-1)in Le.
pose proof(YAO Live head dir(w2n tx)high lo owns M Cover Writes a P On ltac:(lia))as Reads.
destruct(Writes a b Prefix P On Run Again ltac:(lia)La(Lb Again)Reads)as(hp&parts&records&zones&index&H&Cap& (h&Dir&_) &Keep).
pose proof(proj1 Dir)as Ptr;unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(path_mapped _ _ _ _ M(Yck head a Prefix))as Ma.
destruct(YiZR a b hp(proj1 Ma)H Cap On Run)as(top&Pt&Grow&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(YhbU a b dir tx(dimword 64)hp top parts records zones(IH On ltac:(lia))Dir Ma D B Pt Grow _(fun p len J=>Keep p len(or_introl J))).
refine(Yao(strlit "bal_accounts")Yht _(YR,dec_clock a)(proj1 Ma)_ _ _ Run);vm_compute;reflexivity.
Qed.
Definition YnV(s:S)dir(tx:word 64) :=YAP s dir(w2n tx) /\YSX s dir tx(dimword 64).
Lemma YibX(s t:S)dir hp top parts records zones index ws item(tx:word 64):YSX s dir tx(dimword 64) ->Yr9 s dir(w2n tx)parts records zones index ->YkY s dir ->Yay s ws item ->Yay t ws item ->mapped s ->Yn s hp ->Yn t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) -> (forall b len,YeW s hp dir parts records zones b len \/YV index b len ->forall a,YD b len a ->memory t a=memory s a) ->YkY t dir/\YnV t dir tx.
Proof.
intros Gap Frozen Layout Old New M H Pt Grow Dom Byte A I Keep.
pose proof Frozen as(h&Dir&_&Name&Ready).
pose proof(proj1 Dir)as Ph;unfold Yn in Ph;rewrite H in Ph;injection Ph as<-.
split;[exact(YibU s t dir hp top parts records zones index ws item Layout Old New Dir Name Ready M Pt Grow Dom Byte A I Keep)|].
split.
- exact(YhaI t dir(w2n tx)parts records zones index(YPL s t dir(w2n tx)parts records zones index hp top Frozen M H Pt Grow Dom Byte A I Keep)).
- exact(YhbU s t dir tx(dimword 64)hp top parts records zones Gap Dir M Dom Byte Pt Grow A(fun p len J=>Keep p len(or_introl J))).
Qed.
End QBj.
Module QVl.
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
Import QdO QeX QoW QeB QCf QLD QcSk QGq QsY Qb8N QN Qau.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YibY(s:state 64 HostMemory.HostMemory)hp dir parts records zones(fence:word 64):YcW s hp dir parts records zones ->Y9y s hp dir parts records zones(w2n fence) ->YSX s dir fence(dimword 64) ->let rs:=Yud s hp dir in let zs:=YhbR zones fence(dimword 64)in YcW s hp dir parts rs zs/\ Y9y s hp dir parts rs zs(w2n fence) /\ (forall ad k p len,rs ad ->zs ad k p len ->w2n p+len<=w2n fence) /\ forall c k,YcP parts records zones c k ->YcP parts rs zs c k.
Proof.
intros D(Read&Ix)Gap rs zs.
pose proof(YhbV s dir fence(dimword 64)Gap hp(proj1 D))as Buff.
assert(Low:forall c k,YeW s hp dir parts rs zones c k ->w2n c+k<=w2n fence).
{ intros c k J;exact(Read c k(YHR _ _ _ _ _ _ _ _ _ _ D J)). }
destruct(YNb _ _ _ _ _ _ D)as(H&Name&Base&Bounds&Index&Lists).
split.
- refine(conj H(conj Name(conj Base(conj Bounds(conj Index _))))).
destruct Lists as[At Rc Cov Sep Pair Fit];constructor.
*intros ad A k;destruct(At ad A k)as(l&data&n&cap&Slot&W&Used&Cap&Width&Order&Next&Span&Hd&Buf).
exists l,data,n,cap;do 8(split;[assumption|]);split.
-- exists l,24;split;[split;[exact Hd|left;apply Low;right;right;exists ad,k;auto]|lia].
-- exists data,(cap*YtM k);split;[split;[exact Buf|exact(Buff ad k l data n cap A Slot W Span)]|lia].
*intros ad A;destruct(Rc ad A)as(c&n&J&B);exists c,n;auto.
*intros ad k c n A((b&m&J&L&U) &_).
destruct(Cov ad k b m A J)as(q&r&Old&Q&R);exists q,r;split;[exact Old|lia].
*intros ad peer k c n A B((b&m&J&L&U) &_).
specialize(Sep ad peer k b m A B J);unfold YU in*;lia.
*intros ad peer k j A B Diff c n q r((b&m&J&L&U) &_) ((v&t&V&X&Y) &_).
specialize(Pair ad peer k j A B Diff b m v t J V);unfold YU in*;lia.
*intros ad k c n A((b&m&J&L&U) &_);specialize(Fit ad k b m A J);lia.
- split;[exact(conj Low Ix)|split].
+intros ad k p len A(_&Clear);unfold YU in Clear;pose proof(w2n_lt p);lia.
+intros c n(Cover&Ad&Zone);split;[exact Cover|split].
*intros ad A;exact(Ad ad(A _ _ _ D)).
*intros ad k q r A((v&t&V&X&Y) &_).
specialize(Zone ad k v t(A _ _ _ D)V);unfold YU in*;lia.
Qed.
Theorem YibZ(s:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor(fence:word 64)packet bytes:YiO0 s bs pl rows n bo arr tx log buf cell dir floor packet bytes(w2n fence) ->YSX s dir fence(dimword 64) ->bounded_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes.
Proof.
intros(hp&parts&records&zones&old&fresh&index&H&D&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (_&Reads) &IX)Gap.
destruct(YibY s hp dir parts records zones fence D Reads Gap)as(New&Limit&Small&Ret).
exists hp,parts,(Yud s hp dir),(YhbR zones fence(dimword 64)),old,fresh,index.
do 18(split;[shelve|]). Unshelve. all:try assumption.
- intros r I c l S;exact(Ret c l(Sep r I c l S)).
- intros c l S;exact(Ret c l(Safe c l S)).
- destruct Floor as(L&A&Z);split;[exact L|split].
+intros ad I;exact(A ad(I _ _ _ D)).
+intros ad j c l I((q&n0&Q&Lo&Hi) &_).
exact(N.le_trans _ _ _(Z ad j q n0(I _ _ _ D)Q)Lo).
- destruct Regions as(C&A&E&F&I).
exact(conj(Ret _ _ C)(conj(Ret _ _ A)(conj(Ret _ _ E)(conj(Ret _ _ F)(Ret _ _ I))))).
- exact(conj Limit Small).
Qed.
End QVl.
Module QcY5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QBj QGq QVl Qe9 Qk3 Qc5t Qbq3 QnJ QB0 Qc5f Qr3 Qab QaR Ql7 Qtx Qas QaD Qau.
Import HostMemory.
Import Qb3 Qae.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yiba(s t:S)dir tx:Yj t=Yj s ->YnV s dir tx ->YnV t dir tx.
Proof.
intros E(L&h&ps&rs&zs&D&Gap).
split;[exact(Yti s t dir _ E L)|].
exists h,ps,rs,zs;split;[exact(YuX s t h dir ps rs zs E D)|exact Gap].
Qed.
  Theorem Yibb(s:S)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first hp sources:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in YnC s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YnV s dir tx ->Y7 s bs tx msg fence first(fun b len=>owns b len \/Yc9 sources b len) -> (forall p k,Yc9 sources p k ->w2n fence<=w2n p) ->Yn s hp ->w2n msg+176<=w2n packet ->YbF s msg ->Yjo s s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp-w2n fence) (Yc9 sources).
Proof.
intros owns bytes Packet(Reads&h&ps&rs&zs&D&End)Tables Above Ptr Room(A&K).
pose proof Tables as(_&_&_&_&_&_&_&_&Tx&Fm&_).
pose proof(YhaH s bs pl rows n bo arr tx log buf cell dir floor packet bytes(w2n tx) (w2n fence)Packet Reads ltac:(lia))as Together.
assert(Gap:YSX s dir fence(dimword 64)).
{ exists h,ps,rs,zs;split;[exact D|].
intros ad j b len R Z;specialize(End ad j b len R Z);pose proof(w2n_lt b);unfold YU in*;lia. }
split.
- exact(YhUj s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp(YhUI s bs tx msg fence first owns _ Tables) (or_intror(conj eq_refl eq_refl))ltac:(lia)Ptr(YibZ s bs pl rows n bo arr tx log buf cell dir floor fence packet bytes Together Gap)A K).
- split;[exact Tables|split;[intros b k a J C;reflexivity|]].
refine(Yh2l s bs pl rows n bo arr tx log buf cell dir floor(w2n fence)sources _ Above).
destruct Together as(top&parts&records&zones&old&fresh&index&H&Dir&B&T&Group&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&Safe&Floor&Bound&Regions& (_&Limit) &_).
exists top,parts,records,zones,old,fresh,index;do 17(split;[assumption|]);exact Limit.
Qed.
End QcY5.
Module QBs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaD Qas Qb3 Qve Qk3 QeR QnJ QB0 Qbq9 QMz Qab QBj QcY5 QaR Qat Qr3 QLj Qae Qc5w QH0.
Open Scope N_scope.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Ylu(t before:S)bs pl rows n bo arr tx log buf msg fence first packet stop:=Y7 t bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) /\ memaddrs before=memaddrs t/\be before=be t/\ (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory t a) /\ (forall k,List.In k Ysi ->FLOOKUP(globals before)k=FLOOKUP(globals t)k).
Theorem Yibc(tailfin before b:S)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp old fresh warm hp0 sources:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let bytes:=w2n stop-w2n packet in Ylu tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop ->Yhe tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ->Yhf tailfin hp0 sources(Yc9 sources) ->Yn tailfin hp0 -> (forall r,List.In r sources ->Yaw r=32 ->Yau(YIv(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))r) -> (forall r,List.In r sources ->Yaw r=32 ->w2n packet+96<=w2n(Yo r)) ->96<=bytes ->w2n msg+176<=w2n packet ->YnC b bs pl rows n bo arr tx log buf cell dir floor packet bytes ->YnV before dir tx ->YbF b msg ->Yj b=Yj before -> (forall p k,Yc9 sources p k ->w2n packet+96<=w2n p/\ w2n p+k<=w2n fence+(w2n hp0-w2n fence)) /\ Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first fence(w2n hp0-w2n fence) (Yc9 sources).
Proof.
intros owns bytes(Tables&Db&Bb&Keep&Keys)Layout Rows H0 Sep Floor Len Msg Packet Limits Warm Frame.
pose proof Tables as(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&_).
assert(Own:owns packet bytes)by(right;auto).
assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(Hb:Yn before hp0)by(unfold Yn in*;rewrite Keys by(cbn;tauto);exact H0).
set(ext:=fun p k=>owns p k \/Yc9 sources p k).
pose proof(YhUn tailfin tailfin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm sources hp0 _ owns Tables Layout eq_refl eq_refl eq_refl Sep Rows H0)as Et.
pose proof(Yh31 tailfin before bs tx msg fence first ext packet bytes Et(or_introl Own)Len ltac:(lia)ltac:(lia)Msg Fit(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Db Bb Keep)as Eb.
assert(Above:forall p k,Yc9 sources p k ->w2n packet+96<=w2n p).
{ intros p k(r&I&W&J);pose proof(Ymk tailfin hp0 r p k(proj1(Rows r I W))J);pose proof(Floor r I W);lia. }
split.
- intros p k J;split;[exact(Above p k J)|].
pose proof(proj2(proj2(YhUm tailfin hp0 sources _ Rows H0 p k J))hp0 H0);lia.
- assert(Ptr:Yn b hp0).
{ change(Yn(Yj b)hp0);rewrite Frame;exact Hb. }
refine(Yibb b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources Packet(Yiba before b dir tx Frame Limits) (Ywg before b bs tx msg fence first ext Frame Eb)_ Ptr Msg Warm).
intros p k J;pose proof(Above p k J);lia.
Qed.
End QBs.
Module QCc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qaa Qbq8 QMz Qab QaR Qau QlC Qtz Qr3 QuN.
Open Scope N_scope.
  Definition Ym6 {F}(t before:state 64 F)tx packet:=YjN t before tx/\ FLOOKUP(globals before)(strlit "ts")=Some(ValWord tx) /\ forall p len a,YU p len packet 96 ->YD p len a ->memory before a=memory t a.
Lemma YUK {F}(t before:state 64 F)bs tx msg fence first owns packet bytes:Y7 t bs tx msg fence first owns ->owns packet bytes ->96<=bytes ->w2n msg+176<=w2n packet ->w2n packet+96<=dimword 64 ->memaddrs before=memaddrs t ->be before=be t -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory before a=memory t a) -> (forall k,List.In k Ysi ->FLOOKUP(globals before)k=FLOOKUP(globals t)k) ->Ym6 t before tx packet.
Proof.
intros Tables Own Len Room Fit Dom Byte Keep Keys.
pose proof Tables as(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&_).
split.
- exact(conj Dom(conj Byte(Yh30 t before bs tx msg fence first owns packet bytes Tables Own Len ltac:(lia)ltac:(lia)Room Fit Keep))).
- split;[rewrite Keys by(cbn;tauto);exact Ts|].
intros p len a Gap(Lo&Hi);apply Keep;intros i I E;subst a.
rewrite Yq in Lo,Hi by lia;unfold YU in Gap;lia.
Qed.
Theorem Yibd {F}(t before b:state 64 F)tx packet hp outer sources:Ym6 t before tx packet ->Yj b=Yj before ->Yhu t tx hp outer sources ->Yhf t hp sources(Yc9 sources) ->Yhu b tx hp outer sources/\ ((forall p len,Yc9 sources p len ->YU p len packet 96) ->Yhf b hp sources(Yc9 sources)).
Proof.
intros(Snap&Ts&Keep)Frame Directory Rows.
pose proof(YME t before tx hp outer sources Directory Snap Ts)as AtBefore.
split.
- refine(YME before b tx hp outer sources AtBefore(YER before before b tx Frame(YQ7 before tx))_).
change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx));now rewrite Frame.
- intro Clear;refine(YTC before b hp sources _ Frame _).
refine(YgI3 t before hp sources _ Rows(proj1 Snap)(proj1(proj2 Snap))_).
intros p len a J;exact(Keep p len a(Clear p len J)).
Qed.
Lemma Yibe {F}(b mid:state 64 F)tx hp outer sources(Y:word 64->N->Prop):Yhu b tx hp outer sources ->Yhf b hp sources(Yc9 sources) ->YjN b mid tx ->FLOOKUP(globals mid)(strlit "ts")=Some(ValWord tx) -> (forall p len,Yc9 sources p len ->Y p len) ->Ycf(Yc9 sources)b mid ->Yhu mid tx hp outer sources/\Yhf mid hp sources Y.
Proof.
intros Directory Rows Snap Ts Incl Keep.
exact(conj(YME b mid tx hp outer sources Directory Snap Ts) (YgI4 b mid hp sources _ Y Rows(proj1 Snap)(proj1(proj2 Snap))Incl Keep)).
Qed.
End QCc.
Module QcY6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import Parameters.
Import QbOo Qas QzU QfJ QWi Qb50 Qat.
Open Scope N_scope.
  Theorem Yibf {F}(x:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames low:Yf9 bs pl rows n bo arr tx log buf msg fence first x frames -> (exists addr,Yks x bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first low) ->exists address lo prior,w2n tx<=lo/\low<=lo/\ YsC x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\ YUH lo prior/\ YiNa x prior(YiNe bs tx msg fence first x frames lo).
Proof.
intros(_&_&_&address&old&prior&Lower&Live&Floor&Gap) (addr&other&Second&High).
assert(addr=address).
{ pose proof Live as(_&_&_&_& (_&outer&_&_&_&Id& (_& (_&Slot) &_) &_) &_).
pose proof Second as(_&_&_&_& (_&row&_&_&_&Eq& (_& (_&Cell) &_) &_) &_).
rewrite Id in Slot;rewrite Eq in Cell;rewrite Slot in Cell;now injection Cell. }
subst addr.
destruct(YfzC x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior other Live Second)as(small&Meet&Spec).
exists address,(N.max old low),small;split;[lia|split;[lia|split;[exact Meet|split]]].
- intros p J;destruct(proj1(Spec p)J)as(A&B);exact(N.max_lub _ _ _(Floor p A)(High p B)).
- intros hp q H R J b len c k Ob S.
refine(Gap hp q H R(proj1(proj1(Spec _)J))b len c k _ S).
destruct Ob as[A|(Above&Tail)];[now left|right;split;[lia|exact Tail]].
Qed.
End QcY6.
Module QcY7.
Import QcY6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import Parameters.
Import QaD Qml QcD Qb55 Qup Qbbm Qas Qdz QQ Qn9 QfJ QN Qau Qat Qae QfL Qdv QaT QzU QbqM QaE Qe5 Qcp Qyg QaJ.
Import list.
Import extra.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem Yibg {F}(x y:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:mapped x ->Yav x ->YbW bs tx log bo arr floor ->evaluate(epilogue_call,x)=(None,y) ->YLa x y log ->Yf9 bs pl rows n bo arr tx log buf msg fence first x frames ->forall low,(exists addr,Yks x bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first low) ->exists address lo,low<=lo/\ Yh3Q bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(fun r=>forall ws item,Yay x ws item ->Yau(YV r)item)y lo.
Proof.
intros M Links(Before&After&Bo&Arr&_)Run Pass Store low Extra.
pose proof Store as((ws&item&Gaps&Placed&Live&Rt) &_).
destruct(Yibf x bs pl rows n bo arr tx log buf msg fence first frames low Store Extra)as(address&lo&prior&Lower&High&Rx&Floor&Gap).
pose(builder:=BuilderKeyBuffer buf).
pose(owns:=YnU ws item bs pl rows n bo arr tx log builder fence first).
pose proof Rx as(rn&inner&_&_&Dir&_&Tables&_).
pose proof Tables as(h&os&fs&wm&_&_&_&_&_&_&_&_&Bs&Ts&_&_&_&_&_&Bounds).
assert(Regs:YS bs pl rows n bo arr tx log builder fence first log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(Bounds _ _ Regs)as(Low&_).
assert(Ord:w2n tx+72<=w2n address).
{ pose proof Dir as(hp&outer&members&_&_&Id& (_& (_&Slot) &_) &_).
apply(proj1(Links bs tx Bs Ts)(Build_record_table 32 20 24 8)address).
- cbn;auto 8.
- rewrite<-Id;exact Slot. }
pose proof(YgWS x y bs pl rows n bo arr tx log address builder msg fence first prior M ltac:(lia)Ord Low Regs Before ltac:(lia)Run Rx)as Ry.
destruct(YgWR y bs pl rows n bo arr tx log address builder msg fence first lo prior Ry Floor)as(L&Rows&Only).
exists address,lo;split;[exact High|exists L;split;[exact Rows|]].
intros r I w q Fresh c k b len S Seg.
destruct(live_cache_unique x ws item w q Live Fresh)as(-> & ->).
pose proof Rows as(_& (_&_&_&_&_& (top&old&fresh&warm&Layout) &_&ExtY&_) &_).
pose proof(proj1(proj1(proj1(ExtY top old fresh warm Layout))r(in_or_app _ _ _(or_introl I))))as Ready.
assert(Prev:forall hp row,Yn x hp ->Ybl x hp row ->YgF prior(Yo row) ->forall u j,YV row u j ->YU b len u j).
{ intros hp row P R Reg u j Part.
destruct(N.le_gt_cases(w2n b+len)lo)as[Small|Large].
- pose proof(proj1(YKA x hp row u j R Part)).
pose proof(Floor _ Reg);left;lia.
- apply(Gap hp row P R Reg b len u j);[|exact Part].
right;split;[lia|exists ws,item;auto]. }
pose proof(proj2(YgWT x y bs pl rows n bo arr tx log address builder msg fence first prior owns b len Rx Rt(or_intror(or_intror Seg))Pass Prev)top r(proj1 Layout)Ready(Only r I)c k S)as Clear.
unfold YU in Clear|-*;tauto.
Qed.
End QcY7.
Module Qu9.
Import QzU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import Parameters.
Import QaD QcD Qb55 Qup Qbbm Qas Qdz QQ QfJ QN Qat Qae QcY7 QbqM Qtz Qr3 QeR Qve Qlx QJ Qab Qcp Qdv Qe5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YpN {F}(low:N)(t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=exists hp0 outer sources hp old fresh warm,Yn t hp0/\Yhu t tx hp0 outer sources/\ Yhf t hp0 sources(Yc9 sources) /\ (forall w q,Yay before w q ->Yau(Yc9 sources)q) /\ (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) /\ (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) /\ Yhe t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\ forall row,List.In row sources ->Yaw row=32 ->low<=w2n(Yo row) /\ Yau(YIv(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)((old++fresh)++warm))row.
Definition Yibh {F}(x t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=forall low,(exists addr,Yks x bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first low) ->YpN low t before bs pl rows n bo arr tx log buf msg fence first.
Lemma Yibi {F}(x t before:state 64 F)bs pl rows n bo arr tx log buf msg fence first:Yibh x t t bs pl rows n bo arr tx log buf msg fence first -> (forall w q,Yay before w q ->Yay t w q) ->Yibh x t before bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Initial Back low Extra;destruct(Initial low Extra)as(h&outer&src&hp&o&f&a&Ptr&Dir&Ready&Clear&Other).
exists h,outer,src,hp,o,f,a.
exact(conj Ptr(conj Dir(conj Ready(conj(fun w q Q=>Clear w q(Back w q Q))Other)))).
Qed.
  Theorem Yibj {F}(x ep fin t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor ws item:mapped x ->Yav x ->YbW bs tx log bo arr floor ->evaluate(epilogue_call,x)=(None,ep) ->YLa x ep log ->Yf9 bs pl rows n bo arr tx log buf msg fence first x frames ->evaluate(YoO,ep)=(None,fin) ->Yj t=Yj fin ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->Yay x ws item ->Yay t ws item ->Yibh x t t bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Links Bounds Epi Pass Store Root End Bs Ts Old New low Extra.
destruct(Yibg x ep bs pl rows n bo arr tx log buf msg fence first frames floor M Links Bounds Epi Pass Store low Extra)as(address&lo&Low&Live).
pose(Good:=fun r=>forall w q,Yay x w q ->Yau(YV r)q).
destruct(Yh3S bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Good t lo(or_intror(ex_intro _ ep(ex_intro _ fin(conj(YI _ _ _ _ Epi M)(conj Live(conj Root End)))))))as(s&Safe&Mem&Dom&Byte&Heap).
destruct(Yh3R bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Good t s lo Safe Mem Dom Byte Ts)as(hp0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peers&Floor&Pair&Layout&Sep).
exists hp0,outer,sources,hp,old,fresh,warm.
assert(H:forall p,Yn s p ->Yn t p)by(unfold Yn;now rewrite Heap).
refine(conj(H _ Ptr)(conj Dir(conj Rows(conj _(conj Floor(conj Pair(conj _ _))))))).
- intros w q Q b len c k(r&I&W&S)B.
destruct(live_cache_unique t ws item w q New Q)as(-> & ->).
exact(Peers r I W ws item Old b len c k S B).
- pose proof Layout as(P&Al&Lim&_&_&_&_&_&Bs0&Ts0&_).
refine(Ysg s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp old fresh warm Layout(H _ P)Al(conj(N.le_refl _)Lim)_ _ Dom Byte _).
+now rewrite Bs,Bs0.
+now rewrite Ts,Ts0.
+intros;now rewrite Mem.
- intros r I W;destruct(Sep r I W)as(High&Clear&_);split;[lia|exact Clear].
Qed.
End Qu9.
Module QcY8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import words.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import panSem.
Import SourceSemantics Parameters.
Import QeO Qcx Qio QiI QkW QbV QcH Qc7 Qb9 Qbm Qb5 Qas Qe2 Qxc QeH Qld Qr5 Qauj Qaus Qaur Qw5 Qauk QiL QuW Qauq Qgq QZ QT Qag QU QeB Qan Qc2 Qah QGw QQ Qc1 Qbe Qbi Qu4 Qac Qai QbO Qe7 Qaf QJ Qab QxT QY QN Qau Qat QG Qaz QaT Qae Qa9 QbE Qa0 QcC QhW Qad Qh9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yibk {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor area:let builder:=BuilderKeyBuffer buf in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->YpG s bs pl rows n bo arr tx log buf cell directory floor area ->Yn s hp ->Yn t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp -> (forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Ya6 t bs pl rows n bo arr tx log builder/\ YpG t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder M Group(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold Yn in H,OldHp;rewrite OldHp in H;injection H as<-.
pose proof Group as(h&old&fresh&Ptr&_&_&BsEnd&TxEnd&_&_&_&_&_&Gr&Range).
unfold Yn in Ptr;rewrite OldHp in Ptr;injection Ptr as<-.
assert(Region:YdP(YbE bs pl rows n log bo arr builder tx)tx bs 80)by(left;left;auto).
pose proof(proj1(Range bs 80 Region))as BsLow.
assert(TxLow:88<=w2n tx).
{ exact(proj1(Range tx 72 ltac:(right;auto))). }
assert(HighWords:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a L R;apply Words;lia).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;left;reflexivity).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;right;left;reflexivity).
assert(DirectoryKeep:forall b len,YeW s hp directory parts records zones b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len Part a(Lo&End).
destruct(Yon s hp directory parts records zones Dir b len Part)as(Begin&_&Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Names;right;right;right;left;reflexivity).
split.
- exact(Yd3c s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+refine(YqC s t hp top directory parts parts records zones Dir M Dom Byte NewHp(proj1 Span)(or_introl eq_refl)_ _).
*apply Names;right;right;left;reflexivity.
*exact DirectoryKeep.
+split.
*refine(proj1(YeBz s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones Snap(Y7t _ _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg(Lo&End).
destruct(proj1(proj1 All r Mem))as(Base&Width&Wide&Live).
destruct(Yh1 _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia.
*split.
-- exact(YeDM s t bs pl rows n bo arr tx log builder hp top buf parts records zones Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(Ix hp os fs OldHp Block Tx Full)as(index&Global&_&_&Ready&_).
apply(YhZr s t hp top directory parts parts records zones area index Dir Reads DirectoryKeep Global IndexName Ready).
pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes index)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg(Lo&End).
destruct(Yh1 _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia.
Qed.
Theorem Yibl {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret(external:word 64->N->Prop)area:let builder:=BuilderKeyBuffer buf in let owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx in Ya6 s bs pl rows n bo arr tx log builder ->YpG s bs pl rows n bo arr tx log buf cell directory floor area ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaL]else tx_rows) ->Yl s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall h old fresh,List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s h owns(old++fresh) ->forall a,YcI key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yo q<>tab/\YV q b len) /\YD b len a) -> (forall hp,Yn s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) -> (forall h old fresh,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaL])old ->List.Forall2(YaU s tx)tx_rows fresh ->Yeq s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yau external item) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YpG t bs pl rows n bo arr tx log buf cell directory floor area/\ (forall b len a,external b len ->YD b len a ->memory t a=memory s a).
Proof.
intros builder owns Group(hp&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions&Reads)Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h&old&fresh&Ptr&_&_&BsFit&TxFit&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
destruct Snap as(os&fs&B&Y&Gr&Sep).
destruct(YeBo s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot M T K V Fit Query(ExtBounds hp(proj1 Dir))ExtApart ltac:(intros xs ys B' Y' Gr';destruct(Yrs s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep)Run)as(top&more&Grow&Progress&Final&Tables&Retains&Keep&DirKeep).
destruct(YeC4 s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index(proj1 Progress)Run)as(Index' &h&dest&index&OldHp&NewHp&Name&Same&Old&New).
unfold Yn in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as<-.
rewrite(proj1 Final)in NewHp;injection NewHp as<-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(YeA1 hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(YeDk hp parts records zones more records zones bs tx buf cell Progress ltac:(lia)TxFit ltac:(lia)ltac:(lia)ltac:(lia)Regions).
- apply(YhZr s t hp top directory parts more records zones area index Dir Reads(fun b len D a C=>DirKeep b len a D C)Name Same Old New).
Qed.
Theorem Yibm {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:let builder:=BuilderKeyBuffer buf in let addr:=YE bs in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->YpG s bs pl rows n bo arr tx log buf cell directory floor area ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(Yep 40 "k",s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\ YpG t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder addr M Group Catalog Cell Buf Key Addr Run.
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybv s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Ymj s t 40 "k" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
assert(Se:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
set(owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,YcI addr(record_key_size row)a ->exists b len,owns b len/\YD b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YD;rewrite(YoW addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
pose proof(Y0X s en bs pl rows n bo arr tx log buf cell directory floor area Entry Catalog)as Before.
pose proof(proj1(Ycz8 en fin bs pl rows n bo arr tx log builder false row _ addr(n2w 1)rv Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(Yibl en fin bs pl rows n bo arr tx log buf cell directory floor false row(Yo item)addr(n2w 1)rv(fun _ _=>False)area Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)Member Se Me T K V Fit ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W))ltac:(intros;contradiction)ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction)Body)as(Final&_).
split.
- change(Ya6(Yj t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(Y0X fin t bs pl rows n bo arr tx log buf cell directory floor area Exit Final).
Qed.
Lemma Yibn {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:let builder:=BuilderKeyBuffer buf in let key:=YE bs in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->YpG s bs pl rows n bo arr tx log buf cell directory floor area ->w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n key)52 ->Ya6 t bs pl rows n bo arr tx log builder/\ YpG t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder key M Group(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Low End Early Globals Domain Byte Around.
pose proof Group as(h&old&fresh&Ptr&_&_&_&TxFit&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
pose proof Regions as(_&_&_&_&Covered&Disjoint).
assert(DirKeep:forall b len,YeW s hp directory parts records zones b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len D a(L&H).
pose proof(YDN s hp directory parts records zones key 52(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered(proj1 Disjoint) (proj2 Disjoint)b len D)as Away.
apply Around;destruct Away;lia. }
split;[exact(Y9m s t bs pl rows n bo arr tx log builder Group Low End Globals Domain Byte Around)|].
exists hp,parts,records,zones;split.
- exact(YeAD s t hp directory parts records zones key M Dir Globals Domain Byte Around Covered Disjoint).
- split;[exact(YeAN s t hp bs pl rows n bo arr tx log builder parts records zones Snap Low End TxFit Domain Byte Around)|].
split;[exact(YeC1 s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Full&_).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Full)as(item&Name&_&Order&Ready&_).
refine(YhZr s t hp hp directory parts parts records zones area item Dir Reads DirKeep Name ltac:(now rewrite Globals)Ready _).
pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu s t hp hp _ _ _(table_lanes item)_ Content(N.le_refl _)Width eq_refl Domain Byte).
intros b len a Seg(Lo&Hi);pose proof(Ydw s hp item b len Ready Seg)as(L&H).
apply Around;right;lia.
Qed.
Theorem Yibo input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell directory floor area:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_code)s ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YpG s bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->Ya6 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YpG t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros Cell Buf Early End D start Out Site Group Catalog Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
destruct(Yo3 input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(YwG input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YeBm s t(YE bs)rv Ms Sk Fit Run)as[(Data&Domain&Byte)|(u&mid&At&Key&Globals&Domain&Byte&Around&Mark&Final&DomainFinal&ByteFinal)].
- exact(Yibn s t bs pl rows n bo arr tx log buf cell directory floor area Ms Group Catalog ltac:(lia)ltac:(lia)Early(f_equal snd Data)Domain Byte(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(Yibn s u bs pl rows n bo arr tx log buf cell directory floor area Ms Group Catalog ltac:(lia)ltac:(lia)Early Globals Domain Byte Around)as(Gr&Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(Yibm u mid bs pl rows n bo arr tx log buf cell directory floor area Mu Gr Before Cell Buf ltac:(lia)Key Mark)as(Marked&Done).
pose proof(YI _ _ _ _ Mark Mu)as Mm.
exact(Yibn mid t bs pl rows n bo arr tx log buf cell directory floor area Mm Marked Done ltac:(lia)ltac:(lia)Early(f_equal snd Final)DomainFinal ByteFinal(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
Theorem Yibp input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor area nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya6 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->w2n YG<=w2n bs ->w2n bs<=floor ->YpG en bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YpG last bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros D start At Nib Nlo U P G Front Floor C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(YN _ _(proj1 M)_ _ At)as Code.
destruct C as(hp&parts&records&zones&Dir&Snap&Ix&Address&Bound&Regions&Reads).
pose proof G as(h&old&fresh&Ptr&_&Hi&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Geo:forall b len,YeW en hp directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Ywb en hp directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece);lia. }
destruct(YeDK input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)as(top&Span&Final&Snapshot&_).
pose proof(YeDN input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YkW en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,YeW en hp directory parts records zones b len ->forall a,YD b len a ->memory last a=memory en a).
{ intros b len Piece a(Lo&End).
destruct(Geo b len Piece)as(Nibble&Sponge).
pose proof(Yon en hp directory parts records zones Dir b len Piece)as(_&_&Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Group&_).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Group)as(item&Name&_&_&Ready&Apart&_).
assert(SameName:FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false)).
{ exact(Yao _ _(proj1 witness_preserves_index)(after_block_read,en)Code(proj2 witness_preserves_index)_ _ Run). }
apply(YhZr en last hp top directory parts parts records zones area item Dir Reads DirKeep Name SameName Ready).
pose proof Ready as(Base&Width&Wide&Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ygu en last hp top _ _ _(table_lanes item)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo&End).
pose proof(Yh1 _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Cap).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia.
Qed.
End QcY8.
Module QcY9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import panLang.
Import QeO Qcx QxE QaD QcH QaB Qc7 Qb9 Qbm Qas QZ QT QU Q0d Q2i Q77 Qrz Qaw Qan Qaa Qap Qc2 Qah QQ Qacp Qba Qhl QDS QZi Qbi QyJ QLG Qavn Qac QacQ Qai Qig QbO QbC QJ Qab QxT QcY8 Qdw Qfv Qic QY QN Qau Qu2 Qat QG Qaz QaT Qae QdY QbE Qa0 QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yibq {F}(s t:state 64 F)child fee bs pl rows n bo arr tx log buf cell directory floor area:mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YpG s bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(Yd73 fee,s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YpG t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_&Globals&Words).
pose proof G as(hp&old&fresh&Ptr&A&Limit&_).
assert(Top:Yn t hp)by(unfold Yn;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(Yibk s t hp hp bs pl rows n bo arr tx log buf cell directory floor area M G C Ptr Top A(conj(N.le_refl _)Limit)Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Yibr {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first(owns:word 64->N->Prop) (block:bool)row tab key value ret area:let builder:=BuilderKeyBuffer buf in let base:=YS bs pl rows n bo arr tx log builder fence first in(forall b len,base b len ->owns b len) ->YaV s bs tx msg fence first owns ->YpG s bs pl rows n bo arr tx log buf cell directory floor area ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if block then block_rows++[YaL]else tx_rows) ->Yl s(if block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 -> (forall a,YcI key(record_key_size row)a ->exists b len,owns b len/\YD b len a) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaV t bs tx msg fence first owns/\ YpG t bs pl rows n bo arr tx log buf cell directory floor area/\ (forall b len a,owns b len ->YD b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(YpP s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp&old&fresh&warm&Ptr&A&Hi&Bf&Tf&Mf&Top&Hf&B&X&Block&Tx&W&Group&ND&Bounds).
assert(Extent:forall h,Yn s h ->forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros h P;unfold Yn in Ptr,P;rewrite Ptr in P;injection P as<-;exact Bounds. }
set(regular:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(Ready:Yeq s hp owns(old++fresh))by(eapply Ycxz;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,Yn s h ->List.Forall2(YaU s bs)(block_rows++[YaL])os ->List.Forall2(YaU s tx)tx_rows fs ->Yeq s h regular(os++fs) ->forall item,List.In item(os++fs) ->Yau owns item).
{ intros h os fs P Bl Tr All item I.
destruct(Yrs s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:YaV t bs tx msg fence first owns/\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a).
{ destruct block.
- exact(Yd3j s t bs tx msg fence first owns block_fields row tab key value ret Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(Yd3j s t bs tx msg fence first owns transaction_fields row tab key value ret Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables&Words).
split;[exact Tables|].
exact(Yibl s t bs pl rows n bo arr tx log buf cell directory floor block row tab key value ret owns area Active Catalog Cell Buf Key Member Slot M T K V Fit ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b&len&R&Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))Extent Apart Run).
Qed.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Definition YYx area(s:state 64 F):=YaV s bs tx msg fence first owns/\ YpG s bs pl rows count bo arr tx log buf cell directory floor area.
Lemma Yibs area(s t:state 64 F):Yj t=Yj s ->YYx area s ->YYx area t.
Proof.
intros Frame(Tables&C);split.
- change(YaV(Yj t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(Y0X s t bs pl rows count bo arr tx log buf cell directory floor area Frame C).
Qed.
Theorem Yibt area(s t:state 64 F)addr:mapped s ->YYx area s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yep 8 "addr",s)=(None,t) ->YYx area t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybv s tx tx_rows fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t 8 "addr" tx(Yo item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&ret&T&K&V&En&Body&Exit).
pose proof(Yibs area s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent tx 8=Word(Yo item))by(change(Yl(Yj ent)tx 8=Word(Yo item));rewrite En;exact(proj2 Slot)).
destruct(Yibr ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false row(Yo item)addr(n2w 1)ret area Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&_).
exact(Yibs area fin t Exit(conj Warm Final)).
Qed.
Theorem Yibu area(s t:state 64 F)addr ret:mapped s ->YYx area s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YYx area t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(In:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old YaL Block In)as(pre&item&post&_& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)Bs Slot Run)as(ent&fin&val&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
pose proof(Yibs area s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yj ent));rewrite En;exact M).
assert(SlotE:Yl ent bs 72=Word(Yo item))by(change(Yl(Yj ent)bs 72=Word(Yo item));rewrite En;exact(proj2 Slot)).
destruct(Yibr ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true YaL(Yo item)addr(n2w 1)val area Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&_).
exact(Yibs area fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Theorem Yibv area(s t:state 64 F)addr rv:mapped s ->YYx bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->query_owned owns addr ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->YYx bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->YYx bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->YYx bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
exact(owned_catalog_optional_observer owns(YYx bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area) (Yibs bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area) (Yibt bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area) (Yibu bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area)s t addr rv).
Qed.
End OwnedAccountLookup.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Local Abbreviation Ytw:=(Yh guestFn_get_code).
Theorem Yibw input ctxt s0 k out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out opt s ->reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->YYx bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YYx bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
refine(Yibv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area s t addr rv(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(YpP en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YGE input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(Yd7H input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover v D Sys(reached_trans _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(Yibp input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor area nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem Yibx input ctxt s0 k out sys s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->reached sys_body sys(Yh guestFn_get_account)s ->YYx bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YYx bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=YYx bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)in*.
pose proof(@Yibs HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)as AtFrame.
rewrite YxI in Run,Site.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:Catalog z).
{ apply(Yibw input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area Cover CellFit BufFit KeyFit D Out(reached_trans _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply(AtFrame mid t(eq_trans Exit(Ykz _ _ _ _ End))).
destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached sys_body sys Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(YpP b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
- exact(YJ2 b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(Yibk b mid hp top bs pl rows count bo arr tx log buf cell directory floor area Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
Theorem Yiby input ctxt s0 k out sys dispatch s t addr lower rv bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area: (forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yaj bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->reached sys_body sys YaN dispatch ->reached YaN dispatch ext s ->lower<=clock(snd(evaluate(sys_body,sys))) ->YYx bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YYx bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t/\ (forall a,YlO dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(reached_trans _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(reached_trans _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(reached_trans _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=YYx bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)in*.
pose proof(@Yibs HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Entry Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mid:Catalog mid).
{ apply(Yibx input ctxt s0 k out sys account_entry mid addr lower a bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Ytw,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(reached_trans _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(YpP code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(Yibo input ctxt s0 k out code_entry post v bs pl rows count bo arr tx log buf cell directory floor area CellFit BufFit KeyEarly ArrEnd D Out(reached_trans _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit&Words).
pose proof(Yd8E input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT&Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(Y0X post t bs pl rows count bo arr tx log buf cell directory floor area(eq_trans Exit(eq_trans Exit'(Ykz _ _ _ _ Ret)))(proj2 Done)).
Qed.
End QcY9.
Module QcYA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q3n QacS Qavw Qacp Qdw QaD Qcx Qas Qe2 QdO Qld QeB Qkv QTm QcC Qbm QbO Qa0 Qc2 QbE Qat Qa9 QcH Qau Qae QaL Q0d QjR QaS Qag Qb5 Qab QU QZ QN QJ QQ QxT QlT Qavx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Yibz {F}(s t:state 64 F)child tab key bs pl rows n bo arr tx log buf cell floor msg fence first owns directory area: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->YpG s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->w2n tx<=w2n tab ->mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yl s msg 152=Word tab ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(delegated_warm,s)=(None,t) ->YaV t bs tx msg fence first owns/\ YpG t bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx).
Proof.
intros Cover G(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Fence M K Ev Frame Slot Fit Query Run.
set(builder:=BuilderKeyBuffer buf)in*.
set(base:=YS bs pl rows n bo arr tx log builder fence first)in*.
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(Yd75 s t child tab key bs tx msg fence first owns M K Ev Frame Slot G BsO TxO MsgO Fit Query Run)as(_&Updated&Kept).
split;[exact Updated|].
destruct(Yd74 s t child tab key M K Ev Frame Run)as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
assert(Ms:mapped setter)by(change(mapped(Yj setter));rewrite Input;exact M).
pose proof(proj1 Dir)as Hp.
assert(Front:YaJ(w2n hp)(globals setter)).
{ pose proof G as(h&os&fs&ws&H&A&Limit&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exists hp;split;[change(Yn(Yj setter)hp);rewrite Input;exact Hp|lia]. }
destruct(YIQ(w2n hp)setter last _ Ms Front SetRun Logic.I)as(top&Pt&Span).
assert(Top:Yn t top)by(change(Yn(Yj t)top);rewrite Output;exact Pt).
assert(Names:forall name,List.In name[strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ intros name In;pose proof warm_catalog_globals_checked as Checked.
rewrite List.forallb_forall in Checked;specialize(Checked name In).
apply Bool.andb_true_iff in Checked as(C&P).
exact(Yao _ _ C(delegated_warm,s)(proj1 M)P _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Observe:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->forall a,YD b len a ->memory t a=memory s a)by(intros b len Low Length Below;exact(Yd7O s t child tab key bs tx msg fence first owns hp b len M K Ev Frame Slot G Hp Low Length Below Run)).
destruct(YeEv s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)as(h&os&fs&ws&H&Bl&Tr&Warm&Full&Unique&Peers).
unfold Yn in H;rewrite Hp in H;injection H as<-.
destruct Snap as(old&fresh&Bo&Tx&Group&Sep).
assert(Active:Ya6 s bs pl rows n bo arr tx log builder)by(exact(YpP s bs pl rows n bo arr tx log builder msg fence first owns Cover G)).
set(regular:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(RegularGroup:Yeq s hp regular(os++fs)).
{ split.
- intros item In;destruct(proj1 Full item(in_or_app _ _ _(or_introl In)))as(R&A).
split;[exact R|intros b len c bytes O Region;apply(A b len c bytes);[apply Cover;left;exact O|exact Region]].
- intros r q R Q Ne;exact(proj2 Full r q(in_or_app _ _ _(or_introl R)) (in_or_app _ _ _(or_introl Q))Ne). }
destruct(Yrs s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group Bl Tr RegularGroup)as(<- & <-).
assert(OldPeers:forall r,List.In r(old++fresh) ->Yo r<>tab).
{ destruct(Ybv _ _ _ _ _ Warm(or_introl eq_refl))as(pre&selected&post&Where& ((_&Field) &_)).
change(Yl s msg 152=Word(Yo selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite(map_app Yo pre)in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2(map Yo(old++fresh)++map Yo pre) (map Yo post)(Yo selected)).
- now rewrite<-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite<-Addr,<-Eq;apply in_map;exact In. }
pose proof Active as(h&oq&fq&H&_&_&BoundsBs&BoundsTx&_).
unfold Yn in H;rewrite Hp in H;injection H as<-.
destruct(YeAI s t hp top bs pl rows n bo arr tx log builder old fresh Bo Tx Group(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Domain Byte(conj Domain(fun a=>Kept bs 80 a BsO)) (conj Domain(fun a=>Kept tx 72 a TxO)) (fun r b len a In Seg C=>Peers r b len a(in_or_app _ _ _(or_introl In)) (OldPeers r In)Seg C))as(AfterBlock&AfterTx&AfterGroup).
assert(DirectoryKeep:forall b len,YeW s hp directory segments records zones b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len D a C;destruct(Yon s hp directory segments records zones Dir b len D)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj1(proj1 Reads b len D));lia|exact C]. }
destruct(Ix hp old fresh Hp Bo Tx Group)as(item&Index&Width&Order&Ready&Apart&Scratch&Separated).
assert(IndexName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Names;right;left;reflexivity).
assert(IndexReady:YaB t top item).
{ pose proof Ready as(B&W&Stride&Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(Ygu s t hp top _ _ _(table_lanes item)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(Yh1 _ _ _ _ _ _ Content B Stride b len S)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj1(proj1(proj2 Reads)item Index Ready b len S));lia|exact C]. }
exists top,segments,records,zones;split.
- exact(YqC s t hp top directory segments segments records zones Dir M Domain Byte Top(proj1 Span)(or_introl eq_refl)(Names _(or_introl eq_refl))DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+intros high post fresh' H' B' T' G';unfold Yn in H';unfold Yn in Top.
rewrite Top in H';injection H' as<-.
destruct(Yrs t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
+split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(YhZr s t hp top directory segments segments records zones(Yc0 area tx)item Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.
End QcYA.
Module QcYB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import words alignment.
Import panSem panProps.
Import extra.
Import panLang.
Import Ast.
Import SourceSemantics Parameters.
Import Qcx QaD QcH Qb9 QDF Qb5 Qas Qaw1 QZ QT Qag Qch Qm6 QU QacK Q0d Qaca QacX Qbqj Q2i QyU Q2D QoG QFM Qaw Q9p Qbqk Qb5h Qb3 Qacr Qcu QacU Q7f QacT Qan Qaa Qap QpM Qah Qb5M Qb5i Qb5O QUd QaL QQ Qacp Qba QnJ QLG Qbqs Qac QacQ Qai Qbr Ql4 Qig Q6W QacP QJ QaU Qab Qdw QMR QY QN Qau Qln Qat QG QF0 Qaz QaT Qavu Qavt Qae QbE Qbb Qa0 Q3n Qavw Qbqi QlT QcY9 QcY8 QcYA QxT.
Open Scope N_scope.
Section HistoryHeaderArea.
Variable area:word 64->N->Prop.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
  Theorem Yic0 {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor msg fence first owns:let builder:=BuilderKeyBuffer buf in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 first ->Yan copied msg 152 first ->YaV copied bs tx msg fence first owns ->YpG copied bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(YlD,copied)=(None,last) ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\ YpG warmed bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) /\ (forall a,YD tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(YpP copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h&old&fresh&ws&Hp&Align&High&_&TxFit&Mf&Top&_).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(FitW:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(Yd7P copied last child first key bs tx msg fence first owns(fun s=>YpG s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) /\(forall a,YD tx 72 a \/journal_header copied tx a ->memory s a=memory copied a)) (fun s=>YpG s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) /\(forall a,YD tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:Yn mid h)by(unfold Yn;now rewrite Globals).
split;[|intros a _;now rewrite Mem].
exact(proj2(Yibk copied mid h h bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge(Before&Kept).
pose proof(YpP s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
split;[exact(proj2(Yibq s t child fee bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx)Ms Fr Es G Before Charge))|].
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_&_&Words).
intros a[In|Ha];rewrite Words;[exact(Kept a(or_introl In))|exact(Yh3r s bs tx msg fence first owns child a 64 Tables Fr In ltac:(lia))|exact(Yh3r s bs tx msg fence first owns child a 184 Tables Fr In ltac:(lia))|exact(Kept a(or_intror Ha))| |].
+exact(Yet5 s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables(YetV s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 64 ltac:(lia)).
+exact(Yet5 s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables(YetV s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 184 ltac:(lia)).
- intros s t Ms Name Es Ss Field Tables Write(Before&Kept).
split;[exact(proj2(Yibz s t child first key bs pl rows n bo arr tx log buf cell floor msg fence first owns directory area Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write))|].
destruct(Yd75 s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write)as(_&_&Words).
intros a[In|Ha];[rewrite(Words tx 72 a TxO In);exact(Kept a(or_introl In))|].
pose proof(YetV s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)as(j&tb&Ij&Gj&Ca).
destruct(YeEv s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write)as(hq&oq&fq&wq&Hq&Blq&Trq&Wmq&Grq&NDq&Peer).
destruct(journal_row j Ij)as(r&Ir&Or).
destruct(Ybv s tx tx_rows fq r Trq Ir)as(xs&q&ys&Eq& ((_&Gq) &_)).
change(Yl s tx(record_offset r)=Word(Yo q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
destruct(Ybv s msg message_access_rows wq(Build_record_table 152 20 24 4)Wmq ltac:(left;reflexivity))as(xs' &w0&ys' &Eq' & ((_&Gw) &_)).
change(Yl s msg 152=Word(Yo w0))in Gw;rewrite Field in Gw;injection Gw as Tw.
assert(Iq:List.In q((oq++fq)++wq))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite(Peer q(Yo q)88 a Iq);[exact(Kept a(or_intror Ha))| |left;split;reflexivity|rewrite<-Tq;exact Ca].
intro Same;rewrite map_app in NDq.
apply(Yesz _ _(Yo q)NDq).
+rewrite map_app;apply List.in_or_app;right;apply in_map;rewrite Eq;apply List.in_elt.
+rewrite Same,Tw,Eq';apply in_map;apply List.in_elt.
- intros s Before;exact Before.
Qed.
Definition Yic1 {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:=exists gate ended,reached Yyd s Yf1 gate/\(forall a,YD tx 72 a \/journal_header s tx a ->memory gate a=memory s a) /\Yj t=Yj ended/\ Ya gate(strlit "msg")msg/\Yan gate msg 152 first/\ YaV gate bs tx msg fence first owns/\ evaluate(Yf1,gate)=(YdZ raised rv,ended) /\ ((raised=false/\Yd7S gate ended gate false rv/\ Ya6 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YpG gate bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx)) \/exists end_arm key stop copied last,reached Yf1 gate YlD copied/\(forall a,YD tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a) /\ evaluate(YlD,copied)=(delegation_outcome(if raised then Some rv else None),last) /\ Yj end_arm=Yj last/\Ya copied(strlit "daddr")key/\aligned 3 key/\ w2n key+24<=w2n stop/\ YaV copied bs tx msg fence first(Yai owns key stop) /\ Ya6 copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YpG copied bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) /\ Yan copied msg 152 first/\YdH copied child msg/\Yd7S gate ended end_arm raised rv/\ (raised=false ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\ Yj last=Yj fin/\Ya warmed(strlit "daddr")key/\ YaV warmed bs tx msg fence first(Yai owns key stop) /\ YpG warmed bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) /\ (forall a,YD tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a))).
Theorem Yic2 {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YH child ->YdH s child msg ->Ya6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YpG s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->Yan s msg 152 first ->YaV s bs tx msg fence first owns ->evaluate(Yyd,s)=(YdZ raised rv,t) ->Yic1 s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold Yic1.
change(evaluate(Yd2t,s)=(YdZ raised rv,t))in Run.
assert(Guard:exists gate ended,reached Yd2t s Yf1 gate/\ Ya gate(strlit "msg")msg/\Yj gate=Yj s/\ evaluate(Yf1,gate)=(YdZ raised rv,ended) /\Yj t=Yj ended).
{ destruct raised;[eapply Yd6w|eapply YMx]; [exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:Ya6 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(Ya6(Yj gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(Y0X s gate bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx)Frame C)as Catalog.
assert(FirstGate:Yan gate msg 152 first).
{ change(Yan(Yj gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:YdH gate child msg).
{ change(YdH(Yj gate)child msg);now rewrite Frame. }
assert(WarmGate:YaV gate bs tx msg fence first owns)by(change(YaV(Yj gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(TxGate:forall a,YD tx 72 a \/journal_header s tx a ->memory gate a=memory s a)by(intros a _;change(memory(Yj gate)a=memory s a);now rewrite Frame).
exists gate,ended;split;[exact Here|split;[exact TxGate|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]]].
destruct(YJM gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)as[(Normal&Skip)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h&old&fresh&warm&Ptr0&Aa&Hi&_).
assert(Top:Yn copied stop)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yn in Ptr0;rewrite Top in Ptr0;injection Ptr0 as<-.
pose proof(YbH _ _ _ _ At)as Domain.
pose proof(QUd.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(Yibk gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx)Mg Gate Catalog Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc&Cc).
assert(FirstCopied:Yan copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yl;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0&os&fs&ws&H&_&_&_&_&_&Fit&End0&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YNJ gate copied child bs tx msg fence first owns hp stop Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
assert(TxCopied:forall a,YD tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a).
{ intros a[In|Ha];apply Keep;left.
- pose proof WarmGate as(h0&os0&fs0&ws0&H0&_&_&_&TF0&FM0&MF0&FH0&_).
unfold Yn in H0;rewrite Ptr in H0;injection H0 as<-;destruct In;lia.
- destruct(YetT gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a Gate Ha)as(h1&H1&_&Hi1).
unfold Yn in H1;rewrite Ptr in H1;injection H1 as<-;exact Hi1. }
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact TxCopied|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab&Ev&WarmCell&MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as<-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yan copied child 168 first).
{ split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
refine(Yic0 copied last child hp bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yai owns hp stop) (fun b len Own=>or_introl(Cover b len Own))Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)_ Tail).
exact(Ytv hp stop owns Al Room).
Qed.
Theorem Yic3 input ctxt s0 k out sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf cell directory floor msg fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaN dispatch ->reached YaN dispatch Yki warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->let owns:=Yai base key stop in YYx bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(Yc0 area tx)warmed ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yki,warmed)=(None,fin) ->exists post last,reached Yki warmed YpI post/\ evaluate(YpI,post)=(None,last) /\Yj fin=Yj last/\clock fin=clock last/\ YYx bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(Yc0 area tx)post/\ (forall a,YD tx 72 a \/journal_header warmed tx a ->memory post a=memory warmed a).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yki warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YCz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(Ytv key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(Yibs bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(Yc0 area tx)warmed ex eq_refl Catalog)as Before.
destruct(Yiby input ctxt s0 k out sys dispatch ex ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(Yc0 area tx) (fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active(reached_trans _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)as(Done&_).
assert(TxEf:forall a0,YD tx 72 a0 \/journal_header warmed tx a0 ->memory ef a0=memory warmed a0).
{ intros a0 In.
change(memory ef a0=memory ex a0).
refine(Yh4A input ctxt s0 k out sys dispatch ex ef key lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx) (fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active(reached_trans _ _ _ _ _ _ At Entry)Time(conj(proj1 Before)(Yhc4 _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj2 Before)))Bound Front Query eq_refl U P Call Cut a0 In). }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|exact TxEf].
exact(Yibs bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(Yc0 area tx)ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
Theorem Yic4 input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YaN s ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 112=Word msg ->YgJ s msg bs ->YdH s child msg ->YgY s(child+n2w 168)%w ->Yaj bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->YpG s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->Yan s msg 152 first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YaN,s)=(YdZ raised rv,t) ->lower<=clock t ->exists post last YK7,reached YaN s Yyd post/\ evaluate(Yyd,post)=(YdZ raised rv,last) /\Yj t=Yj last/\ Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YK7/\ Ya6 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YpG post bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) /\ Yan post msg 152 first/\YdH post child msg/\ YaV post bs tx msg fence first owns/\ (YbF s msg ->YbF post msg) /\ (forall a,YD tx 72 a \/journal_header s tx a ->memory post a=memory s a).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yan s child 112 msg)by(split;[apply(Ycr s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YGA raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)Ev Slot(YGV s msg bs Inputs)Run)as(call&end_&target&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]Yyd,call)=(YdZ raised rv,end_))in R.
destruct(YGW raised YaN s call end_ _ _ _ _ _ _ _ ptr rv(proj1 Mc) (Yip(strlit "ext_code_of")eq_refl)Here Fn Key R)as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaP _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaV ent bs tx msg fence first owns).
{ change(YaV(Yj ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Query:forall a,YcI ptr 20 a ->exists b len,owns b len/\YD b len a).
{ intros a A;destruct(Yzg bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20 ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b&len&Region&W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:YpG ent bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx)).
{ exact(Y0X s ent bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) (eq_trans En Same)C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(Yiby input ctxt s0 k out sys s ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(Yc0 area tx)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaV post bs tx msg fence first owns).
{ change(YaV(Yj post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(YpP post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(Y0X ef post bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx)Frame Catalog)|].
assert(TxRecip:forall a,YD tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(Yh4A input ctxt s0 k out sys s ent ef ptr lower val bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand(Yhc4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before))Base Front(conj CopyFit Query)Addr U P Call Cut)as TxK.
intros a In;change(memory(Yj post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':YD tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(Yj ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(Yj ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,YlO s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yj post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yj ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+now rewrite(YbH _ _ _ _ Next).
+unfold Yl in*;rewrite Observed;[exact Value|left;unfold YD].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:YbF s msg ->YbF post msg).
{ apply Yh3u;intros i RangeI;unfold Yl;apply Observed;left.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
unfold YD;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yl in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(Yuu child Fr)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YD.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
Theorem Yic5 input ctxt s0 k out sys dispatch ended post resumed lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yaj bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaN dispatch ->reached YaN dispatch Yyd post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->Yl dispatch child 112=Word msg ->evaluate(YaN,dispatch)=(Some(panSem.Return rv),ended) ->Yj ended=Yj resumed -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->Yic1 post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->YaV ended bs tx msg fence first base/\ YpG ended bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) /\ YMJ post ended tx.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:Yer child).
{ apply YlU;rewrite<-(proj2 Md);apply(Ycr dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate&last&Gate&TxGate&Exit&Name&First&WarmGate&Guard&Cases).
pose proof(reached_trans _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaP _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached YaN dispatch Ygq s ->YaV s bs tx msg fence first base ->YpG s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->evaluate(Ygq,s)=(Some(panSem.Return rv),last) ->YaV ended bs tx msg fence first base/\ YpG ended bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) /\ YMJ s ended tx).
{ intros s At Tables Catalog Final.
destruct(Yhc7 area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)as(After&Before).
pose proof(eq_trans Return Exit)as Frame.
split;[|split].
- change(YaV(Yj ended)bs tx msg fence first base);now rewrite Frame.
- exact(Y0X last ended bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx)Frame Before).
- intros a H0;change(memory(Yj ended)a=memory s a);rewrite Frame;change(memory last a=memory s a).
assert(LN:w2n a<scratchStart/\a<>(msg+n2w 112)%w/\a<>(msg+n2w 120)%w).
{ destruct H0 as[In|Ha].
- destruct(Yh3s s bs tx msg fence first base a 112 Tables In ltac:(lia))as(Low&N1).
destruct(Yh3s s bs tx msg fence first base a 120 Tables In ltac:(lia))as(_&N2);auto.
- destruct(Yet4 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase Tables Ha)as(Sc&Nm).
split;[lia|split;apply Nm;lia]. }
destruct LN as(Low&N1&N2).
exact(YVG start dispatch s last lower child msg rv a M Base U P Dispatch Ev Cells Fr Link At Low N1 N2 Final LastTime). }
pose proof WarmGate as(hG&oG&fG&wG&_&_&_&_&TFG&FMG&MFG&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
destruct Cases as[(_& (At&Eval) &Group&Catalog)| (end_arm&key&stop&copied&result&Copied&TxCopied&CopyRun&ArmFrame&Key&Al&Room&WarmCopy&Group&Catalog&Message&Handle& (AfterArm&Eval) &Warm)].
- destruct(Observe gate(reached_trans _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval)as(T1&C1&K1).
exact(conj T1(conj C1(YMK post gate ended tx Fit TxGate K1))).
- destruct(Warm eq_refl)as(warmed&fin&Warmed&WarmRun&FinFrame&Address&WarmTables&Before&TxWarm).
pose proof(reached_trans _ _ _ _ _ _ AtGate(reached_trans _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaP _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(Yic3 input ctxt s0 k out sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room WarmRun)as(done_&tail&At&Tail&TailFrame&_& (Tables&Code) &TxDone).
pose proof(reached_trans _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yai base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(Yhc6 area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables&AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
assert(TxTail:YMJ done_ tail tx).
{ intros a H0.
pose proof(YC8 done_ bs tx msg fence first owns base Cover Tables)as TD.
refine(delegated_result_away dispatch child msg a(memory done_ a)Md Ev Cells Link _ _ done_ _ tail AtTail eq_refl Tail Logic.I).
- intros i Hi;assert(Hle:i+8<=176)by(destruct Hi as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct H0 as[In|Ha];[exact(proj2(Yh3s done_ bs tx msg fence first base a i TD In ltac:(lia)))|].
exact(proj2(Yet4 done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase TD Ha)i Hle).
- intros i Hi;assert(Hle:i<=280)by lia.
destruct H0 as[In|Ha];[exact(Yh3r done_ bs tx msg fence first base child a i TD Fr In Hle)|].
exact(Yet5 done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a child CoverBase TD Ha Fr i Hle). }
destruct(Observe end_arm(reached_trans _ _ _ _ _ _ AtGate AfterArm))as(T1&C1&K1);[| |exact Eval|].
+change(YaV(Yj end_arm)bs tx msg fence first base);rewrite Frame.
exact(YC8 tail bs tx msg fence first owns base Cover AfterTables).
+exact(Y0X tail end_arm bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx)Frame AfterCatalog).
+split;[exact T1|split;[exact C1|]].
exact(YMK post gate ended tx Fit TxGate(YMK gate copied ended tx Fit TxCopied(YMK copied warmed ended tx Fit TxWarm(YMK warmed done_ ended tx Fit TxDone(YMK done_ tail ended tx Fit TxTail(YMK tail end_arm ended tx Fit(YetX tail end_arm tx Frame)K1)))))).
Qed.
Theorem Yic6 input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YaN s ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yl s child 112=Word msg ->YgJ s msg bs ->YdH s child msg ->YgY s(child+n2w 168)%w ->Yaj bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaV s bs tx msg fence first owns ->YpG s bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx) ->Yan s msg 152 first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YaN,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YMJ s t tx/\ YpG t bs pl rows n bo arr tx log buf cell directory floor(Yc0 area tx).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut.
destruct(Yic4 input ctxt s0 k out sys s t false rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns D Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut)as(post&last&value&Post&Continue&Return&Message&_&New&NewCatalog&FirstPost&HandlePost&WarmPost&_&TxRecip).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Post)))as Mp.
pose proof(Yic2 post last false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns Cover Mp Message Fr HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
destruct(Yic5 input ctxt s0 k out sys s t post last lower rv child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Post U P SystemTime Cut Fr Ev Link Run Return Cover Copy)as(_&BoundEnd&TxEnded).
split;[|exact BoundEnd].
refine(YMK s post t tx _ TxRecip TxEnded).
destruct Warm as(h&_&_&_&_&_&_&_&TF&_&_&_).
pose proof(w2n_lt fence);lia.
Qed.
End HistoryHeaderArea.
End QcYB.
Module QcYC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import extra.
Import QeO Qcx QxE QkW QcH QaB Qc7 Qb9 Qbm Qas Qr5 QJR QZ QT QU Qaw Qan Qc2 Qah QaY QaL QQ QyJ Qac Qai QbO QbC Qkt QHD QJ QaU Qab Qfv Qic QY QN Qau Qu2 Qat QG Qaz QaT QbE Qa0 QaA Qrq QEC QxT QcY8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yic7 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area(block:bool)addr:let builder:=BuilderKeyBuffer buf in mapped s ->Ya6 s bs pl rows n bo arr tx log builder ->YpG s bs pl rows n bo arr tx log buf cell directory floor area ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(YeEI block,s)=(None,t) ->Ya6 t bs pl rows n bo arr tx log builder/\ YpG t bs pl rows n bo arr tx log buf cell directory floor area/\ (forall b len a,YdP(YbE bs pl rows n log bo arr builder tx)tx b len ->YD b len a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
set(row:=if block then YaL else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[YaL]else tx_rows).
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,Yan s base(record_offset row)(Yo r)).
{ destruct block;cbn[base specs]in*.
- destruct(Ybv s bs _ _ row Bl Member)as(xs&r&ys&_&S&_);exists r;exact S.
- destruct(Ybv s tx _ _ row Tr Member)as(xs&r&ys&_&S&_);exists r;exact S. }
destruct Selected as(r&Slot).
assert(Dest:eval s(YGo kind)=Some(ValWord(Yo r))).
{ destruct block;cbn[kind base row]in*.
- exact(YEi s "bs" bs 72(Yo r)Bs Slot).
- exact(YEi s "ts" tx 8(Yo r)Ts Slot). }
change(evaluate(YGm kind(Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YGo kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Same:Yj en=Yj s)by(reflexivity).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(exact Group).
pose proof(Y0X s en bs pl rows n bo arr tx log buf cell directory floor area Same Catalog)as Ce.
assert(De:Yl en base(record_offset row)=Word(Yo r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=YdP(YbE bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,YcI addr(record_key_size row)a ->exists b len,owns b len/\YD b len a).
{ intros a In;rewrite Width in In.
refine(Yzg bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yo r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(Ycz8 en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables&Keep).
split;[exact Tables|split].
- apply(Y0X last(set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor area eq_refl).
refine(proj1(Yibl en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v(fun _ _=>False)area Ge Ce Cell Buf Key Member De M Tab K V Fit _ ltac:(intros;contradiction)ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction)Eval)).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W).
- exact Keep.
Qed.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N)(area:word64->N->Prop).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition Yic8 {F}(s:state 64 F):=Ya6 s bs pl rows count bo arr tx log builder/\ YpG s bs pl rows count bo arr tx log buf cell directory floor area.
Lemma Yic9 {F}(s t:state 64 F):Yj t=Yj s ->Yic8 s ->Yic8 t.
Proof.
intros Frame(Group&Catalog);split.
- change(Ya6(Yj t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(Y0X s t bs pl rows count bo arr tx log buf cell directory floor area Frame Catalog).
Qed.
Local Abbreviation AtFrame:=Yic9.
Theorem YicA {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop): (forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->mapped s ->Yic8 s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr -> (forall en last v,reached opt s after_block_read en ->Yic8 en ->observe en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->Yic8 last/\observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->Yic8 t/\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yj y=Yj x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->Yic8 x ->observe x ->Ya x(strlit "addr")addr ->evaluate(YeEI block,x)=(None,y) ->Yic8 y/\observe y).
{ intros x y block Map(Tables&Catalog)SeenX Addr Mark.
destruct(Yic7 x y bs pl rows count bo arr tx log buf cell directory floor area block addr Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New&Final&Keep).
split;[exact(conj New Final)|apply(Preserve x y);[|exact SeenX]].
intros a Low Early;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;unfold YbE;right;right;right;right;right;split;reflexivity.
- unfold YD;change(w2n(n2w 88:word 64))with 88;lia. }
destruct(YaG(Yep 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Marks s u false M W Seen A Mark)as(U&SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Yoe opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YI _ _ _ _ Mark M)as Mu.
destruct(Yd3a _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yj m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt&SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yil _ _ _ _ Again);exact Key).
pose proof(YI _ _ _ _ Again Mm)as Mz.
destruct(YqK _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Mz).
destruct(YaG(YeEI true)_ en f r eq_refl Record)as(u' &Mark' &Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut&SeenU').
pose proof(eq_trans Exit(Ykz _ _ _ _ Returned))as Before.
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done&SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem YicB input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out opt s ->Yic8 s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached opt s after_block_read en ->Yic8 en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yic8 t/\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(YicA s t addr rv observe Preserve(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group&Catalog)SeenEn End Ct.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Here))as Visit.
destruct(YGE input ctxt s0 k out _ en D Out(reached_trans _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yd6P input ctxt s0 k en last lower bs pl rows count bo arr tx log builder nib v D Visit Nib Above U P Group Front End Ct').
- exact(Yibp input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor area nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem YicC input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->Yic8 s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->Yic8 en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yic8 t/\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yj y=Yj x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Out Site))as Ms.
rewrite YxI in Run,Site,Witness.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Site Here)as FullHere.
pose proof(reached_trans _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(YicB input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P Preserve(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(reached_trans _ _ _ _ _ _ Here At))Get TimeZ)as(Z&SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaG(If YrW Yg7 Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(Ykz _ _ _ _ End))as Result.
destruct(YrC _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yaq out Yg7 b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ Yg7 Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(reached_trans _ _ _ _ _ _ Out E)as Root.
pose proof(Yaa _ _ _ D)as Base.
pose proof(proj1 B)as(hp&os&fs&Ptr&Align&High&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top&Fr&Keys).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
split.
- apply(AtFrame mid t Result).
exact(Yibk b mid hp top bs pl rows count bo arr tx log buf cell directory floor area(path_mapped _ _ _ _ M Root) (proj1 B)(proj2 B)Hp Stop Al Span Domain Byte(fun a _ H=>Keep a H)Keys).
- apply(Frames mid t Result).
apply(Preserve b mid);[intros a Low Early;exact(Keep a ltac:(lia))|exact SeenB].
Qed.
Local Abbreviation Ytw:= (Yh guestFn_get_code).
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Theorem YicD input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->Yic8 s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->observe s -> (forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->Yic8 en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yic8 t/\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yj y=Yj x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YicC input ctxt s0 k out account_entry mid addr lower a observe D Out(reached_trans _ _ _ _ _ _ Site Account) (AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P Preserve(Frames s account_entry eq_refl Seen) (fun en last v At=>Witness en last v(reached_trans _ _ _ _ _ _ Account At))Get TimeMid)as(Mid&SeenMid).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Ytw,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as Before.
pose proof(reached_trans _ _ _ _ _ _ Site CodeSite)as Full.
pose proof(Yibo input ctxt s0 k out code_entry post v bs pl rows count bo arr tx log buf cell directory floor area CellFit BufFit KeyEarly ArrEnd D Out Full(proj1 Before)(proj2 Before)CodeRun)as Done.
pose proof(proj2(YeER bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out code_entry post v D Out Full(conj(proj1 Before)(YhZs _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj2 Before)))CodeRun))as Words.
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(Ykz _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
End ActiveAccountLookup.
End QcYC.
Module QcYD.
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
Import Qnx QFD QaiF QJh Qc4 QAo Qfv Qavd Qave QaY.
Import Qavf Qr5 Qcb Qcx Qas QaD QFb Qb5 Qba Qu4 Qb9 QSn QMq QQx QRc Qbw QkI Qd7 QaX Qbb QUd QG QN QT QJ QQ Qac QY Qah Qai QU Qab Qae Qaw Qan QaL QZ Qahj Qd5 QbN Qaij Qt5 Q9v Qla QcYC QxT QcY8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yh guestFn_ext_code_of).
Local Abbreviation YyN:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yml).
Theorem YicE input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan:Yin sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists ready last tx log buf directory floor,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys Yml ready/\ evaluate(Yml,ready)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ lower<=clock ready/\w2n YG<=w2n bs/\Yaj bs tx/\w2n arr+128<=floor/\ w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya6 ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YpG ready bs pl rows n bo arr tx log buf cell directory floor(plan tx) /\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\memory ready target=memory sys target.
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YeEG start sys fin true lower bo arr pl rows n bs cell rv M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&JournalName&Mid&Fresh&Rest&Time&Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
change(evaluate(YyN,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys YyN mid)in Mid.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target&Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(Yil _ _ _ _ Fresh)in Target;exact Target. }
destruct(Ycv4 input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y6U start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Mid Rest)as(vs&pc&ls&rt&ev&post&last&Args&Look&Visit&Call&Next&Tail&Frame&Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in*end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(Yo3 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(YwG input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshSite:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YSp true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
pose proof(YhaK start sys mid lower bs pl rows n bo arr tx log buf cell directory floor plan SeedArea M Base FreshSite U P ltac:(lia)Fresh S Group Catalog)as Before.
assert(FreshWord:memory mid target=memory sys target).
{ apply(YeEV start sys mid lower bs pl rows n bo arr M Base FreshSite U P ltac:(lia) (proj1(proj2(proj2 S)))Fresh).
- exact TargetLow.
- lia. }
assert(Observed: (Ya6 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YpG post bs pl rows n bo arr tx log buf cell directory floor(plan tx)) /\memory post target=memory sys target).
{ refine(YicD bs pl rows n bo arr tx log buf cell directory floor(plan tx)CellFit BufFit ltac:(lia)KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out(reached_trans _ _ _ _ _ _ Site Visit) (Yic9 bs pl rows n bo arr tx log buf cell directory floor(plan tx)mid ent eq_refl(conj Group Before))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(hp&os&fs&Hp&_&High&BsFit&TxFit&_).
exact(eq_trans(YeEW input ctxt s0 k sys u finish hp target lower res D At(reached_trans _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done&SeenPost).
exists ready,last,tx,log,buf,directory,floor;split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n YG<=w2n bs)by lia.
assert(Order:Yaj bs tx)by(unfold Yaj;lia).
destruct(Yic9 bs pl rows n bo arr tx log buf cell directory floor(plan tx)post ready eq_refl Done)as(Tables&Final).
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
Theorem YicF input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan:Yin sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists wrapper last msg tx log buf directory floor fence first,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys Yh5 wrapper/\ evaluate(Yh5,wrapper)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ lower<=clock wrapper/\Ya wrapper(strlit "m")msg/\ w2n YG<=w2n bs/\Yaj bs tx/\ w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\ Ya6 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ Ydg wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YpG wrapper bs pl rows n bo arr tx log buf cell directory floor(plan tx) /\ Yan wrapper msg 152 first/\ system_builder_geometry sys bs tx arr buf floor/\ exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yl wrapper msg 24=Word target/\memory wrapper target=memory sys target.
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YicE input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan SeedArea D Out Site U P Cut Run S CellFit)as(ready&extlast&tx&log&buf&directory&floor&JournalName&Ready&Ext&Exit&Cl&_&Front&KeyOrder&Floor&ArrBuf&Align&BufFit&Group&Catalog&Builder&target&Origin&TargetLow&TargetNear&TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd6U YIB Yml Yh5 ready extlast rv returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdD _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(reached_trans _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&_).
destruct(Y28 sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd6Y start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(YcyA input ctxt s0 k wrapper msg lower D Full U P Time Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yn in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbH _ _ _ _ From).
pose proof(QUd.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YKc _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
destruct(Yibk ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor(plan tx)Mr Group Catalog Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup&WCatalog).
pose proof(YcyF ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next Group Ptr LowMsg Dom Byte Keep(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(YdXx _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(parent&Self&Path).
pose proof(Ycu4 sys parent(proj1 Ms)Self)as<-.
assert(Target:Ya wrapper(strlit "target")target).
{ unfold Ya;rewrite(YnB _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(YdZl start wrapper msg target lower M Base Full U P Time Name Target)as Address.
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split;[exact JournalName|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
End QcYD.
Module QcYE.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Base Classical.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import words alignment.
Import panLang.
Import Qcx QaD QDF Qb5 Qas QZ Qm6 QU Qaa Qah QUd QaL QaX QaM QQ Qkf Qg6 QaH Qacp QqE QDS Qgk Qof QbB QBI QyH Qac Qai Qavj Q6W Qaf QJ Qab QxT QcY8 Qdw QfF QY QN QG Qez Qae Qby Qbb Qad Qvl QER QZ6 Qac9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YicG {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor msg fence first area owns: (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaV s bs tx msg fence first owns ->YpG s bs pl rows n bo arr tx log buf cell directory floor area ->table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaV t bs tx msg fence first owns/\ YpG t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros Cover M Tables Catalog[Old Top Align Span Bs Ts Dom Byte Keep]Accounts Index.
split.
- exact(YJ2 s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(YpP s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(Yibk s t hp top bs pl rows n bo arr tx log buf cell directory floor area M Group Catalog Old Top Align Span Dom Byte(fun a _=>Keep a)_)).
intros k[<-|[<-|[<-|[<-|[]]]]];assumption.
Qed.
Theorem YicH input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached QG.entry_call start Ycq s ->Ya s(strlit "msg")msg ->YhR s msg te ->YaV s bs tx msg fence first owns ->YgJ s msg bs ->YpG s bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(Ycq,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycq s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yj t=Yj last/\ (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\ Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\ opened_child_layout after frame/\Ynz after frame/\Yl after frame 112=panSem.Word msg/\ YhR after msg te/\YdH after frame msg/\YgJ after msg bs/\ Ya6 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YaV after bs tx msg fence first owns/\ YpG after bs pl rows n bo arr tx log buf cell directory floor area/\ (Yan s msg 152 first ->Yan after msg 152 first) /\ (forall i,i<=168 ->Yl after msg i=Yl s msg i) /\ (forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
pose proof(YpP s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(YC8 s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YeEg input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)D U P Site Name Empty Group Run Time)as(after&last&At&Body&Exit&Cur& (Child&Message) &Layout&Packet&Field&Env&Active&hp&Frame&Keys&Handles).
pose proof(YRW s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(Y4C s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;cbn;tauto).
pose proof(YicG s after hp hp bs pl rows n bo arr tx log buf cell directory floor msg fence first area owns Cover Ms Tables Catalog Frame Account Index)as Owned.
destruct Frame as[Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:Yan s msg 152 first ->Yan after msg 152 first).
{ intros[MappedSlot W];split;[now rewrite Domain|].
unfold Yl in*;rewrite Keep;[exact W|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter&Final).
assert(MessageFields:forall i,i<=168 ->Yl after msg i=Yl s msg i).
{ intros i Offset;unfold Yl;apply Keep.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
exists after,last;split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm) (conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.
Theorem YicI input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached QG.entry_call start Ycq s ->Ya s(strlit "msg")msg ->YhR s msg te ->YaV s bs tx msg fence first owns ->YgJ s msg bs ->YpG s bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(Ycq,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycq s YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Yj t=Yj last/\ (exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\ Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\ opened_child_layout after frame/\Ynz after frame/\Yl after frame 112=panSem.Word msg/\ YhR after msg te/\YdH after frame msg/\YgJ after msg bs/\ Ya6 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YaV after bs tx msg fence first owns/\ YpG after bs pl rows n bo arr tx log buf cell directory floor area/\ (Yan s msg 152 first ->Yan after msg 152 first) /\ (forall i,i<=168 ->Yl after msg i=Yl s msg i) /\ (forall a,w2n a+8<=w2n bs ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
destruct(YicH input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns D U P Cover Site Name Empty Tables Recipient Catalog Run Time)as(after&last&At&E&Exit&Cur&Child&Msg&Layout&Packet&Slot&Env&Handle&Inputs&Group&Warm&Scans&Leaf&Fields&Keep).
exists after,last;split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp&os&fs&ws&_&_&_&L&R&Fence&_);intros a Bound;apply Keep;lia.
Qed.
Theorem YicJ {F}(en ret:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg ptr out area:mapped en ->Ya en(strlit "msg")msg ->Yqk en msg ->Yl en msg 24=Word ptr ->sourceBase<=w2n ptr ->Ya6 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->YpG en bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(Ybk,en)=(Some(panSem.Return(ValWord out)),ret) ->exists entry mid frame hp stop,reached Ybk en Ycq entry/\evaluate(Ycq,entry)=(Some(panSem.Return(ValWord frame)),mid) /\ Ya entry(strlit "msg")msg/\table_heap_frame en entry hp stop/\ Ya6 entry bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YpG entry bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros M Msg Reg Cell Low G C Run;pose proof(proj1 M)as Code.
destruct(Yhh _ _ _ _(proj1 Ysu)_ _ _ _ _(reached_root Ybk en)Run)as(route&last&Path&Visit&_&RouteRun).
pose proof(Y9w _ _ _ _ _ Path)as Steps.
change(follows_route YpR YhO en Yd9 route)in Steps.
destruct(YTc en route Yd9 msg ptr Code Msg Reg Cell Steps)as(_&Arg&Read&_).
destruct(ProofBatch0056.Qac9.Yd6e route last _ msg Arg(YN _ _ Code _ _ Visit) (YczF route last msg ptr _ Arg Read Low RouteRun)RouteRun)as(entry&mid&packet&frame&_&At&Body&Frame&Message).
pose proof(reached_trans _ _ _ _ _ _ Visit At)as Full.
destruct Reg as(hp&fp&sp&Arena&Ord&Fit).
destruct(YN5 en route Yd9 hp fp sp Code Arena Ord Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yac hp(n2w 96))in*.
assert(Hp:Yn en hp)by exact(proj1 Arena).
assert(Top:Yn entry stop)by(change(Yn(Yj entry)stop);rewrite Frame;exact(proj1 Ptrs)).
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n hp<=w2n stop<=w2n Yy)by(change(w2n stop<=w2n Yy)in Max;lia).
assert(Dom:memaddrs entry=memaddrs en)by exact(YbH _ _ _ _ Full).
pose proof(QUd.reached_byte_order _ _ _ _ Full)as Byte.
assert(Words:forall a,w2n a+8<=w2n hp ->memory entry a=memory en a).
{ intros a End;change(memory(Yj entry)a=memory en a);rewrite Frame;exact(Keep a End). }
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(Yj entry))key=FLOOKUP(globals en)key);rewrite Frame.
exact(YCm key(Reflected key In)en route Yd9 hp fp sp Code Arena Ord Steps). }
pose proof(Yibk en entry hp stop bs pl rows n bo arr tx log buf cell directory floor area M G C Hp Top Align Bound Dom Byte(fun a _ H=>Words a H)Keys)as Done.
assert(Fr:table_heap_frame en entry hp stop).
{ constructor;try assumption;[apply Keys;left;reflexivity|apply Keys;right;left;reflexivity]. }
exists entry,mid,frame,hp,stop;exact(conj Full(conj Body(conj Message(conj Fr Done)))).
Qed.
End QcYE.
Module QcYF.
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
Import Q9v Qcb Qas Qqs QBu QaH Qgi QcZ Qfv Qb9 Qai Qab QU QN QT QJ QQ QG Qac QY Qah Qaw Qby QbX Qt5 QcYD QawA Qla QxT QcYE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YicK input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv process tx dir plan:Yin sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Ycq process ->FLOOKUP(globals process)(strlit "ts")=Some(ValWord tx) ->FLOOKUP(globals process)(strlit "bal_accounts")=Some(ValWord dir) ->Ydp process dir(plan tx).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit Hit Ts Accounts.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as At.
destruct(YicF input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan SeedArea D Out Site U P Cut Run S CellFit)as(call&end_&msg&owner&log&buf&directory&floor&fence&first&JournalName&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(reached_trans _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YKb start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(YfI val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
destruct(YicJ wrapper returned bs pl rows n bo arr owner log buf cell directory floor msg ptr packet(plan owner)Mw Message Region Field Lo G(Y0X call wrapper bs pl rows n bo arr owner log buf cell directory floor _ eq_refl C)R)as(en&mid&frame&hp&top&Seen&_&_&_&Tables&Scan).
assert(en=process)by exact(YeFI sys en process(proj1(path_mapped _ _ _ _ M At)) (reached_trans _ _ _ _ _ _ E Seen)Hit).
subst en.
destruct Tables as(_&_&_&_&_&_&_&_&_&T&_).
rewrite Ts in T;injection T as<-.
destruct Scan as(h&parts&records&zones&Dir&_&_&_&_&_&Reads).
pose proof(proj1(proj2 Dir))as Name;rewrite Accounts in Name;injection Name as<-.
exists h,parts,records,zones;auto.
Qed.
End QcYF.
Module QcYG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qb9 Qas QT Qcb Qb3 QpM Qah Qb5i QQ QaH Qac Qai Qaf QboR QJ Qab QcYB QfF QY QN QG Qavg Qby QYM QcYF Qla QvB QcYE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YicL input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction dir plan:Yin sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->FLOOKUP(globals x)(strlit "bal_accounts")=Some(ValWord dir) ->Ydp x dir(plan transaction).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit X Tx Ac.
pose proof(YeEa input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yaq out Ycq process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))by(intros p u0 f args b ls sh C0 S0 A E B Arenas;exact(U p u0 f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag u0 sp fp S0 B;exact(P tag u0 sp fp S0 ltac:(lia))).
pose proof Warm as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts0&_).
pose proof C as(_&_&_&_& (_&Account&_) &_).
pose proof(YicK input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv process tx directory plan SeedArea D Out Site U P Cut Run S CellFit Body Ts0 Account)as Lim.
pose proof(history_scan_region process bs pl rows n bo arr tx log buf cell directory floor _(YU4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ C)Lim)as Tight.
destruct(YicI input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(plan tx)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs Tight Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as AtTail.
assert(x=after).
{ apply(YQe sys x after(YN _ _(proj1 Mo)_ _ Site)).
- exact(reached_trans _ _ _ _ _ _ X(YrU x)).
- exact(reached_trans _ _ _ _ _ _ AtTail(YrU after)). }
subst x.
pose proof Wa as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
rewrite Ts in Tx;injection Tx as<-.
destruct Ca as(h&parts&records&zones&Dir&_&_&_&_&_&Reads).
pose proof(proj1(proj2 Dir))as NameAfter;rewrite Ac in NameAfter;injection NameAfter as<-.
exists h,parts,records,zones;auto.
Qed.
End QcYG.
Module QcYH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qb9 QDF Qb5 Qas QZ QT Qm6 Qcb Qaw Qb3 Qaa QpM Qah Qb5i QUd QaL QQ QaH Qdg QBU Qac Qai Qig Qavk Qaf QboR QJ QaU Qab Qaj QcYB QfF QY QN Qln QG Qavg Qae Qby Qbb QYM QcYG Qla Qe9 QvB QcY9 QcYE QlT QdO.
Open Scope N_scope.
Lemma YicM {F}(s:state 64 F)bo arr pl rows n bs cell:YbR s bo arr pl rows n bs cell ->Yin s(Yc0(fun _ _=>True)).
Proof.
intros S hp dir H A.
destruct(YhaJ s bo arr pl rows n bs cell S hp dir H A)as(h&ps&rs&zs&D&B&I&Lists).
exists h,ps,rs,zs;split;[exact D|split].
- intros b len J;exact(conj(B b len J)Logic.I).
- split;[intros r N R b len J;exact(conj(I r N R b len J)Logic.I)|].
intros ad A0 k;exact(YEL s(YSW hp) (Yc0(fun _ _=>True)hp)ad _ _(fun b len P=>conj P Logic.I) (Lists ad A0 k)).
Qed.
Lemma YicN {F}(s:state 64 F)dir tx area:Ydp s dir(Yc0 area tx) ->YAP s dir(w2n tx).
Proof.
intros(h&ps&rs&zs&D&B&I&_);exists h,ps,rs,zs;split;[exact D|split].
- intros b len J;exact(proj1(B b len J)).
- intros r N R b len J;exact(proj1(I r N R b len J)).
Qed.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem YicO input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v area:Yin sys(Yc0 area) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->reached preparation x Ya4 depth ->Yx depth=Yx x ->reached Ya4 depth YaN dispatch ->Yj dispatch=Yj depth ->evaluate(YaN,dispatch)=(Some(panSem.Return v),ended) ->YMJ dispatch ended transaction/\ (forall directory,FLOOKUP(globals ended)(strlit "bal_accounts")=Some(ValWord directory) ->Ydp ended directory(Yc0 area transaction)).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval.
pose proof(YeEa input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yaq out Ycq process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))by(intros p u0 f args b ls sh C0 S0 A E B Arenas;exact(U p u0 f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag u0 sp fp S0 B;exact(P tag u0 sp fp S0 ltac:(lia))).
destruct(YeEi input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as AtTail.
assert(x=after).
{ apply(YQe sys x after(YN _ _(proj1 Mo)_ _ Site)).
- exact(reached_trans _ _ _ _ _ _ X(YrU x)).
- exact(reached_trans _ _ _ _ _ _ AtTail(YrU after)). }
subst x.
pose proof Wa as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
rewrite Ts in Tx;injection Tx as<-.
pose proof Ca as(_&_&_&_& (_&Ac&_) &_).
pose proof(YicL input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx directory(Yc0 area)SeedArea D Out Site U P Cut Run S CellFit AtTail Ts Ac)as Lim.
pose proof(history_scan_region after bs pl rows n bo arr tx log buf cell directory floor _(YU4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ca)Lim)as Tight.
pose proof(YrU after)as Prep.
pose proof(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Depth DepthDispatch))as Dispatch.
pose proof S as(_&_&_&hp&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(DispatchTime:lower<=clock ended).
{ pose proof(YaP _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(YaP _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.
pose proof(reached_trans _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->YgY dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(YaP _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(YvO start after depth dispatch lower child _ M(Yaa _ _ _ D)Un Pn(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ After Prep))ltac:(lia)Layout Depth DepthData DepthDispatch).
destruct(Yuu child(proj1 Layout))as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168(N.le_refl _))as SlotOrder.
pose proof(path_mapped _ _ _ _ Ma(reached_trans _ _ _ _ _ _ Prep Depth))as Md.
pose proof(f_equal fst DepthData:memory depth=memory after)as Mem.
pose proof(f_equal snd DepthData:globals depth=globals after)as Globals.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(rewrite Globals;exact(proj1(proj2 Layout))).
assert(L:Yl depth child 112=Word msg)by(unfold Yl;now rewrite Mem).
pose proof Wa as(hp0&old&fresh&warm&Ptr&Ali&Hi&_).
assert(Top:Yn depth hp0)by(unfold Yn;now rewrite Globals).
pose proof(YbH _ _ _ _ Depth)as Domain.
pose proof(QUd.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Fr:table_heap_frame after depth hp0 hp0).
{ constructor;try assumption;try now rewrite Globals.
- exact(conj(N.le_refl _)Hi).
- intros;now rewrite Mem. }
pose proof(YicG after depth hp0 hp0 bs pl rows n bo arr tx log buf cell directory floor msg fence first(Yc0 area tx)owns Cover Ma Wa Tight Fr(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals) (f_equal(fun g=>FLOOKUP g(Yag false))Globals))as Kept.
destruct(Yibs bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(Yc0 area tx)depth dispatch DispatchFrame Kept)as(WarmE&Bound).
assert(Ready:YgJ dispatch msg bs).
{ change(YgJ(Yj dispatch)msg bs);rewrite DispatchFrame;change(YgJ depth msg bs).
unfold YgJ,Yl in Recipient|-*;now rewrite Mem. }
assert(WarmHandle:YdH dispatch child msg).
{ change(YdH(Yj dispatch)child msg);rewrite DispatchFrame;change(YdH depth child msg).
unfold YdH,Yl in Handle|-*;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yj dispatch))(strlit "ev")=Some(ValWord child));now rewrite DispatchFrame).
assert(Dl:Yl dispatch child 112=Word msg)by(change(Yl(Yj dispatch)child 112=Word msg);now rewrite DispatchFrame).
assert(Slot:Yan dispatch msg 152 first).
{ change(Yan(Yj dispatch)msg 152 first);rewrite DispatchFrame.
change(Yan depth msg 152 first).
destruct(FirstChild First)as[Dm F'];split;[now rewrite Domain|unfold Yl in F'|-*;now rewrite Mem]. }
destruct(Yic6 area input ctxt s0 k out sys dispatch ended v child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns D Out(reached_trans _ _ _ _ _ _ After Dispatch)Site AtDispatch ltac:(rewrite Run;exact Cut) (proj1 Layout)De Dl Ready WarmHandle SlotOrder Order ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)Cover WarmE Bound Slot U P Eval DispatchTime)as(Keep&h&endParts&endRecords&endZones&Dir&_&_&_&_&_&Reads).
split;[exact Keep|intros d A].
pose proof(proj1(proj2 Dir))as Account;rewrite A in Account;injection Account as<-.
exists h,endParts,endRecords,endZones;auto.
Qed.
Theorem YicP input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->reached preparation x Ya4 depth ->Yx depth=Yx x ->reached Ya4 depth YaN dispatch ->Yj dispatch=Yj depth ->evaluate(YaN,dispatch)=(Some(panSem.Return v),ended) ->YMJ dispatch ended transaction.
Proof.
intros D start Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval.
exact(proj1(YicO input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v _(YicM sys bo arr pl rows n bs cell S)D Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval)).
Qed.
End QcYH.
Module QcYI.
Import Q6T QBj QpH.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import HostMemory.
Import Qbmi FrameIterationWork Qa3 Qdc Qbp QaP QaH QJ QcXD QfF QN.
Import QgQ Qab Qoo Qat QmH QcY4 Qup Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q7R.
  End QcYI.
Module QcYJ.
Import Qm2.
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
Import QaD QfL QcD Qb55 QbZ Qup Qas Qdv QUD QBm Qa3 QaE Qbp QaP QQ QaH QJ Qab Qd3 Qb9T QgQ QfI QcSf QfJ Qm2 QN Qae Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YicQ {F}(x ep:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames floor:mapped x ->YbW bs tx log bo arr floor ->Yav x ->Yf9 bs pl rows n bo arr tx log buf msg fence first x frames ->evaluate(epilogue_call,x)=(None,ep) ->Yav ep/\Yj1 ep bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ycb x ep bs tx msg fence first/\ Yk4 x ep/\YLa x ep log/\ exists ws item,Yay x ws item/\Yay ep ws item.
Proof.
intros M Bounds Links H Run.
pose proof H as(_&_&_&address&lo&prior&_& (rn&L&State) &_).
pose proof State as(_&_&_&_& (hp&os&fs&ws&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Limits) &_).
assert(Reg:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof(proj1(Limits _ _ Reg))as Low.
enough(Parts:Yav ep/\Yk4 x ep/\YLa x ep log/\Ycb x ep bs tx msg fence first).
{ destruct Parts as(Callee&High&Groups&Pass).
destruct(YiNq x ep bs pl rows n bo arr tx log buf msg fence first frames M(proj1 Bounds)Low Run High Groups Pass H)as(A&B).
exact(conj Callee(conj A(conj Pass(conj High(conj Groups B))))). }
destruct(Y9Y x ep(proj1 M)Run)as[Eq|(e&last&sw&Fe&Snap&Arg&W&Stop&Fl)].
{ split;[exact(Ycc x ep Eq Links)|].
exact(conj(Ynq x ep Eq)(conj(pass_frame x ep log Eq)(Ya0 x ep _ _ _ _ _ Eq))). }
assert(Me:mapped e)by(change(mapped(Yj e));now rewrite Fe).
destruct(YNj e last bs pl rows n bo arr tx log buf address msg fence first floor Me(Ycc x e Fe Links)Bounds(Y8G x e bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Fe(ex_intro _ rn(ex_intro _ prior(ex_intro _ L State))))W)as(_&LastLinks&High&Move&Groups).
split;[exact(Ycc last ep Fl LastLinks)|].
split;[|split].
- exact(YpL x e ep(Ynq x e Fe)(YpL e last ep High(Ynq last ep Fl))).
- apply(YesH x last ep log Fl).
intros b len extra A B Fit G.
destruct(Groups b len extra A B ltac:(intros p P;apply(Fit p);unfold Yn in*;rewrite(f_equal(@globals 64 F)Fe:globals e=globals x)in P;exact P) (YesE x e log b len extra Fe G))as(Next&Keep).
split;[exact Next|intros a I;rewrite Keep by exact I;now rewrite(f_equal(@memory 64 F)Fe:memory e=memory x)].
- exact(Yfr x e ep _ _ _ _ _(Ya0 x e _ _ _ _ _ Fe) (Yfr e last ep _ _ _ _ _ Move(Ya0 last ep _ _ _ _ _ Fl))).
Qed.
Import HostMemory.
End QcYJ.
Module QcYK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qdw Qat Qae QcC.
Open Scope N_scope.
  Lemma YicR {F}(s:state 64 F)bs tx msg fence first other top(base extra:word 64->N->Prop):YaV s bs tx msg fence first base ->YaV s bs tx msg other top extra ->YaV s bs tx msg fence first(fun b len=>base b len \/extra b len).
Proof.
intros(h&os&fs&ws&H&A&Cap&BT&TF&FM&MF&FH&B&T&O&R&W&Group&ND&Bounds) (hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Bl&Tr&Wr&G&_&Fit).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Ready:forall r,List.In r((os++fs)++ws) ->YaB s hp r).
{ intros r I;exact(proj1(proj1 Group r I)). }
assert(Live:forall r,List.In r((old++fresh)++warm) ->YaB s hp r)by(intros r I;exact(proj1(proj1 G r I))).
assert(E:os=old).
{ refine(Yv9 s hp hp _ _ _ _ O Bl _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now left. }
assert(Fresh:fs=fresh).
{ refine(Yv9 s hp hp _ _ _ _ R Tr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now right. }
assert(Warm:ws=warm).
{ refine(Yv9 s hp hp _ _ _ _ W Wr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;now right. }
subst old fresh warm.
exists hp,os,fs,ws;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;split;[exact(proj1(proj1 Group r I))|].
intros b len c k[X|Y];[exact(proj2(proj1 Group r I)b len c k X)|exact(proj2(proj1 G r I)b len c k Y)].
- intros b len[X|Y];[exact(Bounds b len X)|exact(Fit b len Y)].
Qed.
End QcYK.
Module QcYL.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QnY Qhe QZ Qag Qch Q2D Qacr QacZ Qaa Qap QQF QQ Qai Qig Qaf QJ Qdw QY QN Qat QG Qo3 Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YicS {F}(s t:state 64 F)tx bs world item:YbY s tx world item ->Ycm s world bs ->w2n bs<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") -> (forall a,w2n world<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a) ->YbY t tx world item/\Ycm t world bs.
Proof.
intros C(lo&hi&Min&Forest)Low D B W Keep.
split;[exact(YA4 s t tx tx world item C(N.le_refl _)D B W Keep)|].
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
destruct C as(_& (_&Slot) &_&Room&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Room).
intros;apply Keep;lia.
Qed.
Lemma YicT {F}(start en s t:state 64 F)lower child bs tx msg fence first(owns:word 64->N->Prop)rv world item:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaN en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yer child ->YH child ->Yl en child 112=panSem.Word msg ->reached YaN en Ygq s ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->YbY s tx world item ->Ycm s world bs ->evaluate(Ygq,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YaV t bs tx msg fence first owns/\YbY t tx world item/\Ycm t world bs.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G C Place Run Time.
split;[exact(Yd7d start en s t lower child bs tx msg fence first owns rv M B U P Root Ev Cells Fr Link At Reg G Run Time)|].
destruct G as(h&_&_&_&_&_&Max&BT&TF&FM&MF&FH&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(YicS s t tx bs world item C Place ltac:(lia)D Byte _ _).
- exact(Yao _ _(proj1 decoder_keeps_ws) (Ygq,s) (YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root At))ltac:(vm_compute;reflexivity)_ t Run).
- intros a _ End;change(w2n h<=scratchStart)in Max.
refine(YVG start en s t lower child msg rv a M B U P Root Ev Cells Fr Link At ltac:(lia)_ _ Run Time);intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt h);lia);lia.
Qed.
End QcYL.
Module QcYM.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qml Qhe QT Qaa QbQ QaG Qah Qg4 QbP QX2 QQ QaH QDS Qac Qai QboP Qd8 Q6W QJ Qab QcYL Qdw QboD Qck QY QN QG QfP Qae Qcr.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yi.
Theorem YicU input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ycj s ->lower<=clock s ->YF s child ->YaV s bs tx msg fence first(YnU ws item bs pl rows n bo arr tx log builder fence first) ->YkC s child ->Ycm s ws bs ->YbY s tx ws item ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord child)),t) ->exists en mid rv head last out,reached Ycj s(Yh guestFn_frame_start)en/\ evaluate(Yh guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\ reached Ycj s driver head/\ evaluate(driver,head)=(Some(panSem.Return out),last) /\Yj t=Yj last/\ YaV head bs tx msg fence first(YnU ws item bs pl rows n bo arr tx log builder fence first) /\ YbY head tx ws item/\Ycm head ws bs.
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache Run.
set(owns:=YnU ws item bs pl rows n bo arr tx log builder fence first).
assert(Tables:Ydg s bs pl rows n bo arr tx log builder msg fence first).
{ exact(YC8 s bs tx msg fence first owns(YS bs pl rows n bo arr tx log builder fence first)(fun _ _ W=>or_introl W)Own). }
destruct(Yd91 input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first D Prior Saved Site Time Active Tables Run)as(en&mid&rv&head&last&out&Entry&Start&Body&Driver&Head&Drive&End&Live).
destruct(Y0a input ctxt s0 k lower s child D Prior Saved Site Time Active)as(rec&Frame&Cur&Floor&Gap).
assert(Map:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ _ D)]. }
pose proof(reached_trans _ _ _ _ _ _ Site Entry)as At.
assert(Empty:empty_word en).
{ exact(Ye8 input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en(strlit "evm_empty")D At ltac:(cbn;auto)). }
pose proof(f_equal(@globals _ _)Start:globals en=globals s)as Gl.
assert(Ev:YF en child)by(unfold YF;now rewrite Gl).
assert(Rec:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl.
assert(Q:YkC en child)by(change(YkC(Yj en)child);now rewrite Start).
pose proof Own as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&_).
assert(Bound:w2n tx<=scratchStart)by(change(w2n hp<=scratchStart)in Hi;lia).
pose proof(path_mapped _ _ _ _ Map At)as M.
destruct(Ygzk en mid child rec rv tx ws item M Empty Ev Rec Frame Floor Gap Q Bound(YgzR s en tx ws item Start Cache)Body)as(Cached&_&Words).
exists en,mid,rv,head,last,out;split;[exact Entry|split;[exact Body|split;[exact Driver|split;[exact Drive|split;[exact End|]]]]].
change(YaV(Yj head)bs tx msg fence first owns/\ YbY(Yj head)tx ws item/\Ycm(Yj head)ws bs).
rewrite Head.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Ge:YaV en bs tx msg fence first owns)by(change(YaV(Yj en)bs tx msg fence first owns);rewrite Start;exact Own).
assert(He:Yn en hp)by(unfold Yn;rewrite Gl;exact Hp).
split.
- destruct(Yd8z en mid child rec rv M Empty Ev Rec Frame Gap Q Body)as(Keys&Keep).
change(YaV mid bs tx msg fence first owns).
apply(YJ2 en mid bs tx msg fence first owns hp hp Ge He);try assumption.
+unfold Yn;rewrite Keys by(cbn;tauto);exact He.
+lia.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros a Limit;apply Keep;destruct Frame as(_&Top&_);change(w2n child+280<=2965299200)in Top.
change(w2n hp<=scratchStart)in Hi;split.
*intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
*intro Eq;subst a;rewrite Yq in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[exact Cached|].
assert(Pe:Ycm en ws bs)by(change(Ycm(Yj en)ws bs);now rewrite Start).
pose proof(YgzR s en tx ws item Start Cache)as Ce.
refine(proj2(YicS en mid tx bs ws item Ce Pe ltac:(lia)Dom Byte _(fun a _=>Words a))).
now rewrite(proj1 Cached),(proj1 Ce).
Qed.
End QcYM.
Module QcYN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qml QcD Qju Qhe Qas QZ QQf Qba Qb7 Qdw Qau Qat Qaz QcC Qcr.
Open Scope N_scope.
Lemma YicV {F}(head:state 64 F)world item kb bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in let s:=Ydf head in YaV head bs tx msg fence first(YnU world item bs pl rows n bo arr tx log builder fence first) ->YbY head tx world item ->Ycm head world bs ->sourceBase<=w2n world ->w2n kb+32<=w2n world ->Yaj bs tx -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YbV s world item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder s Group Cache Place Base Small(Lo&Hi)Gap.
assert(Post:YaV s bs tx msg fence first(YnU world item bs pl rows n bo arr tx log builder fence first)).
{ exact(Yd4A head s bs pl rows n bo arr tx log builder msg fence first _(fun _ _ W=>or_introl W)Group eq_refl eq_refl eq_refl). }
pose proof Post as(h&old&fresh&warm&Ptr&Al&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&Wr&G&ND&Bounds).
pose proof Cache as(_& (_&Slot) &_&Room&R).
destruct Place as(_&_&_&tab&_&_&_&_&Eq&End&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
apply(YRo s world item kb bs pl rows n bo arr tx log builder msg fence first).
- exists h;refine(conj Ptr(conj Al(conj Cap(conj Base _)))).
exact(Yjd head s tx h world item Cache ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- intros b len J;unfold YU;destruct J as[(-> & ->)|Seg];[lia|].
pose proof(Gap b len Seg);lia.
- intros b len J;unfold YU;destruct J as[(-> & ->)|Seg];[lia|].
pose proof(YtX head tx item b len(YaQ _ _ _ R)Seg);lia.
- exists h,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj _(conj ND Bounds))))))))))))))).
split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(Ready&Apart).
exact(conj(YaQ _ _ _ Ready)Apart).
Qed.
End QcYN.
Module QcYO.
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
Import QbV Qml Qhe Q8h Qas QzU QbJ QaE Qba Qb7 Qd3 QfJ QcTa QcYN Qdw Qb0 Qau Qat Qaz Qcr.
Open Scope N_scope.
Import ListNotations.
Theorem YicW {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first world item address:let s:=Ydf head in Yoy s ->YJF head ->YaV head bs tx msg fence first(YnU world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) ->YbY head tx world item ->Ycm head world bs ->sourceBase<=w2n world ->Yaj bs tx -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YuW bs tx msg item -> (forall b len,YV item b len ->YU log YP b len) ->w2n log<=w2n tx ->Yks s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->forall ev rec tail,YaC s ev rec tail ->Yf9 bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail).
Proof.
intros s Root Fields Group Cache Place Base Order Gap Records Journal End Live ev rec tail Chain.
pose proof(YicV head world item(n2w 0)bs pl rows n bo arr tx log buf msg fence first Group Cache Place Base ltac:(change(0+32<=w2n world);unfold sourceBase in Base;lia)Order Gap)as Prefix.
refine(YiQl head bs pl rows n bo arr tx log buf msg fence first world item(n2w 0)address Root Fields _ Prefix _ Records Journal End Live ev rec tail Chain).
- intros b len Seg;exact(proj2(Ydw head tx item b len(proj2(proj2(proj2(proj2 Cache))))Seg)).
- exact Place.
Qed.
End QcYO.
Module QcYP.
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
Import Qml Qhe Qno Q8h Qas QZ QbJ QaG QaE QaH Qba Qb7 Qai Qd8 QJ Qab Qd3 QcYM QfJ QcYO Qdw Qck Qb0 QN Q80 Qau Qat QG Qcr.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YicX input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf msg fence first ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Ycj s ->lower<=clock s ->YF s child ->YaV s bs tx msg fence first(YnU ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) ->YkC s child ->Ycm s ws bs ->YbY s tx ws item ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord child)),t) ->sourceBase<=w2n ws ->Yaj bs tx ->YuW bs tx msg item -> (forall b len,YV item b len ->YU log YP b len) ->exists head last out,reached Ycj s driver head/\ evaluate(driver,head)=(Some(panSem.Return out),last) /\Yj t=Yj last/\ YbY head tx ws item/\ forall address,YHc head tx log address ->Yoy(Ydf head) ->YJF head ->forall ev rec tail,YaC(Ydf head)ev rec tail ->Yf9 bs pl rows n bo arr tx log buf msg fence first(Ydf head)((ev,rec)::tail).
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache Run Base Order Gaps Journal.
destruct(YicU input ctxt s0 k lower s t child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item D Prior Saved Site Time Active Own Quiet Place Cache Run)as(en&mid&rv&head&last&out&Entry&Body&Driver&Drive&End&Group&Cached&Pl).
exists head,last,out;split;[exact Driver|split;[exact Drive|split;[exact End|split;[exact Cached|]]]].
intros address Seed Root Fields ev rec tail Chain.
pose proof Cached as(_& (_&Slot) &_&Room&_).
pose proof Pl as(_&_&_&tab&_&_&_&_&Eq&Before&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(Yeuh bs pl rows n bo arr tx log buf address msg fence first(w2n tx)head _ Group(fun _ _ H=>or_introl H)ltac:(lia)Seed)as Live.
pose proof(proj1(proj2(proj2 Seed)))as Log.
exact(YicW head bs pl rows n bo arr tx log buf msg fence first ws item address Root Fields Group Cached Pl Base Order(fun b len Seg=>proj1(Gaps b len Seg))Gaps Journal ltac:(lia) (YzM bs pl rows n bo arr tx log buf address msg fence first(w2n tx)head(Ydf head)eq_refl Live)ev rec tail Chain).
Qed.
End QcYP.
Module Q4d.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaD Qml Qju Qdw QaJ QaR Qyq Qae QcC.
Open Scope N_scope.
  Lemma YicY {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:Ydg s bs pl rows n bo arr tx log builder msg fence first ->Y7 s bs tx msg fence first owns ->YaV s bs tx msg fence first owns.
Proof.
intros(h&os&fs&ws&H&_&_&_&_&_&_&_&_&_&O&R&W&Group&_) (hp&old&fresh&warm&Ptr&Al&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&Wr&G&ND&Bounds).
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Ready:forall r,List.In r((os++fs)++ws) ->Ybl s hp r).
{ intros r I;exact(YaQ s hp r(proj1(proj1 Group r I))). }
assert(Live:forall r,List.In r((old++fresh)++warm) ->Ybl s hp r)by(intros r I;exact(proj1(proj1 G r I))).
assert(E:os=old).
{ refine(YtW s hp hp _ _ _ _ O Bl _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now left. }
assert(Fresh:fs=fresh).
{ refine(YtW s hp hp _ _ _ _ R Tr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now right. }
assert(Warm:ws=warm).
{ refine(YtW s hp hp _ _ _ _ W Wr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;now right. }
subst os fs ws.
exists hp,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj _(conj ND Bounds))))))))))))))).
split;[|exact(proj2 G)].
intros r I;exact(conj(proj1(proj1 Group r I))(proj2(proj1 G r I))).
Qed.
Lemma YicZ {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first world item kb:Ydg s bs pl rows n bo arr tx log builder msg fence first ->YbV s world item kb bs pl rows n bo arr tx log builder msg fence first ->YaV s bs tx msg fence first(YnU world item bs pl rows n bo arr tx log builder fence first).
Proof.
intros Active Prefix.
exact(YicY s bs pl rows n bo arr tx log builder msg fence first _ Active(YG4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix)).
Qed.
End Q4d.
Module QcYQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeO QcH QcD QnY Qhe Qas QZ Qag QU Qc2 QQ QK0 QbO Qab QN Qau Qat Qo3 QlC QaT Qae QbE Qa0 Qcr.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import Qrz Qbm QT.
Definition Yica {F}(s t:state 64 F):=evaluate(Yep 8 "addr",s)=(None,t) \/exists ret,evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t).
  Definition Yicb(bs addr:word 64)(extra:word 64->N->Prop):= (96<=w2n addr/\w2n addr+20<=w2n bs) \/ (w2n addr+20<=dimword 64/\ forall x,YcI addr 20 x ->exists b l,extra b l/\YD b l x).
Section Reserve.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (YdP(YbE bs pl rows n log bo arr builder tx)tx).
Local Abbreviation all_regions:= (fun b k=>regular b k \/extra b k).
Local Abbreviation layout:= (YcQ bs pl rows n bo arr tx log buf).
Lemma Yicc(s:state 64 F):layout extra s ->layout all_regions s.
Proof.
intros(G&Fit&Apart);split;[exact G|split].
- destruct G as(h&_&_&P&_&_&_&_&_&_&_&_&_&_&Bound).
intros hp H b k[R|X];[|exact(Fit hp H b k X)].
unfold Yn in H;rewrite P in H;injection H as<-;exact(Bound b k R).
- intros hp old fresh H Bl Tr Gr r I b k c l[R|X];[exact(proj2(proj1 Gr r I)b k c l R)|exact(Apart hp old fresh H Bl Tr Gr r I b k c l X)].
Qed.
Lemma Yicd(s t:state 64 F)addr:mapped s ->layout extra s ->Yicb bs addr extra ->Ya s(strlit "addr")addr ->Yica s t ->layout extra t/\Ycf all_regions s t.
Proof.
intros M Layout Query Addr Run.
pose proof(proj1 Layout)as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
assert(Site:exists(block:bool)row tab en fin rv,List.In row(if block then block_rows++[YaL]else tx_rows) /\ record_key_size row=20/\Yl s(if block then bs else tx)(record_offset row)=Word tab/\ Ya en(strlit "t")tab/\Ya en(strlit "key")addr/\Ya en(strlit "value")(n2w 1) /\ Yj en=Yj s/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\ Yj t=Yj fin).
{ destruct Run as[TxRun|(ret&BlockRun)].
- set(row:=Build_record_table 8 20 24 32).
assert(Member:List.In row tx_rows)by(left;reflexivity).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t 8 "addr" tx(Yo item)addr(proj1 M)Ts Slot Addr TxRun)as(en&fin&rv&E).
exists false,row,(Yo item),en,fin,rv;exact(conj Member(conj eq_refl(conj(proj2 Slot)E))).
- assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old YaL Block Member)as(pre&item&post&_& (Slot&_)).
destruct(Yp7 s t bs(Yo item)ret(proj1 M)Bs Slot BlockRun)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
exists true,YaL,(Yo item),en,fin,rv.
exact(conj Member(conj eq_refl(conj(proj2 Slot)(conj T(conj K(conj V(conj Entry(conj Body Exit)))))))). }
destruct Site as(block&row&tab&en&fin&rv&Member&Width&Slot&T&K&V&Entry&Body&Exit).
assert(Ge:layout all_regions en).
{ change(layout all_regions(Yj en));rewrite Entry;exact(Yicc s Layout). }
assert(Se:Yl en(if block then bs else tx)(record_offset row)=Word tab)by(change(Yl(Yj en)(if block then bs else tx)(record_offset row)=Word tab);rewrite Entry;exact Slot).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Room:w2n addr+20<=dimword 64)by(destruct Query as[[_ U]|[U _]];lia).
assert(Cover:forall x,YcI addr 20 x ->exists b l,all_regions b l/\YD b l x).
{ intros x Q;destruct Query as[(Low&High)|(_&Extra)].
2:{ destruct(Extra x Q)as(b&l&R&C);exists b,l;exact(conj(or_intror R)C). }
destruct(Yzg bs pl rows n log bo arr builder tx addr 20 Low High Fit x Q)as(b&l&R&C).
exists b,l;exact(conj(or_introl R)C). }
destruct(YeYb bs pl rows n bo arr tx log buf all_regions en fin block row tab addr(n2w 1)rv Ge Member Se Me T K V ltac:(rewrite Width;lia)ltac:(rewrite Width;exact Cover)Body)as(Done&Words).
- split.
+change(layout extra(Yj t));rewrite Exit.
destruct Done as(G&Range&Away);split;[exact G|split].
*intros h P b l X;exact(Range h P b l(or_intror X)).
*intros h os fs P Bl Tr Group r I b l c k X;exact(Away h os fs P Bl Tr Group r I b l c k(or_intror X)).
+intros b len a O C;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Reserve.
Lemma Yice {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws item addr(extra:word 64->N->Prop): (forall b len,YoH ws item b len ->extra b len) ->mapped s ->YcQ bs pl rows n bo arr tx log buf extra s ->YbY s tx ws item ->Ycm s ws bs ->Yicb bs addr extra ->Ya s(strlit "addr")addr ->Yica s t ->YcQ bs pl rows n bo arr tx log buf extra t/\ YbY t tx ws item/\Ycm t ws bs.
Proof.
intros Incl M Layout Cache Place Query Key Run.
destruct(Yicd bs pl rows n bo arr tx log buf extra s t addr M Layout Query Key Run)as(Next&Keep).
assert(Keys:memaddrs t=memaddrs s/\be t=be s/\FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ destruct Run as[R|(ret&R)];destruct(evaluate_invariants _ _ _ _ R)as(D&_&B&_);refine(conj D(conj B _)).
- exact(Yao _ _(proj1 decoder_keeps_ws)(Yep 8 "addr",s)(proj1 M)ltac:(vm_compute;reflexivity)_ t R).
- exact(Yao _ _(proj1 decoder_keeps_ws)(Yh guestFn_record_pre_state_read,s)(proj1 M)ltac:(vm_compute;reflexivity)_ t R). }
destruct Keys as(Dom&Byte&Gl).
split;[exact Next|split].
- refine(Yjd s t tx tx ws item Cache(N.le_refl _)Gl Dom Byte _).
+intros p k a J C;exact(Keep p k a(or_intror(Incl _ _ J))C).
- destruct Cache as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yr7 s t ws bs lo hi(Yo item)Forest Eq Room).
pose proof(proj1(proj2 Layout))as Fit.
destruct(proj1 Layout)as(hp&_&_&Ptr&_).
pose proof(proj1(Fit hp Ptr ws 40(Incl _ _(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;right;right;right;right;right;split;reflexivity.
+unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QcYQ.
Module QZx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qcx QaD QcD Qju QnY Qhe QZ QQF QeR Qau Qat Qae Qby Qcr.
Open Scope N_scope.
Lemma Yicf {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Ydg s bs pl rows n bo arr tx log builder msg fence first ->Ya6 s bs pl rows n bo arr tx log builder.
Proof.
intros(hp&old&fresh&warm&H&Al&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&W&Group&ND&Bounds).
exists hp,old,fresh;split;[exact H|split;[exact Al|split;[exact Cap|split;[exact BT|split;[lia|]]]]].
split;[exact B|split;[exact T|split;[exact Bl|split;[exact Tr|]]]].
split;[rewrite map_app in ND;exact(NoDup_app_remove_r _ _ ND)|].
split;[|intros b k O;exact(Bounds b k(or_introl O))].
split.
- intros x X;destruct(proj1 Group x(in_or_app _ _ _(or_introl X)))as(R&Clear).
split;[exact R|intros b l c k O;exact(Clear b l c k(or_introl O))].
- intros x y X Y;apply(proj2 Group);apply in_or_app;now left.
Qed.
Lemma Yicg {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first hp stop:YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first ->table_heap_frame x y hp stop ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->YbV y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C[H Ptr Al Bounds Bs Ts D B Keep]Ws.
pose proof C as((h&H0&_&_&Low&Ready) &Apart&KeyBuf&top&old&fresh&warm&Layout&Sep).
pose proof Layout as(Ht&_&_&BT&TF&FM&MF&FH&_).
unfold Yn in H,H0,Ht;rewrite H in H0,Ht;injection H0 as<-;injection Ht as<-.
split.
+exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(Yjd x y hp stop ws item Ready(proj1 Bounds)Ws D B _).
intros base len a R W;apply Keep.
pose proof(Yl7 x hp ws item Low Ready base len R);unfold YD in W;lia.
+split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(Ysg x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Layout Ptr Al Bounds Bs Ts D B _).
intros a Cell;apply Keep;exact(YuH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.
Lemma placed_cache_frame {F}(s t:state 64 F)hp stop tx bs ws item:table_heap_frame s t hp stop ->w2n tx<=w2n hp ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YbY s tx ws item ->Ycm s ws bs ->w2n bs<=w2n tx ->YbY t tx ws item/\Ycm t ws bs.
Proof.
intros[H Ptr Al Bounds Bs Ts D B Keep]Limit W Ready(lo&hi&Min&Forest)Low.
split.
- refine(YA4 s t tx tx ws item Ready(N.le_refl _)D B W _).
intros;apply Keep;lia.
- pose proof Forest as(tab&_&_&_&_&Eq&End&_).
destruct Ready as(_& (_&Slot) &_&Room&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yr7 s t ws bs lo hi(Yo item)Forest Eq Room).
intros;apply Keep;lia.
Qed.
End QZx.
Module QcYR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaD Qas QK0 QZx Qdw Qat Qae QcC.
Open Scope N_scope.
  Lemma Yich {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first(owns:word 64->N->Prop): (forall b k,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b k ->owns b k) ->YaV s bs tx msg fence first owns ->YcQ bs pl rows n bo arr tx log buf owns s.
Proof.
intros Incl(hp&old&fresh&warm&Ptr&Al&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&Wr&G&ND&Bounds).
set(regular:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Group:Yeq s hp regular((old++fresh)++warm)).
{ split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(R&Clear).
split;[exact R|intros b k c len J;exact(Clear b k c len(Incl _ _ J))]. }
split.
- apply(Yicf s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
exists hp,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj Group(conj ND _))))))))))))))).
intros b len O;exact(Bounds b len(Incl _ _ O)).
- split.
+intros h H b len O;unfold Yn in H;rewrite Ptr in H;injection H as<-;exact(Bounds b len O).
+intros h os fs H O F' Other r I b k c len X.
assert(Sub:Yeq s hp regular(old++fresh)).
{ split.
- intros x J;apply(proj1 Group);apply in_or_app;now left.
- intros x y X0 Y;apply(proj2 Group);apply in_or_app;now left. }
destruct(Yrs s hp h bs tx _ _ old fresh os fs regular _ Bl Tr Sub O F' Other)as(<- & <-).
exact(proj2(proj1 G r(in_or_app _ _ _(or_introl I)))b k c len X).
Qed.
End QcYR.
Module QcYS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qio QcD QnY Qhe QZ QT Qag QQ QK0 Q6A QcYQ QN Qau Qat Qo3 Qaz Qcr.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Lemma Yici {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws item rv(extra:word 64->N->Prop): (forall b len,YoH ws item b len ->extra b len) ->let key:=YE bs in mapped s ->YcQ bs pl rows n bo arr tx log buf extra s ->YbY s tx ws item ->Ycm s ws bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n key+64<=w2n b) ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->YcQ bs pl rows n bo arr tx log buf extra t/\ YbY t tx ws item/\Ycm t ws bs.
Proof.
intros Incl key M Layout Cache Place Gap K Low High Run.
pose proof(Yicc bs pl rows n bo arr tx log buf extra s Layout)as Full.
destruct(YelP bs pl rows n bo arr tx log buf _ s t rv M Full(or_introl(active_key_region bs pl rows n bo arr tx log _))K Low High Run)as(Done&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- destruct Done as(G&Range&Away);split;[exact G|split].
+intros h P b l X;exact(Range h P b l(or_intror X)).
+intros h os fs P Bl Tr Group r I b l c k X;exact(Away h os fs P Bl Tr Group r I b l c k(or_intror X)).
- pose proof Cache as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
+refine(Yjd s t tx tx ws item Cache(N.le_refl _)_ Dom Byte _).
*exact(Yao _ _(proj1 decoder_keeps_ws)(Yh guestFn_get_code,s)(proj1 M)ltac:(vm_compute;reflexivity)_ t Run).
*intros b len a J C;apply(Keep b len a(or_intror(Incl _ _ J))C).
fold key;destruct C as[L R];destruct J as[(-> & ->)|Seg];[lia|specialize(Gap b len Seg);lia].
+exists lo,hi;split;[exact Min|].
apply(Yr7 s t ws bs lo hi(Yo item)Forest Eq Room).
pose proof(proj1(proj2 Layout))as Fit.
destruct(proj1 Layout)as(hp&_&_&Ptr&_).
pose proof(proj1(Fit hp Ptr ws 40(Incl _ _(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
*left;left;right;right;right;right;right;split;reflexivity.
*unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
*fold key;lia.
Qed.
End QcYS.
Module QcYT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QLb QcD QnY Qhe Qc7 Qas QZ QT Qag QQf QnM QK0 QKy Qai Qaf QJ QbR Qcw QY QN Qat QG Qo3 QcC QhW Qh9 Qcr.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem Yicj input ctxt s0 k sys s t rv lower bs pl rows n bo arr tx log buf ws item(extra:word 64->N->Prop): (forall b len,YoH ws item b len ->extra b len) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra s ->Ya1 start ws ->YbY s tx ws item ->Ycm s ws bs ->evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YcQ bs pl rows n bo arr tx log buf extra t/\ YbY t tx ws item/\Ycm t ws bs.
Proof.
intros Incl D start Sys At U P Layout(Sp&_&_&nib&K&Low)Cache Place Run Cut.
pose proof Layout as((hp&old&fresh&Ptr&Al&Hi&BT&TH&_) &Bounds&_).
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Site.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Site)as C.
pose proof(eq_trans(YjX input ctxt s0 k sys _ s D Sys At)K)as Nib.
assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a A B;apply(YkW s t a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k s t hp nib a lower rv D Site Ptr Hi B Nib ltac:(lia)ltac:(lia)U P Run Cut). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- destruct(Yie after_block_read s t(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
pose proof(Yd6Q input ctxt s0 k sys s t lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)rv D Sys At U P(proj1 Layout)ltac:(lia)Run Cut)as Group.
refine(Y3N s t bs pl rows n bo arr tx log buf _ hp next Layout Group Ptr H ltac:(lia)Dom Byte _).
intros;apply Keep;lia.
- split.
+refine(Yjd s t tx tx ws item Cache(N.le_refl _)_ Dom Byte _).
*exact(Yao _ _(proj1 decoder_keeps_ws)(after_block_read,s)C ltac:(vm_compute;reflexivity)_ t Run).
*intros b len a J[L R];pose proof(Bounds hp Ptr b len(Incl _ _ J))as(_&_&Bound).
apply Keep;[|lia]. destruct J as[(-> &_)|Seg];[lia|].
pose proof(YtX s tx item b len(YaQ _ _ _ Ready)Seg);lia.
+exists lo,hi;split;[exact Min|].
apply(Yr7 s t ws bs lo hi(Yo item)Forest Eq Room).
intros;apply Keep;lia.
Qed.
End QcYT.
Module QcYU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcD Qhe Qc7 QT QU Qah QQ QK0 Qac Qai Qkt QJ QaU QbR Qab QcYQ QcYT QY QN QG Qcr.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem Yick input ctxt s0 k sys st last lower bs pl rows n bo arr tx log buf ws item target rv(extra:word 64->N->Prop): (forall b len,YoH ws item b len ->extra b len) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YcQ bs pl rows n bo arr tx log buf extra st ->Ya1 start ws ->YbY st tx ws item ->Ycm st ws bs ->Ya st(strlit "addr")target ->Yicb bs target extra ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->YcQ bs pl rows n bo arr tx log buf extra last/\ YbY last tx ws item/\Ycm last ws bs.
Proof.
intros Incl D start Sys Site U P Layout Work Cache Place Addr Query Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
set(Packet:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf extra u/\ YbY u tx ws item/\Ycm u ws bs).
assert(G:Packet st)by exact(conj Layout(conj Cache Place)).
change(Packet last).
destruct(YqK _ _ st last target rv(reached_root block_lookup_tail st)(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(Packet(Yj last));rewrite Eq;exact G.
- assert(MarkG:Packet en)by(change(Packet(Yj en));rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct MarkG as(L&C&B).
pose proof(Yice en fin bs pl rows n bo arr tx log buf ws item target extra Incl Me L C B Query Key(or_intror(ex_intro _ v Mark)))as Fin.
assert(Gw:Packet before)by(change(Packet(Yj before));rewrite Next;exact Fin).
pose proof(YaP _ _ _ _ AtW)as End;rewrite Run,Read in End;cbn[snd]in End.
destruct Gw as(Lw&Cw&Bw).
change(Packet(Yj last));rewrite Exit.
exact(Yicj input ctxt s0 k sys before done_ rv lower bs pl rows n bo arr tx log buf ws item extra Incl D Sys(reached_trans _ _ _ _ _ _ Site AtW)U P Lw Work Cw Bw Read ltac:(lia)).
Qed.
End QcYU.
Module QcYV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QeO Qcx QiI QcD QnY Qhe Qas QZ QT Qag QCh QU Qaw QFe Qah Qcd QQF QQ QO5 QK0 QKy Qac Qai Qdf QJ QaU QbR Qab QcYS QcYU QcYQ Qbj QboE QY QN Qat QG Qo3 Qaz Qcr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yicl input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev(extra:word 64->N->Prop): (forall b len,YoH world item b len ->extra b len) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->Ya1 start world ->YbY ex tx world item ->Ycm ex world bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YcQ bs pl rows n bo arr tx log buf extra ex ->Ya ex(strlit "addr")target ->Yicb bs target extra ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->YcQ bs pl rows n bo arr tx log buf extra ef/\ YbY ef tx world item/\Ycm ef world bs.
Proof.
intros Incl D start At SiteEx U P Time Bs Lo EndTx Work Cached Placed Gap Init KeyEx Query Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(Yaa _ _ _ D)as Bs0.
pose proof(path_mapped _ _ _ _ Ms SiteEx)as Mex.
destruct(Ycu2 _ _ _ _ target ev(reached_root _ ex)(proj1 Mex)KeyEx Call)as(mark&after&result&value&lookup&codefin&cv&Addr&Frame&Mark&AfterAt&After&Site&Code&CodeKey&Ef&Credit&Slice&Memory&Carry).
set(Packet:=fun u:state 64 HostMemory.HostMemory=>YcQ bs pl rows n bo arr tx log buf extra u/\ YbY u tx world item/\Ycm u world bs).
assert(Step:forall x y,mapped x ->Packet x ->Ya x(strlit "addr")target ->evaluate(Yep 8 "addr",x)=(None,y) ->Packet y).
{ intros x y Mx(L&C&Q)A R.
exact(Yice x y bs pl rows n bo arr tx log buf world item target extra Incl Mx L C Q Query A(or_introl R)). }
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Frame;exact Mex).
assert(Pm:Packet mark)by(change(Packet(Yj mark));rewrite Frame;exact(conj Init(conj Cached Placed))).
pose proof(Step mark after Mm Pm Addr Mark)as Pa.
pose proof(YI _ _ _ _ Mark Mm)as Ma.
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Ydh mark after None _ _ Mark)as(pc&l&sh&v&m&Ent2&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
assert(Result:Packet result).
{ destruct(YzX _ _ after result target value AfterAt(proj1 Ma)AddrA After)as[Hit|(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final)].
- change(Packet(Yj result));rewrite Hit;exact Pa.
- assert(M2:mapped second)by(change(mapped(Yj second));rewrite Entry;exact Ma).
assert(P2:Packet second)by(change(Packet(Yj second));rewrite Entry;exact Pa).
destruct(Step second st M2 P2 SecondAddr Second)as(Layout&Ready&Place).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Ydh second st None _ _ Second)as(pc&l&sh&v&m&Ent2&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaP _ _ _ _ St)as Tst;rewrite Call,Read in Tst;cbn[snd]in Tst.
change(Packet(Yj result));rewrite Final.
exact(Yick input ctxt s0 k sys st last lower bs pl rows n bo arr tx log buf world item target rv extra Incl D At(reached_trans _ _ _ _ _ _ SiteEx St)U P Layout Work Ready Place AddrS Query Read ltac:(lia)). }
destruct Result as(Lr&Cr&Pr).
pose proof(proj1 Lr)as Gr.
pose proof Gr as(hp2&old2&fresh2&Ptr2&Al2&Hi2&Fit2&TFit2&B2&_).
destruct(Memory hp2 Mex Ptr2 Hi2)as(next&Hn&Span2&Ts2&Dom&Byte&Keep).
pose proof(reached_trans _ _ _ _ _ _ SiteEx Site)as SiteM.
pose proof(reached_trans _ _ _ _ _ _ At SiteM)as CodeAt.
assert(Aln:aligned 3 next)by(exact(Y1Z start lookup next M Bs0 CodeAt Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B2,<-Bs;exact(proj2(Yaf _ _(proj1 Qdf.block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ lookup(proj1 Ms)eq_refl SiteM)). }
assert(Gl:Ya6 lookup bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ apply(Yd3c result lookup bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp2 next);try assumption.
intros a _ Bound;exact(Keep a Bound). }
destruct(Ym5 input ctxt s0 k sys _ lookup D At SiteM)as(owner2&B3&Buf).
pose proof Gl as(h3&o3&f3&_&_&_&_&_&BG&_);rewrite BG in B3;injection B3 as<-.
pose proof(Y3N result lookup bs pl rows n bo arr tx log buf _ hp2 next Lr Gl Ptr2 Hn(proj1 Span2)Dom Byte(fun a _ H=>Keep a H))as Ll.
assert(W:FLOOKUP(globals lookup)(strlit "ws")=FLOOKUP(globals result)(strlit "ws")).
{ rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)system_keeps_cache_pointer SiteM)).
rewrite(Yao _ _(proj1 decoder_keeps_ws) (Yoe(Yh guestFn_get_account_optional),after) (proj1 Ma)ltac:(vm_compute;reflexivity)_ result After).
symmetry;exact(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)system_keeps_cache_pointer(reached_trans _ _ _ _ _ _ SiteEx AfterAt))). }
assert(Cl:YbY lookup tx world item).
{ refine(YA4 result lookup tx tx world item Cr(N.le_refl _)Dom Byte W _).
intros;apply Keep;lia. }
assert(Pl:Ycm lookup world bs).
{ destruct Pr as(lo&hi&Min&Forest).
pose proof Forest as(tab0&_&_&_&_&Eq&End&_).
pose proof Cr as(_& (_&Slot) &_&Room&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yr7 result lookup world bs lo hi(Yo item)Forest Eq Room).
intros;apply Keep;lia. }
pose proof(Yici lookup codefin bs pl rows n bo arr tx log buf world item cv extra Incl(path_mapped _ _ _ _ M CodeAt)Ll Cl Pl Gap Buf Lo EndTx Code)as Fin.
change(Packet(Yj ef));rewrite Ef;exact Fin.
Qed.
Theorem Yicm input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->Ya1 start world ->YbY ex tx world item ->Ycm ex world bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YcQ bs pl rows n bo arr tx log buf(YoH world item)ex ->Ya ex(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->YcQ bs pl rows n bo arr tx log buf(YoH world item)ef/\ YbY ef tx world item/\Ycm ef world bs.
Proof.
intros D start At Site U P Time Bs Lo EndTx Work Cached Placed Gap Init Key Low High Call.
exact(Yicl input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev(YoH world item) (fun _ _ H=>H)D At Site U P Time Bs Lo EndTx Work Cached Placed Gap Init Key(or_introl(conj Low High))Call).
Qed.
End QcYV.
Module QcYW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QcH Qml Qhe Qas QT QU Q2i Q77 Qan Qba Qai Qig QJ QaU QbR QaD QcD QcYQ QcYR QcYV Qdw QY QN Qau Qat QG Qaz QbE Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yicn input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) -> (forall b len,YoH world item b len ->owns b len) ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yaj bs tx ->w2n YG<=w2n bs ->Ya1 start world ->YbY ex tx world item ->Ycm ex world bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YaV ex bs tx msg fence first owns ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->YaV ef bs tx msg fence first owns/\ (forall a,YlO dispatch msg a ->memory ef a=memory ex a) /\ YbY ef tx world item/\Ycm ef world bs.
Proof.
intros D start builder Reg Incl At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Room Q Run.
pose proof Order as(Lo&EndTx).
destruct(Yd8E input ctxt s0 k sys dispatch ex ef target ev lower bs pl rows n bo arr tx log builder msg fence first owns Reg D At Site Visit U P Time Group Order Floor Key Room Q Run)as(Post&Keep).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Hit.
pose proof(YaP _ _ _ _ Hit)as T;rewrite Run in T;cbn[snd]in T.
pose proof(Yich ex bs pl rows n bo arr tx log buf msg fence first owns Reg Group)as Layout.
destruct(Yicl input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev owns Incl D At Hit U P ltac:(lia)Bs Lo EndTx Work Cached Placed Gap Layout Key(or_intror(conj Room Q))Run)as(_&Ready).
exact(conj Post(conj Keep Ready)).
Qed.
Theorem Yico input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let owns:=YnU world item bs pl rows n bo arr tx log builder fence first in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yaj bs tx ->w2n YG<=w2n bs ->Ya1 start world ->YbY ex tx world item ->Ycm ex world bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YaV ex bs tx msg fence first owns ->Ya ex(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->YaV ef bs tx msg fence first owns/\ (forall a,YlO dispatch msg a ->memory ef a=memory ex a) /\ YbY ef tx world item/\Ycm ef world bs.
Proof.
intros D start builder owns At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Low High Run.
pose proof Order as(Lo&EndTx).
pose proof(w2n_lt tx)as Bound.
assert(Q:forall a,YcI target 20 a ->exists b len,owns b len/\YD b len a).
{ intros a A.
destruct(Yzg bs pl rows n log bo arr builder tx target 20 Low High ltac:(lia)a A)as(b&len&R&C).
exists b,len;exact(conj(or_introl(or_introl R))C). }
exact(Yicn input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev owns D(fun _ _ O=>or_introl O) (fun _ _ O=>or_intror O)At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key ltac:(lia)Q Run).
Qed.
End QcYW.
Module QcYX.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
Import Qml Qhe Qas QT QU Q0d Qaca Qb3 Qan Qah QQ Qba Qac Qai Qig QacP QJ QbR Qab QcYW Qdw QY QN Qat QG QF0 Qaz Qcr.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Theorem Yicp input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN dispatch ->reached YaN dispatch Yki warmed ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->let builder:=BuilderKeyBuffer buf in let base:=YnU world item bs pl rows n bo arr tx log builder fence first in let owns:=Yai base key stop in FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Ya1 start world ->YbY warmed tx world item ->Ycm warmed world bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YaV warmed bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yki,warmed)=(None,fin) ->exists post last,reached Yki warmed YpI post/\evaluate(YpI,post)=(None,last) /\Yj fin=Yj last/\ YaV post bs tx msg fence first owns/\YbY post tx world item/\Ycm post world bs.
Proof.
intros D start Sys Active At U P Time builder base owns Bs Work Cache Place Away G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root Yki warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YCz _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(Yicn input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item key val owns D(fun _ _ O=>or_introl(or_introl O)) (fun _ _ O=>or_introl(or_intror O))Sys Active(reached_trans _ _ _ _ _ _ At Entry)U P Time Bs Order Floor Work Cache Place Away G eq_refl ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Call)as(End&_&Ready)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End Ready)]]].
Qed.
End QcYX.
Module QcYY.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qml Qhe QDF Qas QZ QT Qag Qch Qm6 QU Q2i QoG QFM Qcu Q7f Qan Qaa Qap Qah QaL QQ Qba Qac Qai Ql4 Qig Qaf QJ QbR Qab QcYW Qdw QMR QY QN Qau Qln Qat QG Qaz Qq9 QOm Qcr.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yi.
Theorem Yicq input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->let builder:=BuilderKeyBuffer buf in let owns:=YnU world item bs pl rows n bo arr tx log builder fence first in FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Ya1 start world ->YbY en tx world item ->Ycm en world bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YaV en bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->evaluate(YaN,en)=(YdZ false rv,ended) ->exists gate z,reached YaN en Yf1 gate/\ evaluate(Yf1,gate)=(Some(panSem.Return rv),z) /\Yj ended=Yj z/\ YdH gate child msg/\YaV gate bs tx msg fence first owns/\ YbY gate tx world item/\Ycm gate world bs.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs builder owns Bs Work Cache Place Gap Group Order Floor Ord Run.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Visit))as Me.
destruct(YGA false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YGV en msg bs Inputs)Run)as(site&last&target&At&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_).
rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me At)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some( [(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "recipient")](local_tail YIF),site)=(YdZ false rv,last))in Eval.
destruct(YGW false YaN en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yip(strlit "ext_code_of")eq_refl)At Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Prefix:Yj ex=Yj en)by now rewrite Frame,Eq.
assert(Gx:YaV ex bs tx msg fence first owns)by(change(YaV(Yj ex)bs tx msg fence first owns);rewrite Prefix;exact Group).
assert(Cx:YbY ex tx world item)by(change(YbY(Yj ex)tx world item);rewrite Prefix;exact Cache).
assert(Px:Ycm ex world bs)by(change(Ycm(Yj ex)world bs);rewrite Prefix;exact Place).
pose proof Group as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
destruct(Yico input ctxt s0 k sys en ex ef lower bs pl rows n bo arr tx log buf msg fence first world item ptr val D Sys Visit AtEx Prior Saved Time Bs Order Floor Work Cx Px Gap Gx Arg ltac:(unfold sourceBase in Low;lia)ltac:(lia)Call)as(Ge&Word&Ce&Pe).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
destruct(YMx _ _ _ _ msg rv(YN _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&Gate&_&Gp&R&Z).
assert(Obs:forall a,YlO en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:YdH gate child msg).
{ exists tab;split.
- rewrite(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Gate));exact Ev.
- split;unfold Yl;rewrite Obs;try assumption.
+right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+left;unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists gate,z;split;[exact Gate|split;[exact R|split;[now rewrite Final,Exit|split;[exact Handle|]]]].
assert(E:Yj gate=Yj ef)by now rewrite Gp,FramePost.
change(YaV(Yj gate)bs tx msg fence first owns/\ YbY(Yj gate)tx world item/\Ycm(Yj gate)world bs).
rewrite E;exact(conj Ge(conj Ce Pe)).
Qed.
End QcYY.
Module QcYZ.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcH QZ QU Q0d QyU QacT Qaa Qap QaL QQ QacQ QJ Qab Qdw QN Qau Qacv.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Theorem Yicr {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 tab ->Yl copied msg 152=Word tab ->YaV copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcI key 20 a ->exists b len,owns b len/\YD b len a) ->evaluate(YlD,copied)=(None,last) ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\ forall b len a,owns b len ->YD b len a ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run.
pose proof G as(h&_&_&_&_&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Ranges).
change(w2n h<=scratchStart)in Hi.
set(P:=fun s:state 64 F=>forall b len a,owns b len ->YD b len a ->memory s a=memory copied a).
assert(FeeKeep:forall(u v:state 64 F)fee,mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->evaluate(Yd73 fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_&_&Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Yd7P copied last child tab key bs tx msg fence first owns P P M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _(fun _ H=>H)Run).
- intros s Mem _ _ _ b len a _ _;now rewrite Mem.
- intros u v n Mu Eu _ Charge Before b len a Seen Cell.
specialize(Ranges b len Seen)as(_&_&Limit).
rewrite(FeeKeep u v n Mu Eu Charge a ltac:(destruct Cell;lia));exact(Before b len a Seen Cell).
- intros u v Mu Ku Eu Su Vu Gu Heat Before b len a Seen Cell.
destruct(Yd8W u v child tab key bs tx msg fence first owns Mu Ku Eu Su Vu Gu Bs Tx Reg Fit Query Heat)as(_&_&Keep).
rewrite(Keep a);[exact(Before b len a Seen Cell)|left;exists b,len;exact(conj Seen Cell)].
Qed.
End QcYZ.
Module QcYa.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qml QcD QnY Qhe Qas QZ Qag Qm6 QU QacK Q0d Qaca QyU Qb3 Qap Qbk QaL QQ Qac Qbr QbO QJ Qab QcYZ Qdw QMR QY QN Qau Qat Qo3 Qae Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yics {F}(gate copied last:state 64 F)child bs pl rows n bo arr tx log buf msg fence first world item key stop:let base:=YnU world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in let owns:=Yai base key stop in mapped gate ->YH child ->YaV gate bs tx msg fence first base ->YdH gate child msg ->YbY gate tx world item ->Ycm gate world bs ->reached Yf1 gate YlD copied ->Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->Yd7B gate copied key stop ->YaV copied bs tx msg fence first owns ->evaluate(YlD,copied)=(None,last) ->exists warmed fin,reached YlD copied Yki warmed/\evaluate(Yki,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\ YbY warmed tx world item/\Ycm warmed world bs.
Proof.
intros base owns Mg Fr Group Handle Cache Place Where Key Al Gap Copy Gc Rest.
pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YNJ gate copied child bs tx msg fence first base key stop Fr Group Handle Copy)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycr copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
assert(Prefix:base(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold YbE;right;right;right;right;right;auto. }
assert(Reg:base fence(w2n first-w2n fence))by(left;right;auto).
destruct(Yicr copied last child tab key bs tx msg fence first owns Mc Fr Key Ec Slot Field Gc ltac:(left;left;left;left;left;auto)ltac:(left;left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (Ytv key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&WarmKeep).
exists warmed,fin;split;[exact Warm|split;[exact Tail|split;[exact Eq|split;[exact Kw|split;[exact Gw|]]]]].
pose proof(reached_trans _ _ _ _ _ _ Where Warm)as Site.
destruct Copy as(Hp&_&Keep).
destruct Group as(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(Both:forall b len a,base b len ->YD b len a ->memory warmed a=memory gate a).
{ intros b len a R C;rewrite(WarmKeep b len a(or_introl R)C).
apply Keep;left;pose proof(proj2(proj2(Fit b len R)));unfold YD in C;lia. }
split.
- refine(Yjd gate warmed tx tx world item Cache(N.le_refl _)_(eq_trans(proj2(path_mapped _ _ _ _ Mg Site))(eq_sym(proj2 Mg))) (reached_byte_order _ _ _ _ Site)_).
+exact(proj2(Yaf _ _(proj1 decoder_keeps_ws)Yf1 gate _ warmed(proj1 Mg)ltac:(vm_compute;reflexivity)Site)).
+intros b len a R C;exact(Both b len a(or_intror R)C).
- destruct Cache as(_& (_&SlotW) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(t&_&_&_&_&E&End&_).
unfold Yl in SlotW;rewrite E in SlotW;injection SlotW as ->.
exists lo,hi;split;[exact Min|].
apply(Yr7 gate warmed world bs lo hi(Yo item)Forest E Room).
pose proof(proj1(Fit world 40(or_intror(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Both _ _ a Prefix).
unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QcYa.
Module QcYb.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qml Qhe QDF Qas QT Qag Qch Qm6 QacX Qaw Qb3 QacU Qan Qaa Qap Qah QaL QQ Qba Qac Qai Ql4 Qig Q6W Qaf QacP QJ QaU QbR Qab QcYL QcYX QcYY QcYa Qdw QY QN Qln Qat QG Qo3 Qaz Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yict input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaN en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yer child ->YH child ->Yan en child 112 msg ->YdH en child msg ->YgJ en msg bs ->let builder:=BuilderKeyBuffer buf in let owns:=YnU world item bs pl rows n bo arr tx log builder fence first in FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Ya1 start world ->YbY en tx world item ->Ycm en world bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YaV en bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->YgY en(child+n2w 168)%w ->evaluate(YaN,en)=(YdZ false rv,ended) ->YaV ended bs tx msg fence first owns/\YbY ended tx world item/\Ycm ended world bs.
Proof.
intros D start Sys Visit U P Time Cells Fr Link Handle Inputs builder base Bs Work Cache Place Away Group Order Floor Ord Run.
destruct(Yicq input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item D Sys Visit U P Time Cells Fr Link Handle Inputs Bs Work Cache Place Away Group Order Floor Ord Run)as(gate&end_&At&Ret&Exit&Hw&G&C&Pl).
change(YaV(Yj ended)bs tx msg fence first base/\ YbY(Yj ended)tx world item/\Ycm(Yj ended)world bs).
rewrite Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
pose proof Handle as(tab&Ev&_).
pose proof(proj2 Link)as Field.
assert(Tm:lower<=clock end_).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Visit At))as R;rewrite Ret in R;cbn[snd]in R;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(left;right;auto).
destruct(YJM gate end_ false rv bs tx msg fence first base Mg G Ret)as[(_&Next&End)|(arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Next&End)].
- exact(YicT start en gate end_ lower child bs tx msg fence first base rv world item M(Yaa _ _ _ D)U P Root Ev Cells Fr Field(reached_trans _ _ _ _ _ _ At Next)Reg G C Pl End Tm).
- destruct(Yics gate copied last child bs pl rows n bo arr tx log buf msg fence first world item key stop Mg Fr G Hw C Pl Where K Al Gap Obs Gc Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Cw&Pw).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yicp input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item D Sys Visit Site U P Time Bs Work Cw Pw Away Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gp&Cp&Pp).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as Post.
set(owns:=Yai base key stop).
pose proof(Yd7a en post z child bs tx msg fence first owns Me Ev Cells Fr Field Post(or_introl Reg)Gp Done)as Gz.
pose proof Gp as(h&_&_&_&_&_&Max&BT&TF&FM&MF&FH&_).
destruct(evaluate_invariants _ _ _ _ Done)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx ->memory z a=memory post a).
{ intros a _ Bound;change(w2n h<=scratchStart)in Max.
refine(delegated_result_away en child msg a(memory post a)Me Ev Cells Field _ _ post _ z Post eq_refl Done Logic.I).
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite Yq in E by(pose proof(w2n_lt h);lia);lia.
- intros i I E;apply(f_equal w2n)in E.
rewrite Yq in E by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(Yao _ _(proj1 decoder_keeps_ws) (YpI,post) (YN _ _(proj1 Me)_ _ Post)ltac:(vm_compute;reflexivity)_ z Done)as Ws.
destruct(YicS post z tx bs world item Cp Pp ltac:(lia)Dom Byte Ws Keep)as(Cz&Pz).
assert(E:Yj arm=Yj z)by now rewrite Frame,Eq,Back.
refine(YicT start en arm end_ lower child bs tx msg fence first base rv world item M(Yaa _ _ _ D)U P Root Ev Cells Fr Field(reached_trans _ _ _ _ _ _ At Next)Reg _ _ _ End Tm).
+change(YaV(Yj arm)bs tx msg fence first base);rewrite E.
exact(YC8 z bs tx msg fence first owns base(fun b l O=>or_introl O)Gz).
+change(YbY(Yj arm)tx world item);now rewrite E.
+change(Ycm(Yj arm)world bs);now rewrite E.
Qed.
End QcYb.
Module QcYc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaD Qml Qju Qhe QDF QZ Qm6 QyW Qbk QFz QaL QQ QaH Qdg Qgk Qof Qac Qbr Ql4 Qig QJ Qab Qaj QZx Q4d Qdw QfF QY QN Qae Qby Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yicu {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log builder fence first ws item kb:mapped s ->opened_child_layout s child ->Yl s child 112=panSem.Word msg ->YhR s msg te ->YgJ s msg bs ->YdH s child msg ->Ydg s bs pl rows n bo arr tx log builder msg fence first ->YbY s tx ws item ->Ycm s ws bs ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->YD1 false s s t(ValWord child) \/exists raised dispatch ended finish rv,reached YaA s YaN dispatch/\ evaluate(YaN,dispatch)=(YdZ raised rv,ended) /\ (YD1 raised s finish t(ValWord child) /\ (raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t))) /\ Yj finish=Yj ended/\ YbY dispatch tx ws item/\Ycm dispatch ws bs/\ YbV dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first/\ YaV dispatch bs tx msg fence first(YnU ws item bs pl rows n bo arr tx log builder fence first) /\ Ydg dispatch bs pl rows n bo arr tx log builder msg fence first/\ YgJ dispatch msg bs/\YdH dispatch child msg/\ FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\ Yan dispatch child 112 msg/\ exists depth,reached YaA s preparation s/\ reached preparation s Ya4 depth/\Yx depth=Yx s/\ reached Ya4 depth YaN dispatch/\ Yx dispatch=Yx s.
Proof.
intros M Layout Link Empty Inputs Handle Group Cache Place Prefix Run.
destruct(Yd8G s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Outcome)].
{ left;exact Skip. }
right.
pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as ToDepth.
pose proof(path_mapped _ _ _ _ M ToDepth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
destruct Layout as(Record&Active&_).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:Yl depth child 112=panSem.Word msg)by(unfold Yl;now rewrite Mem).
assert(Env:YhR depth msg te)by(unfold YhR,Yl in*;now rewrite Mem).
destruct Env as(_&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycr depth child 112 Md Record);[lia|reflexivity]).
destruct(YSN raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(reached_trans _ _ _ _ _ _ ToDepth At)as Route.
pose proof(path_mapped _ _ _ _ M Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Data:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 M)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&BT&TF&FM&MF&FH&_).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold Yn;rewrite G;exact Ptr.
- intros;now rewrite Data. }
assert(Ws:FLOOKUP(globals dispatch)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by now rewrite G.
destruct(placed_cache_frame s dispatch hp hp tx bs ws item Fr ltac:(lia)Ws Cache Place ltac:(lia))as(Ready&Pl).
pose proof(Yicg s dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp Prefix Fr Ws)as Next.
pose proof(YEs s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as Act.
pose proof(YicZ dispatch bs pl rows n bo arr tx log builder msg fence first ws item kb Act Next)as Own.
exists raised,dispatch,ended,finish,val;split;[exact Route|split;[exact Eval|split;[exact(conj Exit Outcome)|split;[exact End|]]]].
split;[exact Ready|split;[exact Pl|split;[exact Next|split;[exact Own|split;[exact Act|]]]]].
split;[unfold YgJ,Yl in*;now rewrite Data|split].
- unfold YdH,Yl in*;now rewrite G,Data.
- split;[now rewrite G|].
split.
+change(Yan(Yj dispatch)child 112 msg);rewrite Frame;exact(conj Dom K).
+exists depth;split;[exact Prep|split;[exact Visit|split;[exact Eq|split;[exact At|]]]].
unfold Yx;now rewrite Data,G.
Qed.
End QcYc.
Module QcYd.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Parameters.
Import QaD Qml Qju Qhe QDF Qas QZ QT Qch Qm6 Qaw Qan Qaa Qbk Qah QFz QQ QaH Qba Qgk QBU Qof Qac Qai Qbr QJ QbR Qab QcYL Q4d QcYb QcYc Qdw QfF QY QN Qln Qat QG Qaz Qcr.
Open Scope N_scope.
Local Opaque evaluate guestAst. Local Transparent Yi.
Theorem Yicv input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->lower<=clock t ->opened_child_layout s child ->Yl s child 112=panSem.Word msg ->YhR s msg te ->YgJ s msg bs ->YdH s child msg ->let builder:=BuilderKeyBuffer buf in let owns:=YnU ws item bs pl rows n bo arr tx log builder fence first in Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Ya1 start ws ->YbY s tx ws item ->Ycm s ws bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) -> (evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\ exists finish,YD1 true s finish t(ValWord child)) \/exists post,reached YaA s prepared post/\ evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\ YaV post bs tx msg fence first owns/\YbY post tx ws item/\Ycm post ws bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0 Run.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D)]. }
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Ready:forall finish,memaddrs finish=memaddrs s ->be finish=be s ->YaV finish bs tx msg fence first owns ->YbY finish tx ws item ->Ycm finish ws bs ->YD1 false s finish t(ValWord child) ->exists post,reached YaA s prepared post/\ evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\ YaV post bs tx msg fence first owns/\YbY post tx ws item/\Ycm post ws bs).
{ intros finish Domain Byte G C Pl(post&At&Eq&Ret).
exists post;split;[exact At|split;[exact Ret|]].
assert(Dom:memaddrs post=memaddrs finish)by(now rewrite(proj2(path_mapped _ _ _ _ Ms At)),Domain,(proj2 Ms)).
assert(B:be post=be finish)by(now rewrite(reached_byte_order _ _ _ _ At),Byte).
split;[exact(Yd4A finish post bs pl rows n bo arr tx log builder msg fence first owns(fun _ _ O=>or_introl O)G Eq Dom B)|].
destruct G as(h&_&_&_&_&_&_&BT&_).
refine(YicS finish post tx bs ws item C Pl ltac:(lia)Dom B _ _).
- rewrite(f_equal snd Eq:globals post=globals finish);reflexivity.
- intros;rewrite(f_equal fst Eq:memory post=memory finish);reflexivity. }
destruct(Yicu s t child msg te bs pl rows n bo arr tx log builder fence first ws item kb Ms Layout Link Empty Input Warm Group Cache Place Prefix0 Run)as[Skip|(raised&dispatch&ended&finish&rv&Path&Eval& (Exit&Outcome) &Data&Cached&Pl&_&Own&Active&Args&Handle&Ev&Slot&depth&Prep&ToDepth&Prefix&At&DispatchData)].
- right;exact(Ready s eq_refl eq_refl(YicZ s bs pl rows n bo arr tx log builder msg fence first ws item kb Group Prefix0)Cache Place Skip).
- destruct raised.
{ left;split;[exact(Outcome eq_refl)|exists finish;exact Exit]. }
right.
pose proof(reached_trans _ _ _ _ _ _ Visit Path)as Site.
pose proof(path_mapped _ _ _ _ Ms Path)as Md.
pose proof(proj1 Layout)as Record.
assert(Cells:Yer child).
{ apply YlU;rewrite<-(proj2 Md);apply(Ycr dispatch child _ Md Record); [lia|reflexivity|lia|reflexivity]. }
assert(U:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Ord:YgY dispatch(child+n2w 168)%w).
{ apply(YvO start s depth dispatch lower child _ M(Yaa _ _ _ D)U P(reached_trans _ _ _ _ _ _ Root Prep)ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Layout ToDepth Prefix At).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
destruct(Yict input ctxt s0 k sys dispatch ended rv lower child bs pl rows n bo arr tx log buf msg fence first ws item D Sys Site Prior Saved Time Cells Record Slot Handle Args Bs Work Cached Pl Away Own Order Floor Ord Eval)as(G&C&Q).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Byte&_).
refine(Ready finish _ _ _ _ _ Exit).
+change(memaddrs(Yj finish)=memaddrs s);rewrite Data;change(memaddrs ended=memaddrs s).
now rewrite Dom,(proj2 Md),(proj2 Ms).
+change(be(Yj finish)=be s);rewrite Data;change(be ended=be s).
now rewrite Byte,(reached_byte_order _ _ _ _ Path).
+change(YaV(Yj finish)bs tx msg fence first owns);now rewrite Data.
+change(YbY(Yj finish)tx ws item);now rewrite Data.
+change(Ycm(Yj finish)ws bs);now rewrite Data.
Qed.
End QcYd.
Module QcYe.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Parameters.
Import QaD Qml Qju Qhe QcA QDF Qas Qji QZ QT Qm6 Qan Qaa Qbk QFz QaM QaH Qzg Qba QDS QSS Qgk Qof Qai Qij Qaf QJ QbR Qab QcYL QcYd Qdw Qck QfF Qib QY QN Qat QVY QG Qaz Qae Qbb Qad Qcr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yicw input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->lower<=clock t ->opened_child_layout s child ->Yl s child 112=panSem.Word msg ->YhR s msg te ->YgJ s msg bs ->YdH s child msg ->let builder:=BuilderKeyBuffer buf in let owns:=YnU ws item bs pl rows n bo arr tx log builder fence first in Ydg s bs pl rows n bo arr tx log builder msg fence first ->Yaj bs tx ->w2n YG<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Ya1 start ws ->YbY s tx ws item ->Ycm s ws bs -> (forall b len,YV item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) -> (evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\ exists finish,YD1 true s finish t(ValWord child)) \/exists u fin,reached YaA s Ycj u/\ evaluate(Ycj,u)=(Some(panSem.Return(ValWord child)),fin) /\Yj t=Yj fin/\ YaV u bs tx msg fence first owns/\YbY u tx ws item/\Ycm u ws bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0 Run.
destruct(Yicv input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb D Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm Group Order Floor Bs Work Cache Place Away Prefix0 Run)as[Fail|(post&Ready&Done&Tables&Cached&Pl)].
- now left.
- right.
destruct(Yhh _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Done)as(u&fin&Path&Launch&_&End).
destruct(Ykq _ _ _ _ _ Path _ _ End)as(z&Back&Final);rewrite Done in Back;injection Back as<-.
exists u,fin;split;[exact Launch|split;[exact End|split;[exact Final|]]].
assert(U:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Visit Ready))as Site.
pose proof(evaluate_clock _ _ _ _ Done)as Credit.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YbeQ start post C Site)as(x&en&op&z&out&_&_&_&_&_&_&_&_&After&Prep).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yd8c input ctxt s0 k lower en D U P At ltac:(lia))as(rec&Cur&Bottom&Room).
pose proof(YMm en post(YN _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(YfS _ _ _ _ _ Path)as(last&Snap&Data).
destruct(YXY post last rec(YN _ _ C _ _ Site)Key Snap)as(G&Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals post)by congruence.
pose proof Tables as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&_).
assert(Words:forall a,w2n a+8<=w2n hp ->memory u a=memory post a).
{ intros a Bound;rewrite<-Mt;apply Keep;intro Eq;subst a.
rewrite Yq in Bound by lia;change(w2n Yy)with scratchStart in Hi;lia. }
pose proof(YJm _ _ _ _ _ Path _ _(reached_root prepared post))as PathU.
pose proof(YbH _ _ _ _ PathU)as Dom.
pose proof(Qbk.reached_byte_order _ _ _ _ PathU)as Byte.
split.
+refine(YJ2 post u bs tx msg fence first owns hp hp Tables Hp _ Al(conj(N.le_refl _)Hi)_ _ Dom Byte Words).
*unfold Yn;now rewrite Gl.
*now rewrite Gl.
*now rewrite Gl.
+refine(YicS post u tx bs ws item Cached Pl ltac:(lia)Dom Byte _ _).
*now rewrite Gl.
*intros;apply Words;lia.
Qed.
End QcYe.
Module QcYf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaD QcD Qas QZ QQf QaL QeR QK0 QN Qau Qat QcC Qcr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Lemma Yicx {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first ak ws item:Ydg s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YcQ bs pl rows n bo arr tx log buf(YoH ws item)s ->Yan s msg 152 first ->Yan s msg 160 ak ->w2n first+88<=w2n ak ->sourceBase<=w2n ws ->YbY s tx ws item ->exists hp old fresh warm,Yhe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\ (forall r,List.In r((old++fresh)++warm) ->Yau(YoH ws item)r).
Proof.
intros Active(_&_&Away) (_&A) (_&K)Gap Base Cache.
destruct Active as(hp&old&fresh&warm&H&Al&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&W&Group&ND&Bounds).
exists hp,old,fresh,warm;split.
- refine(conj H(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj W(conj _(conj ND Bounds))))))))))))))).
split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(R&Clear).
exact(conj(YaQ s hp r R)Clear).
- intros r I;apply in_app_or in I as[Old|New].
+refine(Away hp old fresh H Bl Tr _ r Old).
split.
*intros x X;destruct(proj1 Group x(in_or_app _ _ _(or_introl X)))as(R&Clear).
split;[exact R|intros b l c k O;exact(Clear b l c k(or_introl O))].
*intros x y X Y;apply(proj2 Group);apply in_or_app;now left.
+assert(Higher:w2n first<=w2n(Yo r)).
{ unfold message_access_rows in W.
inversion W as[|a u aa us U Tail];subst.
inversion Tail as[|b v bb vs V Rest];subst.
inversion Rest;subst.
pose proof(proj2(proj1 U))as E;pose proof(proj2(proj1 V))as E'.
change(Yl s msg 152=panSem.Word(Yo u))in E.
change(Yl s msg 160=panSem.Word(Yo v))in E'.
rewrite A in E;rewrite K in E';injection E as Eq;injection E' as Eq'.
destruct New as[<-|[<-|[]]];[rewrite<-Eq;lia|rewrite<-Eq';lia]. }
intros b k c len J Seg.
pose proof(Yl7 s tx ws item Base Cache b k J)as(_&_&Bound).
pose proof(proj1(proj1 Group r(in_or_app _ _ _(or_intror New))))as R.
pose proof(YtX s hp r c len(YaQ s hp r R)Seg).
unfold YU;lia.
Qed.
End QcYf.
Module QcYg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QcD Qhe Qas QT Qcb Qaw Qb1H Qah QaE QQ QK0 Qai Qc4 QJ QbR Qun QeF QN Qau Qat QG Qaz Qcr Qae QjP QQF Qaf Qab Qag Qan.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Theorem Yicy input ctxt s0 k sys m lower bs bo arr pl rows n cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->evaluate(Qc4.fresh_tx_call,sys)=(None,m) ->exists tx log buf,w2n(YE bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\ exists world item,Ya1 start world/\Yay sys world item/\ YbY m tx world item/\Ycm m world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\ YcQ bs pl rows n bo arr tx log buf(YoH world item)m.
Proof.
intros D start U P At Time Cat Cache Fresh.
pose proof Cat as((B&_&_&Low&End&_) &_& (hp&log&buf&items&r&H&J&Kb&Al&AB&Space&Bind&Group&Unique&Bounds&_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
assert(Site:reached QG.entry_call start Qc4.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yedo start sys m lower bs pl rows n bo arr log(BuilderKeyBuffer buf)M Base Site U P Time Fresh ltac:(lia)B(ex_intro _ hp(ex_intro _ items(conj H(conj Bind(conj Group(conj Unique Bounds)))))))as(tx&Active).
exists tx,log,buf;split.
{ pose proof Active as(stop&old&new&_&_&_&_&_&_&Ts&_).
destruct(Ys3 start sys m lower M Base Site U P Time Fresh)as(v&Hv&Tv&_).
unfold Yn in H,Hv;rewrite H in Hv;injection Hv as<-;rewrite Ts in Tv;injection Tv as<-.
destruct Cat as(_&_&_&hh&dir&parts&records&zones&kb&floor&_&_&_&_&_&Span&_);lia. }
split;[exact J|split;[exact Kb|]].
destruct(prior_cache_allocate start sys m lower bs pl rows n bo arr tx log buf M Base U P Site Time Fresh(YibL input ctxt s0 k sys lower bs bo arr pl rows n cell log D U P At Time Cat J Cache)Active)as(world&item&Work&Ready&Place&Gap&Layout).
exists world,item;refine(conj Work(conj _(conj Ready(conj Place(conj _ Layout))))).
2:{ intros b len Seg;destruct(Gap b len Seg)as(K&J0&A&_);exact(conj K(conj J0 A)). }
destruct(fresh_tx_site_heap start sys Qc4.fresh_tx_call M Base eq_refl Site)as(h&Ptr&Low0&High0&Align).
destruct(Ys3 start sys m lower M Base Site U P Time Fresh)as(v&Hv&Tv&_&Dom&Byte&Words).
pose proof Active as(stop&old&new&_&_&_&_&_&_&Ts&_).
unfold Yn in Hv;rewrite Ptr in Hv;injection Hv as<-;rewrite Ts in Tv;injection Tv as<-.
assert(Min:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (proj1 Work)).
exists tx;refine(conj Ptr(conj Align(conj High0(conj Min _)))).
refine(YA4 m sys tx tx world item Ready(N.le_refl _) (eq_sym Dom)(eq_sym Byte)_ _).
- symmetry;exact(Yao _ _(proj1 YibJ)(Qc4.fresh_tx_call,sys) (YN _ _(proj1 M)_ _ Site)(proj2 YibJ)_ m Fresh).
- intros a L U0;symmetry;apply Words;unfold sourceBase in Min;lia.
Qed.
End QcYg.
Module QcYh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qhe QT QU Qcb Qaw QNI Qah QaE QJh QQ QK0 Qac Qai Qc4 QJ QkI QbR QeF QcYV QcYg Qbj QN Qau Qat QG Qaz Qq9 QtT QtV Qcr QcD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yicz input ctxt s0 k sys lower bs pl rows n bo arr cell mid ls rt ev ef:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->lower<=clock ef ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n bs+80<=w2n(YE bs) ->evaluate(Qc4.fresh_tx_call,sys)=(None,mid) ->QJ.entry_call mid(strlit "ext_code_of")[Var Local(strlit "target")](Yh guestFn_ext_code_of)ls rt ->evaluate(Yh guestFn_ext_code_of,set_locals ls(dec_clock mid))=(Some(panSem.Return ev),ef) ->reached(Yh guestFn_process_unchecked_system_transaction)sys Y80 mid ->exists tx log buf,w2n(YE bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\ exists world item,Ya1 start world/\Yay sys world item/\ YbY(set_var(strlit "code")ev(set_locals(locals mid)ef))tx world item/\Ycm(set_var(strlit "code")ev(set_locals(locals mid)ef))world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\ YcQ bs pl rows n bo arr tx log buf(YoH world item)(set_var(strlit "code")ev(set_locals(locals mid)ef)).
Proof.
intros D start At U P Cut Time Cat Cache Lo Fresh Ent Call Rmid.
pose proof(proj1(proj1 Cat))as Bs.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(Yaa _ _ _ D)as Bs0.
pose proof(YI _ _ _ _ Fresh Ms)as Mm.
destruct(Yedj mid ls rt(proj1 Mm)Ent)as(target&Key&KeyEx).
assert(KeyS:Ya sys(strlit "target")target).
{ destruct(Ydh sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names).
unfold Ya in Key|-*;rewrite Names in Key;exact Key. }
destruct(YcSL start sys target(proj1 M)At KeyS)as(g&Member&Actual).
destruct(YcSO start sys g M Bs0 At Member)as(ptr&G&TLo&_);rewrite Actual in G;injection G as<-.
destruct(Ycv4 input ctxt s0 k sys target D At KeyS)as(owner0&B&THi);rewrite Bs in B;injection B as<-.
assert(SiteEx:reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)(set_locals ls(dec_clock mid))).
{ eapply reached_child;[exact Rmid|change Y80 with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]Yml);exact(bound_run _ _ _ _ _ _ _ ls rt Ent)]. }
destruct(Yicy input ctxt s0 k sys mid lower bs bo arr pl rows n cell D U P At Cut Cat Cache Fresh)as(tx&log&buf&EndTx&J&KB&world&item&Work&OriginCache&Ready&Place&Gap&Layout).
pose proof(Yicm input ctxt s0 k sys(set_locals ls(dec_clock mid))ef lower bs pl rows n bo arr tx log buf world item target ev D At SiteEx U P Time Bs Lo EndTx Work Ready Place(fun b len I=>proj1(Gap b len I))Layout KeyEx ltac:(unfold sourceBase in TLo;lia)ltac:(lia)Call)as(L&C&Q).
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;exact(conj Work(conj OriginCache(conj C(conj Q(conj Gap L))))).
Qed.
End QcYh.
Module QcYi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaB Qhe QT Qcb QaE QK0 Qai Qaf Qc4 QJ QaU QkI QbR Qab QeF QcYh Qic QN Qau Qat QG Qaz Qq9 Qak Qcr QcD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yid0 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n bs+80<=w2n(YE bs) ->exists ready last,reached(Yh guestFn_process_unchecked_system_transaction)sys Yml ready/\ evaluate(Yml,ready)=(Some(panSem.Return ret),last) /\Yj fin=Yj last/\lower<=clock last/\ exists tx log buf,w2n(YE bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\ exists world item,Ya1 start world/\Yay sys world item/\ YbY ready tx world item/\Ycm ready world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\ YcQ bs pl rows n bo arr tx log buf(YoH world item)ready.
Proof.
intros D start At U P Cut Run Cat Cache Lo.
pose proof(evaluate_clock _ _ _ _ Run)as Time.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ At)as C.
pose proof Run as SeqRun.
change(evaluate(Seq Qc4.fresh_tx_call Y80,sys)=(Some(panSem.Return ret),fin))in SeqRun.
destruct(YaG Qc4.fresh_tx_call _ _ _ _ eq_refl SeqRun)as(mid&Fresh&Tail).
assert(Mid:reached(Yh guestFn_process_unchecked_system_transaction)sys Y80 mid)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Fresh)]).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]Yml,mid)=(Some(panSem.Return ret),fin))in Tail.
destruct(YMU _ _ _ _ _ _ _ _ _ _ Mid Tail)as(vs&pc&ls&rt&ev&ef&last&Args&Look&SiteEx&Call&Post&Running&Exit).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ C _ _ Mid)Fn Look)as ->.
assert(Tick:clock mid<>0).
{ intro Z;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite Args,Look,Z in Tail;discriminate Tail. }
pose proof(YaP _ _ _ _ SiteEx)as T;rewrite Run,Call in T;cbn[snd]in T.
pose proof(YaP _ _ _ _ Post)as E;rewrite Run,Running in E;cbn[snd]in E.
exists(set_var(strlit "code")ev(set_locals(locals mid)ef)),last;split;[exact Post|split;[exact Running|split;[exact Exit|split;[lia|]]]].
exact(Yicz input ctxt s0 k sys lower bs pl rows n bo arr cell mid ls rt ev ef D At U P ltac:(lia)ltac:(lia)Cat Cache Lo Fresh(ex_intro _ vs(conj Args(conj Look Tick)))Call Mid).
Qed.
End QcYi.
Module QcYj.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaD Qju QnY Qhe Qas QZ QT Qag QQf QMq QU Qcb Qbw Qaw Qav Qan Qbk Qah QaE QQF QQ Qd7 QKy Qac Qai QJ QkI QbR Qab Qd3 QcYf QeF QcYi QSn QY QN Qau Qat QG Qo3 Qaz QQx QRc Qae Qby QcC QFb Qcr QcD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example constructor_keeps_cache_pointer:keeps_key(strlit "ws")YmX Yml=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yid1 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n bs+80<=w2n(YE bs) ->exists wrapper end_ msg fence first,reached(Yh guestFn_process_unchecked_system_transaction)sys Yh5 wrapper/\ evaluate(Yh5,wrapper)=(Some(panSem.Return ret),end_) /\Yj fin=Yj end_/\ lower<=clock end_/\Ya wrapper(strlit "m")msg/\ exists tx log buf,w2n(YE bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\ exists world item,Ya1 start world/\Yay sys world item/\ YbY wrapper tx world item/\Ycm wrapper world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\ Ydg wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YuW bs tx msg item/\ (forall kb,w2n kb+32<=w2n world ->YbV wrapper world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Proof.
intros D start At U P Cut Run Cat Cache Lo.
destruct(Yid0 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Cat Cache Lo)as(ready&last&Ready&Ext&Exit&Time&tx&log&buf&EndTx&J&KB&world&item&Work&OriginCache&Cached&Place&Gap&Layout).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd6U YIB Yml Yh5 ready last ret returning_system_constructor_path Ext)as(wrapper&end_&Route&Wrap&Frames&Times).
pose proof(YdD _ _ _ _ _ Route)as From.
pose proof(reached_trans _ _ _ _ _ _ Ready From)as W.
pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof(proj1 Layout)as Gr.
pose proof Gr as(hp&o&f&Ptr&Al&Hi&BT&TF&_).
destruct(Y28 sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd6Y start wrapper next M(Yaa _ _ _ D) (reached_trans _ _ _ _ _ _ At W)Hn)as Aln.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(YcyA input ctxt s0 k wrapper msg lower D(reached_trans _ _ _ _ _ _ At W)U P ltac:(lia)Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yn in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YKc _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YKc _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- exact(reached_byte_order _ _ _ _ From).
}
pose proof(Y92 ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp next Gr Fr)as G.
destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
pose proof(YcyF ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
pose proof(Y3N ready wrapper bs pl rows n bo arr tx log buf _ hp next Layout G Ptr Hn ltac:(lia)Dom Byte(fun a _ H=>Keep a H))as New.
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mr)constructor_keeps_cache_pointer From))as WsKeep.
assert(Cw:YbY wrapper tx world item).
{ refine(YA4 ready wrapper tx tx world item Cached(N.le_refl _)Dom Byte WsKeep _).
intros;apply Keep;lia. }
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
pose proof Cached as(_& (_&Slot) &_&Room&R).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Pl:Ycm wrapper world bs).
{ exists lo,hi;split;[exact Min|].
apply(Yr7 ready wrapper world bs lo hi(Yo item)Forest Eq Room).
intros;apply Keep;lia. }
assert(Base:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (proj1 Work)).
pose proof(Yl7 ready tx world item Base Cached)as Fit.
exists wrapper,end_,msg,hp,first;split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cw|split;[exact Pl|split;[exact Gap|split;[exact Active|]]]]].
split.
- intros b len Seg;split;[exact(proj1(Gap b len Seg))|].
pose proof(proj2(proj2(Fit b len(or_intror Seg))));unfold YU;lia.
- intros kb Small;split.
+exists next;refine(conj Hn(conj Aln(conj _(conj Base _))));[lia|].
exact(Yjd wrapper wrapper tx next world item Cw ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
+split.
*intros b len Jb;unfold YU;destruct Jb as[(-> & ->)|Seg];[lia|].
pose proof(proj1(Gap b len Seg));lia.
*split.
-- intros b len Jb;unfold YU;destruct Jb as[(-> & ->)|Seg];[lia|].
pose proof(YtX ready tx item b len(YaQ _ _ _ R)Seg);lia.
-- exact(Yicx wrapper bs pl rows n bo arr tx log buf msg hp first ak world item Active New P1 P2 GapF Base Cw).
Qed.
End QcYj.
Module QcYk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qcx QaD Q73 QaB QYN Qju Qhe QDF Qas QT Qag QU Qcb Qbg Qgi Qaw Qav Qah QaI QaE QQ QcZ QaH Qof QbB Qac Qai QbX QJ QLa Qqs QbR Qab QZx Qd3 QeF QcYj Qic QY QN Qau Qat QG Qo3 Qaz QBu QbU Qae Qby Qcr QcD QZ Qaa Qxu Qzr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example wrapper_ws_check:keeps_key(strlit "ws")YmX Ybk=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yid2 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n bs+80<=w2n(YE bs) ->exists en mid frame msg te fence first,reached(Yh guestFn_process_unchecked_system_transaction)sys Ycq en/\ evaluate(Ycq,en)=(Some(panSem.Return(ValWord frame)),mid) /\Ya en(strlit "msg")msg/\YhR en msg te/\ Yl en msg 40=panSem.Word(n2w 30000000) /\YgJ en msg bs/\ (exists before returned out entry,reached(Yh guestFn_process_unchecked_system_transaction)sys Yec before/\ Ya before(strlit "out")out/\Yj before=Yj returned/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Ybk entry/\ reached Ybk entry Ycq en/\evaluate(Ybk,entry)=(Some(panSem.Return(ValWord out)),returned)) /\ exists tx log buf,w2n(YE bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\ exists world item,Ya1 start world/\Yay sys world item/\ YbY en tx world item/\Ycm en world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\ Ydg en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YuW bs tx msg item/\ (forall kb,w2n kb+32<=w2n world ->YbV en world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Proof.
intros D start At U P Cut Run Cat Cache Lo.
destruct(Yid1 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Cat Cache Lo)as(wrapper&last&msg&fence&first&Site&Wrap&Exit&Time&Msg&tx&log&buf&EndTx&J&KB&world&item&Work&OriginCache&Cached&Pl&Gap0&Warm&Gaps&PrefixCache).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(Yicf wrapper bs pl rows n bo arr tx log builder msg fence first Warm)as G.
pose proof(Yas _ _ _ _ Site)as Upper;pose proof(evaluate_clock _ _ _ _ Wrap)as End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ At Site)as Root;pose proof(path_mapped _ _ _ _ M Root)as Mw.
assert(Paid:Yl wrapper msg 40=panSem.Word(n2w 30000000)).
{ refine(proj2(Ybec start wrapper msg(proj1 M)Root Msg _)).
intros x Rx Earlier;split;[exact(path_mapped _ _ _ _ M Rx)|].
exact(YNg start lower M(Yaa _ _ _ D)U P _ x(or_introl eq_refl)Rx ltac:(lia)). }
destruct(YKb start wrapper msg lower M(Yaa _ _ _ D)Root U P ltac:(lia)Msg)as(ptr&Low&Region&Cell).
destruct(Yd2J input ctxt s0 k wrapper msg lower D Root U P ltac:(lia)Msg)as(te&_&Gap&Sized&Link&Zero).
assert(Empty:YhR wrapper msg te)by(exact(conj Sized(conj Gap(conj Link Zero)))).
pose proof G as(h0&o0&f0&_&_&_&_&_&B0&_).
pose proof(Yd6h input ctxt s0 k wrapper msg lower bs D Root U P ltac:(lia)Msg B0)as Inputs.
pose proof Site as WrapperSite.
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in Site,Wrap.
destruct(YMU _ _ _ _ _ _ _ _ _ _ Site Wrap)as(vs&pc&ls&rt&val&returned&post&Args&Look&In&R&Post&Tail&EqF).
cbn[extra.OPT_MMAP eval]in Args;rewrite Msg in Args;injection Args as<-.
pose proof Look as L;unfold lookup_code in Look;rewrite(proj1 Mw),output_wrapper_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap ltac:(cbn[extra.OPT_MMAP eval];rewrite Msg;reflexivity)L R))as(out& ->).
lazymatch type of R with evaluate(_,?e)=_=>set(entry:=e)in*end.
assert(G0:Ya6 entry bs pl rows n bo arr tx log builder)by exact G.
destruct(Yd6f entry returned msg ptr te bs pl rows n bo arr tx log builder out Mw eq_refl Region Cell Low Empty G0 R)as(en&mid&frame&E&Body&Name&InitMsg&Good&h&stop&Prefix).
assert(WarmE:Ydg en bs pl rows n bo arr tx log builder msg fence first)by(exact(YEs entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)).
assert(ArgsEn:YgJ en msg bs)by(exact(Y4C entry en msg bs h stop Inputs Prefix(YRW entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix))).
rewrite system_tail_shape in Post,Tail.
destruct(YaG panLang.Skip _ _ _ _ eq_refl Tail)as(before&Skip&Rest).
pose proof(reached_child _ _ _ _ _ _ Post(seq_right_run _ _ _ _ Skip))as I.
rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Ws:FLOOKUP(globals en)(strlit "ws")=FLOOKUP(globals entry)(strlit "ws")).
{ exact(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Mw:code entry=Yi)wrapper_ws_check E)). }
pose proof G0 as(hp&_&_&Ptr&_&_&BT&Th&_).
pose proof(table_heap_before _ _ _ _ Prefix)as H;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
destruct(placed_cache_frame entry en h stop tx bs world item Prefix ltac:(lia)Ws Cached Pl ltac:(lia))as(Cen&Pen).
assert(PaidEn:Yl en msg 40=panSem.Word(n2w 30000000)).
{ pose proof(YRW entry en bs pl rows n bo arr tx log builder msg fence first h stop Warm Prefix)as Room.
destruct Prefix as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
unfold Yl;rewrite Keep;[exact Paid|rewrite Yq;pose proof(w2n_lt h);lia]. }
exists en,mid,frame,msg,te,fence,first.
split;[exact(reached_trans _ _ _ _ _ _ In E)|split;[exact Body|split;[exact Name|split;[exact InitMsg|split;[exact PaidEn|split;[exact ArgsEn|]]]]]].
split.
- exists(set_var(strlit "out")(ValWord out)(set_locals(locals wrapper)returned)),returned,out,entry.
split;[exact I|split;[apply YaS|split;[reflexivity|exact(conj In(conj E R))]]].
- exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cen|split;[exact Pen|split;[exact Gap0|split;[exact WarmE|split;[exact Gaps|]]]]]].
intros kb LowKb;exact(Yicg entry en world item kb bs pl rows n bo arr tx log builder msg fence first h stop(YzN world item kb bs pl rows n bo arr tx log builder msg fence first wrapper entry(fun _ _=>eq_refl)eq_refl eq_refl eq_refl(fun _ _=>eq_refl) (PrefixCache kb LowKb))Prefix Ws).
Qed.
End QcYk.
Module QcYl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaD Q7e Qju Qhe QDF Qas QZ QT Qag Qm6 QU Qcb Qav QaE QaH Qgk Qof QbB Qai Qaf QJ QaU QbR Qab QZx Qd3 QeF QcYk QfF QY QN Qau Qat QG Qo3 Qaz QbU Qez Qae Qby Qcr QcD Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example open_process_keeps_cache_pointer:keeps_key(strlit "ws")YmX Ycq=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yid3 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n bs+80<=w2n(YE bs) ->exists en after last frame msg te fence first,reached(Yh guestFn_process_unchecked_system_transaction)sys Ycq en/\ reached Ycq en YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\lower<=clock last/\ (Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\ opened_child_layout after frame/\Ynz after frame/\ Yl after frame 112=panSem.Word msg/\YhR after msg te/\ Yl after msg 40=panSem.Word(n2w 30000000) /\YdH after frame msg/\YgJ after msg bs/\ (exists before returned out entry,reached(Yh guestFn_process_unchecked_system_transaction)sys Yec before/\ Ya before(strlit "out")out/\Yj before=Yj returned/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Ybk entry/\ reached Ybk entry Ycq en/\evaluate(Ybk,entry)=(Some(panSem.Return(ValWord out)),returned)) /\ exists tx log buf,w2n(YE bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\ exists world item,Ya1 start world/\Yay sys world item/\ YbY after tx world item/\Ycm after world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\ Ydg after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YuW bs tx msg item/\ (forall kb,w2n kb+32<=w2n world ->YbV after world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Sys)as Cs.
destruct(Yid2 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)as(en&mid&frame&msg&te&fence&first&Visit&Body&Name&Empty&Paid&Inputs&Cont&tx&log&buf&EndTx&J&KB&world&item&Work&OriginCache&Cached&Pl&Gap&Warm&Gaps&Prefix).
set(builder:=BuilderKeyBuffer buf)in*.
pose proof(Yicf en bs pl rows n bo arr tx log builder msg fence first Warm)as Active.
assert(U:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,Body in Time;cbn[snd]in Time.
destruct(Yd7G input ctxt s0 k lower en mid frame msg te bs pl rows n bo arr tx log builder D U P(reached_trans _ _ _ _ _ _ Sys Visit)Name Empty Active Body ltac:(lia))as(after&last&At&Ret&Names&Layout&Packet&Link&EmptyAfter&G&h&Fr&Handle).
pose proof(proj2(Yaf _ _(proj1 decoder_keeps_ws)_ _ _ _(YN _ _ Cs _ _ Visit)open_process_keeps_cache_pointer At))as WsAfter.
pose proof Active as(h0&old&fresh&Ptr&_&_&Before&After&_).
unfold Yn in Ptr;rewrite(table_heap_before _ _ _ _ Fr)in Ptr;injection Ptr as<-.
destruct(placed_cache_frame en after h h tx bs world item Fr ltac:(lia)WsAfter Cached Pl ltac:(lia))as(Ca&Pa).
pose proof(YaP _ _ _ _ At)as T;rewrite Body,Ret in T;cbn[snd]in T.
exists en,after,last,frame,msg,te,fence,first;split;[exact Visit|split;[exact At|split;[exact Ret|split;[lia|]]]].
split;[exact Names|split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact EmptyAfter|]]]]].
split.
{ pose proof(YRW en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)as Room.
destruct Fr as[H0 H1 Al1 Span1 B1 T1 Dom1 Byte1 Keep].
unfold Yl;rewrite Keep;[exact Paid|rewrite Yq;pose proof(w2n_lt h);lia]. }
split;[exact(Handle fence first Warm)|split].
- exact(Y4C en after msg bs h h Inputs Fr(YRW en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)).
- split;[exact Cont|].
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Ca|split;[exact Pa|split;[exact Gap|]]]].
split;[exact(YEs en after bs pl rows n bo arr tx log builder msg fence first h h Warm Fr)|].
split;[exact Gaps|intros kb Low].
exact(Yicg en after world item kb bs pl rows n bo arr tx log builder msg fence first h h(Prefix kb Low)Fr WsAfter).
Qed.
End QcYl.
Module QcYm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaD Qml Qhe QDF Qas QZ QT Qm6 QU Qcb Qan QaE QFz QaH Qgk Qof QbB Qai QJ QbR Qab Qd3 QeF QcYe QcYl Qdw Qck QfF QY QN Qau Qat QG Qaz QbU Qez Qcr QcD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yid4 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n bs+80<=w2n(YE bs) ->exists en after last frame msg te fence first,reached(Yh guestFn_process_unchecked_system_transaction)sys Ycq en/\ reached Ycq en YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\lower<=clock last/\ (Ya after(strlit "child")frame/\Ya after(strlit "msg")msg) /\ opened_child_layout after frame/\Ynz after frame/\ Yl after frame 112=panSem.Word msg/\YhR after msg te/\ YdH after frame msg/\YgJ after msg bs/\ (exists before returned out entry,reached(Yh guestFn_process_unchecked_system_transaction)sys Yec before/\ Ya before(strlit "out")out/\Yj before=Yj returned/\ reached(Yh guestFn_process_unchecked_system_transaction)sys Ybk entry/\ reached Ybk entry Ycq en/\evaluate(Ybk,entry)=(Some(panSem.Return(ValWord out)),returned)) /\ exists tx log buf,w2n(YE bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\ exists world item,Ya1 start world/\Yay sys world item/\ YbY after tx world item/\Ycm after world bs/\ (forall b len,YV item b len -> (w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\ YU log YP b len/\ (w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\ Ydg after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YuW bs tx msg item/\ ((evaluate(preparation,after)=(Some(panSem.Return(ValWord frame)),last) /\ exists finish,YD1 true after finish last(ValWord frame)) \/exists u fin,reached YaA after Ycj u/\ evaluate(Ycj,u)=(Some(panSem.Return(ValWord frame)),fin) /\Yj last=Yj fin/\ YaV u bs tx msg fence first(YnU world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) /\ YbY u tx world item/\Ycm u world bs).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo.
destruct(Yid3 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)as(en&after&last&frame&msg&te&fence&first&En&At&Ret&Time&Names&Layout&Packet&Link&Empty&_&Handle&Input&Caller&tx&log&buf&Bound&Log&Buf&world&item&Work&OriginCache&Cached&Pl&Gaps&Group&Records&Prefix).
exists en,after,last,frame,msg,te,fence,first.
split;[exact En|split;[exact At|split;[exact Ret|split;[exact Time|split;[exact Names|]]]]].
split;[exact Layout|split;[exact Packet|split;[exact Link|split;[exact Empty|split;[exact Handle|split;[exact Input|split;[exact Caller|]]]]]]].
exists tx,log,buf;split;[exact Bound|split;[exact Log|split;[exact Buf|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cached|split;[exact Pl|split;[exact Gaps|split;[exact Group|split;[exact Records|]]]]]].
pose proof(proj1 Work)as Start.
pose proof Cached as(_& (_&Slot) &_&Room&_).
pose proof Pl as(_&_&_&tab&_&_&_&_&Eq&End&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
  refine(Yicw input ctxt s0 k sys after last lower frame bs pl rows n bo arr tx log buf msg te fence first world item(n2w 0)D Sys(reached_trans _ _ _ _ _ _ En At)Prior Saved _ Time Layout Link Empty Input Handle Group(conj Lo Bound)ltac:(lia) (proj1(proj1 Cat))Work Cached Pl _(Prefix _ _)Ret).
- rewrite Run;exact Cut.
- intros b len Seg;exact(proj1(Gaps b len Seg)).
- change(0+32<=w2n world);assert(32<=w2n YG)by(vm_compute;discriminate);lia.
Qed.
End QcYm.
Module QcYn.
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
Import QaD Qc6p Qml Q8h Qas QT QU Qcb Qan QbJ QaG QboQ QaH Qb7 Qai Qd8 Q6W Qaf QboR QJ QaU QeF QcYK QcYP QfJ QcYm Qdw Qck QfF Qb0 QY QN Q80 QG Qaz Q1X QYM QbnB Qab QcD Qcr.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem Yid5 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n bs+80<=w2n(YE bs) ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached YaA after Ycj launch ->evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->YkC launch child ->Ydg launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Ycj launch driver head -> (exists tailfin final rv,evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ evaluate(driver,head)=(Some(panSem.Return rv),final) /\Yj tailfin=Yj final) /\ (forall packet:word 64,w2n tx<=w2n packet ->YgxK head packet) /\ (exists w q,Yay sys w q/\YbY head tx w q) /\ forall address,YHc head tx log address ->Yoy(Ydf head) ->YJF head ->forall ev rec tail,YaC(Ydf head)ev rec tail ->Yf9 bs pl rows n bo arr tx log buf msg fence first(Ydf head)((ev,rec)::tail).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Sys)as C.
destruct(Yid4 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D Sys Prior Saved Cut Run Cat Cache Lo)as(en&other&last&frame&m&te&lower0&top&En&Child&Ret&Time& (_&M) &Layout&Packet&Link&Empty&Handle&Input&Caller&tx0&log0&buf0&Bound&J&Buf&world&item&Work&OriginCache&Cached&Pl&Gaps&Tables&Records&Cases).
assert(other=after).
{ apply(YQe sys other after C).
- exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ En Child)(YrU other)).
- exact(reached_trans _ _ _ _ _ _ Tail(YrU after)). }
subst other;unfold Ya in M,Msg;rewrite Msg in M;injection M as<-.
rewrite Log in J;injection J as<-.
destruct Cases as[(Fail&_)|(u&z&Launch&Body&Back&Own&W&P)].
{ destruct(YhWF after head(YN _ _ C _ _ Tail)(reached_trans _ _ _ _ _ _ At Head))as(post&Prepared).
destruct(Ygzp after post(YN _ _ C _ _ Tail)Prepared)as(mid&Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(reached_trans _ _ _ _ _ _ Tail At)as Site.
pose proof(Ygzn sys u launch C(reached_trans _ _ _ _ _ _ Tail Launch)Site)as Same;subst u.
rewrite Call in Body;injection Body as Ec Ez;subst frame z.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof Own as(_&_&_&_&_&_&_&_&_&_&_&_&_&T0&_).
rewrite Ts in T0;injection T0 as<-.
assert(Cover:YaV launch bs tx msg fence first(YnU world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)).
{ apply(YicR launch bs tx msg fence first lower0 top _ _ Group).
exact(YC8 launch bs tx msg lower0 top _(YoH world item)(fun _ _ R=>or_intror R)Own). }
assert(U:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(S:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Tm:lower<=clock launch).
{ pose proof(YaP _ _ _ _ Site)as T;rewrite Run,Call in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(Base:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (proj1 Work)).
destruct(YicX input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log buf msg fence first world item D U S(reached_trans _ _ _ _ _ _ Sys Site)Tm Active Cover Quiet P W Call Base(conj Lo Bound)Records(fun b len Seg=>proj1(proj2(Gaps b len Seg))))as(h&final&out&Visit&Drive&End&CHead&Storage).
pose proof(YYb sys h head C(reached_trans _ _ _ _ _ _ Site Visit)(reached_trans _ _ _ _ _ _ Site Head))as E.
subst h;split;[exists last,final,out;exact(conj Ret(conj Drive(eq_trans Back End)))|].
split;[intros packet Size;exact(YgxL head tx packet world item CHead Size)|split;[exists world,item;exact(conj OriginCache CHead)|exact Storage]].
Qed.
Theorem Yid6 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n bs+80<=w2n(YE bs) ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached YaA after Ycj launch ->evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->YkC launch child ->Ydg launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Ycj launch driver head ->YHc head tx log address ->Yoy(Ydf head) ->YJF head ->forall ev rec tail,YaC(Ydf head)ev rec tail ->Yf9 bs pl rows n bo arr tx log buf msg fence first(Ydf head)((ev,rec)::tail).
Proof.
intros D start Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head Seed Root Fields ev rec tail Chain.
exact(proj2(proj2(proj2(Yid5 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first D Sys Prior Saved Cut Run Cat Cache Lo Tail Msg Log At Call Active Quiet Group Head)))address Seed Root Fields ev rec tail Chain).
Qed.
End QcYn.
Module QcYo.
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
Import Q9v Qcb QaD Qas QDF Qba QaH Qan Qb9 Qai Qab QN QT QJ QG QY QZ QbX Qt5 Q6E Qazy Qazz Qb00 QfF Qby Qm6 Qgk Qof.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Theorem Yid7 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process after last frame msg te tx log buf address fence first,reached body sys Ycq process/\reached Ycq process YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ opened_child_layout after frame/\Yl after frame 112=Word msg/\YhR after msg te/\ Ydg after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YgJ after msg bs/\YdH after frame msg/\ YNN after tx log address/\w2n YG<=w2n bs/\Yaj bs tx.
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(YeaI input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(process&mid&frame&msg&te&wrapper&returned&before&last0&packet&tx&log&buf&directory&floor&fence&first& (address&Fields) &_&Wr&_&ToProcess&Body&_&_&_&_&_&Time&_&Msg&Empty&Order&Front&_&_&_&_&Group&Active&Inputs&_).
pose proof(reached_trans _ _ _ _ _ _ Wr ToProcess)as From.
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site From))as Root.
assert(U1:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh Pairs At Call Ent Enough;exact(U p x f args b ls sh Pairs At Call Ent ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))by(intros tag x sp fp A B;exact(P tag x sp fp A ltac:(lia))).
destruct(YeaK input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)address D U1 P1 Root Msg Empty Group Fields Body Time)as(after&last&Visit&RunTail&_&_&_&Layout&_&Link&Env&_&hp&Post&Fr&_&Warm).
pose proof(YEs process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Active Fr)as ActiveAfter.
pose proof(YRW process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Active Fr)as Fit.
exists process,after,last,frame,msg,te,tx,log,buf,address,fence,first.
exact(conj From(conj Visit(conj RunTail(conj Layout(conj Link(conj Env(conj ActiveAfter(conj(Y4C process after msg bs hp hp Inputs Fr Fit)(conj(Warm fence first Active)(conj Post(conj Front Order))))))))))).
Qed.
End QcYo.
Module QcYp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QZ Qch QyW QxH Qb5M Qb5i QQ QaH Qdg Qgk Qof Qac Qay Qbr Qig QJ Qaj QN Qao Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Yid8 {F}(s t:state 64 F)child msg te tx:mapped s ->opened_child_layout s child ->Yl s child 112=Word msg ->YhR s msg te ->evaluate(preparation,s)=(None,t) -> (forall depth dispatch ended v,reached preparation s Ya4 depth ->Yx depth=Yx s ->reached Ya4 depth YaN dispatch ->Yj dispatch=Yj depth ->evaluate(YaN,dispatch)=(Some(panSem.Return v),ended) ->YMJ dispatch ended tx) ->YMJ s t tx/\FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M(Rec&Ev&_)Link(Size&_&Env&Zero)Run Keep.
destruct(Yaz YA preparation s)as(k&Work).
destruct(YDx s t k(proj1 M)Run Work)as[(MG&_)|(depth&finish&rv&j&Code&InData&Body&_&OutData&_&_&At)].
{ injection MG as Mem Gl;split;[exact(YetY s t tx Mem)|now rewrite Gl]. }
pose proof(path_mapped _ _ _ _ M At)as Md.
injection InData as Mem Gl;injection OutData as Back Names.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by now rewrite Gl.
assert(L:Yl depth child 112=Word msg)by(unfold Yl;now rewrite Mem).
assert(E:Yl depth msg 8=Word te)by(unfold Yl;now rewrite Mem).
assert(Z:Yl depth te 152=Word(n2w 0))by(unfold Yl;now rewrite Mem).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycr depth child 112 Md Rec);[lia|reflexivity]).
split.
- destruct(YSN false depth finish child msg te rv Code Ed Dom L E Z Body)as(en&last&v&Site&Init&Call&End).
assert(Data:Yx en=Yx s)by(unfold Yx;rewrite(f_equal(@memory _ _)Init:memory en=memory depth), (f_equal(@globals _ _)Init:globals en=globals depth),Mem,Gl;reflexivity).
specialize(Keep depth en last v At ltac:(unfold Yx;now rewrite Mem,Gl)Site Init Call).
intros a A;rewrite Back,(f_equal(@memory _ _)End:memory finish=memory last),Keep.
+now rewrite(f_equal fst Data:memory en=memory s).
+unfold Qb5M.journal_header,Yl;now rewrite(f_equal fst Data:memory en=memory s).
- assert(Cells:Yer child).
{ apply YlU;rewrite<-(proj2 Md);apply(Ycr depth child _ Md Rec); [lia|reflexivity|lia|reflexivity]. }
rewrite Names,<-Gl;exact(Yd8I depth finish child msg te _ Md Ed Rec Cells L Size E Z Body I).
Qed.
End QcYp.
Module QcYq.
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
Import QaD QaB QT Qch Q6E Q9w QbQ QaG Qah Qb68 Qb5i Qg4 QbP QQ QaH Qac Qai Qbr Qd8 Qaf QJ QZx Qbj Qck QfF QY QN Q80 QG Qak Qbb Q1X.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Yid9 input ctxt s0 k lower sys after s t head child bs pl rows n bo arr tx log builder msg fence first address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->reached YaA after Ycj s ->lower<=clock s ->YF s child ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord child)),t) ->YkC s child ->reached Ycj s driver head ->Ydg after bs pl rows n bo arr tx log builder msg fence first ->YNN after tx log address ->YMJ after s tx ->Yetg s log ->YHc head tx log address.
Proof.
intros D start U Saved Sys After At Time Ev Run Quiet Visit Tables Fields Keep Journal.
pose proof(reached_trans _ _ _ _ _ _ After At)as Path.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(Yeth after after s bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)address(fun _ _ H=>H)Tables(Yicf _ _ _ _ _ _ _ _ _ _ _ _ _ Tables)Fields(YetZ after tx)Keep(YbH _ _ _ _ At)Journal)as Seed.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Y0a input ctxt s0 k lower s child D U Saved Site Time Ev)as(rec&Fr&Cur&Floor&Gap).
destruct(YedG _ _ _ Run)as(next&Call&Tail).
assert(Step:reached Ycj s Yqq next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaG drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back&Drive&Ret).
destruct(Ydh next back None _ _ Drive)as(q&ds&rt&out&last&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(actual:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Ycj s driver actual)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Empty:empty_word s)by exact(Ye8 input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:Yer child)by(apply YlU;rewrite<-(proj2 Ms);apply(Ycr s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(Yeue s next actual child rec tx log address Ms Ev Cur Floor Gap Cells Empty Quiet Call eq_refl Seed)as HeadSeed.
pose proof(YYb sys actual head(YN _ _(proj1 M)_ _ Sys) (reached_trans _ _ _ _ _ _ Path Rhead)(reached_trans _ _ _ _ _ _ Path Visit))as Same.
now rewrite<-Same.
Qed.
End QcYq.
Module QcYr.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Parameters.
Import QaD Qc6p QcA Qb9 QZ QT Q6E QacD Qaa QaG Qah Qb5i Qb5O QaI QaM QQ QboQ QaH Qgk Qof Qac Qai Qig Qij Q2M Qd8 Qaf QboR QJ Qaj QcYp QcYq Qck QfF Qib QY QN Q80 Qau QVY QG Qab Qdg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YidA input ctxt s0 k lower out sys after last s t head child bs pl rows n bo arr tx log builder msg te fence first address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),last) ->reached YaA after Ycj s ->lower<=clock s ->YF s child ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord child)),t) ->YkC s child ->reached Ycj s driver head ->opened_child_layout after child ->Yl after child 112=Word msg ->YhR after msg te ->Ydg after bs pl rows n bo arr tx log builder msg fence first ->YNN after tx log address -> (forall depth dispatch ended v,reached preparation after Ya4 depth ->Yx depth=Yx after ->reached Ya4 depth YaN dispatch ->Yj dispatch=Yj depth ->evaluate(YaN,dispatch)=(Some(panSem.Return v),ended) ->YMJ dispatch ended tx) ->YHc head tx log address.
Proof.
intros D start U Saved Out To After Done At Time Ev Run Quiet Visit Layout Link Empty Tables Fields Keep.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Sys After)as Root.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(YhWF after head(proj1 Ma)(reached_trans _ _ _ _ _ _ At Visit))as(q&Hit).
destruct(Ygzp after q(proj1 Ma)Hit)as(post&Prep).
assert(Ready:reached YaA after prepared post).
{ change(reached(Seq Skip(Seq preparation prepared))after prepared post).
eapply reached_child;[|apply seq_right_run;exact Prep].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Ret:evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),last)).
{ change(evaluate(Seq Skip(Seq preparation prepared),after)=(Some(panSem.Return(ValWord child)),last))in Done.
rewrite Y6D,evaluate_eqn in Done;cbn[evaluate_body]in Done;rewrite fix_clock_evaluate,Prep in Done;exact Done. }
destruct(Yhh _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Ret)as(u&fin&Path&Launch&_&End).
pose proof(Ygzn sys u s(YN _ _(proj1 M)_ _ Sys) (reached_trans _ _ _ _ _ _ After Launch)(reached_trans _ _ _ _ _ _ After At))as Same;subst u.
pose proof(reached_trans _ _ _ _ _ _ Root(YrU after))as Here.
destruct(Yd8c input ctxt s0 k lower after D U Saved Here(N.le_trans _ _ _ Time(Yas _ _ _ _ At)))as(rec&Cur&Bottom&Room).
pose proof(YMm after post(proj1 Ma)Prep(strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(YfS _ _ _ _ _ Path)as(z&Snap&Data).
destruct(YXY post z rec(YN _ _(proj1 Ma)_ _ Ready)Key Snap)as(G&Words).
injection Data as Mt Gt.
destruct(Yid8 after post child msg te tx Ma Layout Link Empty Prep Keep)as(K&J).
refine(Yid9 input ctxt s0 k lower sys after s t head child bs pl rows n bo arr tx log builder msg fence first address D U Saved Sys After At Time Ev Run Quiet Visit Tables Fields _ _).
- intros a H;rewrite<-Mt,Words;[exact(K a H)|].
assert(L:w2n a+8<=scratchStart).
{ destruct H as[Cell|Header].
- destruct Tables as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&_).
unfold YD in Cell;change(w2n hp<=scratchStart)in Hi;lia.
- exact(proj1(Yet4 after bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)a(fun _ _ O=>O)Tables Header)). }
intro Eq;subst a;rewrite Yq in L by lia;lia.
- pose proof(reached_trans _ _ _ _ _ _ To After)as A.
destruct(YM3 start out s after _ _(proj1 M)Out(reached_trans _ _ _ _ _ _ A At)A)as(EJ&EC).
destruct Fields as(_&_&Zero&Name&Cap&_).
unfold Yetg;rewrite EJ,EC;split;[rewrite<-Gt,G,J;exact Zero|exact(conj Name Cap)].
Qed.
End QcYr.
Module QcYs.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Parameters.
Import QaD Qc6p Qb9 QDF Qas QZ QT Qag Qm6 Qcb QRo Q5r Qan QaG Qb5i QcYo QboQ QaH Qba Qgk Qof Qai Qig Q2M Qd8 Qaf QboR QJ QaU Qaj QcYr Qck QfF QY QN Q80 QG QYM Qab Qdg.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Local Example child_tail_ts:keeps_key(strlit "ts")YeXS YaA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YidB input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch launched head child tx log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys YaA after ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached YaA after Ycj launch ->evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->YkC launch child ->FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->reached Ycj launch driver head -> (forall msg te buf fence first,opened_child_layout after child ->Yl after child 112=Word msg ->YhR after msg te ->Ydg after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YgJ after msg bs ->YdH after child msg ->w2n YG<=w2n bs ->Yaj bs tx ->forall depth dispatch ended v,reached preparation after Ya4 depth ->Yx depth=Yx after ->reached Ya4 depth YaN dispatch ->Yj dispatch=Yj depth ->evaluate(YaN,dispatch)=(Some(panSem.Return v),ended) ->YMJ dispatch ended tx) ->exists address,YHc head tx log address.
Proof.
intros D start Out To U P Cut Run Prior Cell Tail J At Call Active Quiet T Head Keep.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
assert(M:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ M _ _ Sys)as C.
pose proof(YN _ _ C _ _ Tail)as A.
destruct(Yid7 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out To U P Cut Run Prior Cell)as(process&other&last&frame&msg&te&tx0&log0&buf&address&fence&first&En&Child&Ret&Layout&Link&Empty&Tables&Inputs&Handle&Fields&Floor&Order).
assert(other=after).
{ apply(YQe sys other after C).
- exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ En Child)(YrU other)).
- exact(reached_trans _ _ _ _ _ _ Tail(YrU after)). }
subst other.
destruct(proj2(proj2 Layout))as(rec&Cur&Gap).
destruct(YecT after last _ rec A Cur Ret)as[(r&failed&Fail)|(post&u&z&Prep&Launch&Body&_)].
{ destruct(YhWF after head A(reached_trans _ _ _ _ _ _ At Head))as(q&Hit).
destruct(Ygzp after q A Hit)as(mid&Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(reached_trans _ _ _ _ _ _ Tail At)as Site.
pose proof(Ygzn sys u launch C(reached_trans _ _ _ _ _ _ Tail Launch)Site)as Same;subst u.
rewrite Call in Body;injection Body as Eq _;subst frame.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(proj1(forallb_forall _ _)miss_layout_keys(strlit "ts")ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(Yaf _ _ Closed _ _ _ _ A child_tail_ts At)),Ts in T;injection T as ->.
pose proof Fields as(_&_&_&J0&_).
rewrite(proj1(YM3 start out after sys _ _ M Out(reached_trans _ _ _ _ _ _ To Tail)To)),J in J0.
injection J0 as<-.
assert(Time:lower<=clock launch).
{ pose proof(YaP _ _ _ _ Site)as B;rewrite Run,Call in B;cbn[snd]in B.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(U1:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
exists address.
exact(YidA input ctxt s0 k lower out sys after last launch launched head child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg te fence first address D U1 P1 Out To Tail Ret At Time Active Call Quiet Head Layout Link Empty Tables Fields(Keep msg te buf fence first Layout Link Empty Tables Inputs Handle Floor Order)).
Qed.
End QcYs.
Module QcYt.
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
Import QaD Q8h Qb9 Qas QT QU Qcb Qj5 Qa3 QaG QaE Qbp QaP QaH Qb7 Qai Qd8 QJ Qab QeF QcYH QgQ Qn6 QfI QcYn QcYs Qck QfF Qb0 QY QN Q80 QG Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YidC input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n bs+80<=w2n(YE bs) ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA after ->Ya after(strlit "msg")msg ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached YaA after Ycj launch ->evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->YkC launch child ->Ydg launch bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->reached Ycj launch driver head ->w2n cell+8<=w2n bs ->Yoy head ->Y4h head ->YJF head ->w2n log+QaE.YP<=w2n tx/\ (lower<=clock head ->YsA start bs pl rows n bo arr tx log buf msg fence first(Ydf head)).
Proof.
intros D start Out To U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Cell Root Place Fields.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
assert(Seed:exists address,YHc head tx log address).
{ refine(YidB input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log D Out To U P Cut Run Prior Cell Tail Log At Call Active Quiet Ts Head _).
intros m te key lo top _ _ _ Tables _ _ _ _.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Tx&_).
intros depth dispatch ended v.
exact(YicP input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after tx depth dispatch ended v D Out To U P Cut Run Prior Cell Tail Tx). }
destruct Seed as(address&Seed).
split;[exact(proj1(proj2(proj2 Seed)))|intro Time].
pose proof(reached_trans _ _ _ _ _ _ Out To)as Sys.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head)))as Visit.
assert(U1:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
exact(YiNp input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first D Visit U1 P1 ltac:(lia)Root Place Fields(Yid6 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first address D Sys U P Cut Run Prior Cache Lo Tail Msg Log At Call Active Quiet Group Head Seed)).
Qed.
End QcYt.
Module QcYu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import ListNotations.
Import Qbmi FrameIterationWork Qa3 Qbp QaP QaH QJ Qab QcSM QcXG QgQ QpX QfI QN Qat.
Import QiM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Joint.
Context(start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Theorem YidD(Live:S->Prop):YiWg start head lower bs pl rows n bo arr tx log buf msg fence first Live ->YiZJ start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros Main x y j Past On Run Next Low W Lx Hist Ly Old Diff.
destruct(Main x y j Past On Run Next Low W Lx Hist Ly Old Diff)as(Clean&Op).
split.
- intro C;destruct(Clean C)as(Store&Motion).
split;[exact Store|]. intros _ hp ws item next H X Y _;exact(Motion hp ws item next H X Y).
- intros pc u op a NC Pc Site Fetch Call EndFrame No Here Writer.
destruct(Op pc u op NC Pc Site Fetch Call EndFrame No Here Writer)as(Store&Motion).
split;[exact Store|]. intro More.
intros hp ws item next H X Y _;exact(Motion hp ws item next H X Y).
Qed.
End Joint.
End QcYu.
Module QDm.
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
Import QcD QnY Qbm Qdq QZ QT Qag QU QqB Qav Qan Qaa Qex Q4c QKn QaY QeR QQ Qbi Qai Qaf QJ QaU Qab QeF QqA QY Qbh QaR Qau QLc Qat QG Qo3 Qc39 QaCw QbU Qae Qa9 QbE QcC Qcr.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.
Lemma YidE:keeps_key(strlit "ws")YmX Yn5=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guestAst.
Lemma YidF {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns:word 64->N->Prop)property:Y7 s bs tx msg fence first owns ->YAv s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->w2n msg+176<=w2n packet ->owns packet bytes ->memaddrs t=memaddrs s ->be t=be s -> (forall h,Yn s h ->forall a,w2n a+8<=w2n h ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->YvE s bs property ->YvE t bs property.
Proof.
intros Runtime(hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&_)After Own Dom Byte WriteAll R0.
pose proof Runtime as(h&os&fs&ws&Ptr&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tr&Warm&Gr&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(WriteAll hp H)as Write.
assert(Frame:forall a,Yi1 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a[BB|[TT|[Msg| (r&b&size&I&Seg&Cell)]]];apply Write;unfold YD in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcE s hp _ _ _ _ Live Base Wide b size Seg)as(_&_&End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b size Own Seg)as Ext;unfold YU in Ext;destruct Ext;[right|left];lia. }
assert(BoEq:old=os).
{ apply(Yif s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaL])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YjB _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaB t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Ygu s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
intros top other Bt Rt.
pose proof(Yv9 t top hp bs _ other old Bt BlT Rt ReadyT)as ->.
exact(R0 hp old B(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))).
Qed.
Theorem YidG(start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(owns:word 64->N->Prop):w2n YG<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yn5 s ->Ya s(strlit "out")packet ->evaluate(Yn5,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y7 s bs tx msg fence first owns ->YAv s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->YdM start s bs arr -> (forall hp world item,Yn s hp ->YbY s hp world item ->forall b len,YV item b len ->~YD b len(packet+n2w 40)%w) ->YdM start t bs arr.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own(h&world&item&Ptr&Work&Cache&Place&Gap)Apart.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:Yt2 hp).
{ unfold Yt2;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhQO start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top&Top&AlTop&Span&Dom&Byte&Names&Write).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(Yl7 s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a Small;apply Write;[lia|intros ->;rewrite Yq in Small by(pose proof(w2n_lt hp);lia);lia]. }
exists top,world,item;refine(conj Top(conj Work(conj _(conj _ _)))).
- refine(Yjd s t hp top world item Cache(proj1 Span)_ Dom Byte _).
+exact(Yao _ _(proj1 decoder_keeps_ws)(Yn5,s) (YN _ _(proj1 M)_ _ Site)YidE _ t Done).
+intros b len a Reg Cell;specialize(Fit b len Reg).
destruct Reg as[(-> & ->)|Seg];[apply Early;unfold YD in Cell;lia|].
apply Write;[unfold YD in Cell;lia|intros E;subst a;exact(Apart hp world item H Cache b len Seg Cell)].
- exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Room).
intros a L R;apply Early;lia.
- intros b len Seg;destruct(Gap b len Seg)as[EarlySeg|[Late Sep]];[now left|right;split;[exact Late|]].
refine(YidF s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ Tables Catalog Msg Own Dom Byte _ Sep).
intros h Ptr a Small Away.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
apply Write;[exact Small|intros ->;rewrite Yq in Away by(pose proof(w2n_lt hp);lia);lia].
Qed.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Definition YidH(start sys:state 64 HostMemory.HostMemory)bs arr:=exists before mark packet,reached body sys Yec before/\ Ya before(strlit "out")packet/\evaluate(YaY,before)=(None,mark) /\ YdM start mark bs arr/\ forall hp world item,Yn mark hp ->YbY mark hp world item ->forall b len,YV item b len ->~YD b len(packet+n2w 40)%w.
Theorem YidI(start sys fin:state 64 HostMemory.HostMemory)rv lower bs pl rows n bo arr cell:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->YNZ sys fin rv bs pl rows n bo arr cell ->YidH start sys bs arr ->YdM start fin bs arr.
Proof.
intros M Base U P Root Run Cut Sponge Merge(u&v&out&Ru&Out&Ev&Cache&Apart).
destruct Merge as(before&mark&last&packet&tx&log&buf&directory&floor&msg&fence&tab&stop&At&Packet&Inc&Mark&RetFrame&Geo&J&Early&Room&Ext&Rows&Output&Keep&Gr&Safe).
assert(u=before)by exact(YCf sys u before(YN _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in Ev;injection Ev as<-.
unfold Ya in Out;rewrite Packet in Out;injection Out as<-.
assert(Visit:reached body sys Yn5 mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(Yil _ _ _ _ Inc);exact Packet).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
change(YdM start(Yj fin)bs arr);rewrite RetFrame.
exact(YidG start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _ Sponge M Base U P(reached_trans _ _ _ _ _ _ Root Visit)OutM Mark ltac:(lia)Gr Safe Room Ext(or_intror(conj eq_refl eq_refl))Cache Apart).
Qed.
End QDm.
Module QGa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qhe QqW Qzj QqB Qaa Qwm QbR Qab QN Qau Qat QlC QcC QcD QqH Qn9 QcA0 Qd3 QeF QDm Qag QboE Qo3 QaCw QbU QU QT QJ QKn Qbpj Qwv Qcv Qaf QZ QnY Qa9.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yi.
  Definition Ydx(arr:word 64):word 64:=n2w(w2n arr-48).
Lemma Y7M(arr:word 64):48<=w2n arr ->w2n(Ydx arr)+176=w2n arr+128.
Proof.
intros A;unfold Ydx;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt arr);lia);lia.
Qed.
Lemma YidJ(s:state 64 HostMemory.HostMemory)ws item bs arr tx packet:88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->Yay s ws item ->Ycm s ws bs ->Ylg bs arr tx packet item ->YhF s ws bs(n2w 88) (Ydx arr) (YdL(Ydx arr)item)item/\ (forall b len,YdL(Ydx arr)item b len ->YU b len packet 96).
Proof.
intros L A B C(h&Ptr&_&_&Base&W&Slot&Size&Older&Ready)Place Bands.
pose proof(Y7M arr ltac:(lia))as Cut.
unfold sourceBase in Base.
split.
- refine(conj _(conj Place(conj Slot(conj Size(conj Older(conj(ex_intro _ h Ready)(conj _ _))))))).
+change(w2n(n2w 88:word 64))with 88;lia.
+intros c k Seg.
pose proof(YKA s h item c k(YaQ s h item Ready)Seg)as Span.
specialize(Bands c k Seg);change(w2n(n2w 88:word 64))with 88;lia.
+exact(fun _ _ J=>J).
- intros c k(Seg&High);specialize(Bands c k Seg);unfold YU;lia.
Qed.
Lemma YidK {F}(s t:state 64 F)ws bs pl msg X item:Yay s ws item ->memaddrs t=memaddrs s ->be t=be s ->Ycf X s t ->(forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->YhF s ws bs pl msg X item ->YhF t ws bs pl msg X item.
Proof.
intros(hp&_&_&_&_&_&_&_&_&Ready)Dom Byte Keep Early(PW&Placed& (D&Slot) &Size&Older& (h&L&W&Wide&Live) &Loc&High).
pose proof Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&bound&kinds&live&child&At&End&_).
unfold Yl in Slot;rewrite Slot in At;injection At as<-.
split;[exact PW|split].
- exists lo,hi;split;[exact Min|].
refine(Yr7 s t ws bs lo hi _ Forest Slot Older _).
intros a A B;apply Early;lia.
- split;[split;[now rewrite Dom|unfold Yl;rewrite Early;[exact Slot|rewrite Yq by(pose proof(w2n_lt bs);lia);lia|rewrite Yq by(pose proof(w2n_lt bs);lia);lia]]|].
refine(conj Size(conj Older(conj _(conj Loc High)))).
exists h;refine(conj L(conj W(conj Wide _))).
refine(Ygu s t h h _ _ _(table_lanes item)_ Live(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J C.
pose proof(YKA s hp item b len(YaQ s hp item Ready)J)as Span.
destruct(Loc b len J)as[(P&E)|A].
+unfold YD in C;apply Early;lia.
+exact(Keep b len a(High b len(conj J A))C).
Qed.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Theorem YidL(start sys before mark:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first packet:code sys=Yi ->YdM start sys bs arr ->reached body sys Yec before ->Ya before(strlit "out")packet ->evaluate(YaY,before)=(None,mark) ->88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->w2n packet+96<=dimword 64 ->Yj1 before bs pl rows n bo arr tx log builder msg fence first -> (forall w q,Yay before w q ->Ylg bs arr tx packet q) -> (forall ws item,Yay before ws item ->Ycm before ws bs ->Ylg bs arr tx packet item ->Ya1 start ws ->forall build mid,reached YaY before Ybb build ->Yj build=Yj before ->evaluate(Ybb,build)=(None,mid) ->exists next,YhF mid ws bs(n2w 88) (Ydx arr) (fun p k=>YU p k packet 96)next/\ forall en z ret,reached YaY before(Yh guestFn_merge_tx_into_block)en ->Yj en=Yj mid ->evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->Yj mark=Yj z ->clock mark=clock z ->exists w hp old others region,region(n2w 88:word 64)(w2n bs+80-88) /\ (forall c k,YdL(Ydx arr)next c k ->region c k) /\ Ycf region en z/\Yj w=Yj z/\Yh7 w hp region bs tx arr old others) ->YidH start sys bs arr.
Proof.
intros M(_&world&q&_&Work& (Name&_) &_)At Out Inc L A B C End(ws&item&_&Place&Cache&_)Layout Merge.
pose proof Cache as(_&_&_&_&_&Key&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ M system_keeps_cache_pointer At)),Name in Key.
injection Key as<-.
assert(Visit:reached body sys Yn5 mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(W:FLOOKUP(globals mark)(strlit "ws")=Some(ValWord world)).
{ rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ M system_keeps_cache_pointer Visit));exact Name. }
specialize(Layout world item Cache).
destruct(YXM before mark(YN _ _ M _ _ At)Inc)as(build&mid&en&z&ret&Br&Run&Fb&Er&Fe&Done&Fz&Time).
destruct(Merge world item Cache Place Layout Work build mid Br Fb Run)as(next&Data&Finish).
destruct(evaluate_invariants _ _ _ _ Run)as(Db&_&Bb&_).
assert(Dom:memaddrs mid=memaddrs before)by exact(eq_trans Db(f_equal(@memaddrs 64 HostMemory.HostMemory)Fb)).
assert(Byte:be mid=be before)by exact(eq_trans Bb(f_equal(@be 64 HostMemory.HostMemory)Fb)).
pose proof Data as(_&_&_&_&_&_&_&Gap).
pose proof(Yxv mid world bs(n2w 88) (Ydx arr)_(YdL(Ydx arr)next)next Data(fun p k J _=>J))as Next.
destruct(Finish en z ret Er Fe Done Fz Time)as(w&hp&old&others&region&Early&Late&Keep&Fw&Top).
assert(Frame:Ycf region mid mark).
{ intros c k a J K;exact(eq_trans(f_equal(fun x=>memory x a)Fz)(eq_trans(Keep c k a J K)(f_equal(fun x=>memory x a)Fe))). }
destruct(evaluate_invariants _ _ _ _ Inc)as(D&_&E&_).
assert(Min:88<=w2n(n2w 88:word 64))by(change(w2n(n2w 88:word 64))with 88;lia).
exists before,mark,packet;refine(conj At(conj Out(conj Inc _))).
exact(YhcE start mid mark w bs(n2w 88) (Ydx arr)tx arr hp old others region world next packet Min ltac:(rewrite Y7M by lia;lia)ltac:(lia)End Work W Next Gap Early Late(eq_trans D(eq_sym Dom))(eq_trans E(eq_sym Byte))Frame(eq_trans Fw(eq_sym Fz))Top).
Qed.
End QGa.
Module QcYv.
Import QpH.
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
Import extra.
Import HostMemory.
Import QcD QbnB Qbmi FrameIterationWork Qa3 Qbp QaP QQ QN Qat Qae.
Import QcXD QeF Qcr.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QqH QGa Qzj.
Lemma YidM bs buf item(arr:word 64):88<=w2n bs ->w2n bs<=w2n arr ->YhB bs buf item ->forall p k,YdL(Ydx arr)item p k ->w2n buf+64<=w2n p.
Proof.
intros Low Order Gap p k(Seg&High).
specialize(Gap p k Seg);pose proof(Y7M arr ltac:(lia));lia.
Qed.
  Theorem YidN(start sys head:S)lower bs arr tx packet(buf:word 64):mapped head ->88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx<=w2n packet ->YdM start sys bs arr -> (forall h w q,Yn sys h ->YbY sys h w q ->YhB bs buf q) -> (exists w q,Yay sys w q/\YbY head tx w q) -> (forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->exists ws item,Yay x ws item) ->YiZ9 head lower packet ->forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->forall ws item,Yay x ws item ->Ylg bs arr tx packet item/\YhB bs buf item.
Proof.
intros M Low Ord Arr Before After(h&w&q&H&Work&Cache&Placed&Layout)Order Id Live Grow.
set(base:=n2w(w2n buf-64):word 64).
assert(E:w2n base+128=w2n buf+64).
{ unfold base;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt buf);lia);lia. }
assert(Entry:YdM start sys bs base).
{ exists h,w,q;refine(conj H(conj Work(conj Cache(conj Placed _)))).
intros p k Seg;destruct(Layout p k Seg)as[A|[B R]];[now left|].
pose proof(Order h w q H Cache p k Seg);right;split;[lia|exact R]. }
intros x Pr On Time ws item Ready.
pose proof(YibO start sys head lower bs base tx packet M Low ltac:(lia)ltac:(lia)After Entry Id Live Grow x Pr On Time ws item Ready)as Bands.
split;intros p k Seg;specialize(Bands p k Seg);lia.
Qed.
End QcYv.
Module Qn7.
Import Qia.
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
Import Qas QT Qdv Qj5 Qan Qa3 Qah Qbp QaP QQ QaH Qai QJ QcYu QcXG Qo7 Qmg QhK QgQ QdL Qn6 QpX QcU5 QpB Qim QfF QaJ QaR QN QG Qaz Qcp Qd2 Qn4 QbD QaG Qab Qlj QaE QfI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YidO input ctxt s0 k high head bs pl rows n bo arr tx log buf msg fence first floor owns(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in reached QG.entry_call start driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->YkT head lower Live ->Yjv head msg owns -> (forall x,reached driver head Yce x ->YbC x log) -> (forall x,Live x ->Y7 x bs tx msg fence first owns/\ Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yav x) -> (forall x,live_history Live head x ->Yam Yap x=true ->lower<=clock x ->YhM start head bs pl rows n bo arr tx log buf msg fence first Live x) ->Yqx start lower ->Y1F start lower ->YiM9 head lower bs tx msg fence first Live ->Yf7 start(high+1) ->YwX start high ->YiNm start head lower bs tx msg fence first Live/\ YiSe head(lower+1)Live/\ YiZJ start head lower bs pl rows n bo arr tx log buf msg fence first Live/\ YiWg start head lower bs pl rows n bo arr tx log buf msg fence first Live/\ YiNn start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start lower Site U P Front Before After Bound Geo Fuel Query Journal Tables Heads Light LaunchReady Regions Layout Clean.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Packets:YiNm start head lower bs tx msg fence first Live).
{ intros x Hist On Time;exact(proj1(proj2(Heads x Hist On ltac:(lia)))). }
assert(Buff:YiSe head(lower+1)Live).
{ intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev ActiveAt.
destruct(proj1(proj1(Heads x Hist On ltac:(lia))))as(e&r&tail&root&stack&Exec&_&_&_&_&Buf&_).
change(Yad(Yj a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold YF in E,ActiveAt.
rewrite(f_equal(@globals 64 _)Same:globals a=globals x),E in ActiveAt;injection ActiveAt as<-;exact Buf. }
pose proof(YiXn input ctxt s0 k high high head bs pl rows n bo arr tx log buf msg fence first floor Live D Layout U P Clean Site(N.le_refl _)Geo ltac:(destruct Geo as(_&_&_&Last&_);lia))as Actions.
pose proof(YiWi input ctxt s0 k head high high bs pl rows n bo arr tx log buf msg fence first floor owns Live D Site(N.le_refl _)U P Bound Geo Front Query Journal Tables(fun x H O T=>Heads x H O ltac:(unfold lower;lia))Light LaunchReady Regions Actions)as Main.
pose proof(YidD start head lower bs pl rows n bo arr tx log buf msg fence first Live Main)as Writers.
destruct(YiZK start head lower bs pl rows n bo arr tx log buf msg fence first Live M Fuel Buff Writers)as(Rest&Move).
pose proof(YiSc input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live D Site U P Front Before After Rest)as Steps.
exact(conj Packets(conj Buff(conj Writers(conj Main Steps)))).
Qed.
End Qn7.
Module QnK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgA BBCopy QXY Qpr QlL QbTD Qps QfY QeD Qeb Qzk QxI QmF QbTb Qpp Qas QZ QT Qkq Qaw QdM Qan Qee Qco QaF Qcm FrameIterationWork Qa3 QbS QaG QrX Qcj QaE Qbp QaP QQ QaH Qbu Qb7 Qac QhV Qai Qay QJ Qab Qaj Qik QhK QgQ Qk4 QY QN QG Qao QdU Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YidP(start head:S)lower(Inv Extra:S->Prop) (pending:S->S->N->Prop):=forall x y,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->live_history Inv head x ->Inv x ->Inv y ->Yrj head(clock y) ->Extra x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->forall j,source_work YA YR(dec_clock x)=Some j ->pending(dec_clock x)y j ->YDk y base/\YGX x y credit.
Theorem YidQ input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n tx ->let Active:=YhM start head bs pl rows n bo arr tx log buf msg fence first Inv in YidP start head lower Inv Active(fun s t j=>YgFC s t j bs tx) ->Yia5 start head lower Inv Active.
Proof.
intros D start main M Sys Path GlobalTime Sponge U P Journal After Active Steps x y Prefix On Run Next Time History Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time History Lx Ly Past Heads Arena base credit Meter Cap j Work)as TailDebit.
destruct Heads as((Bank&Keys) & (Full&Floors&Owner&Order) &Target&J).
destruct(Ygt start x bs tx msg fence first Full Floors Owner)as((_&C) &_).
destruct(J Prefix Lx(dec_clock x)eq_refl)as(Tables&_&_&_&Warm&Core&_).
pose proof(Ygw _ _ _ _ _ _ _ _ _ _ _ _ _ Tables Core)as Ix.
pose proof(Yaa _ _ _ D:base_addr start=n2w sourceBase)as Base.
assert(LogStep:log_pending(dec_clock x)y j bs tx ->YDk y base/\YGX x y credit).
{ clear Pending;intro Pending;rename TailDebit into Other.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In&Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=93))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(YgFB _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfo x On)as(w&G&Pos&Tick).
refine(YgEq start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YkO(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys YR(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
assert(Low:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:E;cbn[snd]in GlobalTime;exact(N.le_trans _ _ _ GlobalTime(evaluate_clock _ _ _ _ E)). }
assert(A:Yiq en ev rec).
{ change(Yiq(Yj en)ev rec);rewrite Frame;exact(conj Live Aligned). }
unfold w2w in Fe;rewrite Code in Fe.
exact(YgF9 input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first lower D M Base Sys(reached_trans _ _ _ _ _ _ Iter LocalSite)Low U P Journal After Fr Gap A(proj1(proj1(proj2 IH)))Fe Call).
}
assert(Other:YgF0(dec_clock x)y j bs tx ->YDk y base/\YGX x y credit).
{ clear Pending;intro Pending;rename LogStep into Other.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(proj1(proj1 Pending))as[Done|(NC&pc&b&Pc&Fetch&NE&NS&W)];[exact(Other(or_introl Done))|].
destruct(classical_dec(160<=w2n b<=164))as[Log|No].
2:{ destruct(account_remaining _ _ _ _ _ pc b Pending NC Pc Fetch)as(In&Self).
apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(YgF5 _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfo x On)as(w&G&Pos&Tick).
refine(YgEq start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
pose proof(f_equal(@Yx _)Frame)as Eq.
pose proof(YfR x en root stack ev rec tail l Nest Eq(f_equal(@memaddrs 64 _)Frame)Xs)as Xen.
pose proof(Yem x en ev Eq Buf)as Ben.
assert(Aen:YZ en)by(change(YZ(Yj en));rewrite Frame;exact Arena).
pose proof(proj1(Ysc x en(ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
destruct(Ywc en ev Ben Aen(Ready ev(proj1(proj1(proj1 Xen)))))as(H32&H64&Limit&_).
exact(YgDJ start en u root stack ev rec tail l(w2n b)_ _ M Caller Log Fe(path_mapped _ _ _ _ M Caller)Nest Xen Ben Aen(Ybx _ _ _)H64 Limit ltac:(change(YdU(Yj en)ev);rewrite Frame;exact Aligned)Call).
}
destruct(classical_dec(YbS(dec_clock x)y j))as[Done|NC].
- apply Other;split;[split;[exact Pending|contradiction]|contradiction].
- destruct(classical_dec(YgEr(dec_clock x)y j bs tx))as[Rest|Hit].
+clear Pending;rename Rest into Pending.
pose proof(proj1 Pending)as[Done|(_&pc&b&Pc&Fetch&NE&NS&W)];[contradiction|].
destruct(classical_dec(exists op,eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(YVa op))))as[(op&Hit)|No].
2:{ apply Other;split;[exact Pending|].
intros _ p E h H;rewrite Pc in E;injection E as<-;exact(No(ex_intro _ h H)). }
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfo x On)as(w&G&Pos&Tick).
refine(YgEq start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Ykm x en x root stack ev rec tail l bs tx msg fence first Nest Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
destruct(Yoz bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Frame Warm)as(child&r&aa&ak&Fr&Lo&Gap&Stack&L).
pose proof(proj1(proj1 Xa))as(E&R&_).
pose proof Stack as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(YkO(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))as IH.
assert(Iter:reached main sys YR(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
pose proof(proj1(Ysc x en(ex_intro _ base(ex_intro _ credit(conj Meter Cap)))Frame))as Ready.
exact(YgEz op input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak D M Sys(reached_trans _ _ _ _ _ _ Iter LocalSite)GlobalTime Ready(Yem x en ev(f_equal(@Yx _)Frame)Buf) (conj Nest(conj(conj Xa(conj Ca(fun _ _=>eq_refl)))(conj(conj Stack L)(proj2 IH))))Sponge U P(eq_trans Fe(eq_trans(eq_sym Fetch)Hit))Call ltac:(lia)ltac:(change(YdU(Yj en)ev);rewrite Frame;exact Aligned)).
+pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
destruct Pending as[Done|(NCl&pc&b&Pc&Fetch&NE&NS&W)];[contradiction|].
assert(Ready:selfbalance_ready(dec_clock x)bs tx).
{ destruct(classical_dec(selfbalance_ready(dec_clock x)bs tx))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|intros;exact No]. }
assert(F71:eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(n2w 71))).
{ destruct(classical_dec(eval(Ybp(YaZ(dec_clock x))pc)Yar=Some(ValWord(n2w 71))))as[R|No];[exact R|].
exfalso;apply Hit;split;[right;split;[exact NC|];exists pc,b;auto 8|].
intros _ p E;rewrite Pc in E;injection E as<-;contradiction. }
pose proof(reached_trans _ _ _ _ _ _ Root(Yck head x Prefix))as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfo x On)as(w&G&Pos&Tick).
refine(YgEq start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller _ _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Ykm x en x root stack ev rec tail l bs tx msg fence first Nest Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
assert(Id:Some(ValWord(w2w b:word 64))=Some(ValWord(n2w 71)))by exact(eq_trans(eq_sym Fetch)F71);pose proof(eq_trans Fe Id)as Fee.
assert(Rdy:selfbalance_ready en bs tx).
{ intros a A;assert(Ax:YF x a)by(change(YF(Yj x)a);rewrite<-Frame;exact A).
destruct(Ready a Ax)as(cm&target&Lim&Ptr&Tgt&Key).
exists cm,target;split;[exact Lim|].
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
unfold Yl;rewrite Mem;split;[exact Ptr|split;[exact Tgt|]].
destruct Key as[K|[K|K]];[now left|right;now left|right;right;intros h a0 E;apply(K h a0);now rewrite E,Frame]. }
exact(YgEe input ctxt s0 k en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D M Caller Nest Rdy(conj Xa(conj Ca(fun _ _=>eq_refl))) (YkO(dec_clock x)en ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame(conj(proj1 Live)Ix))Sponge U P Fee Call ltac:(lia)ltac:(change(YdU(Yj en)ev);rewrite Frame;exact Aligned)).
Qed.
End QnK.
Module Qq0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgA Qzk QmF Qov Qpp Qas QT FrameIterationWork Qa3 QaG Qcj Qbp QaP QQ QaH Qb7 Qbc Qai QJ Qab QY QN QG.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import Qo5 QeD QnK QhK QgQ QfI QfJ Qaw Qd3 QD4.
Theorem YidR input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let Active:=YhM start head bs pl rows n bo arr tx log buf msg fence first Inv in(forall cut,lower<=cut ->Yrj head cut ->forall x,live_history Inv head x ->Yam Yap x=true ->cut<clock x ->Yim bs pl rows n bo arr tx log buf msg fence first x) ->YidP start head lower Inv Active(fun s t j=>YgFG s t j bs tx) ->YidP start head lower Inv Active(fun s t j=>YgFC s t j bs tx).
Proof.
intros D start main M Sys Path TimeSys U P Active Cache Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
pose proof(Yaa _ _ _ D:base_addr start=n2w sourceBase)as Base.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In&Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=84))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS(conj(sload_partition _ In No)Self)))))]. }
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Prefix))as Loop.
pose proof(reached_trans _ _ _ _ _ _ Sys Loop)as At.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T.
destruct(Yfo x On)as(w&G&Pos&Tick).
destruct(proj2(proj2(proj2 Heads))Prefix Lx(dec_clock x)eq_refl)as(_&_&_&_&Warm&_).
refine(YgEq start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(Yoz bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Frame Warm)as(child&r&aa&ak&Fr&Lo&Gap&Stack&L).
assert(A:Yiq en ev rec).
{ change(Yiq(Yj en)ev rec);rewrite Frame;exact(conj Live Aligned). }
pose proof(proj1(proj1 A))as(E&R&_).
pose proof Stack as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
assert(Iter:reached main sys YR(dec_clock x)).
{ eapply reached_child;[exact Loop|exact(while_body_run _ _ _ w G Pos Tick)]. }
unfold w2w in Fe;rewrite Code in Fe.
refine(YgEh input ctxt s0 k sys en u ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak lower D M Base Sys(reached_trans _ _ _ _ _ _ Iter LocalSite)Fr Gap A L TimeSys U P _ Fe Call).
pose proof(Cache(clock y)ltac:(lia)Past x Hist On ltac:(lia)ev rec tail Cs)as Stored.
pose proof(proj1(Yf0 bs pl rows n bo arr tx log buf msg fence first x en _ Frame Stored))as Owner.
intros kb Kb.
destruct(Yje input ctxt s0 k en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Caller Owner Kb)as(_&ws&item&_&Workspaces&_&_&_&CacheEn&Apart).
exists ws,item;exact(conj Workspaces(conj Apart(YcV en(Yj en)ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first eq_refl CacheEn))).
Qed.
End Qq0.
Module QcYw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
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
Import Qbf QbIW QbVH QbVJ Qba2 QbsQ QbsS Qc79 QbsR QbIn Qh0 QZ QT QGr QBS QdX QeY Qb1 QwW QaF Qaa Qap Qcf QaG QbD Qah QbOQ Qyf QgJ QaV QpI QbOP Qj7 Qs4 QcKR QcKS QQ QbF Qac QdF QJ Qab Qaj Qfz QY QN SiteTracker QG Qa2 Qge Qaz Qbz QcKQ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Theorem YidS {F}(s h t:state 64 F)ev rec kb bs lower r:mapped h ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->w2n(YE bs)+52<=scratchStart -> (forall p u,reached opcode h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yi0L s h ev rec lower ->qbb s ev rec h ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->qbb s ev rec t/\spendable t ev<=spendable h ev/\ (forall w,YNw ev w ->w2n rec<=w2n w ->memory t w=memory h w).
Proof.
intros M Fr Gap Kb Fit Fits All Frames Live Run Good Time.
set(P:=fun x:state 64 F=>qbb s ev rec x/\spendable x ev<=spendable h ev/\ (forall w,YNw ev w ->w2n rec<=w2n w ->memory x w=memory h w)).
refine(YEx opcode h P YFq YgJ9 M _ _ _ YgJA r t(conj Live(conj(N.le_refl _) (fun _ _ _=>eq_refl)))Run _).
- intros x y Mx Eq D B(Q&Old&Protected);split;[exact(YqP s x y ev rec Eq Q)|].
unfold spendable,Ybw,Yl;rewrite(f_equal fst Eq:memory y=memory x);exact(conj Old Protected).
- intros q Check x o z L(Q&Old&Protected)Body Flow.
pose proof(proj1(proj1(proj1 Q)))as Px.
split.
{ apply orb_true_iff in Check as[Check|Sq].
- assert(Read:YmY(fun _=>false)q=true).
{ destruct q;cbn[Yqe]in Check;try discriminate Check;cbn[Qaj.YmY Qab.YmY];try reflexivity.
destruct v;[reflexivity|discriminate Check]. }
assert(NoCalls:@read_env F(fun _=>false))by(intros f Impossible;discriminate Impossible).
exact(YqP s x z ev rec(YgH _ NoCalls q Read x z o(Ydb _ _ _ _(proj1 M)L)Body)Q).
- destruct q;try discriminate Sq.
exact(proj1(Yi0G x z s ev rec _ _ o _(or_introl eq_refl)Sq Fr Gap Q Body Flow)). }
assert(Keep:forall i,i=64 \/i=192 ->Yl z ev i=Yl x ev i).
{ intros i I;apply(Yh6v h x z ev q o _(proj1 M)(proj1 Px)Fr Check L Body Flow).
intro E;apply(f_equal w2n)in E;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
rewrite !Yq in E by lia;lia. }
split.
2:{ intros w Away High;transitivity(memory x w);[|exact(Protected w Away High)].
apply(Yh6v h x z ev q o w(proj1 M)(proj1 Px)Fr Check L Body Flow).
apply Away;cbn[List.In];tauto. }
rewrite(YP9 x z ev(Keep 64 ltac:(auto))(Keep 192 ltac:(auto)));exact Old.
- intros site f args Check Here x body ls rt o z L(Q&Old&Protected)En Body Flow.
pose proof(Y8 _ _ _ _ L)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YgJ9 in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Read|Gas]|W].
+destruct En as(vs&_&Lk&_);rewrite(proj1 Mx)in Lk.
pose proof(Yb3 8 f Read vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)as Eq.
split;[exact(YqP s x z ev rec Eq Q)|unfold spendable,Ybw,Yl;rewrite(f_equal fst Eq:memory z=memory x);exact(conj Old Protected)].
+split.
2:{ split.
2:{ intros w Away High;transitivity(memory x w);[|exact(Protected w Away High)].
exact(YgTn x z ev f args body ls rt o Mx Fr(proj1(proj1(proj1(proj1 Q))))Gas En Body Flow w Away). }
exact(N.le_trans _ _ _(Yh6u x z ev rec site f args body ls rt o Mx Fr(proj1(proj1(proj1 Q)))Gas Here En Body Flow)Old). }
apply Ync in Gas.
destruct Gas as[<-|[<-|[<-|[<-|[<-|[]]]]]].
1-3:refine(YX5 opcode h s ev rec site _ args M Fr Gap _ Here x body ls rt o z At Q En Body Flow);reflexivity.
*exact(Yfxw opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
*exact(Yfy9 opcode h s ev rec site args M Fr Gap Here x body ls rt o z At Q En Body Flow).
+apply Ync in W.
pose proof((proj1(List.forallb_forall _ _))YgJC f W)as Quiet.
destruct(YcD _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v& ->).
pose proof(YeF _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya7 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
assert(Keep:forall addr,w2n rec<=w2n addr ->qbb s ev rec z/\memory z addr=memory x addr).
{ intros addr A.
pose proof(YcS x ev rec(proj1(proj1 Q)))as Floor.
destruct W as[<-|[<-|W]].
- destruct(Yxe guestFn_op_sstore h x z site args body ls rt _ kb(or_intror(or_introl eq_refl))(proj1 M)Kb Fit L Here En Body Logic.I)as(G&Words).
split;[|apply Words;right;lia].
refine(YDV s x z ev rec Fr Gap _ _(proj1 Q)(proj2 Q));[intros k _;now rewrite G|].
intros a B;apply Words;right;lia.
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YJU)as ->.
destruct(YLe(set_locals ls(dec_clock x))z v(YE bs)(proj1 Mx) (All _ _ At)ltac:(change scratchStart with 2952790016 in Fits;change(dimword 64)with 18446744073709551616;lia)Body)as(G&_&_&_&Words&_).
split;[|apply Words;right;lia].
refine(YDV s x z ev rec Fr Gap _ _(proj1 Q)(proj2 Q));[intros k _;rewrite G;reflexivity|].
intros a B;apply Words;right;lia.
- destruct(Frames site f args x body ls rt v z W L Here Q En Body ltac:(lia))as(G&Words).
exact(conj(YDV s x z ev rec Fr Gap G Words(proj1 Q)(proj2 Q))(Words addr A)). }
split;[exact(proj1(Keep rec(N.le_refl _)))|].
assert(Kept:forall i,i<=192 ->Yl z ev i=Yl x ev i).
{ intros i I;refine(proj2(Keep _ _)).
destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ intros w Away High;exact(eq_trans(proj2(Keep w High))(Protected w Away High)). }
rewrite(YP9 x z ev(Kept 64 ltac:(lia))(Kept 192 ltac:(lia)));exact Old.
- destruct r;exact Good||contradiction.
Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YidT input ctxt s0 k(s t:S)ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaE s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->store_sites lower s ev rec -> (YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ spendable t ev<=spendable s ev) /\ (forall w,YNw ev w ->scratchStart<=w2n w ->w2n rec<=w2n w ->Yfq ev rec w ->memory t w=memory s w).
Proof.
intros D start Site Fetch Run Time St Buf Fr Gap Frames.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yi0P input ctxt s0 k s D Site)as(bs&kb&Bs&Key&Fit&Fits).
assert(Handler:forall h z r,reached Yz s(Yh guestFn_op_sstore)h ->Yj h=Yj s ->evaluate(Yh guestFn_op_sstore,h)=(r,z) ->Yah r ->qbb s ev rec z/\spendable z ev<=spendable h ev/\ (forall w,YNw ev w ->w2n rec<=w2n w ->memory z w=memory h w)).
{ intros h z r At E Body Flow.
pose proof(path_mapped _ _ _ _ Ms At)as Mh.
pose proof(Yho s s h ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as Live.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Body)as Bound.
refine(YidS s h z ev rec kb bs lower r Mh Fr Gap _ Fit Fits _(Frames h At E)Live Body Flow ltac:(lia)).
- rewrite(f_equal(@globals _ _)E:globals h=globals s);exact Key.
- intros p u Here;pose proof(reached_trans _ _ _ _ _ _ At Here)as Path.
destruct(Ykt input ctxt s0 k s p u D Site Path)as(b&B&Sk).
rewrite(Yvm s u _(proj1 Ms)Path),Bs in B;injection B as<-;exact Sk.
}
split.
- refine(Yh6r Yz s s t ev rec(reached_root _ _)Fetch Ms Fr Gap _ Run).
intros h y r At Eq Eval Good.
destruct(Handler h y r At Eq Eval Good)as(Q&Pay&_).
exact(conj(proj1(proj1(proj1 Q)))Pay).
- intros w Away High Level Outside.
refine(YhWb Yz s s t ev rec w(reached_root _ _)Fetch Ms Fr Gap Outside _ Run).
intros h y r At Eq Eval Good.
destruct(Handler h y r At Eq Eval Good)as(Q&_&Keep).
exact(conj(proj1(proj1(proj1 Q)))(Keep w Away Level)).
Qed.
End QcYw.
Module Qqr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgA QfY Qzk Qas QT QaF Qcm FrameIterationWork Qa3 QbS Qam QaG Qcj Qbp QaP QQ QaH Qb7 Qbc Qay Qb4 QJ Qab QY QN Qf4 QG Qao.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import Qo5 QnK QhK QgQ QfI.
Import Qac QlE BBPc QeJ QbsP QdL Q1F QcJ QoX QcYw QbD.
Import ListNotations.
Definition YidU(s t:state 64 HostMemory.HostMemory)j bs tx:=YbS s t j \/ (~YbS s t j/\exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ytg s b/\ ~Ys1 s b/\ List.In(w2n b)[71;240;241;242;244;245;250;255] /\(w2n b=71 ->~selfbalance_ready s bs tx)).
Theorem YidV input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YbI start lower ->let Active:=YhM start head bs pl rows n bo arr tx log buf msg fence first Inv in YidP start head lower Inv Active(fun s t j=>YidU s t j bs tx) ->YidP start head lower Inv Active(fun s t j=>YgFG s t j bs tx).
Proof.
intros D start main M Sys Path Seeds Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In&Self)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=85))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS(conj _ Self)))))].
cbn[YgFF List.In]in In;cbn[List.In];intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(Yck head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Root Loop)as At.
destruct(Yfo x On)as(w&G&Pos&Tick).
destruct(proj2(proj2(proj2 Heads))Prefix Lx(dec_clock x)eq_refl)as(_&_&_&_&Warm&_).
assert(Inside:reached driver head YR(dec_clock x)).
{ exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Tick)). }
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(Yg5L _ head(dec_clock x)y C Inside Run)as[Fin|(q&result&Q&Loc&RunCall&EndClock)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done1&Fm&FinRun& ->).
destruct(Yaz YA Ybo mid)as(j' &J').
apply(YCC(dec_clock x)_ j(12+j')C Run Work).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
set(a:=Ybp(YaZ(dec_clock x))pc)in*.
assert(NoPrice:~Ye6 a b).
{ intros[Price|[Exit|Short]];[|exact(NE Exit)|exact(NS Short)].
refine(Yi1X b _ ltac:(lia)ltac:(lia)ltac:(lia)Price).
rewrite Code;reflexivity. }
assert(Writer:List.In(w2n b)Yf2)by(rewrite Code;cbn[Yf2 List.In];do 6 right;left;reflexivity).
pose proof(YBk(dec_clock x)y j pc b Pc Fetch NoPrice Writer)as AS.
destruct(Yw5 _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&Light&_).
pose proof(proj1(proj2(proj2(proj2(proj2(proj2 Light))))))as Writes.
pose proof(reached_trans _ _ _ _ _ _ Root Loc)as Site.
pose proof(Writes head x y j Root Prefix On Run Next ltac:(lia)Bank Work pc result b AS NC N1 N2(fun X=>Skip(proj1 X))NK Pc Site RunCall EndClock Fetch Code)as Cells.
refine(Yh6p start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call Exact.
destruct(Yoz bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en Frame Warm)as(child&r&aa&ak&Fr&Lo&Gap&Stack&L).
assert(A:Yiq en ev rec).
{ change(Yiq(Yj en)ev rec);rewrite Frame;exact(conj Live Aligned). }
pose proof(proj1(proj1 A))as(E&R&_).
pose proof Stack as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
change(en=a)in Exact;subst en.
assert(Memory:Yxx(lower+1)a ev rec)by(exact(Cells ev rec(proj1 A)Fr Gap)).
unfold w2w in Fe;rewrite Code in Fe.
refine(YidT input ctxt s0 k a u ev rec(lower+1)D Caller Fe Call ltac:(lia) (proj1 A)_ Fr Gap _).
- change(Yad(Yj a)ev);rewrite Frame;exact Buf.
- exact(Yi0X input ctxt s0 k a ev rec(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak D Caller(proj1 A)Fr L Memory).
Qed.
End Qqr.
Module QqZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfY Qas QZ Qkq Qgp Qee QaF Qcm FrameIterationWork Qa3 QbS Qam QaG Qcj Qbp QaP QQ QbF QaH Qbu Qb7 Qbc Qai QJ Qab QY QN QG.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Import QT.
Import QmF QbsH Qbs9 QfZ Q7y QmG Qzs QoL.
Import Qb4 Qf4 QnK Qqr QhK QgQ Qk4 Qi4 Qim QjV QaR QhV Qzk.
Definition YidW(s t:state 64 HostMemory.HostMemory)j:=YbS s t j \/ (~YbS s t j/\exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ytg s b/\ ~Ys1 s b/\ List.In(w2n b)[240;241;242;244;245;250;255]).
Theorem YidX input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first owns(Inv:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yjv head msg owns -> (forall x,Inv x ->Y7 x bs tx msg fence first owns) ->let Active:=YhM start head bs pl rows n bo arr tx log buf msg fence first Inv in YidP start head lower Inv Active YidW ->YidP start head lower Inv Active(fun s t j=>YidU s t j bs tx).
Proof.
intros D start main M Sys Path TimeSys U P Query Tables Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In&Self)];[exact(Other(or_introl Done))|].
destruct In as[Code|OtherIn].
2:{ apply Other;right;split;[exact NC|exists pc,b;exact(conj Pc(conj Fetch(conj NE(conj NS OtherIn))))]. }
destruct Heads as((Bank&Keys) & (Full&Floors&Owner&Order0) &Targets&J).
destruct(Ygt start x bs tx msg fence first Full Floors Owner)as((_&C) &_).
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Prefix))as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
destruct(Yfo x On)as(w&G&Pos&Tick).
refine(YgEq start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller Inside _ Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(proj2 Full ev rec tail Cs)as((l&Xs) &_).
destruct(Ykm x en x root stack ev rec tail l bs tx msg fence first Nest Frame(conj Xs(conj(C ev rec tail Cs)(fun addr _=>eq_refl))))as(Xa&Ca&_).
destruct(J Prefix Lx en Frame)as(T&Sponge&_&_& (child&r&aa&ak&Fr&Small&Gap&St&L) &Core&Links&_).
pose proof(Ygw _ _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Ix.
pose proof(proj1(proj1 Xa))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Target:YiQ bs tx msg fence first x ev).
{ destruct(classic(YtC x ev rec tail))as[Saved|Missing].
- exact(Yuz x bs tx msg fence first ev rec tail Cs Keys Saved).
- exact(YuM head x bs tx msg fence first ev owns Query(Tables x Lx) (YuQ head bs msg x ev rec tail(proj1 Targets)Cs Missing)). }
destruct(Target)as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right]. change(w2n hp<=scratchStart)in Hi;lia. }
assert(Mem:memory en=memory x)by exact(f_equal(@memory 64 _)Frame).
assert(Key:Ycv bs target \/Yci en bs tx msg fence first target).
{ destruct TK as[A|A];[now left|right].
refine(YTV x en bs tx msg fence first target _ A).
apply(YvD x x en _ _ _ _ _ Frame);intros pred H;exists pred;auto. }
pose proof(proj1(Links bs tx Bs Ts))as F.
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))Inside)as Hit.
pose proof(YfT input ctxt s0 k en bs tx D Caller Bs Ts BT ltac:(lia))as Order.
unfold w2w in Fe;rewrite<-Code in Fe.
exact(Yh6b input ctxt s0 k sys en u lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first cm target aa ak D M Sys Hit TimeSys Order F L Nest Lim ltac:(unfold Yl;rewrite Mem;exact Ptr)ltac:(unfold Yl;rewrite Mem;exact Tgt)Key(conj Xa(conj Ca(fun _ _=>eq_refl))) (conj St Ix)Sponge U P Fe Call ltac:(lia)ltac:(change(YdU(Yj en)ev);rewrite Frame;exact Aligned)).
Qed.
End QqZ.
Module Q5Q.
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
Import QiD QbZU Qbsa QbsB QAC QbsZ QbYR Qba5 QbZQ QbYi QbiV QbiX Qdl QI8 Qbia QZ QT Qgp Qan QaF Qaa QfB QaG QbD Qah QcLU Qzs QaV QbFM Qgv QQ Qba Qbu Qac Qai Qaq QJ QaU Qab QY QN Qc5 SiteTracker QG Qge.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem YidY input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in reached QG.entry_call boot main start ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped start ->reached main start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->Yco s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->YcA bs tx msg fence first s ev ->Yaj bs tx ->w2n YG<=w2n bs ->lower<=clock(snd(evaluate(main,start))) ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->Ykl s bs tx msg fence first ev ->forall h t r,reached main start opcode h ->Yj h=Yj s ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->spendable t ev<=spendable h ev/\Yl t ev 32=Yl h ev 32.
Proof.
intros D boot Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log.
assert(Write:forall h site f args x body ls rt v z,reached main start opcode h ->Yj h=Yj s ->List.In f YOK ->lreach opcode h site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->lower<=clock z ->forall p,w2n ev<=w2n p ->memory z p=memory x p).
{ refine(Yh7E input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Floor Order Time Init Journal _).
intros h site f args x body ls rt v z Hit Eq Name At Here En Call Bound p Above.
pose proof(proj1(proj1(proj1(proj2(proj2 B)))))as Ev.
assert(Packet:YcG s ev rec)by exact(proj1(proj1(proj2(proj1(proj1(proj2 B)))))).
destruct(YaK _ _ _(proj1 B))as((Fr&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Ev).
destruct Name as[<-|[<-|[]]].
- pose proof(YKM input ctxt initial k main start h x s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys Hit U P M Site Fetch Eq B Loc Floor Order Time Init Journal(YDo h x site args At Here))as Prefix.
assert(Slot:Yl s ev 88=Word l)by exact(proj2(proj2(proj2(proj1(proj1(proj2 B)))))).
pose proof(YGY s x ev l Slot(fun q W=>proj2(proj2(Prefix q(or_introl W)))))as Header.
exact(YgTu input ctxt initial k s h x z ev rec bs pl rows n bo arr tx log builder msg fence first site args body ls rt v D(reached_trans _ _ _ _ _ _ Sys Hit)Fr Eh Packet Header(proj1(Prefix _(or_introl(or_introl eq_refl))))At Here En Call p Above).
- destruct(Yi3l input ctxt initial k main start s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys U P M Site Fetch B Loc Order Floor Time Init Journal Log(fun h' mid H E Path=>Y15 input ctxt initial k main start h' mid s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Sys H U P M Site Fetch E B Loc Floor Order Time Init Journal Path)h site args x Hit Eq At Here)as(Hx&Cov&Cells).
destruct(proj1(proj1(proj2(proj2(proj2 B)))))as(hp&old&fresh&warm&Ptr&_&Hi&BT&TF&FM&MF&FH&_).
pose proof(path_mapped _ _ _ _ M Hit)as Mh.
pose proof(path_mapped _ _ _ _ Mh(Y8 _ _ _ _ At))as Mx.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgSv s h x z ev rec tail bs tx msg fence first hp site args body ls rt v Mh Eh Fr(proj1(proj2(proj1(proj2 B))))Ptr ltac:(lia)ltac:(lia)Packet Cov(eq_trans(proj2 Mx)(eq_sym(proj2 Ms)))Cells Hx At Here En Call)as(_&_&Keep).
exact(Keep p Above).
}
intros h t r Hit Eq Run Flow Bound.
destruct(YaK _ _ _(proj1 B))as((Fr&Gap&_) &_).
assert(Eh:YF h ev)by(unfold YF;rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact(proj1(proj1(proj1(proj1(proj1(proj2 B))))))).
split.
2:{ pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w 32)%w=w2n ev+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
refine(Ygoe h t ev r lower(ev+n2w 32)%w(path_mapped _ _ _ _ M Hit)Eh Fr _ ltac:(lia)_ Run Flow Bound).
- intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off,Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros site f args x body ls rt v z Name At Here En Call L.
exact(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L(ev+n2w 32)%w ltac:(lia)). }
refine(Yh7C h t ev r lower(path_mapped _ _ _ _ M Hit)Eh Fr _ Run Flow Bound).
intros site f args x body ls rt v z Name At Here En Call L i I.
apply(Write h site f args x body ls rt v z Hit Eq Name At Here En Call L).
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YidZ input ctxt s0 k s t ev rec lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->Yt9 s ev rec ->Yad s ev -> (YF t ev/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\spendable t ev<=spendable s ev) /\ Yl t ev 32=Yl s ev 32/\Yeu s t ev rec.
Proof.
intros D start U P Site Fetch Run Time Fields Pb.
pose proof(Yi3p input ctxt s0 k s t ev rec lower D U P Site Fetch Run Time Fields Pb)as Saved.
destruct Fields as(root&stack&tail&l&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&B0&Loc&Init&Journal&Log&Apart).
pose proof(proj1 Init)as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQH input ctxt s0 k s D Site)as(block&B&Floor).
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
assert(Cut:lower<=clock(snd(evaluate(Yz,s))))by(rewrite Run;exact Time).
pose proof(YidY input ctxt s0 k Yz s s root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b lower D Site U P Ms(reached_root _ _)Fetch B0 Loc Order Floor Cut Init Journal Log)as Pay.
rename B0 into Live.
pose proof(proj1(proj1(proj1(proj1(proj2 Live)))))as St.
destruct(YaK _ _ _(proj1 Live))as((Fr&Gap&_) &_).
split.
- refine(Yh6W 255(or_intror(or_introl eq_refl))Yz s s t ev rec St(reached_root _ _)Fetch Ms Fr Gap _ Run).
intros h y r Hit Eq Eval Good.
change(reached Yz s(Yh guestFn_op_selfdestruct)h)in Hit.
change(evaluate((Yh guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Cut(YaP _ _ _ _ Hit))as End;rewrite Eval in End.
change(spendable y ev<=spendable(Yj s)ev);rewrite<-Eq;exact(proj1(Pay h y r Hit Eq Eval Good End)).
- split.
+refine(proj2(YgPm 255(or_intror(or_introl eq_refl))Yz s s t ev rec(ev+n2w 32)%w St(reached_root _ _)Fetch Ms Fr Gap _ _ Run)).
*pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
split;[intros i I E;cbn[List.In]in I|intro E];apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia.
*intros h y r Hit Eq Eval Good.
change(reached Yz s(Yh guestFn_op_selfdestruct)h)in Hit.
change(evaluate((Yh guestFn_op_selfdestruct),h)=(r,y))in Eval.
pose proof(N.le_trans _ _ _ Cut(YaP _ _ _ _ Hit))as End;rewrite Eval in End.
change(Yl y ev 32=Yl(Yj s)ev 32);rewrite<-Eq;exact(proj2(Pay h y r Hit Eq Eval Good End)).
+exact(proj2(proj1 Saved)).
Qed.
End Q5Q.
Module Qm1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlE BBPc QiD Q5O Qp2 QeJ Qdl QT QaF Qcm FrameIterationWork QbS Qam QbD Qcj Qgv QQ QaH Qbu Qb7 Qbc Qac Qai Qay Qb4 QJ Qab Qaj Q5Q QnK QqZ QhK Q1F QdL QcJ QY QN Qc5 Qf4 QG Qao.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Lemma Yida(s t:state 64 HostMemory.HostMemory)ev rec:Yj t=Yj s ->Yt9 s ev rec ->Yt9 t ev rec.
Proof.
intros Eq(root&stack&tail&l&bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&a&b&B&Loc&Init&Journal&Log&Apart).
exists root,stack,tail,l,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,a,b.
destruct(Ygj s s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq B)as(N& (X&Res&_) &Rest).
split;[exact(conj N(conj(conj X(conj Res(fun _ _=>eq_refl)))Rest))|].
split;[exact(Yfh bs tx msg fence first s t ev Eq Loc)|].
split;[exact(Yd0 s t bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx _)Eq)(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)Init)|].
split;[now rewrite(f_equal(@globals 64 _)Eq:globals t=globals s)|].
split;[exact(Yta s t bs tx msg fence first ev Eq Log)|].
change(YXn(Yj t)ev tail);rewrite Eq;exact Apart.
Qed.
Definition Yidb(s t:state 64 HostMemory.HostMemory)j:=YbS s t j \/ (~YbS s t j/\exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ytg s b/\ ~Ys1 s b/\ List.In(w2n b)[240;241;242;244;245;250]).
Theorem Yidc input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->let Active:=YhM start head bs pl rows n bo arr tx log buf msg fence first Inv in YidP start head lower Inv Active Yidb ->YidP start head lower Inv Active YidW.
Proof.
intros D start main M Sys Path U P Seeds Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=255))as[Code|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS _))))].
cbn[List.In]in In;cbn[List.In];intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(Yck head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Root Loop)as At.
destruct(Yfo x On)as(w&G&Pos&Tick).
assert(Inside:reached driver head YR(dec_clock x)).
{ exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Tick)). }
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(Yg5L _ head(dec_clock x)y C Inside Run)as[Fin|(q&result&Q&Loc&RunCall&EndClock)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done1&Fm&FinRun& ->).
destruct(Yaz YA Ybo mid)as(j' &J').
apply(YCC(dec_clock x)_ j(12+j')C Run Work).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
set(a:=Ybp(YaZ(dec_clock x))pc)in*.
assert(NoPrice:~Ye6 a b).
{ intros[Price|[Exit|Short]];[|exact(NE Exit)|exact(NS Short)].
refine(Yi1X b _ ltac:(lia)ltac:(lia)ltac:(lia)Price).
rewrite Code;reflexivity. }
assert(Writer:List.In(w2n b)Yf2)by(rewrite Code;cbn[Yf2 List.In];do 19 right;left;reflexivity).
pose proof(YBk(dec_clock x)y j pc b Pc Fetch NoPrice Writer)as AS.
destruct(Yw5 _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&Light&_).
pose proof(proj1(proj2(proj2 Light)))as Writes.
pose proof(reached_trans _ _ _ _ _ _ Root Loc)as Site.
pose proof(Writes head x y j Root Prefix On Run Next ltac:(lia)Bank Work pc result b AS NC N1 N2(fun X=>Skip(proj1 X))NK Pc Site RunCall EndClock Fetch Code)as Cells.
refine(Yh7H start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch _).
intros en u root stack ev rec tail Caller LocalSite Buf Frame TimeU Nest Cs Live Aligned Fe Call.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Fields:Yt9 en ev rec).
{ apply(Yida a en ev rec Frame).
exact(Cells ev rec Live Fr Gap). }
unfold w2w in Fe;rewrite Code in Fe.
refine(YidZ input ctxt s0 k en u ev rec lower D U P Caller Fe Call ltac:(lia)Fields _).
change(Yad(Yj en)ev);rewrite Frame;exact Buf.
Qed.
End Qm1.
Module QcYx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf QbtI Qzk Qbta Qbtb QbtJ QbtF Qyd QO8 QZ QT Qee Qaa Qap Qcf QaV QtB Qql QaM QAB QQ QjM Qa5t Qf2 Q4e Qaf Qaq QJ Qaj QlI QN Qa2 Qge QH3 Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Yidd(h:S)f0 ev rec:=forall site f args x p ls rt val z, (f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of") ->YJ site f args ->reached(Ydu(Yh f0))h site x ->rjbL x ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->rjbL x ev rec z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Section Pricing.
Context(s h:S) (f0:decl 64) (ev rec:word 64).
Hypothesis M:mapped h.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Writers:Yidd h f0 ev rec.
Local Definition running(limit:N)(y:S):=Ynn s ev rec y/\spendable y ev<=limit.
Local Lemma moved limit y z:Yx z=Yx y ->running limit y ->running limit z.
Proof.
intros E(V&Y);split;[exact(YKh s y z ev rec E V)|].
unfold spendable,Ybw,Yl;rewrite(f_equal fst E:memory z=memory y);exact Y.
Qed.
Local Lemma price_step limit f:middle_calls f=true ->forall site y args b ls rt z val,YJ site f args ->reached(Ydu(Yh f0))h site y ->running limit y ->QJ.entry_call y f args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->running limit z.
Proof.
intros Name site y args b ls rt z val Here At(V&Y)Enter Body.
apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct V as((Bank&Bf&Ga) &Len).
pose proof(proj1 Bank)as Sx.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
- assert(Good:Yah(Some(panSem.Return val)))by exact Logic.I.
split.
+split.
*split;[exact(Yli _ h s ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(YwD _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
*exact(proj2(YffZ _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)).
+pose proof(Yh8h ev _ h M Fr y args b ls rt z val Enter(reached_child _ _ _ _ _ _ At(YdIo _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
- destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga))Enter Body)as(((Sz&_) &Bz) &Keep).
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_&Room&_);change scratchEnd with 2965299200 in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[|unfold spendable,Ybw,Yl;rewrite !High by lia;exact Y].
split;[|exact(Yty y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact Sz|]|exact Bz].
intros q W;rewrite Keep;[exact(proj2 Bank q W)|].
destruct W as([(i&Small& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Lemma Yide target x u p:reached(Ydu(Yh f0))h p x ->caller_path Yu8 target u p x ->prefix_gas Yu8 middle_calls p=true ->Ynn s ev rec x ->Ynn s ev rec u/\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
refine(prefix_price_sound(running(spendable x ev))_ _ _ _ _ _ _ _ _ _ Walk Check Visit(conj Seed(N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal(@Yx _)E)).
- exact(price_step _).
Qed.
Lemma Yidf err x u p:reached(Ydu(Yh f0))h p x ->evaluate(p,x)=(Some(Exception evm_tag err),u) ->prefix_gas(evm_free YeU)Yh9K p=true ->Ynn s ev rec x ->Ynn s ev rec u/\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
set(I:=running(spendable x ev)).
assert(Transfer:forall y z,Yx z=Yx y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z)by(intros y z E _ _;exact(moved _ y z E)).
refine(Yh9O I _ _ _ Yh9K _ _(proj1 M) (evm_free YeU) (fun _ A=>A)p Check x u err Visit Walk(conj Seed(N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal(@Yx _)E)).
- intros f Name.
unfold Yh9K in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
+exact(price_step _ f Name).
+intros site y args b ls rt z val Here At Iy Enter Body.
assert(Ar:Qbf.arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At Iy Enter Body Logic.I).
- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(YN _ _(proj1 M)_ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Transfer y z(YbNo(set_locals ls(dec_clock y))z _ _ Cy Body)D B Iy).
+exfalso;exact(YjH(b,set_locals ls(dec_clock y))Cy(YsZ y f args b ls rt Cy Enter(Yh9M f Name Other))_ _ Body val eq_refl).
Qed.
End Pricing.
End QcYx.
Module QcYy.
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
Import Qb2 QT Qb1 QaF Qap Qcf Qft QbD Qah QcMS Qpf QQ QjM Qac Qai QJ Qab QcYx QcRu QY QaJ QN QG QAu Qg7 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yidg input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=244 \/op=250) ->eval a Yar=Some(ValWord(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->Yad a ev ->YZ a ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->forall h,reached Yz a(Yh(Yax op))h ->Yj h=Yj a ->Yidd h(Yax op)ev rec.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:Ygd op=Yax op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y7T input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
intros site f args x p ls rt val z KindW Here At Ix Enter Eval.
assert(W:Ydz Yh4 f=true)by(destruct KindW as[->|[->| ->]];reflexivity).
assert(Ne:f<>strlit "extend_memory")by(destruct KindW as[->|[->| ->]];discriminate).
exact(YiLl input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt _ z At Ix Enter Eval Logic.I).
Qed.
End QcYy.
Module QcYz.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbtZ QbtG QbtH QbtI QbtE Qbt7 QbsE Qbta QbtM QbtF QbtN Qji Qawh QBV QT Qb1 Qee Qap Qbl QaG Qft QbD QtB QaM QQ Qa5t Qf2 Qfx Qac QJ Qab Qaj QcYx QlI QN Qge Qa52 QH3 QSe QTd Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yidh(s:S)h op ev rec x:let f0:=Yax op in let body:=Yh f0 in let pre:=Ydu body in(op=244 \/op=250) ->Yj h=Yj s ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yidd h f0 ev rec ->YdU s ev ->caller_path Yu8(request_site(YQW body))x body h ->Ynn s ev rec x/\spendable x ev+100<=spendable s ev.
Proof.
intros f0 body pre Op H Buffer Arena M Fr Gap Stack Writers Len Path.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(E:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Cut:prefix_target(fun p=>YgI p||Yu8 p) []body=Some(request_site(YQW body)))by(unfold body;destruct Kind as[->| ->];reflexivity).
pose proof(Yh8x _ _ _ _ Path Cut eq_refl)as P.
assert(A:prefix_target(fun p=>Yu8 p||Yaoc p) []pre=Some(Y6P(after_access pre)))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YX1 _ _ _ _ _ _ _ P A eq_refl)as(u&Early&Rest).
assert(Pre:prefix_gas Yaoc Yh8i pre=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
pose proof(Yh8E(Yh8e ev) (Yh8f ev) (Yh8g ev)_ _ _(fun f=>Yh8j(before_mark Yaoc pre)h ev f Mh Fr)_ _ _ _ _ Early Pre(reached_root _ _))as Kept.
destruct(Kept E)as(Eu&I).
change(spendable u ev<=spendable(Yj h)ev)in I;rewrite H in I;change(spendable u ev<=spendable s ev)in I.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
assert(Mark:Y8u(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(A2:prefix_target(fun p=>Y8u p||Yaoc p) []pre=Some(Y6P(after_access pre)))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(B:prefix_target(fun p=>Yu8 p||Y8u p) []pre=Some(after_access pre))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:Yu8(after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YX1 _ _ _ _ _ _ _ P B Off)as(v&Init&Walk).
destruct(YX1 _ _ _ _ _ _ _ Init A2 eq_refl)as(w&Entry&Debit).
assert(u=w)by exact(Y2P _ _ _ _ _ _ Early Entry);subst w.
pose proof(Yh8y u v ev _(path_mapped _ _ _ _ Mh Visit)Fr Eu Mark Debit)as Fee.
assert(Check:prefix_gas Yu8 middle_calls(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(Yh8v _ _ _ _ _ Init)as(y&Eval&Same).
assert(V:Ynn s ev rec v).
{ apply(YKh s y v ev rec(f_equal(@Yx _)(eq_sym Same))).
refine(Yh8p h y s ev rec f0 Kind Mh Fr Gap _ Eval).
apply(YKh s s h ev rec(f_equal(@Yx _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
destruct(Yide s h f0 ev rec Mh Fr Gap Writers _ v x _(cut_path_reaches _ _ _ _ _ Init)Walk Check V)as(End&J).
split;[exact End|lia].
Qed.
Lemma Yidi(s:S)h op ev rec t err:let f0:=Yax op in let body:=Yh f0 in let pre:=Ydu body in(op=244 \/op=250) ->Yj h=Yj s ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yidd h f0 ev rec ->YdU s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->Ysx s t ev rec.
Proof.
intros f0 body pre Op H Buffer Arena M Fr Gap Stack Writers Len Run.
assert(Kind:f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall)by(unfold f0;destruct Op as[->| ->];[right|left];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(E:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Start:Ynn s ev rec h).
{ apply(YKh s s h ev rec(f_equal(@Yx _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,Ynn s ev rec z ->spendable z ev<=spendable h ev ->Ysx s z ev rec).
{ intros z(((((Ez&Cz&Em&_) &_) &Obs) &_) &Al)Pay.
change(spendable z ev<=spendable(Yj h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target Y8u[]pre=Some(after_access pre))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YDG _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|(v&last&Init&Site&Body)].
- apply(Final t).
+assert(Check:Yjk Yns(effect_function Yh8l 5)(Yh8k f0)=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(Yh8o _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+exact(Yh9J h t f0 ev _ Kind Mh Fr E Early eq_refl).
- destruct(Ykq _ _ _ _ _ Init _ _ Body)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yh8v _ _ _ _ _ Init)as(y&Eval&Same).
assert(V:Ynn s ev rec v).
{ apply(YKh s y v ev rec(f_equal(@Yx _)(eq_sym Same))).
exact(Yh8p h y s ev rec f0 Kind Mh Fr Gap Start Eval). }
destruct(Yidf s h f0 ev rec Mh Fr Gap Writers err v last _ Site Body(Yh9L f0 Kind)V)as(Keep&J).
change(Ysx s(Yj t)ev rec);rewrite Exit;apply(Final last).
+exact Keep.
+transitivity(spendable v ev);[exact J|].
change(spendable(Yj v)ev<=spendable h ev);rewrite<-Same.
exact(Yh9J h y f0 ev _ Kind Mh Fr E Eval Logic.I).
Qed.
End QcYz.
Module QcZ0.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbtI Qbti Qbu1 QbsE QbsD QNA QbtU QbtY Qbth QT Qb1 Qee Qap Qft QbD Qah QaM QQ Qac Qai QgV QJ Qab QcYx QcYz QY QN QG Qge QH3 Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yidj input ctxt s0 k sys lower(s h:S)op t ret ev rec:let f0:=Yax op in let body:=Yh f0 in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->(op=244 \/op=250) ->Yj h=Yj s ->evaluate(body,h)=(ret,t) ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yidd h f0 ev rec ->YdU s ev ->match ret with|Some(panSem.Return _) =>YmV s t ev rec|Some(Exception tag _) =>tag=strlit "EvmErr" ->Ysx s t ev rec|_=>True end.
Proof.
intros f0 body D start main Sys Hit U P Time Op H Run Buf Arena Mx Fr Gap St W Len.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Price:forall x,caller_path Yu8(request_site(YQW body))x body h ->Ynn s ev rec x/\spendable x ev+2<=spendable s ev).
{ intros x Path.
destruct(Yidh s h op ev rec x Op H Buf Arena Mx Fr Gap St W Len Path)as(View&Fee).
split;[exact View|lia]. }
destruct ret as[[| | | |value|tag err|event]|];try exact Logic.I.
- refine(Yh9A start s h t op ev rec value Op M(reached_trans _ _ _ _ _ _ Sys Hit)Fr Gap Run Price _).
intros en mid gas Path Quiet Arg Stack Obs Align Credit Body.
pose proof(reached_trans _ _ _ _ _ _ Hit Path)as At.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Reach.
pose proof(YwF input ctxt s0 k lower en D U P Reach(N.le_trans _ _ _ Time(Yxt _ _ _ _ At)))as Ga.
destruct(Yh9X s en mid ev rec gas(proj1(path_mapped _ _ _ _ M Reach))Fr Gap Ga Stack Obs Align Arg Credit Body)as(u&fin&rv&m&fp&bank&Site&Child&Same&Cm&Kind&Keys&Ev&Cur&Sp&Fp&Floor&Fits&Below&Gas&Bank&Transfer&_&_&_&Seen&Al&Paid).
change(YmV s(Yj mid)ev rec);rewrite Same.
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(reached_trans _ _ _ _ _ _ Sys R)as Ru.
pose proof(Yh9a input ctxt s0 k lower u D U P Ru(N.le_trans _ _ _ Time(Yxt _ _ _ _ R)))as Gu.
exact(YhAC input ctxt s0 k s u fin rv ev rec m fp bank gas D M Fr Gap Gu Ru Child Cm Kind Keys Ev Cur Sp Fp Floor Fits Below Gas Bank(or_introl(Transfer Quiet))Seen Al Paid).
- intros ->.
refine(Yh9H start s h t op ev rec err Op M(reached_trans _ _ _ _ _ _ Sys Hit)Fr Gap Run Price _ _).
+intros en Site.
pose proof(reached_trans _ _ _ _ _ _ Hit Site)as R.
exact(YwF input ctxt s0 k lower en D U P(reached_trans _ _ _ _ _ _ Sys R) (N.le_trans _ _ _ Time(Yxt _ _ _ _ R))).
+exact(Yidi s h op ev rec t err Op H Buf Arena Mx Fr Gap St W Len).
Qed.
End QcZ0.
Module Qqo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfY Qas Qgp Qb1 Qee QaF Qcm FrameIterationWork Qa3 QbS Qam QaG Qcj Qbp QaP QQ QbF QaH Qbu Qb7 Qbc Qac Qai QJ Qab QY QN QG Qar.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Import QT QbD.
Import Qbs9 QoL.
Import Qb4 Qf4 QnK QhK QgQ QhV Qzk.
Import Qm1 QcYy QcZ0 QbsF Qq7 QkK.
Definition Yidk(s t:state 64 HostMemory.HostMemory)j:=YbS s t j \/ (~YbS s t j/\exists pc(b:word 8),eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ytg s b/\ ~Ys1 s b/\ List.In(w2n b)[240;241;242;245]).
Theorem Yidl input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let Active:=YhM start head bs pl rows n bo arr tx log buf msg fence first Inv in YidP start head lower Inv Active Yidk ->YidP start head lower Inv Active Yidb.
Proof.
intros D start main M Sys Path TimeSys U P Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In)];[exact(Other(or_introl Done))|].
destruct(classical_dec(w2n b=244 \/w2n b=250))as[Kind|No].
2:{ apply Other;right;split;[exact NC|exists pc,b;refine(conj Pc(conj Fetch(conj NE(conj NS _))))].
cbn[List.In]in In;cbn[List.In];intuition congruence. }
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Prefix))as Visit.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
destruct(Yfo x On)as(w&G&Pos&Tick).
refine(Yh6Z start x y base credit j pc b M At On Run Bank Arena Meter Cap Work NC Pc Fetch In _).
intros en u root stack ev rec tail Caller Inside Buffer Frame TimeU Nest Cs Live Aligned Fe Call h z r Hit H Body TimeZ.
destruct(proj2(proj2(proj2 Heads))Prefix Lx en Frame)as(T&_&_&_& (child&cur&aa&ak&Fr&Small&Gap&St&L) &Core&_).
pose proof(Ygw _ _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Ix.
assert(Ex:YaE en ev rec)by(change(YaE(Yj en)ev rec);now rewrite Frame).
pose proof(proj1 Ex)as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(proj2 L)as((fl&Rows) &Child).
destruct(YyV en fl ev aa ak msg Rows Child)as(W1&W2).
pose proof(Yi2 input ctxt s0 k en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Caller Ix)as Layout.
assert(Buf:Yad en ev)by(change(Yad(Yj en)ev);now rewrite Frame).
assert(Ga:YZ en)by(change(YZ(Yj en));now rewrite Frame).
pose proof(Yidg input ctxt s0 k lower en u(w2n b)ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D U P Caller Call ltac:(lia)Kind Fe Fr Gap Ex Buf Ga T Layout Child W1 W2 h Hit H)as Writers.
pose proof(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w G Pos Tick))Inside)as Disp.
exact(Yidj input ctxt s0 k sys lower en h(w2n b)z r ev rec D Sys(reached_trans _ _ _ _ _ _ Disp Hit)U P TimeSys Kind H Body Buf Ga(path_mapped _ _ _ _ M Caller)Fr Gap Ex Writers ltac:(change(YdU(Yj en)ev);rewrite Frame;exact Aligned)).
Qed.
End Qqo.
Module QcZ1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbf QbtI Qzk QbtF QbsR QbuV QbuW Qbu7 Qbu8 Qyd QzG QO8 QZ QT Qee Qaa Qap Qcf Qbl QgJ QaV QV1 QtB QbOP Qql QaM QAB QQ QjM Qf2 Qac Q4e Q3r Qaf Qaq QJ Qaj QN Qa2 Qge Qa9N QH3 Qak Qa7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Yidm(h:S)f0 ev rec:=forall site f args x p ls rt val z, (f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "is_account_alive") ->YJ site f args ->reached(before_mark Yb8(Yh f0))h site x ->rjbL x ev rec x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->rjbL x ev rec z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Section Pricing.
Context(s h:S) (f0:decl 64) (ev rec:word 64).
Hypothesis M:mapped h.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Hypothesis Writers:Yidm h f0 ev rec.
Local Definition running(limit:N)(y:S):=Ynn s ev rec y/\spendable y ev<=limit.
Local Lemma moved limit y z:Yx z=Yx y ->running limit y ->running limit z.
Proof.
intros E(V&Y);split;[exact(YKh s y z ev rec E V)|].
unfold spendable,Ybw,Yl;rewrite(f_equal fst E:memory z=memory y);exact Y.
Qed.
Local Lemma price_step limit f:YhAP f=true ->forall site y args b ls rt z val,YJ site f args ->reached(before_mark Yb8(Yh f0))h site y ->running limit y ->QJ.entry_call y f args b ls rt ->evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return val),z) ->running limit z.
Proof.
intros Name site y args b ls rt z val Here At(V&Y)Enter Body.
apply existsb_exists in Name as(g&InG&Eq);apply bool_decide_spec in Eq;subst f.
cbn[List.map List.In]in InG.
destruct V as((Bank&Bf&Ga) &Len).
pose proof(proj1 Bank)as Sx.
destruct(classic(g=strlit "charge_gas"))as[->|Other].
- assert(Good:Yah(Some(panSem.Return val)))by exact Logic.I.
split.
+split.
*split;[exact(Yli _ h s ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here y b ls rt _ z At Bank Enter Body Good)|].
exact(proj2(YwD _ h ev rec M Fr site _ args(or_intror(or_introl eq_refl))Here y b ls rt _ z At(conj Sx(conj Bf Ga))Enter Body Good)).
*exact(proj2(YffZ _ h ev rec M Fr Gap site(strlit "charge_gas")args eq_refl Here y b ls rt _ z At(conj Sx Len)Enter Body Good)).
+pose proof(Yh8h ev _ h M Fr y args b ls rt z val Enter(reached_child _ _ _ _ _ _ At(YdIo _ _ _ _ _ _ _ Here Enter))Body)as Down.
exact(N.le_trans _ _ _(proj2(Down(proj1(proj1 Sx))))Y).
- destruct(classic(g=strlit "charge_state_gas"))as[->|Nonstate].
{ assert(Good:Yah(Some(panSem.Return val)))by exact Logic.I.
pose proof(path_mapped _ _ _ _ M At)as My.
pose proof(proj1(proj1 Sx))as Ev.
split.
- split.
+exact(Yfxv _ h s ev rec site args M Fr Gap Here y b ls rt _ z At(conj Bank(conj Bf Ga))Enter Body Good).
+refine(Yty y z ev Len _).
destruct Enter as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 My)QV1.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K' &Fw).
unfold Yl;apply(YHt(set_locals ls(dec_clock y))z ev _ _ _(proj1 My)Ev A K' Fw charge_cw Body).
intros j J Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
- exact(N.le_trans _ _ _(Yh6t y z ev _ args b ls rt _ My Fr Ev(or_intror eq_refl)Enter Body Good)Y). }
destruct(Writers site g args y b ls rt val z ltac:(intuition congruence)Here At(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga))Enter Body)as(((Sz&_) &Bz) &Keep).
assert(High:forall i,i<=192 ->memory z(ev+n2w i)%w=memory y(ev+n2w i)%w).
{ intros i Bound;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_&Room&_);change scratchEnd with 2965299200 in Room;change(dimword 64)with 18446744073709551616;lia. }
split;[|unfold spendable,Ybw,Yl;rewrite !High by lia;exact Y].
split;[|exact(Yty y z ev Len(High 32 ltac:(lia)))].
split;[split;[exact Sz|]|exact Bz].
intros q W;rewrite Keep;[exact(proj2 Bank q W)|].
destruct W as([(i&Small& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Lemma Yidn target x u p:reached(before_mark Yb8(Yh f0))h p x ->caller_path Yu8 target u p x ->value_prefix Yu8 YhAP p=true ->Ynn s ev rec x ->Ynn s ev rec u/\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
refine(value_prefix_sound(running(spendable x ev))_ _ _ _ _ _ _ _ _ _ Walk Check Visit(conj Seed(N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal(@Yx _)E)).
- exact(price_step _).
Qed.
Lemma Yido err x u p:reached(before_mark Yb8(Yh f0))h p x ->evaluate(p,x)=(Some(Exception evm_tag err),u) ->value_prefix(evm_free YeU)YhBQ p=true ->Ynn s ev rec x ->Ynn s ev rec u/\spendable u ev<=spendable x ev.
Proof.
intros Visit Walk Check Seed.
set(I:=running(spendable x ev)).
assert(Transfer:forall y z,Yx z=Yx y ->memaddrs z=memaddrs y ->be z=be y ->I y ->I z)by(intros y z E _ _;exact(moved _ y z E)).
refine(YhBU I _ _ _ YhBQ _ _(proj1 M) (evm_free YeU) (fun _ A=>A)p Check x u err Visit Walk(conj Seed(N.le_refl _))).
- intros y z E;exact(moved _ y z(f_equal(@Yx _)E)).
- intros f Name.
unfold YhBQ in Name;apply Bool.orb_true_iff in Name as[Name|Rd].
+exact(price_step _ f Name).
+intros site y args b ls rt z val Here At Iy Enter Body.
assert(Ar:Qbf.arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ h I f Ar Transfer M site args Here y b ls rt _ z At Iy Enter Body Logic.I).
- intros f Name site y args b ls rt z val Here At Iy Enter Body.
pose proof(YN _ _(proj1 M)_ _ At)as Cy.
destruct(classic(f=strlit "charge_gas"))as[->|Other].
+assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cy Fn Found)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Transfer y z(YbNo(set_locals ls(dec_clock y))z _ _ Cy Body)D B Iy).
+destruct(classic(f=strlit "charge_state_gas"))as[->|OtherState].
*pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ Cy Enter QV1.charge_lookup)as ->.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Transfer y z(YbOl(set_locals ls(dec_clock y))z _ Cy Body)D B Iy).
*exfalso;exact(YjH(b,set_locals ls(dec_clock y))Cy(YsZ y f args b ls rt Cy Enter(YhBS f Name Other OtherState))_ _ Body val eq_refl).
Qed.
End Pricing.
End QcZ1.
Module QcZ2.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbtZ QbtH QbtI QbsE Q9A QO0 QbtM QbZ2 QSf QbuX QbuV Qbu8 QbuE Qas QzG Qji QBV QT Qb1 Qee Qap Qbl QaG Qft QbD QtB QaM QQ Qf2 Qfx QJ Qab Qaj QN Qge Qa52 QSe Qar QcZ1.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yidp(s h:S)op ev rec t err:let f0:=Yax op in let body:=Yh f0 in let pre:=before_mark Yb8 body in(op=241 \/op=242) ->Yj h=Yj s ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yidm h f0 ev rec ->YdU s ev ->evaluate(pre,h)=(Some(Exception evm_tag err),t) ->Ysx s t ev rec.
Proof.
intros f0 body pre Op H Buffer Arena M Fr Gap Stack Writers Len Run.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(E:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
assert(Start:Ynn s ev rec h).
{ apply(YKh s s h ev rec(f_equal(@Yx _)H)).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Final:forall z,Ynn s ev rec z ->spendable z ev<=spendable h ev ->Ysx s z ev rec).
{ intros z(((((Ez&Cz&Em&_) &_) &Obs) &_) &Al)Pay.
change(spendable z ev<=spendable(Yj h)ev)in Pay;rewrite H in Pay.
exact(conj Ez(conj Cz(conj Em(conj Obs(conj Al Pay))))). }
assert(Cut:prefix_target Y8u[]pre=Some(after_access pre))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YDG _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|(v&last&Init&Site&Body)].
- apply(Final t).
+assert(Check:Yjk Yns(effect_function Yh8l 5)(YhAj f0)=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(Yh8o _ h t s ev rec _ Check Mh Fr Gap Start Early eq_refl).
+exact(Yh9I h t _ ev _(YhAk f0 Kind)Mh Fr E Early eq_refl).
- destruct(Ykq _ _ _ _ _ Init _ _ Body)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yh8v _ _ _ _ _ Init)as(y&Eval&Same).
assert(V:Ynn s ev rec v).
{ apply(YKh s y v ev rec(f_equal(@Yx _)(eq_sym Same))).
assert(Check:Yjk Yns(effect_function Yh8l 5)(YhAj f0)=true)by(destruct Kind as[->| ->];vm_compute;reflexivity).
exact(Yh8o _ h y s ev rec _ Check Mh Fr Gap Start Eval Logic.I). }
destruct(Yido s h f0 ev rec Mh Fr Gap Writers err v last _ Site Body(YhBR f0 Kind)V)as(Keep&J).
change(Ysx s(Yj t)ev rec);rewrite Exit;apply(Final last Keep).
transitivity(spendable v ev);[exact J|].
change(spendable(Yj v)ev<=spendable h ev);rewrite<-Same.
exact(Yh9I h y _ ev _(YhAk f0 Kind)Mh Fr E Eval Logic.I).
Qed.
End QcZ2.
Module QcZ3.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbtH QbtI QbeW QbtE QbfR QbtB QbuC QbuF Qbu7 Qbu8 QbuD Qbu9 QbuE QbuB QcA QzG Qss QZ QT Qb1 Qee Qap Qa50 Qbl QaG Qft QbD QaM QQ Qac QJ Qab Qaj QcZ1 Qa54 QY QN Qa2 Qge Qa52 QH3 QTd Qar.
Open Scope N_scope.
Import Parameters SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yidq(s:S) (site h:S)op ev rec target:let body:=Yh(Yax op)in(op=241 \/op=242) ->YH ev ->caller_path Yb8 target site body h ->Yj h=Yj s ->Yad s ev ->YZ s ->mapped s ->w2n rec+104<=w2n ev ->YaE s ev rec ->YdU s ev ->Yidm h(Yax op)ev rec ->exists a b c d gas rest,FLOOKUP(locals site)(strlit "value")=Some(YjS a b c d) /\ eval site YJO=Some(ValWord gas) /\ caller_path Yb8 target site(YPn body)rest/\ reached body h(YPn body)rest/\YF rest ev/\ spendable rest ev+w2n gas+100+YaoW(YjS a b c d)<=spendable s ev.
Proof.
intros body Kind Fr Path H Buf Arena Ms Gap St Len Writers.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact Ms).
assert(E:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 St))).
set(pre:=before_mark Yb8 body).
set(region:=Y3S(op=?242)(after_access body)).
assert(Cut:prefix_target(fun p=>Yb8 p||Yaoc p) []body=Some region)by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(YX1 _ _ _ _ _ _ _ Path Cut eq_refl)as(entry&Early&Rest).
pose proof(cut_path_reaches _ _ _ _ _ Early)as R.
pose proof(YhAt _ _ _ _ Early Cut eq_refl)as Access.
assert(Form:before_mark Yb8 region=Y3S(op=?242)(after_access pre))by(unfold region,pre,body;destruct Kind as[->| ->];reflexivity).
rewrite Form in Access.
destruct(value_bound h entry op _ Kind Access)as(a&b&c&d&Val).
assert(Ready:YF entry ev/\spendable entry ev<=spendable h ev/\ ((op=?242)=false ->YhAa entry a b c d)).
{ destruct Kind as[->| ->].
- destruct(YhAs h entry ev _ a b c d Mh Fr E Val Access)as(A&L&T);auto.
- destruct(YhAq _ _ _ _ _ _ Mh Fr E Access eq_refl)as(A&L).
split;[exact A|split;[exact L|discriminate]]. }
destruct Ready as(Act&Initial&Prior).
pose proof(path_mapped _ _ _ _ Mh R)as M.
rename R into ToEntry.
clear Cut Early Form.
assert(Cut:prefix_target(fun p=>Yb8 p||Yu8 p) []region=Some(YhAe(YQW body)))by(unfold region,body;destruct Kind as[->| ->];reflexivity).
destruct(YX1 _ _ _ _ _ _ _ Rest Cut eq_refl)as(x&Early&After).
pose proof(YhAg _ _ _ _ Early Cut eq_refl)as P.
assert(Form:before_mark Yb8 region=Y3S(op=?242)(after_access pre))by(unfold region,pre,body;destruct Kind as[->| ->];reflexivity).
rewrite Form in P.
assert(B:prefix_target(fun p=>Yu8 p||Y8u p) [] (Y3S(op=?242)(after_access pre))=Some(after_access pre))by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Off:Yu8(after_access pre)=false)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
assert(Hit:Y8u(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];reflexivity).
destruct(YX1 _ _ _ _ _ _ _ P B Off)as(v&R&Middle).
pose proof(YhAh _ _ _ _ _ _ _ _ _ M Fr Act Val Prior Hit R)as Fee.
assert(Check:value_prefix Yu8 YhAP(after_access pre)=true)by(unfold pre,body;destruct Kind as[->| ->];vm_compute;reflexivity).
assert(Price:caller_path Y8u(after_access pre)v pre h).
{ refine(YhAm _ _ _ _ _ _ _ _ Access _ eq_refl R).
unfold pre,body;destruct Kind as[->| ->];reflexivity. }
assert(V:Ynn s ev rec v).
{ destruct(YfS _ _ _ _ _ Price)as(z&Exec&Eq).
apply(YKh s z v ev rec(eq_sym Eq)).
refine(Yh8o _ h z s ev rec None _ Mh Fr Gap _ Exec Logic.I).
- unfold pre,body;destruct Kind as[->| ->];vm_compute;reflexivity.
- refine(YKh s s h ev rec(f_equal(@Yx _)H)_).
exact(conj(conj(conj St(fun _ _=>eq_refl))(conj Buf Arena))Len). }
destruct(Yidn s h(Yax op)ev rec Mh Fr Gap Writers _ v x _(cut_path_reaches _ _ _ _ _ Price)Middle Check V)as(L&Less).
pose proof(proj1(proj1(proj1(proj1(proj1 L)))))as Ex.
assert(Stable:preserves_to Yu8(strlit "value")region=true)by(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity).
pose proof(path_local _ _ _ _ _ _ Early Stable)as Value.
pose proof(cut_path_reaches _ _ _ _ _ Early)as Visit.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct(YhAf _ _ _ _(proj1 Mx)After)as(u&request&Walk&Step&Req&Keep&Same).
rewrite Value,Val in Keep.
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd Same:globals u=globals x);exact Ex).
destruct(YhAW u site op ev request _ target Kind Keep(path_mapped _ _ _ _ Mx Step)Fr Eu Req Walk)as(gas&rest&Field&More&Rr&Er&Debit).
exists a,b,c,d,gas,rest;split.
{ rewrite(path_local _ _ _ _ _(strlit "value")Rest ltac:(unfold region,body;destruct Kind as[->| ->];vm_compute;reflexivity));exact Val. }
refine(conj Field(conj More(conj(reached_trans _ _ _ _ _ _ ToEntry(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Step Rr)))(conj Er _)))).
change(spendable entry ev<=spendable(Yj h)ev)in Initial;rewrite H in Initial.
assert(Eq:spendable u ev=spendable x ev)by(unfold spendable,Qa2.Ybw,Yl;rewrite(f_equal fst Same:memory u=memory x);reflexivity).
eapply N.le_trans;[|exact Initial]. clear -Debit Eq Less Fee. lia.
Qed.
End QcZ3.
Module QcZ4.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.
Import Qbf QbtI QuM QbeZ QKv QbeY QcA QWA QzG QZ QT Qap QaK Qam QaG Qft QaM QQ Qac Qaq QJ Qa5 QY QN Qa2 Qge Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Lemma Yidr {F} target(o:state 64 F) (u next:state 64 F)q ev(rec:word 64):mapped next ->YH ev ->w2n rec+104<=w2n ev ->YF next ev ->Ynn o ev rec next ->caller_path Yb8 target u(Dec(strlit "reservoir")One(Ybc(strlit "ev")72)(Seq YgeA q))next ->exists x,reached(Dec(strlit "reservoir")One(Ybc(strlit "ev")72)(Seq YgeA q))next q x/\ caller_path Yb8 target u q x/\Ynn o ev rec x/\spendable x ev=spendable next ev.
Proof.
intros Mnext Fr Gap Ev View Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _(Seq _ _)_|- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(YgeA,?st)=(None,?last) |- _=>exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];split;[refine(Yh8o YgeA st last o ev rec None _ _ Fr Gap View E Logic.I); [vm_compute;reflexivity|exact Mnext]|destruct(YbT _ _ _ _ _ _(YdQ st _ ev 72 Ev) (eq_refl:eval st(panLang.Const(n2w 0))=Some(ValWord(n2w 0)))E)as(_&_&Keep);unfold spendable,Ybw,Yl;rewrite !Keep by(intro Bad;apply YdI in Bad;change(dimword 64)with 18446744073709551616 in*;lia);reflexivity]end.
Qed.
Definition Yids {F} op(h o:state 64 F)ev rec:Prop:=forall site x args b ls rt val z,caller_path sender_site site x(YeM op)h ->sender_site site=true ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->Ynn o ev rec x ->Ynn o ev rec z/\spendable z ev=spendable x ev.
Lemma Yidt {F} op(h next u o:state 64 F)ev(rec:word 64)target: (op=241 \/op=242) ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->Yids op h o ev rec ->reached(Yh(Yax op))h(Y9p op)next ->Ynn o ev rec next ->caller_path Yb8 target u(Y9p op)next ->Ynn o ev rec u/\spendable u ev=spendable next ev.
Proof.
intros Op M Fr Gap Keep R View Path.
pose proof(proj1 M)as C.
pose proof(proj1(proj1(proj1(proj1(proj1 View)))))as Ev.
pose proof(path_mapped _ _ _ _ M R)as Mnext.
destruct(YgeB op Op)as(Layout&Bind&Pure&Check&First).
rewrite Layout in R,Path.
destruct(Yidr _ o _ _ _ _ _ Mnext Fr Gap Ev View Path)as(x&Site&Tail&Len&Pay).
pose proof(reached_trans _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(Yge9 _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(YgeC _ _ _ _ _ Tail)as(b&ls&rt&val&z&Entry&Run&After).
pose proof(Keep _ x(sender_args op)b ls rt val z Cut eq_refl(conj eq_refl eq_refl)Entry Run Len)as(Same&Debit).
destruct(YfS _ _ _ _ _ After)as(y&Eval&Data).
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(YlT _ _ _ _ At)C)).
pose proof(YdJ _(Yb3 12)_ Pure(set_var(strlit "sender")val(set_locals(locals x)z))y _ Cz Eval)as Back.
split;[exact(YKh o z u ev rec(eq_trans(eq_sym Data)Back)Same)|].
rewrite<-Pay,<-Debit;unfold spendable,Ybw,Yl;now rewrite(f_equal fst(eq_trans(eq_sym Data)Back):memory u=memory z).
Qed.
End QcZ4.
Module QcZ5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbtH QbtI QbtE QbuC QbuJ QbuI Qbu7 Qbu8 QcA QzG QT Qb1 Qee Qap Qbl Qft QbD QaM QQ Qac QbeT QJ Qab Qaj QcZ1 Qa54 QN Qa52 QH3 QTd Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yidu(s h:S)op ev rec rest:let f0:=Yax op in(op=241 \/op=242) ->Yj h=Yj s ->Yad s ev ->YZ s ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yidm h f0 ev rec ->YdU s ev ->let body:=Yh f0 in reached body h(YPn body)rest ->Ynn s ev rec rest.
Proof.
intros f0 Op H Buffer Arena Mh Fr Gap Stack Writers Len body R.
pose proof(YddU op h rest Op(proj1 Mh)R)as Exp.
assert(Cut:prefix_target(fun p=>Yb8 p||Ysz p) []body=Some(YPn body))by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(YhAz _ _ _ _ Exp Cut ltac:(unfold body,f0;destruct Op as[->| ->];reflexivity))as E.
set(pre:=before_mark Yb8 body)in*.
assert(A:prefix_target(fun p=>Ysz p||Y8u p) []pre=Some(after_access pre))by(unfold pre,body,f0;destruct Op as[->| ->];reflexivity).
destruct(YX1 _ _ _ _ _ _ _ E A ltac:(unfold pre,body,f0;destruct Op as[->| ->];reflexivity))as(v&Price&More).
assert(B:prefix_target(fun p=>Ysz p||Yu8 p) [] (after_access pre)=Some(YhAe(YQW pre)))by(unfold pre,body,f0;destruct Op as[->| ->];reflexivity).
destruct(YX1 _ _ _ _ _ _ _ More B eq_refl)as(x&Middle&EndPath).
assert(V:Ynn s ev rec v).
{ destruct(YfS _ _ _ _ _ Price)as(z&Exec&Eq).
apply(YKh s z v ev rec(eq_sym Eq)).
refine(Yh8o _ h z s ev rec None _ Mh Fr Gap _ Exec Logic.I).
- unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
- refine(YKh s s h ev rec(f_equal(@Yx _)H)_).
exact(conj(conj(conj Stack(fun _ _=>eq_refl))(conj Buffer Arena))Len). }
assert(Check:value_prefix Yu8 YhAP(after_access pre)=true)by(unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity).
destruct(Yidn s h f0 ev rec Mh Fr Gap Writers _ v x _(cut_path_reaches _ _ _ _ _ Price)Middle Check V)as(Vx&_).
pose proof(path_mapped _ _ _ _ Mh(cut_path_reaches _ _ _ _ _ Price))as Mv.
pose proof(path_mapped _ _ _ _ Mv(cut_path_reaches _ _ _ _ _ Middle))as Mx.
destruct(YfS _ _ _ _ _ EndPath)as(y&Eval&Same).
apply(YKh s y rest ev rec(eq_sym Same)).
refine(Yh8o _ x y s ev rec None _ Mx Fr Gap Vx Eval Logic.I).
- unfold pre,body,f0;destruct Op as[->| ->];vm_compute;reflexivity.
Qed.
End QcZ5.
Module QcZ6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbtI QbtQ QuM QbtB QbeY QbuJ QzG Qss QkC QZ QT Qb1 Qee Qaa Qap Qa50 Qft QbD Qxa QUX QaY QaM QQ Qac Qaq QJ Qab QcVs QcZ1 QcZ3 QcZ4 QcZ5 Qa54 QY QN QG Qa2 Qge Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yidv(s h start:S)op ev rec site target:let f0:=Yax op in let body:=Yh f0 in(op=241 \/op=242) ->Yj h=Yj s ->Yad s ev ->YZ s ->mapped start ->reached QG.entry_call start body h ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yidm h f0 ev rec -> (forall x node args,YJ node(strlit "get_account")args ->YiVW(YeM op)h x ev rec node(strlit "get_account")args) ->YdU s ev ->caller_path Yb8 target site body h ->Ynn s ev rec site/\ exists a b c d gas,FLOOKUP(locals site)(strlit "value")=Some(YjS a b c d) /\ eval site YJO=Some(ValWord gas) /\ spendable site ev+w2n gas+100+YaoW(YjS a b c d)<=spendable s ev.
Proof.
intros f0 body Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Path.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Ms:mapped s)by(change(mapped(Yj s));rewrite<-H;exact Mh).
destruct(Yidq s site h op ev rec target Op Fr Path H Buffer Arena Ms Gap Stack Len Writers)as(a&b&c&d&gas&rest&Val&Field&Walk&R&Er&Budget).
pose proof(Yidu s h op ev rec rest Op H Buffer Arena Mh Fr Gap Stack Writers Len R)as View.
assert(Shape:YPn body=Seq(discard "extend_memory"[Y6g])(YhB0 body))by(unfold body,f0;destruct Op as[->| ->];reflexivity).
change(reached body h(YPn body)rest)in R.
change(caller_path Yb8 target site(YPn body)rest)in Walk.
rewrite Shape in Walk,R.
destruct(Y42 _ _ _ _ _ _ Walk eq_refl)as(z&Call&Next).
pose proof(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))as Rc.
destruct(Yh93 start rest z s ev rec _ M0(reached_trans _ _ _ _ _ _ Hit Rc)Fr Gap View Call)as(_&Vz&Down).
assert(Sh:YhB0 body=Y9p op)by(unfold body,f0;destruct Op as[->| ->];reflexivity).
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Call))as At.
rewrite Sh in At,Next.
enough(Yids op h s ev rec)as Sender.
{ destruct(Yidt op h z site s ev rec target Op Mh Fr Gap Sender At Vz Next)as(V&Same).
split;[exact V|exists a,b,c,d,gas;split;[exact Val|split;[exact Field|]]].
rewrite Same;clear -Budget Down;lia. }
intros node x args p ls rt val fin Visit Mark Here Enter Run(((St&Obs) &B&A) &L).
destruct(Getter x node args Here x p ls rt _ fin(cut_path_reaches _ _ _ _ _ Visit) (conj(conj St(fun _ _=>eq_refl))(conj B A))Enter Run Logic.I)as(((Sf&_) &Bf&Ga) &Keep).
split.
2:{ unfold spendable,Ybw,Yl.
destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite !Keep by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);reflexivity. }
refine(conj(conj(conj Sf _)(conj Bf Ga))(Yty x fin ev L _)).
- intros q I;rewrite<- (Obs q I);apply Keep.
destruct I as([(off&Low& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
- apply Keep;rewrite Yq by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcZ6.
Module QcZ7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbtI QuM QbsE QbsD Q3c QbtB QbuP QbuT QzG Qss Qji QZ QT QU Qb1 Qee Qap Qa50 Qbl Qft QbD QFJ QCM QRF QaM QQ Qac Qaq QJ Qab Qaj QcVs QcZ1 QcZ2 QcZ6 QN QG Qa2 Qge Qlk QSe Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yidw(s h start:S)op ev rec t r:let f0:=Yax op in let body:=Yh f0 in(op=241 \/op=242) ->Yj h=Yj s ->Yad s ev ->YZ s ->mapped start ->reached QG.entry_call start body h ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yidm h f0 ev rec -> (forall x node args,YJ node(strlit "get_account")args ->YiVW(YeM op)h x ev rec node(strlit "get_account")args) ->YdU s ev ->evaluate(body,h)=(r,t) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YYd s t ev rec r \/exists u target a b c d gas en mid,caller_path Yb8 target u body h/\ FLOOKUP(locals u)(strlit "value")=Some(YjS a b c d) /\ eval u YJO=Some(ValWord gas) /\ reached body h Ybn en/\Yx en=Yx u/\ YFe u en/\Ya en(strlit "gas")gas/\Ynn s ev rec en/\ spendable en ev+w2n gas+100+YaoW(YjS a b c d)<=spendable s ev/\ evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ Yj t=Yj mid/\(exists v,r=Some(panSem.Return v)).
Proof.
intros f0 body Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Run Flow.
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[left|right];reflexivity).
assert(C:exists target,prefix_target Yb8[]body=Some target).
{ unfold body;destruct Kind as[->| ->];[exists YLX;exact(proj1 Y41)|exists YL0;exact(proj1 cc_cut)]. }
destruct C as(target&Cut).
assert(Split:(exists ex,r=Some(Exception(strlit "EvmErr")ex) /\evaluate(before_mark Yb8 body,h)=(r,t)) \/exists u last,caller_path Yb8 target u body h/\reached body h target u/\evaluate(target,u)=(r,last)).
{ destruct Flow as[(v& ->)|(ex& ->)].
- destruct(Yhh _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- destruct(YDG _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;exists ex;auto|now right]. }
destruct Split as[(ex& -> &Early)|(u&last&Path&Site&Bind)].
{ left;assert(Ms:mapped s)by(change(mapped(Yj s));rewrite<-H;exact Mh).
exact(Yidp s h op ev rec t ex Op H Buffer Arena Ms Fr Gap Stack Writers Len Early). }
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(Yidv s h start op ev rec u target Op H Buffer Arena M0 Hit Fr Gap Stack Writers Getter Len Path)as(View&a&b&c&d&gas&Val&Field&Budget).
destruct(YhBO s h u last f0 target r ev rec gas Kind Cut Mh Fr Gap View Field ltac:(lia)Site Bind Flow)as[Done|(en&mid&Reach&Data&Addr&Amount&V&_&Gen&Frame&Ret)].
- left;destruct Flow as[(v& ->)|(ex& ->)].
+change(YmV s(Yj t)ev rec);rewrite Exit;exact Done.
+change(Ysx s(Yj t)ev rec);rewrite Exit;exact Done.
- right;exists u,target,a,b,c,d,gas,en,mid.
refine(conj Path(conj Val(conj Field(conj Reach(conj Data(conj Addr(conj Amount(conj V(conj _(conj Gen(conj(eq_trans Exit Frame)Ret))))))))))).
unfold spendable,Ybw,Yl;rewrite(f_equal fst Data:memory en=memory u);exact Budget.
Qed.
End QcZ7.
Module QcZ8.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbti Qbu1 Qbtw QuM QbsD QbgS Qbth QbuP QcA QT Qb1 Qee Qap Qft QbD Qah QQ QbF Qac QcOJ Qai QgV Qaq QJ Qab QcVs QcZ1 QcZ7 QY QN QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yidx input ctxt s0 k sys lower(s h:S)op ev rec t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) -> (op=241 \/op=242) ->Yj h=Yj s ->Yad s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yidm h f0 ev rec -> (forall x node args,YJ node(strlit "get_account")args ->YiVW(YeM op)h x ev rec node(strlit "get_account")args) ->QcOJ.paid_ready h f0 ->YdU s ev ->let body:=Yh f0 in evaluate(body,h)=(r,t) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YYd s t ev rec r.
Proof.
intros D start main f0 Sys Handler U P Time Op H Buffer Arena Fr Gap Stack Writers Getter Ready Len body Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Yidw s h start op ev rec t r Op H Buffer Arena M(reached_trans _ _ _ _ _ _ Sys Handler)Fr Gap Stack Writers Getter Len Run Flow)as[Done|(u&target&a&b&c&d&gas&en&mid&Path&_&_&Hit&Data&Addr&Arg& (((StackEn&Obs) &_&Ga) &Align) &Credit&Body&Frame&v& ->)];[exact Done|].
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Mg).
pose proof(Y3o _ _ _ _ _ _ Exec Hit Mg(eq_trans Data(eq_sym Mg))Addr(Ready pre u target Exec Path Mg))as Rows.
pose proof(reached_trans _ _ _ _ _ _ Handler Hit)as At.
destruct(Yh9X s en mid ev rec gas(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))Fr Gap Ga StackEn Obs Align Arg ltac:(lia)Body)as(u0&fin&value&m&fp&bank&Site&Child&Same&Cm&Kind&Keys&Ev&Cur&Sp&Fp&Floor0&Fits&Below&Gas&Bank&_&Transfer&Globals&Old&Seen&Al&Paid).
pose proof(YhA2 en u0 m Ga Site Transfer Globals Old Rows)as Rows0.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Entry.
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Reach.
pose proof(N.le_trans _ _ _ Time(Yxt _ _ _ _ Entry))as Bound.
pose proof(Yh9a input ctxt s0 k lower u0 D U P Reach Bound)as G0.
assert(EndTime:lower<=clock fin).
{ destruct(evaluate(main,sys))as[ret last]eqn:Whole;cbn[snd]in Time.
exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _ Entry Whole Child)). }
change(YmV s(Yj t)ev rec);rewrite Frame,Same.
exact(YhAC input ctxt s0 k s u0 fin value ev rec m fp bank gas D M Fr Gap G0 Reach Child Cm Kind Keys Ev Cur Sp Fp Floor0 Fits Below Gas Bank(or_intror(conj Rows0(ex_intro _ lower(conj U(conj P EndTime)))))Seen Al Paid).
Qed.
End QcZ8.
Module QcZ9.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVs Qdl Qb2 QT Qav Qb1 QaF Qap Qcf Qft QbD Qpf QQ QjM QXF Qai Qaq QJ Qab QWj QcZ1 QaJ QN QG Qg7 Qar.
Open Scope N_scope.
Import SourceSemantics Parameters.
Local Opaque evaluate guestAst Yi.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Yidy input ctxt s0 k lower(a u e:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a(Yh(Yax op))e ->evaluate(Yz,a)=(None,u) ->lower<=clock u -> (op=241 \/op=242) ->mapped e ->Yj e=Yj(Ya2 a(n2w op)) ->YH ev ->w2n rec+104<=w2n ev ->YaE a ev rec ->YZ a ->YfM a bs pl rows n bo arr tx log builder msg fence first ->Ybi a ev msg ->YbO a msg 152 ->YbO a msg 160 ->Yad a ev ->Yak a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->Yidm e(Yax op)ev rec.
Proof.
intros D start U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ site name args x b ls rt val z W Here At Ix Enter Run.
assert(Ne:name<>strlit "extend_memory")by(destruct W as[->|[->|[->| ->]]];discriminate).
assert(Wm:Ydz Yh4 name=true \/name=strlit "get_account" \/op=241/\name=strlit "is_account_alive").
{ destruct W as[->|[->|[->|Al]]];try(left;reflexivity).
right;right;split;[|exact Al];destruct Op as[->| ->];[reflexivity|].
pose proof(YaR _ _ alive_closed _ _ _ _(proj1 Me)cc_no_alive At)as No.
subst name;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate No. }
exact(YiVc x input ctxt s0 k lower a u e op ev rec bs pl rows n bo arr tx log builder msg fence first site name args D U P Site Rl Body Low Op Me Fe Fr Gap Ex Arena Lay Links W1 W2 Pb RM Targ Wm Ne Here x b ls rt _ z At Ix Enter Run Logic.I).
Qed.
End QcZ9.
Module QcZA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgA QbSb Qgd BBCopy QbsE QbsD QbgK Qdl QbuP QcE QkC QT Qb1 Qee QaF Qcm FrameIterationWork Qa3 Qap QbS Qam QaG Qft QbD Qah QaI QTa Qcj Qbp QaP QQ QbF QaH QkJ Qac QSU QcOJ QhV Qai Qay QJ QgY Qab QdL QWj QrH QcZ8 QcZ9 QY QN Qgs QDh QG Qao QmT Qfw QkK QpS Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Lemma Yidz input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start(lower+1) ->Yqx start(lower+1) ->YA0 start(lower+1) ->forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->(lower+1)<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=241 \/w2n op=242) ->forall ev rec,YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yz a ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YdU a ev ->YmV a u ev rec.
Proof.
intros D start U P AWH(_&_&_&_&_&_&Lookup)GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Pb Fr Gap Arena Disp Sys TimeSys Align.
pose proof(YiBt _ _(YiBv _ _ _ Lookup))as B.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower+1<=clock u)in Cut;lia).
assert(High:lower+1<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yar=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:(lower+1)<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:(lower+1)<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&Seed&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head(lower+1)Mh Seed Fin Oth x Past On Tx)as AW.
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Lop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&RM&Links&Targ&Carry).
destruct(Yi8i a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Links)as(W1&W2).
pose proof(B head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch ltac:(tauto))as Core.
pose proof(Ygw(dec_clock x)bs pl rows n bo arr tx log builder msg fence first(Ycu a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yi2 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site(YNW(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
assert(TargA:YcA bs tx msg fence first a ev)by exact(Yfh bs tx msg fence first x a ev eq_refl Targ).
assert(Ready:forall h,reached Yz a(Yh(Yax(w2n op)))h ->Yj h=Yj(Ya2 a(n2w(w2n op))) ->paid_ready h(Yax(w2n op))).
{
intros h AtH En pre v tgt Prefix Path Data.
assert(Time:(lower+1)<=clock pre).
{ destruct(evaluate(tgt,v))as[r last]eqn:E.
pose proof(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ AtH(cut_path_reaches _ _ _ _ _ Path))Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as End.
destruct(YAg _ _ _ _ _ Path)as(w&RunW&L).
rewrite Prefix in RunW;injection RunW as<-.
lia. }
destruct(Carry Pb Arena h pre AtH En Prefix Time)as((Cells&Reg) &Tables&Journal).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site AtH))as Mhandler.
refine(Y0B h pre v ev _ tgt bs pl rows n bo arr tx log builder msg fence first _ Mhandler Fr _ Path Tables Journal _).
- destruct Lop as[->| ->];[left|right];reflexivity.
- unfold YF;rewrite(f_equal(@globals _ _)En:globals h=globals a);exact(proj1(proj1 Ex)).
- destruct(YLy 241 x h pre ev bs pl rows n bo arr tx log builder msg fence first Fr En(Ycu a x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Targ(fun _=>Cells) (fun pm addr Ptr Field Key=>Ymd bs tx msg fence first x pre addr Reg Key))as(pm&addr&Ptr&Safe&Old&New&Key).
exists pm,addr;exact(conj Ptr(conj Safe(conj Old(conj(New eq_refl)Key)))).
}
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Lop as[->| ->];cbn[List.In];auto).
assert(Outcome:forall h z r,reached Yz a(Yh(Yax(w2n op)))h ->Yj h=Yj a ->evaluate(Yh(Yax(w2n op)),h)=(r,z) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->YYd a z ev rec r).
{ intros h z r Hit H Eval Flow.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Hit))as Mhit.
refine(Yidx input ctxt s0 k sys lower a h(w2n op)ev rec z r D Sys(reached_trans _ _ _ _ _ _ Disp Hit)U P TimeSys Lop H Pb Arena Fr Gap Ex _ _(Ready h Hit H)Align Eval Flow).
- exact(Yidy input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA).
- intros o node args Here.
exact(YiVc o input ctxt s0 k lower a u h(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first node(strlit "get_account")args D U P Site Hit Body Low Lop Mhit H Fr Gap Ex Arena Lay Links W1 W2 Pb RM TargA(or_intror(or_introl eq_refl))ltac:(discriminate 1)Here). }
refine(Yh6Y(w2n op)Yz a a u ev rec Kind(reached_root _ _)Fa(path_mapped _ _ _ _ M Site)Fr Gap _ _ Body).
- intros h z v Hit H Eval;exact(Outcome _ _ _ Hit H Eval(or_introl(ex_intro _ v eq_refl))).
- intros h z ex Hit H Eval;exact(Outcome _ _ _ Hit H Eval(or_intror(ex_intro _ ex eq_refl))).
Qed.
End QcZA.
Module QcZB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QfZ Qvv QHY Qbfa Qyi QbfZ QbZ QeA Qas Qma QZ QT QU Qan QaF QQ Qai QJ Qab Qzi QY QN Qau Qc5 QG QJz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yci x bs tx msg fence first ca).
Theorem Yie0 input ctxt s0 k d u(entry result:S)m ca o lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_start_child)entry ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->w2n YG<=w2n bs ->FLOOKUP(globals d)(strlit "journal")=Some(ValWord log) ->mapped entry ->Tables entry ->Key entry ca ->Ya entry(strlit "cm")m ->Ya entry(strlit "kind")(n2w 2) ->Yl entry m 32=panSem.Word ca ->FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m) ->YrA o ->evaluate(Yh guestFn_start_child,entry)=(o,result) ->exists z last,Yj result=Yj last/\Y7k entry z/\Y2W entry z/\ (forall q,scratchStart<=w2n q ->w2n m<=w2n q ->memory z q=memory entry q) /\ Tables z/\Key z ca/\Ycb entry z bs tx msg fence first/\ (forall a,YD msg 176 a ->memory z a=memory entry a) /\ reached(Yh guestFn_start_child)entry YWX z/\evaluate(YWX,z)=(o,last).
Proof.
intros D start Site Route U P Run Time Floor J M T K0 Cm Kind Cell Ptr Flow EntryRun.
destruct(Yggk entry result m o(proj1 M)Cm Kind Flow EntryRun)as(z&last&_&Cx&Init&Guard&Tail&Exit).
set(x:=set_var(strlit "csnap")(ValWord(n2w 0))entry)in*.
assert(Path:reached Yz d Yf5 x).
{ refine(reached_trans _ _ _ _ _ _ Route _).
rewrite start_child_exn_shape;eapply reached_child;[eapply reached_child;[apply reached_root|apply dec_run;reflexivity]|apply seq_left_run]. }
assert(Kx:Ya x(strlit "kind")(n2w 2)).
{ unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kind. }
assert(Pre:evaluate(Yf5,x)=(None,z)).
{ rewrite evaluate_eqn;cbn[Yf5 Yh guestFn_start_child body evaluate_body eval].
rewrite Kx;exact Init. }
assert(Jx:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log))by exact(eq_trans(dispatch_journal input ctxt s0 k d _ x _ D Site Path(proj1 journal_globals_fixed))J).
destruct(YiBH bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower d u x z D U P Site Path Run Time M(Yd0 entry x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl T)Jx Floor Cx Cell(Yca entry x _ _ _ _ _ _(Ya0 entry x _ _ _ _ _ eq_refl)K0)Kx Ptr Pre)as(W&Tz&Kz&Hold&Keys&Hi).
exists z,last;refine(conj Exit(conj(Yggl _ _ Kind Init)(conj Keys(conj Hi(conj Tz(conj Kz(conj _(conj W(conj Guard Tail))))))))).
exact(Yfr entry x z _ _ _ _ _(Ya0 entry x _ _ _ _ _ eq_refl)Hold).
Qed.
End Entry.
End QcZB.
Module QcZC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QfZ Qbfb Qvv Qyi QGM Qzv QbsE QyV Qdl QbZ QeA Qas QZ Qhw QT QU Qgp Qan Qee QaF Qaa QbQ Qap Qbk QFc QaG Qah Qj7 QQ Qac Qai QzN QJ Qab QcZB QY Qnc QN Qc5 QG Qa2 Qge Qbb.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yci x bs tx msg fence first ca).
Lemma Yie1 input ctxt s0 k d u lower ev rec(a entry result:S)m sp fp sender ca bank gas o r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->reached Yz d(nonce_tail false)a ->reached(nonce_tail false)a(Yh guestFn_start_child)entry ->evaluate(Yh guestFn_start_child,entry)=(r,result) -> ((o=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,r=Some(panSem.Return rv)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) ->Ya entry(strlit "kind")(n2w 2) ->Yiz entry YfL ->Ya entry(strlit "out_start")(n2w 0) ->Ya entry(strlit "out_size")(n2w 0) ->qbb d ev rec a ->YdU a ev ->spendable a ev+w2n gas+2<=spendable d ev ->w2n YG<=w2n bs ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ybu a bs pl rows n bo arr tx log builder msg fence first ->Ycp bs tx msg fence first a sender ->Yci a bs tx msg fence first ca ->Ya entry(strlit "cm")m ->Ya entry(strlit "contract_address")ca ->Ya entry(strlit "child_mark")sp ->Ya entry(strlit "child_mem_mark")fp ->scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n sp ->w2n sp<=w2n rec ->globals entry=globals a|+ (strlit "scratch_ptr",ValWord m) ->Yl entry m 16=panSem.Word sender ->Yl entry m 32=panSem.Word ca ->Yl entry m 152=Yl a ev 168 ->Yl entry m 160=Yl a ev 176 -> (forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory entry q=memory a q) ->Yl entry m 40=panSem.Word gas ->Yl entry m 48=panSem.Word bank -> (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Ysx d result ev rec) \/exists z final m bank rv sender sp,o=Some(panSem.Return(ValWord(n2w 1))) /\ reached Yz d YeQ z/\evaluate(YeQ,z)=(Some(panSem.Return rv),final) /\ Yj result=Yj final/\Tables z/\Key z ca/\ Ya z(strlit "cm")m/\Ya z(strlit "kind")(n2w 2) /\ Yiz z(strlit "csnap"::YfL) /\ Ya z(strlit "child_mark")sp/\w2n m+176<=w2n sp/\w2n sp<=w2n rec/\ Ya z(strlit "out_start")(n2w 0) /\Ya z(strlit "out_size")(n2w 0) /\ Ya z(strlit "contract_address")ca/\Yl z m 32=panSem.Word ca/\ Yl z m 16=panSem.Word sender/\Ycp bs tx msg fence first z sender/\ FLOOKUP(globals z)(strlit "scratch_ptr")=Some(ValWord m) /\ scratchStart<=w2n m/\w2n m+176<=w2n rec/\ Yl z m 40=panSem.Word gas/\Yl z m 48=panSem.Word bank/\ YF z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\ empty_word z/\Yeu d z ev rec/\YdU z ev/\ spendable z ev+w2n gas+2<=spendable d ev.
Proof.
intros D start Site U P Call Cut Fr Gap Path Next Run Outcome Kind Scalars Start Size((St&Prior) &Buf)Len Credit Floor J T KeyA Created Cm Ca Ms Fs Low Fits Room Cap Gl From To A B Outside Gas Bank.
pose proof(reached_trans _ _ _ _ _ _ Path Next)as Dispatch.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)). pose proof(path_mapped _ _ _ _ M0 Site)as Md.
pose proof(path_mapped _ _ _ _ Md Dispatch)as Me.
pose proof(YghC a entry _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
assert(Pass:Ycb a entry bs tx msg fence first).
{ intros owns R.
refine(Yji a entry bs tx msg fence first owns R(YbH _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros key In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia. }
pose proof(Yca a entry bs tx msg fence first ca Pass Created)as K.
assert(Ptr:FLOOKUP(globals entry)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite Gl,FLOOKUP_UPDATE;reflexivity).
assert(Rflow:YrA r)by(destruct Outcome as[(_&Ret)|(ex& -> & ->)];[now left|right;exists ex;reflexivity]).
destruct(Yie0 bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k d u entry result m ca r lower D Site Dispatch U P Call Cut Floor(eq_trans(eq_sym(dispatch_journal input ctxt s0 k d _ a _ D Site Path(proj1 journal_globals_fixed)))J)Me Te K Cm Kind To Ptr Rflow Run)as(z&final&Exit&Loc&Keys&Hi&Tz&Kz&Hold&Words&Guard&Tail).
assert(High:forall q,w2n m<=w2n q ->memory z q=memory entry q)by(intros;apply Hi;lia).
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
assert(Fields:forall i,i<280 ->Yl z ev i=Yl entry ev i)by(intros;apply High;rewrite Yq by lia;lia).
pose proof(proj1 St)as(Ev&Cur& (w&Empty) &_).
assert(Active:YF z ev)by(unfold YF;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Ev|cbn[frame_keys List.map List.In];auto 8]).
assert(Current:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Cur|cbn[frame_keys List.map List.In];auto 8]).
assert(Em:empty_word z)by(exists w;rewrite Keys,Gl,FLOOKUP_UPDATE;[exact Empty|cbn[frame_keys List.map List.In];auto 8]).
assert(Seen:Yeu d z ev rec).
{ intros q I;assert(H:w2n rec<=w2n q).
{ destruct I as([(i&Small& ->)|Big] &_);[rewrite Yq by lia|];lia. }
rewrite High by lia;rewrite Outside by(right;lia);exact(Prior q I). }
assert(SameCredit:forall i,i=32 \/i=64 \/i=192 ->Yl z ev i=Yl a ev i).
{ intros i I;rewrite Fields by lia;unfold Yl;apply Outside;right;rewrite Yq by lia;lia. }
assert(Le:YdU z ev)by exact(Yty a z ev Len(SameCredit 32 ltac:(auto))).
assert(Paid:spendable z ev+w2n gas+2<=spendable d ev)by(unfold spendable,Ybw;rewrite !SameCredit by auto;exact Credit).
destruct(Yggn entry z final m r(proj1(path_mapped _ _ _ _ Me Guard))Loc Cm Rflow Tail)as[(ex&Err&Same)|(rv&dep&Ret&Cell&Depth&Open&Body)].
- left;exists ex.
destruct Outcome as[(_&val&V)|(_&_&V)];[rewrite Err in V;discriminate V|].
split;[now rewrite<-V|].
change(Ysx d(Yj result)ev rec);rewrite Exit,Same.
exact(conj Active(conj Current(conj Em(conj Seen(conj Le(N.le_trans _ _ _(N.le_add_r _ _) (N.le_trans _ _ _(N.le_add_r _ _)Paid))))))).
- right;exists z,final,m,bank,rv,sender,sp.
destruct Outcome as[(One&_)|(ex&Err&V)];[|rewrite V,Err in Ret;discriminate Ret].
rewrite Ret in Body.
refine(conj One(conj(reached_trans _ _ _ _ _ _ Dispatch(reached_trans _ _ _ _ _ _ Guard Open))(conj Body(conj Exit(conj Tz(conj Kz _)))))).
destruct Loc as(Snap&Names).
split;[unfold Ya;rewrite Names by auto;exact Cm|].
split;[unfold Ya;rewrite Names by auto;exact Kind|].
split.
{ intros key[<-|In];[exact Snap|].
destruct(Scalars key In)as(w0&H);exists w0;unfold Ya;rewrite Names by auto;exact H. }
split;[unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Ms|].
split;[exact Room|split;[exact Cap|]].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfL List.map List.In];auto 8);exact Start|].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfL List.map List.In];auto 8);exact Size|].
split;[unfold Ya;rewrite Names by(right;right;cbn[YfL List.map List.In];auto 8);exact Ca|].
split;[unfold Yl;rewrite High;[exact To|rewrite Yq by lia;lia]|].
split;[unfold Yl;rewrite High;[exact From|rewrite Yq by lia;lia]|].
split.
{ refine(YgB entry z bs tx msg fence first sender Hold _).
exact(YgB a entry bs tx msg fence first sender Pass KeyA). }
split;[rewrite Keys by(cbn[frame_keys List.map List.In];auto 8);exact Ptr|].
split;[lia|split;[lia|]].
pose proof(w2n_lt ev).
split;[unfold Yl;rewrite High;[exact Gas|rewrite Yq by lia;lia]|].
split;[unfold Yl;rewrite High;[exact Bank|rewrite Yq by lia;lia]|].
exact(conj Active(conj Current(conj Em(conj Seen(conj Le Paid))))).
Qed.
End Entry.
End QcZC.
Module QcZD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbtE QbdG QBv QXZ QbcT Qbug Qbuh Qbue QbvA QbtQ Q3c QbdE QbtC Qawh QZ Q6Z Qee Qaa Qap Qbl QUX Q6b Qql QaM QQ Qaq QJ QcVs QY QN QG Qa2 Qge QTd.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem Yie2(start s h:S)ev rec:mapped start ->reached QG.entry_call start(creation_body false)h ->YH ev ->w2n rec+104<=w2n ev -> (forall o site args,YJ site(strlit "get_account")args ->YiVW(creation_prefix false)h o ev rec site(strlit "get_account")args) ->YhCr s h false ev rec.
Proof.
intros M0 At Fr Gap Getter next x Early To More View.
assert(Cut:prefix_target(fun p=>YOB p||account_mark p) [] (creation_body false)=Some YhBf)by reflexivity.
destruct(YX1 _ _ _ _ _ _ _ To Cut eq_refl)as(y&ToY&Bind).
assert(First:prefix_target(fun p=>account_mark p||YhBk p) [] (creation_body false)=Some(YhBt false))by reflexivity.
destruct(YX1 _ _ _ _ _ _ _ ToY First eq_refl)as(z&ToZ&Rest).
pose proof(Y2P _ _ _ _ _ _ ToZ Early)as ->.
destruct(Y42 _ _ _ _ _ _ Rest eq_refl)as(mid&Extend&DecMsg).
pose proof(reached_trans _ _ _ _ _ _ At(cut_path_reaches _ _ _ _ _ Early))as Visit.
destruct(Yh93 start next mid s ev rec[RField 1(Var Local(strlit "x"))]M0(reached_child _ _ _ _ _ _ Visit(seq_left_run _ _ _))Fr Gap View Extend)as(Mm&Vm&Paid).
destruct(YYu _ _ _ _ _ _ _ _ DecMsg eq_refl)as(v&ReadMsg&Last).
pose proof(Y2P _ _ _ _ _ _ Last(at_mark account_mark YhBf(set_var(strlit "msg")v mid)eq_refl))as Eq.
destruct(Yh8a YOB(YYr false)x y(strlit "a")One(strlit "get_account")[YVL](YYr false)eq_refl Bind)as(p&ls&rt&val&out&Entry&Run&Final&_).
pose proof(Y2P _ _ _ _ _ _ Final(at_mark YOB(YYr false)(set_var(strlit "a")val(set_locals(locals y)out))eq_refl))as End.
pose proof(YhBg _ _ _ _ ToY eq_refl eq_refl)as Pick.
assert(Ix:rjbL y ev rec y).
{ rewrite Eq;destruct Vm as(((St&_) &Bf&Ga) &_).
exact(conj(conj St(fun _ _=>eq_refl))(conj Bf Ga)). }
destruct(Getter y(before_mark YjM YhBf) [YVL] (conj eq_refl eq_refl)y p ls rt _ out(cut_path_reaches _ _ _ _ _ Pick)Ix Entry Run Logic.I)as(LiveOut&Keep).
assert(High:forall q,w2n rec<=w2n q ->memory x q=memory mid q)by(intros q Bound;rewrite End;change(memory out q=memory mid q);rewrite(Keep q Bound),Eq;reflexivity).
pose proof Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Slots:forall i,i<=192 ->Yl x ev i=Yl mid ev i).
{ intros i Bound;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ unfold spendable,Qa2.Ybw;rewrite !Slots by lia;exact Paid. }
destruct Vm as(((St&Obs) &Bf&Ga) &Len).
refine(conj(conj(conj _ _)_)(Yty mid x ev Len(Slots 32 ltac:(lia)))).
- rewrite End;exact(proj1(proj1 LiveOut)).
- intros q W;rewrite<-(Obs q W);apply High;destruct W as[[(i&I& ->)|Hi]_];[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia)|];lia.
- rewrite End;exact(proj2 LiveOut).
Qed.
End QcZD.
Module QcZE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QbdG QbdE Qqp Qav Qan QaF Qce QbH Qdc Qe3 Qfd Qaq QJ QaS QN Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example address_floor_checked:check_marks[]Yz=true/\Yg8 Yz=true/\ excludes_site Ynb Yno Yz=true/\ List.forallb(YaD YOB writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yie3 {F}(d x:state 64 F)second:code d=Yi ->YaJ(w2n YG)(globals d) ->reached Yz d(YYr second)x ->forall hp,Yn x hp ->w2n YG<=w2n hp.
Proof.
intros Code Alloc Site hp Ptr.
destruct address_floor_checked as(Marks&Pure&NoInit&Table).
assert(NoReset:forall q y args,reached Yz d q y ->YJ q(strlit "mem_init")args ->False).
{ intros q y args Visit Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaR _ _ Closed _ _ _ _ Code NoInit Visit)as Off.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Mark:YOB(YYr second)=true)by(destruct second;reflexivity).
destruct(Yom Yz d _ Code NoReset YOB Table Marks Pure Alloc _ _ Site Mark)as(h&H&Bound&_).
unfold Yn in Ptr;rewrite Ptr in H;injection H as<-;exact Bound.
Qed.
End QcZE.
Module QcZF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbtI QbtE QbdG QBv QXZ Qbv9 Qbug Qbuh QbvA QbdE QLV Qawh Qag Qgp Qb1 Qan Qee QaF Qap QcB Q6b QaM QQ Qac QJ Qab QcZE QaS QY QmQ QN QG Qge QTd.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Scratch:=(fun x:S=>Yb5 x YcZ YcY YG).
Theorem Yie4(start s d h u next pre:S)second ev rec:mapped start ->reached QG.entry_call start(creation_body second)h ->Scratch h ->code d=Yi ->YaJ(w2n YG)(globals d) ->reached Yz d(creation_body second)h ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->caller_path YjM(YEp second)u(creation_body second)h ->caller_path YhBk(YhBt second)next(creation_body second)h ->Ynn s ev rec next ->evaluate(creation_prefix second,h)=(None,pre) ->YhCr s h second ev rec ->Yeu s pre ev rec/\YdU pre ev/\spendable pre ev<=spendable next ev.
Proof.
intros M At ScratchH Code Alloc Inside Fr Gap Stack Path Early View Exec Middle.
pose proof(path_mapped _ _ _ _ M At)as Mh.
assert(Cut:prefix_target(fun p=>YjM p||YOB p) [] (creation_body second)=Some(YYr second))by(destruct second;reflexivity).
destruct(YX1 _ _ _ _ _ _ _ Path Cut ltac:(destruct second;reflexivity))as(x&To&Rest).
assert(Cut2:prefix_target(fun p=>YOB p||YhBk p) [] (creation_body second)=Some(YhBt second))by(destruct second;reflexivity).
destruct(YX1 _ _ _ _ _ _ _ To Cut2 ltac:(destruct second;reflexivity))as(y&To2&More).
pose proof(Y2P _ _ _ _ _ _ To2 Early)as ->.
destruct(Middle next x Early To More View)as(Vx&Paid).
pose proof(cut_path_reaches _ _ _ _ _ To)as Site.
assert(Layout:Scratch x).
{ destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
assert(Q:keeps_key(strlit "keccak_st")YWF(creation_body second)=true/\ keeps_key(strlit "keccak_pad")YWF(creation_body second)=true)by(destruct second;vm_compute;split;reflexivity).
pose proof(proj2(Yaf _ _ Cs _ h _ x(proj1 Mh)(proj1 Q)Site))as A.
pose proof(proj2(Yaf _ _ Cp _ h _ x(proj1 Mh)(proj2 Q)Site))as B.
unfold Yb5;rewrite A,B;exact ScratchH. }
pose proof(Yie3 d x second Code Alloc(reached_trans _ _ _ _ _ _ Inside Site))as Low.
destruct(YhCq s x u second ev rec(path_mapped _ _ _ _ Mh Site)Fr Gap Vx Layout Low Rest)as((((_&Obs) &_) &Al) &Cost).
destruct(YBE _ _ _ _ _ Path)as(z&Normal&End).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as<-.
change(Yeu s(Yj pre)ev rec/\YdU(Yj pre)ev/\ spendable(Yj pre)ev<=spendable next ev).
rewrite End;refine(conj Obs(conj Al _));change(spendable u ev<=spendable next ev);lia.
Qed.
End QcZF.
Module QcZG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbtI QBv QXZ Qbuh Qbv4 Qyi QbvA QbuP QLV QT QbFY QcMG Qkq QcMP Qaw Qgp Qb1 Qan Qee QaF Qap QaG Qah QbFL QcB Q6b QaM QQ Qac Qai QJ Qab QcZD QcZF QcVs QaS QY QN QG Qge.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yie5(s h t:S)second ev rec r:=forall pre u ls rt mid,let en:=set_locals ls(dec_clock u)in evaluate(creation_prefix second,h)=(None,pre) ->Yj pre=Yj en ->caller_path YjM(YEp second)u(creation_body second)h ->QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt ->reached(creation_body second)h Yby en ->Y47 u en mid t r ->Yeu s pre ev rec ->YdU pre ev ->spendable pre ev+2<=spendable s ev ->YYd s t ev rec r.
Theorem Yie6 input ctxt s0 k lower(s d result h t:S)second r ev rec bs pl rows n bo arr tx log msg fence first builder:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yj d=Yj s ->Yj h=Yj s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,d)=(None,result) ->lower<=clock result ->YaJ(w2n YG)(globals d) ->YaE s ev rec ->YrA r ->YH ev ->w2n rec+104<=w2n ev ->Ynn s ev rec s -> (second=false ->sender_scan h ev rec bs pl rows n bo arr tx log msg fence first builder h) ->Yie5 s h t second ev rec r ->evaluate(creation_body second,h)=(r,t) ->YYd s t ev rec r.
Proof.
intros D start Dispatch Via State E U P DRun Low Alloc Stack Fl Fr Gap View Seed Tail Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Dispatch Via))as M.
destruct(YRt h t second r M Fl Run)as[(ex&Early)|(pre&u&ls&rt&mid&Exec&_&Path&Entry&At&Out)].
- destruct Fl as[(v& ->)|(e& ->)].
+assert(Cut:prefix_target YjM[] (creation_body second)=Some(YEp second))by(destruct second;[exact create2_cut|exact create_cut]).
destruct(Yhh _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(x&last&Path&_).
destruct(YBE _ _ _ _ _ Path)as(z&Normal&_).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Early in Normal;discriminate Normal.
+assert(Ms:mapped s)by(change(mapped(Yj s));rewrite<-E;exact M).
exact(YhCc s h t second ev rec ex E Ms Fr Gap View Early).
- destruct(YBE _ _ _ _ _ Path)as(z&Normal&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in Normal;rewrite Exec in Normal;injection Normal as<-.
assert(Act:YF h ev)by(change(YF(Yj h)ev);rewrite E;exact(proj1(proj1 Stack))).
destruct(creation_charge_site h u second ev M Fr Path Act)as(next&AfterCharge&Early&Visit&V&Pay).
pose proof(YhCd s h next second ev rec E M Fr Gap View Early)as Start.
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start _ Yz M0 Base ltac:(vm_compute;reflexivity)Dispatch)as Scratch.
assert(ScratchH:Yb5 h YcZ YcY YG).
{ unfold Yb5;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals State:globals d=globals s);exact Scratch. }
pose proof(reached_trans _ _ _ _ _ _ Dispatch Via)as AtH.
assert(Middle:YhCr s h second ev rec).
{ destruct second;[exact(YhCs start s h ev rec M0 AtH Fr Gap)|].
refine(Yie2 start s h ev rec M0 AtH Fr Gap _).
intros o node args Here.
refine(YiVZ input ctxt s0 k lower d result h o ev rec YjM(Yh guestFn_op_create)node args D U P Dispatch Via DRun Low Fr Gap Here _).
intros y q vs ret Hit CallE.
destruct(Seed eq_refl)as(Ix& (Idx&Target) &_).
exact(Yi6P start h y ev rec bs pl rows n bo arr tx log builder msg fence first node args q vs ret(proj1 M0)AtH M Fr Gap Ix Idx Target Hit Here CallE). }
destruct(Yie4 start s d h u next pre second ev rec M0 AtH ScratchH(proj1(path_mapped _ _ _ _ M0 Dispatch))Alloc Via Fr Gap Stack Path Early Start Exec Middle)as(Seen&Len&Cost).
change(spendable next ev+12000<=spendable(Yj h)ev)in Pay;rewrite E in Pay.
change(spendable next ev+12000<=spendable s ev)in Pay.
assert(Budget:spendable pre ev+2<=spendable s ev)by lia.
exact(Tail pre u ls rt mid Exec Eq Path Entry At Out Seen Len Budget).
Qed.
End QcZG.
Module QcZH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgA QbSb Qhx Qgd BBCopy QBv QfZ Qyi QbsE QbsD Qdl QbuP QcE QT QU Qkq Q0f Qb1 Qko Qan Qee QaF Qcm FrameIterationWork Qa3 Qap QbS Qam Qft QbD Qah QaI Qcj Qzs QbFM QrE Qql Qbp QaP QQ QaH QkJ Qac Qai Qay QJ Qab Qaj QcZG QcOx QcOY QaS QN QDh QG Qao QpF QcNH Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import HostMemory.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yie7(a:S)op ev rec:=forall d e t r,op=(if d:bool then 245 else 240) ->reached Yz a(YfB d)e ->Yj e=Yj a ->evaluate(YfB d,e)=(r,t) ->YrA r ->forall bs tx msg fence first, (forall pre,evaluate(creation_prefix d,e)=(None,pre) ->launch_cell e ev rec msg 32 pre) -> (forall en,reached(YfB d)e Yby en ->YJh a en ev bs tx msg fence first/\ exists ca,Ya en(strlit "contract_address")ca/\Yci en bs tx msg fence first ca/\YjZ en msg 152) ->Yie5 a e t d ev rec r.
Lemma Yie8 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ynp start(lower+1) ->YAe start(lower+1) ->forall head x y j,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->(lower+1)<=clock y ->Yb4 start x ->source_work YA YR(dec_clock x)=Some j ->forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in Ysv(dec_clock x)y j ->~YbS(dec_clock x)y j ->w2n op<>243 ->w2n op<>253 -> ~(List.In(w2n op)[55;57;62;94;82;83] /\YeD(dec_clock x)) ->w2n op<>32 ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->y=Yku(dec_clock x)u pc ->eval a Yar=Some(ValWord(w2w op)) -> (w2n op=240 \/w2n op=245) ->forall ev rec,YaE a ev rec ->Yad a ev ->YH ev ->w2n rec+104<=w2n ev ->YZ a ->YdU a ev ->Yie7 a(w2n op)ev rec ->YmV a u ev rec.
Proof.
intros D start U P AWH GS head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Pb Fr Gap Arena Align Tail.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
assert(Low:lower<=clock u)by(rewrite Ey in Cut;change(lower+1<=clock u)in Cut;lia).
destruct(GS head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Eop ev rec Ex Fr Gap)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&Ix&Target&Link&Journal&Fields&Links).
pose proof(proj1 Ix)as(hp&old&fresh&warm&Ptr&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(YQH input ctxt s0 k a D Site)as(block&B&Floor).
fold a in Bs;rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k a bs tx D Site Bs Ts Fit ltac:(lia))as Order.
assert(Tx:(lower+1)<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
assert(Th:(lower+1)<=clock head)by(pose proof(Yas _ _ _ _(Yck head x Past))as Ck;lia).
destruct(AWH head At Th)as(bs0&pl0&rows0&n0&bo0&arr0&tx0&log0&builder0&msg0&fence0&first0&Mh&RootWarm&Fin&Oth&_).
pose proof(YKi bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0 head(lower+1)Mh RootWarm Fin Oth x Past On Tx)as AW.
pose proof(Yi9n a ev rec msg bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(Yoz bs0 pl0 rows0 n0 bo0 arr0 tx0 log0 builder0 msg0 fence0 first0(dec_clock x)a eq_refl AW)Ex Link)as Init.
assert(Alloc:YaJ(w2n YG)(globals a))by(exists hp;split;[exact Ptr|split;[clear -Floor Fit Thp Fm Size First;lia|exact Lim]]).
assert(Targ:YcA bs tx msg fence first a ev)by exact(Yfh bs tx msg fence first x a ev eq_refl Target).
assert(Kind:List.In(w2n op)[240;241;242;244;245;250])by(destruct Eop as[->| ->];cbn[List.In];auto 8).
assert(Outcome:forall e t r,reached Yz a(Yh(Yax(w2n op)))e ->Yj e=Yj a ->evaluate(Yh(Yax(w2n op)),e)=(r,t) ->YrA r ->YYd a t ev rec r).
{ intros e t r Handler Ea Eval Flow.
set(d:=(w2n op=?245)%N).
assert(Op:w2n op=(if d then 245 else 240))by(unfold d;destruct Eop as[->| ->];reflexivity).
assert(Decl:Yh(Yax(w2n op))=YfB d)by(rewrite Op;destruct d;reflexivity).
rewrite Decl in Handler,Eval.
destruct(YiEV input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Body Low Ex Fr Gap Pb Arena Ix Targ Link Init Journal Fields Links d e Handler Ea)as(Prefix&Sender).
refine(Yie6 input ctxt s0 k lower a a u e t d r ev rec bs pl rows n bo arr tx log msg fence first builder D Site Handler eq_refl Ea U P Body Low Alloc Ex Flow Fr Gap(conj(conj(conj Ex(fun _ _=>eq_refl))(conj Pb Arena))Align)_(Tail d e t r Op Handler Ea Eval Flow bs tx msg fence first(fun p B=>Prefix p None B Logic.I)Sender)Eval).
intro Is.
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yx HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
exact(conj I(conj(conj(Yfg a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix) (Yfh bs tx msg fence first a e ev Ea Targ))(conj eq_refl(conj eq_refl(fun H=>H))))). }
refine(Yh6Y(w2n op)Yz a a u ev rec Kind(reached_root _ _)Fetch(path_mapped _ _ _ _ M Site)Fr Gap _ _ Body).
- intros h z v Hit H Eval;exact(Outcome _ _ _ Hit H Eval(or_introl(ex_intro _ v eq_refl))).
- intros h z ex Hit H Eval;exact(Outcome _ _ _ Hit H Eval(or_intror(ex_intro _ ex eq_refl))).
Qed.
End QcZH.
Module QcZI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QbcX Qdl QbZ QZ QT QU Qkq Q0f QcMr Qea Qgp Qvj Qb1 QaF Qaa QrE QbF Qw7 QSU QQH QWL Qai QJ QY QN Qkc QG Qa2 Qge Qa7 Qs4 Qj7 QbD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Theorem Yie9 input ctxt s0 k lower(a u h x:S)ev rec bs tx msg fence first ls z val addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YJh a h ev bs tx msg fence first ->YaE h ev rec ->w2n rec+104<=w2n ev ->Yad h ev ->YK6 h x ev ->let g:=set_locals ls(dec_clock x)in reached Yby h(Yh guestFn_get_account)g ->Ya g(strlit "addr")addr ->Ycp bs tx msg fence first h addr ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in qbb h ev rec post/\Yeu h post ev rec/\Yl post ev 32=Yl h ev 32/\ spendable post ev=spendable h ev.
Proof.
intros Decl start U P Site Rd DRun Cut(pl&rows&n&bo&arr&log&builder&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&LoSp&Le&Link&Tables&Journal)Stack Gap Buf Clear g Child Addr Key0 Body post.
pose proof(Yi91 h x ev Fr Clear)as Outer.
destruct(YCl h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
destruct Outer as(D&B&Keys&Writes).
pose proof(proj2(YFQ ev bs pl rows n bo arr tx log builder msg fence first h x(conj Ev Idx)Keys ltac:(rewrite(proj1 Clear);reflexivity)D B(fun a A=>Writes a(or_introl A))))as Ix.
pose proof(Ymd bs tx msg fence first h x addr Pass Key0)as Key.
pose proof(Yfg x g _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ig.
assert(Kg:Ycp bs tx msg fence first g addr).
{ refine(Ymd bs tx msg fence first x g addr _ Key).
intros owns R;exists owns;exact(conj(Ya0 x g bs tx msg fence first eq_refl owns R)(fun _ _ X=>X)). }
assert(Phase:YH4 true g tx addr).
{ destruct(YwL bs tx msg fence first g addr Kg(proj2(proj2 Ig)))as[[Low|High]|[Res _]].
- left;exact(proj1(Ygo g bs tx addr(proj2(proj2 Ig))(Yi6E g bs pl rows n bo arr tx log builder msg fence first addr Ig Low))).
- left;left;exact(conj(proj1(proj2(proj2 Ig)))High).
- right;exact Res. }
destruct(Yft h ev rec Stack)as(cur&Cur&Lower&Upper).
assert(Sg:FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord cur)).
{ change(FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord cur));now rewrite(proj1 Clear). }
pose proof(reached_trans _ _ _ _ _ _ Rd Child)as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros q I.
exact(YKL input ctxt s0 k g z val q cur lower bs pl rows n bo arr tx log builder msg fence first Decl(reached_trans _ _ _ _ _ _ Site Hit) (proj1 Ig)addr Phase Addr Sg ltac:(lia)ltac:(lia)U P Body ltac:(lia)). }
assert(Watch:forall q,w2n rec<=w2n q ->(forall i,List.In i[144;152;216] ->q<>(ev+n2w i)%w) ->memory post q=memory h q).
{ intros q I Away;transitivity(memory x q);[exact(High q I)|exact(proj2(proj2(proj2 Clear))q Away)]. }
assert(Top:w2n ev+280<=dimword 64)by(destruct Fr as(_&R&_);change(w2n ev+280<=2965299200)in R;change(dimword 64)with 18446744073709551616;lia).
split.
{ assert(Bx:qbb h ev rec x).
{ refine(Yfy7 h x h ev rec Fr Gap(proj1 Clear)_(conj(conj Stack(fun _ _=>eq_refl))Buf)).
intros q Q;apply(proj2(proj2(proj2 Clear)));intros i I Same;subst q.
destruct Q as[Lo|[Hi|(j&J&Eq)]].
- cbn in I;rewrite Yq in Lo by lia;lia.
- cbn in I;rewrite Yq in Hi by lia;lia.
- apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I,J;lia. }
exact(YqP h z post ev rec eq_refl(Yi4N input ctxt s0 k g z h ev rec val cur lower bs pl rows n bo arr tx log builder msg fence first Decl(reached_trans _ _ _ _ _ _ Site Hit)U P Body ltac:(lia)Fr Gap(proj1 Ig)addr Phase Addr Sg Lower Upper(YqP h x g ev rec eq_refl Bx))). }
split.
- intros q(See&_);apply Watch.
+destruct See as[(i&I& ->)|Hi];[rewrite Yq by lia|];lia.
+intros i I;apply YWr;[exact(YdzQ ev rec q Gap See)|exact Top|cbn in I;lia].
- assert(W:forall i,i=32 \/i=64 \/i=192 ->Yl post ev i=Yl h ev i).
{ intros i I;apply Watch;[rewrite Yq by lia;lia|].
intros j J Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;lia. }
split;[apply W;auto|unfold spendable,Ybw;rewrite !W by auto;reflexivity].
Qed.
End QcZI.
Module QcZJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QWa QbcU QbcX QbcT QfZ Qbuq Qyi Qbv0 QbsE QbsD Qbgd Qdl QbuP QZ QT Qkq Q0f Qgp Qb1 Qee QaF Qah QaM QQ Qac Qai QJ Qab QcZH QcZI QY QN QG Qge Qbuz QbcY QbD Qj7 Qs4 QcNU Q4t.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YieA(a:S)ev rec:=forall w last o,reached Yz a Ygg w ->mapped w ->Yi5Y w ev ->YiAS a w ev ->qbb a ev rec w ->YdU w ev ->spendable w ev+2<=spendable a ev ->YrA o ->evaluate(Ygg,w)=(o,last) ->YSD w last ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Ysx a last ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\YmV a last ev rec).
Lemma YieB input ctxt s0 k lower(a result:S)op ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,result) ->lower<=clock result ->w2n rec+104<=w2n ev ->YieA a ev rec ->Yie7 a op ev rec.
Proof.
intros D start U P Site DRun Low Gap Callback second h t r Kind Via E Run0 Fl bs tx msg fence first Prefix Sender pre u ls rt mid en Exec Eq Origin Entry At Out Prior Len Budget.
destruct(Sender en At)as(Named&ca&LocalKey&KeyCa&Link).
pose proof Named as(pl&rows&n&bo&arr&log&builder&sp&Fr&A&Empty&Idx&Target&_).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
pose proof(proj1(proj1(proj1(Prefix pre Exec))))as Stack.
pose proof(proj1 Stack)as(Ev&Cur&Emp&_).
assert(StackEn:YaE en ev rec)by(change(YaE(Yj en)ev rec);rewrite<-Eq;exact Stack).
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Via At)as Rd.
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Site Rd))as Me.
enough(exists o,evaluate(Yby,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yj t=Yj mid))as(o&Body&Flow&Throw).
{ destruct(YgYZ en mid o Me Flow Body)as[(Back&ex&Fail)|Run].
- pose proof(eq_trans(eq_trans(Throw ex Fail)Back)(eq_sym Eq))as Same.
assert(R:r=Some(Exception(strlit "EvmErr")ex)).
{ destruct Out as[(e& -> &Err&_)|(v&w&Ok&_)];rewrite Fail in Body;[rewrite Body in Err;injection Err as Equal;now rewrite Equal|rewrite Body in Ok;discriminate Ok]. }
subst r;change(Ysx a(Yj t)ev rec);rewrite Same.
refine(conj Ev(conj Cur(conj Emp(conj Prior(conj Len _))))). exact(N.le_trans _ _ _(N.le_add_r _ _)Budget).
- destruct(YgjH en mid ev msg bs tx fence first o Me Fr A Empty Target ltac:(lia)Flow Run)as(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&Arg& (Key&_) &Read&Post&Tail&Exit).
assert(Buf:Yad en ev).
{ change(Yad(Yj en)ev);rewrite<-Eq;exact(proj1(proj2(proj1(Prefix pre Exec)))). }
destruct(Yie9 input ctxt s0 k lower a result en x ev rec bs tx msg fence first ls' z val addr D U P Site Rd DRun Low Named StackEn Gap Buf Clear Visit Arg Key Read)as(Banks&Obs&Size&Debit).
set(post:=set_var(strlit "sender")val(set_locals(locals x)z))in*.
assert(Seen:Yeu a post ev rec).
{ intros q I;rewrite(Obs q I),<-(f_equal memory Eq:memory pre=memory en);exact(Prior q I). }
assert(AlignPost:YdU post ev).
{ refine(Yty pre post ev Len(eq_trans Size _));unfold Yl;now rewrite(f_equal memory Eq:memory pre=memory en). }
assert(Credit:spendable post ev+2<=spendable a ev).
{ rewrite Debit;change(spendable(Yj en)ev+2<=spendable a ev);rewrite<-Eq;exact Budget. }
assert(Result:YSD post last ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Ysx a last ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\YmV a last ev rec)).
{ destruct(YhCP post last ev rec o(path_mapped _ _ _ _ Me Post)Fr Gap(proj1(proj1 Banks))Flow Tail)as[Reject|Warm];[now left|].
destruct Warm as(w&fin&VisitW&Fw&_&RunW&Fend).
pose proof(reached_trans _ _ _ _ _ _ Post VisitW)as PathW.
destruct(YiAX input ctxt s0 k lower a result en w ev bs tx msg fence first D U P Site Rd DRun Low Me Named PathW)as(Row&Index).
assert(Q:qbb a ev rec post)by exact(conj(conj(proj1(proj1 Banks))Seen)(proj2 Banks)).
assert(Lw:YdU w ev)by(change(YdU(Yj w)ev);rewrite Fw;exact AlignPost).
assert(Cw:spendable w ev+2<=spendable a ev)by(change(spendable(Yj w)ev+2<=spendable a ev);rewrite Fw;exact Credit).
pose proof(Callback w fin o(reached_trans _ _ _ _ _ _ Rd PathW) (path_mapped _ _ _ _ Me PathW)Row(Index ca LocalKey KeyCa Link) (Yho a post w ev rec Fw Q)Lw Cw Flow RunW)as Paid.
change(YSD(Yj w) (Yj fin)ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Ysx a(Yj fin)ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\YmV a(Yj fin)ev rec))in Paid.
rewrite Fw,<-Fend in Paid;exact Paid. }
destruct Out as[(ex& -> &Err&Back)|(v&w&Return&Started&Back)].
+rewrite Body in Err;injection Err as ->.
change(YYd a(Yj t)ev rec(Some(Exception(strlit "EvmErr")ex)));rewrite Back,Exit.
destruct Result as[Reject|[(ex0&_&Fault)|(Bad&_)]];[|exact Fault|discriminate Bad].
exact(YhCR a post last ev rec _ Flow Seen AlignPost ltac:(clear -Credit;lia)Reject).
+rewrite Body in Return;injection Return as ->.
change(YYd a(Yj t)ev rec r);rewrite Back.
refine(YhCS a post last u mid w ev rec v r(YI _ _ _ _ Body Me)Fr Gap Fl Seen AlignPost ltac:(clear -Credit;lia)Exit Started _).
destruct Result as[Reject|[(ex&Bad&_)|(Ok&Good)]];[now left|discriminate Bad|].
injection Ok as ->;now right. }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
End QcZJ.
Module QcZK.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QcLj Qbf QT QU Qap QFc Qah QbOQ Qj7 Qs4 QQ QbF Qbc Qac QQH Qai QJ QY Q4V QaJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YieC input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->Yak en bs pl rows n bo arr tx log builder msg fence first ->forall key,YH4 true en tx key ->Ya en(strlit "addr")key ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->qbb o ev rec en ->qbb o ev rec z/\(forall q,w2n rec<=w2n q ->memory z q=memory en q).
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
pose proof(readable_frame true en x tx key eq_refl Kp)as Phase.
assert(Sy:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord sp))by exact(Yi4a x y sp _ Me Sp B).
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(YI _ _ _ _ B Me)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(YdJ _(Yb3 12)_ Check u last _(proj1 My)Rest)as Data.
assert(High:forall a,w2n rec<=w2n a ->memory last a=memory en a).
{ intros a A0;rewrite(f_equal fst Data:memory last=memory u).
exact(Yi4M input ctxt s0 k x y key _ a sp lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ At0 At)Rx Phase eq_refl Sp ltac:(lia)ltac:(lia)U P B ltac:(lia)). }
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals last)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yi4b en _ _(proj1 Men)Whole _(or_introl eq_refl)).
+exact(Yi4b en _ _(proj1 Men)Whole _(or_intror(or_introl eq_refl))).
+exact(Yi4b en _ _(proj1 Men)Whole _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yi4b en _ _(proj1 Men)Whole _(or_intror(or_intror(or_intror eq_refl)))).
+rewrite(f_equal snd Data:globals last=globals u);transitivity(Some(ValWord sp));[exact Sy|symmetry;exact Sp]. }
split;[|exact High].
exact(YqP o last _ ev rec eq_refl(YDV o en last ev rec Fe Gap Gk High Bs Ps)).
Qed.
End QcZK.
Module QcZL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QRV QSI Qbuq Qyi QbsE QbsD QZ QcNU QcNQ Q7n Q4t Qee QaF Qaa QbOQ QCw Qj7 Qs4 Qsl QQ Qf2 Qbr QJ Qab QcZJ QDU QN Qkc Qat Qa2 Qge Qae Qad.
Open Scope N_scope.
Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YieD(a w t:S)ev rec:mapped w ->w2n rec+104<=w2n ev ->Yi5Y w ev ->YiAS a w ev ->qbb a ev rec w ->evaluate(QSI.YsG,w)=(None,t) ->YiAE a t/\qbb a ev rec t/\Yl t ev 32=Yl w ev 32/\spendable t ev=spendable w ev.
Proof.
intros M Gap(hp&row&Cell&Ready&Hp&Lim)Index Q Warm.
split;[exact(YiAT a w t ev M Index Warm)|].
destruct Index as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&Fr&Ev&_&_&K&_).
destruct(Y9O w t ev(Yo row)ca M K Ev(conj(Ycr w ev 168 M Fr ltac:(lia)eq_refl)Cell)Warm)as(en&fin&rv&Entry&Exit&_&Tab&Key&Value&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Hpe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Hp).
pose proof(YOh en fin hp row ca(n2w 1)rv(Yv5 w en hp row Entry Ready)Hpe Lim Me Tab Key Value Body)as High.
destruct(Yft w ev rec(proj1(proj1 Q)))as(sp&_&Low&HighSp).
assert(HL:w2n Yy<=w2n rec)by(change(w2n Yy)with scratchStart;lia).
split.
- pose proof(Yho a w en ev rec Entry Q)as(B&P).
exact(Yho a fin t ev rec Exit(YDV a en fin ev rec Fr Gap(YXd en fin _(proj1 Me)Body)(fun q I=>High q ltac:(lia))B P)).
- assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yl t ev i=Yl w ev i).
{ intros i I;unfold Yl;rewrite(f_equal memory Exit:memory t=memory fin),<-(f_equal memory Entry:memory en=memory w).
apply High;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[apply Keep;auto|unfold spendable,Ybw;rewrite !Keep by auto;reflexivity].
Qed.
Definition YieE(a:S)ev rec:=forall t last o,reached Yz a YgYx t ->mapped t ->YiAE a t ->qbb a ev rec t ->YdU t ev ->spendable t ev+2<=spendable a ev ->YrA o ->evaluate(YgYx,t)=(o,last) ->YSD t last ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Ysx a last ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\YmV a last ev rec).
Lemma YieF(a:S)ev rec:w2n rec+104<=w2n ev ->YieE a ev rec ->YieA a ev rec.
Proof.
intros Gap Next u last o At Mu Row Index Q Len Credit Flow Run.
rewrite YgYy in Run.
destruct(seq_split _ _ _ _ _ Run)as[(w&Warm&Tail)|(_&Bad)].
2:{ exfalso;pose proof Bad as B.
unfold QSI.YsG in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct Flow as[(v& ->)|(ex& ->)].
- destruct(extra.OPT_MMAP _ _)in B;try discriminate B;destruct(lookup_code _ _ _)as[[p[ls0 sh]]|]in B;try discriminate B.
destruct(clock u=?0)in B;try discriminate B;rewrite fix_clock_evaluate in B.
destruct(evaluate(p,_))as[[res|]z]in B;[destruct res|];try discriminate B.
destruct(negb _)in B;discriminate B.
- exact(YjH(QSI.YsG,u)(proj1 Mu)ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(YieD a u w ev rec Mu Gap Row Index Q Warm)as(Deploy&Banks&Size&Debit).
rewrite YgYy in At.
destruct(Next w last o(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Warm)) (YI _ _ _ _ Warm Mu)Deploy Banks(Yty u w ev Len Size)ltac:(rewrite Debit;exact Credit)Flow Tail)as[((Stack&Obs) &L&Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L Size)_)).
- intros q I;rewrite(Obs q I),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Debit in Loss.
Qed.
End QcZL.
Module QcZM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qbt Qbcb QSI QfZ Qbuq Qyi QbsE QbsD QZ QT QcNR QcNQ Qee QaF Qaa Qap Qj7 Qs4 QrE QQ QbF QQH Qai QJ Qab QcZK QcZL QY QN Qkc QG Qa2 Qge.
Open Scope N_scope.
Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YieG(a:S)ev rec:=forall t last o,reached Yz a YWE t ->mapped t ->YiAE a t ->qbb a ev rec t ->YdU t ev ->spendable t ev+2<=spendable a ev ->YrA o ->evaluate(YWE,t)=(o,last) ->YSD t last ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Ysx a last ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\YmV a last ev rec).
Lemma YieH input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YieG a ev rec ->YieE a ev rec.
Proof.
intros D start U P Site DRun Low Fr Gap Next t last o At M Index Q Len Credit Flow Run.
rewrite YgZ2 in At,Run.
destruct(Ygge t last(strlit "alive")One(strlit "is_account_alive")QSI.YnJ YWE o(proj1 M)ltac:(vm_compute;reflexivity)Flow Run)as(b&ls&rt&z&val&fin&Entry&Body&Shape&Ty&Tail&Exit).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ t _ _ _ Entry))as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(YiAI input ctxt s0 k lower a t z b ls rt val D U P Visit M Index Entry Body ltac:(lia))as Post.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ t _ _ _ _ _ Entry Body Shape Ty))as Path.
destruct Index as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&Order&Fc&Ev&Sp&Lo&Rest).
destruct Entry as(vs&Args&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock t))in*.
set(post:=set_var(strlit "alive")val(set_locals(locals t)z))in*.
destruct(Yft t ev rec(proj1(proj1 Q)))as(cur&Cur&_&Upper).
rewrite Sp in Cur;injection Cur as<-.
pose proof(proj1(YlJ t bs tx msg fence first ca Created(proj2(proj2 Ix))))as Res.
destruct(YieC input ctxt s0 k en z a ev rec val sp lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Body ltac:(lia)Fr Gap(proj1(Yfg t en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))ca(readable_frame true t en tx ca eq_refl(or_intror Res))Addr Sp Lo Upper(YqP a t en ev rec eq_refl Q))as(Bz&High).
pose proof(YqP a z post ev rec eq_refl Bz)as Banks.
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yl post ev i=Yl t ev i).
{ intros i I;apply High;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Debit:spendable post ev=spendable t ev)by(unfold spendable,Ybw;rewrite !Keep by auto;reflexivity).
pose proof(Next post fin o Path(YI _ _ _ _ Body M)Post Banks(Yty t post ev Len(Keep 32 ltac:(auto)))ltac:(rewrite Debit;exact Credit)Flow Tail)as Paid.
change(YSD post(Yj fin)ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Ysx a(Yj fin)ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\YmV a(Yj fin)ev rec))in Paid.
rewrite<-Exit in Paid.
destruct Paid as[((Stack&Obs) &L&Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L(Keep 32 ltac:(auto)))_)).
- intros q I;rewrite(Obs q I:memory last q=memory post q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Debit in Loss.
Qed.
End QcZM.
Module QcZN.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QSI Qbuq Qyi QbsE QbsD QZ QcNU QcNQ Q7n Q4t Qee QaF Qj7 QQ QJ Qab QcZJ QN Qat Qa2 Qge QcZL QcNR Qbcb QbF QY QT Qap QU QcZM Qbuk QFf Qac QFY Q7k Qql QdU Qa7 Qgp.
Open Scope N_scope.
Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YieI(a t w:S)ev rec:YH ev ->w2n rec+104<=w2n ev ->gas_step t w ev ->qbb a ev rec t ->qbb a ev rec w/\Yl w ev 32=Yl t ev 32.
Proof.
intros Fr Gap(G&_&_&W) (B&P).
assert(K:forall i,i<=40 ->Yl w ev i=Yl t ev i).
{ intros i Bound;apply W;intros j J Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;lia. }
refine(conj(conj(YfxZ t w a ev rec Fr Gap G _ B) (YjP t w ev _ _ P))(K 32 ltac:(lia))).
- intros q Away;apply W;intros i I;apply Away;cbn[Ykg List.In]in*;tauto.
- now rewrite G.
- intros i I;apply K;destruct I as[->|[->| ->]];lia.
Qed.
Definition YieJ(a:S)ev rec:=forall w last gas o,reached Yz a YIm w ->mapped w ->YiAE a w ->qbb a ev rec w ->YdU w ev ->Ya w(strlit "create_gas")gas ->spendable w ev+w2n gas+2<=spendable a ev ->YrA o ->evaluate(YIm,w)=(o,last) ->YSD w last ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Ysx a last ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\YmV a last ev rec).
Lemma YieK(a:S)ev rec:YH ev ->w2n rec+104<=w2n ev ->YieJ a ev rec ->YieG a ev rec.
Proof.
intros Fr Gap Next t last o At M Index Q Len Credit Flow Run.
pose proof(proj1(proj1(proj1(proj1 Q))))as Act.
destruct(YhC3 t last ev o M Fr Act Flow Run)as[(Step&Loss)|(w&fin&gas&Visit&Step&Names&Arg&Bound&Tail&Exit)].
- destruct(YieI a t last ev rec Fr Gap Step Q)as(((Stack&Obs) &_) &Size).
left;refine(conj(conj Stack _)(conj Size Loss)).
intros q I;rewrite(Obs q I);symmetry;exact(proj2(proj1 Q)q I).
- destruct(YieI a t w ev rec Fr Gap Step Q)as(Banks&Size).
pose proof(Next w fin gas o(reached_trans _ _ _ _ _ _ At Visit)(path_mapped _ _ _ _ M Visit) (YiAG a t w ev Index Act Step Names)Banks(Yty t w ev Len Size)Arg ltac:(lia)Flow Tail)as Paid.
change(YSD w(Yj fin)ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Ysx a(Yj fin)ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\YmV a(Yj fin)ev rec))in Paid.
rewrite<-Exit in Paid.
destruct Paid as[((Stack&Obs) &L&Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L Size)_)).
+intros q I;rewrite(Obs q I:memory last q=memory w q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
+change(spendable last ev<=spendable w ev)in Loss;lia.
Qed.
End QcZN.
Module QcZO.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import Qbcw Qbd5 QbdB QbA1 QbA7 QT QU QcM1 QcM0 QcLy Qap Qah Qj7 Qs4 QQ QbF Qac QQH Qai Qaf QJ QgY Qab Qfv Qnu QY QaJ QN Qkc QsA QG Qae Qad.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Theorem YieL input ctxt s0 k(s t o:S)ev rec key ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start deploy_checks s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "addr")key ->Yak s bs pl rows n bo arr tx log builder msg fence first ->qbb o ev rec s ->forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr.
Proof.
intros D start At U P Run Low Fr Gap Key RM I.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgaQ _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ intros addr _;now rewrite(f_equal memory Eq:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycu s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf4f x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(Yho o s x ev rec Ex I)as Ix.
destruct(Yft x ev rec(proj1(proj1 Ix)))as(sp&Sp&Floor&Cap).
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi5L input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name Yx7 ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[exact Sp|unfold Yx7;cbn[List.map List.In];tauto]. }
assert(Ha:Yn a hp)by(change(Yn(Yj a)hp);rewrite Ea;exact H).
pose proof(Ya7 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
intros addr Hi.
rewrite(f_equal memory Et:memory t=memory b),<-(f_equal memory Ex:memory x=memory s).
transitivity(memory a addr).
- refine(Yga7 input ctxt s0 k a b q nib addr hp sp lower D Root ltac:(lia)Ha Fit Spa ltac:(lia)U P ltac:(lia)Nib _ Read).
change(w2n Yy)with scratchStart in Lim;lia.
- rewrite(f_equal memory Ea:memory a=memory y).
apply(Yf4A x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark).
change(w2n Yy)with scratchStart;lia.
Qed.
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem YieM input ctxt s0 k(en z o:S)ev rec ret lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_account_deployable)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->YH ev ->w2n rec+104<=w2n ev ->deploy_seed en ->qbb o ev rec en ->forall addr,w2n rec<=w2n addr ->memory z addr=memory en addr.
Proof.
intros D start Visit U P Run Low Fr Gap(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Sponge&RM&Tk&Bk&Addr)I.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Ycu en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)as Re.
pose proof(YoZ en e _ _ _ _ eq_refl Tk)as Te.
pose proof(Yi5N input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first target D Root U P ltac:(lia)Sponge Re Te(YoZ en e _ _ _ _ eq_refl Bk)eq_refl Get)as Rm.
destruct(Yft en ev rec(proj1(proj1 I)))as(sp&Sp&Floor&Cap).
pose proof(Yi4N input ctxt s0 k e mid o ev rec value sp lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Fr Gap Re target(or_intror Te)eq_refl Sp Floor Cap(Yho o en e ev rec eq_refl I))as Im.
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
intros addr Hi;rewrite(f_equal memory Frame:memory z=memory last).
transitivity(memory x addr).
2:{ exact(YKL input ctxt s0 k e mid value addr sp lower bs pl rows n bo arr tx log builder msg fence first D Root Re target(or_intror Te)eq_refl Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia)). }
pose proof(Ya7 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
exact(YieL input ctxt s0 k x last o ev rec target ret lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Fr Gap Key(Ycu mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Rm)(Yho o mid x ev rec eq_refl Im)addr Hi).
Qed.
End QcZO.
Module QcZP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import Qbt QSI QfZ Qbuq Qvv Qyi QFY QbsE QbsD QbZ QeA QZ QT QU Qkq QcM1 QcNQ QHw QcNZ Qee QaF Qaa Qap Qj7 Qs4 QrE QQ QbF Qai QJ Qab QcZN QcZO QY QN QG Qa2 Qge.
Open Scope N_scope.
Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YieN(a:S)ev rec:=forall t last gas o,reached Yz a gc_t2 t ->mapped t ->(exists child,Yi9y t child) ->qbb a ev rec t ->YdU t ev ->Ya t(strlit "create_gas")gas ->spendable t ev+w2n gas+2<=spendable a ev ->YrA o ->evaluate(gc_t2,t)=(o,last) ->YSD t last ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Ysx a last ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\YmV a last ev rec).
Lemma YieO input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YieN a ev rec ->YieJ a ev rec.
Proof.
intros D start U P Site DRun Low Fr Gap Next t last gas o At M Index Q Len Arg Credit Flow Run.
unfold YIm in At,Run.
destruct(Ygge t last(strlit "deployable")One(strlit "account_deployable")QSI.YnJ gc_t2 o(proj1 M)ltac:(vm_compute;reflexivity)Flow Run)as(b&ls&rt&z&val&fin&Entry&Body&Shape&Ty&Tail&Exit).
pose proof(reached_child _ _ _ _ _ _ At(bound_run _ _ _ _ _ t _ _ _ Entry))as Hit.
pose proof(reached_trans _ _ _ _ _ _ Site Hit)as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Body)as Ck.
pose proof(reached_child _ _ _ _ _ _ At(continuation_run _ _ _ _ _ t _ _ _ _ _ Entry Body Shape Ty))as Path.
pose proof(YiAf input ctxt s0 k lower a t z b ls rt val D U P Visit M Index Entry Body ltac:(lia) (dispatch_journal input ctxt s0 k a _ _ _ D Site Path(proj1 journal_globals_fixed)))as Post.
destruct Index as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&child&sp&Floor&Ix&Created&K&Order&Fc&Ev&Sp&Lo&Rest).
destruct Entry as(vs&Args&Look&_).
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock t))in*.
set(post:=set_var(strlit "deployable")val(set_locals(locals t)z))in*.
assert(Seed:deploy_seed en).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca.
pose proof(Yfg t en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
assert(Ce:Yci en bs tx msg fence first ca)by exact(Yca t en bs tx msg fence first ca(Ya0 t en _ _ _ _ _ eq_refl)Created).
destruct(YlJ en bs tx msg fence first ca Ce(proj2(proj2 Ie)))as(Tk&Bk).
exact(conj Floor(conj(proj1 Ie)(conj Tk(conj Bk Addr)))). }
pose proof(YqP a t en ev rec eq_refl Q)as Qe.
pose proof(Yi5O input ctxt s0 k en z a ev rec val lower D Visit U P Body ltac:(lia)Fr Gap Seed Qe)as Bz.
pose proof(YieM input ctxt s0 k en z a ev rec val lower D Visit U P Body ltac:(lia)Fr Gap Seed Qe)as High.
assert(ArgPost:Ya post(strlit "create_gas")gas).
{ unfold post,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Arg. }
pose proof(YqP a z post ev rec eq_refl Bz)as Banks.
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yl post ev i=Yl t ev i).
{ intros i I;apply High;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Debit:spendable post ev=spendable t ev)by(unfold spendable,Ybw;rewrite !Keep by auto;reflexivity).
pose proof(Next post fin gas o Path(YI _ _ _ _ Body M)Post Banks(Yty t post ev Len(Keep 32 ltac:(auto)))ArgPost ltac:(rewrite Debit;exact Credit)Flow Tail)as Paid.
change(YSD post(Yj fin)ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Ysx a(Yj fin)ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\YmV a(Yj fin)ev rec))in Paid.
rewrite<-Exit in Paid.
destruct Paid as[((Stack&Obs) &L&Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L(Keep 32 ltac:(auto)))_)).
- intros q I;rewrite(Obs q I:memory last q=memory post q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Debit in Loss.
Qed.
End QcZP.
Module QcZQ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbfW QfZ Qbun Qbuq Qvv Qyi Qbuo Qzv QbsE QbsD QyV Qdl QbZ QeA QZ QU QHw QC0 QC1 QAn QHr Qee QaF Qaa Qap QaG QbOQ Qj7 Qs4 QQ QbF Qac Qai QJ Qab QcZP QcZN QY QN Qkc QG Qa2 Qge.
Open Scope N_scope.
Import Parameters.
Import SourceAllocation.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YieP(a:S)ev rec:=forall t last gas o,reached Yz a(nonce_tail false)t ->mapped t ->Yi9y t ev ->qbb a ev rec t ->YdU t ev ->Ya t(strlit "create_gas")gas ->spendable t ev+w2n gas+2<=spendable a ev ->YrA o ->evaluate((nonce_tail false),t)=(o,last) ->YSD t last ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Ysx a last ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\YmV a last ev rec).
Lemma YieQ input ctxt s0 k lower(a u:S)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YieP a ev rec ->YieN a ev rec.
Proof.
intros D start U P Site DRun Low Fr Gap Next t last gas o At M(child&Index)Q Len Arg Credit Flow Run.
pose proof(proj1(proj1(proj1(proj1 Q))))as Act.
assert(EvEq:child=ev).
{ destruct Index as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&_&A&_).
unfold YF in A,Act;rewrite Act in A;now injection A. }
subst child.
destruct(YhC7 t last ev o M Act Flow Run)as(hit&x&stop&To&Step&Names&Gas&Debit&Arm&Exit).
destruct(YieI a t x ev rec Fr Gap Step Q)as(Qx&Lx).
destruct(Yi9z t x ev Index Step Names)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&_&Ax&T&Addr&Key&J&Floor&Ca&New).
pose proof(path_mapped _ _ _ _ M To)as Mx.
destruct(YggR x stop hit sender o Mx Addr Flow Arm)as(en&fin&rv&after&SiteN&Init&KeyN&Nonce&Out&Loc&Path&Tail).
pose proof(reached_trans _ _ _ _ _ _ At To)as Rd.
pose proof(reached_trans _ _ _ _ _ _ Rd SiteN)as Visit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit DRun Nonce)as Time.
destruct(Ym7 x en bs pl rows n bo arr tx log builder msg fence first ca Init T New)as(Te&Ke).
pose proof(path_mapped _ _ _ _ Mx SiteN)as Me.
assert(Read:Ycp bs tx msg fence first en sender).
{ destruct Key as[Sep|R];[now left|right].
exact(Yca x en _ _ _ _ _ _(Ya0 x en _ _ _ _ _ Init)R). }
assert(Je:FLOOKUP(globals en)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Init:globals en=globals x);exact J).
pose proof(Yho a x en ev rec Init Qx)as Qe.
destruct(Yft en ev rec(proj1(proj1 Qe)))as(sp&Sp&Lower&Upper).
destruct(Yi4T input ctxt s0 k a en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv sp D Site Visit U P Me Te KeyN Read Je Sp Floor Nonce ltac:(lia))as(_&High).
pose proof(Yho a fin after ev rec Out(YDV a en fin ev rec Fr Gap(Yi4i en fin sp rv Me Sp Nonce) (fun q H=>High q ltac:(lia)ltac:(lia))(proj1 Qe)(proj2 Qe)))as Banks.
assert(Keep:forall i,i=32 \/i=64 \/i=192 ->Yl after ev i=Yl x ev i).
{ intros i I;unfold Yl;rewrite(f_equal memory Out:memory after=memory fin),<-(f_equal memory Init:memory en=memory x).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Size:Yl after ev 32=Yl t ev 32)by exact(eq_trans(Keep 32 ltac:(auto))Lx).
assert(Budget:spendable after ev=spendable t ev).
{ rewrite<-Debit;unfold spendable,Ybw;rewrite !Keep by auto;reflexivity. }
pose proof(path_mapped _ _ _ _ Mx Path)as Ma.
pose proof(reached_trans _ _ _ _ _ _ Rd Path)as After.
enough(YSD after stop ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Ysx a stop ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\YmV a stop ev rec))as Paid.
{ change(YSD after(Yj stop)ev rec \/ (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Ysx a(Yj stop)ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\YmV a(Yj stop)ev rec))in Paid.
rewrite<-Exit in Paid.
destruct Paid as[((Stack&Obs) &L&Loss)|Good];[|now right].
left;refine(conj(conj Stack _)(conj(eq_trans L Size)_)).
- intros q I;rewrite(Obs q I:memory last q=memory after q),(proj2(proj1 Banks)q I);symmetry;exact(proj2(proj1 Q)q I).
- now rewrite Budget in Loss. }
destruct hit.
- left;pose proof(proj1(proj1 Banks))as St.
exact(conj(proj1(YggX after stop ev rec o Ma Fr Gap St Flow Tail)) (YhC6 after stop ev rec o Ma Fr Gap St Flow Tail)).
- refine(Next after stop gas o After Ma _ Banks(Yty t after ev Len Size)_ ltac:(rewrite Budget;exact Credit)Flow Tail).
2:{ unfold Ya;rewrite Loc,Gas;exact Arg. }
destruct(YiA3 input ctxt s0 k a en fin sender lower bs pl rows n bo arr tx log builder msg fence first rv D Site Visit U P Me Te KeyN Read Je Floor Nonce ltac:(lia))as(Tf&Pres).
destruct(Ym7 fin after bs pl rows n bo arr tx log builder msg fence first ca Out Tf(Yca en fin _ _ _ _ _ _ Pres Ke))as(Ta&Ka).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,ca,sender.
refine(conj Fr(conj(proj1(proj1(proj1(proj1 Banks))))(conj Ta(conj _(conj _(conj _(conj Floor(conj _ Ka)))))))).
+unfold Ya;rewrite Loc;exact Addr.
+exact(YgB en after bs tx msg fence first sender(Yfr en fin after _ _ _ _ _ Pres(Ya0 fin after _ _ _ _ _ Out))Read).
+rewrite(dispatch_journal input ctxt s0 k a _ after _ D Site After(proj1 journal_globals_fixed)), <-(dispatch_journal input ctxt s0 k a _ en _ D Site Visit(proj1 journal_globals_fixed));exact Je.
+unfold Ya;rewrite Loc;exact Ca.
Qed.
End QcZQ.
Module QcZR.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QfZ Qbfn Qbus QbsE QbsD QyV Qdl QZ Qhw QT QU Qan Qee QaF Qj7 Qac QJ Qab QcZQ QY QN Qkc Qc5 Qge.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YieR(d:S)ev rec:=forall(a site final:S)m sp fp sender ca bank gas o r bs pl rows n bo arr tx log builder msg fence first,reached Yz d(nonce_tail false)a ->reached(nonce_tail false)a(Yh guestFn_start_child)site ->evaluate(Yh guestFn_start_child,site)=(r,final) -> ((o=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,r=Some(panSem.Return rv)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) ->Ya site(strlit "kind")(n2w 2) ->Yiz site YfL ->Ya site(strlit "out_start")(n2w 0) ->Ya site(strlit "out_size")(n2w 0) ->qbb d ev rec a ->YdU a ev ->spendable a ev+w2n gas+2<=spendable d ev ->w2n YG<=w2n bs ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->Ybu a bs pl rows n bo arr tx log builder msg fence first ->Ycp bs tx msg fence first a sender ->Yci a bs tx msg fence first ca ->Ya site(strlit "cm")m ->Ya site(strlit "contract_address")ca ->Ya site(strlit "child_mark")sp ->Ya site(strlit "child_mem_mark")fp ->scratchStart<=w2n fp ->w2n fp<=w2n m ->w2n m+176<=w2n sp ->w2n sp<=w2n rec ->globals site=globals a|+ (strlit "scratch_ptr",ValWord m) ->Yl site m 16=panSem.Word sender ->Yl site m 32=panSem.Word ca ->Yl site m 152=Yl a ev 168 ->Yl site m 160=Yl a ev 176 -> (forall q,w2n q<w2n fp \/w2n sp<=w2n q ->memory site q=memory a q) ->Yl site m 40=panSem.Word gas ->Yl site m 48=panSem.Word bank -> (exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Ysx d final ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\YmV d final ev rec).
Lemma YieS(d:S)ev rec:w2n rec+104<=w2n ev ->YieR d ev rec ->YieP d ev rec.
Proof.
intros Gap Next a stop gas o Path Ma(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&ca&sender&Fr&Act&T&Sender&Key&J&Floor&Ca&New)Q Len Arg Budget Flow Run.
pose proof(proj1(proj1 Q))as Stack.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
destruct(Yft a ev rec Stack)as(ptr&Ptr&_&Cap).
rewrite Sp in Ptr;injection Ptr as<-.
destruct(YhCG a stop sp fp ca sender o gas Ma Sp Fp Ca Sender Arg Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Gx&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YhCI x z ev sp fp ca sender o gas Mx ltac:(rewrite G;exact Ev)ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Gx Flow Body)as(m&caller&mid&bank&Visit&Cm&Cs&Ms&Fs&_&Fits&Room&Gl&From&To&A&B&Outside&Gas&Bank&Tail&Exit).
rewrite G in Gl;unfold Yl in A,B;rewrite W in A,B,Outside.
pose proof(path_mapped _ _ _ _ Mx Visit)as Mc.
destruct(YghA caller mid m sp fp ca o(proj1 Mc)Cm Ms Fs Cs Flow Tail)as(site&final&r&Site&Frame&Msg&Kind&MarkSite&MemMark&Start&Size&Contract&Scalar&Child&End2&Result).
assert(Back:Yj stop=Yj final)by exact(eq_trans End(eq_trans Exit End2)).
right;change((exists ex,o=Some(Exception(strlit "EvmErr")ex) /\Ysx d(Yj stop)ev rec) \/ (o=Some(panSem.Return(ValWord(n2w 1))) /\YmV d(Yj stop)ev rec)).
rewrite Back.
refine(Next a site final m sp fp sender ca bank gas o r bs pl rows n bo arr tx log builder msg fence first Path(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Site))Child Result Kind Scalar Start Size Q Len Budget Floor J T Key New Msg Contract MarkSite MemMark Low Fits Room Cap _ _ _ _ _ _ _ _).
all:try(rewrite(f_equal globals Frame:globals site=globals caller);exact Gl).
all:unfold Yl;rewrite(f_equal memory Frame:memory site=memory caller);assumption.
Qed.
End QcZR.
Module QcZS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QWa Qbuv Qvv QGk Qyi Qbup Qbg3 Qbuw QGl Qbg2 Qzv Qbux Qbtv Qbgn QbgU Qdl QeA Qas QZ Qgp Qee QaF Qaa QbQ Qap Qbk Qah QbP QQ Qac Qai QJ QaU Qab Qaj QY QN QG Qbb Qar QcZC QcZR QbZ QfZ QyV Qc5.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YieT input ctxt s0 k d u lower ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yz,d)=(None,u) ->lower<=clock u ->YH ev ->w2n rec+104<=w2n ev ->YieR d ev rec.
Proof.
intros D start Site U P CallD CutClock Fr Gap a e last m0 sp0 fp sender0 ca bank0 gas o r bs pl rows n bo arr tx log builder msg fence first Route Next Run Outcome Kind0 Scalars Start0 OutSize Q Len Credit Floor J0 T KeyA Created Cm0 Ca0 Ms Fs Low0 Fits Room0 Cap0 Gl From0 To0 A B Outside Gas0 Bank0.
assert(Time:lower<=clock(snd(evaluate(Yz,d))))by(now rewrite CallD).
destruct(Yie1 bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k d u lower ev rec a e last m0 sp0 fp sender0 ca bank0 gas o r D Site U P CallD CutClock Fr Gap Route Next Run Outcome Kind0 Scalars Start0 OutSize Q Len Credit Floor J0 T KeyA Created Cm0 Ca0 Ms Fs Low0 Fits Room0 Cap0 Gl From0 To0 A B Outside Gas0 Bank0)as[Fault| (z&done&m&bank&rv&sender&sp&Ret&Reach&Eval&Back&Tbl&K&Cm&Kind&Sc&Sp&Room&Cap&Off&Size&Ca&Target&From&Sender&Ptr&Low&Below&Gas&Bank&Ez&Cz&Empty&Obs&Length&Budget)].
{ now left. }
right;split;[exact Ret|].
assert(Top:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Top Site)Reach)as Mz.
destruct(Yghf Yz d z done m ca ev rec sp rv Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YWY input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt ev);lia).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YVu op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Sep&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower.
pose proof(Yd0 z op bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)Tbl)as Tp.
pose proof(Yca z op bs tx msg fence first ca(Ya0 z op _ _ _ _ _ E)K)as Kp.
pose proof(YVt op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbH _ _ _ _ At)(eq_sym(YbH _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
destruct(YhCM op opened entry m ca ev rec child cr gas bank Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other ltac:(unfold Yl;rewrite Me;exact Gas)ltac:(unfold Yl;rewrite Me;exact Bank))as(Zero&Total).
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach(proj1 journal_globals_fixed)).
rewrite<-(dispatch_journal input ctxt s0 k d _ a _ D Site Route(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper by(rewrite Yq by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycp bs tx msg fence first entry sender).
{ refine(YgB z entry bs tx msg fence first sender _ Sender).
intros owns Rt;exact(proj1 Switch owns(Ya0 z op bs tx msg fence first E owns Rt)). }
assert(Start:Yz1 entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
pose proof(reached_trans _ _ _ _ _ _ Site At)as Visit.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D Visit ltac:(cbn;auto))as Em.
pose proof(YhA1 input ctxt s0 k lower entry final child cr out m D Top Visit Em Act C Fc Sep Bottom Link Start U P TimeE Call)as Paid.
refine(YhCN d z entry final last ev rec m child cr(n2w 2)Fr Gap Below Fc Sep Cut ltac:(discriminate)Record Zero Upper(eq_trans(f_equal(@Yx _)Back)End)_ Length _ Paid).
- exact Obs.
- rewrite Total;exact Budget.
Qed.
End QcZS.
Module Qoi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QlE BBPc QbSw QbsC QbsD QbT4 QeJ QT Qee Qcm FrameIterationWork QbS QaG Qcj QQ QaH Qbu Qb7 Qbc Qac Qai Qay Qb4 QJ Qab QnK Qqo QhK Q1F QdL QcJ Qim QcZA QY QWw QaR QN QG Qao.
Import QcZS QcZR QcZQ QcZP QcZN QcZL QcZM QcZJ QcZH Qap.
Open Scope N_scope.
Import Parameters.
Local Opaque Yi guestAst evaluate dispatcher.
Local Opaque YBU.
Import SourceSemantics.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YieU(start head:S)lower(Inv Active:S->Prop):=YidP start head lower Inv Active YbS.
Theorem YieV input ctxt s0 k sys head lower bs pl rows n bo arr tx log buf msg fence first(Inv:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->YbI start lower -> (forall x,Inv x ->exists owns,Y7 x bs tx msg fence first owns/\Yjv head msg owns) ->let Active:=YhM start head bs pl rows n bo arr tx log buf msg fence first Inv in YieU start head lower Inv Active ->YidP start head lower Inv Active Yidk.
Proof.
intros D start main M Sys Path U P TimeSys Seeds Owners Active Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work Pending.
pose proof(Steps x y Prefix On Run Next Time Hist Lx Ly Past Heads Arena base credit Meter Cap j Work)as Other.
pose proof(proj1(proj1 Heads))as Bank.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In)];[exact(Other Done)|].
assert(Code:w2n b=241 \/w2n b=242 \/w2n b=240 \/w2n b=245)by(cbn[List.In]in In;intuition congruence).
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(Yck head x Prefix)as Loop.
pose proof(reached_trans _ _ _ _ _ _ Root Loop)as At.
destruct(Yfo x On)as(w&G&Pos&Tick).
assert(Inside:reached driver head YR(dec_clock x)).
{ exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Tick)). }
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(Yg5L _ head(dec_clock x)y C Inside Run)as[Fin|(q&result&Q&Loc&RunCall&EndClock)].
{ exfalso;apply NC;destruct Fin as(mid&fin&Reach&Sel&Done1&Fm&FinRun& ->).
destruct(Yaz YA Ybo mid)as(j' &J').
apply(YCC(dec_clock x)_ j(12+j')C Run Work).
exists mid,fin,j';split;[exact Sel|split;[exact Done1|split;[exact Fm|split;[exact FinRun|split;[exact J'|split;[reflexivity|left;reflexivity]]]]]]. }
rewrite Pc in Q;injection Q as<-.
set(a:=Ybp(YaZ(dec_clock x))pc)in*.
assert(NoPrice:~Ye6 a b).
{ intros[Price|[Exit|Short]];[|exact(NE Exit)|exact(NS Short)].
refine(Yi1X b _ ltac:(lia)ltac:(lia)ltac:(lia)Price).
destruct Code as[->|[->|[->| ->]]];reflexivity. }
assert(Writer:List.In(w2n b)Yf2)by(destruct Code as[->|[->|[->| ->]]];cbn[Yf2 List.In];auto 24).
pose proof(YBk(dec_clock x)y j pc b Pc Fetch NoPrice Writer)as AS.
destruct(Yw5 _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&Light&Launch&_).
destruct(Launch head bs pl rows n bo arr tx log buf msg fence first Inv Root Owners)as(GS&Creates&AWH&_).
pose proof(reached_trans _ _ _ _ _ _ Root Loc)as Site.
destruct Bank as(ev&rec&tail&root&stack&Live&Nest&Spill&_&_&Buf&_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(E&R&_).
assert(Aligned:YdU x ev).
{ destruct Meter as(_&e&r&A&_&L&_);unfold YF in E,A;rewrite E in A;injection A as<-;exact L. }
assert(Result:YmV x y ev rec).
{ change(YmV a(Yj y)ev rec);rewrite EndClock.
destruct(classical_dec(w2n b=241 \/w2n b=242))as[Paid|Unpaid].
2:{ assert(Cr:w2n b=240 \/w2n b=245)by tauto.
assert(Low:lower<clock result)by(rewrite EndClock in Time;exact Time).
exact(Yie8 input ctxt s0 k lower D U P AWH Creates head x y j Root Prefix On Run Next ltac:(lia) (proj1(proj1 Heads))Work pc result b AS NC N1 N2(fun X=>Skip(proj1 X))NK Pc Site RunCall EndClock Fetch Cr ev rec Live Buf Fr Gap Arena Aligned(YieB input ctxt s0 k lower a result(w2n b)ev rec D U P Site RunCall ltac:(lia)Gap(YieF a ev rec Gap(YieH input ctxt s0 k lower a result ev rec D U P Site RunCall ltac:(lia)Fr Gap(YieK a ev rec Fr Gap(YieO input ctxt s0 k lower a result ev rec D U P Site RunCall ltac:(lia)Fr Gap(YieQ input ctxt s0 k lower a result ev rec D U P Site RunCall ltac:(lia)Fr Gap(YieS a ev rec Gap(YieT input ctxt s0 k a result lower ev rec D Site U P RunCall(N.lt_le_incl _ _ Low)Fr Gap))))))))). }
exact(Yidz input ctxt s0 k sys lower D U P AWH Light GS head x y j Root Prefix On Run Next ltac:(lia) (proj1(proj1 Heads))Work pc result b AS NC N1 N2(fun X=>Skip(proj1 X))NK Pc Site RunCall EndClock Fetch Paid ev rec Live Buf Fr Gap Arena(reached_trans _ _ _ _ _ _ Path Loc)Sys TimeSys Aligned). }
destruct(YEO(dec_clock x)y j Run Work)as[Done|Ready];[contradiction|].
destruct Result as(Obs&Len& [(Et&Rt&Pay)|(child&fresh&kind&childmsg&Et&Rt&FrC&Room&Below&NZ&Link&LenC&Pay)]).
- split.
+exact(YgC2 x y base credit ev rec Meter E R Gap Obs Et Rt(or_intror Len)).
+intros _ _ _ _ _;exact(YgCd x y ev rec tail root stack credit Nest(conj E(conj R Spill))Et Rt Obs(Ready ev rec E R)Pay(proj1 Meter)).
- destruct(launch_credit x y ev rec tail root stack base credit child fresh kind childmsg Nest(conj E(conj R Spill))Et Rt FrC Room Below NZ Link Len LenC Obs(Ready ev rec E R)Pay Meter)as(Align&Debit).
split;[exact Align|intros _ _ _ _ _;exact Debit].
Qed.
End Qoi.
Module QoJ.
Import Qia QcPL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qd2 QcE QZ Qgp Qcm FrameIterationWork Qa3 QbJ QaG Qbp QaP QaH Qai QJ QN QG Qa2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YieW(x y:S):=forall child rec parent prev rest,YaC x child rec((parent,prev)::rest) ->YF y parent/\FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord prev) /\ Yeu x y parent prev/\Yl y parent 32=Yl x parent 32.
Lemma YieX input ctxt s0 k cut head x y j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start(cut+1) ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->YwX start cut ->reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->cut+1<=clock y ->Yb4 start x ->YbS(dec_clock x)y j ->YieW x y.
Proof.
intros D start Layout U P Res H Pre On Run Ony Low Bx Step.
destruct(Res head x y j H Pre On Run Ony Step Low Bx)as(SO&SM&CB).
destruct(YiFT input ctxt s0 k(cut+1)head x y j D Layout U P H Pre On Run Ony Step Low Bx SO SM CB)as(child&rec&parent&prev&rest&root&stack&fp&Ex&N&Ch&L&Pk&PB&Fm&Buf&W&E&R3&R5&R6&R9&R8).
assert(Obs:Yeu x y parent prev)by(intros a A;exact(W a(or_introl A))).
intros c r p b tail(A&B&Ch0).
pose proof(proj1 Ex)as(Ev&Cur&_);unfold YF in Ev.
rewrite Ev in A;injection A as<-;rewrite Cur in B;injection B as<-.
pose proof(YmQ x _ _ _ Ch _ Ch0)as Eq;injection Eq as<- <- <-.
refine(conj R5(conj R6(conj Obs _))).
apply W;right;exists 32;split;[cbn;tauto|reflexivity].
Qed.
End QoJ.
Module Qq6.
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
Import QfL QlL QoJ QbsM QbsN Qap Qad Qaa QaG QbJ Qct QbYQ Qeb Qup QXj QcE QZ Qgl Qdz Qdv Qcs QfD Qcm FrameIterationWork Qa3 QaP QQ QbF Qb4 QJ Qab QcSh QfI QfJ QY Qge Qcp.
Import QcX1 Q9o QoK Qpn Qas QaQ QBa QkN QuB QCG Q9a Qbh0 QcX0 Qa2 QcX4 QcKc Qbh4 QjO QN QU.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YieY(start s en z t:S)child top p r tail base n:Yb4 start s ->YaC s child top((p,r)::tail) ->YEA s base n ->Yk4 s en ->mapped z ->Ycs t -> (Yj t=Yj z \/exists h u,Yj h=Yj z/\ evaluate(Yyh,h)=(None,u) /\Yj t=Yj u) ->YieW s t ->YH p ->scratchStart<=w2n r ->w2n r+104<=w2n p ->spendable z p<=spendable en p+spendable en child ->YDk t base/\YGX s t n.
Proof.
intros Bank Current Meter Protection M(v&b&_&_&_&Stack)End Words Fr Lo Gap Paid.
destruct(Words child top p r tail Current)as(A&C&Obs&Len).
pose proof Stack as(V&B&_);unfold YF in V,A;rewrite A in V;injection V as<-;rewrite C in B;injection B as<-.
assert(Tail:spendable t p<=spendable z p).
{ change(spendable(Yj t)p<=spendable(Yj z)p).
destruct End as[Eq|(h&u&H&Run&U)];[rewrite Eq;reflexivity|].
assert(Mh:mapped h)by(change(mapped(Yj h));now rewrite H).
assert(L:Ya9 u p r)by(change(Ya9(Yj u)p r);now rewrite<-U).
rewrite U,<-H;exact(proj2(Yh6m h u p r Mh L Fr Gap Run)). }
refine(Yh6k start s en t child top p r tail base n Bank Current Meter Protection A C _ _(N.le_trans _ _ _ Tail Paid)).
all:pose proof(proj1 Protection)as High;change(w2n Yy)with scratchStart in High.
- intros a H;rewrite Obs by exact H;symmetry;apply High.
destruct H as([(i&Small& ->)|Hi] &_);[rewrite Yq by(pose proof(w2n_lt p);lia)|];lia.
- rewrite Len;unfold Yl;symmetry;apply High;destruct Fr as(_&Hi&_).
change(w2n p+280<=2965299200)in Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Section Cleanup.
Context(bs pl rows n bo arr tx log buf msg fence first:word 64)(floor:N).
Lemma YieZ(start pre en:S)child0 rec0 p0 prev0 tail:Yb4 start pre ->YaC pre child0 rec0((p0,prev0)::tail) ->YH p0 ->Yk4 pre en ->YmA en p0 prev0.
Proof.
intros Bank Chain Fp Hentry.
pose proof(YfEi start pre child0 rec0 p0 prev0 tail(Yfze start pre Bank)Chain)as Bk.
destruct(proj1(YcOH pre p0 prev0 tail)(proj1(proj1(Bool.andb_true_iff _ _)Bk)))as((base&sp&cap&B&_&K&_&_&Side) &Room).
assert(Slot:forall i,i<=232 ->Yl en p0 i=Yl pre p0 i).
{ intros i Small;unfold Yl;rewrite(proj1 Hentry).
- reflexivity.
- destruct Fp as(LowP&Roof&_);change scratchEnd with 2965299200 in Roof.
change(w2n Yy)with scratchStart.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- unfold Yjb,Ybw;rewrite !Slot by lia;exact Room.
- intros a c Ab Ac.
rewrite Slot,B in Ab by lia;injection Ab as<-.
rewrite Slot,K in Ac by lia;injection Ac as<-;exact Side.
Qed.
Definition Yiea(x:S) (cut:N):= (forall mid ep en z result child rec p r kind m tail,reached YR(dec_clock x)Ybo mid ->Yj mid=Yj x ->evaluate(epilogue_call,mid)=(None,ep) ->eval ep Yl5=Some(ValWord(n2w 0)) ->reached Ybo mid Ygx ep ->Yj en=Yj ep ->reached Ygx ep Qcs.finish_body en ->mapped en ->Yav en ->Yk4 x en ->Ytb x en child rec p r kind m tail ->evaluate(Qcs.finish_body,en)=(Some result,z) ->cut<=clock z -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) -> (kind=n2w 2 ->forall sn t,reached Qcs.finish_body en YcH sn ->Yj sn=Yj en ->Ya sn(strlit "kind")(n2w 2) ->Ya sn(strlit "child")child ->Ya sn(strlit "msg")m ->evaluate(YcH,sn)=(None,t) ->cut<=clock t ->returned_deposit en en t child m ->YiYq en t child rec m bs tx msg fence first[(p,r)])).
Lemma Yieb(start x y:S)base credit j:mapped x ->YbW bs tx log bo arr floor ->Yav x ->payment_packet start bs tx msg fence first x ->receipt_journal x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall p rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->memory x rec=panSem.Word p ->holds(suspended_output p rec)(memory x)) ->Yim bs pl rows n bo arr tx log buf msg fence first x ->Yi11 x bs tx msg fence first ->Yb4 start x ->Ycs y ->YEA x base credit ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->YbS(dec_clock x)y j ->YieW x y ->Yiea x(clock y) ->YDk y base/\YGX x y credit.
Proof.
intros M Geo Links Packet Journal Outputs Storage Created Bank St Meter Run On Clean Words Site.
destruct(continuing_cleanup(dec_clock x)y j M Run On Clean)as(mid&fin&ep&en&z&Hit&Eq&Done&Body&Go&Out&Epi&Test&A&Arm&Same&At&Result).
change(Yj mid=Yj x)in Eq.
assert(Mid:mapped mid)by(change(mapped(Yj mid));now rewrite Eq).
pose proof Bank as(ev&cur&rest&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(Act&C&_).
pose proof(Storage ev cur rest(conj Act(conj C Spill)))as Head.
destruct(YiNs mid ep bs pl rows n bo arr tx log buf msg fence first _ floor Mid Geo(Ycc x mid Eq Links) (Yf0 _ _ _ _ _ _ _ _ _ _ _ _ x mid _ Eq Head)Epi)as(Ge&Prot&_).
pose proof(YpL x mid en(Ynq x mid Eq) (YpL mid ep en Prot(Ynq ep en Same)))as Protection.
destruct(Y0N start x ep en Bank Test Same Protection)as(child&rec&p&r&kind&m&tail&Parent).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Same;exact(YI _ _ _ _ Epi Mid)).
pose proof(Ycc ep en Same Ge)as Gen.
assert(End:Yj y=Yj fin)by(rewrite Out;reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Hit(reached_trans _ _ _ _ _ _ A At))as SitePath.
pose proof Parent as(_&_&_&_&Lo&Between&Room&Fr&Gap&_).
assert(Low:scratchStart<=w2n r)by lia.
pose proof(YieZ start x en child rec p r tail Bank(proj1 Parent)Fr Protection)as RoomBank.
assert(Debit:forall result,evaluate(Qcs.finish_body,en)=(Some result,z) -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->spendable z p<=spendable en p+spendable en child).
{ intros result Call Flow.
pose proof(Site mid ep en z result child rec p r kind m tail Hit Eq Epi Test A Same At Me Gen Protection Parent Call(Ya7 _ _ _ _ _ _ _ _ SitePath Run Call)Flow)as Creation.
destruct(YiYU start x mid ep en child rec p r tail kind m bs pl rows n bo arr tx log buf msg fence first floor M Bank Parent Packet Journal Geo(Storage child rec _(proj1 Parent))Eq Epi Same(Outputs p rec(proj1(proj2(proj1 Parent))) (proj1(proj1(proj2 Parent)))))as(Park&Ready).
destruct(classic(kind=n2w 2))as[K|K].
{ subst kind.
exact(YiYg x en z bs pl rows n bo arr tx log buf msg fence first child rec p r m tail result(clock y)Parent Me(YiYf x en bs pl rows n bo arr tx log buf msg fence first child rec p r m tail(clock y)Parent Me RoomBank Ready(YiYs start x en bs pl rows n bo arr tx log buf msg fence first floor child rec p r m tail(clock y)Me Bank Protection Parent Gen Geo Ready Park(Yi12 start x mid ep en bs tx msg fence first(proj1 Mid)Eq Bank Created Epi Test Same Prot) (Creation eq_refl)))Flow Call(Ya7 _ _ _ _ _ _ _ _ SitePath Run Call)). }
exact(YiYY x en z bs pl rows n bo arr tx log buf msg fence first child rec p r kind m tail result Parent K RoomBank Me Ready Flow Call). }
destruct Result as[(rv&Call&Back)|(exn&Call&h&u&H&Catch&U)].
- pose proof(Debit _ Call(or_introl(ex_intro _ rv eq_refl)))as Pay.
exact(YieY start x en z y child rec p r tail base credit Bank(proj1 Parent)Meter Protection(YI _ _ _ _ Call Me)St(or_introl(eq_trans End Back))Words Fr Low Gap Pay).
- pose proof(Debit _ Call(or_intror(ex_intro _ exn eq_refl)))as Pay.
refine(YieY start x en z y child rec p r tail base credit Bank(proj1 Parent)Meter Protection(YI _ _ _ _ Call Me)St _ Words Fr Low Gap Pay).
right;exists h,u;exact(conj H(conj Catch(eq_trans End U))).
Qed.
End Cleanup.
End Qq6.
Module QhO.
Import QrG QkD Qoo Qlp QfJ Qol.
Import BBCopy QaI.
Import QY Qab QdN Qq1 QoF QqG Qoz QeK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD QeJ Qf3 QcE Qas Qb2 Qdv Qan QaF FrameIterationWork Qa3 QaG QmE QaP QQ QaH Qb7 Qai Qb4 QJ Qaj Qqt QnZ Qmg Qlj Qne QhK QgQ Qh4 Qn6 QqK QpB Qim Qi4 Qjx QcG Qb0 QaR QN Qgn QG Qa2 Qaz Qcp.
Import QpX Qo7 Qn4 QcJ QfI Qik QqC Qn8 Qad Qah QgZ Qeb QeD Qbp Qac QT QaJ Qn7 QnK Qq0 Qqr QqZ Qm1 Qqo Qoi QaE QoJ Qq6 Qcj QiV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YPA {F}(s:state 64 F)dir lo hi(small large:word 64->N->Prop): (forall p len,small p len ->large p len) ->YfH dir lo hi small s ->YfH dir lo hi large s.
Proof.
intros Incl(h&ps&rs&zs&ix&Ptr&Fr&RegionSpan).
exists h,ps,rs,zs,ix;split;[exact Ptr|split;[exact Fr|]].
intros p len Piece;destruct(RegionSpan p len Piece)as(Pick&RegionBounds).
exact(conj(Incl p len Pick)RegionBounds).
Qed.
Definition Yiec(start head:state 64 HostMemory.HostMemory)lower(Live:state 64 HostMemory.HostMemory->Prop)bs pl rows n bo arr tx log buf msg fence first:=forall cut x,lower<cut ->cut<clock x ->Yrj head cut ->Qbp.driver_prefix head x ->Yam Yap x=true ->live_history Live head x ->Live x ->YhM start head bs pl rows n bo arr tx log buf msg fence first Live x ->Yim bs pl rows n bo arr tx log buf msg fence first x ->Yiea bs tx msg fence first x cut.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Local Abbreviation S:= (state 64 HostMemory.HostMemory).
  Definition Yied(x:S):=YfH dir(w2n arr+128) (w2n tx)owns x/\ exists sel,YfH dir(w2n arr+128) (w2n tx)sel x/\Yga sel x/\ forall b len,sel b len ->owns b len.
Definition Yiee(start head a:S)(op:word 8)lower:=exists pre,Qbp.driver_prefix head pre/\Yam Yap pre=true/\ lower+1<=clock pre/\Yj a=Yj pre/\live_history L head pre/\ YhM start head bs pl rows n bo arr tx log buf msg fence first L pre/\ Yim bs pl rows n bo arr tx log buf msg fence first pre/\ ((w2n op=60 \/List.In(w2n op)Yoi) ->YeD a) /\ Yied pre.
  Definition Yief(s:S)lower cut:= (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->YIE(w2n op) ->~(w2n op=71/\Yny owns a) -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\(Ybw a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd4 L s a cut ->L a -> (List.In(w2n op)Yf2 ->YiGr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).
Definition YLP(start s:S)lower:= (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->YIE(w2n op) ->~(w2n op=71/\Yny owns a) -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\(Ybw a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yiee start s a op lower ->L a -> (List.In(w2n op)Yf2 ->YiGr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)).
Definition Yieg(start s:S)cut:=forall x,live_history L s x ->Yam Yap x=true ->cut+1<=clock x ->YhM start s bs pl rows n bo arr tx log buf msg fence first L x/\ Yim bs pl rows n bo arr tx log buf msg fence first x/\ Yied x.
Theorem Yieh(start s:S)lower:code start=Yi ->reached QG.entry_call start driver s ->YLP start s lower -> (forall cut,lower<=cut ->YkT s cut L ->Yief s lower(cut+1) ->Yieg start s cut) ->forall cut,lower<=cut ->YkT s cut L ->Yief s lower cut.
Proof.
intros Code At Writers Build.
enough(All:forall budget:nat,forall cut,lower<=cut ->clock s<=cut+N.of_nat budget ->YkT s cut L ->Yief s lower cut).
{ intros cut Le;exact(All(N.to_nat(clock s))cut Le ltac:(lia)). }
induction budget as[|budget IH];intros cut Le Size Fuel.
- intros a b op Hit Fetch No Ar Hash Cases Missing Ops Diff E Time(pre&Past&On&Tick&Same&Hist).
pose proof(Yas _ _ _ _(Yck s pre Past));lia.
- assert(Previous:Yief s lower(cut+1)).
{ apply IH;[lia|lia|].
intros x Past On Tick;exact(Fuel x Past On ltac:(lia)). }
pose proof(Build cut Le Fuel Previous)as Heads.
intros a b op Hit Fetch No Ar Hash Cases Missing Ops Diff E Time(pre&Past&On&Tick&Same&Hist)Live.
refine(Writers a b op Hit Fetch No Ar Hash Cases Missing Ops Diff E Time _ Live).
destruct(Heads pre Hist On Tick)as(Active&Storage&Limit).
exists pre;refine(conj Past(conj On(conj _(conj Same(conj Hist(conj Active(conj Storage(conj _ Limit))))))));[lia|].
intro Need;exact(proj1(YHX start a pre Code(reached_trans _ _ _ _ _ _ At Hit)Same(Fuel pre Past On Tick Hist a op Same Hit Fetch(or_intror Need)))).
Qed.
Lemma Yiei input ctxt s0 k sys(s:state 64 HostMemory.HostMemory)lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YbI start lower ->code start=Yi ->reached QG.entry_call start driver s ->Yis start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall x,reached driver s Yce x ->YbC x log) ->Y7 s bs tx msg fence first owns ->Yjv s msg owns -> (Yoy(Ydf s) ->Yp2 s bs msg(Ydf s)) -> (forall child,YF s child ->Ybi s child msg) -> (forall ev,YF s ev ->Ybw s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Yny owns s ->YBj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower -> (lower+1<=clock s ->YsA start bs pl rows n bo arr tx log buf msg fence first(Ydf s)) ->YlF(Ydf s) ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys driver s ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->Yiec start s lower L bs pl rows n bo arr tx log buf msg fence first -> (forall cut,lower<=cut ->YkT s cut L -> (forall x,live_history L s x ->Yam Yap x=true ->cut+1<=clock x ->YhM start s bs pl rows n bo arr tx log buf msg fence first L x) -> (forall x,live_history L s x ->Yam Yap x=true ->cut+1<=clock x ->Yim bs pl rows n bo arr tx log buf msg fence first x) -> (forall a,Yd4 L s a cut ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames) -> (forall sel,Yga sel s -> (forall p len,sel p len ->88<=w2n p/\24<=len/\w2n p+len<=w2n tx) ->forall a,Yd4 L s a cut ->Yga sel a) ->forall x,live_history L s x ->Yam Yap x=true ->cut+1<=clock x ->Yied x) ->YLP start s lower ->YkT s lower L/\Yief s lower lower.
Proof.
intros D start U P Seeds Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Entry Seed Sys Path TimeSys Log Pending Limits Supply.
assert(Map:mapped start)by exact(conj Code(YQ guestAst _ s0 D)).
assert(Block:forall x:state 64 HostMemory.HostMemory,Y7 x bs tx msg fence first owns ->YgBx x).
{ intros x(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
exists bs;split;[exact Bs|change(w2n Yy)with scratchStart in Hi;lia]. }
assert(After:w2n log+YP<=w2n tx)by(destruct Geo as(_&JEnd&Gap&Rest);lia).
pose proof(N.le_trans _ _ _ Sponge Low)as Front.
assert(Build:forall cut,lower<=cut ->YkT s cut L ->Yief s lower(cut+1) ->Yieg start s cut).
{ intros cut Le Fuel Dispatch.
assert(Uc:YC QG.entry_call start cut)by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc:YB QG.entry_call start cut)by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(BalanceAt:YBj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s cut).
{ intros a u op Hit Fetch Eq T Run End;exact(Balance a u op Hit Fetch Eq T Run ltac:(lia)). }
assert(DispatchAt:(forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->YIE(w2n op) ->~(w2n op=71/\Yny owns a) -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\(Ybw a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->cut<=clock b ->Yd4 L s a(cut+1) ->L a -> (List.In(w2n op)Yf2 ->YiGr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op cut))).
{ intros a b op Hit Fetch Price Read Byte Case Self Height Change Run End(pre&Prefix&Guard&Tick&Same&Hist)Live Writer wide Choice More steps dest fn args ret Route Site res z Call Flow Z.
exact(Dispatch a b op Hit Fetch Price Read Byte Case Self Height Change Run ltac:(lia) (ex_intro _ pre(conj Prefix(conj Guard(conj Tick(conj Same Hist)))))Live Writer wide Choice More steps dest fn args ret Route Site res z Call Flow ltac:(lia)). }
pose proof(Yia4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s cut D Uc Pc(fun h H=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target BalanceAt(fun T=>Entry ltac:(lia))Fuel DispatchAt)as Step.
destruct(Yia2 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns input ctxt s0 k s cut D Uc Pc(fun h H=>Seeds h ltac:(lia))Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target BalanceAt(fun T=>Entry ltac:(lia))Fuel Step DispatchAt)as(Regions&Heads).
destruct(Seeds cut Le)as(_&_&_&_&Light&LaunchReady&Layout&Clean).
assert(Uc1:YC QG.entry_call start(cut+1))by(intros p y f args b ls sh C0 S A E B;exact(U p y f args b ls sh C0 S A E ltac:(lia))).
assert(Pc1:YB QG.entry_call start(cut+1))by(intros tag y sp fp S B;exact(P tag y sp fp S ltac:(lia))).
assert(Tables:forall y,L y ->Y7 y bs tx msg fence first owns/\ Yak y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\Yav y).
{ intros y((R&Link) &_);exact(conj(proj1 R)(conj(YeA y bs tx msg fence first _ owns(proj1 R)Sub)Link)). }
destruct(YidO input ctxt s0 k cut s bs pl rows n bo arr tx log buf msg fence first floor owns L D At Uc1 Pc1 Front(proj1 Geo)After Bound Geo(fun z Pr G Time=>Fuel z Pr G ltac:(lia))Query0 Journal Tables Heads Light LaunchReady Regions Layout Clean)as(Packets&Buff&Writers&Motion&Steps).
assert(Every:forall x,live_history L s x ->Yam Yap x=true ->cut+1<=clock x ->Yim bs pl rows n bo arr tx log buf msg fence first x).
{ intros x Hist On T;exact(Y0x input ctxt s0 k s(cut+1)bs pl rows n bo arr tx log buf msg fence first L D At(proj1 Geo)After(fun B=>Entry ltac:(lia))Packets Steps x Hist On T). }
assert(Storage:forall a,Yd4 L s a cut ->exists frames,Yf9 bs pl rows n bo arr tx log buf msg fence first a frames).
{ intros a(x&Pr&On&T&Same&Hist).
destruct(proj1(proj1(Heads x Hist On T)))as(ev&rec&tail&root&stack&Exec&_&Spill&_).
pose proof(proj1 Exec)as(E&Cur&_).
exists(cons(ev,rec)tail).
exact(Yf0 bs pl rows n bo arr tx log buf msg fence first x a _ Same(Every x Hist On T ev rec tail(conj E(conj Cur Spill)))). }
assert(Moves:forall last,live_history L s last ->cut<clock last ->Y7N s(clock last-1)).
{ refine(YiZN input ctxt s0 k s cut bs pl rows n bo arr tx log buf msg fence first L D Map At Uc Pc Front(proj1 Geo)After Fuel Buff Motion _).
intros x Pr On Time Hist.
destruct(proj1(proj2(Heads x Hist On ltac:(lia))))as(Full&Stack&Own0&Order).
exact(conj Full(conj Stack(conj Own0(conj Order(Every x Hist On ltac:(lia)))))). }
intros x Hist On T;split;[exact(Heads x Hist On T)|split;[exact(Every x Hist On T)|]].
exact(Limits cut Le Fuel Heads Every Storage(fun sel=>YiZP s cut bs pl rows n bo arr tx log buf msg fence first L sel M Storage Moves)x Hist On T). }
pose proof(Yieh start s lower Code At Supply Build)as Derive.
assert(Banks:forall cut,lower<=cut ->YkT s cut L ->forall x,live_history L s x ->Yam Yap x=true ->cut<clock x ->YhM start s bs pl rows n bo arr tx log buf msg fence first L x).
{ intros c Le Fuel x H On T.
apply(proj1(Build c Le Fuel(Derive(c+1)ltac:(lia) (fun z Past Guard Tick=>Fuel z Past Guard ltac:(lia)))x H On ltac:(lia))). }
assert(Chains:forall cut,lower<=cut ->Yrj s cut ->forall x,live_history L s x ->Yam Yap x=true ->cut<clock x ->Yim bs pl rows n bo arr tx log buf msg fence first x).
{ intros c Le Prev x Hist On T.
pose proof(YXc s c L Prev)as Fuel.
exact(proj1(proj2(Build c Le Fuel(Derive(c+1)ltac:(lia) (fun z Past Guard Tick=>Fuel z Past Guard ltac:(lia)))x Hist On ltac:(lia)))). }
assert(Cleanup:YieU start s lower L(YhM start s bs pl rows n bo arr tx log buf msg fence first L)).
{ intros x y Prefix On Run Next Time Hist Lx Ly Past Active Arena base credit Meter Cap j Work Clean.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
assert(Strong:clock y<clock x)by lia.
pose proof(Chains(clock y) (N.lt_le_incl _ _ Time)Past x Hist On Strong)as Store.
destruct(Seeds lower(N.le_refl _))as(_&_&_&_&_&_&Layout&Residual).
assert(BW:YieW x y).
{ refine(YieX input ctxt s0 k lower s x y j D Layout _ _ Residual At Prefix On Run Next ltac:(lia) (proj1(proj1 Active))Clean).
- intros p w f args b ls sh C0 S A E B;exact(U p w f args b ls sh C0 S A E ltac:(lia)).
- intros tag w sp fp S B;exact(P tag w sp fp S ltac:(lia)). }
exact(Yieb bs pl rows n bo arr tx log buf msg fence first floor start x y base credit j(path_mapped _ _ _ _ M(Yck s x Prefix))Geo(proj2(proj1 Lx)) (proj1(proj2 Active)) (proj2(proj2(proj2 Active))Prefix Lx x eq_refl) (proj1(Residual s x y j At Prefix On Run Next Clean ltac:(lia) (proj1(proj1 Active))))Store(Yi14 bs tx msg fence first x(proj2(proj1 Active))) (proj1(proj1 Active)) (proj2 Ly)Meter Run Next Clean BW(Pending(clock y)x Time Strong Past Prefix On Hist Lx Active Store)). }
pose proof(YidQ input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L D Map Sys Path TimeSys Front U P Log After(YidR input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L D Map Sys Path TimeSys U P Chains(YidV input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L D Map Sys Path Seeds(YidX input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first owns L D Map Sys Path TimeSys U P Query0(fun x Live=>proj1(proj1(proj1 Live))) (Yidc input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L D Map Sys Path U P Seeds(Yidl input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L D Map Sys Path TimeSys U P(YieV input ctxt s0 k sys s lower bs pl rows n bo arr tx log buf msg fence first L D Map Sys Path U P TimeSys Seeds(fun x Live=>ex_intro _ owns(conj(proj1(proj1(proj1 Live)))Query0))Cleanup)))))))as Debits.
assert(Move:Yia5 start s lower L(Yb4 start)).
{ intros x y Pfx On Run Next Time Hist A B Prev _.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
exact(Debits x y Pfx On Run Next Time Hist A B Prev(Banks(clock y)ltac:(lia) (YXc s _ L Prev)x Hist On ltac:(lia))). }
enough(Fuel:YkT s lower L)by exact(conj Fuel(Derive lower(N.le_refl _)Fuel)).
intros last Past On End History.
assert(Prev:Yrj s(clock last-1)).
{ refine(Yia6 input ctxt s0 k s lower L(clock last-1)D Map At U P Seed ltac:(lia)_(fun c Le F x H G T=>proj1(proj1(Banks c Le F x H G T)))Move).
intros x Prefix Guard Time.
pose proof(YiZL L s last History x Prefix ltac:(lia))as H.
split;[exact H|].
inversion H as[|a b A B C E Live Succ];subst.
- destruct(Block s Reg)as(w&WordAt&Small);exists w;exact(conj WordAt Small).
- exact(Block x(proj1(proj1(proj1(Succ Guard))))). }
exact(YXc s _ L Prev last Past On ltac:(lia)History).
Qed.
End Driver.
End QhO.
Module QcZT.
Import Qbp QhK QXj Qup QcX4 Qbh4 Qdz.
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
Import QbZ QZ Qdv Qcs Qaa QaG Qcj QQ QaH Qb7 Qac Qb4 QJ QaU Qab QcX8 Q60 QhO QcKa Qk4 QcG QkS Qmi QY QN Qaz Qcp Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet stop:word 64)(owns:word 64->N->Prop).
Let bytes:=w2n stop-w2n packet.
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Theorem Yiej start head lower:mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall en,reached driver head Qcs.finish_body en ->YbC en log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yq0 u v/\Yav v)) ->forall x a ep en z result child rec parent prev pm tail,Qbp.driver_prefix head x ->L x ->YhM start head bs pl rows n bo arr tx log buf msg fence first L x ->Yj a=Yj x ->evaluate(Qdz.epilogue_call,a)=(None,ep) ->Yj en=Yj ep ->mapped en ->Yk4 x en ->reached driver head Qcs.finish_body en ->Ytb x en child rec parent prev(n2w 2)pm tail ->evaluate(Qcs.finish_body,en)=(result,z) ->lower<=clock z ->forall mid,returned_deposit en en mid child pm ->YiYq en mid child rec pm bs tx msg fence first[(parent,prev)].
Proof.
intros M Owned Room Bound Geo Setter x a ep en z result child rec parent prev pm tail Prefix Lx((Bank&_) & (Full&Floor&Own&_) &_&Journal)Same Epi Entry Me High At(Chain&_&_&Fc&LowRec&Gap&Ahead&Fr&RoomP&_)Run Time mid Ret.
pose proof(Yck head x Prefix)as Loop.
pose proof(path_mapped _ _ _ _ M Loop)as Mx.
assert(Ma:mapped a)by(change(mapped(Yj a));now rewrite Same).
assert(ZeroX:Yl x child 160=panSem.Word(n2w 0)).
{ pose proof(proj1 Ret)as Clean.
unfold Yl in Clean;rewrite(proj1 High)in Clean;[exact Clean|].
change(w2n Yy)with scratchStart.
destruct Fc as(Low&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yq by lia;lia. }
assert(A:YF a child)by(change(YF(Yj a)child);rewrite Same;exact(proj1 Chain)).
assert(Z:Yl a child 160=panSem.Word(n2w 0))by(change(Yl(Yj a)child 160=panSem.Word(n2w 0));rewrite Same;exact ZeroX).
pose proof(eq_trans Entry(eq_trans(Yi0s a ep child(proj1 Ma)A Z Epi)Same))as Frame.
destruct(Journal Prefix Lx en Frame)as(_&_&_&_&_&_&_&Names).
pose proof(YgR x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(proj1(proj1 Lx)))as Reg.
pose proof(proj2(proj1(Ygt start x bs tx msg fence first Full Floor Own))child rec _ Chain)as Reserve.
pose proof Bank as(ev&slot&frames&root&stack&Ex&_).
pose proof(proj1 Ex)as(E&Cur&_).
unfold YF in E;rewrite(proj1 Chain)in E;injection E as<-.
rewrite(proj1(proj2 Chain))in Cur;injection Cur as<-.
pose proof(proj1(proj2 Ex))as(base&cap&top&_&_&Cursor&Limit0&_).
intros u v rv hp len key Visit Step Mu Act Sp FpStep Bal Idx Zero Code Len Addr0 Read MsgEq Small Limit Pass Lu Target Exec MG D B.
assert(Gu:G u).
{ exact(conj(YhJ en u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Me Reg Owned Room Step Bal Idx)Lu). }
assert(CutV:lower<=clock v).
{ pose proof(YaP _ _ _ _ Visit)as T;rewrite Run,Exec in T;cbn[snd]in T;lia. }
destruct(Setter en At Names u v hp len rv Visit Target Code Len Small Limit Exec CutV Gu)as((Move&Keep) &Preserve&Caller).
assert(Order:forall q:word 64,w2n rec<=w2n q ->Y5t u q).
{ intros q LimitQ.
destruct(proj1 Ex)as(_&_&_&base0&h&cap0&fp&sp&_&_&_&_&_&_&_&S0&F0&_&Ord&_).
rewrite S0 in Cursor;injection Cursor as<-.
exists fp,sp;split;[rewrite FpStep,(proj1(proj2 High))by(cbn;tauto);exact F0|].
split;[rewrite Sp,(proj1(proj2 High))by(cbn;tauto);exact S0|lia]. }
split;[intros q Q;exact(proj2(Preserve q ltac:(lia)(Order q Q)))|].
destruct Geo as(_&_&_&Tx&_).
split;[exact(proj1(Preserve rec LowRec(Order rec(N.le_refl _))))|].
split;[exact Caller|split;[lia|split]].
- intros O R;exists O;split;[exact(Move O R)|intros;assumption].
- intros p r[I|[]]b size Rel q Cell;injection I as<- <-.
destruct Reserve as(O&R&Seg).
assert(Old:YeY x parent b size)by(change(YeY(Yj en)parent b size)in Rel;now rewrite Frame in Rel).
destruct(Seg parent prev(or_intror(or_introl eq_refl))b size Old)as(Held&Above).
refine(Keep O(Pass O(Ya0 x en _ _ _ _ _ Frame O R))b size q Held _ Cell).
destruct R as(h&os&fs&ws0&_&_&_&_&TF&FM&_);lia.
Qed.
Theorem Yiek start head lower:mapped head ->owns packet bytes ->w2n msg+176<=w2n packet ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall en,reached driver head Qcs.finish_body en ->YbC en log ->Ykc bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns en lower(fun u v=>history_setter_heap bs arr tx msg fence first u v/\Yq0 u v/\Yav v)) ->Yiec start head lower L bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M Owned Room Bound Geo Setter cut x Before After Past Prefix On Hist Lx Active Storage a ep en z result child rec parent prev kind pm tail Hit Same Epi Test Path Entry Here Me Links High Parent Run Time Flow Kind sn mid Reach Eq K Kid Msg Pre TimeM Ret.
pose proof(Yck head x Prefix)as Loop.
destruct(Qb7.Yfo x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Inside Hit) (reached_trans _ _ _ _ _ _ Path Here))as At.
subst kind.
exact(Yiej start head lower M Owned Room Bound Geo Setter x a ep en z(Some result)child rec parent prev pm tail Prefix Lx Active Same Epi Entry Me High At Parent Run ltac:(lia)mid Ret).
Qed.
End Driver.
End QcZT.
Module QcZU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QP2 SiteTracker QF4 Qe0 QFr QtL QjO QAJ Qap QN QT QJ QU.
Open Scope N_scope.
Import QUo Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QhD Qc8.
Lemma Yiel {F}(en sn:state 64 F)rec child parent prev kind message:lreach(Yh guestFn_finish_child)en YcH sn ->FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yju en rec parent prev kind message ->Ya sn(strlit "child")child/\Ya sn(strlit "kind")kind/\Ya sn(strlit "msg")message.
Proof.
intros R Cur Act(_&_&Tag&Msg).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)en)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)en bd en)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E&_)|[Rl|(w&_&_&Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,YcH<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(Yfss _ _ _ NW Rl)as ->.
change(FLOOKUP(globals en)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
change(FLOOKUP(globals en)(strlit "ev")=Some v0)in Ev0;rewrite Act in Ev0;injection Ev0 as<-.
lazymatch type of Ev2 with eval ?st _=Some _=>assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YGJ st rec 16 kind v2 H Tag Ev2)as K;subst v2;clear H end.
lazymatch type of Ev3 with eval ?st _=Some _=>assert(H:Ya st(strlit "rec")rec)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity);pose proof(YGJ st rec 40 message v3 H Msg Ev3)as Q;subst v3 end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;reflexivity.
- exfalso;refine(Yfsq _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
End QcZU.
Module Q6c.
Import Qco Qbj QkB Qat QcU Qjr Qtq QHe Qgu QoG Qc0 Qah QrX Qf8 Qbo Qfx Qec QgY Qkc Qad QXp QLt QYG QxI QfQ QmM Qee QaF Qx8 QbF Qbu Qbc Qai QY QG Qge Qvx.
Import BBCopy QbD QaH.
Import Qfa Qbf Qg0 QiD Qas QT QU Qap QaV Qj7 Qs4 QSo QdE QAB QQ QWN QQR QeU Qac Qkr Qon QJ Qab Qaj Qmx QN Qak QM7 QZ Qaa.
Import Parameters.
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qfa QiD Qas Qgu QZ QT QU QoG Qco Qaa Qap Qc0 Qah QrX Qf8 QaV Qbo QQA Qj7 Qs4 Qsl QdE QQ QbF Qfx Qac Qai QJ Qec QgY Qbj QY QkB QN Qkc Qat QG QcU Qad Qab QHe Qfp Qjr.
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
Import QiD Qb1 QaF Qap QbD Qah Qj7 QdE QQ QbF Qbc QeU Qac Qai QJ QY QN QG QHe QXp QXY QM7 QQA Q27 QUa.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma Yiem ev i:YH ev ->i=32 \/i=64 \/i=192 \/i=112 ->YO2 ev(ev+n2w i)%w.
Proof.
intros(_&Hi&_)I;change scratchEnd with 2965299200 in Hi.
assert(Off:forall j,j<=240 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros j J;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[intro E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia|rewrite Off by lia;lia].
Qed.
Lemma Yien {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "stack_pop")[]q)s ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "stack_pop")[]q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\(forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yl t ev i=Yl s ev i)) \/exists u last,reached body start q u/\mapped u/\Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ (forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yl u ev i=Yl s ev i) /\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yir body start s t key sh _[]q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yl z ev i=Yl s ev i).
{ intros i I;pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
apply(proj2(Y5W s ev(strlit "stack_pop") []1 bd ls rt r0 z eq_refl Ms Fr(proj1(proj1 LF))Entry Body Fl0)).
exact(Yiem ev i Fr I). }
assert(Se:YcN(strlit "stack_pop")=true)by(vm_compute;reflexivity).
assert(Iz:qbb o ev rec z).
{ exact(YX5 body start o ev rec(panLang.DecCall key sh(strlit "stack_pop")[]q)(strlit "stack_pop")[]Mst Fr Gap Se(conj eq_refl eq_refl)s bd ls rt r0 z Site Ix Entry Body Fl0). }
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(Yho o z t ev rec Ft Iz)|intros i I;unfold Yl;rewrite(f_equal memory Ft:memory t=memory z);exact(Slot i I)]].
set(u:=set_var key v(set_locals(locals s)z))in*.
assert(Bind:Yzo s u key(strlit "stack_pop")[]).
{ destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,v,z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Ytk(strlit "stack_pop")=Some 1)by(vm_compute;reflexivity).
destruct(Y1I s u key(strlit "stack_pop")[]ev rec 1 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y3L s u key(strlit "stack_pop")[]ev 1 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YVk _ _ _ _ _ Ms Bind)|split;[|exact(conj Slot(conj Tail Ft))]]].
exact(conj N(conj(Yho o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma Yieo {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "to_address_masked")es q)s ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "to_address_masked")es q,s)=(r,t) ->Yah r ->exists u last,reached body start q u/\mapped u/\Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ (forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yl u ev i=Yl s ev i) /\ Ya u key(ev+n2w 240)%w/\locals u=locals s|+ (key,ValWord(ev+n2w 240)%w) /\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Mst Site(N&Ix&LF&LH)E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
destruct(Yir body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&A&L&_).
assert(Lg:=L);rewrite(proj1 Ms)in Lg.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Sf:evm_safe_callee 4(strlit "to_address_masked")=true)by(vm_compute;reflexivity).
exact(Yn9 4(strlit "to_address_masked")Sf vs bd ls rt Lg(set_locals ls(dec_clock s))z ex(proj1 Ms)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock s)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 LF)).
pose proof(YdES(set_locals ls(dec_clock s))z ev v Ev Body)as ->.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+260<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock s))z ev _(proj1 Ms)Ev Roof Body)as(Gl&Mem).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yl z ev i=Yl s ev i).
{ intros i I;apply Mem;left;pose proof(proj2(Yiem ev i Fr I));lia. }
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
assert(Iz:qbb o ev rec z).
{ apply(Yfy7 s z o ev rec Fr Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros x[X|[X|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(u:=set_var key(ValWord(ev+n2w 240)%w)(set_locals(locals s)z))in*.
assert(Bind:Yzo s u key(strlit "to_address_masked")es).
{ exists vs,(Yh guestFn_to_address_masked),ls,rt,(ValWord(ev+n2w 240)%w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]. }
assert(Price:Ytk(strlit "to_address_masked")=Some 0)by(vm_compute;reflexivity).
destruct(Y1I s u key(strlit "to_address_masked")es ev rec 0 bs pl rows n bo arr tx log builder msg fence first a b Price Ms Fr LF Bind)as(LFu&_&_).
pose proof(Y3L s u key(strlit "to_address_masked")es ev 0 bs pl rows n bo arr tx log builder msg fence first Price Ms Fr(proj1(proj1 LF))Bind LH)as LHu.
exists u,last;split;[exact Next|split;[exact(YVk _ _ _ _ _ Ms Bind)|split;[|split;[exact Slot|split;[exact(Yfej s z key _)|split;[reflexivity|exact(conj Tail Ft)]]]]]].
exact(conj N(conj(Yho o z u ev rec eq_refl Iz)(conj LFu LHu))).
Qed.
Lemma Yiep {F} body(start s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b key sh es q r:mapped start ->reached body start(panLang.DecCall key sh(strlit "access_gas_cost")es q)s ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->evaluate(panLang.DecCall key sh(strlit "access_gas_cost")es q,s)=(r,t) ->Yah r -> (qbb o ev rec t/\(forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yl t ev i=Yl s ev i)) \/exists u last w,reached body start q u/\mapped u/\Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b u/\ (forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yl u ev i=Yl s ev i) /\ locals u=locals s|+ (key,ValWord w) /\evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros Mst Site Bs E Fl.
pose proof(path_mapped _ _ _ _ Mst Site)as Ms.
pose proof Bs as(N&_).
destruct(Yir body start s t key sh _ es q r Site E Fl)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
set(Q:=Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)by(intros x y Ex Dx Bx;exact(YiBe o x y ev rec bs pl rows n bo arr tx log builder msg fence first a b Ex Dx Bx)).
assert(Ar:arithmetic_reader 5(strlit "access_gas_cost")=true)by(vm_compute;reflexivity).
assert(Slot:forall i,i=32 \/i=64 \/i=192 \/i=112 ->Yl z ev i=Yl s ev i).
{ intros i I;refine(reader_invocation body start(fun u=>Yl u ev i=Yl s ev i)(strlit "access_gas_cost")Ar _ Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site eq_refl Entry Body Fl0).
intros x y Eq _ _;unfold Yl;now rewrite(f_equal fst Eq:memory y=memory x). }
pose proof(reader_invocation body start Q(strlit "access_gas_cost")Ar T Mst(panLang.DecCall key sh(strlit "access_gas_cost")es q)es(conj eq_refl eq_refl)s bd ls rt r0 z Site Bs Entry Body Fl0)as Qz.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)];[right|left;split;[exact(proj1(proj2(YVX o z t ev rec bs pl rows n bo arr tx log builder msg fence first a b Ft Qz)))|intros i I;unfold Yl;rewrite(f_equal memory Ft:memory t=memory z);exact(Slot i I)]].
assert(W:exists w,v=ValWord w).
{ pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "access_gas_cost")=Some([(strlit "addr",One)],(Yh guestFn_access_gas_cost,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn L)as Eb;subst bd.
destruct(Yaf8 _ _ v Body)as[Ev|Ev];eexists;exact Ev. }
destruct W as(w& ->).
set(u:=set_var key(ValWord w)(set_locals(locals s)z))in*.
assert(Mu:mapped u).
{ assert(Bind:Yzo s u key(strlit "access_gas_cost")es)by(destruct Entry as(vs&A&L&_);exists vs,bd,ls,rt,(ValWord w),z;split;[exact A|split;[exact L|split;[exact Body|reflexivity]]]).
exact(YVk _ _ _ _ _ Ms Bind). }
exists u,last,w;split;[exact Next|split;[exact Mu|split;[exact(YVX o z u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Qz)|exact(conj Slot(conj eq_refl(conj Tail Ft)))] ]].
Qed.
Lemma Yieq {F}(s t o:state 64 F)ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c:mapped s ->Ypl o ev rec bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s(strlit "c")c ->evaluate(YxC,s)=(None,t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M(N&Ix&LF&LH)Addr C E.
destruct N as(Fr&_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyC s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl s msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
pose proof(proj2(proj2(proj1 LH)))as Idx.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydh s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,C;rewrite Addr,C in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
intros cell HiCell;rewrite(f_equal(@memory 64 _)Ft:memory t=memory z).
exact(YgEu en z ev a hp(ev+n2w 240)%w c rv Fr M Act S168(Yh6 s en hp a eq_refl eq_refl eq_refl Row)Hp Lim eq_refl eq_refl Body cell HiCell).
Qed.
Theorem Yier input ctxt s0 k fb T h t r lower ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq Yka(panLang.Seq YxC(panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function Yux 3)T=true ->reached QG.entry_call start fb h ->Ypl h ev rec bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->YdU h ev ->YiG h t ev rec.
Proof.
intros D start Shape Ct Root Bh U P Run Good Low Al.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct N as(Fr&Gap);pose proof(conj Fr Gap)as N.
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Mh:YiG h h ev rec)by exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _)).
destruct(Yien _ h h t h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(Done&K)|(u1&l1&S1&M1&B1&K1&R1&F1)].
{ exact(Yrh h h t ev rec Mh(proj1(proj1 Done)) (fun i I=>K i ltac:(tauto))). }
apply(Yoc h l1 t ev rec(f_equal(@Yx _)F1)).
pose proof(Yrh h h u1 ev rec Mh(proj1(proj1(proj1(proj2 B1)))) (fun i I=>K1 i ltac:(tauto)))as G1.
destruct(Yieo _ h u1 l1 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2&K2&A2&_&R2&F2).
apply(Yoc h l2 l1 ev rec(f_equal(@Yx _)F2)).
pose proof(Yrh h u1 u2 ev rec G1(proj1(proj1(proj1(proj2 B2)))) (fun i I=>K2 i ltac:(tauto)))as G2.
destruct(Yiep _ h u2 l2 h ev rec bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(Done&K)|(u3&l3&c&S3&M3&B3&K3&Loc3&R3&F3)].
{ exact(Yrh h u2 l2 ev rec G2(proj1(proj1 Done)) (fun i I=>K i ltac:(tauto))). }
apply(Yoc h l3 l2 ev rec(f_equal(@Yx _)F3)).
pose proof(Yrh h u2 u3 ev rec G2(proj1(proj1(proj1(proj2 B3)))) (fun i I=>K3 i ltac:(tauto)))as G3.
pose proof(eq_trans(K3 112 ltac:(tauto))(eq_trans(K2 112 ltac:(tauto))(K1 112 ltac:(tauto))))as Slot3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
assert(Fee:Yeo(effect_function Yux 2)Yka=true)by(vm_compute;reflexivity).
assert(Ch:Yeo(effect_function YcN 2)Yka=true/\ keeps_local(strlit "addr")Yka=true/\keeps_local(strlit "c")Yka=true)by(vm_compute;repeat split;reflexivity).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(YIx h u3 l3 ev rec G3(YFH Yka u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1 G3)E Lf)). }
destruct(YiBl u3 u4 h ev rec Yka 2 None Cc M3 Fr Gap I3 E Logic.I Slot3)as(I4&_).
pose proof(YIx h u3 u4 ev rec G3(YFH Yka u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1 G3)E Logic.I))as G4.
pose proof(Ysa Yka u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG Yka u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(Yka,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeO _(Yka,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWK u4 l3 o M4 E5 Good). }
destruct(YiBm u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(I5&RM5&Idx5&Loc5&_).
pose proof(Yieq u4 u5 h ev rec bs pl rows n bo arr tx log builder msg fence first a b c M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as Warm.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
assert(Slot:forall i,i=32 \/i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
assert(G5:YiG h u5 ev rec).
{ apply(Yrh h u4 u5 ev rec G4(proj1(proj1 I5))).
intros i I;apply Warm;rewrite Slot by exact I;pose proof(proj1 Fr)as Pf0;change(w2n Yy)with scratchStart;lia. }
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "get_account")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Yoc h last l3 ev rec(f_equal(@Yx _)Ft)).
pose proof(Yho h u5 en ev rec eq_refl I5)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Key:Yet en bs tx(ev+n2w 240)%w).
{ left;split;rewrite Off;[change(w2n Yy)with scratchStart;lia|change(dimword 64)with 18446744073709551616;lia]. }
destruct(Ygo en bs tx _(Yek u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(YfyM input ctxt s0 k en z h ev rec v sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Fr Gap(Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen SpLo SpRec Ien)as Iz.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
assert(Z:YiG h z ev rec).
{ apply(Yrh h en z ev rec(Yoc h u5 en ev rec eq_refl G5) (proj1(proj1 Iz))).
intros i I;unfold Yl.
exact(Y7G input ctxt s0 k en z v _ sp lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)(Ycu u5 en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM5)_ Kp Kaddr Spen ltac:(rewrite Slot by exact I;lia)ltac:(rewrite Slot by exact I;lia)U P Body ltac:(lia)). }
pose proof(Yoc h z u6 ev rec eq_refl Z)as G6.
exact(YIx h u6 last ev rec G6(YFH T u6 last ev rec 3 r Ct(path_mapped _ _ _ _ Ms Next)Fr Gap(proj1 G6)Tail Lf)).
Qed.
Theorem Yies(op:account_operation)input ctxt s0 k lower(s t:state 64 HostMemory.HostMemory)ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->(op=ReadBalance \/op=ReadHash) ->eval s Yar=Some(ValWord(YVa op)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->YaE s ev rec ->Yad s ev ->YH ev ->w2n rec+104<=w2n ev ->YU9 s ev rec ->YdU s ev ->YdX s t ev rec/\YdU t ev/\spendable t ev<=spendable s ev.
Proof.
intros D start U P Root Which Fetch Run Low St Pb Fr Gap Head Al.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
split.
{ destruct Which as[->| ->].
- exact(proj1(YiBp input ctxt s0 k lower s t ev rec 49 D U P Root(or_introl eq_refl)Fetch Run Low St Pb Fr Gap Head)).
- exact(proj1(YiBp input ctxt s0 k lower s t ev rec 63 D U P Root(or_intror eq_refl)Fetch Run Low St Pb Fr Gap Head)). }
destruct Head as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&aa&ak&LF&LH).
assert(Route:exists cost,Ygr(YVa op)dispatcher=Some(cost,Some(Ykv(YelM op))))by(destruct op;vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(YelM op)=Some([],(Yh(YgEy op),One)))by(destruct op;vm_compute;reflexivity).
pose proof(YQK _ _ s t _ _ _ Route Fn(reached_root _ _)Fetch Ms Run)as Hit.
set(h:=set_locals FEMPTY(dec_clock(Ya2 s(YVa op))))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Hit)as Site.
assert(Bh:Ypl h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak h).
{ refine(YVX h s h ev rec bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl(conj(conj Fr Gap)(conj(conj(conj St _)Pb)(conj LF LH)))).
intros q _;reflexivity. }
assert(Action:forall z r,evaluate(dispatcher,Ya2 s(YVa op))=(r,z) ->Yah r ->YiG s z ev rec).
{ intros z r Step Good.
refine(YAT(Ya2 s(YVa op))z _ _ _(fun x=>YiG s x ev rec)r Route(Yx4 _ _ Fn)eq_refl Ms _ _ Step Good).
- intros x y Eq C;exact(Yoc s x y ev rec Eq C).
- intros y o Body Flow.
assert(Time:lower<=clock y)by exact(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Hit Run Body)).
destruct Which as[->| ->].
+exact(Yier input ctxt s0 k _ YBD h y o lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_balance_shape(proj1 account_tail_meter_checks)Site Bh U P Body Flow Time Al).
+exact(Yier input ctxt s0 k _ QiD.hash_tail h y o lower ev rec bs pl rows n bo arr tx log builder msg fence first aa ak D op_extcodehash_shape(proj2 account_tail_meter_checks)Site Bh U P Body Flow Time Al). }
destruct(metered_dispatch s t ev rec _ Fetch Ms Fr Gap Action Run)as((_&A) &B).
exact(conj A B).
Qed.
End Q6c.
Module Qs8.
Import QT QgZ QlL Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QaH QJ Qa3.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qa3 Qar Qkh QaF Qab QfW Qfp Ql5 QeJ Qa2 Qb4 Qbp Qcm Qao Qay QaP QbS Qam Qf4 Qee Qjv.
Import QcE BBCopy.
Import QgZ QlL Qeb QeD.
Import SourceSemantics Parameters.
Import QeJ Qg9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition Y6h(start:state 64 HostMemory.HostMemory)lower(Kind:state 64 HostMemory.HostMemory->state 64 HostMemory.HostMemory->N->Prop):=forall head x y,reached QG.entry_call start driver head ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->Yrj head(clock y) ->Yb4 start x ->YZ x ->forall base credit,YEA x base credit ->credit<=30000002 ->forall j,source_work YA YR(dec_clock x)=Some j ->Kind(dec_clock x)y j ->YDk y base/\YGX x y credit.
Definition Yw8 v(s t:state 64 HostMemory.HostMemory)j:= ~YbS s t j/\exists pc(b:word 8),w2n b=v/\ eval s(Ybc(strlit "ev")0)=Some pc/\ eval(Ybp(YaZ s)pc)Yar=Some(ValWord(w2w b)) /\ ~Ytg s b/\~Ys1 s b.
Theorem Yiet start lower:Y6h start lower(fun s t j=>YbS s t j) -> (forall v,List.In v Yf2 ->Y6h start lower(Yw8 v)) ->YiPa start lower.
Proof.
intros Clean Writers head x y At Past On Run Next Time Meter Bank Arena base credit M Cap j Work Pending.
destruct Pending as[Done|(NC&pc&b&Pc&Fetch&NE&NS&In)].
- exact(Clean head x y At Past On Run Next Time Meter Bank Arena base credit M Cap j Work Done).
- apply(Writers(w2n b)In head x y At Past On Run Next Time Meter Bank Arena base credit M Cap j Work).
split;[exact NC|exists pc,b;auto 8].
Qed.
End Qs8.
Module Q2X.
Import QE1 Qmt QRk QCn QbRq Qa2 Qge Qk2 Qdx QpI QSu QyS Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QT QN QQ Qgk QaG QaH QJ Qa3 QaP Qab QU.
Import Qap Qaa FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Qae Q2V QRp QcK.
Import Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ Qmt Qk2 Qlc QT QN QU QaQ Qap.
Import Qaa QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ Qmt QCn QRk QhD.
Import Qef.
Import Q7l QbRy.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj QeG QaX Qqb QaMp QAJ Qa2 QCJ Qcs QzL.
Import Qsm FrameIterationWork Qa3 Qbp QaP QiV QoX.
Import QgQ QaG Qat Qae Qee QbF Qbu Qge.
Import BBCopy QaH.
Import Qas QT QU Qap QQ QJ Qab QN Qaa.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qas QT QU Qaa Qap QQ QbF QJ QN Qat Qab Qfp.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import Qap QaG QQ QbF QhV QJ QN QXY QUa QT QgZ QU Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QQ QaH QJ Qa3.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qa3 QaG Qkh Qaa Qab QfW Qfp Ql5 Qae Qa2 Qbp QaP Qee Qjv.
Import QQ BBCopy.
Import QgZ.
Import SourceSemantics Parameters.
Import BBPc Q5Q QUa QXY.
Import Qbsq.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
    Lemma Yieu {F}(s:state 64 F)parent P:YH parent ->YjJ s parent P ->YjJ s parent(Yh7m parent).
Proof.
intros(_&Roof&_)(l&data&count&cap&Slot&Vec&Low&Top&Pos&Fit&Below&_).
change(w2n parent+280<=2965299200)in Roof.
exists l,data,count,cap;repeat(split;[assumption|]).
intros a A Cell.
assert(High:w2n parent<=w2n a)by(destruct A as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
destruct Cell as[(i&I& ->)|Span];[|lia].
rewrite Yq in High by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia).
cbn in I;intuition lia.
Qed.
Lemma Yiev {F}(s t:state 64 F)parent child hp P:mapped s ->YH parent ->w2n child+280<=w2n parent ->YF s parent ->Ya s(strlit "child")child ->Yn s hp ->w2n hp<=scratchStart ->YjJ s parent P ->Yws s(Yh7m parent) ->evaluate(Ydt,s)=(None,t) ->spendable t parent<=spendable s parent+spendable s child.
Proof.
intros M Fr Gap Ev Ch Hp Hi Log Union Run.
pose proof Fr as(Low&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Where:forall a,Yh7m parent a ->w2n parent<=w2n a/\w2n a<>w2n parent+96).
{ intros a[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Yh7n s t parent child hp M Fr Gap Ev Ch Hp Hi _(or_introl eq_refl)_(Yieu s parent P Fr Log)Union Run).
- intros a A;right;specialize(Where a A);lia.
- intros a A Eq;specialize(Where a A);subst a.
rewrite Yq in Where by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Q2X.
Module Q3z.
Import QazG QU4 QUR Qakt QSY QP2 Qtl QF4 QvD QAJ QCd QUo Qat QE1 QRk QbRq Qa2 Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QCR QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QT QN QQ QZ Qgk QaG QaH QJ Qa3 Qao Qay QaP Qab QU.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Qae Qad Q2V QRp Qcf QcK.
Import QCR Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QvD QAJ QCd Qtl Qk2 Qlc QT QN QU Qcf QaQ Qap.
Import QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae Qad.
Import Qao Qay.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby Qcf.
Import QbM Qum QF4 QU4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ Qtl QvD QRk QhD.
Import Qef.
Import Q7l QbRy.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj QeG QaX Qqb QaMp QAJ Qa2 QCd QCJ Qcs QzL.
Import QfY FrameIterationWork Qa3 Qbp QaP Qay Qao.
Import QgQ QaG Qat Qae Qad Qee QbF Qbu.
Import BBCopy QaH.
Import Qas QT QU Qap QQ QJ Qab QN QZ.
Import Base.
Import words alignment.
Import panSem.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import SourceAllocation.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qas QZ QT QU Qap QQ QbF QJ QN Qat Qad Qab Qfp.
Import lemmas.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import Qap QaG QQ QbF QJ QN QXY QT QgZ QU Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QQ QaH QJ Qa3.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qa3 Qiq QaG Qkh QZ Qab QfW Qfp Ql5 Qae QfY Qa2 Qbp Qao Qay QaP Qee Qjv.
Import QQ BBCopy.
Import QgZ.
Import SourceSemantics Parameters.
Import BBPc QXY.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Lemma Yiew {F}(s t:state 64 F)child p:mapped s ->Ya s(strlit "child")child ->YH child ->YH p ->w2n child<=w2n p ->YqF s child ->evaluate(YiJ,s)=(None,t) ->forall i,i<=280 ->Yl t p i=Yl s p i.
Proof.
intros M Ch Fc Fp Le Ready E i Small.
destruct(Yaz YA YiJ s)as(k&W).
destruct Ready as[(A&B)|(hp&a&b& (Ac&St&A20&S52&AR&SR&Away&_) &Floor)].
- destruct(YeX5 s t child k M Ch A B E W)as(_&Mem&_).
unfold Yl;apply Mem.
- pose proof Fc as(_&RoofC&_);change(w2n child+280<=2965299200)in RoofC.
destruct(YeX7 s t child hp a b k M Ch Floor ltac:(change(dimword 64)with 18446744073709551616;lia)Ac St A20 S52 AR SR Away E W)as(_&_&_&Write).
unfold Yl;apply Write;intros[In|In]; [apply(YeX8 s hp a AR)in In|apply(YeX8 s hp b SR)in In];rewrite(frame_offset p i Fp Small)in In;lia.
Qed.
  Lemma Yiex {F}(s t:state 64 F)parent hp ew:mapped s ->YF s parent ->YH parent ->Yl s parent 216=panSem.Word(n2w 0) ->Yn s hp ->w2n hp<=scratchStart ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord ew) ->evaluate(Yqd,s)=(None,t) ->forall i,i<=280 ->~List.In i[144;152;216] ->Yl t parent i=Yl s parent i.
Proof.
intros M Ev Fr R216 Hp Hpl Emp E i Small Out.
assert(Away:forall j,List.In j[144;152;216] ->(parent+n2w i)%w<>(parent+n2w j)%w).
{ intros j J;apply YfSA;[exact Fr|exact Small|cbn in J;lia|intro Eq;subst j;exact(Out J)]. }
unfold Yl.
destruct(YdfP s t M E)as(nv&N&Bound).
destruct(decide(nv=n2w 0))as[->|NZ].
- destruct(YcNn s t parent ew(proj1 M)N Ev Emp E)as(_&Keep);exact(Keep _ Away).
- pose proof Fr as(Low&Roof&_);change(w2n parent+280<=2965299200)in Roof.
pose proof(YWg s parent 216(n2w 0)M Fr Ev ltac:(cbn;auto)R216)as Cap.
assert(Pos:w2n(n2w 0:word 64)<w2n nv).
{ change(w2n(n2w 0:word 64))with 0;destruct(N.eq_dec(w2n nv)0)as[Z|Z];[exfalso;apply NZ;rewrite<-(n2w_w2n nv),Z;reflexivity|lia]. }
assert(Fit:w2n nv+32<dimword 64)by(change(w2n nv<=33806089704+31)in Bound;change(dimword 64)with 18446744073709551616;lia).
destruct(Ydeg s t parent hp nv(n2w 0)(proj1 M)Ev Hp ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change(w2n Yy)with scratchStart;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)N Cap Pos Fit E)as(_&Span&_&_&_&Keep).
apply Keep;[right;rewrite(frame_offset parent i Fr Small);change(w2n Yy)with scratchStart in Span;lia|exact Away].
Qed.
End Q3z.
Module QcZV.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdx Qab QJ Qaf QG QN QT QcK QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qar1 Qx4 Qcs FrameIterationWork.
Import QaX QtL QbG Qtb.
Import asm.
Import lemmas.
Import QaNn QKL QQr Qap.
Local Definition Yiey:=match Yh guestFn_create_finish with|Dec _ _ _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Local Definition Yiez(p:prog 64):=match p with|DecCall k _ f _ _=>bool_decide(k=strlit "stored_code") &&bool_decide(f=strlit "alloc") |_=>false end.
Local Definition Yif0:=[seq_second;binding_tail;seq_second;seq_second].
Local Example size_route:unique_route Yif0 Yiez Yiey YEq.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yif1 {F}(start c:state 64 F):code start=Yi ->reached QG.entry_call start YEq c ->exists n,Ya c(strlit "n")n/\w2n n<=65536.
Proof.
intros C At;destruct(YeX _ _ _ _ start c size_route C At)as(x&Hit&q1&a& [= <-] &E1&q2&b& [= <-] &E2&q3&d& [= <-] &E3&q4&e& [= <-] &E4&_& ->).
destruct(seq_child_cases _ _ _ _ _ E1)as[(Bad&_)|(_&Gate)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ E3)as[(Bad&_)|(_&Reg)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad&_)|(_&Bank)];[discriminate Bad|].
rewrite evaluate_eqn in Gate;cbn[evaluate_body eval]in Gate.
destruct(FLOOKUP(locals x)(strlit "n"))as[[[n]| |]|]eqn:Nx;try discriminate Gate.
cbn[ValWord word_cmp]in Gate;rewrite word_lo_w2n in Gate;change(w2n(n2w 65536:word 64))with 65536 in Gate.
destruct(N.ltb_spec 65536(w2n n))as[Large|Small].
{ cbn iota in Gate;rewrite(evaluate_eqn(Raise _ _))in Gate;cbn[evaluate_body eval]in Gate;destruct(FLOOKUP _ _)in Gate;try destruct(_&&_)%bool in Gate;discriminate Gate. }
cbn iota in Gate;rewrite(evaluate_eqn panLang.Skip)in Gate;injection Gate as<-.
exists n;split;[|exact Small].
unfold Ya;lazymatch type of Bank with evaluate(?q,_)=_=>rewrite(Yl4(strlit "n")q eq_refl _ _ _ Bank I)end.
lazymatch type of Reg with evaluate(?q,_)=_=>rewrite(Yl4(strlit "n")q eq_refl _ _ _ Reg I)end.
assert(Cx:code x=Yi)by exact(YN _ _ C _ _ Hit).
destruct(YcTd _ _ _ _ _ _ _ _ E2)as[(ls&rt&Entry&_)|(body&ls&rt&value&returned&Entry&Exec&_& ->)].
- exfalso;pose proof(YedY _ _ _ _ _ _ Cx Entry)as Wrong;vm_compute in Wrong;discriminate.
- cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nx.
Qed.
End QcZV.
Module QcZW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qap Qby QJ QN QT QHK Qw3.
Import QbRY QQr Qbf ProtectedGlobal Qij Qa4 QcK.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_create_finish).
Local Definition deposit_leaf(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc") &&bool_decide(p=YEq)|_=>false end||arithmetic_read_only(arithmetic_reader 5)p.
Local Definition deposit_fn f:=YqE f||arithmetic_reader 5 f.
Local Example deposit_checked:Qdx.Yfm deposit_leaf deposit_fn body=true.
Proof. vm_compute;match goal with|-context[?d(?l= ?r)]=>destruct(d(l=r));[reflexivity|congruence]end. Qed.
Local Example install_keeps_ev:call_global_check(strlit "ev")(enabled Yg71)YEq=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
End QcZW.
Module QcZX.
Import Q74 QXw QP2 Qtl QF4 QzB QvD QAJ QCd QDD Qct QUo Qat QE1 Qmt QRk QCn QbRq Qa2 Qge Qk2 Qdx QpI QSu QyS Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import Qnw QdT Qes.
Import Qhi RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaY QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QN QQ QZ Qgk QaG QaH QJ Qa3 QaP Qab QU.
Import Qap Qaa FrameIterationWork Qfa.
Import QeG Qcs QaV Qjc QcG Qby Qae Q2V QRp QcK.
Import Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QvD QAJ Qmt QCd QDD Qct Qtl Qk2 Qlc QT QN QU QaQ Qap.
Import Qaa QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import QaV Qnw QdT.
Import Qfa Qes Qvw PlacedSites.
Import Qhi Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC QaY Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby Qnw Qhi QdT.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 QzB SiteTracker QbRO ProtectedGlobal.
Import QaQ Qtl QJn QvD Qmt QCn QRk QhD Qct.
Import Qef.
Import Q7l QbRy.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj QeG QaX Qqb QaMp QAJ QXw Qa2 QCd QCJ Qcs QzL QaY.
Import Qsm FrameIterationWork Qa3 Qbp QaP QiV QoX.
Import QgQ QaG Qat Qae Qee QbF Qbu QG Qge.
Import BBCopy QaH.
Import Qfa Qas QT QU Qap QaV QQ QJ Qab QN QZ Qaa.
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
Import Qfa QaV Qat Qap QbF QhV QT.
Import QU Qas QG QN QaH QJ.
Import FrameIterationWork.
Import Qa3 QaG Qkh QZ Qaa Qab QfW QdT Qfp Qct Ql5 Qae Qa2 Qbp QaP Qee Qjv.
Import QQ BBCopy.
Import QgZ.
Import BBPc Q5Q QUa QXY.
Import Qbsq Q2X.
Import Parameters.
Import SourceSemantics.
Import Qfa Qhi QzB QaV QaY QXw QAJ QdT Qes QJ QCG Qnw QA1 Qbsq QbOs Qmt Qct Q74 Qbsd Qbse Qbgz Q9a QbjE Qas QJn QZ QT QCd QU QDD Qaa Qap QaG QQ QvD QN Qa2 Qge Qab.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qbsq Qbse Q9a QbjE Qas QZ QCd QU QDD QzB Qmt Qap QQ QAJ QN Qge Q74 Qbst Qa2.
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
Import QJn QZ QT QU Qaa Qap QaG QQ QvD QN Qa2 Qge Qa7.
Import asm.
Import alignment.
Import Q2X Q3z.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition Yif2(s:S)parent prev:=Ya9 s parent prev/\YmA s parent prev/\Yl s parent 216=panSem.Word(n2w 0) /\ exists hp,Yn s hp/\w2n hp<=scratchStart.
Lemma Yif3(s t:S)parent prev:YPM s t ->(forall i,List.In i[8;16;216;232] ->Yl t parent i=Yl s parent i) -> (exists hp,Yn t hp/\w2n hp<=scratchStart) ->Yif2 s parent prev ->Yif2 t parent prev.
Proof.
intros K Cells Heap((Ev&Cur& (ew&Emp) & (base&sp&cap&fp&top&B&H&C&Size&Lim&Low&Gap&T&Fp&Rest)) &Bank&Zero&_).
split;[split;[exact(YKC s t parent K Ev)|split;[|split]]|split;[|split;[rewrite Cells by(cbn;tauto);exact Zero|exact Heap]]].
- rewrite(K(strlit "cur_cont")ltac:(cbn;tauto));exact Cur.
- exists ew;exact(YfSV s t ew K Emp).
- exists base,sp,cap,fp,top;rewrite !Cells by(cbn;tauto).
rewrite(K(strlit "scratch_ptr")ltac:(cbn;tauto)),(K(strlit "frame_mem_ptr")ltac:(cbn;tauto)).
exact(conj B(conj H(conj C(conj Size(conj Lim(conj Low(conj Gap(conj T(conj Fp Rest))))))))).
- refine(YBq s t parent prev _ Bank).
intros i I;apply Cells;cbn in I|-*;tauto.
Qed.
Lemma Yif4(s t:S)ev rec r:mapped s ->YH ev ->YF s ev ->Yhs s ev ->YmA s ev rec -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->forall i,i<=280 ->i<>16 ->Yl t ev i=Yl s ev i.
Proof.
intros M Fr Ev(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&Rest) (Fit&Side)Width Run Flow i Small Other.
unfold Yjb,Ybw in Fit;rewrite Sp,Cap in Fit;cbn in Fit.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- unfold Yl;apply(Y2j s t ev base cap sp rv M Fr Ev B Sp Cap(proj1 Fit) (proj2 Fit)ltac:(pose proof(w2n_lt ev);lia)Width Run).
+unfold Ymy;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;apply(f_equal w2n)in Eq.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YSB s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq).
unfold Yl;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Yif5(s t:S)args ev rec r:mapped s ->YH ev ->Ya9 s ev rec ->YmA s ev rec ->evaluate(discard "stack_push" args,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall i,i<=280 ->i<>16 ->Yl t ev i=Yl s ev i.
Proof.
intros M Fr(Ev&Cur&Empty&Stack)Bank Run Flow;unfold discard in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
destruct(clock s=?0)eqn:Clock in Run;try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
assert(Enter:QJ.entry_call s(strlit "stack_push")args p ls sh)by(exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]).
destruct(YFr s args p ls sh(proj1 M)Enter)as(-> &Width).
rewrite fix_clock_evaluate in Run;set(en:=set_locals ls(dec_clock s))in*.
destruct(evaluate(Yh guestFn_stack_push,en))as[[res|]z]eqn:Body in Run; [destruct res|];try solve[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate].
- destruct(negb _)in Run;[injection Run as<- <-;destruct Flow as[Bad|(exn&Bad)];discriminate|injection Run as<- <-].
exact(Yif4 en z ev rec _ M Fr Ev Stack Bank Width Body Logic.I).
- injection Run as<- <-;destruct Flow as[Bad|(exn&Eq)];[discriminate|injection Eq as -> ->].
exact(Yif4 en z ev rec _ M Fr Ev Stack Bank Width Body eq_refl).
Qed.
Theorem Yif6(s t:S)p parent prev r: (p=YAM \/p=YuE) ->mapped s ->YH parent ->Yif2 s parent prev ->evaluate(p,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->forall i,i<=280 ->~List.In i[16;144;152;216] ->Yl t parent i=Yl s parent i.
Proof.
intros Q M Fr Ready Run Flow i Small Out.
assert(Shape:p=Seq Yqd(YBg p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(Yqn Yqd(YBg p)s t r ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(u&Data&Push).
pose proof Ready as((Ev&Cur& (ew&Emp) &Stack) &Bank&Zero& (hp&Hp&Hi)).
pose proof(Yiex s u parent hp ew M Ev Fr Zero Hp Hi Emp Data)as Keep.
pose proof(pre_keys Yqd s u None(proj1 M)ltac:(cbn;tauto)Data)as K.
assert(Su:Ya9 u parent prev/\YmA u parent prev).
{ split.
- split;[exact(YKC s u parent K Ev)|split;[rewrite(K(strlit "cur_cont")ltac:(cbn;tauto));exact Cur|split;[exists ew;exact(YfSV s u ew K Emp)|]]].
destruct Stack as(base&sp&cap&fp&top&Rest);exists base,sp,cap,fp,top.
rewrite !Keep by(first[lia|cbn;lia]).
rewrite(K(strlit "scratch_ptr")ltac:(cbn;tauto)),(K(strlit "frame_mem_ptr")ltac:(cbn;tauto));exact Rest.
- refine(YBq s u parent prev _ Bank).
intros j J;apply Keep;cbn in J|-*;lia. }
transitivity(Yl u parent i);[|apply Keep;[exact Small|cbn in Out|-*;tauto]].
pose proof(YI _ _ _ _ Data M)as Mu.
destruct Q as[->| ->]; [change(evaluate(discard "stack_push"[Y1K 0],u)=(r,t))in Push|change(evaluate(discard "stack_push"[Y1K 1],u)=(r,t))in Push];exact(Yif5 u t _ parent prev r Mu Fr(proj1 Su)(proj2 Su)Push Flow i Small(fun Eq=>Out(or_introl(eq_sym Eq)))).
Qed.
Lemma Yif7 {F}(s t:state 64 F)p: (forall i,List.In i[64;192] ->Yl t p i=Yl s p i) ->spendable t p=spendable s p.
Proof. intro H;unfold spendable,Ybw;rewrite !H by(cbn;tauto);reflexivity. Qed.
Theorem Yif8(s t:S)child parent prev r:mapped s ->Ya s(strlit "child")child ->YH child ->YH parent ->w2n child+280<=w2n parent ->Yif2 s parent prev ->YqF s child ->evaluate(YjW,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->spendable t parent<=spendable s parent+spendable s child/\ forall i,List.In i[24;32;40] ->Yl t parent i=Yl s parent i.
Proof.
intros M Ch Fc Fr Gap Ready Roll Run Flow;rewrite failed_message_code in Run.
destruct(Yqn YiJ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(a&Back&After).
pose proof(YI _ _ _ _ Back M)as Ma.
destruct(Yqn YVq _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b&Merge&Next).
destruct(Yqn YqQ _ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c&Refund&End).
assert(Account:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(YI _ _ _ _ Account Ma)as Mc.
pose proof(Yiew s a child parent M Ch Fc Fr ltac:(lia)Roll Back)as KeepP.
pose proof(Yiew s a child child M Ch Fc Fc ltac:(lia)Roll Back)as KeepC.
pose proof(pre_keys YiJ s a None(proj1 M)ltac:(cbn;tauto)Back)as Ka.
pose proof(pre_keys Yo9 a c None(proj1 Ma)ltac:(cbn;tauto)Account)as Kc.
pose proof(proj1(proj1 Ready))as Act.
pose proof(YKC s a parent Ka Act)as Aa.
assert(KeepA:forall i,i<=280 ->~List.In i accounting_slots ->Yl c parent i=Yl a parent i).
{ intros i Small Out;unfold Yl;apply(YNQ a c parent None(proj1 Ma)Aa Account).
intros j J;apply YfSA;[exact Fr|exact Small|cbn in J;lia|intro Eq;subst j;exact(Out J)]. }
assert(Rc:Yif2 c parent prev).
{ refine(Yif3 s c parent prev(YfSU s a c Ka Kc)_ _ Ready).
- intros i I;rewrite KeepA,KeepP by(cbn in I|-*;lia);reflexivity.
- destruct Ready as(_&_&_& (hp&Hp&Hi));exists hp;split;[|exact Hi].
unfold Yn in*;rewrite(YfST Yo9 a c None(proj1 Ma)(or_intror eq_refl)Account), (YfST YiJ s a None(proj1 M)(or_introl eq_refl)Back);exact Hp. }
pose proof(Yif6 c t YAM parent prev r(or_introl eq_refl)Mc Fr Rc End Flow)as KeepT.
assert(Na:Ya a(strlit "child")child).
{ assert(Fn:FLOOKUP(code s)(strlit "rollback_child_access")=Some([(strlit "child",One)],(Yh guestFn_rollback_child_access,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YYa s a _ _(Var Local(strlit "child"))child _ Fn Ch Back)as(ret&last&Body& ->);exact Ch. }
split.
- pose proof(Yh7K a b c parent child Ma Fr Aa Na Gap Merge Refund)as H.
rewrite(Yif7 s a parent)in H by(intros i I;apply KeepP;cbn in I;lia).
rewrite(Yif7 s a child)in H by(intros i I;apply KeepC;cbn in I;lia).
rewrite(Yif7 c t parent)by(intros i I;apply KeepT;cbn in I|-*;lia);exact H.
- intros i I;rewrite KeepT,KeepA,KeepP by(cbn in I|-*;lia);reflexivity.
Qed.
  Definition Yif9(s:S)parent P:=YjJ s parent P/\Yws s(Yh7m parent) /\ forall a,evaluate(Ydt,s)=(None,a) ->parent_fields s a parent/\exists hp,Yn a hp/\w2n hp<=scratchStart.
Lemma YifA(s c:S)child parent prev P:mapped s ->Ya s(strlit "child")child ->YH parent ->w2n child+280<=w2n parent ->Yif2 s parent prev ->Yif9 s parent P ->evaluate(Ydt,s)=(None,c) ->mapped c/\Yif2 c parent prev/\spendable c parent<=spendable s parent+spendable s child/\ forall i,List.In i[24;32;40] ->Yl c parent i=Yl s parent i.
Proof.
intros M Ch Fr Gap Ready(Log&Union&Fields)Run.
destruct(Fields c Run)as(Keep&Heap).
pose proof Ready as((Act&_) &_&_& (hp&Hp&Hi)).
split;[exact(YI _ _ _ _ Run M)|split;[|split]].
- refine(Yif3 s c parent prev(pre_keys Ydt s c None(proj1 M)ltac:(cbn;tauto)Run)_ Heap Ready).
intros i I;apply Keep;unfold YB3;cbn in I|-*;tauto.
- exact(Yiev s c parent child hp P M Fr Gap Act Ch Hp Hi Log Union Run).
- intros i I;apply Keep;unfold YB3;cbn in I|-*;tauto.
Qed.
Theorem YifB(s t:S)child parent prev P r:mapped s ->Ya s(strlit "child")child ->YH parent ->w2n child+280<=w2n parent ->Yif2 s parent prev ->Yif9 s parent P ->evaluate(YlG,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->spendable t parent<=spendable s parent+spendable s child/\ forall i,List.In i[24;32;40] ->Yl t parent i=Yl s parent i.
Proof.
intros M Ch Fr Gap Ready Site Run Flow;unfold YlG in Run.
destruct(Yqn Ydt YuE _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(c&Merge&Tail).
destruct(YifA s c child parent prev P M Ch Fr Gap Ready Site Merge)as(Mc&Rc&Pay&Buf).
pose proof(Yif6 c t YuE parent prev r(or_intror eq_refl)Mc Fr Rc Tail Flow)as Keep.
split.
- rewrite(Yif7 c t parent)by(intros i I;apply Keep;cbn in I|-*;lia);exact Pay.
- intros i I;rewrite Keep by(cbn in I|-*;lia);exact(Buf i I).
Qed.
End QcZX.
Module QcZY.
Import QE1 Q8e QRk Q3y QbRq Qa2 Qk2 Qdx QG QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import QT QN Qap QaH FrameIterationWork QJ Qab.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import Qvj.
Import QRp.
Import QP2 QUo QF4 QtL QAJ Qk2 Qlc QT QN QaQ Qap.
Import QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal.
Import Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import finite_map alist.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qef.
Import Classical.
Import Qkm.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import QiN QTA QaT QjJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO ProtectedGlobal.
Import QaQ QRk QhD QbRy.
Import QPP QQh Qow Quj QbX QCu.
Import QtL Qkz QVW QF7 Qadj QeG QaX Qqb QaMp QAJ Qa2 QCJ Qcs QzL.
Import FrameIterationWork Qa3 Qbp QaP.
Import QgQ Qat Qee QbF Qbu QG.
Import BBCopy QaH.
Import Qas QT Qap QJ Qab QN.
Import Base.
Import panSem.
Import Ast HostMemory.
Import option.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import Qat QbF.
Import Qas QG QaH.
Import FrameIterationWork.
Import Qa3 Qkh Qab QfW Qfp Ql5 Qbp QaP Qee Qjv.
Import BBCopy.
Import QgZ.
Import BBPc QXY.
Import Qwa QT Qap QJ QN Qa2.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import Qwa QT Qap QN Qa2.
Import SourceSemantics Parameters.
Import QT QJ Qab QN.
Import words alignment.
Import QG QT QN QJ Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qap QfF.
Import FrameIterationWork Qgk Qab.
Import QaT.
Import alignment.
Import QUk QgM.
Import lemmas.
Import asm.
Import QbX QaM Qab Qr7 Qbe.
Import QaT Qhl Qa9 Qap Qef.
Import Qby.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import Parameters.
Import Qbp QaX Qcs Qef.
Import SourceSemantics.
Import Q7l.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Local Abbreviation root:=QG.entry_call.
    End QcZY.
Module QAv.
Import QaQ Qag.
Import QP2 Qtl SiteTracker QF4 Qe0 QtL QjO Que.
Import QUo.
Import QA1 QbOs Qct Qbgz QoL Qbsq Qbse Q9a QbjE QCd QDD QzB QAJ Q74 Qbst QbcV QXI Qa7 Q2X QE1 Q8e Qmt QRk QCn Q3y QbRq Qa2.
Import QfY Qsm FrameIterationWork Qa3 Qbp QaP QiV QoX.
Import QgQ QaG Qat Qae Qee QbF Qbu QG Qge.
Import BBCopy QaH.
Import Qas QT QU Qap QQ QJ Qab QN QZ.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qat QbF QhV.
Import Qas.
Import Qa3 Qiq QmW Qkh QfW Qfp Qct Ql5 QfY QoP Qbp QaP Qee Qjv.
Import BBCopy.
Import QgZ.
Import BBPc Q5Q QUa QXY.
Import Qbsq Qwa Qa2 Qge Que QXI QjO QG QT QN QJ QQ QU Qow QOD QZ QaQ Qha Qef QhA Qkb QzZ QaH Qap QfF.
Import QaG FrameIterationWork Qgk.
Import QaT QUk QgM QbX Qav QaM Qab Qae Qr7 Qbe.
Import QaT Qhl Qa9 Qef.
Import QcZW Qby Qae Qbsv.
Import Qbsg QZ Que Qag QU QXI Qcu QtL QzB Qap QaG QL2 QQ Qab QN QcL.
Import SourceAllocation.
Import Qbsg Qbh0 Q9a QbjE Qas QZ Qcs QQ QbS4 QPW Qab Qa2 Qge Q9o Qmt QzB QAJ Qap QtL QU QoL Qct QaQ QXI QbcV Qbsu Qbsh QcX0 Qbh1 QjO QcQv QbF Qup QcQM Q5F QcQk Q9b Q7X QcQN QhV QaT.
Import Qcf QN QT QJ Qav Ql1 SiteTracker QaG.
Import QTR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QaG QJ QN QT Qap Qcf QQ ProtectedGlobal Qag QcK Qk2 Qcu SiteTracker QZ.
Import panSem.
Import Qk2 Qdx QG QpI.
Import QSu QRp QyS QaG QU QN QT QQ QZ ProtectedGlobal Qas Qcf Qae Qab Qap.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM Qav Qag Qca QcK Q2V QJ.
Import SiteTracker QtL QjO QDq.
Import lemmas.
Import QT QN QU Qap QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal Qae.
Import QZ.
Import Qcf QcS RunInvCont.
Import SiteEm QiZ Qav PlacedSites Qs9 HandlerFam3 Qvw Qag CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import alist.
Import QG QT QN QQ QZ Qgk QaG QaH QJ Qa3 QaP Qab QU.
Import Qap FrameIterationWork.
Import QeG Qag Qcs Qjc QcG Qby Qae Q2V QRp Qcf QcK.
Import extra.
Import Qvj.
Import QRp.
Import QP2 QUo SiteTracker QF4 Qe0 QtL QjO QAJ Qmt QCd QDD QZ Que Qap QaG QQ Qct Qae QN QT QJ QU Qab Qag.
Import Qtl Qk2 Qlc Qav.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qcf QaQ Qap.
Import QZ QaG QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ Qag ProtectedGlobal Qae.
Import Qvw PlacedSites.
Import QcS Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef Ql1 QgV Qow QiB QJZ QLT QLE QbX QcL QtK Qcu QEM Qx4 QEg QIQ.
Import QBf QKT Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import Qca QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import Qf9 QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef Qav.
Import Classical.
Import Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows Qca QnC Qas Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QCJ QRY QSu QcK Qdx Qby Qcf.
Import QbM Qum QCd QcL QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2 Qf9.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 QzB Que SiteTracker QbRO QAJ ProtectedGlobal.
Import QaQ Qtl Qmt QCn QRk QhD Qct Qav.
Import Qef.
Import Q7l Qae QcS QbRy Qbp QaP Qag Qcu QaH Qbu Qa2 QaG QU QPP QQh Qow Quj QbX Qap QCu QQ.
Import QtL Qkz QVW QjO QF7 Qadj.
Import FrameIterationWork Qa3 QZ Qab Qcs QeG QJ QN QG QT.
Import QaX.
Import ffi.
Import QT QN Qqb QaMp QAJ QQ Qap Qa2 QZ QCd QjO Qca QCJ Qcs QzL QcS QJ QbLt Ql1 Q2X QcZX QcZY.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
  Lemma YifC {F}(s:state 64 F)(P Q:word 64->Prop): (forall a,Q a ->P a) ->Yws s P ->Yws s Q.
Proof.
intros Sub Sites en dst src R D Src;destruct(Sites en dst src R D Src)as[Z|[Upd|[(c&Fc&Sm&Low)|(ok&on&oo&oc&sz&st&Rd&Hi)]]].
- left;exact Z.
- right;left;intros u key val Ru T K V;destruct(Upd u key val Ru T K V)as[(ks&stride&nodes&rt&live&tag&A1&A2&A3&A4&A5&A6&A7&A8)|Free].
+left;exists ks,stride,nodes,rt,live,tag.
refine(conj A1(conj A2(conj A3(conj A4(conj A5(conj A6(conj A7 _))))))).
intros leaf Lf Pth;destruct(A8 leaf Lf Pth)as(NZ&Same&Acc).
exact(conj NZ(conj Same(fun a A=>Acc a(Sub a A)))).
+right;intros z rv Run;destruct(Free z rv Run)as(W&Dis&Wr);exists W;split;[intros a A B;exact(Dis a(Sub a A)B)|exact Wr].
- right;right;left;exists c;split;[exact Fc|split;[exact Sm|intros a A;exact(Low a(Sub a A))]].
- right;right;right;exists ok,on,oo,oc,sz,st;split;[exact Rd|intros a A;exact(Hi a(Sub a A))].
Qed.
  Definition YifD(p:prog 64):bool:=match p with|Call _ f _=>Ydz[strlit "incorporate_child_on_success";strlit "create_finish"]f|DecCall _ _ f _ _=>Ydz[strlit "incorporate_child_on_success";strlit "create_finish"]f|_=>false end.
Definition return_mark(p:prog 64):bool:=existsb YifD(subs p).
Definition YifE:=Eval vm_compute in grow_preparation 24(source_callees(Yh guestFn_finish_child)).
Example finish_lexical_scope:forallb(YaD return_mark(Ydz YifE))(functions guestAst)=true/\ forallb(YaD(fun _=>false)(Ydz YifE))(functions guestAst)=true/\ excludes_site(fun _=>false)(Ydz YifE)(Yh guestFn_finish_child)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YifF {F}(en u:state 64 F)q:code en=Yi ->reached Qcs.finish_body en q u ->return_mark q=true ->lreach(Yh guestFn_finish_child)en q u.
Proof. destruct finish_lexical_scope as(M&C&B);exact(YMt _ _ _ _ _ _ M C B). Qed.
Example YifG:return_mark Ydt=true/\return_mark YeJ=true/\ return_mark YcH=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma merge_entry {F}(s t:state 64 F):evaluate(Ydt,s)=(None,t) ->exists args body ls rt,QJ.entry_call s(strlit "incorporate_child_on_success")args body ls rt.
Proof.
intro Run;unfold Ydt in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p[ls sh]]|]eqn:L in Run;[|discriminate Run].
destruct(clock s=?0)eqn:Clock in Run;[discriminate Run|].
exists[Var Local(strlit "child")],p,ls,sh,vs;split;[exact A|split;[exact L|now apply N.eqb_neq]].
Qed.
Section Dispatch.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(parent prev:word 64) (Gap:w2n prev+104<=w2n parent) (Good:S->Prop).
Context(KeepGood:forall s t, (forall i,List.In i[32;64;192] ->Yl t parent i=Yl s parent i) ->Good s ->Good t).
Local Lemma good_frame(s t:S):Yj t=Yj s ->Good s ->Good t.
Proof. intros Eq;apply KeepGood;intros;unfold Yl;now rewrite(f_equal(@memory _ _)Eq:memory t=memory s). Qed.
Lemma YifH(s t:S)child empty o:Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl s child 160=panSem.Word(n2w 0) -> (forall u,eval(set_var(strlit "empty")(ValWord empty)s)(Cmp NotEqual(YlN 160)(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->evaluate(YxR,(set_var(strlit "empty")(ValWord empty)s))=(o,u) ->Good u) ->evaluate(Yj4,s)=(o,t) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good t.
Proof.
intros Kind Child Empty Flag Arm Body GoodFlow.
set(x:=set_var(strlit "empty")(ValWord empty)s).
assert(G:eval s YWV=Some(ValWord(n2w 1)))by(unfold YWV;cbn[eval];rewrite Kind;reflexivity).
let other:=eval cbv delta[Yj4 YeJ]iota beta zeta in(match Yj4 with If _ _ b=>b|_=>panLang.Skip end)in change(evaluate(If YWV YbOP other,s)=(o,t))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite G in Body.
change(evaluate(YbOP,s)=(o,t))in Body;rewrite(proj1 create_choice_shape)in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
change(eval s(Var Global(strlit "evm_empty")))with(FLOOKUP(globals s)(strlit "evm_empty"))in Body;rewrite Empty in Body.
assert(Sh:bool_decide(One=shape_of(ValWord empty))=true)by(apply bool_decide_spec;reflexivity);rewrite Sh in Body.
change(set_locals(locals s|+ (strlit "empty",ValWord empty))s)with x in Body.
destruct(evaluate(YbOQ,x))as[r v]eqn:Choice;injection Body as<- <-.
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Child).
set(test:=Cmp NotEqual(YlN 160)(panLang.Const(n2w 0)):exp 64).
rewrite(proj2 create_choice_shape),evaluate_eqn in Choice;cbn[evaluate_body]in Choice;fold test in Choice.
assert(Read:exists err,eval x(YlN 160)=Some(ValWord err)).
{ unfold test in Choice;cbn[eval]in Choice;destruct(eval x(YlN 160))as[[[w]| | ]|]eqn:R;try(eexists;reflexivity);injection Choice as<- <-;destruct GoodFlow as[Bad|[val Bad]];discriminate Bad. }
destruct Read as(err&E).
pose proof(YlY _ _ _ _(QU.Ybj x _ _(n2w 160)Cx)E)as Cell.
change(Yl s child 160=panSem.Word err)in Cell.
rewrite Flag in Cell;injection Cell as<-.
assert(T:eval x test=Some(ValWord(n2w 0)))by(unfold test;cbn[eval];rewrite E;reflexivity).
rewrite T in Choice;change(evaluate(YxR,x)=(r,v))in Choice.
assert(Ex:Ya x(strlit "empty")empty)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
eapply good_frame with(s:=v);[reflexivity|exact(Arm v T Choice)].
Qed.
Theorem YifI(s t:S)child empty r:mapped s ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl s child 160=panSem.Word(n2w 0) ->YH parent ->YF s parent -> (forall u o,eval(set_var(strlit "empty")(ValWord empty)s)(Cmp NotEqual(YlN 160)(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->evaluate(YxR,(set_var(strlit "empty")(ValWord empty)s))=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u) -> ((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->evaluate(YeJ,s)=(Some r,t) ->Good t.
Proof.
intros M K Ch Empty Flag Fr Act Arms Flow Run.
assert(Keep:forall u o,evaluate(Yj4,s)=(o,u) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->Good u).
{ intros u o B F;exact(YifH s u child empty o K Ch Empty Flag(fun z T R=>Arms z o T R F)B F). }
change(evaluate(Seq Yj4 Yj3,s)=(Some r,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yj4,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiM Yj4 eq_refl _ _ _ Prefix).
+exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YI _ _ _ _ Prefix M)as Mu.
assert(Ev:YF u parent).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(Yj4,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(Yh7Q parent prev Gap Good KeepGood u t _ Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.
End Dispatch.
Lemma YifJ {F} p0(start u:state 64 F)empty:reached p0 start YeJ u ->Ya u(strlit "kind")(n2w 2) ->FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty) ->eval(set_var(strlit "empty")(ValWord empty)u)(Cmp NotEqual(YlN 160)(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->reached p0 start Ydt(set_var(strlit "empty")(ValWord empty)u).
Proof.
intros At K E T.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval u YWV=Some(ValWord(n2w 1)))by(unfold YWV;cbn[eval];rewrite K;reflexivity).
pose proof(reached_child _ _ _ _ _ _ A0(branch_run YWV _ _ u _ G))as A1.
change(reached p0 start YbOP u)in A1;rewrite(proj1 create_choice_shape)in A1.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run _ _(Var Global(strlit "evm_empty"))_ u(ValWord empty)E eq_refl))as A2.
rewrite(proj2 create_choice_shape)in A2.
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ T))as A3.
change(reached p0 start YxR(set_var(strlit "empty")(ValWord empty)u))in A3.
rewrite create_success_structure in A3;exact(reached_child _ _ _ _ _ _ A3(seq_left_run _ _ _)).
Qed.
  Lemma YifK(s t:St)child parent prev hp P r:mapped s ->Ya s(strlit "child")child ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Ya9 s parent prev ->YmA s parent prev ->Yn s hp ->w2n hp<=scratchStart ->YjJ s parent P ->Yws s(Yh7m parent) -> (forall a,evaluate(Ydt,s)=(None,a) ->parent_fields s a parent) ->evaluate(YxR,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->spendable t parent<=spendable s parent+spendable s child.
Proof.
intros M Ch Fr Gap Low Room Stack Bank Hp Hi Log Union Fields Run Flow;rewrite create_success_structure in Run.
destruct(Yqn Ydt YJJ _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 M)Run Flow)as(c&Merge&Tail).
pose proof(Fields c Merge)as Keep;pose proof(YI _ _ _ _ Merge M)as Mc.
pose proof(pre_keys Ydt s c None(proj1 M)ltac:(cbn;tauto)Merge)as K.
pose proof(Yiev s c parent child hp P M Fr Gap(proj1 Stack)Ch Hp Hi Log Union Merge)as Pay.
destruct Stack as(Act&Cur& (ew&Emp) & (base&sp&cap&fp&top&Rest)).
assert(Stc:Ya9 c parent prev).
{ split;[exact(YKC s c parent K Act)|split;[rewrite(K(strlit "cur_cont")ltac:(cbn;tauto));exact Cur|split;[exists ew;exact(YfSV s c ew K Emp)|]]].
exists base,sp,cap,fp,top;rewrite !Keep by(unfold YB3;cbn;tauto).
rewrite(K(strlit "scratch_ptr")ltac:(cbn;tauto)),(K(strlit "frame_mem_ptr")ltac:(cbn;tauto));exact Rest. }
assert(Bc:YmA c parent prev).
{ refine(YBq s c parent prev _ Bank);intros i I;apply Keep;unfold YB3;cbn in I|-*;tauto. }
pose proof(creation_result_slots c t parent prev r Mc Fr Stc Low Room Bc Tail Flow)as Slots.
rewrite(Yif7 c t parent)by(intros i I;apply Slots;cbn in I|-*;tauto);exact Pay.
Qed.
Lemma scratch_order_up a b gs:a<=b ->YeK a gs ->YeK b gs.
Proof. intros Le(fp&sp&F&T&A&B);exists fp,sp;split;[exact F|split;[exact T|lia]]. Qed.
End QAv.
Module QHs.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QPQ Qbh1 Qbsh Qbsg Qbsq Q9a QbjE QKh QhD QZ Que QT Qtd QCd Qag QcS QU QTf QNF QIv QbAp Q6u QE1 Q8e Qvr QDD QjO Qcu Qcs QtL QzL QzB Qmt Qc8 Qaa Qap Qam QbJ QaG Qtb QaQ QbRr QAa Qbp QQ QbF QbS4 QPW Qes QAv QcZX Qia QkE QRk QCn QwM Qac QbAj Qtl Qbr Q8g Qct QbAZ QJ Qab QcQv Qbv Q3y QCG Q4H Qny QyS QN QDa QbAq Qjc SiteTracker QG Qa2 Qge Qmc QPS QbcV Qae Qbb Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation root:=QG.entry_call.
Lemma packet_deletion_origin {F}(start:state 64 F)parent hp:mapped start ->YH parent ->YF start parent ->Yn start hp ->w2n hp<=w2n Yy -> (forall entry,reached Ydt start(Seq YoK Yu2)entry ->forall a,YC9 parent a ->memory entry a=memory start a) ->let dst:=load_table(memory start)parent 136 in YjJ start parent(Yzu start dst parent) ->forall keys nodes ord cap size stride,YnX start dst keys nodes ord cap size stride ->YsR dst keys nodes ord parent stride cap ->forall caller,reached Ydt start Yf8S caller ->memory caller(parent+n2w 136)%w=memory start(parent+n2w 136)%w/\ (forall a,YTO start dst a ->memory caller a=memory start a).
Proof.
intros M Fr Ev Hp Lim Pre dst Own keys nodes ord cap size stride R Order caller Call.
set(P:=Yzu start dst parent).
destruct(Yf8a start caller(proj1 M)Call)as(entry&mid&At&Loop&Store).
pose proof(Pre entry At)as Before.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as AL.
pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Loop))as AT.
pose proof Fr as(Parent&Roof&_);change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n parent)in Parent.
assert(Off:forall i,i<=232 ->w2n(parent+n2w i)%w=w2n parent+i).
{ intros i B;apply Yq;change(dimword 64)with 18446744073709551616;lia. }
pose proof(Y9S start parent hp dst keys nodes ord cap size stride Hp R Order)as Band.
change(w2n Yy)with scratchStart in Lim.
pose proof Order as(_&_&_&_&Top).
assert(Low:forall a,YTO start dst a ->w2n a<w2n parent).
{ intros a B;destruct(Band a B)as[H|H];lia. }
assert(Owned:YjJ entry parent P)by exact(Yf7F start entry parent P Fr Before Own).
assert(Bp:forall a,P a ->w2n a+8<=w2n hp \/scratchStart<=w2n a).
{ intros a[->|[->|B]];[right;rewrite Off by lia;lia|right;rewrite Off by lia;lia|].
destruct(Band a B)as[H|H];[left;exact H|right;exact(proj1 H)]. }
destruct(Yf8c start entry mid parent hp P M Fr Ev Hp ltac:(change(w2n hp<=w2n Yy);exact Lim)Bp ltac:(left;reflexivity)AL Owned Loop)as(_&Keep).
assert(Out:forall a,P a ->YC9 parent a).
{ intros a A i I E;cbn in I;assert(Ei:w2n a=w2n parent+i)by(rewrite E,Off by(intuition lia);reflexivity).
destruct A as[->|[->|B]];[rewrite Off in Ei by lia;intuition lia|rewrite Off in Ei by lia;intuition lia|].
pose proof(Low a B);lia. }
destruct deletion_checks as(_&_&_&_&Check&_).
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _(proj1 M)Check AT))Ev)as Emid.
pose proof(YaL1 _ _ _ _ _ _(YdQ mid _ parent 96 Emid)Store)as Cell.
assert(All:forall a,P a ->memory caller a=memory start a).
{ intros a A;rewrite Cell,Keep,Before;try reflexivity;try exact A;try exact(Out a A).
destruct A as[->|[->|B]].
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
- pose proof(Low a B);intro E;rewrite E,Off in H by lia;lia. }
split;[apply All;right;left;reflexivity|].
intros a A;apply All;now right;right.
Qed.
  Theorem packet_union_paid {F}(u:state 64 F)child parent:mapped u ->YH parent ->w2n child+280<=w2n parent ->YF u parent ->Ya u(strlit "child")child ->owned_packet u parent ->Yws u(Yh7m parent).
Proof.
intros Mu Fr Above Act Ch Own0.
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
pose proof Own0 as(tab&kk&nn&oo&cc&sz&st&Htab&R0&_).
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold Yl in Htab;now rewrite Htab).
destruct(ready_heap u tab kk nn oo cc sz st R0)as(hp&Ptr&Limit).
destruct(Yf8f u u parent Own0 eq_refl eq_refl(fun _ A=>A))as(Own&keys&nodes&ord&cap&size&stride&R&Order).
intros en dst src At D S;right;left.
destruct(Yf8V u en parent dst(proj1 Mu)Act At D)as(caller&Call&Mem2&Dom2& ->).
destruct(packet_deletion_origin u parent hp Mu Fr Act Ptr Limit(YfR4 u parent child Mu Act Ch Above Fr)Own keys nodes ord cap size stride R Order caller Call)as(Field&Keep).
assert(E:load_table(memory caller)parent 136=tab)by(rewrite<-Etab;unfold load_table;now rewrite Field).
rewrite E in D|- *;rewrite Etab in R,Order,Keep.
destruct(Yf7A u en _ hp Mu Ptr Limit At(proj1(proj2(proj2 collection_observers))))as(stop&Ptr' &Lo&Hi).
assert(Re:YnX en tab keys nodes ord cap size stride).
{ refine(YWM u en tab keys nodes ord cap size stride R(YbH _ _ _ _ At)_ _).
- intros low(h&H&B&_);unfold Yn in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
apply(Yf7m en tab _(fun a=>False \/w2n parent<=w2n a)).
- intros a A;right;destruct A as[->|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- refine(Yf7q en tab keys nodes ord cap size stride parent(fun _=>False)(path_mapped _ _ _ _ Mu At)D Re Order _ _).
+intros a[].
+intros x key val _ _ _ _ a[].
Qed.
Theorem YifL input ctxt s0 k lower(en z:St)rv child rec parent prev tail:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yf7 start lower ->lower<=clock z ->reached root start Qcs.finish_body en ->YGz en child rec parent prev -> (forall sn mid,lreach(Yh guestFn_finish_child)en YcH sn ->Yj sn=Yj en ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl en parent 16/\Yl mid parent 232=Yl en parent 232/\Yl mid parent 8=Yl en parent 8) -> (forall x,lreach(Yh guestFn_finish_child)en Ydt x -> (exists args body ls rt,QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt) ->YF x parent ->Ya x(strlit "child")child ->owned_packet x parent) ->Yl en rec 8=panSem.Word prev ->scratchStart<=w2n rec ->w2n rec+104<=w2n child ->YeK(w2n(rec+n2w 8)%w)(globals en) ->YaC en child rec tail ->Ykn child rec tail ->evaluate(Qcs.finish_body,en)=(Some(panSem.Return rv),z) ->spendable z parent<=spendable en parent+spendable en child.
Proof.
intros D start Layout Low Reach EF Cr8 Union P8 Rlo Rch Ord Chain Geo Run.
destruct EF as(rd&cp&hp&ew&base&sp&cap&fp&H0&M&Ev&Cur&Mr&_&Fc&Fr&Gapc&Gap&Lowp&Placed&_&_&_&Hp&Hi&Emp&B8&B16&B232&Room1&Room2&_&Apart&_&Susp& (fp' &Fp' &Blo&Blen&Bend) &Fm&Fpl&_&_&Merge&_&_&MergeV&Roll&RollC&Logs).
pose proof Fr as(FrL&Roof&_);change(w2n parent+280<=2965299200)in Roof.
pose proof Fc as(FcL&RoofC&_);change(w2n child+280<=2965299200)in RoofC.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Ahead:w2n child+280<=w2n parent)by lia.
assert(Flow:(exists v,panSem.Return rv=panSem.Return v) \/exists exn,panSem.Return rv=Exception(strlit "EvmErr")exn)by(left;exists rv;reflexivity).
assert(Bank:YmA en parent prev).
{ split.
- unfold Yjb,Ybw;rewrite B16,B232;exact(conj Room1 Room2).
- intros b c Hb Hc;rewrite B8 in Hb;injection Hb as<-;rewrite B232 in Hc;injection Hc as<-;exact Apart. }
assert(P216:Yl en parent 216=panSem.Word(n2w 0))by exact(proj1 Susp).
destruct(Yl en rec 16)as[kind]eqn:P16;destruct(Yl en rec 40)as[msg]eqn:P40.
assert(Link:Yju en rec parent prev kind msg)by exact(conj Mr(conj P8(conj P16 P40))).
assert(LogOf:forall x a,lreach(Yh guestFn_finish_child)en Ydt x ->evaluate(Ydt,x)=(None,a) ->YjJ x parent(YBd parent prev)).
{ intros x a L E;destruct(merge_entry x a E)as(args&body&ls&rt&Enter).
exact(proj1(Logs x args body ls rt L Enter)). }
destruct(classic(kind=n2w 2))as[->|NC].
2:{
destruct(Yg8z en z child rec parent prev kind msg(panSem.Return rv)ltac:(discriminate)Cur Ev Link NC Run)as(u&last&At&Eu&Cu&Chu&Ku&_&Frame&Dispatch&End&Code&Dom&_&_&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
pose proof(f_equal(@memory _ _)Frame)as Mem;change(memory u=memory en)in Mem.
pose proof(f_equal(@globals _ _)Frame)as Gl;change(globals u=globals(YfY en parent prev))in Gl.
assert(Ready:Yif2 u parent prev).
{ split;[split;[exact Eu|split;[exact Cu|split]]|split;[|split]].
- exists ew;exact(YiJo en u parent prev ew Frame Emp).
- change(Yhs(Yj u)parent);rewrite Frame.
destruct Placed as(b1&s1&c1&f1&t1&Rest);exists b1,s1,c1,f1,t1;exact Rest.
- refine(YBq en u parent prev _ Bank);intros i _;unfold Yl;rewrite Mem;reflexivity.
- unfold Yl;rewrite Mem;exact P216.
- exists hp;split;[unfold Yn;rewrite Gl;exact Hp|exact Hi]. }
assert(Rollu:YqF u child)by exact(Yfso en u child Mem(f_equal(@memaddrs _ _)Frame)(f_equal(@be _ _)Frame)Roll).
assert(Lu:lreach(Yh guestFn_finish_child)en YeJ u)by exact(YifF en u _(proj1 M)At(proj1(proj2 YifG))).
assert(Pu:forall p,spendable u p=spendable en p)by(intro p;unfold spendable,Ybw,Yl;rewrite Mem;reflexivity).
set(Credit:=fun y:St=>spendable y parent<=spendable en parent+spendable en child).
change(Credit(Yj z));rewrite<-End;change(Credit last).
refine(Yh7S parent prev Gap Credit _ Qcs.finish_body en u last kind _ Mu Ku NC At Fr Eu ltac:(lia)_ Flow Dispatch).
{ intros x y Same;unfold Credit,spendable,Ybw;rewrite !Same by(cbn;tauto);auto. }
intros p v o Which J Arm Ok.
assert(Both:spendable v parent<=spendable u parent+spendable u child/\ forall i,List.In i[24;32;40] ->Yl v parent i=Yl u parent i).
{ destruct Which as[->| ->].
- exact(Yif8 u v child parent prev o Mu Chu Fc Fr Ahead Ready Rollu Arm Ok).
- assert(Ju:reached Qcs.finish_body en Ydt u)by exact(reached_child _ _ _ _ _ _ J(seq_left_run _ _ _)).
pose proof(YifF en u _(proj1 M)Ju(proj1 YifG))as Lx.
destruct(Yqn Ydt YuE _ _ _ ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Mc&_).
refine(YifB u v child parent prev(YBd parent prev)o Mu Chu Fr Ahead Ready _ Arm Ok).
split;[exact(LogOf u c Lx Mc)|split;[exact(packet_union_paid u child parent Mu Fr Ahead Eu Chu(Union u Lx(merge_entry u c Mc)Eu Chu))|intros a Ra;exact(Merge u a Lu Mem Ra)]]. }
destruct Both as(Pay&Buf);split;[unfold Credit;rewrite !Pu in Pay;exact Pay|].
intros ->.
assert(Words:forall key,(key=strlit "out_start" \/key=strlit "out_size") ->FLOOKUP(locals v)key=FLOOKUP(locals u)key).
{ intros key Keys;refine(Yl4 key p _ u v None Arm Logic.I);destruct Keys as[->| ->],Which as[->| ->];vm_compute;reflexivity. }
assert(Mv:mapped v)by exact(YI _ _ _ _ Arm Mu).
assert(Av:YF v parent).
{ unfold YF;rewrite(Yao _ _(proj1 active_writer_table)(p,u)(proj1 Mu)ltac:(destruct Which as[->| ->];vm_compute;reflexivity)_ _ Arm);exact Eu. }
rewrite Fm in Fp';injection Fp' as<-.
assert(Cells:forall i,List.In i[24;32;40] ->memory v(parent+n2w i)%w=memory en(parent+n2w i)%w)by(intros i I;pose proof(Buf i I)as Q;unfold Yl in Q;rewrite Mem in Q;exact Q).
refine(YfSj v parent prev(load_table(memory en)rec 80)(load_table(memory en)rec 72)Mv Fr Av _ _ _ _).
- unfold Q4H.buffer_below_rec,load_table;rewrite !Cells by(cbn;tauto).
exact(conj Blo(conj Blen(N.le_trans _ _ _ Bend Fpl))).
- unfold Ya;rewrite Words by auto;exact Size.
- unfold Ya;rewrite Words by auto;exact Off.
- destruct Susp as(_&_& [Z|Fit]);[left;exact Z|right;right].
unfold load_table in Fit|-*;rewrite Cells by(cbn;tauto);exact Fit. }
destruct(creation_cut en z child rec parent prev msg _(proj1 M)Flow Cur Ev Link Run)as(sn&mid&Path&Eq&K&Ch&Msg&Body&Resume).
assert(Nm:FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals en)(strlit "ev"))by(unfold Ya in Ch;rewrite Ch,Ev;reflexivity).
pose proof(YifF en sn _(proj1 M)Path(proj2(proj2 YifG)))as Lsn.
pose proof(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Path Run Body))as Time.
pose proof(f_equal(@memory _ _)Eq)as MemS;change(memory sn=memory en)in MemS.
pose proof(f_equal(@globals _ _)Eq)as GlS;change(globals sn=globals en)in GlS.
assert(OrdR:w2n(rec+n2w 8)%w=w2n rec+8)by(rewrite Yq by lia;reflexivity).
assert(Keep:forall a,w2n rec+8<=w2n a ->(w2n a<w2n child \/w2n child+280<=w2n a) ->memory mid a=memory en a).
{ intros a Up Out;rewrite<-MemS.
exact(proj1(proj2(YgNf input ctxt s0 k lower en sn mid child rec D Layout Reach Ev Cur Rlo Fc Path Eq Ch K Body Time))a ltac:(lia)Out). }
assert(KeepP:forall i,i<=280 ->Yl mid parent i=Yl en parent i).
{ intros i I;unfold Yl;apply Keep;rewrite Yq by lia;lia. }
assert(Paid:spendable mid child<=spendable en child).
{ replace(spendable en child)with(spendable sn child)by(unfold spendable,Ybw,Yl;rewrite MemS;reflexivity).
exact(proj2(proj2(YgNf input ctxt s0 k lower en sn mid child rec D Layout Reach Ev Cur Rlo Fc Path Eq Ch K Body Time))). }
assert(PaidP:spendable mid parent=spendable en parent)by(apply Yif7;intros i I;apply KeepP;cbn in I;lia).
destruct(Cr8 sn mid Lsn Eq Nm Body)as(PlM&_& (hm&Hm&Him) &_).
pose proof(RollC sn mid Lsn Eq Body)as RollM.
assert(Slot:Yl mid rec 8=panSem.Word prev)by(rewrite<-P8;unfold Yl;apply Keep;rewrite OrdR;lia).
destruct(Resume Slot)as(u&last&At&Eu&Cu&Chu&Ku&_&Frame&Dispatch&End&_).
pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof(path_mapped _ _ _ _ M Path)as Msn.
pose proof(f_equal(@memory _ _)Frame)as Mem;change(memory u=memory mid)in Mem.
pose proof(f_equal(@globals _ _)Frame)as Gl;change(globals u=globals(YfY mid parent prev))in Gl.
assert(EmpM:FLOOKUP(globals mid)(strlit "evm_empty")=Some(ValWord ew)).
{ etransitivity;[exact(Yao _ _ empty_key_call_graph(YcH,sn)(proj1 Msn)ltac:(vm_compute;reflexivity)_ _ Body)|cbn[snd];rewrite GlS;exact Emp]. }
pose proof(YiJo mid u parent prev ew Frame EmpM)as Emu.
assert(Stacku:Ya9 u parent prev).
{ split;[exact Eu|split;[exact Cu|split;[exists ew;exact Emu|]]].
change(Yhs(Yj u)parent);rewrite Frame.
destruct PlM as(b1&s1&c1&f1&t1&Rest);exists b1,s1,c1,f1,t1;exact Rest. }
assert(Banku:YmA u parent prev).
{ refine(YBq en u parent prev _ Bank);intros i I;unfold Yl;rewrite Mem;apply KeepP;cbn in I;lia. }
assert(Hu:Yn u hm)by(unfold Yn;rewrite Gl;exact Hm).
assert(Lu:lreach(Yh guestFn_finish_child)en YeJ u)by exact(YifF en u _(proj1 M)At(proj1(proj2 YifG))).
set(Credit:=fun y:St=>spendable y parent<=spendable mid parent+spendable mid child).
assert(KeepCredit:forall x y:St,(forall i,List.In i[32;64;192] ->Yl y parent i=Yl x parent i) ->Credit x ->Credit y)by(intros x y Same;unfold Credit,spendable,Ybw;rewrite !Same by(cbn;tauto);auto).
enough(Fin:Credit last).
{ change(spendable(Yj z)parent<=spendable en parent+spendable en child);rewrite<-End.
change(spendable last parent<=spendable en parent+spendable en child);unfold Credit in Fin;lia. }
assert(Pu:forall x:St,Yj x=Yj u ->forall p,spendable x p=spendable mid p).
{ intros x Sx p;pose proof(f_equal(@memory _ _)Sx)as Mx;change(memory x=memory u)in Mx.
unfold spendable,Ybw,Yl;rewrite Mx,Mem;reflexivity. }
destruct(classic(Yl u child 160=panSem.Word(n2w 0)))as[Flag|Flag].
- refine(YifI parent prev Gap Credit KeepCredit u last child ew _ Mu Ku Chu Emu Flag Fr Eu _ Flow Dispatch).
intros y o Test Arm Ok;set(x:=set_var(strlit "empty")(ValWord ew)u)in*.
pose proof(YifF en x _(proj1 M) (YifJ _ _ _ _ At Ku Emu Test) (proj1 YifG))as Lx.
destruct(Yqn Ydt YJJ x y o ltac:(apply YnA;unfold Ynh;cbn[List.In];tauto) (proj1 Mu)ltac:(rewrite<-create_success_structure;exact Arm)Ok)as(c&Mc&_).
assert(Cx:Ya x(strlit "child")child)by(unfold x,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Chu).
unfold Credit;rewrite<-!(Pu x eq_refl).
exact(YifK x y child parent prev hm(YBd parent prev)o Mu Cx Fr Ahead Lowp Gap Stacku Banku Hu Him(LogOf x c Lx Mc)(packet_union_paid x child parent Mu Fr Ahead(proj1 Stacku)Cx(Union x Lx(merge_entry x c Mc)(proj1 Stacku)Cx))(fun a Ra=>MergeV u(ValWord ew)a Lu Ra)Arm Ok).
- refine(Yh7T parent prev Gap Credit KeepCredit u last child ew _ Mu Ku Chu Emu Flag Fr Eu _ Flow Dispatch).
intros x y o Same Chx Arm Ok.
assert(Mx:mapped x)by(change(mapped(Yj x));rewrite Same;exact Mu).
assert(Rx:Yif2 x parent prev).
{ split;[change(Ya9(Yj x)parent prev);rewrite Same;exact Stacku|split;[change(YmA(Yj x)parent prev);rewrite Same;exact Banku|split]].
- change(Yl(Yj x)parent 216=panSem.Word(n2w 0));rewrite Same.
change(Yl u parent 216=panSem.Word(n2w 0));unfold Yl;rewrite Mem;transitivity(Yl en parent 216);[apply KeepP;lia|exact P216].
- exists hm;split;[change(Yn(Yj x)hm);rewrite Same;exact Hu|exact Him]. }
assert(Rol:YqF x child).
{ pose proof(eq_trans Same Frame)as All.
exact(Yfso mid x child(f_equal(@memory _ _)All)(f_equal(@memaddrs _ _)All)(f_equal(@be _ _)All)RollM). }
unfold Credit;rewrite<-!(Pu x Same).
exact(proj1(Yif8 x y child parent prev o Mx Chx Fc Fr Ahead Rx Rol Arm Ok)).
Qed.
End QHs.
Module QcZZ.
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
Import Qtl QCn QRk QPS QaQ Qap Q74.
Open Scope N_scope.
Local Opaque evaluate.
  Definition YifM(parent:word 64):footprint:=fun a=>(exists i,List.In i YB3/\a=(parent+n2w i)%w) \/a=(parent+n2w 88)%w.
Lemma YifN {F}(s:state 64 F)parent(P Q:footprint):(forall a,P a ->Q a) ->YjJ s parent Q ->YjJ s parent P.
Proof.
intros W(l&data&count&cap&A&B&C&D&E&G&H&Dis);exists l,data,count,cap.
refine(conj A(conj B(conj C(conj D(conj E(conj G(conj H _))))))).
intros a Pa;exact(Dis a(W a Pa)).
Qed.
Lemma YifO parent a:YH parent ->YifM parent a ->w2n parent<=w2n a.
Proof.
intros Fr[(i&I& ->)| ->];[rewrite(frame_offset parent i Fr(YfSB i I));lia|rewrite(frame_offset parent 88 Fr ltac:(lia));lia].
Qed.
Lemma YifP parent a:YH parent ->YifM parent a ->YC9 parent a/\a<>(parent+n2w 96)%w.
Proof.
intros Fr H;assert(Off:exists i,a=(parent+n2w i)%w/\List.In i(88::YB3)).
{ destruct H as[(i&I& ->)| ->];[exists i;split;[reflexivity|right;exact I]|exists 88;split;[reflexivity|left;reflexivity]]. }
destruct Off as(i& -> &I);assert(Small:i<=280)by(unfold YB3 in I;cbn in I;lia).
split;[intros j J;apply YfSA;[exact Fr|exact Small|cbn in J;lia|unfold YB3 in I;cbn in I,J;lia]|].
apply YfSA;[exact Fr|exact Small|lia|unfold YB3 in I;cbn in I;lia].
Qed.
End QcZZ.
Module QcZa.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import Base.
Import SourceSemantics.
Import Parameters.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations Parameters.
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
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QPQ Qbh1 Qbsh Qbsg Q9a QbjE QKh QhD QZ QT QU QNF QE1 Q8e Qcs QtL QzL Qmt Qaa Qap QaG QaQ QbRr Qbp QQ QbF QbS4 QPW QAv QcZX QRk QCn Qtl QbAZ QJ Qab QcQv Qbv Q3y QN Qjc SiteTracker Qa2 Qae Qbb Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
Import QHs QfB Qgb QD6 QcZZ QbAg Qvj.
Definition YifQ(parent prev a:word 64):Prop:=scratchStart<=w2n a/\(w2n a+8<=w2n prev+104 \/w2n parent<=w2n a).
Lemma YifR {F}(u:state 64 F)parent prev:YH parent ->YcG u parent prev ->YjJ u parent(YifQ parent prev).
Proof.
intros(_&Roof&_)(tab&keys&nodes&ord&cap&size&stride&Htab&R&Order&Own&Rb&Log&Clear).
destruct Own as(l&data&n&c&Pub&Words&Floor&Head&Pos&Fit&Top&Apart).
exists l,data,n,c;repeat(split;[assumption|]).
pose proof(Log l Pub)as L.
destruct Order as(O1&O2&O3&O4&O5).
change(w2n parent+280<=2965299200)in Roof.
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
destruct Words as(Data&Count&Cap).
destruct(Clear l data c Pub Data Cap ltac:(lia))as(Scratch&Heap).
intros a(Hi&Space)[(i&I& ->)|(Base&End)].
- assert(i<=16)by(cbn in I;intuition lia).
rewrite Yq in Space by lia;lia.
- destruct(N.lt_ge_cases(w2n data)scratchStart)as[H|H];[|specialize(Scratch H);lia].
destruct(Heap H(c-1)ltac:(lia))as((hp&Ptr&Bound) &_).
change(w2n Yy)with scratchStart in Bound;lia.
Qed.
Theorem YifS {F}(u:state 64 F)child parent prev:mapped u ->YH parent ->w2n child+280<=w2n parent ->YF u parent ->Ya u(strlit "child")child ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YEa u parent prev ->Yws u(YifQ parent prev).
Proof.
intros Mu Fr Above Act Ch Low Gap(tab&keys&nodes&ord&cap&size&stride&Htab&R&Order&Own&Rb&_).
pose proof Fr as(Pf&Roof&_);change(w2n parent+280<=2965299200)in Roof.
assert(Etab:load_table(memory u)parent 136=tab)by(unfold load_table;unfold Yl in Htab;now rewrite Htab).
destruct(ready_heap u tab keys nodes ord cap size stride R)as(hp&Ptr&Limit).
rewrite<-Etab in Own,R,Order.
intros en dst src At D S;right;right;right.
destruct(Yf8V u en parent dst(proj1 Mu)Act At D)as(caller&Call&Mem2&Dom2& ->).
destruct(packet_deletion_origin u parent hp Mu Fr Act Ptr Limit(YfR4 u parent child Mu Act Ch Above Fr)Own keys nodes ord cap size stride R Order caller Call)as(Field&Keep).
assert(E:load_table(memory caller)parent 136=tab)by(rewrite<-Etab;unfold load_table;now rewrite Field).
rewrite E in D|- *;rewrite Etab in R,Order,Keep.
destruct(Yf7A u en _ hp Mu Ptr Limit At(proj1(proj2(proj2 collection_observers))))as(stop&Ptr' &Lo&Hi).
assert(Re:YnX en tab keys nodes ord cap size stride).
{ refine(YWM u en tab keys nodes ord cap size stride R(YbH _ _ _ _ At)_ _).
- intros low(h&H&B&_);unfold Yn in Ptr;rewrite Ptr in H;injection H as<-.
exists stop;split;[exact Ptr'|lia].
- intros a A;rewrite Mem2;exact(Keep a A). }
exists keys,nodes,ord,cap,size,stride;split;[exact Re|].
intros a(W1&W2).
destruct Order as(O1&O2&O3&O4&O5).
split;[exact W1|unfold YGl,Yuk;repeat split;lia].
Qed.
Lemma YifT parent prev a:YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YBd parent prev a ->YifQ parent prev a.
Proof.
intros Fr Lo Gap A.
pose proof Fr as(Pf&Hi&_);change(w2n parent+280<=2965299200)in Hi.
unfold YifQ;destruct A as[[([(i&Small& ->)|Up] &_)|(i&I& ->)]| ->].
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- lia.
- assert(i<=232)by(cbn in I;intuition lia);rewrite(frame_offset parent i Fr ltac:(lia));lia.
- rewrite(frame_offset parent 88 Fr ltac:(lia));lia.
Qed.
Theorem YifU {F}(u:state 64 F)child parent prev:mapped u ->YH parent ->w2n child+280<=w2n parent ->YF u parent ->Ya u(strlit "child")child ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YcG u parent prev ->YjJ u parent(YBd parent prev) /\Yws u(YBd parent prev) /\ (forall t,evaluate(Ydt,u)=(None,t) ->parent_fields u t parent).
Proof.
intros Mu Fr Above Act Ch Low Gap Pack.
pose proof(YifR u parent prev Fr Pack)as Own.
pose proof(YifS u child parent prev Mu Fr Above Act Ch Low Gap(YfC u parent prev Pack))as Union.
pose proof(fun a=>YifT parent prev a Fr Low Gap)as Sub.
split;[exact(YifN u parent _ _ Sub Own)|split;[exact(YifC u _ _ Sub Union)|]].
assert(Field:forall a,YifM parent a ->YifQ parent prev a).
{ intros a A;pose proof(YifO parent a Fr A);unfold YifQ;lia. }
destruct Pack as(tab&kk&nn&oo&cc&sz&st&_&R&_).
destruct(ready_heap u tab kk nn oo cc sz st R)as(hp&Hp&Hi).
intros t Run i I;unfold Yl.
exact(Yf7a u t parent child hp(YifM parent)Mu Fr Above Act Ch Hp Hi(fun a H=>or_intror(YifO parent a Fr H))(or_intror eq_refl)(fun a=>YifP parent a Fr) (YifN u parent _ _ Field Own)(YifC u _ _ Field Union)Run _(or_introl(ex_intro _ i(conj I eq_refl)))).
Qed.
End QcZa.
Module QcZb.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QP2 Qtl SiteTracker QF4 Qe0 QFr QtL QjO QAJ Qmt QZ Qap QaG Qaq QQ Qae QN QT QJ Qtb QU Qac QY.
Open Scope N_scope.
Import QUo Qat.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import SourceSemantics.
Import HostMemory.
Import QhD Qbxf QRz QcZa QbRp QfB Qap QaG QbAX QQ QG Qah QJ QN Qcs Qad QCn QRk QbRr Qab Qaw Qaq QY.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YifV {F}(e ds:state 64 F):lreach(Yh guestFn_finish_child)e YeJ ds ->exists sn mid,lreach(Yh guestFn_finish_child)e YcH sn/\Yj sn=Yj e/\ FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") /\evaluate(YcH,sn)=(None,mid) /\ FLOOKUP(globals ds)(strlit "heap_ptr")=FLOOKUP(globals mid)(strlit "heap_ptr") /\memory ds=memory mid/\ (forall rec parent,FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->FLOOKUP(globals ds)(strlit "ev")=Some(ValWord parent)).
Proof.
intros R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pcr.
s1 P R Create. s1 P R SetEv. s1 P R SetRec.
destruct(tseq _ _ _ _ _ _ _ P R)as[(_& ->)|[Rl|(wz&_&_&Rr)]]; [|exfalso;refine(Yfsh _ _ _ _ _ Rl);vm_compute;reflexivity|exfalso;refine(Yfsh _ _ _ _ _ Rr);vm_compute;reflexivity].
destruct(Y3n _ _ _ _ SetRec)as(Mrec&Lrec);destruct(Y3n _ _ _ _ SetEv)as(Mev&Lev).
pose proof(Yl4(strlit "parent")YcH eq_refl _ _ None Create Logic.I)as Kp.
lazymatch type of Create with evaluate(_,?sn)=(None,?mid)=>exists sn,mid end.
split;[exact Pcr|split;[reflexivity|split;[|split;[exact Create|split;[|split;[now rewrite Mrec,Mev|]]]]]].
- cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;change(Some v0=FLOOKUP(globals e)(strlit "ev"));change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;rewrite Ev0;reflexivity.
- repeat match goal with|H:evaluate(Assign Global _ _,_)=(None,_)|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H|H:context[match eval ?s ?e with _=>_ end] |- _=>destruct(eval s e)in H;try discriminate H|H:context[if ?b then _ else _] |- _=>destruct b in H;try discriminate H end.
injection SetRec as<-;injection SetEv as<-;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros rec parent Cur Word.
refine(YfsS _ _ _ _ parent _ SetEv SetRec).
unfold Ya;rewrite Kp;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some v1=Some(ValWord parent));f_equal;exact(YfsR e v v0 v1 rec parent Ev Cur Word Ev1).
Qed.
Lemma YifW input ctxt s0 k(fin ds:T):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Qcs.finish_body fin ->lreach(Yh guestFn_finish_child)fin YeJ ds ->exists hp,Yn ds hp/\aligned 3 hp/\w2n hp<=w2n Yy.
Proof.
intros D start Hit Site.
destruct(YifV fin ds Site)as(sn&mid&Lsn&_&_&Run&Key&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct creation_rest_heap_checks as(Writers&Init&First&Entry&Main&Obs).
pose proof(reached_trans _ _ _ _ _ _ Hit(Y8 _ _ _ _(Yfst fin sn mid Lsn Run)))as At.
destruct(YdbN start mid YhHB YOG M(Yaa _ _ _ D)Writers Init Entry Main First Obs At)as(hp&H&_&Bound&Al).
exists hp;exact(conj(eq_trans Key H)(conj Al Bound)).
Qed.
Definition YifX(fin:T)parent prev:=forall ds,lreach(Yh guestFn_finish_child)fin YeJ ds ->YcG ds parent prev.
Theorem YifY input ctxt s0 k(fin:T)child rec parent prev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Qcs.finish_body fin ->YF fin child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord rec) ->Yl fin rec 0=panSem.Word parent ->YH parent ->w2n child+280<=w2n parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->YifX fin parent prev -> (forall ds a,lreach(Yh guestFn_finish_child)fin YeJ ds ->memory ds=memory fin ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) /\ (forall ds v a,lreach(Yh guestFn_finish_child)fin YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) /\ (forall x args body ls rt,lreach(Yh guestFn_finish_child)fin Ydt x ->QJ.entry_call x(strlit "incorporate_child_on_success")args body ls rt ->YjJ(set_locals ls(dec_clock x))parent(YBd parent prev) /\Yws x(YBd parent prev)).
Proof.
intros D start At Ev Cur Word Fr Gap Low Below Packs.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M At)as Mf.
assert(Sites:forall ds,lreach(Yh guestFn_finish_child)fin YeJ ds ->forall u,Yj u=Yj ds ->Ya u(strlit "child")child ->YjJ u parent(YBd parent prev) /\Yws u(YBd parent prev) /\ (forall t,evaluate(Ydt,u)=(None,t) ->parent_fields u t parent)).
{ intros ds Site u Eq Ch.
destruct(Yfsu fin ds Site)as(_&_&_&_&_&_&_&_&Switch).
pose proof(path_mapped _ _ _ _ Mf(Y8 _ _ _ _ Site))as Md.
refine(YifU u child parent prev _ Fr Gap _ Ch Low Below _).
- change(mapped(Yj u));now rewrite Eq.
- change(YF(Yj u)parent);rewrite Eq;exact(Switch rec parent Cur Word).
- change(YcG(Yj u)parent prev);rewrite Eq;exact(Packs ds Site). }
assert(Child:forall ds,lreach(Yh guestFn_finish_child)fin YeJ ds ->Ya ds(strlit "child")child)by(intros ds R;exact(eq_trans(YW2 fin ds R)Ev)).
assert(Empty:forall ds v,lreach(Yh guestFn_finish_child)fin YeJ ds ->Ya(set_var(strlit "empty")v ds)(strlit "child")child).
{ intros ds v R;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact(Child ds R). }
split;[|split].
- intros ds a Site _ Run.
split;[exact(proj2(proj2(Sites ds Site ds eq_refl(Child ds Site)))a Run)|].
destruct(YifW input ctxt s0 k fin ds D At Site)as(hp&Ptr&Al&Cap).
destruct(Yf74 ds a hp(path_mapped _ _ _ _ Mf(Y8 _ _ _ _ Site))Ptr Al Cap Run)as(stop&H&_&_&Hi).
exists stop;exact(conj H Hi).
- intros ds v a Site Run.
exact(proj2(proj2(Sites ds Site(set_var(strlit "empty")v ds)eq_refl(Empty ds v Site)))a Run).
- intros x args body ls rt R Enter.
assert(Here:YJ Ydt(strlit "incorporate_child_on_success")[Var Local(strlit "child")])by(split;reflexivity).
destruct(Yg7t fin x _ _ R Here)as[Creation|(ds&Site&_&_&_& -> &_)].
+destruct(Yg7u fin x _ _ R Here Creation)as(sn&mid&ds&v&_&_&_&_&Site&_&_&_& -> &_).
destruct(Sites ds Site(set_var(strlit "empty")v ds)eq_refl(Empty ds v Site))as(Log&Union&_).
exact(conj Log Union).
+destruct(Sites ds Site ds eq_refl(Child ds Site))as(Log&Union&_);exact(conj Log Union).
Qed.
End QcZb.
Module Quh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QF4 Qe0.
Import SiteTracker QFr QeS QtL QZ Qaq QN QT QU.
Import QaG Qab QJ.
Import extra.
Import QcKa QP2 QjO Qmt Qtb Que QN Qdz QhD QAJ QjI QwM QaS Qup QfB Qad Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YifZ {F}(s:state 64 F)child w:Ya s(strlit "child")child ->eval s(Cmp asm.NotEqual(YlN 160)(panLang.Const(n2w 0)))=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=false ->Yl s child 160=panSem.Word(n2w 0).
Proof.
intros Kid Test B;cbn[eval]in Test.
destruct(eval s(YlN 160))as[[[err]| | ]|]eqn:Read;try discriminate Test.
change(Some(ValWord(if asm.word_cmp asm.NotEqual err(n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
cbn[asm.word_cmp]in Test;destruct(bool_decide(err=n2w 0))eqn:C in Test.
- apply bool_decide_spec in C;subst err.
exact(YlY _ _ _ _(QU.Ybj s _ _(n2w 160)Kid)Read).
- injection Test as<-;discriminate B.
Qed.
Lemma Yifa {F} key e(s t:state 64 F):evaluate(Assign Global key e,s)=(None,t) ->exists v,t=set_global key v s.
Proof.
intros Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s e)as[v|]in Run;[|discriminate];destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-;now exists v|discriminate].
Qed.
Lemma Yatt {F}(e u:state 64 F)rec kind child:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 16=panSem.Word kind ->YF e child ->lreach(Yh guestFn_finish_child)e Ydt u ->Yl u child 160=panSem.Word(n2w 0) /\ exists sn mid v w,lreach(Yh guestFn_finish_child)e YcH sn/\Yj sn=Yj e/\ Ya sn(strlit "child")child/\evaluate(YcH,sn)=(None,mid) /\(kind<>n2w 2 ->mid=sn) /\ Yj u=Yj(set_global(strlit "cur_cont")w(set_global(strlit "ev")v mid)).
Proof.
intros Cur Tag Active R.
assert(Here:YJ Ydt(strlit "incorporate_child_on_success")[Var Local(strlit "child")])by(split;reflexivity).
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
remember Ydt as q eqn:Hq in R,Here;clear Hq.
do 11 adv P R Here.
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
change(FLOOKUP(globals e)(strlit "ev")=Some v0)in Ev0;unfold YF in Active;rewrite Active in Ev0;injection Ev0 as<-.
lazymatch type of Ev2 with eval ?sn _=Some ?a=>assert(T:a=ValWord kind)by(apply(YGJ sn rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
subst v2.
lazymatch type of P with lreach _ _ _ ?s0=>set(sn:=s0)in*end.
assert(K:Ya sn(strlit "kind")kind/\Ya sn(strlit "child")child)by(unfold sn,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
destruct K as(K&Ch).
assert(Psn:lreach(Yh guestFn_finish_child)e YcH sn)by exact(lrs _ _ _ _ _ _ P(l_seql _ _ _)).
keepseq P R Here Create.
lazymatch type of Create with evaluate(_,_)=(None,?m)=>rename m into mid end.
keepseq P R Here SetEv. keepseq P R Here SetRec.
pose proof(Yl4(strlit "child")YcH eq_refl _ _ None Create Logic.I)as Km.
destruct(Yifa _ _ _ _ SetEv)as(ve& ->);destruct(Yifa _ _ _ _ SetRec)as(vr& ->).
lazymatch type of P with lreach _ _ _ ?s0=>set(ds:=s0)in*end.
assert(Kds:Ya ds(strlit "child")child)by(unfold Ya;change(FLOOKUP(locals mid)(strlit "child")=Some(ValWord child));rewrite Km;exact Ch).
assert(Main:Yl u child 160=panSem.Word(n2w 0) /\Yj u=Yj ds).
2:{ destruct Main as(Flag&Eq);split;[exact Flag|exists sn,mid,ve,vr].
split;[exact Psn|split;[reflexivity|split;[exact Ch|split;[exact Create|split;[|exact Eq]]]]].
intros Ne;refine(YdDa sn mid _ Create).
unfold Ya in K|-*;rewrite K;intros X;apply Ne;now injection X. }
clearbody ds;clear -P R Here Kds.
destruct(tseq _ _ _ _ _ _ _ P R)as[(-> &_)|[Rl|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ P(l_seql _ _ _))as Pi.
destruct(tif _ _ _ _ _ _ _ _ Pi Rl)as[(-> &_)|(gwz&_&Pb&Rb)];[notsite Here|].
destruct(negb(bool_decide(gwz=n2w 0))).
- adv Pb Rb Here.
destruct(tif _ _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|(k&Test2&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(k=n2w 0)))eqn:Br2 in Ra,Pa.
{ exfalso;pose proof(Ygi _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rc|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
destruct(YGb _ _ _ _ _ _ Rc)as(_& ->);split;[|reflexivity].
refine(YifZ _ child k _ Test2 Br2).
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kds.
- destruct(tseq _ _ _ _ _ _ _ Pb Rb)as[(-> &_)|[Rl2|(w3z&_&_&R3)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ R3 Here)as I;vm_compute in I;exact I. }
pose proof(lrs _ _ _ _ _ _ Pb(l_seql _ _ _))as Pc.
destruct(tif _ _ _ _ _ _ _ _ Pc Rl2)as[(-> &_)|(k&Test2&Pa&Ra)];[notsite Here|].
destruct(negb(bool_decide(k=n2w 0)))eqn:Br2 in Ra,Pa.
{ exfalso;pose proof(Ygi _ _ _ _ _ _ Ra Here)as I;vm_compute in I;exact I. }
destruct(tseq _ _ _ _ _ _ _ Pa Ra)as[(-> &_)|[Rc|(wz&_&_&Rr)]];[notsite Here| |].
2:{ exfalso;pose proof(Ygi _ _ _ _ _ _ Rr Here)as I;vm_compute in I;exact I. }
destruct(YGb _ _ _ _ _ _ Rc)as(_& ->);split;[|reflexivity].
exact(YifZ _ child k Kds Test2 Br2).
Qed.
Lemma Yifb {F}(mid u:state 64 F)v w low:Yj u=Yj(set_global(strlit "cur_cont")w(set_global(strlit "ev")v mid)) ->YaJ low(globals mid) ->YaJ low(globals u).
Proof.
intros Eq A;pose proof(f_equal(@globals 64 F)Eq)as G;change(globals u=(globals mid|+ (strlit "ev",v)) |+ (strlit "cur_cont",w))in G.
rewrite G;apply Yts;[reflexivity|];apply Yts;[reflexivity|exact A].
Qed.
  Theorem Yifc {F}(x mid ep en u:state 64 F)child rec kind parent prev:code mid=Yi ->Yj mid=Yj x ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->Yj en=Yj ep -> (forall a,w2n Yy<=w2n a ->memory en a=memory x a) -> (forall key,List.In key[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont";strlit "ev"] ->FLOOKUP(globals en)key=FLOOKUP(globals x)key) ->YF x child ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->Yl x rec 16=panSem.Word kind ->w2n Yy<=w2n rec ->w2n rec+16<dimword 64 ->w2n Yy<=w2n child ->w2n child+160<dimword 64 ->lreach(Yh guestFn_finish_child)en Ydt u -> (kind=n2w 2 ->Yj en=Yj x ->Yl x child 160=panSem.Word(n2w 0) ->forall sn m,lreach(Yh guestFn_finish_child)en YcH sn ->Yj sn=Yj en ->evaluate(YcH,sn)=(None,m) ->Yl m child 160=panSem.Word(n2w 0) ->memaddrs m=memaddrs x/\(forall low,YaJ low(globals x) ->YaJ low(globals m)) /\ forall a,YeP x parent a ->memory m a=memory x a) -> (kind=n2w 2 ->forall sn m,lreach(Yh guestFn_finish_child)en YcH sn ->Yj sn=Yj en ->evaluate(YcH,sn)=(None,m) ->Yl sn child 160<>panSem.Word(n2w 0) ->Yl m child 160<>panSem.Word(n2w 0)) ->YcG x parent prev ->YcG u parent prev.
Proof.
intros C Mid Epi En Hi Keys Act Cur Tag Rl Rh Cl Chh R Create Failed Pk.
assert(CurE:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Keys by(cbn;tauto);exact Cur).
assert(ActE:YF en child)by(unfold YF;rewrite Keys by(cbn;tauto);exact Act).
assert(TagE:Yl en rec 16=panSem.Word kind)by(unfold Yl;rewrite Hi by(rewrite Yq by lia;lia);exact Tag).
destruct(Yatt en u rec kind child CurE TagE ActE R)as(Flag&sn&m&v&w&Psn&Fsn&Kid&Pre&Skip&Eq).
pose proof(f_equal(@memory 64 F)Eq)as Mu;change(memory u=memory m)in Mu.
pose proof(f_equal(@memaddrs 64 F)Eq)as Du;change(memaddrs u=memaddrs m)in Du.
assert(FlagM:Yl m child 160=panSem.Word(n2w 0))by(unfold Yl in Flag|-*;now rewrite<-Mu).
  assert(FlagX:Yl x child 160=panSem.Word(n2w 0)).
{ assert(FlagS:Yl sn child 160=panSem.Word(n2w 0)).
{ destruct(classic(kind=n2w 2))as[Two|Other];[|now rewrite<-(Skip Other)].
destruct(classic(Yl sn child 160=panSem.Word(n2w 0)))as[Z|NZ];[exact Z|exfalso;exact(Failed Two sn m Psn Fsn Pre NZ FlagM)]. }
unfold Yl in FlagS|-*;rewrite(f_equal(@memory 64 F)Fsn:memory sn=memory en),Hi in FlagS by(rewrite Yq by lia;lia);exact FlagS. }
assert(Same:Yj en=Yj x).
{ rewrite En,<-Mid;apply(Yi0s mid ep child C);[| |exact Epi].
- unfold YF;rewrite(f_equal(@globals 64 F)Mid:globals mid=globals x);exact Act.
- unfold Yl;rewrite(f_equal(@memory 64 F)Mid:memory mid=memory x);exact FlagX. }
assert(Fx:Yj sn=Yj x)by(now rewrite Fsn).
assert(M:memaddrs m=memaddrs x/\(forall low,YaJ low(globals x) ->YaJ low(globals m)) /\ forall a,YeP x parent a ->memory m a=memory x a).
{ destruct(classic(kind=n2w 2))as[Two|Other];[exact(Create Two Same FlagX sn m Psn Fsn Pre FlagM)|].
rewrite(Skip Other);split;[exact(f_equal(@memaddrs 64 F)Fx)|split].
- intros low;now rewrite(f_equal(@globals 64 F)Fx:globals sn=globals x).
- intros a _;exact(f_equal(fun z:state 64 F=>memory z a)Fx). }
destruct M as(D&G&W).
refine(YoF x u parent prev Pk(eq_trans Du D)_ _).
- intros low A;exact(Yifb m u v w low Eq(G low A)).
- intros a A;rewrite Mu;exact(W a A).
Qed.
End Quh.
Module Qug.
Import Q2W QiV QfZ QrY QrW Qan QcR8 QcQk QgA Qaz QaD QcQV QIa QcQN Qa2 Qup.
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
Import QuE Qbsc QcE Qas QZ Qdz Qdv Qgp QeY FrameIterationWork Qa3 Qap QfB QbJ QaG QaV QnT QaX QaP QQ Qbu Qac QCW QJ Qab Qk4 QcR3 QcRA QN Qa2 Qs7 Qcp.
Import QhD QjO Qef QF4 QFr SiteTracker QUo QtL QU Q9b QwM QaS Qcs QqP QT Qc8 QIv QKh.
Import Ast.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma Yifd {F}(e sn:state 64 F)rec kind message:FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 16=panSem.Word kind ->Yl e rec 40=panSem.Word message ->lreach(Yh guestFn_finish_child)e YcH sn ->Ya sn(strlit "kind")kind/\Ya sn(strlit "msg")message.
Proof.
intros Cur Tag Field R.
pose proof(SiteTracker.lr0(Yh guestFn_finish_child)e)as P.
unfold Yh in R;cbn[guestFn_finish_child body]in R.
match type of R with lreach ?bd _ _ _=>change(lreach(Yh guestFn_finish_child)e bd e)in P end.
do 11 d1 P R.
destruct(tseq _ _ _ _ _ _ _ P R)as[(E&_)|[Rl|(w&_&_&Rr)]].
- exfalso;szdiff E.
- assert(NW:forall g b,YcH<>While g b)by(intros g b X;vm_compute in X;discriminate X).
pose proof(Yfss _ _ _ NW Rl)as ->.
change(FLOOKUP(globals e)(strlit "cur_cont")=Some v)in Ev;rewrite Cur in Ev;injection Ev as<-.
lazymatch type of Ev2 with eval ?s0 _=Some ?a=>assert(T:a=ValWord kind)by(apply(YGJ s0 rec 16 kind a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Tag|exact Ev2])end.
lazymatch type of Ev3 with eval ?s0 _=Some ?a=>assert(T3:a=ValWord message)by(apply(YGJ s0 rec 40 message a);[unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|exact Field|exact Ev3])end.
subst v2 v3;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
- exfalso;refine(Yfsq _ _ _ _ _ Rr);vm_compute;reflexivity.
Qed.
  Theorem Yife(start x mid ep en z sn m:T)child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor result:mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->YbC x log ->mapped x ->Yb4 start x ->Yv2 start x ->Ytn x bs tx msg fence first ->YtB x msg ->Ym3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x ->w2n(YE bs)+59<=w2n tx ->Yav x ->YbW bs tx log bo arr floor ->Yo4 bs tx msg fence first x -> (forall count,FLOOKUP(globals x)journal_key=Some(ValWord count) ->0<w2n count ->YNh x((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first) ->YiJM start(clock z) ->YiJI start ->YaC x child rec((parent,prev)::rest) ->Yj mid=Yj x ->evaluate(Qdz.epilogue_call,mid)=(None,ep) ->Yj en=Yj ep ->Yl x child 160=panSem.Word(n2w 0) ->Yj en=Yj x ->reached QG.entry_call start Qcs.finish_body en ->evaluate(Qcs.finish_body,en)=(result,z) ->Yah result ->Yl x rec 16=panSem.Word(n2w 2) ->lreach Qcs.finish_body en YcH sn ->Yj sn=Yj en ->evaluate(YcH,sn)=(None,m) ->Yl m rec 8=panSem.Word prev ->memaddrs m=memaddrs x/\(forall low,YaJ low(globals x) ->YaJ low(globals m)) /\ forall a,YeP x parent a ->memory m a=memory x a.
Proof.
intros Ms Base Low Jx M Bank Full Own Floor Warm Addr Links Geo Keys Ready Get Clear Chain Mid Call End Clean Same HitEn BodyRun Finish Tag Psn Fsn Pre Slot.
pose proof Bank as(ev&r&fs&root&stack&Ex&N&Spill&_).
pose proof(proj1 Ex)as(E&R&_).
pose proof Chain as(A&B&Ch).
unfold YF in E;rewrite A in E;injection E as<-.
rewrite B in R;injection R as<-.
pose proof(YmQ _ _ _ _ Spill _ Ch)as Eq;injection Eq as ->.
pose proof(proj1(Ymh _ _ _ _ _ N parent prev(or_introl eq_refl)))as Above.
pose proof(proj1(proj1(proj1(YaK _ _ _ N))))as BaseChild.
assert(Fr:YH parent)by exact(proj2(Ymh _ _ _ _ _ N parent prev(or_introl eq_refl))).
assert(Room:w2n prev+104<=w2n parent).
{ inversion N as[|? stack0 ? ? ? ? ? Sub Fc0 Above0 Gap0];subst.
exact(proj1(proj2(proj1(YaK _ _ _ Sub)))). }
assert(Me:mapped en)by exact(path_mapped _ _ _ _ Ms HitEn).
assert(Older:forall p r,List.In(p,r)rest ->YH p).
{ intros p r Old;exact(proj2(Ymh _ _ _ _ _ N p r(or_intror Old))). }
destruct(YiK3 start x mid ep en child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor M Chain Full Own Fr ltac:(lia)Older Links Geo Mid Call End(fun snap count Dirty _ _ _=>False_ind _(Dirty Clean)))as(TargetEn&LinksEn&Move&ChildEn&High&Transfer).
destruct Warm as(ev0&rec0&wa&wb&_&_&_& (Ev0&_) &Rt&_&Child0).
unfold YF in Ev0;rewrite A in Ev0;injection Ev0 as<-.
pose proof(Move(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)Rt)as RtEn.
assert(Tail:YzI x((parent,prev)::rest)).
{ destruct(proj2 Full _ _ _ Chain)as((_&_& (_&Packets&_) &_) &_);exact Packets. }
assert(Resources:Y3Z en parent prev rest bs tx msg fence first).
{ refine(YiJ0 x en child rec parent prev rest bs tx msg fence first Chain Floor Own _ Tail High Transfer).
intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)]. }
pose proof(proj1(Yh7I start x en child rec _ Bank Chain(YcS _ _ _ Ex)High))as Ce.
destruct(proj1 Ex)as(_&_& (empty&Empty) &_).
assert(WordEn:FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty)).
{ rewrite(proj1(proj2 High))by(cbn;tauto);exact Empty. }
pose proof(proj1(proj1(YaK _ _ _ N)))as Fc.
assert(Cursor:exists sp,FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) /\w2n sp<=w2n child).
{ destruct(proj1 Ex)as(_&_&_&b&q&cap&fp&top&_&_&_&_&_&_&_&Top&_&_&_&Le).
exists top;split;[rewrite(proj1(proj2 High))by(cbn;tauto);exact Top|exact Le]. }
assert(MemEn:forall p i,Yl en p i=Yl x p i).
{ intros p i;unfold Yl;now rewrite(f_equal(@memory 64 _)Same:memory en=memory x). }
assert(EntryKey:Yi13 bs tx msg fence first en child rec).
{ intros Tag0 pm Field;rewrite MemEn in Tag0,Field.
destruct(Keys child rec _ Chain child rec(or_introl eq_refl)Tag0 pm Field)as(key&Cell&AboveKey&Held).
exists key;split;[rewrite MemEn;exact Cell|exact(conj AboveKey(Yca x en bs tx msg fence first key Move Held))]. }
assert(ReadyEn:forall count,FLOOKUP(globals en)journal_key=Some(ValWord count) ->0<w2n count ->YNh en((parent,prev)::rest)bs pl rows n bo arr tx log buf msg fence first).
{ intros count Name Pos.
refine(Yi2P x mid ep en child rec _ bs pl rows n bo arr tx log buf msg fence first floor M Chain Own _ Tail Links Geo Mid Call End _).
- intros p q[Eq0|I];[injection Eq0 as<- <-;exact Fr|exact(Older p q I)].
- rewrite(f_equal globals Same:globals en=globals x)in Name;exact(Ready count Name Pos). }
assert(Paths:YiKB en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first).
{ intros res pm emp Flow0 Run0 Ch0 Empty0 Link0 sn0 m0 Path0 Eq0 K Kid Msg Pre0 Kept.
split;intros until count;intros _ _ _ _ Name Lt;exact(ReadyEn count Name ltac:(lia)). }
assert(Link:exists kind message,Yju en rec parent prev kind message).
{ inversion Ch as[|? ? a b k0 m0 fs0 Kind0 Saved Rest];subst.
destruct(spill_head _ _ _ _ Rest)as(tail&Eq);injection Eq as<- <- <-;exists k0,m0.
unfold Yju in Saved|-*;rewrite !MemEn,(f_equal(@memory 64 _)Same:memory en=memory x);exact Saved. }
destruct Link as(kind&message&Link).
assert(Two:kind=n2w 2).
{ destruct Link as(_&_&K&_);rewrite MemEn,Tag in K;now injection K. }
subst kind.
assert(Kid:Ya sn(strlit "child")child).
{ unfold Ya;rewrite(prefix_child en sn Psn),(f_equal globals Same:globals en=globals x);exact A. }
destruct(Yifd en sn rec(n2w 2)message ltac:(rewrite(f_equal globals Same:globals en=globals x);exact B) (proj1(proj2(proj2 Link))) (proj2(proj2(proj2 Link)))Psn)as(Kd&Msg).
assert(Shape:exists o,result=Some o/\((exists rv,o=panSem.Return rv) \/exists exn,o=Exception(strlit "EvmErr")exn)).
{ destruct result as[o|];[|contradiction Finish];exists o;split;[reflexivity|].
destruct o;cbn in Finish;try contradiction;[left;eexists;reflexivity|subst;right;eexists;reflexivity]. }
destruct Shape as(o& -> &Flow).
destruct(YiKC start en z child rec parent prev rest bs pl rows n bo arr tx log buf msg fence first floor Ms Base Low HitEn Cursor RtEn Get Clear Addr ltac:(unfold YbC in Jx|-*;rewrite(f_equal globals Same:globals en=globals x);exact Jx)Me Fc LinksEn Geo(ChildEn Fc Child0) (proj1 Resources)EntryKey Paths o message empty Flow BodyRun Ce WordEn Link sn m Psn Fsn Kd Kid Msg Pre Slot)as(_& (Deposit&Pass&Park) &_).
destruct(YiJY en sn m Me Fsn Pre)as(Dom&Grow).
split;[exact(eq_trans Dom(f_equal(@memaddrs 64 _)Same))|split].
{ intros low;rewrite<-(f_equal globals Same:globals en=globals x);exact(Grow low). }
destruct(YiJU en m child parent prev rest bs tx msg fence first(YiJV x en root stack child rec parent prev rest bs tx msg fence first N Tail High Transfer)Deposit Dom Grow Pass Park)as((_& (_&_&Cells&_) &_) &_).
intros a Cell;rewrite<-(f_equal(@memory 64 _)Same:memory en=memory x);apply Cells.
unfold YeP,Yzu,YTO,Yl in Cell|-*.
rewrite(f_equal(@memory 64 _)Same:memory en=memory x);exact Cell.
Qed.
End Qug.
