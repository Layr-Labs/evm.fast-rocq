From Candidate Require Import ProofBatch0040 ProofBatch0089 ProofBatch0090 ProofBatch0054 ProofBatch0000 ProofBatch0056 ProofBatch0034 ProofBatch0055 ProofBatch0039 ProofBatch0036 ProofBatch0007 ProofBatch0047 ProofBatch0065 ProofBatch0085 ProofBatch0125 ProofBatch0013 ProofBatch0051 ProofBatch0001 ProofBatch0024 ProofBatch0002 ProofBatch0045 ProofBatch0006 ProofBatch0023 ProofBatch0026 ProofBatch0012 ProofBatch0041 ProofBatch0046 ProofBatch0057 ProofBatch0093 ProofBatch0011 ProofBatch0021 ProofBatch0028 ProofBatch0022 ProofBatch0038 ProofBatch0025 ProofBatch0035 ProofBatch0014 ProofBatch0003 ProofBatch0049 ProofBatch0029 ProofBatch0032 ProofBatch0018 ProofBatch0037 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0052 ProofBatch0053 ProofBatch0020 ProofBatch0044 ProofBatch0104 ProofBatch0095 ProofBatch0077 ProofBatch0120 ProofBatch0121 ProofBatch0068 ProofBatch0078 ProofBatch0067 ProofBatch0070 ProofBatch0069 ProofBatch0005 ProofBatch0114 ProofBatch0059 ProofBatch0103 ProofBatch0074 ProofBatch0076 ProofBatch0058 ProofBatch0075 ProofBatch0066 ProofBatch0116 ProofBatch0119 ProofBatch0010 ProofBatch0062 ProofBatch0063 ProofBatch0004 ProofBatch0064 ProofBatch0071 ProofBatch0061 ProofBatch0009 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0115 ProofBatch0124 ProofBatch0073 ProofBatch0105 ProofBatch0113 ProofBatch0072 ProofBatch0019 ProofBatch0080 ProofBatch0112 ProofBatch0079 ProofBatch0111 ProofBatch0088 ProofBatch0060 ProofBatch0082 ProofBatch0084 ProofBatch0081 ProofBatch0091 ProofBatch0087 ProofBatch0086 ProofBatch0117 ProofBatch0083 ProofBatch0123 ProofBatch0122 ProofBatch0092 ProofBatch0106.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.cakeml.pancake Require panLang.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib Require ZArith Lia.
Module QcSr.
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
Import Qb3 QlS QhH Qar QT QU QTi QZC Qan Qa6 Qai Qga QJ QaV Qb8 QaA QcI QcSf QcSq QcSj Qc0 Qaa QN Qaq Qas QG Qaz Qbq QcF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiNU input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
(forall b len,YnZ world item b len ->owns b len) ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yak bs tx ->w2n YG<=w2n bs ->Yba start world ->YbX ex tx world item ->Ycf ex world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YaT ex bs tx msg fence first owns ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycz target 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->YaT ef bs tx msg fence first owns/\
(forall a,Ykz dispatch msg a ->memory ef a=memory ex a) /\
YbX ef tx world item/\Ycf ef world bs.
Proof.
intros D start builder Reg Incl At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Room Q Run.
pose proof Order as(Lo&EndTx).
destruct(Yd9W input ctxt s0 k sys dispatch ex ef target ev lower bs pl rows n bo arr tx log builder msg fence first owns
Reg D At Site Visit U P Time Group Order Floor Key Room Q Run)as(Post&Keep).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Hit.
pose proof(YaO _ _ _ _ Hit)as T;rewrite Run in T;cbn[snd]in T.
pose proof(YiNT ex bs pl rows n bo arr tx log buf msg fence first owns Reg Group)as Layout.
destruct(YiNG input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev owns Incl
D At Hit U P ltac:(lia)Bs Lo EndTx Work Cached Placed Gap Layout Key(or_intror(conj Room Q))Run)as(_&Ready).
exact(conj Post(conj Keep Ready)).
Qed.
Theorem YiNV input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let owns:=Ymu world item bs pl rows n bo arr tx log builder fence first in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yak bs tx ->w2n YG<=w2n bs ->Yba start world ->YbX ex tx world item ->Ycf ex world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YaT ex bs tx msg fence first owns ->Ya ex(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->YaT ef bs tx msg fence first owns/\
(forall a,Ykz dispatch msg a ->memory ef a=memory ex a) /\
YbX ef tx world item/\Ycf ef world bs.
Proof.
intros D start builder owns At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Low High Run.
pose proof Order as(Lo&EndTx).
pose proof(w2n_lt tx)as Bound.
assert(Q:forall a,Ycz target 20 a ->exists b len,owns b len/\YB b len a).
{ intros a A.
destruct(Yxw bs pl rows n log bo arr builder tx target 20 Low High ltac:(lia)a A)as(b&len&R&C).
exists b,len;exact(conj(or_introl(or_introl R))C). }
exact(YiNU input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev owns
D(fun _ _ O=>or_introl O) (fun _ _ O=>or_intror O)At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key ltac:(lia)Q Run).
Qed.
End QcSr.
Module QcSs.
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
Import QlS QhH Qar QT QU QWJ QacH QbF Qan Qaj QQ Qa6 Qab Qai Qga Qac6 QJ Qb8 Qac QcSr Qc0 Qaa QN Qas QG QCe Qaz QcF.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Theorem YiNW input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch Yjm warmed ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->let builder:=BuilderKeyBuffer buf in
let base:=Ymu world item bs pl rows n bo arr tx log builder fence first in
let owns:=Yah base key stop in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yba start world ->YbX warmed tx world item ->Ycf warmed world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YaT warmed bs tx msg fence first owns ->Yak bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yjm,warmed)=(None,fin) ->exists post last,reached Yjm warmed Yoa post/\evaluate(Yoa,post)=(None,last) /\Yl fin=Yl last/\
YaT post bs tx msg fence first owns/\YbX post tx world item/\Ycf post world bs.
Proof.
intros D start Sys Active At U P Time builder base owns Bs Work Cache Place Away G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root Yjm warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBG _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(YiNU input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item key val owns
D(fun _ _ O=>or_introl(or_introl O)) (fun _ _ O=>or_introl(or_intror O))Sys Active(Yn _ _ _ _ _ _ At Entry)U P Time Bs Order Floor Work Cache Place Away G eq_refl
ltac:(pose proof(w2n_lt stop);lia) (YrX key stop base Al Gap)Call)as(End&_&Ready)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End Ready)]]].
Qed.
End QcSs.
Module QcSt.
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
Import QlS QhH QB1 Qar QY QT Qag QbY Qky QU QTi Qnm QBc Qcc Q6s Qan QZ Qap Qaj QaH QQ Qa6 Qab Qai Qjz Qga Qaf QJ Qb8 Qac QcSr Qc0 QKN Qaa QN Qaq Qi0 Qas QG Qaz Qof QMr QcF.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yh.
Theorem YiNX input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YdT child ->YH child ->Yan en child 112 msg ->Ydf en child msg ->YfZ en msg bs ->let builder:=BuilderKeyBuffer buf in
let owns:=Ymu world item bs pl rows n bo arr tx log builder fence first in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yba start world ->YbX en tx world item ->Ycf en world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YaT en bs tx msg fence first owns ->Yak bs tx ->w2n YG<=w2n bs ->Yge en(child+n2w 168)%w ->evaluate(YaI,en)=(Ydy false rv,ended) ->exists gate z,reached YaI en Yfl gate/\
evaluate(Yfl,gate)=(Some(panSem.Return rv),z) /\Yl ended=Yl z/\
Ydf gate child msg/\YaT gate bs tx msg fence first owns/\
YbX gate tx world item/\Ycf gate world bs.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs builder owns Bs Work Cache Place Gap Group Order Floor Ord Run.
assert(M:mapped start).
{ split;[change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Visit))as Me.
destruct(YEq false _ _ en ended child msg rv(reached_root _ _)
(proj1 Me)Ev Link(YEL en msg bs Inputs)Run)as(site&last&target&At&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_).
rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me At)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some(
[(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "recipient")](local_tail YGA),site)=(Ydy false rv,last))in Eval.
destruct(YEN false YaI en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (YhT(strlit "ext_code_of")eq_refl)At Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Prefix:Yl ex=Yl en)by now rewrite Frame,Eq.
assert(Gx:YaT ex bs tx msg fence first owns)by(change(YaT(Yl ex)bs tx msg fence first owns);rewrite Prefix;exact Group).
assert(Cx:YbX ex tx world item)by(change(YbX(Yl ex)tx world item);rewrite Prefix;exact Cache).
assert(Px:Ycf ex world bs)by(change(Ycf(Yl ex)world bs);rewrite Prefix;exact Place).
pose proof Group as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
destruct(YiNV input ctxt s0 k sys en ex ef lower bs pl rows n bo arr tx log buf msg fence first world item ptr val
D Sys Visit AtEx Prior Saved Time Bs Order Floor Work Cx Px Gap Gx Arg ltac:(unfold sourceBase in Low;lia)ltac:(lia)Call)as(Ge&Word&Ce&Pe).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
destruct(YJQ _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&Gate&_&Gp&R&Z).
assert(Obs:forall a,Ykz en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydf gate child msg).
{ exists tab;split.
- rewrite(proj2(Yal _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Gate));exact Ev.
- split;unfold Yj;rewrite Obs;try assumption.
+right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists gate,z;split;[exact Gate|split;[exact R|split;[now rewrite Final,Exit|split;[exact Handle|]]]].
assert(E:Yl gate=Yl ef)by now rewrite Gp,FramePost.
change(YaT(Yl gate)bs tx msg fence first owns/\
YbX(Yl gate)tx world item/\Ycf(Yl gate)world bs).
rewrite E;exact(conj Ge(conj Ce Pe)).
Qed.
End QcSt.
Module QcSu.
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
Import Qb3 QY QU QWJ Qt4 QacA QZ Qap QaH QQ Qac7 QJ Qac Qc0 QN Qaq Qaca.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
 
Theorem YiNY {F}(copied last:state 64 F)child tab key bs tx msg fence first owns:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 tab ->Yj copied msg 152=Word tab ->YaT copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(Ykt,copied)=(None,last) ->exists warmed fin,reached Ykt copied Yjm warmed/\evaluate(Yjm,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaT warmed bs tx msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Run.
pose proof G as(h&_&_&_&_&_&Hi&_&_&_&_&_&_&_&_&_&_&_&_&Ranges).
change(w2n h<=scratchStart)in Hi.
set(P:=fun s:state 64 F=>forall b len a,owns b len ->YB b len a ->memory s a=memory copied a).
assert(FeeKeep:forall(u v:state 64 F)fee,mapped u ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) ->evaluate(Yd8L fee,u)=(None,v) ->forall a,w2n a+8<=scratchStart ->memory v a=memory u a).
{ intros u v fee Mu Eu Fee a Low.
destruct(returning_delegation_fee u v child fee Mu Eu Fee)as(_&_&Keep).
pose proof(proj1 Fr)as Below.
pose proof(proj1(proj2 Fr))as Top;change scratchEnd with 2965299200 in Top.
apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Yd8h copied last child tab key bs tx msg fence first owns P P
M Fr K Ev Slot Msg G Bs Tx Reg Fit Query _ _ _(fun _ H=>H)Run).
- intros s Mem _ _ _ b len a _ _;now rewrite Mem.
- intros u v n Mu Eu _ Charge Before b len a Seen Cell.
specialize(Ranges b len Seen)as(_&_&Limit).
rewrite(FeeKeep u v n Mu Eu Charge a ltac:(destruct Cell;lia));exact(Before b len a Seen Cell).
- intros u v Mu Ku Eu Su Vu Gu Heat Before b len a Seen Cell.
destruct(Yd9o u v child tab key bs tx msg fence first owns Mu Ku Eu Su Vu Gu Bs Tx Reg Fit Query Heat)as(_&_&Keep).
rewrite(Keep a);[exact(Before b len a Seen Cell)|left;exists b,len;exact(conj Seen Cell)].
Qed.
End QcSu.
Module QcSv.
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
Import QlS QcI Qn7 QhH Qar QY Qag Qky QU Qac1 QWJ QacH Qt4 QbF Qap Qbg QaH QQ Qab Qbl Qbs QJ Qac QcSu Qc0 QKN Qaa QN Qaq Qas Qne Qae QcF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YiNZ {F}(gate copied last:state 64 F)child bs pl rows n bo arr tx log buf msg fence first world item key stop:let base:=Ymu world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yah base key stop in
mapped gate ->YH child ->YaT gate bs tx msg fence first base ->Ydf gate child msg ->YbX gate tx world item ->Ycf gate world bs ->reached Yfl gate Ykt copied ->Ya copied(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->Yd8T gate copied key stop ->YaT copied bs tx msg fence first owns ->evaluate(Ykt,copied)=(None,last) ->exists warmed fin,reached Ykt copied Yjm warmed/\evaluate(Yjm,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaT warmed bs tx msg fence first owns/\
YbX warmed tx world item/\Ycf warmed world bs.
Proof.
intros base owns Mg Fr Group Handle Cache Place Where Key Al Gap Copy Gc Rest.
pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YKL gate copied child bs tx msg fence first base key stop Fr Group Handle Copy)as(tab&Ec&Wc&Field).
assert(Slot:Yan copied child 168 tab)by(split;[exact(Ycg copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
assert(Prefix:base(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybq;right;right;right;right;right;auto. }
assert(Reg:base fence(w2n first-w2n fence))by(left;right;auto).
destruct(YiNY copied last child tab key bs tx msg fence first owns
Mc Fr Key Ec Slot Field Gc ltac:(left;left;left;left;left;auto)ltac:(left;left;left;right;auto)
(or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YrX key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&WarmKeep).
exists warmed,fin;split;[exact Warm|split;[exact Tail|split;[exact Eq|split;[exact Kw|split;[exact Gw|]]]]].
pose proof(Yn _ _ _ _ _ _ Where Warm)as Site.
destruct Copy as(Hp&_&Keep).
destruct Group as(h&old&fresh&warm&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
assert(Both:forall b len a,base b len ->YB b len a ->memory warmed a=memory gate a).
{ intros b len a R C;rewrite(WarmKeep b len a(or_introl R)C).
apply Keep;left;pose proof(proj2(proj2(Fit b len R)));unfold YB in C;lia. }
split.
- refine(Yiz gate warmed tx tx world item Cache(N.le_refl _)_(eq_trans(proj2(path_mapped _ _ _ _ Mg Site))(eq_sym(proj2 Mg))) (reached_byte_order _ _ _ _ Site)_).
+exact(proj2(Yal _ _(proj1 decoder_keeps_ws)Yfl gate _ warmed(proj1 Mg)ltac:(vm_compute;reflexivity)Site)).
+intros b len a R C;exact(Both b len a(or_intror R)C).
- destruct Cache as(_& (_&SlotW) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(t&_&_&_&_&E&End&_).
unfold Yj in SlotW;rewrite E in SlotW;injection SlotW as ->.
exists lo,hi;split;[exact Min|].
apply(Yrr gate warmed world bs lo hi(Yx item)Forest E Room).
pose proof(proj1(Fit world 40(or_intror(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Both _ _ a Prefix).
unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QcSv.
Module QcSw.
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
Import QlS QhH QB1 Qar QT Qag QbY Qky QacE Qav QbF QacB Qan QZ Qap Qaj QaH QQ Qa6 Qab Qai Qjz Qga Q5P Qaf Qac6 QJ QaV Qb8 Qac QcSp QcSs QcSt QcSv Qc0 Qaa QN Qi0 Qas QG Qne Qaz QcF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiNa input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YdT child ->YH child ->Yan en child 112 msg ->Ydf en child msg ->YfZ en msg bs ->let builder:=BuilderKeyBuffer buf in
let owns:=Ymu world item bs pl rows n bo arr tx log builder fence first in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yba start world ->YbX en tx world item ->Ycf en world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YaT en bs tx msg fence first owns ->Yak bs tx ->w2n YG<=w2n bs ->Yge en(child+n2w 168)%w ->evaluate(YaI,en)=(Ydy false rv,ended) ->YaT ended bs tx msg fence first owns/\YbX ended tx world item/\Ycf ended world bs.
Proof.
intros D start Sys Visit U P Time Cells Fr Link Handle Inputs builder base Bs Work Cache Place Away Group Order Floor Ord Run.
destruct(YiNX input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item
D Sys Visit U P Time Cells Fr Link Handle Inputs Bs Work Cache Place Away Group Order Floor Ord Run)as(gate&end_&At&Ret&Exit&Hw&G&C&Pl).
change(YaT(Yl ended)bs tx msg fence first base/\
YbX(Yl ended)tx world item/\Ycf(Yl ended)world bs).
rewrite Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
pose proof Handle as(tab&Ev&_).
pose proof(proj2 Link)as Field.
assert(Tm:lower<=clock end_).
{ pose proof(YaO _ _ _ _(Yn _ _ _ _ _ _ Visit At))as R;rewrite Ret in R;cbn[snd]in R;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(left;right;auto).
destruct(YHv gate end_ false rv bs tx msg fence first base Mg G Ret)as[(_&Next&End)|(arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Next&End)].
- exact(YiNS start en gate end_ lower child bs tx msg fence first base rv world item
M(Yae _ _ _ D)U P Root Ev Cells Fr Field(Yn _ _ _ _ _ _ At Next)Reg G C Pl End Tm).
- destruct(YiNZ gate copied last child bs pl rows n bo arr tx log buf msg fence first world item key stop
Mg Fr G Hw C Pl Where K Al Gap Obs Gc Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Cw&Pw).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(YiNW input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item
D Sys Visit Site U P Time Bs Work Cw Pw Away Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gp&Cp&Pp).
pose proof(Yn _ _ _ _ _ _ Site Stores)as Post.
set(owns:=Yah base key stop).
pose proof(Yd8s en post z child bs tx msg fence first owns Me Ev Cells Fr Field Post(or_introl Reg)Gp Done)as Gz.
pose proof Gp as(h&_&_&_&_&_&Max&BT&TF&FM&MF&FH&_).
destruct(evaluate_invariants _ _ _ _ Done)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx ->memory z a=memory post a).
{ intros a _ Bound;change(w2n h<=scratchStart)in Max.
refine(delegated_result_away en child msg a(memory post a)Me Ev Cells Field _ _ post _ z Post eq_refl Done Logic.I).
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite Yq in E by(pose proof(w2n_lt h);lia);lia.
- intros i I E;apply(f_equal w2n)in E.
rewrite Yq in E by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(Yar _ _(proj1 decoder_keeps_ws) (Yoa,post)
(YP _ _(proj1 Me)_ _ Post)ltac:(vm_compute;reflexivity)_ z Done)as Ws.
destruct(YiNR post z tx bs world item Cp Pp ltac:(lia)Dom Byte Ws Keep)as(Cz&Pz).
assert(E:Yl arm=Yl z)by now rewrite Frame,Eq,Back.
refine(YiNS start en arm end_ lower child bs tx msg fence first base rv world item
M(Yae _ _ _ D)U P Root Ev Cells Fr Field(Yn _ _ _ _ _ _ At Next)Reg _ _ _ End Tm).
+change(YaT(Yl arm)bs tx msg fence first base);rewrite E.
exact(YAY z bs tx msg fence first owns base(fun b l O=>or_introl O)Gz).
+change(YbX(Yl arm)tx world item);now rewrite E.
+change(Ycf(Yl arm)world bs);now rewrite E.
Qed.
End QcSw.
Module QcSx.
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
Import QaA QlS Qjp QhH QB1 QY Qky QvW Qbg QD9 QaH QQ QaK Qdj Qe2 Qmi Qab Qbl Qjz Qga QJ Qac Qah QZ6 Q7s Qc0 Qe9 Qaa QN Qae Qbo QcF.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiNb {F}(s t:state 64 F)child msg te bs pl rows n bo arr tx log builder fence first ws item kb:mapped s ->opened_child_layout s child ->Yj s child 112=panSem.Word msg ->Yg1 s msg te ->YfZ s msg bs ->Ydf s child msg ->YcW s bs pl rows n bo arr tx log builder msg fence first ->YbX s tx ws item ->Ycf s ws bs ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yay,s)=(Some(panSem.Return(ValWord child)),t) ->YBS false s s t(ValWord child) \/exists raised dispatch ended finish rv,reached Yay s YaI dispatch/\
evaluate(YaI,dispatch)=(Ydy raised rv,ended) /\
(YBS raised s finish t(ValWord child) /\
(raised=true ->evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t))) /\
Yl finish=Yl ended/\
YbX dispatch tx ws item/\Ycf dispatch ws bs/\
YbG dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first/\
YaT dispatch bs tx msg fence first(Ymu ws item bs pl rows n bo arr tx log builder fence first) /\
YcW dispatch bs pl rows n bo arr tx log builder msg fence first/\
YfZ dispatch msg bs/\Ydf dispatch child msg/\
FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) /\
Yan dispatch child 112 msg/\
exists depth,reached Yay s preparation s/\
reached preparation s YaY depth/\Yy depth=Yy s/\
reached YaY depth YaI dispatch/\
Yy dispatch=Yy s.
Proof.
intros M Layout Link Empty Inputs Handle Group Cache Place Prefix Run.
destruct(Yd9Y s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Outcome)].
{ left;exact Skip. }
right.
pose proof(Yn _ _ _ _ _ _ Prep Visit)as ToDepth.
pose proof(path_mapped _ _ _ _ M ToDepth)as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem.
pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
destruct Layout as(Record&Active&_).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:Yj depth child 112=panSem.Word msg)by(unfold Yj;now rewrite Mem).
assert(Env:Yg1 depth msg te)by(unfold Yg1,Yj in*;now rewrite Mem).
destruct Env as(_&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycg depth child 112 Md Record);[lia|reflexivity]).
destruct(YPE raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(Yn _ _ _ _ _ _ ToDepth At)as Route.
pose proof(path_mapped _ _ _ _ M Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Data:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 M)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&BT&TF&FM&MF&FH&_).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold Yo;rewrite G;exact Ptr.
- intros;now rewrite Data. }
assert(Ws:FLOOKUP(globals dispatch)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by now rewrite G.
destruct(placed_cache_frame s dispatch hp hp tx bs ws item Fr ltac:(lia)Ws Cache Place ltac:(lia))as(Ready&Pl).
pose proof(YiNN s dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp Prefix Fr Ws)as Next.
pose proof(YCg s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as Act.
pose proof(YiNQ dispatch bs pl rows n bo arr tx log builder msg fence first ws item kb Act Next)as Own.
exists raised,dispatch,ended,finish,val;split;[exact Route|split;[exact Eval|split;[exact(conj Exit Outcome)|split;[exact End|]]]].
split;[exact Ready|split;[exact Pl|split;[exact Next|split;[exact Own|split;[exact Act|]]]]].
split;[unfold YfZ,Yj in*;now rewrite Data|split].
- unfold Ydf,Yj in*;now rewrite G,Data.
- split;[now rewrite G|].
split.
+change(Yan(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K).
+exists depth;split;[exact Prep|split;[exact Visit|split;[exact Eq|split;[exact At|]]]].
unfold Yy;now rewrite Data,G.
Qed.
End QcSx.
Module QcSy.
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
Import QaA QlS Qjp QhH QB1 Qar QY QT QbY Qky Qav Qan QZ Qbg Qaj QD9 QQ QaK Qa6 Qe2 Qyp Qmi Qab Qai Qbl QJ Qb8 Qac QcSp Q7s QcSw QcSx Qc0 Qe9 Qaa QN Qi0 Qas QG Qaz QcF.
Open Scope N_scope.
Local Opaque evaluate guestAst. Local Transparent Yh.
Theorem YiNc input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yay s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->lower<=clock t ->opened_child_layout s child ->Yj s child 112=panSem.Word msg ->Yg1 s msg te ->YfZ s msg bs ->Ydf s child msg ->let builder:=BuilderKeyBuffer buf in
let owns:=Ymu ws item bs pl rows n bo arr tx log builder fence first in
YcW s bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yba start ws ->YbX s tx ws item ->Ycf s ws bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yay,s)=(Some(panSem.Return(ValWord child)),t) ->
(evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\
exists finish,YBS true s finish t(ValWord child)) \/exists post,reached Yay s prepared post/\
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\
YaT post bs tx msg fence first owns/\YbX post tx ws item/\Ycf post ws bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0 Run.
assert(M:mapped start).
{ split;[change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Ready:forall finish,memaddrs finish=memaddrs s ->be finish=be s ->YaT finish bs tx msg fence first owns ->YbX finish tx ws item ->Ycf finish ws bs ->YBS false s finish t(ValWord child) ->exists post,reached Yay s prepared post/\
evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),t) /\
YaT post bs tx msg fence first owns/\YbX post tx ws item/\Ycf post ws bs).
{ intros finish Domain Byte G C Pl(post&At&Eq&Ret).
exists post;split;[exact At|split;[exact Ret|]].
assert(Dom:memaddrs post=memaddrs finish)by(now rewrite(proj2(path_mapped _ _ _ _ Ms At)),Domain,(proj2 Ms)).
assert(B:be post=be finish)by(now rewrite(reached_byte_order _ _ _ _ At),Byte).
split;[exact(Yd5Q finish post bs pl rows n bo arr tx log builder msg fence first owns(fun _ _ O=>or_introl O)G Eq Dom B)|].
destruct G as(h&_&_&_&_&_&_&BT&_).
refine(YiNR finish post tx bs ws item C Pl ltac:(lia)Dom B _ _).
- rewrite(f_equal snd Eq:globals post=globals finish);reflexivity.
- intros;rewrite(f_equal fst Eq:memory post=memory finish);reflexivity. }
destruct(YiNb s t child msg te bs pl rows n bo arr tx log builder fence first ws item kb
Ms Layout Link Empty Input Warm Group Cache Place Prefix0 Run)as[Skip|(raised&dispatch&ended&finish&rv&Path&Eval& (Exit&Outcome) &Data&Cached&Pl&_&Own&Active&Args&Handle&Ev&Slot&depth&Prep&ToDepth&Prefix&At&DispatchData)].
- right;exact(Ready s eq_refl eq_refl(YiNQ s bs pl rows n bo arr tx log builder msg fence first ws item kb Group Prefix0)Cache Place Skip).
- destruct raised.
{ left;split;[exact(Outcome eq_refl)|exists finish;exact Exit]. }
right.
pose proof(Yn _ _ _ _ _ _ Visit Path)as Site.
pose proof(path_mapped _ _ _ _ Ms Path)as Md.
pose proof(proj1 Layout)as Record.
assert(Cells:YdT child).
{ apply YkQ;rewrite<-(proj2 Md);apply(Ycg dispatch child _ Md Record);
[lia|reflexivity|lia|reflexivity]. }
assert(U:YD QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YC QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
assert(Ord:Yge dispatch(child+n2w 168)%w).
{ apply(Yug start s depth dispatch lower child _ M(Yae _ _ _ D)U P(Yn _ _ _ _ _ _ Root Prep)ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Layout ToDepth Prefix At).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
destruct(YiNa input ctxt s0 k sys dispatch ended rv lower child bs pl rows n bo arr tx log buf msg fence first ws item
D Sys Site Prior Saved Time Cells Record Slot Handle Args Bs Work Cached Pl Away Own Order Floor Ord Eval)as(G&C&Q).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Byte&_).
refine(Ready finish _ _ _ _ _ Exit).
+change(memaddrs(Yl finish)=memaddrs s);rewrite Data;change(memaddrs ended=memaddrs s).
now rewrite Dom,(proj2 Md),(proj2 Ms).
+change(be(Yl finish)=be s);rewrite Data;change(be ended=be s).
now rewrite Byte,(reached_byte_order _ _ _ _ Path).
+change(YaT(Yl finish)bs tx msg fence first owns);now rewrite Data.
+change(YbX(Yl finish)tx ws item);now rewrite Data.
+change(Ycf(Yl finish)ws bs);now rewrite Data.
Qed.
End QcSy.
Module QcSz.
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
Import QaA QlS Qjp QhH Qcf QB1 Qar QjF QY QT Qky Qan QZ Qbg QD9 QaN QaK Qw3 Qa6 QAI QSV Qe2 Qmi Qai Qg2 Qaf QJ Qb8 Qac QcSp QcSy Qc0 Qb4 Qe9 QgE Qaa QN Qas QVF QG Qaz Qae Qbf Qad QcF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Theorem YiNd input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yay s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->lower<=clock t ->opened_child_layout s child ->Yj s child 112=panSem.Word msg ->Yg1 s msg te ->YfZ s msg bs ->Ydf s child msg ->let builder:=BuilderKeyBuffer buf in
let owns:=Ymu ws item bs pl rows n bo arr tx log builder fence first in
YcW s bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yba start ws ->YbX s tx ws item ->Ycf s ws bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yay,s)=(Some(panSem.Return(ValWord child)),t) ->
(evaluate(preparation,s)=(Some(panSem.Return(ValWord child)),t) /\
exists finish,YBS true s finish t(ValWord child)) \/exists u fin,reached Yay s Yce u/\
evaluate(Yce,u)=(Some(panSem.Return(ValWord child)),fin) /\Yl t=Yl fin/\
YaT u bs tx msg fence first owns/\YbX u tx ws item/\Ycf u ws bs.
Proof.
intros D start Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0 Run.
destruct(YiNc input ctxt s0 k sys s t lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb
D Sys Visit Prior Saved Time Cut Layout Link Empty Input Warm Group Order Floor Bs Work Cache Place Away Prefix0 Run)as[Fail|(post&Ready&Done&Tables&Cached&Pl)].
- now left.
- right.
destruct(YgK _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Done)as(u&fin&Path&Launch&_&End).
destruct(YjU _ _ _ _ _ Path _ _ End)as(z&Back&Final);rewrite Done in Back;injection Back as<-.
exists u,fin;split;[exact Launch|split;[exact End|split;[exact Final|]]].
assert(U:YD QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(P:YC QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Visit Ready))as Site.
pose proof(evaluate_clock _ _ _ _ Done)as Credit.
assert(C:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ybda start post C Site)as(x&en&op&z&out&_&_&_&_&_&_&_&_&After&Prep).
assert(At:reached QG.entry_call start preparation en)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
destruct(Yd9u input ctxt s0 k lower en D U P At ltac:(lia))as(rec&Cur&Bottom&Room).
pose proof(YMT en post(YP _ _ C _ _ At)Prep(strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(YfJ _ _ _ _ _ Path)as(last&Snap&Data).
destruct(YUq post last rec(YP _ _ C _ _ Site)Key Snap)as(G&Keep).
injection Data as Mt Gt.
assert(Gl:globals u=globals post)by congruence.
pose proof Tables as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&_).
assert(Words:forall a,w2n a+8<=w2n hp ->memory u a=memory post a).
{ intros a Bound;rewrite<-Mt;apply Keep;intro Eq;subst a.
rewrite Yq in Bound by lia;change(w2n Yz)with scratchStart in Hi;lia. }
pose proof(YSF _ _ _ _ _ Path _ _(reached_root prepared post))as PathU.
pose proof(YbD _ _ _ _ PathU)as Dom.
pose proof(Qbg.reached_byte_order _ _ _ _ PathU)as Byte.
split.
+refine(YHE post u bs tx msg fence first owns hp hp Tables Hp _ Al(conj(N.le_refl _)Hi)_ _ Dom Byte Words).
*unfold Yo;now rewrite Gl.
*now rewrite Gl.
*now rewrite Gl.
+refine(YiNR post u tx bs ws item Cached Pl ltac:(lia)Dom Byte _ _).
*now rewrite Gl.
*intros;apply Words;lia.
Qed.
End QcSz.
Module QcT0.
Import Qar QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ Qc0 QOW QI7 Qgc Qgn QacJ Qi0 Qga Qaq QCP Qbs QTi.
 
Theorem YiNe input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch block_lookup_tail st ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->YaT st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycz target 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(YaI,dispatch))) ->YaT last bs tx msg fence first owns/\
(forall a,Ykz dispatch msg a ->memory last a=memory st a) /\
(forall a,YNU start bs a ->memory last a=memory st a).
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time.
pose proof(Yn _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(Ypq _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[|split;intros a _;change(memory(Yl last)a=memory st a);now rewrite Eq].
change(YaT(Yl last)bs tx msg fence first owns);rewrite Eq;exact G.
- assert(MarkG:YaT en bs tx msg fence first owns)by(change(YaT(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Yd5M en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
assert(Gw:YaT before bs tx msg fence first owns)by(change(YaT(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(Yn _ _ _ _ _ _ EntryD AtW)as SysW;pose proof(YaO _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd8Z input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first owns Cover rv D Sys SysW U P Gw Floor Read ltac:(lia))as Gt.
split;[change(YaT(Yl last)bs tx msg fence first owns);rewrite Exit;exact Gt|].
assert(Chain:forall a,YHy owns a ->memory done_ a=memory before a ->memory last a=memory st a).
{ intros a Owned W.
change(memory(Yl last)a=memory st a);rewrite Exit;change(memory done_ a=memory st a);rewrite W.
change(memory(Yl before)a=memory st a);rewrite Next;change(memory fin a=memory st a).
rewrite(Kept a Owned);change(memory(Yl en)a=memory st a);now rewrite Entry. }
split.
+intros a Obs;apply Chain.
*exact(proj1(message_external_region en bs tx msg fence first owns a MarkG(Cover _ _(or_intror(conj eq_refl eq_refl))) (YSg _ _ _ Obs))).
*exact(Yd98 input ctxt s0 k sys dispatch before done_ lower bs tx msg fence first owns rv a
D Sys EntryD AtW U P Gw Floor Obs Read ltac:(lia)).
+intros a Older;apply Chain.
*left;exists(n2w 88),(w2n bs+80-88);split.
-- apply Cover;left;left;unfold Ybq;right;right;right;right;right;auto.
-- unfold YB;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd92 _ _ _ Older);pose proof(proj1(proj2 Older));lia.
*pose proof Gw as(hp&old&fresh&warm&Hp&_&Max&BsFit&TxFit&Fence&Message&Header&_).
exact(Yd93 input ctxt s0 k sys before done_ lower hp bs a rv
D Sys SysW U P Hp Max ltac:(lia)Older Read ltac:(lia)).
Qed.
End QcT0.
Module QcT1.
Import Qar QI7 QQD QaA QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbi Qf3 QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX QG Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn QZ Qbj QG Qc6 QdQ QeK QcC.
Local Opaque guestAst Yh.
Import Qem.
Import lemmas.
Import Qav QY QU Qaw Qak QZ Qdl Qc9 QcE QfB QaT Qbi QeL QbC Qft Qf8 QdS Qgb Qbj Qab Qam QcV Qah Qhb Qgm Qg6 Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW QgW Qan Qhu Qhw QaM Qhk Qhq Qcn QhE QhA QhB Qgi QaB QhG Qhx QcO Qg9 QdK Qay QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 Qbz Qfj Qau Qag QhM QbW QeC Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac Qaz QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS Qkn QfX Qao Qco Qcs QdA Qcn Qgc Qgn Qcz Qcy Qj5.
Import alignment.
Import QgN QFI QsV QiQ QZh QOW QAI Qa6 QML QxH QBY Qb7 Qym QgJ Qbm Qc0 QTi QI7 Q7P Q6x Qga QCP Qbs QA4 QacU QZC QcT0.
 
Theorem YiNf input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YaI,dispatch))) ->YaT ex bs tx msg fence first owns ->Yak bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycz target 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaT ef bs tx msg fence first owns/\
(forall a,Ykz dispatch msg a ->memory ef a=memory ex a) /\
(forall a,YNU start bs a ->memory ef a=memory ex a).
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run.
pose proof(Yn _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd9C _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaT mark bs tx msg fence first owns)by(change(YaT(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd5K mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Yc5 mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
set(protected:=fun a=>Ykz dispatch msg a \/YNU start bs a).
assert(Obs:forall a,protected a ->YHy owns a).
{ intros a[Dispatch|Older].
- exact(proj1(message_external_region ex bs tx msg fence first owns a G(Cover _ _(or_intror(conj eq_refl eq_refl))) (YSg _ _ _ Dispatch))).
- left;exists(n2w 88),(w2n bs+80-88);split.
+apply Cover;left;left;unfold Ybq;right;right;right;right;right;auto.
+unfold YB;change(w2n(n2w 88:word 64))with 88.
pose proof(Yd92 _ _ _ Older);pose proof(proj1(proj2 Older));lia. }
assert(Rpair:YaT result bs tx msg fence first owns/\forall a,protected a ->memory result a=memory after a).
{ destruct(Yya _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|intros a _;change(memory(Yl result)a=memory after a);now rewrite Hit].
change(YaT(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaT m bs tx msg fence first owns)by(change(YaT(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
destruct(Yd5K m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Yc5 m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
destruct(YiNe input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(Yn _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb&Earlier).
split;[change(YaT(Yl result)bs tx msg fence first owns);rewrite Final;exact End|].
intros a O;change(memory(Yl result)a=memory after a);rewrite Final;change(memory last a=memory after a).
assert(Preserved:memory last a=memory z a)by(destruct O as[Legacy|Old];[exact(Wb a Legacy)|exact(Earlier a Old)]).
rewrite Preserved,(Wz a(Obs a O)).
change(memory(Yl m)a=memory after a);now rewrite Fm. }
destruct Rpair as(Gr&Wr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&MsgBase&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Lookup;pose proof(Yn _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YYq start lookup next M(Yae _ _ _ D)Root Hn)as An.
destruct(YmG input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yal _ _(proj1 Qc9.block_pointer_after_init) (Yi guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaT lookup bs tx msg fence first owns).
{ apply(YHE result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
destruct(Yd8b lookup codefin bs pl rows n bo arr tx log builder msg fence first owns Cover cv(path_mapped _ _ _ _ M Root)Gl Buf(proj1 Order)(proj2 Order)Code)as(End&Wc).
pose proof(proj2(Yd7s lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ M Root) (Yoe lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)Buf(proj1 Order)(proj2 Order)Code))as CodeOlder.
split;[change(YaT(Yl ef)bs tx msg fence first owns);rewrite Exit;exact End|].
assert(Chain:forall a,protected a ->memory codefin a=memory lookup a ->memory lookup a=memory result a ->memory ef a=memory ex a).
{ intros a KeptWord CodeKeep Keep;change(memory(Yl ef)a=memory ex a);rewrite Exit;change(memory codefin a=memory ex a).
rewrite CodeKeep,Keep,(Wr a KeptWord),(Wa a(Obs a KeptWord));change(memory(Yl mark)a=memory ex a);now rewrite Entry. }
split.
- intros a O;apply Chain;[now left|exact(Wc a(YSg _ _ _ O))|].
destruct O as[(_&Limit)|(High&_)];[apply Old;lia|].
exact(Yd9U input ctxt s0 k(Yi guestFn_ext_code_of)ex result lookup a
D(Yn _ _ _ _ _ _ Sys Site)Matched High).
- intros a Earlier;apply Chain;[now right| |].
+exact(CodeOlder a(Yd92 _ _ _ Earlier) (proj1(proj2 Earlier))).
+apply Old;pose proof(proj1(proj2 Earlier));lia.
Qed.
Theorem YiNg input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YaI,dispatch))) ->YaT ex bs tx msg fence first owns ->Yak bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycz target 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->YaT ef bs tx msg fence first owns/\forall a,Ykz dispatch msg a ->memory ef a=memory ex a.
Proof.
intros D start Sys At Site U P Time Group Order Floor Key Fit Query Run.
destruct(YiNf input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first owns Cover
D Sys At Site U P Time Group Order Floor Key Fit Query Run)as(Final&Keep&_).
exact(conj Final Keep).
Qed.
End QcT1.
Module QcT2.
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
Import Qb3 QlS QhH Qar QT QU QTi QZC Qan Qa6 Qai Qga QJ QaV Qb8 QaA QcI QcSf QcSq QcSj Qc0 Qaa QN Qaq Qas QG Qaz Qbq QcF QcSr QcT1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Theorem YiNh input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
(forall b len,YnZ world item b len ->owns b len) ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YaI,dispatch))) ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yak bs tx ->w2n YG<=w2n bs ->Yba start world ->YbX ex tx world item ->Ycf ex world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YaT ex bs tx msg fence first owns ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycz target 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->YaT ef bs tx msg fence first owns/\
(forall a,Ykz dispatch msg a ->memory ef a=memory ex a) /\
YbX ef tx world item/\Ycf ef world bs.
Proof.
intros D start builder Reg Incl At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Room Q Run.
pose proof Order as(Lo&EndTx).
destruct(YiNg input ctxt s0 k sys dispatch ex ef target ev lower bs pl rows n bo arr tx log builder msg fence first owns
Reg D At Site Visit U P Time Group Order Floor Key Room Q Run)as(Post&Keep).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Hit.
pose proof(YaO _ _ _ _ Visit)as T;rewrite Run in T;cbn[snd]in T.
pose proof(YiNT ex bs pl rows n bo arr tx log buf msg fence first owns Reg Group)as Layout.
destruct(YiNG input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev owns Incl
D At Hit U P ltac:(lia)Bs Lo EndTx Work Cached Placed Gap Layout Key(or_intror(conj Room Q))Run)as(_&Ready).
exact(conj Post(conj Keep Ready)).
Qed.
Theorem YiNi input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let owns:=Ymu world item bs pl rows n bo arr tx log builder fence first in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch(Yi guestFn_ext_code_of)ex ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YaI,dispatch))) ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yak bs tx ->w2n YG<=w2n bs ->Yba start world ->YbX ex tx world item ->Ycf ex world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YaT ex bs tx msg fence first owns ->Ya ex(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->evaluate(Yi guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->YaT ef bs tx msg fence first owns/\
(forall a,Ykz dispatch msg a ->memory ef a=memory ex a) /\
YbX ef tx world item/\Ycf ef world bs.
Proof.
intros D start builder owns At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Low High Run.
pose proof Order as(Lo&EndTx).
pose proof(w2n_lt tx)as Bound.
assert(Q:forall a,Ycz target 20 a ->exists b len,owns b len/\YB b len a).
{ intros a A.
destruct(Yxw bs pl rows n log bo arr builder tx target 20 Low High ltac:(lia)a A)as(b&len&R&C).
exists b,len;exact(conj(or_introl(or_introl R))C). }
exact(YiNh input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev owns
D(fun _ _ O=>or_introl O) (fun _ _ O=>or_intror O)At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key ltac:(lia)Q Run).
Qed.
End QcT2.
Module QcT3.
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
Import QlS QhH Qar QT QU QWJ QacH QbF Qan Qaj QQ Qa6 Qab Qai Qga Qac6 QJ Qb8 Qac QcSr Qc0 Qaa QN Qas QG QCe Qaz QcF QcSs QcT2.
Open Scope N_scope.
Local Opaque evaluate guestAst.
 
Theorem YiNj input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch Yjm warmed ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YaI,dispatch))) ->let builder:=BuilderKeyBuffer buf in
let base:=Ymu world item bs pl rows n bo arr tx log builder fence first in
let owns:=Yah base key stop in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yba start world ->YbX warmed tx world item ->Ycf warmed world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YaT warmed bs tx msg fence first owns ->Yak bs tx ->w2n YG<=w2n bs ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yjm,warmed)=(None,fin) ->exists post last,reached Yjm warmed Yoa post/\evaluate(Yoa,post)=(None,last) /\Yl fin=Yl last/\
YaT post bs tx msg fence first owns/\YbX post tx world item/\Ycf post world bs.
Proof.
intros D start Sys Active At U P Time builder base owns Bs Work Cache Place Away G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root Yjm warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBG _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(YiNh input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item key val owns
D(fun _ _ O=>or_introl(or_introl O)) (fun _ _ O=>or_introl(or_intror O))Sys Active(Yn _ _ _ _ _ _ At Entry)U P Time Bs Order Floor Work Cache Place Away G eq_refl
ltac:(pose proof(w2n_lt stop);lia) (YrX key stop base Al Gap)Call)as(End&_&Ready)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End Ready)]]].
Qed.
End QcT3.
Module QcT4.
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
Import QlS QhH QB1 Qar QY QT Qag QbY Qky QU QTi Qnm QBc Qcc Q6s Qan QZ Qap Qaj QaH QQ Qa6 Qab Qai Qjz Qga Qaf QJ Qb8 Qac QcSr Qc0 QKN Qaa QN Qaq Qi0 Qas QG Qaz Qof QMr QcF QcSt QcT2.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yh.
 
Theorem YiNk input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YaI,en))) ->YdT child ->YH child ->Yan en child 112 msg ->Ydf en child msg ->YfZ en msg bs ->let builder:=BuilderKeyBuffer buf in
let owns:=Ymu world item bs pl rows n bo arr tx log builder fence first in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yba start world ->YbX en tx world item ->Ycf en world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YaT en bs tx msg fence first owns ->Yak bs tx ->w2n YG<=w2n bs ->Yge en(child+n2w 168)%w ->evaluate(YaI,en)=(Ydy false rv,ended) ->exists gate z,reached YaI en Yfl gate/\
evaluate(Yfl,gate)=(Some(panSem.Return rv),z) /\Yl ended=Yl z/\
Ydf gate child msg/\YaT gate bs tx msg fence first owns/\
YbX gate tx world item/\Ycf gate world bs.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs builder owns Bs Work Cache Place Gap Group Order Floor Ord Run.
assert(M:mapped start).
{ split;[change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Visit))as Me.
destruct(YEq false _ _ en ended child msg rv(reached_root _ _)
(proj1 Me)Ev Link(YEL en msg bs Inputs)Run)as(site&last&target&At&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_).
rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me At)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some(
[(strlit "addr",One)],(Yi guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "recipient")](local_tail YGA),site)=(Ydy false rv,last))in Eval.
destruct(YEN false YaI en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (YhT(strlit "ext_code_of")eq_refl)At Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Prefix:Yl ex=Yl en)by now rewrite Frame,Eq.
assert(Gx:YaT ex bs tx msg fence first owns)by(change(YaT(Yl ex)bs tx msg fence first owns);rewrite Prefix;exact Group).
assert(Cx:YbX ex tx world item)by(change(YbX(Yl ex)tx world item);rewrite Prefix;exact Cache).
assert(Px:Ycf ex world bs)by(change(Ycf(Yl ex)world bs);rewrite Prefix;exact Place).
pose proof Group as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
destruct(YiNi input ctxt s0 k sys en ex ef lower bs pl rows n bo arr tx log buf msg fence first world item ptr val
D Sys Visit AtEx Prior Saved Time Bs Order Floor Work Cx Px Gap Gx Arg ltac:(unfold sourceBase in Low;lia)ltac:(lia)Call)as(Ge&Word&Ce&Pe).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
destruct(YJQ _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail)as(gate&z&Gate&_&Gp&R&Z).
assert(Obs:forall a,Ykz en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydf gate child msg).
{ exists tab;split.
- rewrite(proj2(Yal _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Gate));exact Ev.
- split;unfold Yj;rewrite Obs;try assumption.
+right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists gate,z;split;[exact Gate|split;[exact R|split;[now rewrite Final,Exit|split;[exact Handle|]]]].
assert(E:Yl gate=Yl ef)by now rewrite Gp,FramePost.
change(YaT(Yl gate)bs tx msg fence first owns/\
YbX(Yl gate)tx world item/\Ycf(Yl gate)world bs).
rewrite E;exact(conj Ge(conj Ce Pe)).
Qed.
End QcT4.
Module QcT5.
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
Import QlS QhH QB1 Qar QT Qag QbY Qky QacE Qav QbF QacB Qan QZ Qap Qaj QaH QQ Qa6 Qab Qai Qjz Qga Q5P Qaf Qac6 QJ QaV Qb8 Qac QcSp QcSs QcSt QcSv Qc0 Qaa QN Qi0 Qas QG Qne Qaz QcF QcSw QcT3 QcT4.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Theorem YiNl input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YaI,en))) ->YdT child ->YH child ->Yan en child 112 msg ->Ydf en child msg ->YfZ en msg bs ->let builder:=BuilderKeyBuffer buf in
let owns:=Ymu world item bs pl rows n bo arr tx log builder fence first in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yba start world ->YbX en tx world item ->Ycf en world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YaT en bs tx msg fence first owns ->Yak bs tx ->w2n YG<=w2n bs ->Yge en(child+n2w 168)%w ->evaluate(YaI,en)=(Ydy false rv,ended) ->YaT ended bs tx msg fence first owns/\YbX ended tx world item/\Ycf ended world bs.
Proof.
intros D start Sys Visit U P Time Cells Fr Link Handle Inputs builder base Bs Work Cache Place Away Group Order Floor Ord Run.
destruct(YiNk input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item
D Sys Visit U P Time Cells Fr Link Handle Inputs Bs Work Cache Place Away Group Order Floor Ord Run)as(gate&end_&At&Ret&Exit&Hw&G&C&Pl).
change(YaT(Yl ended)bs tx msg fence first base/\
YbX(Yl ended)tx world item/\Ycf(Yl ended)world bs).
rewrite Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mg.
pose proof Handle as(tab&Ev&_).
pose proof(proj2 Link)as Field.
assert(Tm:lower<=clock end_).
{ pose proof(YaO _ _ _ _ At)as R;rewrite Ret in R;cbn[snd]in R;lia. }
assert(Reg:base fence(w2n first-w2n fence))by(left;right;auto).
destruct(YHv gate end_ false rv bs tx msg fence first base Mg G Ret)as[(_&Next&End)|(arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Next&End)].
- exact(YiNS start en gate end_ lower child bs tx msg fence first base rv world item
M(Yae _ _ _ D)U P Root Ev Cells Fr Field(Yn _ _ _ _ _ _ At Next)Reg G C Pl End Tm).
- destruct(YiNZ gate copied last child bs pl rows n bo arr tx log buf msg fence first world item key stop
Mg Fr G Hw C Pl Where K Al Gap Obs Gc Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Cw&Pw).
pose proof(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ Where Warm))as Site.
destruct(YiNj input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item
D Sys Visit Site U P Time Bs Work Cw Pw Away Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gp&Cp&Pp).
pose proof(Yn _ _ _ _ _ _ Site Stores)as Post.
set(owns:=Yah base key stop).
pose proof(Yd8s en post z child bs tx msg fence first owns Me Ev Cells Fr Field Post(or_introl Reg)Gp Done)as Gz.
pose proof Gp as(h&_&_&_&_&_&Max&BT&TF&FM&MF&FH&_).
destruct(evaluate_invariants _ _ _ _ Done)as(Dom&_&Byte&_).
assert(Keep:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx ->memory z a=memory post a).
{ intros a _ Bound;change(w2n h<=scratchStart)in Max.
refine(delegated_result_away en child msg a(memory post a)Me Ev Cells Field _ _ post _ z Post eq_refl Done Logic.I).
- intros i I E;apply(f_equal w2n)in E;cbn[List.In]in I.
rewrite Yq in E by(pose proof(w2n_lt h);lia);lia.
- intros i I E;apply(f_equal w2n)in E.
rewrite Yq in E by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(Yar _ _(proj1 decoder_keeps_ws) (Yoa,post)
(YP _ _(proj1 Me)_ _ Post)ltac:(vm_compute;reflexivity)_ z Done)as Ws.
destruct(YiNR post z tx bs world item Cp Pp ltac:(lia)Dom Byte Ws Keep)as(Cz&Pz).
assert(E:Yl arm=Yl z)by now rewrite Frame,Eq,Back.
refine(YiNS start en arm end_ lower child bs tx msg fence first base rv world item
M(Yae _ _ _ D)U P Root Ev Cells Fr Field(Yn _ _ _ _ _ _ At Next)Reg _ _ _ End Tm).
+change(YaT(Yl arm)bs tx msg fence first base);rewrite E.
exact(YAY z bs tx msg fence first owns base(fun b l O=>or_introl O)Gz).
+change(YbX(Yl arm)tx world item);now rewrite E.
+change(Ycf(Yl arm)world bs);now rewrite E.
Qed.
End QcT5.
Module QcT6.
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
Import QaA QlS QhH QT QZ QbD QaF Qaj Qiz QbG QYU QQ QaK QAI Qab Qai QbnP Qeg Q5P QJ Qac QcSp Qc0 QbnD Qb4 Qaa QN QG Qgx Qae QcF.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yh.
Theorem YiNm input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yce s ->lower<=clock s ->YF s child ->YaT s bs tx msg fence first(Ymu ws item bs pl rows n bo arr tx log builder fence first) ->YjR s child ->Ycf s ws bs ->YbX s tx ws item ->evaluate(Yce,s)=(Some(panSem.Return(ValWord child)),t) ->exists en mid rv head last out,reached Yce s(Yi guestFn_frame_start)en/\
evaluate(Yi guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\
reached Yce s driver head/\
evaluate(driver,head)=(Some(panSem.Return out),last) /\Yl t=Yl last/\
YaT head bs tx msg fence first(Ymu ws item bs pl rows n bo arr tx log builder fence first) /\
YbX head tx ws item/\Ycf head ws bs.
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache Run.
set(owns:=Ymu ws item bs pl rows n bo arr tx log builder fence first).
assert(Tables:YcW s bs pl rows n bo arr tx log builder msg fence first).
{ exact(YAY s bs tx msg fence first owns(YS bs pl rows n bo arr tx log builder fence first)(fun _ _ W=>or_introl W)Own). }
destruct(YdAJ input ctxt s0 k lower s t child bs pl rows n bo arr tx log builder msg fence first
D Prior Saved Site Time Active Tables Run)as(en&mid&rv&head&last&out&Entry&Start&Body&Driver&Head&Drive&End&Live).
destruct(YWD input ctxt s0 k lower s child D Prior Saved Site Time Active)as(rec&Frame&Cur&Floor&Gap).
assert(Map:mapped start).
{ split;[change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D)|change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ _ D)]. }
pose proof(Yn _ _ _ _ _ _ Site Entry)as At.
assert(Empty:Ybh en).
{ exact(Yez input ctxt s0 k QG.entry_call(Yi guestFn_frame_start)en(strlit "evm_empty")D At ltac:(cbn;auto)). }
pose proof(f_equal(@globals _ _)Start:globals en=globals s)as Gl.
assert(Ev:YF en child)by(unfold YF;now rewrite Gl).
assert(Rec:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl.
assert(Q:YjR en child)by(change(YjR(Yl en)child);now rewrite Start).
pose proof Own as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&_).
assert(Bound:w2n tx<=scratchStart)by(change(w2n hp<=scratchStart)in Hi;lia).
pose proof(path_mapped _ _ _ _ Map At)as M.
destruct(Yh0u en mid child rec rv tx ws item
M Empty Ev Rec Frame Floor Gap Q Bound(Yh0b s en tx ws item Start Cache)Body)as(Cached&_&Words).
exists en,mid,rv,head,last,out;split;[exact Entry|split;[exact Body|split;[exact Driver|split;[exact Drive|split;[exact End|]]]]].
change(YaT(Yl head)bs tx msg fence first owns/\
YbX(Yl head)tx ws item/\Ycf(Yl head)ws bs).
rewrite Head.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Ge:YaT en bs tx msg fence first owns)by(change(YaT(Yl en)bs tx msg fence first owns);rewrite Start;exact Own).
assert(He:Yo en hp)by(unfold Yo;rewrite Gl;exact Hp).
split.
- destruct(YdAH en mid child rec rv M Empty Ev Rec Frame Gap Q Body)as(Keys&Keep).
change(YaT mid bs tx msg fence first owns).
apply(YHE en mid bs tx msg fence first owns hp hp Ge He);try assumption.
+unfold Yo;rewrite Keys by(cbn;tauto);exact He.
+lia.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros a Limit;apply Keep;destruct Frame as(_&Top&_);change(w2n child+280<=2965299200)in Top.
change(w2n hp<=scratchStart)in Hi;split.
*intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
*intro Eq;subst a;rewrite Yq in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[exact Cached|].
assert(Pe:Ycf en ws bs)by(change(Ycf(Yl en)ws bs);now rewrite Start).
pose proof(Yh0b s en tx ws item Start Cache)as Ce.
refine(proj2(YiNR en mid tx bs ws item Ce Pe ltac:(lia)Dom Byte _(fun a _=>Words a))).
now rewrite(proj1 Cached),(proj1 Ce).
Qed.
End QcT6.
Module QcT7.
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
Import QlS QcI Qjp QhH QfM Q8N Qar Qxq QbV Qb37 QaD Qcg Qfm QcKZ QHx Qid Qct Qaq Qas Qae Qa3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst.
 
Theorem YiNn {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first
ws item kb address:let s:=Yc0 head in
Yne s ->YIA head ->
(forall b len,YZ item b len ->w2n b+len<=w2n tx) ->YbG s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ycf s ws bs ->Yto bs tx msg item ->
(forall b len,YZ item b len ->YV log YJ b len) ->w2n log<=w2n tx ->YjM s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->forall ev rec tail,YaM s ev rec tail ->YfG bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail).
Proof.
intros s Root Fields Bound Prefix Place New Journal End(prior&State&Floor)ev rec tail Chain.
assert(Before:forall w q,YaC s w q ->forall b len,YZ q b len ->w2n b+len<=w2n tx).
{ intros w q Live b len Seg.
destruct(live_cache_unique s ws item w q(proj1 Prefix)Live)as(-> & ->).
exact(Bound b len Seg). }
split.
- exists ws,item;refine(conj New(conj Place(conj(proj1 Prefix)_))).
exact(YEW _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix).
- split;[intros w q Live;destruct(live_cache_unique s ws item w q(proj1 Prefix)Live)as(-> & ->);exact Journal|].
split.
+intros _ w q Live p r I b len Rel.
pose proof(Yi1X head b Root Fields ev rec tail Chain p r I b len Rel);lia.
+exists address,(w2n tx),prior;refine(conj(N.le_refl _)(conj State(conj Floor _))).
intros h q Top ReadyQ Reg b len c k[(_&p&r&I&Rel)|(Above&w&it&Live&Seg)]S.
*pose proof(Yi1X head b Root Fields ev rec tail Chain p r I b len Rel);lia.
*pose proof(Before w it Live b len Seg);lia.
Qed.
Theorem YiNo {F}(old head:state 64 F)bs pl rows n bo arr tx log buf msg fence first
ws item kb hp oldTx oldMsg address:let s:=Yc0 head in
Yne s ->YIA head ->YaC old ws item ->Yo old hp ->w2n hp<=w2n tx ->YbG s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ycf s ws bs ->Yto bs oldTx oldMsg item ->
(forall b len,YZ item b len ->YV log YJ b len) ->w2n log<=w2n tx ->YjM s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->forall ev rec tail,YaM s ev rec tail ->YfG bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail).
Proof.
intros s Root Fields(top&H&_&_&Low&Ready)Ptr Early Prefix Place Gaps Journal End
Live ev rec tail Chain.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
pose proof Prefix as(_&_&_&_&_&_&_& (_&_&_&_&TF&FM&_) &_).
pose proof(Yi1U old hp bs oldTx oldMsg tx msg item Gaps(proj2(proj2(proj2(proj2 Ready))))Early ltac:(lia))as New.
refine(YiNn head bs pl rows n bo arr tx log buf msg fence first ws item kb address
Root Fields _ Prefix Place New Journal End Live ev rec tail Chain).
intros b len Seg.
pose proof(Yk3 old hp ws item Low Ready b len(or_intror Seg))as(_&_&Fit);lia.
Qed.
End QcT7.
Module QcT8.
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
Import QlS QcI Qjp QhH Qar QY QNT Qa6 Qcg Qc0 Qaq Qas Qaz Qcj QcF.
Open Scope N_scope.
Lemma YiNp {F}(head:state 64 F)world item kb bs pl rows n bo arr tx log buf msg fence first:let builder:=BuilderKeyBuffer buf in
let s:=Yc0 head in
YaT head bs tx msg fence first(Ymu world item bs pl rows n bo arr tx log builder fence first) ->YbX head tx world item ->Ycf head world bs ->sourceBase<=w2n world ->w2n kb+32<=w2n world ->Yak bs tx ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YbG s world item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder s Group Cache Place Base Small(Lo&Hi)Gap.
assert(Post:YaT s bs tx msg fence first(Ymu world item bs pl rows n bo arr tx log builder fence first)).
{ exact(Yd5Q head s bs pl rows n bo arr tx log builder msg fence first _(fun _ _ W=>or_introl W)Group eq_refl eq_refl eq_refl). }
pose proof Post as(h&old&fresh&warm&Ptr&Al&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&Wr&G&ND&Bounds).
pose proof Cache as(_& (_&Slot) &_&Room&R).
destruct Place as(_&_&_&tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
apply(YPq s world item kb bs pl rows n bo arr tx log builder msg fence first).
- exists h;refine(conj Ptr(conj Al(conj Cap(conj Base _)))).
exact(Yiz head s tx h world item Cache ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- intros b len J;unfold YV;destruct J as[(-> & ->)|Seg];[lia|].
pose proof(Gap b len Seg);lia.
- intros b len J;unfold YV;destruct J as[(-> & ->)|Seg];[lia|].
pose proof(Yt4 head tx item b len(YaQ _ _ _ R)Seg);lia.
- exists h,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj _(conj ND Bounds))))))))))))))).
split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(Ready&Apart).
exact(conj(YaQ _ _ _ Ready)Apart).
Qed.
End QcT8.
Module QcT9.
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
Import QbA QlS QhH Q8N Qar Qxq QbV QaD Qa6 Qcg Qfm Qid QcT7 QcT8 Qc0 Qct Qaq Qas Qaz QcF.
Open Scope N_scope.
Import ListNotations.
Theorem YiNq {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first world item address:let s:=Yc0 head in
Yne s ->YIA head ->YaT head bs tx msg fence first(Ymu world item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) ->YbX head tx world item ->Ycf head world bs ->sourceBase<=w2n world ->Yak bs tx ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->Yto bs tx msg item ->
(forall b len,YZ item b len ->YV log YJ b len) ->w2n log<=w2n tx ->YjM s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->forall ev rec tail,YaM s ev rec tail ->YfG bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail).
Proof.
intros s Root Fields Group Cache Place Base Order Gap Records Journal End Live ev rec tail Chain.
pose proof(YiNp head world item(n2w 0)bs pl rows n bo arr tx log buf msg fence first
Group Cache Place Base ltac:(change(0+32<=w2n world);unfold sourceBase in Base;lia)Order Gap)as Prefix.
refine(YiNn head bs pl rows n bo arr tx log buf msg fence first world item(n2w 0)address
Root Fields _ Prefix _ Records Journal End Live ev rec tail Chain).
- intros b len Seg;exact(proj2(Yde head tx item b len(proj2(proj2(proj2(proj2 Cache))))Seg)).
- exact Place.
Qed.
End QcT9.
Module QcTA.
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
Import QlS QhH Qp6 Q8N Qar QY QbV QaF QaD QaK Qa6 Qcg Qai Qeg QJ Qac Qfm QcT6 Qid QcT9 Qc0 Qb4 Qct QN Qb52 Qaq Qas QG QcF.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Theorem YiNr input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf msg fence first ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yce s ->lower<=clock s ->YF s child ->YaT s bs tx msg fence first(Ymu ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) ->YjR s child ->Ycf s ws bs ->YbX s tx ws item ->evaluate(Yce,s)=(Some(panSem.Return(ValWord child)),t) ->sourceBase<=w2n ws ->Yak bs tx ->Yto bs tx msg item ->
(forall b len,YZ item b len ->YV log YJ b len) ->exists head last out,reached Yce s driver head/\
evaluate(driver,head)=(Some(panSem.Return out),last) /\Yl t=Yl last/\
YbX head tx ws item/\
forall address,YGp head tx log address ->Yne(Yc0 head) ->YIA head ->forall ev rec tail,YaM(Yc0 head)ev rec tail ->YfG bs pl rows n bo arr tx log buf msg fence first(Yc0 head)((ev,rec)::tail).
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache Run Base Order Gaps Journal.
destruct(YiNm input ctxt s0 k lower s t child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item
D Prior Saved Site Time Active Own Quiet Place Cache Run)as(en&mid&rv&head&last&out&Entry&Body&Driver&Drive&End&Group&Cached&Pl).
exists head,last,out;split;[exact Driver|split;[exact Drive|split;[exact End|split;[exact Cached|]]]].
intros address Seed Root Fields ev rec tail Chain.
pose proof Cached as(_& (_&Slot) &_&Room&_).
pose proof Pl as(_&_&_&tab&_&_&_&_&Eq&Before&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(Yew3 bs pl rows n bo arr tx log buf address msg fence first(w2n tx)head _
Group(fun _ _ H=>or_introl H)ltac:(lia)Seed)as Live.
pose proof(proj1(proj2(proj2 Seed)))as Log.
exact(YiNq head bs pl rows n bo arr tx log buf msg fence first ws item address
Root Fields Group Cached Pl Base Order(fun b len Seg=>proj1(Gaps b len Seg))Gaps Journal ltac:(lia)
(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n tx)head(Yc0 head)eq_refl Live)ev rec tail Chain).
Qed.
End QcTA.
Module QcTB.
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
Import Qeb Qb1 QgJ QgN QiS QbA Qb3 Qcy QbT Qbd QbP Qar Qez QsO Qd8 Qjs Qob Qau5 QauE QauD QsG Qau6 Qhz Qq7 QauC Qfd QY QT Qag QU QdW Qan Qcm Qaj QCn QQ Qcz Qbb Qa9 QrH Qab Qai Qbs Qem Qaf QJ Qac QwC Qaa QN Qaq Qas QG Qaz QaQ Qae Qa3 Qbq QaW Qcj Qgc Qad Qgn.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiNs {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor area:let builder:=BuilderKeyBuffer buf in
mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor area ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yz ->memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->Ya1 t bs pl rows n bo arr tx log builder/\
Yn6 t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder M Group(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold Yo in H,OldHp;rewrite OldHp in H;injection H as<-.
pose proof Group as(h&old&fresh&Ptr&_&_&BsEnd&TxEnd&_&_&_&_&_&Gr&Range).
unfold Yo in Ptr;rewrite OldHp in Ptr;injection Ptr as<-.
assert(Region:Ydo(Ybq bs pl rows n log bo arr builder tx)tx bs 80)by(left;left;auto).
pose proof(proj1(Range bs 80 Region))as BsLow.
assert(TxLow:88<=w2n tx).
{ exact(proj1(Range tx 72 ltac:(right;auto))). }
assert(HighWords:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a L R;apply Words;lia).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by(apply Names;left;reflexivity).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(apply Names;right;left;reflexivity).
assert(DirectoryKeep:forall b len,Yen s hp directory parts records zones b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len Part a(Lo&End).
destruct(Ynk s hp directory parts records zones Dir b len Part)as(Begin&_&Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Names;right;right;right;left;reflexivity).
split.
- exact(Yd4u s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+refine(Yps s t hp top directory parts parts records zones Dir M Dom Byte NewHp(proj1 Span)(or_introl eq_refl)_ _).
*apply Names;right;right;left;reflexivity.
*exact DirectoryKeep.
+split.
*refine(proj1(YeDk s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones
Snap(Y26 _ _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- split;[exact Dom|intros a(L&R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg(Lo&End).
destruct(proj1(proj1 All r Mem))as(Base&Width&Wide&Live).
destruct(Yhi _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia.
*split.
-- exact(YeF8 s t bs pl rows n bo arr tx log builder hp top buf parts records zones
Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Block&Tx&Full&_).
destruct(Ix hp os fs OldHp Block Tx Full)as(index&Global&_&_&Ready&_).
apply(Yhb3 s t hp top directory parts parts records zones area index
Dir Reads DirectoryKeep Global IndexName Ready).
pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes index)_ Content(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg(Lo&End).
destruct(Yhi _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Max).
apply Words;lia.
Qed.
Theorem YiNt {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor(in_block:bool)row tab key value ret(external:word 64->N->Prop)area:let builder:=BuilderKeyBuffer buf in
let owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx in
Ya1 s bs pl rows n bo arr tx log builder ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor area ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s h owns(old++fresh) ->forall a,Ycz key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yx q<>tab/\YZ q b len) /\YB b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->
(forall h old fresh,Yo s h ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->List.Forall2(YaR s tx)tx_rows fresh ->YdQ s h owns(old++fresh) ->forall item,List.In item(old++fresh) ->Yaw external item) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yn6 t bs pl rows n bo arr tx log buf cell directory floor area/\
(forall b len a,external b len ->YB b len a ->memory t a=memory s a).
Proof.
intros builder owns Group(hp&parts&records&zones&Dir&Snap&Index&Floor&Bound&Regions&Reads)Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h&old&fresh&Ptr&_&_&BsFit&TxFit&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
destruct Snap as(os&fs&B&Y&Gr&Sep).
destruct(YeDZ s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot
M T K V Fit Query(ExtBounds hp(proj1 Dir))ExtApart
ltac:(intros xs ys B' Y' Gr';destruct(Yp3 s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep)Run)as(top&more&Grow&Progress&Final&Tables&Retains&Keep&DirKeep).
destruct(YeDq s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index(proj1 Progress)Run)as(Index' &h&dest&index&OldHp&NewHp&Name&Same&Old&New).
unfold Yo in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as<-.
rewrite(proj1 Final)in NewHp;injection NewHp as<-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(YeBl hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(YeFW hp parts records zones more records zones bs tx buf cell Progress
ltac:(lia)TxFit ltac:(lia)ltac:(lia)ltac:(lia)Regions).
- apply(Yhb3 s t hp top directory parts more records zones area index
Dir Reads(fun b len D a C=>DirKeep b len a D C)Name Same Old New).
Qed.
Theorem YiNu {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:let builder:=BuilderKeyBuffer buf in
let addr:=YE bs in
mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor area ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(YdZ 40 "k",s)=(None,t) ->Ya1 t bs pl rows n bo arr tx log builder/\
Yn6 t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder addr M Group Catalog Cell Buf Key Addr Run.
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybn s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Ylk s t 40 "k" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(change(Ya1(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
set(owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,Ycz addr(record_key_size row)a ->exists b len,owns b len/\YB b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YB;rewrite(YnA addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
pose proof(YXk s en bs pl rows n bo arr tx log buf cell directory floor area Entry Catalog)as Before.
pose proof(proj1(Yd0S en fin bs pl rows n bo arr tx log builder false row _ addr(n2w 1)rv
Ge Member Se Me T K V Fit Query Body))as Updated.
destruct(YiNt en fin bs pl rows n bo arr tx log buf cell directory floor
false row(Yx item)addr(n2w 1)rv(fun _ _=>False)area Ge Before Cell Buf ltac:(change(w2n addr+52<=w2n tx);lia)Member Se Me T K V Fit
ltac:(intros h os fs Bo Tx All a Q;destruct(Query a Q)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W))ltac:(intros;contradiction)ltac:(intros h os fs H Bo Tx All r I b l c k FalsePiece;contradiction)Body)as(Final&_).
split.
- change(Ya1(Yl t)bs pl rows n bo arr tx log builder);now rewrite Exit.
- exact(YXk fin t bs pl rows n bo arr tx log buf cell directory floor area Exit Final).
Qed.
Lemma YiNv {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area:let builder:=BuilderKeyBuffer buf in
let key:=YE bs in
mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor area ->w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->w2n key+64<=w2n arr+128 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n key)52 ->Ya1 t bs pl rows n bo arr tx log builder/\
Yn6 t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros builder key M Group(hp&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Low End Early Globals Domain Byte Around.
pose proof Group as(h&old&fresh&Ptr&_&_&_&TxFit&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
pose proof Regions as(_&_&_&_&Covered&Disjoint).
assert(DirKeep:forall b len,Yen s hp directory parts records zones b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len D a(L&H).
pose proof(YCc s hp directory parts records zones key 52(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered(proj1 Disjoint) (proj2 Disjoint)b len D)as Away.
apply Around;destruct Away;lia. }
split;[exact(Y4O s t bs pl rows n bo arr tx log builder Group Low End Globals Domain Byte Around)|].
exists hp,parts,records,zones;split.
- exact(YeBx s t hp directory parts records zones key M Dir Globals Domain Byte Around Covered Disjoint).
- split;[exact(YeC7 s t hp bs pl rows n bo arr tx log builder parts records zones Snap Low End TxFit Domain Byte Around)|].
split;[exact(YeDn s t bs pl rows n bo arr tx log builder buf parts records zones Low End Early Group Ix Globals Domain Byte Around)|].
split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Full&_).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Full)as(item&Name&_&Order&Ready&_).
refine(Yhb3 s t hp hp directory parts parts records zones area item
Dir Reads DirKeep Name ltac:(now rewrite Globals)Ready _).
pose proof Ready as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfL s t hp hp _ _ _(table_lanes item)_ Content(N.le_refl _)Width eq_refl Domain Byte).
intros b len a Seg(Lo&Hi);pose proof(Yde s hp item b len Ready Seg)as(L&H).
apply Around;right;lia.
Qed.
Theorem YiNw input ctxt s0 k out s t rv
bs pl rows n bo arr tx log buf cell directory floor area:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_get_code)s ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(Yi guestFn_get_code,s)=(Some(panSem.Return rv),t) ->Ya1 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Yn6 t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros Cell Buf Early End D start Out Site Group Catalog Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
destruct(Yo7 input ctxt s0 k out _ s D Out Site)as(owner&Bs&Sk).
pose proof Group as(h&old&fresh&Ptr&A&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Yvg input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(YeDX s t(YE bs)rv Ms Sk Fit Run)as[(Data&Domain&Byte)|(u&mid&At&Key&Globals&Domain&Byte&Around&Mark&Final&DomainFinal&ByteFinal)].
- exact(YiNv s t bs pl rows n bo arr tx log buf cell directory floor area
Ms Group Catalog ltac:(lia)ltac:(lia)Early(f_equal snd Data)Domain Byte(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- destruct(YiNv s u bs pl rows n bo arr tx log buf cell directory floor area
Ms Group Catalog ltac:(lia)ltac:(lia)Early Globals Domain Byte Around)as(Gr&Before).
pose proof(path_mapped _ _ _ _ Ms At)as Mu.
destruct(YiNu u mid bs pl rows n bo arr tx log buf cell directory floor area
Mu Gr Before Cell Buf ltac:(lia)Key Mark)as(Marked&Done).
pose proof(YQ _ _ _ _ Mark Mu)as Mm.
exact(YiNv mid t bs pl rows n bo arr tx log buf cell directory floor area
Mm Marked Done ltac:(lia)ltac:(lia)Early(f_equal snd Final)DomainFinal ByteFinal(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))).
Qed.
Theorem YiNx input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor area nib rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ya1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->w2n YG<=w2n bs ->w2n bs<=floor ->Yn6 en bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yn6 last bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros D start At Nib Nlo U P G Front Floor C Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as Code.
destruct C as(hp&parts&records&zones&Dir&Snap&Ix&Address&Bound&Regions&Reads).
pose proof G as(h&old&fresh&Ptr&_&Hi&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Geo:forall b len,Yen en hp directory parts records zones b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b).
{ intros b len Piece.
pose proof(Yu2 en hp directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Piece);lia. }
destruct(YeF6 input ctxt s0 k en last lower hp directory parts records zones bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv D At Nib Nlo U P G Front Dir Snap Geo Run Time)as(top&Span&Final&Snapshot&_).
pose proof(YeF9 input ctxt s0 k en last lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)nib rv buf parts records zones D At Nib Nlo U P G Ix Front Run Time)as Index.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YjW en last a rv Code);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Time). }
assert(DirKeep:forall b len,Yen en hp directory parts records zones b len ->forall a,YB b len a ->memory last a=memory en a).
{ intros b len Piece a(Lo&End).
destruct(Geo b len Piece)as(Nibble&Sponge).
pose proof(Ynk en hp directory parts records zones Dir b len Piece)as(_&_&Cap).
apply Keep;lia. }
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[exact Index|]]].
split;[exact Address|split;[lia|split;[exact Regions|]]].
destruct Snap as(os&fs&Bs&Tx&Group&_).
destruct(Ix hp os fs(proj1 Dir)Bs Tx Group)as(item&Name&_&_&Ready&Apart&_).
assert(SameName:FLOOKUP(globals last)(Yag false)=FLOOKUP(globals en)(Yag false)).
{ exact(Yar _ _(proj1 witness_preserves_index)(after_block_read,en)Code(proj2 witness_preserves_index)_ _ Run). }
apply(Yhb3 en last hp top directory parts parts records zones area item
Dir Reads DirKeep Name SameName Ready).
pose proof Ready as(Base&Width&Wide&Content).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(YfL en last hp top _ _ _(table_lanes item)_ Content Span Width eq_refl Domain Byte).
intros b len a Seg(Lo&End).
pose proof(Yhi _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin&_&Cap).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YV in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Away;apply Keep;unfold sourceBase in Base;lia.
Qed.
End QcTB.
Module QcTC.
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
Import Qb1 QaA QB1 QbP Qar QY Qky QU QZ Qaj QQw QaH QaX QaN QQ QiV Qfn QaK QacU QmT QAI Qe2 Qmi Qbr QC0 QuT Qab Qai Qav6 Q5P Qaf QJ Qac QwC QcTB Qc0 Qe9 Qaa QN QG QdL Qae Qbo Qbf Qad QrL QA9 QYi Qabq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiNy {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor
msg fence first area owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->YaT s bs tx msg fence first owns ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor area ->table_heap_frame s t hp top ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->YaT t bs tx msg fence first owns/\
Yn6 t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros Cover M Tables Catalog[Old Top Align Span Bs Ts Dom Byte Keep]Accounts Index.
split.
- exact(YHE s t bs tx msg fence first owns hp top Tables Old Top Align Span Bs Ts Dom Byte Keep).
- pose proof(Yoe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
refine(proj2(YiNs s t hp top bs pl rows n bo arr tx log buf cell directory floor
area M Group Catalog Old Top Align Span Dom Byte(fun a _=>Keep a)_)).
intros k[<-|[<-|[<-|[<-|[]]]]];assumption.
Qed.
Theorem YiNz input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached QG.entry_call start Ycj s ->Ya s(strlit "msg")msg ->Yg1 s msg te ->YaT s bs tx msg fence first owns ->YfZ s msg bs ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycj s Yay after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last/\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\
Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\
opened_child_layout after frame/\Yl6 after frame/\Yj after frame 112=panSem.Word msg/\
Yg1 after msg te/\Ydf after frame msg/\YfZ after msg bs/\
Ya1 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaT after bs tx msg fence first owns/\
Yn6 after bs pl rows n bo arr tx log buf cell directory floor area/\
(Yan s msg 152 first ->Yan after msg 152 first) /\
(forall i,i<=168 ->Yj after msg i=Yj s msg i) /\
(forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
pose proof(Yoe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Tables)as Group.
pose proof(YAY s bs tx msg fence first owns _ Cover Tables)as Warm.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YeGR input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)D U P Site Name Empty Group Run Time)as(after&last&At&Body&Exit&Cur& (Child&Message) &Layout&Packet&Field&Env&Active&hp&Frame&Keys&Handles).
pose proof(YOU s after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Warm Frame)as Fit.
pose proof(Y0H s after msg bs hp hp Recipient Frame Fit)as Recipients.
assert(Account:FLOOKUP(globals after)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(apply Keys;cbn;tauto).
assert(Index:FLOOKUP(globals after)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Keys;cbn;tauto).
pose proof(YiNy s after hp hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first area owns Cover Ms Tables Catalog Frame Account Index)as Owned.
destruct Frame as[Hp Top Align Span _ _ Domain Byte Keep].
assert(FirstAtChild:Yan s msg 152 first ->Yan after msg 152 first).
{ intros[MappedSlot W];split;[now rewrite Domain|].
unfold Yj in*;rewrite Keep;[exact W|].
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Owned as(WarmAfter&Final).
assert(MessageFields:forall i,i<=168 ->Yj after msg i=Yj s msg i).
{ intros i Offset;unfold Yj;apply Keep.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(BeforeBlock:forall a,w2n a+8<=w2n msg ->memory after a=memory s a).
{ intros a Early;apply Keep;lia. }
exists after,last;split;[exact At|split;[exact Body|split;[exact Exit|split;[exact Cur|]]]].
exact(conj Child(conj Message(conj Layout(conj Packet(conj Field(conj Env(conj(Handles fence first Warm)
(conj Recipients(conj Active(conj WarmAfter(conj Final(conj FirstAtChild(conj MessageFields BeforeBlock))))))))))))).
Qed.
Theorem YiO0 input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->reached QG.entry_call start Ycj s ->Ya s(strlit "msg")msg ->Yg1 s msg te ->YaT s bs tx msg fence first owns ->YfZ s msg bs ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(Ycj,s)=(Some(panSem.Return(ValWord frame)),t) ->lower<=clock t ->exists after last,reached Ycj s Yay after/\evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) /\
Yl t=Yl last/\
(exists rec,FLOOKUP(globals after)(strlit "cur_cont")=Some(ValWord rec) /\scratchStart<=w2n rec/\w2n rec+24<dimword 64) /\
Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\
opened_child_layout after frame/\Yl6 after frame/\Yj after frame 112=panSem.Word msg/\
Yg1 after msg te/\Ydf after frame msg/\YfZ after msg bs/\
Ya1 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YaT after bs tx msg fence first owns/\
Yn6 after bs pl rows n bo arr tx log buf cell directory floor area/\
(Yan s msg 152 first ->Yan after msg 152 first) /\
(forall i,i<=168 ->Yj after msg i=Yj s msg i) /\
(forall a,w2n a+8<=w2n bs ->memory after a=memory s a).
Proof.
intros D start U P Cover Site Name Empty Tables Recipient Catalog Run Time.
destruct(YiNz input ctxt s0 k lower s t frame msg te bs pl rows n bo arr tx log buf cell directory floor fence first area owns
D U P Cover Site Name Empty Tables Recipient Catalog Run Time)as(after&last&At&E&Exit&Cur&Child&Msg&Layout&Packet&Slot&Env&Handle&Inputs&Group&Warm&Scans&Leaf&Fields&Keep).
exists after,last;split;[exact At|split;[exact E|split;[exact Exit|split;[exact Cur|]]]].
refine(conj Child(conj Msg(conj Layout(conj Packet(conj Slot(conj Env(conj Handle(conj Inputs(conj Group(conj Warm(conj Scans(conj Leaf(conj Fields _))))))))))))).
destruct Tables as(hp&os&fs&ws&_&_&_&L&R&Fence&_);intros a Bound;apply Keep;lia.
Qed.
Theorem YiO1 {F}(en ret:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg ptr out area:mapped en ->Ya en(strlit "msg")msg ->YpF en msg ->Yj en msg 24=Word ptr ->sourceBase<=w2n ptr ->Ya1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yn6 en bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(Ybf,en)=(Some(panSem.Return(ValWord out)),ret) ->exists entry mid frame hp stop,reached Ybf en Ycj entry/\evaluate(Ycj,entry)=(Some(panSem.Return(ValWord frame)),mid) /\
Ya entry(strlit "msg")msg/\table_heap_frame en entry hp stop/\
Ya1 entry bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Yn6 entry bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros M Msg Reg Cell Low G C Run;pose proof(proj1 M)as Code.
destruct(YgK _ _ _ _(proj1 Yq1)_ _ _ _ _(reached_root Ybf en)Run)as(route&last&Path&Visit&_&RouteRun).
pose proof(Y41 _ _ _ _ _ Path)as Steps.
change(follows_route YoK Yho en YdG route)in Steps.
destruct(YPY en route YdG msg ptr Code Msg Reg Cell Steps)as(_&Arg&Read&_).
destruct(ProofBatch0056.Qabq.Yd7w route last _ msg Arg(YP _ _ Code _ _ Visit)
(Yd0Z route last msg ptr _ Arg Read Low RouteRun)RouteRun)as(entry&mid&packet&frame&_&At&Body&Frame&Message).
pose proof(Yn _ _ _ _ _ _ Visit At)as Full.
destruct Reg as(hp&fp&sp&Arena&Ord&Fit).
destruct(YK8 en route YdG hp fp sp Code Arena Ord Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yab hp(n2w 96))in*.
assert(Hp:Yo en hp)by exact(proj1 Arena).
assert(Top:Yo entry stop)by(change(Yo(Yl entry)stop);rewrite Frame;exact(proj1 Ptrs)).
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n hp<=w2n stop<=w2n Yz)by(change(w2n stop<=w2n Yz)in Max;lia).
assert(Dom:memaddrs entry=memaddrs en)by exact(YbD _ _ _ _ Full).
pose proof(QQw.reached_byte_order _ _ _ _ Full)as Byte.
assert(Words:forall a,w2n a+8<=w2n hp ->memory entry a=memory en a).
{ intros a End;change(memory(Yl entry)a=memory en a);rewrite Frame;exact(Keep a End). }
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
change(FLOOKUP(globals(Yl entry))key=FLOOKUP(globals en)key);rewrite Frame.
exact(Yz9 key(Reflected key In)en route YdG hp fp sp Code Arena Ord Steps). }
pose proof(YiNs en entry hp stop bs pl rows n bo arr tx log buf cell directory floor area
M G C Hp Top Align Bound Dom Byte(fun a _ H=>Words a H)Keys)as Done.
assert(Fr:table_heap_frame en entry hp stop).
{ constructor;try assumption;[apply Keys;left;reflexivity|apply Keys;right;left;reflexivity]. }
exists entry,mid,frame,hp,stop;exact(conj Full(conj Body(conj Message(conj Fr Done)))).
Qed.
End QcTC.
Module QcTD.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QxN QbP QjF QY Qag QU QbF QiG QQw QaX QaN QQ QiV QdJ Qfn QmT Qbr QuT QJ Qac Qc0 QaR QN Qae Qbo Qbf QtD Qad QrL QA9 QYi Qb33.
Open Scope N_scope.
Lemma YiO2:forall k,List.In k YqC ->YdNp k.
Proof.
assert(K:List.forallb(fun k=>List.forallb(Qag.entry_ok k YdNo)(functions guestAst))YqC=true)by(vm_compute;reflexivity).
rewrite List.forallb_forall in K;exact K.
Qed.
Local Opaque evaluate Yh.
Theorem YiO3 {F}(s t:state 64 F)msg ptr packet bs pl rows n bo arr tx log buf ws dir floor fence first owns:mapped s ->Ya s(strlit "msg")msg ->YpF s msg ->Yj s msg 24=Word ptr ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf ws dir floor(w2n fence) ->evaluate(Ybf,s)=(Some(panSem.Return(ValWord packet)),t) ->exists route last stop,reached Ybf s YdG route/\evaluate(YdG,route)=(Some(panSem.Return(ValWord packet)),last) /\
Yl t=Yl last/\Ya route(strlit "msg")msg/\Yj route msg 24=Word ptr/\
Ya route(strlit "out")packet/\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\
table_heap_frame s route packet stop/\
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\
(forall key,List.In key YqC ->FLOOKUP(globals route)key=FLOOKUP(globals s)key) /\Y7 route bs tx msg fence first(Yah owns packet stop) /\
Ymf route bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet).
Proof.
intros M Msg Region Cell Tables Cat Run;pose proof(proj1 M)as C.
destruct(YgK _ _ _ _(proj1 Yq1)_ _ _ _ _(reached_root Ybf s)Run)as(route&last&Path&Visit&Slots&E).
pose proof(Y41 _ _ _ _ _ Path)as Steps;change(follows_route YoK Yho s YdG route)in Steps.
destruct(YPY s route YdG msg ptr C Msg Region Cell Steps)as(_&Arg&Read&out&Out&Fit).
assert(Ret:ValWord packet=ValWord out)by(exact(YbQD(strlit "out")YdG ltac:(vm_compute;reflexivity)route last _ out Out E)).
injection Ret as<-.
destruct(YjU _ _ _ _ _ Path _ _ E)as(z&Full&Final);rewrite Run in Full;injection Full as<-.
destruct(YAW s t(ValWord packet)C Run)as(base&V&Heap&_);injection V as<-.
destruct Region as(hp&fp&sp&Arena&Ordered&Room).
assert(Eq:hp=packet)by(pose proof(proj1 Arena)as H;unfold Yo in H;rewrite Heap in H;now injection H).
subst hp.
destruct(YK8 s route YdG packet fp sp C Arena Ordered Steps)as(Ptrs&Order&Span&Keep).
set(stop:=Yab packet(n2w 96))in*.
destruct Order as(_&Max&_&_&_&Align&_).
assert(Bound:w2n packet<=w2n stop<=w2n Yz)by(change(w2n stop<=w2n Yz)in Max;lia).
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals route)key=FLOOKUP(globals s)key).
{ intros key In;pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(Yz9 key(Reflected key In)s route YdG packet fp sp C Arena Ordered Steps). }
assert(Layout:table_heap_frame s route packet stop).
{ constructor;try assumption;[exact(proj1 Ptrs)|apply Keys;now left|apply Keys;right;now left|exact(YbD _ _ _ _ Visit)|exact(reached_byte_order _ _ _ _ Visit)]. }
exists route,last,stop;do 10(split;[assumption|]).
split;[intros key H;exact(Yz9 key(YiO2 key H)s route YdG packet fp sp C Arena Ordered Steps)|].
exact(Y6P s route packet stop bs pl rows n bo arr tx log buf ws dir floor fence first msg owns M Tables Cat Layout Span Keys).
Qed.
End QcTD.
Module QcTE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgE Qak Qaf QU QgP QaT Qfe QbB Qc5 QaN Qah QcH QcV Qa4 Qdm QbC QlW QaM.
Local Opaque Yh guestAst evaluate.
Import QB1 QaA QaK Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Import Parameters.
Import QG QbC QQ Qah Qak.
Import SourceSemantics.
Import Qab Qaj QaH.
Import lemmas.
Import QY Qan.
Import alignment.
Import Qmi Qe9 Qe2 Qky Qa6 Qg2 Qb4 Qeg.
Import extra.
Import option.
Import QcQ QaL QgE QaG.
Import asm.
Import list.
Import alist.
Import Qxy Qlx Q5C Q6c Q8M QgP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qb4 QaK QG Qah.
Import asm.
Import QgE Qak QU QgP.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import SourceSemantics.
Import extra.
Import option.
Import QjG Qeg Qxy Qch QgP Qb0Q Qak QaL QaG Qg2 Q8M QaK.
Import Qc5 QbC.
Import QaT Qao QbB.
Import Qb4 Qcl Qfn.
Import QdL.
Import Qky QgE.
Import QCb Qby Q52.
Import QlW Q85 Q5C QZ Qbo QaA Qaz QaV QN QT QJ Qaf Qag Qbr QU QG Qah QQ Qaa Qbz QaX Qa4 Qae Qad Qab Qaj Qbd QaQ QdQ Qav QY Qan Qc9 QaM Qau Qb2 Qdw Qdp Qac Qa9 Qas Qb7 QaW Qcm Qbs Qb1 QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH QgN Qym QK5 QOD QPv QA4 Qdm Qmi QJ6 Q70 Qo9 Q6W Qe9 Qe2 Qa2 Qar QiV QCB Qfe QmT QuT QrL Qb5 QaNb Qb0R Qsh QZG Qb0W.
Import ffi.
Import QBY.
Import QaV Qbr.
Import Qaa Qbz QaX Qae Qad Qaj Qbd QaQ QdQ Qav QY.
Import Qau Qb2 Qac Qaz Qa9 Qas Qb7 QaW Qcm QjR QGa.
Import Qc2 QIZ Qib Qbs Qb1 QKB QNN.
Import Qag Qa7 QQ Qab Qan Qc9 Qdw Qdp Qex QiH Qca Qar Qb0Y Qb0X.
Import Qax Qao Qcl Qb4 QaK QdM Qam QcP QgE Qak QgP QaT Qfe QbB Qc5 QaN Qah QcH QcV Qa4 Qdm QbC QlW QN QT QJ Qaf QU Qvt QaO QdA QbL Qld QG Qll Qcs Qbt Qb0b Qb0c QcC7 Qw3 QaM.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QaK QG Qah.
Import asm.
Import QU Qfe Qc5 QbC Qaf.
Import Parameters.
Import QaT QaX Qa4 Qao.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QbB Qdm Qe9 Qb4.
Import extra.
Import option.
Import list.
Import Qcl Qfn.
Import QdL Qai QY Qmi Qe2 Qky QgE.
Import QCb Qby Q52.
Import QlW Qdm Qb0R Q85 Q5C Qaa.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qic QaA Qc0 QtD Qr7 Qbr QeD Qdq QiV Qgo QbT QrH Qob QaT Qbi QG QJ QQ Qav Qaa Qaj QaM Qai QU Qau Qad Qac QY QiB Qlo Qf0 Qar QZ Qab Qa6 QaD Qa4 Qaz QeE QN QT Qaf Qca QgF Qib Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qb0b Qdm Qfn QaX QQs Qic QJ Qaf.
Open Scope N_scope.
 
Theorem YiO4 {F} mark fn body arg sites(start en:state 64 F):YbRq mark fn body arg sites ->code start=Yh ->reached QG.entry_call start body en ->exists p s m ls,List.In p sites/\reached QG.entry_call start p s/\Ya s arg m/\Ya en(strlit "msg")m/\
QJ.entry_call s fn[Var Local arg]body ls One/\en=set_locals ls(dec_clock s) /\reached p s body en.
Proof.
intros((D&P) &Header&Off&Initial&Fn&Only&Args)C R.
destruct(Yf2 _ _ _ D P QG.entry_call start en body C Initial Off R Header)as(p&s&At&Edge& [Bad|(f&xs&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
pose proof(reached_child _ _ _ _ _ _(reached_root p s)Edge)as Path.
unfold YbRm in Name;apply bool_decide_spec in Name;subst f.
assert(Marked:invokes_name fn p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[invokes_name];apply bool_decide_spec;reflexivity. }
pose proof(Yc4 _ _ _ _ _ C At Marked)as Member;change(List.In p(YUj fn))in Member;rewrite Only in Member.
rewrite List.Forall_forall in Args;specialize(Args _ Member).
assert(xs=[Var Local arg])by(destruct p;cbn[YN]in Args,Here;tauto||congruence||intuition congruence).
subst xs;pose proof Enter as Whole;destruct Enter as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;destruct(FLOOKUP(locals s)arg)as[v|]eqn:V in A;[injection A as<-|discriminate].
unfold lookup_code in L;rewrite(YP _ _ C _ _ At),Fn in L;destruct(_&&_)%bool eqn:Ok in L;[pose proof L as L0;injection L as<- <-|discriminate].
apply andb_true_iff in Ok as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel as[|a b la lb Sh _];subst.
destruct(Yfh v(eq_sym Sh))as(m& ->).
eexists p,s,m,_;split;[exact Member|split;[exact At|split;[exact V|split;[|split;[exact Whole|exact(conj eq_refl Path)]]]]].
unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
 
Theorem YiO5 {F}(start x:state 64 F):code start=Yh ->reached QG.entry_call start Yce x ->exists s z,clock x<=clock s/\
reached QG.entry_call start prepared s/\evaluate(Yq0,z)=(None,x) /\Yy z=Yy s/\exists w,Ya z(strlit "snapshot")w/\reached prepared s Yce x.
Proof.
intros Code X;destruct snapshot_origins as((D&P) & (D1&P1) & (D2&P2)).
destruct(Yf2 _ _ _ D P QG.entry_call start x Yce Code eq_refl eq_refl X eq_refl)as(p&z&At&Edge& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAr _ _ _ _ Edge)as T1;pose proof Edge as Ea.
apply YbN0 in Mark;subst p;unfold YbMr in Edge;inversion Edge;subst.
destruct(Yf2 _ _ _ D1 P1 QG.entry_call start z YbMr Code eq_refl eq_refl At eq_refl)as(p&v&R&Step& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAr _ _ _ _ Step)as T2;pose proof Step as Eb.
apply YbN1 in Mark;subst p.
assert(Mem:Yy z=Yy v/\exists w,Ya z(strlit "snapshot")w).
{ unfold YbMs in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _ Code _ _ R)Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);assert(Fn:FLOOKUP Yh(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);pose proof(Yaj _ _ _ _ _ _ _ _ _(YP _ _ Code _ _ R)Fn L)as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One|- _=>destruct(Yfh a H)as[w ->];exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(Yf7(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl st last _(YP _ _ Code _ _ R)B)end. }
destruct(Yf2 _ _ _ D2 P2 QG.entry_call start v YbMs Code eq_refl eq_refl R eq_refl)as(p&s&Prep&Before& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YAr _ _ _ _ Before)as T3;pose proof Before as Ec.
apply YbN2 in Mark;subst p;assert(Route:reached prepared s Yce x)by(eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Ec]|exact Eb]|exact Ea]);rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
exists s,z;split;[eapply N.le_trans;[exact T1|eapply N.le_trans;[exact T2|exact T3]]|].
split;[assumption|split;[assumption|split;[exact(proj1 Mem)|]]].
destruct Mem as(_&w&W);exists w;exact(conj W Route).
Qed.
Theorem YiO6 {F}(start x:state 64 F):code start=Yh ->reached QG.entry_call start Yce x ->exists p s z,reached QG.entry_call start Yay p/\evaluate(preparation,p)=(None,s) /\clock x<=clock s/\
reached QG.entry_call start prepared s/\evaluate(Yq0,z)=(None,x) /\Yy z=Yy s/\
exists w,Ya z(strlit "snapshot")w/\reached prepared s Yce x.
Proof.
intros C At.
destruct(YiO5 start x C At)as(s&z&Tx&Rs&Store&Same&W).
destruct(YbNA start s C Rs)as(x0&u&en&zz&ret&_&_&_&_&_&_&_&Ru&Prep).
destruct(Yko YbN8 YP9 start u after_open_site(proj1(proj2 preparation_origins))C Ru ltac:(vm_compute;reflexivity))as(p&Rp&Edge).
assert(E:u=p).
{ inversion Edge as[| |a b s1 u1 Ev| | | | | | |];subst;[rewrite evaluate_eqn in Ev;injection Ev as E0;exact(eq_sym E0)]. }
subst u.
assert(Ct:YP9=Yay)by(rewrite(proj1 child_tail_shapes);reflexivity).
rewrite Ct in Rp.
exists p,s,z;exact(conj Rp(conj Prep(conj Tx(conj Rs(conj Store(conj Same W)))))).
Qed.
 
Theorem YiO7 {F}(start x:state 64 F):code start=Yh ->reached QG.entry_call start Yce x ->exists p s o ls rt child t msg,reached QG.entry_call start Yay p/\evaluate(preparation,p)=(None,s) /\clock x<=clock s/\
(exists z,evaluate(Yq0,z)=(None,x) /\Yy z=Yy s/\exists w,Ya z(strlit "snapshot")w) /\
reached QG.entry_call start root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yfv ls rt/\
evaluate(Yfv,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\
exists en site w lw,reached QG.entry_call start Ycj en/\Ya en(strlit "msg")msg/\Yy o=Yy en/\
List.In site[Ye5;Yrb(strlit "process_message")] /\reached QG.entry_call start site w/\
Ya w(strlit "msg")msg/\en=set_locals lw(dec_clock w) /\reached site w Ycj en/\reached Ycj en Yay p/\reached Yay p Yce x.
Proof.
intros C At.
destruct(YiO6 start x C At)as(p&s&z&Rp&Prep&Tx&Rs&Store&Same& (snap&W0&Px0)).
pose proof(ex_intro(fun w=>Ya z(strlit "snapshot")w)snap W0)as W.
assert(PX:reached Yay p Yce x).
{ eapply Yn;[|exact Px0]. eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_right_run;exact Prep]. }
assert(Ct:YP9=Yay)by(rewrite(proj1 child_tail_shapes);reflexivity).
rewrite<-Ct in Rp.
destruct(Yko YbN9 root_open start p YP9(proj2(proj2 preparation_origins))C Rp ltac:(vm_compute;reflexivity))as(o&Ro&Edge).
assert(OP:reached root_open o Yay p)by(rewrite<-Ct;eapply reached_child;[apply reached_root|exact Edge]).
pose proof(YP _ _ C _ _ Ro)as Co.
unfold root_open in Edge;inversion Edge;subst;match goal with Ent:QJ.entry_call o _ _ ?b ?ls ?rt|- _=>destruct(Yeel o b ls rt Co Ent)as(Eb&msg&Msg)end.
- exfalso;assert(Mk:YbN9 YP9=true)by(vm_compute;reflexivity).
rewrite Eb in Mk;vm_compute in Mk;discriminate Mk.
- subst.
match goal with Sh:shape_of ?v=One|- _=>destruct(Yfh v Sh)as(child& ->)end.
match goal with Ev:evaluate(Yfv,set_locals ?ls(dec_clock o))=(Some(panSem.Return(ValWord child)),?u),Ent:QJ.entry_call o _ _ _ ?ls ?rt|- _=>rename Ev into Run;set(t:=u)in*;set(rt0:=rt)in*;set(ls0:=ls)in*end.
destruct(YefE start o msg C Ro Msg)as(en&Ren&Men&Gen&EO).
destruct(YiO4 _ _ _ _ _ start en process_callers C Ren)as(site&w&msg0&lw&In&Rw&Mw&Me&_&Gw&WE).
unfold Ya in Men,Me;rewrite Men in Me;injection Me as<-.
rewrite Ct in Rp.
eexists _,s,o,ls0,rt0,child,t,msg.
split;[exact Rp|split;[exact Prep|split;[exact Tx|split;[exists z;exact(conj Store(conj Same W))|]]]].
split;[exact Ro|split;[eassumption|split;[exact Run|split;[reflexivity|split;[exact Msg|]]]]].
exists en,site,w,lw;exact(conj Ren(conj Men(conj Gen(conj In(conj Rw(conj Mw(conj Gw(conj WE(conj(Yn _ _ _ _ _ _ EO OP)PX))))))))).
Qed.
 
Theorem YiO8 input ctxt s0 k lower bo arr pl rows n bs ws site ls msg ptr tx log buf dir floor fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YcP site ->QJ.entry_call site(strlit "process_message_call")[Var Local(strlit "m")]Ybf ls One ->let s:=set_locals ls(dec_clock site)in lower<=clock s ->YkJ bo arr pl rows n bs(fun c=>c=ws)site ->Yhru site bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first ->YepB bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first.
Proof.
intros D start U P At Enter s Cut Inv(Named&Target&Low&Journal&Buffer&Top&Floor&Tables&Cat).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(Here:reached QG.entry_call start Ybf s)by(eapply reached_child;[exact At|eapply bound_run;exact Enter]).
destruct(block_output_dominates_messages)as(Closed&Root&Bad&Only&_).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Root Bad Here)as(q&out&Mark&Out&Path).
pose proof(Yc4 _ _ _ _ _(proj1 M)Out Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof Tables as(hp&old&fresh&warm&Hp&_&_&_&_&_&MsgEnd&FirstEnd&Bs&_).
destruct(Yo7 input ctxt s0 k out _ s D Out Path)as(owner&Owner&Key).
change(FLOOKUP(globals site)(strlit "bs")=Some(ValWord owner))in Owner;rewrite Bs in Owner;injection Owner as<-.
pose proof(Yvg input ctxt s0 k out _ s bs _ D Out Path Bs Key)as Base.
pose proof(proj2 Inv ws eq_refl)as(_&_&Ix&hp0&d&parts&records&zones&keybuf&fl&_&_&_&_&_&KeyEnd&_).
destruct Ix as(hi&journal&kb&items&row&_&_&Buf0&Align&Order&_).
change(FLOOKUP(globals site)YbC=Some(ValWord kb))in Buf0;rewrite Buffer in Buf0;injection Buf0 as<-.
destruct(YbiN start s lower M(Yae _ _ _ D)U P Here ltac:(exact Cut))as(h&fp&sp&A&O).
assert(Eq:h=hp)by(pose proof(proj1 A)as H;pose proof(eq_trans(eq_sym H)Hp)as E;now injection E).
subst h.
assert(SName:Ya s(strlit "msg")msg).
{ destruct Enter as(vs&Args&Look&_);cbn[extra.OPT_MMAP eval]in Args;rewrite Named in Args;injection Args as<-.
rewrite(YP _ _(proj1 M)_ _ At)in Look.
assert(Fn:FLOOKUP Yh(strlit "process_message_call")=Some([(strlit "msg",One)],(Ybf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
pose proof(f_equal(fun v=>option_map(fun data=>fst(snd data))v)Look)as Ls.
cbn[option_map fst snd]in Ls.
change(FLOOKUP ls(strlit "msg")=Some(ValWord msg)).
injection Ls as Ls;rewrite<-Ls.
reflexivity. }
split;[exact SName|split].
- exists hp,fp,sp;exact(conj A(conj O(ltac:(lia):w2n msg+176<=w2n hp))).
- split;[exact Target|split;[exact Low|split]].
+constructor;try assumption;[split;lia].
+split;[exact Key|split;[exact Journal|split]].
*exact Tables.
*exact(YAk site s bs pl rows n bo arr tx log buf ws dir floor(w2n fence)eq_refl Cat).
Qed.
End QcTE.
Module QYY.
Import QB1 Qbo QaA QdL Qbc QaK QcH Qaz QaV Qgs Qai QfD QZ Qha Qg3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeu Qag QcG Qe6 Qfk Qc1 Qdq QbN Qbr QdJ QU QaS Qdx Qc4 ProtectedGlobal Qbv Qck Qax.
Import Parameters.
Import Qa7 Qbi Qf3 QG QbC QbE QfC Qay Qam QaZ Qah Qak QQ Qaa Qbz QaT Qda Qfy Qf2 Qdg QeG Qbw QaX Qa4 Qae Qad Qao QbL.
Import SourceSemantics.
Import Qab Qaj QcU QeB Qbd QbQ Qd4 QaQ QaH Qdn Qbj Qc6 QdQ QeK QcC Qem.
Import lemmas.
Import Qav QY Qaw Qdl Qan Qc9 QcE QfB QeL Qft Qf8 QdS Qgb QcV QeC Qhb Qgm Qg6 QgW Qge Qhj QfY Qhl Qg0 Qhn Qhg Qg4 Qho Qhf QgD QgL QeV QfW Qhu Qhw QaM Qhk Qhq Qcn Qau QhE QhA QhB Qgi QaB Qfj QhG Qhx QcO Qg9 QdK QhJ Qht Qg7 QgX QgY Qbp Qcf Qd9 QhM QbW Qhp Qgz QbT QhY Qb2 QhR Qd7 Qhh QhV Qhc QhX QhZ QhP QeR Qfx Qcq QhL Qdw Qdp Qex Qac QfA Qff Qa9 Qas Qb7 QeS Qev Qf0 QaD QbA QaW Qdc Qdy Qa3 QfV Qh3 Qb3 Qaq.
Import alignment.
Import Qcm Qbs Qf6 Qeb Qbq Qb1 Qgr QcK QiS QgG QbB QLW Qof QiH QpV Qp3 QGu Qbm Qwr Qvb QxH Qcy Q6r Q59 QgN Qym Q6L QQC QK5 QOD QPv QA4 Qdm Qmi QJ6 Qabp Q70 QxS Qo9 QyE Qac2 Q6W Qe9 Qe2 Qrn QNF QvW Q6s QFj Qjz Qdj QMr Qga Qbl QXv QacV Qky Qyp QbY Qi0 Qa6 QD9 QtA Qg2 Qbg Qa2 QaF Qace QaiV Qayj Qd3 QbK QaiU QaiR QaiS QdZ QVN Qc7 Qayi QavT Qacf Qayk QMs Qce Qayl Qpi Qaym Qap QSV Qabs.
Import QKN Q9b.
Import Qiz Qacg QVF Qb4 QjF Q8u Qeg QYU Qacu Qw4 Qayn Qnz QbD QbG Qayo QGF Qayp Qe7 Qayq.
Import extra.
Import option.
Import Qat QaE QcS Ql8 Qc5 QaP QbX Qbt Qauy Qc0 QbF Qav2 QYi Qca Qez Qar QiV Qfc QtD Qr7 Q6H Qaz2 QazI QazJ QCB QcQ QazK.
Import SiteTracker QaL QgE Qi7 QanC QaG.
Import asm.
Import list.
Import alist.
Import QcF Qci QcR QzM Qgx Qe5 QnZ Qd2 QxC Qf5 Qxy QFu QazO Qfh Qcp QeQ QjS QiN Qlx Q5C Qb0N Qb0O Q6c.
Import Q8M QaiJ Quk QvS QaiK Q4v Qcl QdM QcP QgP Qfe QlW QaO Qa8 Qa5 Qfn Qhi Qnh QoL Qbb QoV QmT Qdr QiY QdU Qdd QmS QkR Qfs QpN QdH QaRa QaRb Qsb QgM QSW.
Import QjG Qch Qc8 Qb0Q.
Import QaC QbJ QaY QfN QcX Qgy Qtl QmJ QjL Qhm QZB QZP QcD Qe8 Qfv QzF QcJ QaF2 Qw3 Q2q QAl QV1 QiW QCb QdG Qgp Qby QiZ Qcx Qaan QgQ Qbf Qto Q52 Qac3.
Import Qzz Q85 QuT QeY QCW QAk QbM QcB QqM QAH QqW QaNW QaNX Qxx Qabr QaNU QTo QTu QUh Q4Q QrL Qb5 QaNb Qb0R QaY9 QHX Q1U QLV QaYC QiT QaYF Qsh Qb0S QQq QaYQ Qb0T Qb0U Qb0V QMS Qyl QjC QxM Qxj Qrh Qm2 QQK Qcz Qjg Qii QxR QZG Qb0W Qac4 QEx Qa0 Qpc QPV QaF1 QaF0 QgO QMQ QfZ QsC.
Import ffi.
Import Qkr QC0 Q50 Qabq QaKS Qc2 QPP QaN7 Qgh QaRE QaRF QaRG QAe QvB QaRI Q9V QaRY QaRZ QOb QAc QaHJ QoM QaRH QjO QlD QaRe QaYD Q28 Qabo Q0C QeM QnP Qiy QbI Qdk QbH.
Import Qf4 QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qm7 Qk8 QoE Qng QfT Qdf QnN QpO Qqg QfI QdP Qn8 Qmb Qji Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qcd Qj1 QmV Qld Qll Qi3 Qcs Qco QfX QfR Qqp Qow QqO Qv6 QiU Qfl Qy8 Qrj Qqs Qvi QwQ.
Import QlM QdA Qfu QEi QzH Qik QrU QF0 QBJ Qzp QDG QB7 Qmt QEt.
Import QjR QBY Q41 Qg1 QdR Qlj.
Import QlG QmD QmE Qjf QfU Qdi QdO QlI Qiw Qjm Qgj QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv QXB QXj Qme QKc Q3y.
Import Qlh.
Import QoX QGa QIZ Qkn Qgc Qgn Qj5 QaY5 QaY6 QaY7.
Import QaM QNN QKB.
Import words alignment.
Import SourceSemantics Parameters.
Import QaA Qjp Qn7 QhH Qar QY QNT QK5 Qca Qbz Qax Qbg QaD QOh QHm Qb8 Qfm QcSe QeT QcSm QQC Qaq Qas Qne Qaz QOD QPv Qbo Qcj QCB QcF QcI Qai QN QT QJ Qag QU QG QQ Qaa Qbw QaX Qae Qab Qaj QaQ Qav Qan Qc9 Qac Qb7 QaW Qbs Qb1 QbB QLW Qof QiH QpV Qp3 QGu Qbm Qvb QxH Qcy QgN Qym QA4 Qdm.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QjR Qaz.
Import Qc2.
Import QbB QLW QiH QpV Qp3 QGu QxH Qym QA4 Qdm QaV QBY Qvb Qai QN QT QJ Qag QU QG QQ Qaa Qbw QaX Qae Qab Qaj QaQ Qav Qan Qc9 Qac Qb7 QaW Qbs Qb1 Qcy QgN QsV Qbm Qof QFI QiQ QaM QNN QcSl QcSn Qb0b Q0x QZ6 Qb0Z QcSo.
Local Opaque Yh guestAst.
Strategy opaque[Yrq sys_allowed].
Local Example wrapper_path_keeps_ws:tail_key_check(strlit "ws")5 YoK Yho=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_ws:call_global_check(strlit "ws")(preserves_key(strlit "ws")10)Yfv=true.
Proof. vm_compute;reflexivity. Qed.
Import QbP Qmm QwC QcTC Qc0 QA9 QYi Q6H Qaz2 QxN QcTD Qcu QcQL QcQJ QacU.
Local Example open_keeps_journal:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yfv)[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
Local Example open_keeps_catalog:List.forallb(fun key=>call_global_check key(preserves_key key 10)Yfv)[strlit "bal_accounts";Yag false]=true.
Proof. vm_compute;reflexivity. Qed.
 
Import QcTE Qfn Qdm QaX Qa4.
 
Definition Y9C(start x p:state 64 HostMemory.HostMemory)msg:=exists s z o ls rt child t w lw,reached QG.entry_call start Yay p/\evaluate(preparation,p)=(None,s) /\clock x<=clock s/\
evaluate(Yq0,z)=(None,x) /\Yy z=Yy s/\(exists v,Ya z(strlit "snapshot")v) /\
reached QG.entry_call start root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yfv ls rt/\
evaluate(Yfv,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\Ya w(strlit "msg")msg/\
Ya(set_locals lw(dec_clock w))(strlit "msg")msg/\Yy o=Yy(set_locals lw(dec_clock w)) /\
reached Ye5 w Ycj(set_locals lw(dec_clock w)) /\
reached Ycj(set_locals lw(dec_clock w))Yay p/\reached Yay p Yce x/\
reached QG.entry_call start Ye5 w.
Lemma YiO9 start x p msg:Y9C start x p msg ->exists w,reached QG.entry_call start Ye5 w/\Ya w(strlit "msg")msg.
Proof.
intros(s&z&o&ls&rt&child&t&w&lw&H);exists w.
do 11(destruct H as(_&H));destruct H as(Mw&_&_&_&_&_&Rw);exact(conj Rw Mw).
Qed.
Definition Yaou(start x p:state 64 HostMemory.HostMemory)msg:=exists s z o ls rt child t w lw sc els,reached QG.entry_call start Yay p/\evaluate(preparation,p)=(None,s) /\clock x<=clock s/\
evaluate(Yq0,z)=(None,x) /\Yy z=Yy s/\(exists v,Ya z(strlit "snapshot")v) /\
reached QG.entry_call start root_open o/\
QJ.entry_call o(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]Yfv ls rt/\
evaluate(Yfv,set_locals ls(dec_clock o))=(Some(panSem.Return(ValWord child)),t) /\
p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\Ya o(strlit "msg")msg/\Ya w(strlit "msg")msg/\
Ya(set_locals lw(dec_clock w))(strlit "msg")msg/\Yy o=Yy(set_locals lw(dec_clock w)) /\
reached(Yrb(strlit "process_message"))w Ycj(set_locals lw(dec_clock w)) /\
reached Ycj(set_locals lw(dec_clock w))Yay p/\reached Yay p Yce x/\
reached QG.entry_call start YcP sc/\(exists m,Ya sc(strlit "m")m) /\
QJ.entry_call sc(strlit "process_message_call")[Var Local(strlit "m")](Yi guestFn_process_message_call)els One/\
follows_route YYV Yho(set_locals els(dec_clock sc))(Yrb(strlit "process_message"))w.
Lemma YiOA start x p msg:Yaou start x p msg ->exists sc m,reached QG.entry_call start YcP sc/\Ya sc(strlit "m")m.
Proof.
intros(s&z&o&ls&rt&child&t&w&lw&sc&els&H);do 17(destruct H as(_&H));destruct H as(Rsc& (m&Hm) &_).
exists sc,m;exact(conj Rsc Hm).
Qed.
Theorem YiOB input ctxt s0 k x lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yce x ->exists p s o child(t:state 64 HostMemory.HostMemory)msg,reached QG.entry_call start Yay p/\evaluate(preparation,p)=(None,s) /\clock x<=clock s/\
(exists z,evaluate(Yq0,z)=(None,x) /\Yy z=Yy s/\exists w,Ya z(strlit "snapshot")w) /\
reached QG.entry_call start root_open o/\Ya o(strlit "msg")msg/\p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\
(Y9C start x p msg \/Yaou start x p msg \/
(exists sc,reached QG.entry_call start Yhl sc/\Ya sc(strlit "m")msg/\clock p<=clock sc/\reached Yhl sc Yay p/\
forall sys,reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yhl sc ->lower<=clock sc ->lower<=clock t ->forall bs pl rows n bo arr cell,YbR sys bo arr pl rows n bs cell ->YdW start sys bs arr ->w2n bs+80<=w2n(YE bs) ->exists fence first te tab ak,Yeev p msg bs te tab ak/\w2n msg+176<=w2n tab/\w2n tab+88<=w2n ak/\
opened_child_layout p child/\Yl6 p child/\Yj p child 112=Word msg/\
Ydf p child msg/\Ybg p child msg/\
exists tx log buf,w2n(YE bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Yba start world/\YaC sys world item/\
YbX p tx world item/\Ycf p world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YV log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
YcW p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Yto bs tx msg item/\
(forall kb,w2n kb+32<=w2n world ->YbG p world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\
(forall a,w2n a+8<=w2n bs ->memory p a=memory sc a) /\Yj p msg 24=Yj sc msg 24/\
(forall dir floor area,Yn6 sc bs pl rows n bo arr tx log buf cell dir floor area ->exists packet stop,w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\
YaT p bs tx msg fence first(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) /\
Yn6 p bs pl rows n bo arr tx log buf cell dir floor area) /\tab=first/\FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\
(forall address,YMB sc tx log address ->YMB p tx log address) /\
(Yax sc ->Yax p))).
Proof.
intros D start U P At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(proj1 M)as C;pose proof(Yae _ _ _ D)as B.
destruct(YiO7 start x C At)as(p&s&o&ls&rt&child&t&msg&Rp&Prep&Tx&Snapshot&Ro&Ent&Run&Ep&Msg&en&site&w&lw_ol&Ren&Men&Gen&In&Rw&Mw&Een_ol&WPen_ol&EP_ol&PX_ol).
assert(Gw:Yy en=Yy w)by(rewrite Een_ol;reflexivity).
pose proof(Yn _ _ _ _ _ _ WPen_ol EP_ol)as WP.
exists p,s,o,child,t,msg;split;[exact Rp|split;[exact Prep|split;[exact Tx|split;[exact Snapshot|split;[exact Ro|split;[exact Msg|split;[exact Ep|]]]]]]].
destruct In as[<-|[<-|[]]];[left;destruct Snapshot as(z&Store&Same&Snap);exists s,z,o,ls,rt,child,t,w,lw_ol;rewrite<-Een_ol;exact(conj Rp(conj Prep(conj Tx(conj Store(conj Same(conj Snap(conj Ro(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen_ol(conj EP_ol(conj PX_ol Rw)))))))))))))))))|right].
destruct(YeG _ _ _ _ start w ordinary_route_checked C Rw)as(e&Re&Route).
destruct(YiO4 _ _ _ _ _ start e route_callers C Re)as(c&sc&m&els_ol&In2&Rc&Mc&Me&Enter_ol&Ee_ol&CE).
assert(Gc:Yy e=Yy sc)by(rewrite Ee_ol;reflexivity).
destruct In2 as[<-|[<-|[]]];[right|left;destruct Snapshot as(z&Store&Same&Snap);exists s,z,o,ls,rt,child,t,w,lw_ol,sc,els_ol;rewrite<-Ee_ol,<-Een_ol;exact(conj Rp(conj Prep(conj Tx(conj Store(conj Same(conj Snap(conj Ro(conj Ent(conj Run(conj Ep(conj Msg(conj Mw(conj Men(conj Gen(conj WPen_ol(conj EP_ol(conj PX_ol(conj Rc(conj(ex_intro _ m Mc)(conj Enter_ol Route))))))))))))))))))))].
assert(Em:m=msg).
{ pose proof(YcSQ _ _ _ _(strlit "msg")e w ordinary_route_checked(proj1 msg_routes_keep_pointer)(YP _ _ C _ _ Re)Route)as L.
unfold Ya in Mw,Me;rewrite Mw,Me in L;injection L as E0;exact(eq_sym E0). }
subst m.
assert(ScP:reached Yhl sc Yay p)by exact(Yn _ _ _ _ _ _ CE(Yn _ _ _ _ _ _(YdJ _ _ _ _ _ Route)WP)).
exists sc;split;[exact Rc|split;[exact Mc|split;[exact(YaE _ _ _ _ ScP)|split;[exact ScP|]]]].
intros sys Rs Rsc Tc Tt bs pl rows n bo arr cell Cat Cache Lo.
pose proof(path_mapped _ _ _ _ M Rs)as Ms0.
destruct(YiNO input ctxt s0 k sys sc lower bs pl rows n bo arr cell D Rs U P Rsc Tc Cat Cache Lo)as(msg1&fence&first&Msg1&tx&log&buf&EndTx&J&KB&world&item&Work&OriginCache&Cached&Pl0&Gap0&Gsc&Gaps&PrefixSc&Slot152).
assert(E1:msg1=msg)by(unfold Ya in Msg1,Mc;rewrite Mc in Msg1;injection Msg1 as E0;exact(eq_sym E0)).
subst msg1.
set(builder:=BuilderKeyBuffer buf)in*.
assert(Bs:FLOOKUP(globals sc)(strlit "bs")=Some(ValWord bs))by(pose proof Gsc as(? & ? & ? & ? &_&_&_&_&_&_&_&_&B0&_);exact B0).
change(follows_route(YoK++[seq_first;conditional_no])Yho e(Yrb(strlit "process_message"))w)in Route.
destruct(YGZ _ _ _ _ _ _ Route)as(r&mid&Steps1&Steps2).
pose proof(YP _ _ C _ _ Re)as Ce.
pose proof(f_equal fst Gc:memory e=memory sc)as MemE;pose proof(f_equal snd Gc:globals e=globals sc)as GlE.
destruct(YIt start sc msg lower M B Rc U P Tc Mc)as(ptr&Pl&Region&Cell24).
destruct(Y8T input ctxt s0 k sc msg lower D Rc U P Tc Mc)as(te&Tb&Tg&Mf&C8&Z152).
destruct(YczU input ctxt s0 k sc msg lower D Rc U P Tc Mc)as(tab&ak&stop&S152&S160&WB&WLow&WGap&Old&New).
pose proof(Yd7z input ctxt s0 k sc msg lower bs D Rc U P Tc Mc Bs)as Inputs.
assert(RegE:YpF e msg)by(exact(Y0i sc e msg GlE Region)).
assert(CellE:Yj e msg 24=Word ptr)by(unfold Yj;rewrite MemE;exact Cell24).
destruct(YPY e mid r msg ptr Ce Me RegE CellE Steps1)as(Er&Mmid&_&_);subst r.
pose proof(Yeey _ _ _ Steps2)as Ew;subst w.
destruct Region as(hp&fp&sp&Ptr&Ord&Range).
assert(PtrE:YaK e hp fp sp)by(unfold YaK in*;rewrite GlE;exact Ptr).
destruct(YK8 e mid YdG hp fp sp Ce PtrE Ord Steps1)as(PtrsM&OrdM&SpanM&KeepMid).
pose proof New as New0;pose proof Old as Old0.
destruct New as(Hstop&_& (AkLo&AkHi) & (ks2&ns2&ord2&half2&_&_&EmptyAk&_)).
destruct Old as(ks&ns&ord&half&_&_&EmptyAa&_).
assert(Eh:stop=hp)by(unfold Yo in Hstop;rewrite(proj1 Ptr)in Hstop;injection Hstop as E0;exact(eq_sym E0)).
subst stop;change(w2n Yz)with scratchStart in AkHi.
pose proof(path_mapped _ _ _ _ M Rc)as Ms;pose proof(path_mapped _ _ _ _ M Re)as Me';pose proof(path_mapped _ _ _ _ M Rw)as Mm.
pose proof(path_mapped _ _ _ _ M Ren)as Mn;pose proof(path_mapped _ _ _ _ M Ro)as Mo.
assert(Fsc:Yeev sc msg bs te tab ak)by exact(conj(conj Mf(conj Tg(conj C8 Z152)))(conj S152(conj S160(conj EmptyAa(conj EmptyAk Inputs))))).
pose proof(Yeex sc e msg bs te tab ak Fsc MemE ltac:(rewrite(proj2 Me'),(proj2 Ms);reflexivity))as Fe.
pose proof(Yeew e mid msg bs te tab ak hp Fe WLow WGap AkLo ltac:(rewrite(proj2 Mm),(proj2 Me');reflexivity)KeepMid)as Fmid.
pose proof(Yeex mid en msg bs te tab ak Fmid(f_equal fst Gw)ltac:(rewrite(proj2 Mn),(proj2 Mm);reflexivity))as Fen.
pose proof(Yeex en o msg bs te tab ak Fen(f_equal fst Gen)ltac:(rewrite(proj2 Mo),(proj2 Mn);reflexivity))as Fo.
assert(U1:YD QG.entry_call start(lower+1))by(intros pp a f args b ls0 sh Pair R Here Enter Cut Aren;exact(U pp a f args b ls0 sh Pair R Here Enter ltac:(lia)Aren)).
assert(P1:YC QG.entry_call start(lower+1))by(intros tag a sp0 fp0 R Cut;exact(P tag a sp0 fp0 R ltac:(lia))).
destruct(Yd3Z input ctxt s0 k o ls rt t child lower D U1 P1 Ro Ent Run Tt msg te Msg(proj1 Fo))as(L112&EmT&KeepT).
assert(Mt:mapped t)by exact(YQ _ _ _ _ Run Mo).
pose proof(Yeew o t msg bs te tab ak hp Fo WLow WGap AkLo ltac:(rewrite(proj2 Mt),(proj2 Mo);reflexivity)ltac:(intros a Ha;apply KeepT;lia))as Ft.
assert(Fr2:table_heap_frame sc e hp hp).
{ constructor;[exact(proj1 Ptr)|unfold Yo;rewrite GlE;exact(proj1 Ptr)|exact(Yd7q start sc hp M B Rc(proj1 Ptr))|change(w2n Yz)with scratchStart;lia|now rewrite GlE|now rewrite GlE|now rewrite(proj2 Me'),(proj2 Ms)|rewrite(YGy _ _ _ _ Re),(YGy _ _ _ _ Rc);reflexivity|intros a _;now rewrite MemE]. }
set(stop2:=Yab hp(n2w 96))in*.
assert(Fr3:table_heap_frame e mid hp stop2).
{ constructor;[exact(proj1 PtrE)|exact(proj1 PtrsM)|destruct OrdM as(_&_&_&_&_&Aln&_);exact Aln|change(w2n hp<=w2n stop2<=scratchStart);destruct OrdM as(_&HiStop&_);lia|exact(YHU _ _ _ _ _ _ _ Ce(proj1 wrapper_allocation_keys)Steps1)|exact(YHU _ _ _ _ _ _ _ Ce(proj2 wrapper_allocation_keys)Steps1)|now rewrite(proj2 Mm),(proj2 Me')|rewrite(YGy _ _ _ _ Rw),(YGy _ _ _ _ Re);reflexivity|exact KeepMid]. }
pose proof Fr3 as[_ HmidP AlM SpM _ _ _ _ _].
assert(GlO:globals o=globals mid)by exact(eq_trans(f_equal snd Gen:globals o=globals en)(f_equal snd Gw:globals en=globals mid)).
assert(MemO:memory o=memory mid)by exact(eq_trans(f_equal fst Gen:memory o=memory en)(f_equal fst Gw:memory en=memory mid)).
assert(Fr4:table_heap_frame mid o stop2 stop2).
{ constructor;[exact HmidP|unfold Yo;rewrite GlO;exact HmidP|exact AlM|lia|now rewrite GlO|now rewrite GlO|now rewrite(proj2 Mo),(proj2 Mm)|rewrite(YGy _ _ _ _ Ro),(YGy _ _ _ _ Rw);reflexivity|intros a _;now rewrite MemO]. }
assert(KeysT:forall key,List.In key(map strlit["bs";"ts";"heap_ptr"]) ->FLOOKUP(globals t)key=FLOOKUP(globals o)key).
{ intros key I;pose proof opening_group_keys as Checks;rewrite forallb_forall in Checks;specialize(Checks key I);unfold opening_group_key in Checks;apply andb_true_iff in Checks as[_ Open].
exact(YbI key _(Ybx key 10)Yfv Open(set_locals ls(dec_clock o))t _(proj1 Mo)Run). }
assert(Fr5:table_heap_frame o t stop2 stop2).
{ constructor;[unfold Yo;rewrite GlO;exact HmidP|unfold Yo;rewrite KeysT by(cbn;tauto);rewrite GlO;exact HmidP|exact AlM|lia|apply KeysT;cbn;tauto|apply KeysT;cbn;tauto|now rewrite(proj2 Mt),(proj2 Mo)|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|intros a Ha;apply KeepT;pose proof SpM as(_&HL);change(w2n Yz)with scratchStart in HL;lia]. }
pose proof(YCg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gsc Fr2)as Ge.
pose proof(YCg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ge Fr3)as Gm.
pose proof(YCg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Gm Fr4)as Go.
pose proof(YCg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Go Fr5)as Gt.
assert(Ws2:FLOOKUP(globals e)(strlit "ws")=FLOOKUP(globals sc)(strlit "ws"))by now rewrite GlE.
assert(Ws3:FLOOKUP(globals mid)(strlit "ws")=FLOOKUP(globals e)(strlit "ws"))by exact(YHU _ _ _ _ _ _ _ Ce wrapper_path_keeps_ws Steps1).
assert(Ws4:FLOOKUP(globals o)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws"))by now rewrite GlO.
assert(Ws5:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals o)(strlit "ws")).
{ exact(YbI(strlit "ws")_(Ybx(strlit "ws")10)Yfv open_keeps_ws(set_locals ls(dec_clock o))t _(proj1 Mo)Run). }
pose proof Gsc as(hp1&old1&fresh1&warm1&HpS&_&_&BT&TF&FM&MF&FH&_).
assert(hp1=hp)by(unfold Yo in HpS;rewrite(proj1 Ptr)in HpS;injection HpS as E0;exact(eq_sym E0)).
subst hp1.
assert(Tx1:w2n tx<=w2n hp)by lia.
assert(Tx2:w2n tx<=w2n stop2)by lia.
assert(TxB:w2n bs<=w2n tx)by lia.
destruct(placed_cache_frame sc e hp hp tx bs world item Fr2 Tx1 Ws2 Cached Pl0 TxB)as(C2&Pl2).
destruct(placed_cache_frame e mid hp stop2 tx bs world item Fr3 Tx1 Ws3 C2 Pl2 TxB)as(C3&Pl3).
destruct(placed_cache_frame mid o stop2 stop2 tx bs world item Fr4 Tx2 Ws4 C3 Pl3 TxB)as(C4&Pl4).
destruct(placed_cache_frame o t stop2 stop2 tx bs world item Fr5 Tx2 Ws5 C4 Pl4 TxB)as(C5&Pl5).
subst p.
assert(Fp:Yeev(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))msg bs te tab ak)by exact Ft.
destruct(Y1R input ctxt s0 k o ls rt t child lower D U1 P1 Ro Ent Run Tt)as(Pk&Lay).
assert(Bd:forall i,i=152 \/i=160 ->w2n(Yaa(memory o)msg i)+32<=scratchStart).
{ pose proof Fo as(_& (_&G152) & (_&G160) &_);unfold Yj in G152,G160.
intros i[->| ->];unfold Yaa;[rewrite G152|rewrite G160];cbn[theWord];lia. }
pose proof Fo as(_& (_&G152) &_).
destruct(YdEt input ctxt s0 k o ls rt t child lower D U1 P1 Ro Ent Run Tt msg tab Mf Msg G152 Bd)as(Hw&L176&_&_).
assert(LinksP:Ybg(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))child msg).
{ split;[|exact L176].
destruct Hw as(tb&_&H168&H152);unfold Yaa;unfold Yj in H168,H152;change(memory(set_var(strlit "child")(ValWord child)(set_locals(locals o)t)))with(memory t);rewrite H168,H152;reflexivity. }
exists fence,first,te,tab,ak;split;[exact Fp|split;[exact WLow|split;[exact WGap|]]].
split;[exact Lay|split;[exact Pk|split;[exact L112|split;[exact Hw|split;[exact LinksP|]]]]].
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|split;[exact OriginCache|split;[exact C5|split;[exact Pl5|split;[exact Gap0|split;[exact Gt|split;[exact Gaps|]]]]]]].
assert(KeepAll:forall a,w2n a+8<=w2n hp ->memory t a=memory sc a).
{ intros a Fa;assert(Fb:w2n a+8<=w2n stop2)by lia.
exact(eq_trans(table_older_words _ _ _ _ Fr5 a Fb)(eq_trans(table_older_words _ _ _ _ Fr4 a Fb)(eq_trans(table_older_words _ _ _ _ Fr3 a Fa)(table_older_words _ _ _ _ Fr2 a Fa)))). }
split;[|split;[intros a Fit;apply KeepAll;lia|split;[unfold Yj;apply KeepAll;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|]]].
{ intros kb Low.
pose proof(YiNN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(PrefixSc kb Low)Fr2 Ws2)as K2.
pose proof(YiNN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K2 Fr3 Ws3)as K3.
pose proof(YiNN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K3 Fr4 Ws4)as K4.
pose proof(YiNN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ K4 Fr5 Ws5)as K5.
exact(YxV world item kb bs pl rows n bo arr tx log builder msg fence first t(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))
(fun _ _=>eq_refl)eq_refl eq_refl eq_refl(fun _ _=>eq_refl)K5). }
split;[|split;[destruct S152 as(_&S152);destruct Slot152 as(_&S1);rewrite S152 in S1;injection S1 as E0;exact E0|split;[pose proof Gsc as(? & ? & ? & ? &_&_&_&_&_&_&_&_&_&T0&_);exact T0|split]]].
2:{ intros address Old1.
refine(YebN sc t bs pl rows n bo arr tx log builder hp address(Yoe sc bs pl rows n bo arr tx log builder msg fence first _(fun _ _ O=>O)Gsc)
(proj1 Ptr)ltac:(rewrite(proj2 Mt),(proj2 Ms);reflexivity)KeepAll _ Old1).
intros key I;assert(Ks:List.In key YqC)by(cbn in I|-*;tauto).
pose proof open_keeps_journal as Checks;rewrite List.forallb_forall in Checks.
rewrite(YbI key _(Ybx key 10)Yfv(Checks key I)(set_locals ls(dec_clock o))t _(proj1 Mo)Run).
change(FLOOKUP(globals o)key=FLOOKUP(globals sc)key);rewrite GlO,<-GlE.
exact(Yz9 key(YiO2 key Ks)e mid YdG hp fp sp Ce PtrE Ord Steps1). }
2:{ intros Older.
pose proof Fr5 as[_ HpT _ _ _ _ _ _ _].
assert(ByteT:be t=be sc).
{ transitivity(be o);[exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|].
rewrite(YGy _ _ _ _ Ro),(YGy _ _ _ _ Rc);reflexivity. }
apply(YHr t(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))eq_refl eq_refl eq_refl).
refine(Y52 sc t bs pl rows n bo arr tx log builder(Yoe sc bs pl rows n bo arr tx log builder msg fence first _(fun _ _ O=>O)Gsc)
(Yoe t bs pl rows n bo arr tx log builder msg fence first _(fun _ _ O=>O)Gt)hp stop2(proj1 Ptr)HpT ltac:(lia)ltac:(rewrite(proj2 Mt),(proj2 Ms);reflexivity)ByteT _ Older).
intros h a H0 _ Fit;unfold Yo in H0;rewrite(proj1 Ptr)in H0;injection H0 as<-;exact(KeepAll a Fit). }
intros dir floor area Scan;exists hp,stop2;split;[lia|split;[exact SpanM|]].
set(regions:=YS bs pl rows n bo arr tx log builder fence first)in*.
assert(Catalog_keys:forall key,List.In key[strlit "bal_accounts";Yag false] ->FLOOKUP(globals mid)key=FLOOKUP(globals e)key/\FLOOKUP(globals t)key=FLOOKUP(globals o)key).
{ intros key I;split.
- pose proof wrapper_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
exact(Yz9 key(Reflected key ltac:(cbn in I|-*;tauto))e mid YdG hp fp sp Ce PtrE Ord Steps1).
- pose proof open_keeps_catalog as Checks;rewrite List.forallb_forall in Checks.
exact(YbI key _(Ybx key 10)Yfv(Checks key I)(set_locals ls(dec_clock o))t _(proj1 Mo)Run). }
pose proof(Catalog_keys _(or_introl eq_refl))as(Am&At');pose proof(Catalog_keys _(or_intror(or_introl eq_refl)))as(Im&It).
destruct(YiNy sc e hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first area regions(fun _ _ O=>O)Ms Gsc Scan Fr2 ltac:(now rewrite GlE)ltac:(now rewrite GlE))as(We&Se).
pose proof(Yd01 e mid bs tx msg fence first hp stop2 regions We(proj1 PtrE)HmidP AlM ltac:(lia)
(YHU _ _ _ _ _ _ _ Ce(proj1 wrapper_allocation_keys)Steps1)(YHU _ _ _ _ _ _ _ Ce(proj2 wrapper_allocation_keys)Steps1)ltac:(now rewrite(proj2 Mm),(proj2 Me'))ltac:(rewrite(YGy _ _ _ _ Rw),(YGy _ _ _ _ Re);reflexivity)KeepMid)as Wm.
destruct(YiNy e mid hp stop2 bs pl rows n bo arr tx log buf cell dir floor msg fence first area regions(fun _ _ O=>O)Me' We Se Fr3 Am Im)as(_&Sm).
set(owns:=Yah regions hp stop2)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len O;now left).
destruct(YiNy mid o stop2 stop2 bs pl rows n bo arr tx log buf cell dir floor msg fence first area owns
Cover Mm Wm Sm Fr4 ltac:(now rewrite GlO)ltac:(now rewrite GlO))as(Wo&So).
destruct(YiNy o t stop2 stop2 bs pl rows n bo arr tx log buf cell dir floor msg fence first area owns
Cover Mo Wo So Fr5 At' It)as(Wt&St).
split;[exact Wt|].
exact(YXk t(set_var(strlit "child")(ValWord child)(set_locals(locals o)t))bs pl rows n bo arr tx log buf cell dir floor area eq_refl St).
Qed.
Theorem YiOC input ctxt s0 k x lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Yce x ->exists p s o child(t:state 64 HostMemory.HostMemory)msg,reached QG.entry_call start Yay p/\evaluate(preparation,p)=(None,s) /\clock x<=clock s/\
(exists z,evaluate(Yq0,z)=(None,x) /\Yy z=Yy s/\exists w,Ya z(strlit "snapshot")w) /\
reached QG.entry_call start root_open o/\Ya o(strlit "msg")msg/\p=set_var(strlit "child")(ValWord child)(set_locals(locals o)t) /\
((exists w,reached QG.entry_call start Ye5 w/\Ya w(strlit "msg")msg) \/
(exists sc m,reached QG.entry_call start YcP sc/\Ya sc(strlit "m")m) \/
(exists sc,reached QG.entry_call start Yhl sc/\Ya sc(strlit "m")msg/\clock p<=clock sc/\reached Yhl sc Yay p/\
forall sys,reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yhl sc ->lower<=clock sc ->lower<=clock t ->forall bs pl rows n bo arr cell,YbR sys bo arr pl rows n bs cell ->YdW start sys bs arr ->w2n bs+80<=w2n(YE bs) ->exists fence first te tab ak,Yeev p msg bs te tab ak/\w2n msg+176<=w2n tab/\w2n tab+88<=w2n ak/\
opened_child_layout p child/\Yl6 p child/\Yj p child 112=Word msg/\
Ydf p child msg/\Ybg p child msg/\
exists tx log buf,w2n(YE bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Yba start world/\YaC sys world item/\
YbX p tx world item/\Ycf p world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YV log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
YcW p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Yto bs tx msg item/\
(forall kb,w2n kb+32<=w2n world ->YbG p world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\
(forall a,w2n a+8<=w2n bs ->memory p a=memory sc a) /\Yj p msg 24=Yj sc msg 24/\
(forall dir floor area,Yn6 sc bs pl rows n bo arr tx log buf cell dir floor area ->exists packet stop,w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\
YaT p bs tx msg fence first(Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) /\
Yn6 p bs pl rows n bo arr tx log buf cell dir floor area) /\tab=first/\FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\
(forall address,YMB sc tx log address ->YMB p tx log address) /\
(Yax sc ->Yax p))).
Proof.
intros D start U P At.
destruct(YiOB input ctxt s0 k x lower D U P At)as(p&s&o&child&t&msg&Rp&Prep&Tx&Snapshot&Ro&Msg&Ep&Cases).
exists p,s,o,child,t,msg;do 7(split;[assumption|]).
destruct Cases as[Cre|[Ord|Sys]];[left;exact(YiO9 _ _ _ _ Cre)|right;left;exact(YiOA _ _ _ _ Ord)|right;right;exact Sys].
Qed.
End QYY.
Module QcTF.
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
Import alignment.
Import QaA QlS Qjp QhH QB1 QY Qky QvW Qbg QD9 QaH QQ QaK Qdj Qe2 Qmi Qab Qbl Qjz Qga QJ Qac Qah QZ6 Q7s Qc0 Qe9 Qaa QN Qae Qbo QcF.
Import Base.
Import words.
Import Qav Qaj Qab Q7s QcSw Qi0 QaA QlS Qjp QhH Qcf QB1 Qar QjF QY QT Qky Qan Qbg QD9 QaN QaK Qw3 Qa6 QSV Qe2 Qmi Qai Qaf QJ Qb8 Qac Qc0 Qb4 Qe9 Qaa QN Qas QG Qaz Qae Qbf Qad QcF QU QaG Qak QaL QaE Qat Qg2 Qyp QbY Qbl QaV QZ6 Qbo QAI QcSp QZ QgP QQ Qdj QvW Qjz QgE QVF QcSx QcSy QcSz QcT5.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
 
Theorem YiOD input ctxt s0 k sys s post z x snap lower child bs pl rows n bo arr tx log buf msg te fence first ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yay s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(preparation,s)=(None,post) ->lower<=clock post ->evaluate(Yq0,z)=(None,x) ->Yy z=Yy post ->Ya z(strlit "snapshot")snap ->reached QG.entry_call start Yce x ->opened_child_layout s child ->Yj s child 112=panSem.Word msg ->Yg1 s msg te ->YfZ s msg bs ->Ydf s child msg ->let builder:=BuilderKeyBuffer buf in
let owns:=Ymu ws item bs pl rows n bo arr tx log builder fence first in
YcW s bs pl rows n bo arr tx log builder msg fence first ->Yak bs tx ->w2n YG<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Yba start ws ->YbX s tx ws item ->Ycf s ws bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->YbG s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YaT x bs tx msg fence first owns/\YbX x tx ws item/\Ycf x ws bs.
Proof.
intros D start Sys Visit Prior Saved Prep Cut Store Same Snap Launch Layout Link Empty Input Warm builder owns Group Order Floor Bs Work Cache Place Away Prefix0.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(PrepSite:reached Yay s preparation s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(RootPrep:reached QG.entry_call start preparation s)by exact(Yn _ _ _ _ _ _ Root PrepSite).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
assert(U:YD QG.entry_call start(lower+1))by(intros p x0 f args b ls sh C0 S A E B;exact(Prior p x0 f args b ls sh C0 S A E ltac:(lia))).
assert(P:YC QG.entry_call start(lower+1))by(intros tag x0 sp fp S B;exact(Saved tag x0 sp fp S ltac:(lia))).
 
assert(Ready:YaT post bs tx msg fence first owns/\YbX post tx ws item/\Ycf post ws bs).
{ assert(Step:forall finish:state 64 HostMemory.HostMemory,memaddrs finish=memaddrs s ->be finish=be s ->Yy post=Yy finish ->YaT finish bs tx msg fence first owns ->YbX finish tx ws item ->Ycf finish ws bs ->YaT post bs tx msg fence first owns/\YbX post tx ws item/\Ycf post ws bs).
{ intros finish Domain Byte Eq G C Pl.
destruct(evaluate_invariants _ _ _ _ Prep)as(Dp&_&Bp&_).
assert(Dom:memaddrs post=memaddrs finish)by now rewrite Dp,Domain.
assert(B:be post=be finish)by now rewrite Bp,Byte.
split;[exact(Yd5Q finish post bs pl rows n bo arr tx log builder msg fence first owns(fun _ _ O=>or_introl O)G Eq Dom B)|].
destruct G as(h&_&_&_&_&_&_&BT&_).
refine(YiNR finish post tx bs ws item C Pl ltac:(lia)Dom B _ _).
- rewrite(f_equal snd Eq:globals post=globals finish);reflexivity.
- intros;rewrite(f_equal fst Eq:memory post=memory finish);reflexivity. }
destruct(YaL YI preparation s)as(work&W).
destruct(YBp s post work(proj1 Ms)Prep W)as[(Data&_)|(depth&finish&v&j&_&Entry&Call&_&Data&_&_&At)].
- exact(Step s eq_refl eq_refl Data(YiNQ s bs pl rows n bo arr tx log builder msg fence first ws item kb Group Prefix0)Cache Place).
- pose proof(path_mapped _ _ _ _ Ms(Yn _ _ _ _ _ _ PrepSite At))as Md.
pose proof(f_equal fst Entry:memory depth=memory s)as Mem.
pose proof(f_equal snd Entry:globals depth=globals s)as Gl.
pose proof Layout as(Record&Active&_).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:Yj depth child 112=panSem.Word msg)by(unfold Yj;now rewrite Mem).
assert(Env:Yg1 depth msg te)by(unfold Yg1,Yj in*;now rewrite Mem).
destruct Env as(_&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycg depth child 112 Md Record);[lia|reflexivity]).
destruct(YPE false depth finish child msg te v(proj1 Md)Ev Dom K Te Zero Call)as(dispatch&ended&val&Here&Frame&Eval&End).
pose proof(Yn _ _ _ _ _ _ At Here)as PrepDispatch.
pose proof(Yn _ _ _ _ _ _ PrepSite PrepDispatch)as Route.
pose proof(Yn _ _ _ _ _ _ Visit Route)as Site.
pose proof(path_mapped _ _ _ _ Ms Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Dt:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D1:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&BT&TF&FM&MF&FH&_).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold Yo;rewrite G;exact Ptr.
- intros;now rewrite Dt. }
assert(Ws:FLOOKUP(globals dispatch)(strlit "ws")=FLOOKUP(globals s)(strlit "ws"))by now rewrite G.
destruct(QZ6.placed_cache_frame s dispatch hp hp tx bs ws item Fr ltac:(lia)Ws Cache Place ltac:(lia))as(Cdis&Pd).
pose proof(YiNN s dispatch ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp Prefix0 Fr Ws)as Next.
pose proof(YCg s dispatch bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as Act.
pose proof(YiNQ dispatch bs pl rows n bo arr tx log builder msg fence first ws item kb Act Next)as Own.
assert(Args:YfZ dispatch msg bs)by(unfold YfZ,Yj in*;now rewrite Dt).
assert(Handle:Ydf dispatch child msg)by(unfold Ydf,Yj in*;now rewrite G,Dt).
assert(Slot:Yan dispatch child 112 msg)by(change(Yan(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(Cells:YdT child).
{ apply YkQ;rewrite<-(proj2 Mc);apply(Ycg dispatch child _ Mc Record);
[lia|reflexivity|lia|reflexivity]. }
assert(Ord:Yge dispatch(child+n2w 168)%w).
{ apply(Yug start s depth dispatch lower child _ M(Yae _ _ _ D)U P RootPrep ltac:(lia)Layout At Entry Here).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
assert(Done:lower<=clock(snd(evaluate(YaI,dispatch)))).
{ pose proof(YaO _ _ _ _ PrepDispatch)as T;rewrite Prep in T;cbn[snd]in T;lia. }
destruct(YiNl input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log buf msg fence first ws item
D Sys Site Prior Saved Done Cells Record Slot Handle Args Bs Work Cdis Pd Away Own Order Floor Ord Eval)as(Ge&Ce&Qe).
destruct(evaluate_invariants _ _ _ _ Eval)as(De&_&Be&_).
refine(Step ended _ _ _ Ge Ce Qe).
+now rewrite De,D1.
+now rewrite Be,Byte.
+rewrite Data;exact(f_equal Yy End:Yy(Yl finish)=Yy(Yl ended)). }
 
destruct Ready as(Tables&Cached&Pl).
pose proof(path_mapped _ _ _ _ M Launch)as Mx.
destruct(Yd9u input ctxt s0 k lower s D U P RootPrep ltac:(lia))as(rec&Cur&Bottom&Room).
pose proof(YMT s post(proj1 Ms)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(f_equal fst Same:memory z=memory post)as Mz;pose proof(f_equal snd Same:globals z=globals post)as Gz.
assert(Ea:eval z(Yfs(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply YdC;rewrite Gz;exact Key).
assert(Ew:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))by exact Snap.
destruct(YbK _ _ _ _ _ _ Ea Ew Store)as(_&_&Keep).
destruct(Ybl _ _ _ _ Store)as(_&Gs).
assert(Gl:globals x=globals post)by now rewrite Gs.
destruct(evaluate_invariants _ _ _ _ Prep)as(Dp&_&Bp&_).
assert(Dom:memaddrs x=memaddrs post)by now rewrite(proj2 Mx),Dp,(proj2 Ms).
assert(Byte:be x=be post)by(rewrite Bp,(reached_byte_order _ _ _ _ Launch),(reached_byte_order _ _ _ _ Root);reflexivity).
pose proof Tables as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&_).
assert(Words:forall a,w2n a+8<=w2n hp ->memory x a=memory post a).
{ intros a Bound;rewrite<-Mz;apply Keep;intro Eq;subst a.
rewrite Yq in Bound by lia;change(w2n Yz)with scratchStart in Hi;lia. }
split.
- refine(YHE post x bs tx msg fence first owns hp hp Tables Hp _ Al(conj(N.le_refl _)Hi)_ _ Dom Byte Words).
+unfold Yo;now rewrite Gl.
+now rewrite Gl.
+now rewrite Gl.
- refine(YiNR post x tx bs ws item Cached Pl ltac:(lia)Dom Byte _ _).
+now rewrite Gl.
+intros;apply Words;lia.
Qed.
End QcTF.
Module QTL.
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
Import QaA QlS QhH QT QZ QbD QaF Qaj Qiz QbG QYU QQ QaK QAI Qab Qai QbnP Qeg Q5P QJ Qac QcSp Qc0 QbnD Qb4 Qaa QN QG Qgx Qae QcF.
Import Base Classical.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QlS QhH Qp6 Q8N Qar QY QbV QaF QaD QaK Qa6 Qcg Qai Qeg QJ Qac Qfm Qid QcT9 Qc0 Qct QN Qb52 Qaq Qas QG QcF Qam Qbm QQ QgP Qb4 Qfc QcT6 QcTA.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yh.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Lemma YiOE {F}(s y:state 64 F):code s=Yh ->evaluate(start_call,s)=(None,y) ->exists en mid rv,child_run start_call s(Yi guestFn_frame_start)en/\Yl en=Yl s/\
evaluate(Yi guestFn_frame_start,en)=(Some(panSem.Return rv),mid) /\Yl y=Yl mid.
Proof.
intros C Run.
destruct(Yc5 s y None _ _ Run)as(body&ls&rt&v&mid&Ent&Body&Eq&_).
pose proof Ent as(vs&_&L&_).
assert(Fn:exists ps,FLOOKUP Yh(strlit "frame_start")=Some(ps,(Yi guestFn_frame_start,One)))by(eexists;vm_compute;reflexivity).
destruct Fn as(ps&Fn).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn L)as E;subst body.
exists(set_locals ls(dec_clock s)),mid,v;split;[exact(called_run _ _ _ _ _ _ _ Ent)|split;[reflexivity|exact(conj Body Eq)]].
Qed.
 
Theorem YiOF input ctxt s0 k lower s y head child bs pl rows n bo arr tx log builder msg fence first ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yce s ->lower<=clock s ->YF s child ->YaT s bs tx msg fence first(Ymu ws item bs pl rows n bo arr tx log builder fence first) ->YjR s child ->Ycf s ws bs ->YbX s tx ws item ->evaluate(start_call,s)=(None,y) ->Yl head=Yl y ->YaT head bs tx msg fence first(Ymu ws item bs pl rows n bo arr tx log builder fence first) /\
YbX head tx ws item/\Ycf head ws bs.
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache StartRun Head.
set(owns:=Ymu ws item bs pl rows n bo arr tx log builder fence first).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ Map0 Site)as Mx.
destruct(YiOE s y(proj1 Mx)StartRun)as(en&mid&rv&Edge&Start&Body&Back).
assert(Entry:reached Yce s(Yi guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_left_run _ _ _)]|exact Edge]. }
rewrite Back in Head.
destruct(YWD input ctxt s0 k lower s child D Prior Saved Site Time Active)as(rec&Frame&Cur&Floor&Gap).
pose proof Map0 as Map.
pose proof(Yn _ _ _ _ _ _ Site Entry)as At.
assert(Empty:Ybh en).
{ exact(Yez input ctxt s0 k QG.entry_call(Yi guestFn_frame_start)en(strlit "evm_empty")D At ltac:(cbn;auto)). }
pose proof(f_equal(@globals _ _)Start:globals en=globals s)as Gl.
assert(Ev:YF en child)by(unfold YF;now rewrite Gl).
assert(Rec:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl.
assert(Q:YjR en child)by(change(YjR(Yl en)child);now rewrite Start).
pose proof Own as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&_).
assert(Bound:w2n tx<=scratchStart)by(change(w2n hp<=scratchStart)in Hi;lia).
pose proof(path_mapped _ _ _ _ Map At)as M.
destruct(Yh0u en mid child rec rv tx ws item
M Empty Ev Rec Frame Floor Gap Q Bound(Yh0b s en tx ws item Start Cache)Body)as(Cached&_&Words).
change(YaT(Yl head)bs tx msg fence first owns/\
YbX(Yl head)tx ws item/\Ycf(Yl head)ws bs).
rewrite Head.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Ge:YaT en bs tx msg fence first owns)by(change(YaT(Yl en)bs tx msg fence first owns);rewrite Start;exact Own).
assert(He:Yo en hp)by(unfold Yo;rewrite Gl;exact Hp).
split.
- destruct(YdAH en mid child rec rv M Empty Ev Rec Frame Gap Q Body)as(Keys&Keep).
change(YaT mid bs tx msg fence first owns).
apply(YHE en mid bs tx msg fence first owns hp hp Ge He);try assumption.
+unfold Yo;rewrite Keys by(cbn;tauto);exact He.
+lia.
+apply Keys;cbn;tauto.
+apply Keys;cbn;tauto.
+intros a Limit;apply Keep;destruct Frame as(_&Top&_);change(w2n child+280<=2965299200)in Top.
change(w2n hp<=scratchStart)in Hi;split.
*intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
*intro Eq;subst a;rewrite Yq in Limit by(change(dimword 64)with 18446744073709551616;lia);lia.
- split;[exact Cached|].
assert(Pe:Ycf en ws bs)by(change(Ycf(Yl en)ws bs);now rewrite Start).
pose proof(Yh0b s en tx ws item Start Cache)as Ce.
refine(proj2(YiNR en mid tx bs ws item Ce Pe ltac:(lia)Dom Byte _(fun a _=>Words a))).
now rewrite(proj1 Cached),(proj1 Ce).
Qed.
Theorem YiOG input ctxt s0 k lower s y head child bs pl rows n bo arr tx log buf msg fence first ws item:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yce s ->lower<=clock s ->YF s child ->YaT s bs tx msg fence first(Ymu ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) ->YjR s child ->Ycf s ws bs ->YbX s tx ws item ->evaluate(start_call,s)=(None,y) ->Yl head=Yl y ->sourceBase<=w2n ws ->Yak bs tx ->Yto bs tx msg item ->
(forall b len,YZ item b len ->YV log YJ b len) ->YaT head bs tx msg fence first(Ymu ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first) /\
YbX head tx ws item/\Ycf head ws bs/\
forall address,YGp head tx log address ->Yne(Yc0 head) ->YIA head ->forall ev rec tail,YaM(Yc0 head)ev rec tail ->YfG bs pl rows n bo arr tx log buf msg fence first(Yc0 head)((ev,rec)::tail).
Proof.
intros D start Prior Saved Site Time Active Own Quiet Place Cache StartRun Head Base Order Gaps Journal.
destruct(YiOF input ctxt s0 k lower s y head child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item
D Prior Saved Site Time Active Own Quiet Place Cache StartRun Head)as(Group&Cached&Pl).
split;[exact Group|split;[exact Cached|split;[exact Pl|]]].
intros address Seed Root Fields ev rec tail Chain.
pose proof Cached as(_& (_&Slot) &_&Room&_).
pose proof Pl as(_&_&_&tab&_&_&_&_&Eq&Before&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(Yew3 bs pl rows n bo arr tx log buf address msg fence first(w2n tx)head _
Group(fun _ _ H=>or_introl H)ltac:(lia)Seed)as Live.
pose proof(proj1(proj2(proj2 Seed)))as Log.
exact(YiNq head bs pl rows n bo arr tx log buf msg fence first ws item address
Root Fields Group Cached Pl Base Order(fun b len Seg=>proj1(Gaps b len Seg))Gaps Journal ltac:(lia)
(YxU bs pl rows n bo arr tx log buf address msg fence first(w2n tx)head(Yc0 head)eq_refl Live)ev rec tail Chain).
Qed.
End QTL.
Module QN6.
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
Import QMt Qb2 QT Qca Qai QJ QeT Qaa QN QG Qlg.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiOH input ctxt s0 k b sys lower bs arr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaV b ->reached YaV b(Yi guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs) ->YdW start b bs arr.
Proof.
intros D start U P At Site Time B.
destruct(placed_cache_at_beacon input ctxt s0 k sys lower D(Yn _ _ _ _ _ _ At Site)Time U P)as(b0&hp&world&base&bo&item&At0&_&H&_&Name&Early&Work&Cache&_&_&Place&_).
pose proof(YfH start b b0(evaluate_decls_functions _ guestAst s0 D)At At0)as<-.
rewrite B in Name;injection Name as<-.
exists hp,world,item;refine(conj H(conj Work(conj Cache(conj Place _)))).
intros c len Seg;left;exact(Early c len Seg).
Qed.
Lemma YiOI {F}(s:state 64 F)bo arr pl rows n bs c bo0 arr0 pl0 rows0 n0 bs0 c0:YbR s bo arr pl rows n bs c ->YbR s bo0 arr0 pl0 rows0 n0 bs0 c0 ->bs=bs0/\arr=arr0.
Proof.
intros((B&_) & (idx&h&key&log&hdr&tab&_&_&_&_&_&_&_&_& (O&_&_&Fields) &_) &_)
((B0&_) & (idx0&h0&key0&log0&hdr0&tab0&_&_&_&_&_&_&_&_& (O0&_&_&Fields0) &_) &_).
rewrite B in B0;injection B0 as<-;rewrite O in O0;injection O0 as<-.
destruct(Fields 56 arr(or_introl eq_refl))as(_&_&A).
destruct(Fields0 56 arr0(or_introl eq_refl))as(_&_&A0).
rewrite A in A0;injection A0 as<-;auto.
Qed.
End QN6.
Module QcTG.
Import QaM Qbz Qdw QOD QahH Qbw QaiI.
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
Import QnD Qob QCi Qca Qez Qb1 Qar Qahn QGu QiH Qc2 Qwr Qfc Qauz Qav0 QaZ Qan QbT QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qav QrH Qa6 Qa7 Qcy Qr7.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yi guestFn_ext_code_of).
Local Abbreviation Yx0:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yll).
Import Qav1 Qob Qca Qez Qtx Qb1 Qar QaA QCB QbP Qa6 QrH QbT Qa7 QQC QK5 QOD QPv Qbz QiH Qdm QaX Qbf QQw QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qae Qav Qan QtD QaH QY QahH Qdw Qbw QaiI Qr7 QNN QKB QL7.
Theorem YiOJ input ctxt s0 k out sys sc lower bs pl rows n bo arr cell msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached body sys Yhl sc ->lower<=clock sc ->Ya sc(strlit "m")msg ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\
Yj sc msg 24=Word target/\memory sc target=memory sys target.
Proof.
intros D start Out Site U P W Time Name S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YefC sys sc(proj1 Ms)W)as(mid&ls&rt&ev&post&Fresh&Ent&Call&Mid&Next&Route).
set(ready:=set_var(strlit "code")ev(set_locals(locals mid)post))in*.
pose proof(path_mapped _ _ _ _ Ms Next)as Mr.
pose proof(path_mapped _ _ _ _ Ms Mid)as Mm.
pose proof(YaE _ _ _ _(YdJ _ _ _ _ _ Route))as Ts.
assert(PostTime:lower<=clock post)by(change(clock sc<=clock post)in Ts;lia).
assert(Clock:lower<=clock mid)by(pose proof(YaE _ _ _ _(YdJ _ _ _ _ _ Route));pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock post<=clock(dec_clock mid))in T;unfold dec_clock in T;cbn in T;lia).
assert(Before:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
assert(FreshSite:reached QG.entry_call start Qc2.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof S as C.
destruct C as((Bs&_&_&Rlo&Rend&_)&_&Ix&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Bound&Buf&KeyEnd&Block&Cell&Buffer&Key).
destruct(YeG1 start sys mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base FreshSite U P Before Fresh ltac:(lia)Bs Ix Dir Views Address(proj2 Bound)Buf CellFit KeyEnd Block Cell Buffer Key)as(tx&log&_&JournalName&Align&KeyLow&KeyFit&Group&Catalog).
rename keybuf into buf.
pose proof(YeCV start sys mid lower bo arr pl rows n bs cell M Base U P Clock FreshSite Fresh S)as Prior.
destruct(YefD mid ls rt(proj1 Mm)Ent)as(target&Target&Addr).
set(ent:=set_locals ls(dec_clock mid))in*.
assert(Visit:reached body sys ext_body ent)by(eapply reached_child;[exact Mid|exact(bound_run _ _ _ _ _ _ _ ls rt Ent)]).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(YhL _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y7D input ctxt s0 k sys target D At Origin)as(owner&OwnB&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in OwnB;injection OwnB as<-.
destruct(Y4P start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Yo7 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Yvg input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as StorageOrder.
pose proof Prior as(_&_&_&h&dir&parts0&records0&zones0&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ apply(YeGG start sys mid lower bs pl rows n bo arr M Base FreshSite U P Before(proj1(proj2(proj2 S)))Fresh);lia. }
assert(Observed:
(Ya1 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(YeGE bs pl rows n bo arr tx log buf cell directory floor CellFit KeyFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out(Yn _ _ _ _ _ _ Site Visit)
(YHl bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(probeHp&os&fs&Hp&_&High&BsFit&TxFit&_).
exact(eq_trans(YeGH input ctxt s0 k sys u finish probeHp target lower res
D At(Yn _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done&SeenPost).
pose proof(proj1 Done)as(hp1&os&fs&Ptr&_&Hi&BsFit&TxFit&_).
assert(ReadyPtr:Yo ready hp1)by exact Ptr.
destruct(Y1k sys ready sc hp1 Ms Mr ReadyPtr Hi Next Route)as(m&Nm&LowMsg&_&Keep).
pose proof(Yn _ _ _ _ _ _ At W)as Full.
destruct(YdZV _ _ _ _ body start sys sc system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M)At W)as(parent&Self&Path).
pose proof(YcvN sys parent(proj1 Ms)Self)as<-.
assert(TargetSc:Ya sc(strlit "target")target).
{ unfold Ya;rewrite(Ymc _ _ _ _(strlit "target")_ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(YdbK start sc msg target lower M Base Full U P Time Name TargetSc)as AddressSlot.
exists target;split;[exact Origin|split;[exact Lo|split;[exact Near|split;[exact AddressSlot|]]]].
rewrite Keep by lia;exact SeenPost.
Qed.
End QcTG.
Module QcTH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY QbY QvW QtA Qb4c Qb4y QQ QaK Qdj Qe2 Qmi Qab QaE Qbl Qga QJ Qah Qaa QN Qat Qac.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YiOK {F}(s t:state 64 F)child msg te tx:mapped s ->opened_child_layout s child ->Yj s child 112=Word msg ->Yg1 s msg te ->evaluate(preparation,s)=(None,t) ->
(forall depth dispatch ended v,reached preparation s YaY depth ->Yy depth=Yy s ->reached YaY depth YaI dispatch ->Yl dispatch=Yl depth ->evaluate(YaI,dispatch)=(Some(panSem.Return v),ended) ->YJ0 dispatch ended tx) ->YJ0 s t tx/\FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M(Rec&Ev&_)Link(Size&_&Env&Zero)Run Keep.
destruct(YaL YI preparation s)as(k&Work).
destruct(YBp s t k(proj1 M)Run Work)as[(MG&_)|(depth&finish&rv&j&Code&InData&Body&_&OutData&_&_&At)].
{ injection MG as Mem Gl;split;[exact(Yeuu s t tx Mem)|now rewrite Gl]. }
pose proof(path_mapped _ _ _ _ M At)as Md.
injection InData as Mem Gl;injection OutData as Back Names.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by now rewrite Gl.
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
assert(E:Yj depth msg 8=Word te)by(unfold Yj;now rewrite Mem).
assert(Z:Yj depth te 152=Word(n2w 0))by(unfold Yj;now rewrite Mem).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycg depth child 112 Md Rec);[lia|reflexivity]).
split.
- destruct(YPE false depth finish child msg te rv Code Ed Dom L E Z Body)as(en&last&v&Site&Init&Call&End).
assert(Data:Yy en=Yy s)by(unfold Yy;rewrite(f_equal(@memory _ _)Init:memory en=memory depth),
(f_equal(@globals _ _)Init:globals en=globals depth),Mem,Gl;reflexivity).
specialize(Keep depth en last v At ltac:(unfold Yy;now rewrite Mem,Gl)Site Init Call).
intros a A;rewrite Back,(f_equal(@memory _ _)End:memory finish=memory last),Keep.
+now rewrite(f_equal fst Data:memory en=memory s).
+unfold Qb4c.journal_header,Yj;now rewrite(f_equal fst Data:memory en=memory s).
- assert(Cells:YdT child).
{ apply YkQ;rewrite<-(proj2 Md);apply(Ycg depth child _ Md Rec);
[lia|reflexivity|lia|reflexivity]. }
rewrite Names,<-Gl;exact(Yd9a depth finish child msg te _ Md Ed Rec Cells L Size E Z Body I).
Qed.
End QcTH.
Module QcTI.
Import QaM Qbz Qdw QOD QahH Qbw QaiI.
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
Import QnD QCi Qahn QGu Qc2 Qwr Qfc Qauz Qav0 QaZ Qcy.
Import Qag QazG Qxm Qd4 QeH Qbi QfC Qav1 Qob Qca Qez Qtx Qb1 Qar QaA QCB QbP Qa6 QrH QbT Qa7 QQC QK5 QOD QPv Qbz QiH Qdm QaX Qbf QQw QG QT Qaf Qaj QaB Qai QU Qaz Qae Qav Qan QtD QaH QahH Qdw Qbw QaiI Qr7 Qav2 QazH QaD QcQ QaW QaQ QZ Qaq QY QbY QvW QtA Qb4c Qb4y QQ QaK Qdj Qe2 Qmi Qab QaE Qbl Qga QJ Qah Qaa QN Qat Qac Qaz0 QcK Qaz3 Qaz6 QayT QdQ Qayz Q6H QcTG QazI QcTH.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yi guestFn_ext_code_of).
Local Abbreviation Yx0:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yll).
Import Qav1 Qob Qca Qez Qtx Qb1 Qar QaA QCB QbP Qa6 QrH QbT Qa7 QQC QK5 QOD QPv Qbz QiH Qdm QaX Qbf QQw QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qae Qav Qan QtD QaH QY QahH Qdw Qbw QaiI Qr7 QNN QKB QL7.
Local Example system_constructor_rollback_globals:forallb(fun k=>tail_key_check k 6 YGu Yll)
[journal_key;strlit "journal";strlit "journal_cap"]=true.
Proof. vm_compute;reflexivity. Qed.
 
Lemma YiOL {F}(s t:state 64 F)child msg te:mapped s ->opened_child_layout s child ->Yj s child 112=Word msg ->Yg1 s msg te ->evaluate(preparation,s)=(None,t) ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M(Rec&Ev&_)Link(Size&_&Env&Zero)Run.
destruct(YaL YI preparation s)as(k&Work).
destruct(YBp s t k(proj1 M)Run Work)as[(MG&_)|(depth&finish&rv&j&Code&InData&Body&_&OutData&_&_&At)].
{ injection MG as Mem Gl;now rewrite Gl. }
pose proof(path_mapped _ _ _ _ M At)as Md.
injection InData as Mem Gl;injection OutData as Back Names.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by now rewrite Gl.
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
assert(E:Yj depth msg 8=Word te)by(unfold Yj;now rewrite Mem).
assert(Z:Yj depth te 152=Word(n2w 0))by(unfold Yj;now rewrite Mem).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycg depth child 112 Md Rec);[lia|reflexivity]).
assert(Cells:YdT child).
{ apply YkQ;rewrite<-(proj2 Md);apply(Ycg depth child _ Md Rec);
[lia|reflexivity|lia|reflexivity]. }
rewrite Names,<-Gl;exact(Yd9a depth finish child msg te _ Md Ed Rec Cells L Size E Z Body I).
Qed.
 
Theorem YiOM input ctxt s0 k out sys sc lower bs pl rows n bo arr cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached body sys Yhl sc ->lower<=clock sc ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists tx log address,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx) /\YMB sc tx log address.
Proof.
intros D start Out Site U P W Time S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YefC sys sc(proj1 Ms)W)as(mid&ls&rt&ev&post&Fresh&Ent&Call&Mid&Next&Route).
set(ready:=set_var(strlit "code")ev(set_locals(locals mid)post))in*.
pose proof(path_mapped _ _ _ _ Ms Next)as Mr.
pose proof(path_mapped _ _ _ _ Ms Mid)as Mm.
pose proof(YaE _ _ _ _(YdJ _ _ _ _ _ Route))as Ts.
assert(PostTime:lower<=clock post)by(change(clock sc<=clock post)in Ts;lia).
assert(Clock:lower<=clock mid)by(pose proof(YaE _ _ _ _(YdJ _ _ _ _ _ Route));pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock post<=clock(dec_clock mid))in T;unfold dec_clock in T;cbn in T;lia).
assert(Before:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
assert(FreshSite:reached QG.entry_call start Qc2.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof S as C.
destruct C as((Bs&_&_&Rlo&Rend&_)&_&Ix&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Bound&Buf&KeyEnd&Block&Cell&Buffer&Key).
destruct(YeG1 start sys mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base FreshSite U P Before Fresh ltac:(lia)Bs Ix Dir Views Address(proj2 Bound)Buf CellFit KeyEnd Block Cell Buffer Key)as(tx&log&_&JournalName&Align&KeyLow&KeyFit&Group&Catalog).
rename keybuf into buf.
pose proof(YeCV start sys mid lower bo arr pl rows n bs cell M Base U P Clock FreshSite Fresh S)as Prior.
destruct(YefD mid ls rt(proj1 Mm)Ent)as(target&Target&Addr).
set(ent:=set_locals ls(dec_clock mid))in*.
assert(Visit:reached body sys ext_body ent)by(eapply reached_child;[exact Mid|exact(bound_run _ _ _ _ _ _ _ ls rt Ent)]).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(YhL _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y7D input ctxt s0 k sys target D At Origin)as(owner&OwnB&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in OwnB;injection OwnB as<-.
destruct(Y4P start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Yo7 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Yvg input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as StorageOrder.
pose proof Prior as(_&_&_&h&dir&parts0&records0&zones0&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ apply(YeGG start sys mid lower bs pl rows n bo arr M Base FreshSite U P Before(proj1(proj2(proj2 S)))Fresh);lia. }
assert(Observed:
(Ya1 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
withdrawal_scan_catalog post bs pl rows n bo arr tx log buf cell directory floor) /\memory post target=memory sys target).
{ refine(YeGE bs pl rows n bo arr tx log buf cell directory floor CellFit KeyFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out(Yn _ _ _ _ _ _ Site Visit)
(YHl bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(probeHp&os&fs&Hp&_&High&BsFit&TxFit&_).
exact(eq_trans(YeGH input ctxt s0 k sys u finish probeHp target lower res
D At(Yn _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done&SeenPost).
assert(Zero:FLOOKUP(globals ready)journal_key=Some(ValWord(n2w 0))).
{ change(FLOOKUP(globals post)journal_key=Some(ValWord(n2w 0))).
rewrite(YebT ent post _(proj1 Mm)Call).
exact(Yebk sys mid(YP _ _(proj1 M)_ _ At)Fresh). }
pose proof Group as(groupHeap&groupOld&groupFresh&_&_&_&GroupOrder&_&_&TxName&_).
destruct(YNM start sys mid M Base FreshSite Fresh)as(tx0&stop&_&Begin&Tname&_&_&_&Rows0).
rewrite TxName in Tname;injection Tname as<-.
destruct(YeYL start sys mid M Base FreshSite Fresh)as(key0&tx0&endp&log0&outer0&_&_&_&_&LogOrder&_&_& (Tname&_&_&_&_&_&J0&Cap0&_) &_).
rewrite TxName in Tname;injection Tname as<-.
destruct journal_globals_fixed as[(_&Fixed)_].
assert(Jmid:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log)).
{ rewrite(Yar _ _ Fixed(_,sys)(YP _ _(proj1 M)_ _ At)
(eq_refl:keeps_key(strlit "journal")Ydm Qc2.fresh_tx_call=true)_ _ Fresh);exact JournalName. }
rewrite Jmid in J0.
injection J0 as<-.
assert(Cap:FLOOKUP(globals ready)(strlit "journal_cap")=Some(ValWord(n2w YbH))).
{ change(FLOOKUP(globals post)(strlit "journal_cap")=Some(ValWord(n2w YbH))).
rewrite(YebS ent post _(strlit "journal_cap") (proj1 Mm)Call ltac:(cbn;tauto));exact Cap0. }
assert(Jr:FLOOKUP(globals ready)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals post)(strlit "journal")=Some(ValWord log)).
rewrite(YebS ent post _(strlit "journal") (proj1 Mm)Call ltac:(cbn;tauto));exact Jmid. }
pose proof(Yebw bs pl rows n bo arr tx log buf cell directory floor CellFit KeyFit KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev _ stop D Out(Yn _ _ _ _ _ _ Site Visit)
(YHl bs pl rows n bo arr tx log buf cell directory floor mid ent eq_refl(conj Group Catalog))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P ltac:(lia)ltac:(rewrite Begin;lia)
(Ybna mid ent tx _ stop tx_rows eq_refl Rows0)Call PostTime)as Headers.
destruct(YHl bs pl rows n bo arr tx log buf cell directory floor post ready eq_refl Done)as(TablesR&_).
pose proof(YdJ _ _ _ _ _ Route)as From.
pose proof TablesR as(hr&oldr&freshr&Ptr&A&Hi&BsFit&TxFit&_).
destruct(Y1k sys ready sc hr Ms Mr Ptr Hi Next Route)as(msg&Name&LowMsg&_&Keep).
assert(Dom:memaddrs sc=memaddrs ready)by exact(YbD _ _ _ _ From).
assert(Js:forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals sc)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_rollback_globals as Checks;rewrite List.forallb_forall in Checks.
exact(YHU _ _ _ _ _ _ _(proj1 Mr)(Checks key In)Route). }
assert(TsSc:FLOOKUP(globals sc)(strlit "ts")=Some(ValWord tx)).
{ pose proof system_constructor_catalog_globals as Reflected;rewrite List.forallb_forall in Reflected.
rewrite(YHU _ _ _ _ _ _ _(proj1 Mr)(Reflected(strlit "ts")ltac:(cbn;tauto))Route).
pose proof TablesR as(? & ? & ? &_&_&_&_&_&_&T0&_);exact T0. }
assert(R0:exists address,YMB ready tx log address).
{ destruct(Headers 3%nat(Build_record_table 32 20 24 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(address&Pos&Slot&_&Count).
exists address;refine(conj Pos(conj LogOrder(conj Zero(conj Jr(conj Cap(conj Slot(conj Count _))))))).
intros off[<-|[<-|[<-|[<-|[]]]]].
- destruct(Headers 1%nat(Build_record_table 16 20 24 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
- destruct(Headers 2%nat(Build_record_table 24 52 56 32)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
- destruct(Headers 5%nat(Build_record_table 48 32 32 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1).
- destruct(Headers 7%nat(Build_record_table 64 52 56 8)eq_refl ltac:(discriminate)ltac:(discriminate))as(p&_&S1&R1&_);exists p;exact(conj S1 R1). }
destruct R0 as(address&R0);exists tx,log,address;split;[exact JournalName|split;[exact TsSc|]].
exact(YebN ready sc bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hr address TablesR Ptr Dom Keep Js R0).
Qed.
End QcTI.
Module QcTJ.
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
Import Qeb Qb1 Qtx QiS Qb3 QaB Qcy QbT Qbd Qar Qob QavF QFd QavB QY QT QU Qav Qan Qcm Qaj QaZ QaH QQ QuU Qab Qai Qbs QbJ QiQ QDk QJ QaV Qac Qfc QgG Qaa QN Qaq Qqq Qas QG Qaz QaQ Qbq QaW Qay QtD QDa Qog QAD QwC QcTB.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiON {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor area(block:bool)addr:let builder:=BuilderKeyBuffer buf in
mapped s ->Ya1 s bs pl rows n bo arr tx log builder ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor area ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->evaluate(Y64 block,s)=(None,t) ->Ya1 t bs pl rows n bo arr tx log builder/\
Yn6 t bs pl rows n bo arr tx log buf cell directory floor area/\
(forall b len a,Ydo(Ybq bs pl rows n log bo arr builder tx)tx b len ->YB b len a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
set(row:=if block then YaF else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[YaF]else tx_rows).
pose proof Group as(hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,Yan s base(record_offset row)(Yx r)).
{ destruct block;cbn[base specs]in*.
- destruct(Ybn s bs _ _ row Bl Member)as(xs&r&ys&_&S&_);exists r;exact S.
- destruct(Ybn s tx _ _ row Tr Member)as(xs&r&ys&_&S&_);exists r;exact S. }
destruct Selected as(r&Slot).
assert(Dest:eval s(YEg kind)=Some(ValWord(Yx r))).
{ destruct block;cbn[kind base row]in*.
- exact(YB7 s "bs" bs 72(Yx r)Bs Slot).
- exact(YB7 s "ts" tx 8(Yx r)Ts Slot). }
change(evaluate(YEf kind(Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Eval&_& ->).
change(extra.OPT_MMAP(eval s)[YEg kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yi guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Same:Yl en=Yl s)by(reflexivity).
assert(Ge:Ya1 en bs pl rows n bo arr tx log builder)by(exact Group).
pose proof(YXk s en bs pl rows n bo arr tx log buf cell directory floor area Same Catalog)as Ce.
assert(De:Yj en base(record_offset row)=Word(Yx r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,Ycz addr(record_key_size row)a ->exists b len,owns b len/\YB b len a).
{ intros a In;rewrite Width in In.
refine(Yxw bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yx r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(Yd0S en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables&Keep).
split;[exact Tables|split].
- apply(YXk last(set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor area eq_refl).
refine(proj1(YiNt en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v(fun _ _=>False)area
Ge Ce Cell Buf Key Member De M Tab K V Fit _ ltac:(intros;contradiction)ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction)Eval)).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W).
- exact Keep.
Qed.
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N)(area:word64->N->Prop).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Definition YiOO {F}(s:state 64 F):=Ya1 s bs pl rows count bo arr tx log builder/\
Yn6 s bs pl rows count bo arr tx log buf cell directory floor area.
Lemma YiOP {F}(s t:state 64 F):Yl t=Yl s ->YiOO s ->YiOO t.
Proof.
intros Frame(Group&Catalog);split.
- change(Ya1(Yl t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(YXk s t bs pl rows count bo arr tx log buf cell directory floor area Frame Catalog).
Qed.
Local Abbreviation AtFrame:=YiOP.
Theorem YiOQ {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop):
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->mapped s ->YiOO s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->YiOO en ->observe en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->YiOO last/\observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->YiOO t/\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->YiOO x ->observe x ->Ya x(strlit "addr")addr ->evaluate(Y64 block,x)=(None,y) ->YiOO y/\observe y).
{ intros x y block Map(Tables&Catalog)SeenX Addr Mark.
destruct(YiON x y bs pl rows count bo arr tx log buf cell directory floor area block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New&Final&Keep).
split;[exact(conj New Final)|apply(Preserve x y);[|exact SeenX]].
intros a Low Early;apply(Keep(n2w 88)(w2n bs+80-88)a).
- left;unfold Ybq;right;right;right;right;right;split;reflexivity.
- unfold YB;change(w2n(n2w 88:word 64))with 88;lia. }
destruct(YaD(YdZ 8 "addr")_ s t rv eq_refl Run)as(u&Mark&Tail).
destruct(Marks s u false M W Seen A Mark)as(U&SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Mark);exact A).
assert(Here:reached opt s(YmT opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YQ _ _ _ _ Mark M)as Mu.
destruct(Yd4s _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m&z&fin&v&Frame&Key&Again&Block&Rest&Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt&SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(YhL _ _ _ _ Again);exact Key).
pose proof(YQ _ _ _ _ Again Mm)as Mz.
destruct(Ypq _ _ _ _ addr v Block(proj1 Mz)Az Rest)as[Same|(en&f&before&last&r&Site&Entry&Ae&Record&Exit&Ab&Visit&End&Last)].
+pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
destruct(YaD(Y64 true)_ en f r eq_refl Record)as(u' &Mark' &Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut&SeenU').
pose proof(eq_trans Exit(YjL _ _ _ _ Returned))as Before.
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done&SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem YiOR input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out opt s ->YiOO s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->observe s ->
(forall en last v,reached opt s after_block_read en ->YiOO en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YiOO t/\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply(YiOQ s t addr rv observe Preserve(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group&Catalog)SeenEn End Ct.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YEv input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yd7h input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front End Ct').
- exact(YiNx input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor area
nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem YiOS input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_get_account)s ->YiOO s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->observe s ->
(forall en last v,reached(Yi guestFn_get_account)s after_block_read en ->YiOO en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YiOO t/\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite Yv1 in Run,Site,Witness.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
pose proof(Yn _ _ _ _ _ _ Site Here)as FullHere.
pose proof(Yn _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(YiOR
input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P
Preserve(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(Yn _ _ _ _ _ _ Here At))Get TimeZ)as(Z&SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaD(If Yqz Ygj Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(YjL _ _ _ _ End))as Result.
destruct(Yqs _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yas out Ygj b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ Ygj Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(Yn _ _ _ _ _ _ Out E)as Root.
pose proof(Yae _ _ _ D)as Base.
pose proof(proj1 B)as(hp&os&fs&Ptr&Align&High&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top&Fr&Keys).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
split.
- apply(AtFrame mid t Result).
exact(YiNs b mid hp top bs pl rows count bo arr tx log buf cell directory floor area(path_mapped _ _ _ _ M Root) (proj1 B)(proj2 B)Hp Stop Al Span Domain Byte(fun a _ H=>Keep a H)Keys).
- apply(Frames mid t Result).
apply(Preserve b mid);[intros a Low Early;exact(Keep a ltac:(lia))|exact SeenB].
Qed.
Local Abbreviation YrY:= (Yi guestFn_get_code).
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Theorem YiOT input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_ext_code_of)s ->YiOO s ->w2n bs<=floor ->w2n YG<=w2n bs ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x y,(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory y a=memory x a) ->observe x ->observe y) ->observe s ->
(forall en last v,reached(Yi guestFn_ext_code_of)s after_block_read en ->YiOO en ->lower<=clock last ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->evaluate(Yi guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YiOO t/\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _ _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YiOS
input ctxt s0 k out account_entry mid addr lower a observe D Out(Yn _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P Preserve(Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(Yn _ _ _ _ _ _ Account At))Get TimeMid)as(Mid&SeenMid).
destruct(YeS _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yh(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as Before.
pose proof(Yn _ _ _ _ _ _ Site CodeSite)as Full.
pose proof(YiNw input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor area CellFit BufFit KeyEarly ArrEnd
D Out Full(proj1 Before)(proj2 Before)CodeRun)as Done.
pose proof(proj2(YeGC bs pl rows count bo arr tx log buf cell directory floor
CellFit BufFit KeyEarly ArrEnd input ctxt s0 k out code_entry post v D Out Full(conj(proj1 Before)(Yhb4 _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj2 Before)))CodeRun))as Words.
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(YjL _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
End ActiveAccountLookup.
End QcTJ.
Module QcTK.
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
Import QnD QCi Qahn QGu Qc2 Qwr Qfc Qauz Qav0 QaZ Qcy.
Import Qav1 Qob Qca Qez Qtx Qb1 Qar QaA QCB QbP Qa6 QrH QbT Qa7 QQC QK5 QOD QPv Qbz QiH Qdm QaX Qbf QQw QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qae Qav Qan QtD QaH QY QahH Qdw Qbw QaiI Qr7 Qav2 Qls QcTJ QwC QcTB.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yi guestFn_ext_code_of).
Local Abbreviation Yx0:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yll).
Theorem YiOU input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan:Yih sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists ready last tx log buf directory floor,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yll ready/\
evaluate(Yll,ready)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
lower<=clock ready/\w2n YG<=w2n bs/\Yak bs tx/\w2n arr+128<=floor/\
w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
Ya1 ready bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Yn6 ready bs pl rows n bo arr tx log buf cell directory floor(plan tx) /\
system_builder_geometry sys bs tx arr buf floor/\
exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\memory ready target=memory sys target.
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YeG2 start sys fin true lower bo arr pl rows n bs cell rv
M Base U P Cut At Run S CellFit)as(mid&tx&log&buf&directory&floor&JournalName&Mid&Fresh&Rest&Time&Prior&ArrFloor&Early&Al&BufFit&Group&Catalog&BufferName).
change(evaluate(Yx0,mid)=(Some(panSem.Return rv),fin))in Rest.
change(reached body sys Yx0 mid)in Mid.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At Mid))as Mm.
destruct(returning_ext_target mid fin rv(proj1 Mm)Rest)as(target&Target).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(YhL _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y7D input ctxt s0 k sys target D At Origin)as(owner&Bs&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in Bs;injection Bs as<-.
destruct(Y4P start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(YeS _ _ _ _ _ _ _ _ _ _ Mid Rest)as(vs&pc&ls&rt&ev&post&last&Args&Look&Visit&Call&Next&Tail&Frame&Clock).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Target;rewrite Target in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext_body,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(ent:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(ready:=st)in*end.
assert(Addr:Ya ent(strlit "addr")target)by reflexivity.
assert(PostTime:lower<=clock post).
{ pose proof(evaluate_clock _ _ _ _ Tail)as Le;change(clock last<=clock post)in Le;lia. }
destruct(Yo7 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Yvg input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as KeyLow.
pose proof Prior as(_&_&_&h&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshSite:reached QG.entry_call start Qc2.fresh_tx_call sys).
{ pose proof At as FreshRoot;change(reached QG.entry_call start(YRF true)sys)in FreshRoot.
rewrite checked_transaction_fresh_prefix in FreshRoot.
eapply reached_child;[exact FreshRoot|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Fresh)as Earlier.
pose proof(YhbW start sys mid lower bs pl rows n bo arr tx log buf cell directory floor plan SeedArea
M Base FreshSite U P ltac:(lia)Fresh S Group Catalog)as Before.
assert(FreshWord:memory mid target=memory sys target).
{ apply(YeGG start sys mid lower bs pl rows n bo arr M Base FreshSite U P
ltac:(lia) (proj1(proj2(proj2 S)))Fresh).
- exact TargetLow.
- lia. }
assert(Observed:
(Ya1 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Yn6 post bs pl rows n bo arr tx log buf cell directory floor(plan tx)) /\memory post target=memory sys target).
{ refine(YiOT bs pl rows n bo arr tx log buf cell directory floor(plan tx)CellFit BufFit ltac:(lia)KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out(Yn _ _ _ _ _ _ Site Visit)
(YiOP bs pl rows n bo arr tx log buf cell directory floor(plan tx)mid ent eq_refl(conj Group Before))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(hp&os&fs&Hp&_&High&BsFit&TxFit&_).
exact(eq_trans(YeGH input ctxt s0 k sys u finish hp target lower res
D At(Yn _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done&SeenPost).
exists ready,last,tx,log,buf,directory,floor;split;[exact JournalName|];split;[exact Next|split;[exact Tail|split;[exact Frame|split;[exact Clock|]]]].
assert(T:lower<=clock ready)by(pose proof(evaluate_clock _ _ _ _ Tail);lia).
assert(Front:w2n YG<=w2n bs)by lia.
assert(Order:Yak bs tx)by(unfold Yak;lia).
destruct(YiOP bs pl rows n bo arr tx log buf cell directory floor(plan tx)post ready eq_refl Done)as(Tables&Final).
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
Theorem YiOV input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan:Yih sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists wrapper last msg tx log buf directory floor fence first,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
reached body sys Yhl wrapper/\
evaluate(Yhl,wrapper)=(Some(panSem.Return rv),last) /\
Yl fin=Yl last/\clock fin=clock last/\
lower<=clock wrapper/\Ya wrapper(strlit "m")msg/\
w2n YG<=w2n bs/\Yak bs tx/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
Ya1 wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
YcW wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Yn6 wrapper bs pl rows n bo arr tx log buf cell directory floor(plan tx) /\
Yan wrapper msg 152 first/\
system_builder_geometry sys bs tx arr buf floor/\
exists target,Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\
Yj wrapper msg 24=Word target/\memory wrapper target=memory sys target.
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YiOU input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan SeedArea
D Out Site U P Cut Run S CellFit)as(ready&extlast&tx&log&buf&directory&floor&JournalName&Ready&Ext&Exit&Cl&_&Front&KeyOrder&Floor&ArrBuf&Align&BufFit&Group&Catalog&Builder&target&Origin&TargetLow&TargetNear&TargetWord).
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd7m YGu Yll Yhl ready extlast rv
returning_system_constructor_path Ext)as(wrapper&last&Route&Wrap&Frames&Times).
pose proof(YdJ _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W.
pose proof(Yn _ _ _ _ _ _ At W)as Full.
pose proof Group as(hp&old&fresh&Ptr&A&Hi&BsFit&TxFit&Bs&_).
destruct(Y1k sys ready wrapper hp Ms Mr Ptr Hi Ready Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7q start wrapper next M Base Full Hn)as Aln.
assert(Time:lower<=clock wrapper)by(pose proof(evaluate_clock _ _ _ _ Wrap);lia).
destruct(YczU input ctxt s0 k wrapper msg lower D Full U P Time Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Dom:memaddrs wrapper=memaddrs ready)by exact(YbD _ _ _ _ From).
pose proof(QQw.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals wrapper)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YHU _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
destruct(YiNs ready wrapper hp next bs pl rows n bo arr tx log buf cell directory floor(plan tx)Mr Group Catalog Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup&WCatalog).
pose proof(YczZ ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next
Group Ptr LowMsg Dom Byte Keep(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
destruct(YdZV _ _ _ _ body start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity)
(proj1 M)At W)as(parent&Self&Path).
pose proof(YcvN sys parent(proj1 Ms)Self)as<-.
assert(Target:Ya wrapper(strlit "target")target).
{ unfold Ya;rewrite(Ymc _ _ _ _(strlit "target")_ _ system_prefix_to_out
ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Origin. }
pose proof(YdbK start wrapper msg target lower M Base Full U P Time Name Target)as Address.
exists wrapper,last,msg,tx,log,buf,directory,floor,hp,first;split;[exact JournalName|];split;[exact W|split;[exact Wrap|]].
split;[now rewrite Exit|split;[lia|split;[exact Time|split;[exact Name|split;[exact Front|]]]]].
split;[exact KeyOrder|split;[exact Floor|split;[exact ArrBuf|split;[exact Align|split;[exact BufFit|]]]]].
split;[exact WGroup|split;[exact Active|split;[exact WCatalog|split;[exact P1|split;[exact Builder|]]]]].
exists target;split;[exact Origin|split;[exact TargetLow|split;[exact TargetNear|split;[exact Address|]]]].
now rewrite Keep by lia.
Qed.
End QcTK.
Module QcTL.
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
Import Qav2 Qls QcTJ QwC QcTB QaM QnD QCi Qahn QGu Qc2 Qwr Qfc Qauz Qav0 QaZ Qcy.
Import Qav1 Qob Qca Qez Qtx Qb1 Qar QaA QCB QbP Qa6 QrH QbT Qa7 QQC QK5 QOD QPv Qbz QiH Qdm QaX Qbf QQw QG QN QT QJ Qaf QQ Qab Qaa Qaj QaB Qai QU Qaz Qac Qae Qav Qan QtD QaH QY QahH Qdw Qbw QaiI Qr7 QNN QKB QL7 QcTG QcTK.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body:= (Yi guestFn_ext_code_of).
Local Abbreviation Yx0:= (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]Yll).
 
Theorem YiOW input ctxt s0 k out sys sc lower bs pl rows n bo arr cell plan:Yih sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached body sys Yhl sc ->lower<=clock sc ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists tx log buf directory floor,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
w2n YG<=w2n bs/\Yak bs tx/\
w2n arr+128<=floor/\w2n arr+128<=w2n buf/\aligned 3 buf/\w2n buf+64<=w2n tx/\
w2n(YE bs)+64<=w2n arr+128/\
Ya1 sc bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Yn6 sc bs pl rows n bo arr tx log buf cell directory floor(plan tx).
Proof.
intros SeedArea D start Out Site U P W Time S CellFit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YefC sys sc(proj1 Ms)W)as(mid&ls&rt&ev&post&Fresh&Ent&Call&Mid&Next&Route).
set(ready:=set_var(strlit "code")ev(set_locals(locals mid)post))in*.
pose proof(path_mapped _ _ _ _ Ms Next)as Mr.
pose proof(path_mapped _ _ _ _ Ms Mid)as Mm.
pose proof(YaE _ _ _ _(YdJ _ _ _ _ _ Route))as Ts.
assert(PostTime:lower<=clock post)by(change(clock sc<=clock post)in Ts;lia).
assert(Clock:lower<=clock mid)by(pose proof(YaE _ _ _ _(YdJ _ _ _ _ _ Route));pose proof(evaluate_clock _ _ _ _ Call)as T;change(clock post<=clock(dec_clock mid))in T;unfold dec_clock in T;cbn in T;lia).
assert(Before:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
assert(FreshSite:reached QG.entry_call start Qc2.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
pose proof S as C.
destruct C as((Bs&_&_&Rlo&Rend&_)&_&Ix&hp&directory&parts&records&zones&keybuf&floor&Dir&Views&Address&Bound&Buf&KeyEnd&Block&Cell&Buffer&Key).
destruct(YeG1 start sys mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M Base FreshSite U P Before Fresh ltac:(lia)Bs Ix Dir Views Address(proj2 Bound)Buf CellFit KeyEnd Block Cell Buffer Key)as(tx&log&_&JournalName&Align&KeyLow&KeyFit&Group&Catalog).
rename keybuf into buf.
pose proof(YeCV start sys mid lower bo arr pl rows n bs cell M Base U P Clock FreshSite Fresh S)as Prior.
destruct(YefD mid ls rt(proj1 Mm)Ent)as(target&Target&Addr).
set(ent:=set_locals ls(dec_clock mid))in*.
assert(Visit:reached body sys ext_body ent)by(eapply reached_child;[exact Mid|exact(bound_run _ _ _ _ _ _ _ ls rt Ent)]).
assert(Origin:Ya sys(strlit "target")target).
{ unfold Ya in*;rewrite(YhL _ _ _ _ Fresh)in Target;exact Target. }
destruct(Y7D input ctxt s0 k sys target D At Origin)as(owner&OwnB&Near).
pose proof(proj1(proj1 S))as Stored.
rewrite Stored in OwnB;injection OwnB as<-.
destruct(Y4P start sys target M Base At Origin)as(prev&nib&Ordered&Nib&Nlo&Sp&_).
assert(Lo:sourceBase<=w2n target)by(assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia).
destruct(Yo7 input ctxt s0 k out body sys D Out Site)as(owner&B&Sk).
rewrite Stored in B;injection B as<-.
pose proof(Yvg input ctxt s0 k out body sys _ _ D Out Site Stored Sk)as StorageOrder.
pose proof Prior as(_&_&_&h&dir&parts0&records0&zones0&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(TargetLow:88<=w2n target)by(assert(88<=sourceBase)by(vm_compute;discriminate);lia).
assert(FreshWord:memory mid target=memory sys target).
{ apply(YeGG start sys mid lower bs pl rows n bo arr M Base FreshSite U P Before(proj1(proj2(proj2 S)))Fresh);lia. }
pose proof(YhbW start sys mid lower bs pl rows n bo arr tx log buf cell directory floor plan SeedArea
M Base FreshSite U P Before Fresh S Group Catalog)as Early.
assert(Observed:
(Ya1 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Yn6 post bs pl rows n bo arr tx log buf cell directory floor(plan tx)) /\memory post target=memory sys target).
{ refine(YiOT bs pl rows n bo arr tx log buf cell directory floor(plan tx)CellFit KeyFit ltac:(lia)KeyEarly ltac:(lia)input ctxt s0 k out ent post target lower ev(fun st=>memory st target=memory sys target)D Out(Yn _ _ _ _ _ _ Site Visit)
(YiOP bs pl rows n bo arr tx log buf cell directory floor(plan tx)mid ent eq_refl(conj Group Early))ltac:(lia)ltac:(lia)Lo ltac:(lia)Addr U P(fun x y Keep Seen=>eq_trans(Keep target TargetLow ltac:(lia))Seen)FreshWord _ Call PostTime).
intros u finish res AtWitness(Tables&_)WTime Witness Seen.
pose proof Tables as(probeHp&os&fs&Hp&_&High&BsFit&TxFit&_).
exact(eq_trans(YeGH input ctxt s0 k sys u finish probeHp target lower res
D At(Yn _ _ _ _ _ _ Visit AtWitness)Origin Hp ltac:(lia)High U P Witness WTime)Seen). }
destruct Observed as(Done&_).
destruct(YiOP bs pl rows n bo arr tx log buf cell directory floor(plan tx)post ready eq_refl Done)as(TablesR&Final).
pose proof(YdJ _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ At W)as Full.
pose proof TablesR as(hr&oldr&freshr&Ptr&A&Hi&BsFit&TxFit&_).
destruct(Y1k sys ready sc hr Ms Mr Ptr Hi Next Route)as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7q start sc next M Base Full Hn)as Aln.
destruct(YczU input ctxt s0 k sc msg lower D Full U P Time Name)as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Dom:memaddrs sc=memaddrs ready)by exact(YbD _ _ _ _ From).
pose proof(QQw.reached_byte_order _ _ _ _ From)as Byte.
assert(Keys:forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals sc)key=FLOOKUP(globals ready)key).
{ intros key In;pose proof system_constructor_catalog_globals as Reflected.
rewrite List.forallb_forall in Reflected.
exact(YHU _ _ _ _ _ _ _(proj1 Mr)(Reflected key In)Route). }
destruct(YiNs ready sc hr next bs pl rows n bo arr tx log buf cell directory floor(plan tx)Mr TablesR Final Ptr Hn Aln ltac:(lia)Dom Byte(fun a _ H=>Keep a H)Keys)as(WGroup&WCatalog).
exists tx,log,buf,directory,floor.
split;[exact JournalName|split;[exact Buf|split;[lia|split;[unfold Yak;lia|]]]].
split;[lia|split;[lia|split;[exact Align|split;[lia|split;[lia|exact(conj WGroup WCatalog)]]]]].
Qed.
End QcTL.
Module QcTM.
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
Import Qeb Qb1 Qtx QaA Qb3 QaB Qcy QbT Qbd Qar QY QT QU QWJ QTi QZC QnK Qav Qan QZ Qap Qcm Qaj QQ QacU Qa6 QgH QAI QQD Qa9 QuU QFo QavA Qab Qac7 Qai Qga Qbs QbJ QJ Qac QwC QcTB Qc0 Qfc QgG Qaa QN Qaq Qqq Qas QG Qaz QaQ Qae Qdc Qbq QaW Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiOX {F}(s t:state 64 F)child fee bs pl rows n bo arr tx log buf cell directory floor area:mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor area ->evaluate(Yd8L fee,s)=(None,t) ->Ya1 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Yn6 t bs pl rows n bo arr tx log buf cell directory floor area.
Proof.
intros M Fr Ev G C Run.
destruct(returning_delegation_fee s t child fee M Ev Run)as(_&Globals&Words).
pose proof G as(hp&old&fresh&Ptr&A&Limit&_).
assert(Top:Yo t hp)by(unfold Yo;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(YiNs s t hp hp bs pl rows n bo arr tx log buf cell directory floor area
M G C Ptr Top A(conj(N.le_refl _)Limit)Domain Byte _ ltac:(intros;now rewrite Globals)).
intros a _ Bound;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YiOY {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
msg fence first(owns:word 64->N->Prop) (block:bool)row tab key value ret area:let builder:=BuilderKeyBuffer buf in
let base:=YS bs pl rows n bo arr tx log builder fence first in(forall b len,base b len ->owns b len) ->YaT s bs tx msg fence first owns ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor area ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->List.In row(if block then block_rows++[YaF]else tx_rows) ->Yj s(if block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycz key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaT t bs tx msg fence first owns/\
Yn6 t bs pl rows n bo arr tx log buf cell directory floor area/\
(forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
Proof.
intros builder base Cover Warm Catalog Cell Buf Key Member Slot M T K V Fit Query Run.
pose proof(Yoe s bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Active.
pose proof Warm as(hp&old&fresh&warm&Ptr&A&Hi&Bf&Tf&Mf&Top&Hf&B&X&Block&Tx&W&Group&ND&Bounds).
assert(Extent:forall h,Yo s h ->forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros h P;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-;exact Bounds. }
set(regular:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx).
assert(Ready:YdQ s hp owns(old++fresh))by(eapply YczJ;[|exact Group];intros item I;apply in_or_app;now left).
assert(Apart:forall h os fs,Yo s h ->List.Forall2(YaR s bs)(block_rows++[YaF])os ->List.Forall2(YaR s tx)tx_rows fs ->YdQ s h regular(os++fs) ->forall item,List.In item(os++fs) ->Yaw owns item).
{ intros h os fs P Bl Tr All item I.
destruct(Yp3 s hp h bs tx _ _ old fresh os fs owns regular Block Tx Ready Bl Tr All)as(<- & <-).
exact(proj2(proj1 Ready item I)). }
assert(Record:owns bs 80)by(apply Cover;left;left;left;auto).
assert(Trans:owns tx 72)by(apply Cover;left;right;auto).
assert(Message:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Updated:YaT t bs tx msg fence first owns/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a).
{ destruct block.
- exact(Yd51 s t bs tx msg fence first owns block_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run).
- exact(Yd51 s t bs tx msg fence first owns transaction_fields row tab key value ret
Record Trans Message Warm Member Slot M T K V Fit Query Run). }
destruct(Updated)as(Tables&Words).
split;[exact Tables|].
exact(YiNt s t bs pl rows n bo arr tx log buf cell directory floor
block row tab key value ret owns area Active Catalog Cell Buf Key Member Slot M T K V Fit
ltac:(intros h os fs Bl Tr G a Q;destruct(Query a Q)as(b&len&R&Wd);exists b,len;exact(conj(or_intror(or_introl R))Wd))Extent Apart Run).
Qed.
Section CatalogMessageMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Definition YUU area(s:state 64 F):=YaT s bs tx msg fence first owns/\
Yn6 s bs pl rows count bo arr tx log buf cell directory floor area.
Lemma YiOZ area(s t:state 64 F):Yl t=Yl s ->YUU area s ->YUU area t.
Proof.
intros Frame(Tables&C);split.
- change(YaT(Yl t)bs tx msg fence first owns);rewrite Frame;exact Tables.
- exact(YXk s t bs pl rows count bo arr tx log buf cell directory floor area Frame C).
Qed.
Theorem YiOa area(s t:state 64 F)addr:mapped s ->YUU area s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(YdZ 8 "addr",s)=(None,t) ->YUU area t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybn s tx tx_rows fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Ylk s t 8 "addr" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&ret&T&K&V&En&Body&Exit).
pose proof(YiOZ area s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yx item))by(change(Yj(Yl ent)tx 8=Word(Yx item));rewrite En;exact(proj2 Slot)).
destruct(YiOY ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns false
row(Yx item)addr(n2w 1)ret area Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&_).
exact(YiOZ area fin t Exit(conj Warm Final)).
Qed.
Theorem YiOb area(s t:state 64 F)addr ret:mapped s ->YUU area s ->query_owned owns addr ->Ya s(strlit "addr")addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->YUU area t.
Proof.
intros M C(Fit&Query)Addr Run.
pose proof C as(Tables&Catalog).
pose proof Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_&Block&_).
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old YaF Block In)as(pre&item&post&_& (Slot&_)).
destruct(YoV s t bs(Yx item)ret(proj1 M)Bs Slot Run)as(ent&fin&val&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
pose proof(YiOZ area s ent En C)as(Te&Ce).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yx item))by(change(Yj(Yl ent)bs 72=Word(Yx item));rewrite En;exact(proj2 Slot)).
destruct(YiOY ent fin bs pl rows count bo arr tx log buf cell directory floor msg fence first owns true
YaF(Yx item)addr(n2w 1)val area Cover Te Ce CellFit BufFit KeyFit In SlotE Me T K V Fit Query Body)as(Warm&Final&_).
exact(YiOZ area fin t Exit(conj Warm Final)).
Qed.
End CatalogMessageMarks.
Local Abbreviation opt:=(Yi guestFn_get_account_optional).
Section OwnedAccountLookup.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory msg fence first:word 64)(floor:N).
Variable owns:word 64->N->Prop.
Hypothesis Cover:forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Theorem YiOc area(s t:state 64 F)addr rv:mapped s ->YUU bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->query_owned owns addr ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->YUU bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area en ->evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->YUU bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area last) ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->YUU bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
exact(owned_catalog_optional_observer owns(YUU bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)
(YiOZ bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)
(YiOa bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area)
(YiOb bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area)s t addr rv).
Qed.
End OwnedAccountLookup.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
Local Abbreviation YrY:=(Yi guestFn_get_code).
Theorem YiOd input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out opt s ->reached QG.entry_call start sys_body sys ->reached sys_body sys opt s ->YUU bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YUU bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Site Sys Path St CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
refine(YiOc bs pl rows count bo arr tx log buf cell directory msg fence first floor owns Cover CellFit BufFit KeyFit area
s t addr rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Query A _ Run).
intros en last v Here(Warm&Catalog)End Ct.
pose proof(Yoe en bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YEv input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner&nib&B&Nib&Above).
pose proof Group as(h&old&fresh&H&Al&Size&_&_&Bs&_);rewrite Bs in B;injection B as<-.
assert(Ct':lower<=clock last)by(lia).
split.
- exact(Yd8Z input ctxt s0 k sys en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover v D Sys(Yn _ _ _ _ _ _ Path Here)U P Warm Front End Ct').
- exact(YiNx input ctxt s0 k en last lower bs pl rows count bo arr tx log buf cell directory floor
area nib v D Visit Nib Above U P Group Front CatalogFloor Catalog End Ct').
Qed.
Theorem YiOe input ctxt s0 k out sys s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys(Yi guestFn_get_account)s ->YUU bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(Yi guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YUU bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t.
Proof.
intros Cover CellFit BufFit KeyFit D start Out Sys Site W CatalogFloor Front Query A U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot Site))as Ms.
set(Catalog:=YUU bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)in*.
pose proof(@YiOZ HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)as AtFrame.
rewrite Yv1 in Run,Site.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Site Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Z:Catalog z).
{ apply(YiOd input ctxt s0 k out sys en z addr lower v bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area
Cover CellFit BufFit KeyFit D Out(Yn _ _ _ _ _ _ Sys Here)SysRoot Here(AtFrame s en eq_refl W)CatalogFloor Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
pose proof(AtFrame z b eq_refl Z)as B.
destruct(YaD(If Yqz Ygj Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
apply(AtFrame mid t(eq_trans Exit(YjL _ _ _ _ End))).
destruct(Yqs _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact B].
assert(E:reached sys_body sys Ygj b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygj Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(proj1 B)as Warm.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ SysRoot E))as Mb.
pose proof(Yoe b bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Group.
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yae _ _ _ D)
(Yn _ _ _ _ _ _ SysRoot E)Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
split.
- exact(YHE b mid bs tx msg fence first owns hp top Warm Hp Top AlignStop Span Bg Tg Dom Byte Keep).
- exact(proj2(YiNs b mid hp top bs pl rows count bo arr tx log buf cell directory floor area
Mb Group(proj2 B)Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)).
Qed.
Theorem YiOf input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys YaI dispatch ->reached YaI dispatch ext s ->lower<=clock(snd(evaluate(sys_body,sys))) ->YUU bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YUU bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t/\
(forall a,Ykz dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=YUU bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)in*.
pose proof(@YiOZ HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Entry Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mid:Catalog mid).
{ apply(YiOe input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area
Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeS _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yh(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Yoe code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(YiNw input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor area CellFit BufFit KeyEarly ArrEnd
D Out(Yn _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit&Words).
pose proof(Yd9W input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT&Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(YXk post t bs pl rows count bo arr tx log buf cell directory floor area(eq_trans Exit(eq_trans Exit'(YjL _ _ _ _ Ret)))(proj2 Done)).
Qed.
End QcTM.
Module QcTN.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q68 Qac9 QavJ QacU Qc0 QaA Qb1 Qar Qez Qdh Qjs QdW Qig Qm0 QtD Qfd Qd8 QkS QTx Qcj Qa9 Qbd Qbs QaW Qcm Qbq Qas Qa3 Qb3 Qaq Qae Qad QaH QWJ Qip Qrj Qdk QaS Qag QbP Qac QU QY QN QJ Qaf QQ QG QwC Qmm QavK.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem YiOg {F}(s t:state 64 F)child tab key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory area:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) ->w2n tx<=w2n tab ->mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yj s msg 152=Word tab ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(delegated_warm,s)=(None,t) ->YaT t bs tx msg fence first owns/\
Yn6 t bs pl rows n bo arr tx log buf cell directory floor(YcS area tx).
Proof.
intros Cover G(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&Reads)Fence M K Ev Frame Slot Fit Query Run.
set(builder:=BuilderKeyBuffer buf)in*.
set(base:=YS bs pl rows n bo arr tx log builder fence first)in*.
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(Yd8N s t child tab key bs tx msg fence first owns M K Ev Frame Slot G
BsO TxO MsgO Fit Query Run)as(_&Updated&Kept).
split;[exact Updated|].
destruct(Yd8M s t child tab key M K Ev Frame Run)as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
assert(Ms:mapped setter)by(change(mapped(Yl setter));rewrite Input;exact M).
pose proof(proj1 Dir)as Hp.
assert(Front:YaJ(w2n hp)(globals setter)).
{ pose proof G as(h&os&fs&ws&H&A&Limit&_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
exists hp;split;[change(Yo(Yl setter)hp);rewrite Input;exact Hp|lia]. }
destruct(YGG(w2n hp)setter last _ Ms Front SetRun Logic.I)as(top&Pt&Span).
assert(Top:Yo t top)by(change(Yo(Yl t)top);rewrite Output;exact Pt).
assert(Names:forall name,List.In name[strlit "bal_accounts";Yag false] ->FLOOKUP(globals t)name=FLOOKUP(globals s)name).
{ intros name In;pose proof warm_catalog_globals_checked as Checked.
rewrite List.forallb_forall in Checked;specialize(Checked name In).
apply Bool.andb_true_iff in Checked as(C&P).
exact(Yar _ _ C(delegated_warm,s)(proj1 M)P _ _ Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Observe:forall b len,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->forall a,YB b len a ->memory t a=memory s a)by(intros b len Low Length Below;exact(Yd8g s t child tab key bs tx msg fence first owns hp b len
M K Ev Frame Slot G Hp Low Length Below Run)).
destruct(YeGg s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)as(h&os&fs&ws&H&Bl&Tr&Warm&Full&Unique&Peers).
unfold Yo in H;rewrite Hp in H;injection H as<-.
destruct Snap as(old&fresh&Bo&Tx&Group&Sep).
assert(Active:Ya1 s bs pl rows n bo arr tx log builder)by(exact(Yoe s bs pl rows n bo arr tx log builder msg fence first owns Cover G)).
set(regular:=Ydo(Ybq bs pl rows n log bo arr builder tx)tx).
assert(RegularGroup:YdQ s hp regular(os++fs)).
{ split.
- intros item In;destruct(proj1 Full item(in_or_app _ _ _(or_introl In)))as(R&A).
split;[exact R|intros b len c bytes O Region;apply(A b len c bytes);[apply Cover;left;exact O|exact Region]].
- intros r q R Q Ne;exact(proj2 Full r q(in_or_app _ _ _(or_introl R)) (in_or_app _ _ _(or_introl Q))Ne). }
destruct(Yp3 s hp hp bs tx _ _ old fresh os fs _ _ Bo Tx Group Bl Tr RegularGroup)as(<- & <-).
assert(OldPeers:forall r,List.In r(old++fresh) ->Yx r<>tab).
{ destruct(Ybn _ _ _ _ _ Warm(or_introl eq_refl))as(pre&selected&post&Where& ((_&Field) &_)).
change(Yj s msg 152=Word(Yx selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite(map_app Yx pre)in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2(map Yx(old++fresh)++map Yx pre)
(map Yx post)(Yx selected)).
- now rewrite<-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite<-Addr,<-Eq;apply in_map;exact In. }
pose proof Active as(h&oq&fq&H&_&_&BoundsBs&BoundsTx&_).
unfold Yo in H;rewrite Hp in H;injection H as<-.
destruct(YeC2 s t hp top bs pl rows n bo arr tx log builder old fresh Bo Tx Group(proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Domain Byte(conj Domain(fun a=>Kept bs 80 a BsO)) (conj Domain(fun a=>Kept tx 72 a TxO))
(fun r b len a In Seg C=>Peers r b len a(in_or_app _ _ _(or_introl In)) (OldPeers r In)Seg C))as(AfterBlock&AfterTx&AfterGroup).
assert(DirectoryKeep:forall b len,Yen s hp directory segments records zones b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len D a C;destruct(Ynk s hp directory segments records zones Dir b len D)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj1(proj1 Reads b len D));lia|exact C]. }
destruct(Ix hp old fresh Hp Bo Tx Group)as(item&Index&Width&Order&Ready&Apart&Scratch&Separated).
assert(IndexName:FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false))by(apply Names;right;left;reflexivity).
assert(IndexReady:YaB t top item).
{ pose proof Ready as(B&W&Stride&Content).
split;[exact B|split;[exact W|split;[exact Stride|]]].
apply(YfL s t hp top _ _ _(table_lanes item)_ Content(proj1 Span)W eq_refl Domain Byte).
intros b len a S C;destruct(Yhi _ _ _ _ _ _ Content B Stride b len S)as(L&Size&_).
apply(Observe b len L Size);[pose proof(proj1(proj1(proj2 Reads)item Index Ready b len S));lia|exact C]. }
exists top,segments,records,zones;split.
- exact(Yps s t hp top directory segments segments records zones Dir M Domain Byte Top(proj1 Span)(or_introl eq_refl)(Names _(or_introl eq_refl))DirectoryKeep).
- split;[exists old,fresh;exact(conj AfterBlock(conj AfterTx(conj AfterGroup Sep)))|].
split.
+intros high post fresh' H' B' T' G';unfold Yo in H';unfold Yo in Top.
rewrite Top in H';injection H' as<-.
destruct(Yp3 t top top bs tx _ _ old fresh post fresh' _ _ AfterBlock AfterTx AfterGroup B' T' G')as(<- & <-).
exists item;split;[now rewrite IndexName|].
exact(conj Width(conj Order(conj IndexReady(conj Apart(conj Scratch Separated))))).
+split;[exact Floor|split;[lia|split;[exact Regions|]]].
exact(Yhb3 s t hp top directory segments segments records zones(YcS area tx)item
Dir Reads DirectoryKeep Index IndexName Ready IndexReady).
Qed.
End QcTN.
Module QcTO.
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
Import Qb1 Qtx QaA Qb3 QbT QB1 QbP Qar QavO QY QT Qag QbY Qky QU Qac1 QWJ QacH QacE Qbpj QavI QTi Qt4 QZ8 Qnm QBc Qav Q9b Qbpk Qb4x QbF QacW Qcc QacB Q6s QacA Qan QZ Qap QlP Qaj Qb4c Qb4y Qb4e QQw QaH QQ QacU Qa6 QmA QFo Qbps Qab Qac7 Qai Qbl Qjz Qga Q5P Qac6 QJ QaV Qac Qc0 QKN Qaa QN Qaq Qi0 Qas QG QCe Qaz QaQ QavH QavG Qae Qbq Qbf QaW QavK Q68 QavJ Qbpi Qmm QtD QcTM QcTB QcTN QwC.
Open Scope N_scope.
Section HistoryHeaderArea.
Variable area:word 64->N->Prop.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
 
Theorem YiOh {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:let builder:=BuilderKeyBuffer buf in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 first ->Yan copied msg 152 first ->YaT copied bs tx msg fence first owns ->Yn6 copied bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(Ykt,copied)=(None,last) ->exists warmed fin,reached Ykt copied Yjm warmed/\evaluate(Yjm,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaT warmed bs tx msg fence first owns/\
Yn6 warmed bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) /\
(forall a,YB tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a).
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Run.
pose proof(Yoe copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h&old&fresh&ws&Hp&Align&High&_&TxFit&Mf&Top&_).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(FitW:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
refine(Yd8h copied last child first key bs tx msg fence first owns(fun s=>Yn6 s bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) /\(forall a,YB tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))
(fun s=>Yn6 s bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) /\(forall a,YB tx 72 a \/journal_header copied tx a ->memory s a=memory copied a))M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:Yo mid h)by(unfold Yo;now rewrite Globals).
split;[|intros a _;now rewrite Mem].
exact(proj2(YiNs copied mid h h bs pl rows n bo arr tx log buf cell directory floor(YcS area tx)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))).
- intros s t fee Ms Es Tables Charge(Before&Kept).
pose proof(Yoe s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
split;[exact(proj2(YiOX s t child fee bs pl rows n bo arr tx log buf cell directory floor(YcS area tx)Ms Fr Es G Before Charge))|].
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_&_&Words).
intros a[In|Ha];rewrite Words;[exact(Kept a(or_introl In))|exact(Yh53 s bs tx msg fence first owns child a 64 Tables Fr In ltac:(lia))|exact(Yh53 s bs tx msg fence first owns child a 184 Tables Fr In ltac:(lia))|exact(Kept a(or_intror Ha))| |].
+exact(YeuR s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables(Yeur s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 64 ltac:(lia)).
+exact(YeuR s bs pl rows n bo arr tx log builder msg fence first owns a child Cover Tables(Yeur s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)Fr 184 ltac:(lia)).
- intros s t Ms Name Es Ss Field Tables Write(Before&Kept).
split;[exact(proj2(YiOg s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory area Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write))|].
destruct(Yd8N s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write)as(_&_&Words).
intros a[In|Ha];[rewrite(Words tx 72 a TxO In);exact(Kept a(or_introl In))|].
pose proof(Yeur s copied tx a FitW(fun b B=>Kept b(or_introl B))Ha)as(j&tb&Ij&Gj&Ca).
destruct(YeGg s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write)as(hq&oq&fq&wq&Hq&Blq&Trq&Wmq&Grq&NDq&Peer).
destruct(journal_row j Ij)as(r&Ir&Or).
destruct(Ybn s tx tx_rows fq r Trq Ir)as(xs&q&ys&Eq& ((_&Gq) &_)).
change(Yj s tx(record_offset r)=Word(Yx q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
destruct(Ybn s msg message_access_rows wq(Build_record_table 152 20 24 4)Wmq ltac:(left;reflexivity))as(xs' &w0&ys' &Eq' & ((_&Gw) &_)).
change(Yj s msg 152=Word(Yx w0))in Gw;rewrite Field in Gw;injection Gw as Tw.
assert(Iq:List.In q((oq++fq)++wq))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
rewrite(Peer q(Yx q)88 a Iq);[exact(Kept a(or_intror Ha))| |left;split;reflexivity|rewrite<-Tq;exact Ca].
intro Same;rewrite map_app in NDq.
apply(YeuL _ _(Yx q)NDq).
+rewrite map_app;apply List.in_or_app;right;apply in_map;rewrite Eq;apply List.in_elt.
+rewrite Same,Tw,Eq';apply in_map;apply List.in_elt.
- intros s Before;exact Before.
Qed.
Definition YiOi {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:=exists gate ended,reached Ywu s Yfl gate/\(forall a,YB tx 72 a \/journal_header s tx a ->memory gate a=memory s a) /\Yl t=Yl ended/\
Ya gate(strlit "msg")msg/\Yan gate msg 152 first/\
YaT gate bs tx msg fence first owns/\
evaluate(Yfl,gate)=(Ydy raised rv,ended) /\
((raised=false/\Yd8k gate ended gate false rv/\
Ya1 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Yn6 gate bs pl rows n bo arr tx log buf cell directory floor(YcS area tx))
\/exists end_arm key stop copied last,reached Yfl gate Ykt copied/\(forall a,YB tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a) /\
evaluate(Ykt,copied)=(delegation_outcome(if raised then Some rv else None),last) /\
Yl end_arm=Yl last/\Ya copied(strlit "daddr")key/\aligned 3 key/\
w2n key+24<=w2n stop/\
YaT copied bs tx msg fence first(Yah owns key stop) /\
Ya1 copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Yn6 copied bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) /\
Yan copied msg 152 first/\Ydf copied child msg/\Yd8k gate ended end_arm raised rv/\
(raised=false ->exists warmed fin,reached Ykt copied Yjm warmed/\evaluate(Yjm,warmed)=(None,fin) /\
Yl last=Yl fin/\Ya warmed(strlit "daddr")key/\
YaT warmed bs tx msg fence first(Yah owns key stop) /\
Yn6 warmed bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) /\
(forall a,YB tx 72 a \/journal_header copied tx a ->memory warmed a=memory copied a))).
Theorem YiOj {F}(s t:state 64 F)raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YH child ->Ydf s child msg ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) ->Yan s msg 152 first ->YaT s bs tx msg fence first owns ->evaluate(Ywu,s)=(Ydy raised rv,t) ->YiOi s t raised rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns.
Proof.
intros Cover M Msg Fr Handle G C First Warm Run.
unfold YiOi.
change(evaluate(Yd4B,s)=(Ydy raised rv,t))in Run.
assert(Guard:exists gate ended,reached Yd4B s Yfl gate/\
Ya gate(strlit "msg")msg/\Yl gate=Yl s/\
evaluate(Yfl,gate)=(Ydy raised rv,ended) /\Yl t=Yl ended).
{ destruct raised;[eapply Yd8E|eapply YJQ];
[exact(proj1 M)|apply reached_root|exact Msg|exact Run|exact(proj1 M)|apply reached_root|exact Msg|exact Run]. }
destruct Guard as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:Ya1 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(Ya1(Yl gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(YXk s gate bs pl rows n bo arr tx log buf cell directory floor(YcS area tx)Frame C)as Catalog.
assert(FirstGate:Yan gate msg 152 first).
{ change(Yan(Yl gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:Ydf gate child msg).
{ change(Ydf(Yl gate)child msg);now rewrite Frame. }
assert(WarmGate:YaT gate bs tx msg fence first owns)by(change(YaT(Yl gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
assert(TxGate:forall a,YB tx 72 a \/journal_header s tx a ->memory gate a=memory s a)by(intros a _;change(memory(Yl gate)a=memory s a);now rewrite Frame).
exists gate,ended;split;[exact Here|split;[exact TxGate|split;[exact Exit|split;[exact Name|split;[exact FirstGate|split;[exact WarmGate|split;[exact Eval|]]]]]]].
destruct(YHv gate ended raised rv bs tx msg fence first owns Mg WarmGate Eval)as[(Normal&Skip)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)].
{ left;exact(conj Normal(conj Skip(conj Gate Catalog))). }
right.
pose proof New as(h&old&fresh&warm&Ptr0&Aa&Hi&_).
assert(Top:Yo copied stop)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yo in Ptr0;rewrite Top in Ptr0;injection Ptr0 as<-.
pose proof(YbD _ _ _ _ At)as Domain.
pose proof(QQw.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(YiNs gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(YcS area tx)Mg Gate Catalog
Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc&Cc).
assert(FirstCopied:Yan copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yj;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0&os&fs&ws&H&_&_&_&_&_&Fit&End0&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YKL gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
assert(TxCopied:forall a,YB tx 72 a \/journal_header gate tx a ->memory copied a=memory gate a).
{ intros a[In|Ha];apply Keep;left.
- pose proof WarmGate as(h0&os0&fs0&ws0&H0&_&_&_&TF0&FM0&MF0&FH0&_).
unfold Yo in H0;rewrite Ptr in H0;injection H0 as<-;destruct In;lia.
- destruct(Yeup gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)a Gate Ha)as(h1&H1&_&Hi1).
unfold Yo in H1;rewrite Ptr in H1;injection H1 as<-;exact Hi1. }
exists end_arm,hp,stop,copied,last.
split;[exact At|split;[exact TxCopied|split;[exact Tail|split;[exact End|split;[exact Key|split;[exact Al|split;[exact Room|]]]]]]].
split;[exact New|split;[exact Gc|split;[exact Cc|split;[exact FirstCopied|split;[exact WarmHandle|split;[exact Back|]]]]]].
intro Normal;subst raised.
destruct WarmHandle as(tab&Ev&WarmCell&MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as<-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yan copied child 168 first).
{ split;[exact(Ycg copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
refine(YiOh copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yah owns hp stop) (fun b len Own=>or_introl(Cover b len Own))Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)_ Tail).
exact(YrX hp stop owns Al Room).
Qed.
Theorem YiOk input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaI dispatch ->reached YaI dispatch Yjm warmed ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->let owns:=Yah base key stop in
YUU bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcS area tx)warmed ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yjm,warmed)=(None,fin) ->exists post last,reached Yjm warmed Yoa post/\
evaluate(Yoa,post)=(None,last) /\Yl fin=Yl last/\clock fin=clock last/\
YUU bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcS area tx)post/\
(forall a,YB tx 72 a \/journal_header warmed tx a ->memory post a=memory warmed a).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yjm warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBG _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YrX key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(YiOZ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcS area tx)warmed ex eq_refl Catalog)as Before.
destruct(YiOf input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcS area tx)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active(Yn _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)as(Done&_).
assert(TxEf:forall a0,YB tx 72 a0 \/journal_header warmed tx a0 ->memory ef a0=memory warmed a0).
{ intros a0 In.
change(memory ef a0=memory ex a0).
refine(Yh5M input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D
Out Sys Active(Yn _ _ _ _ _ _ At Entry)Time(conj(proj1 Before)(YhdG _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj2 Before)))Bound Front Query eq_refl U P Call Cut a0 In). }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|exact TxEf].
exact(YiOZ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcS area tx)ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
Theorem YiOl input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YaI s ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI s ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->YfZ s msg bs ->Ydf s child msg ->Yge s(child+n2w 168)%w ->Yak bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) ->Yan s msg 152 first ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YaI,s)=(Ydy raised rv,t) ->lower<=clock t ->exists post last YIG,reached YaI s Ywu post/\
evaluate(Ywu,post)=(Ydy raised rv,last) /\Yl t=Yl last/\
Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YIG/\
Ya1 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Yn6 post bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) /\
Yan post msg 152 first/\Ydf post child msg/\
YaT post bs tx msg fence first owns/\
(Yby s msg ->Yby post msg) /\
(forall a,YB tx 72 a \/journal_header s tx a ->memory post a=memory s a).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yan s child 112 msg)by(split;[apply(Ycg s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YEq raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)Ev Slot(YEL s msg bs Inputs)Run)as(call&end_&target&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]Ywu,call)=(Ydy raised rv,end_))in R.
destruct(YEN raised YaI s call end_ _ _ _ _ _ _ _ ptr rv(proj1 Mc) (YhT(strlit "ext_code_of")eq_refl)Here Fn Key R)as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaT ent bs tx msg fence first owns).
{ change(YaT(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Query:forall a,Ycz ptr 20 a ->exists b len,owns b len/\YB b len a).
{ intros a A;destruct(Yxw bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b&len&Region&W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:Yn6 ent bs pl rows n bo arr tx log buf cell directory floor(YcS area tx)).
{ exact(YXk s ent bs pl rows n bo arr tx log buf cell directory floor(YcS area tx)
(eq_trans En Same)C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YiOf input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcS area tx)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaT post bs tx msg fence first owns).
{ change(YaT(Yl post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(Yoe post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YXk ef post bs pl rows n bo arr tx log buf cell directory floor(YcS area tx)Frame Catalog)|].
assert(TxRecip:forall a,YB tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(Yh5M input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand(YhdG _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before))Base Front(conj CopyFit Query)Addr U P Call Cut)as TxK.
intros a In;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':YB tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(Yl ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,Ykz s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+now rewrite(YbD _ _ _ _ Next).
+unfold Yj in*;rewrite Observed;[exact Value|left;unfold YB].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:Yby s msg ->Yby post msg).
{ apply Yh56;intros i RangeI;unfold Yj;apply Observed;left.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yal _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yj in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(Yts child Fr)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YB.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
Theorem YiOm input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaI dispatch ->reached YaI dispatch Ywu post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->Yj dispatch child 112=Word msg ->evaluate(YaI,dispatch)=(Some(panSem.Return rv),ended) ->Yl ended=Yl resumed ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->YiOi post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->YaT ended bs tx msg fence first base/\
Yn6 ended bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) /\
YJ0 post ended tx.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:YdT child).
{ apply YkQ;rewrite<-(proj2 Md);apply(Ycg dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate&last&Gate&TxGate&Exit&Name&First&WarmGate&Guard&Cases).
pose proof(Yn _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaO _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached YaI dispatch YfD s ->YaT s bs tx msg fence first base ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) ->evaluate(YfD,s)=(Some(panSem.Return rv),last) ->YaT ended bs tx msg fence first base/\
Yn6 ended bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) /\
YJ0 s ended tx).
{ intros s At Tables Catalog Final.
destruct(YhdJ area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)as(After&Before).
pose proof(eq_trans Return Exit)as Frame.
split;[|split].
- change(YaT(Yl ended)bs tx msg fence first base);now rewrite Frame.
- exact(YXk last ended bs pl rows n bo arr tx log buf cell directory floor(YcS area tx)Frame Before).
- intros a H0;change(memory(Yl ended)a=memory s a);rewrite Frame;change(memory last a=memory s a).
assert(LN:w2n a<scratchStart/\a<>(msg+n2w 112)%w/\a<>(msg+n2w 120)%w).
{ destruct H0 as[In|Ha].
- destruct(Yh54 s bs tx msg fence first base a 112 Tables In ltac:(lia))as(Low&N1).
destruct(Yh54 s bs tx msg fence first base a 120 Tables In ltac:(lia))as(_&N2);auto.
- destruct(YeuQ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase Tables Ha)as(Sc&Nm).
split;[lia|split;apply Nm;lia]. }
destruct LN as(Low&N1&N2).
exact(YSe start dispatch s last lower child msg rv a M Base U P Dispatch Ev Cells Fr Link At Low N1 N2 Final LastTime). }
pose proof WarmGate as(hG&oG&fG&wG&_&_&_&_&TFG&FMG&MFG&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
destruct Cases as[(_& (At&Eval) &Group&Catalog)|
(end_arm&key&stop&copied&result&Copied&TxCopied&CopyRun&ArmFrame&Key&Al&Room&WarmCopy&Group&Catalog&Message&Handle& (AfterArm&Eval) &Warm)].
- destruct(Observe gate(Yn _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval)as(T1&C1&K1).
exact(conj T1(conj C1(YJ1 post gate ended tx Fit TxGate K1))).
- destruct(Warm eq_refl)as(warmed&fin&Warmed&WarmRun&FinFrame&Address&WarmTables&Before&TxWarm).
pose proof(Yn _ _ _ _ _ _ AtGate(Yn _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaO _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(YiOk input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room WarmRun)as(done_&tail&At&Tail&TailFrame&_& (Tables&Code) &TxDone).
pose proof(Yn _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yah base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(YhdI area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables&AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
assert(TxTail:YJ0 done_ tail tx).
{ intros a H0.
pose proof(YAY done_ bs tx msg fence first owns base Cover Tables)as TD.
refine(delegated_result_away dispatch child msg a(memory done_ a)Md Ev Cells Link _ _ done_ _ tail AtTail eq_refl Tail Logic.I).
- intros i Hi;assert(Hle:i+8<=176)by(destruct Hi as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct H0 as[In|Ha];[exact(proj2(Yh54 done_ bs tx msg fence first base a i TD In ltac:(lia)))|].
exact(proj2(YeuQ done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase TD Ha)i Hle).
- intros i Hi;assert(Hle:i<=280)by lia.
destruct H0 as[In|Ha];[exact(Yh53 done_ bs tx msg fence first base child a i TD Fr In Hle)|].
exact(YeuR done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a child CoverBase TD Ha Fr i Hle). }
destruct(Observe end_arm(Yn _ _ _ _ _ _ AtGate AfterArm))as(T1&C1&K1);[| |exact Eval|].
+change(YaT(Yl end_arm)bs tx msg fence first base);rewrite Frame.
exact(YAY tail bs tx msg fence first owns base Cover AfterTables).
+exact(YXk tail end_arm bs pl rows n bo arr tx log buf cell directory floor(YcS area tx)Frame AfterCatalog).
+split;[exact T1|split;[exact C1|]].
exact(YJ1 post gate ended tx Fit TxGate(YJ1 gate copied ended tx Fit TxCopied(YJ1 copied warmed ended tx Fit TxWarm(YJ1 warmed done_ ended tx Fit TxDone(YJ1 done_ tail ended tx Fit TxTail(YJ1 tail end_arm ended tx Fit(Yeut tail end_arm tx Frame)K1)))))).
Qed.
Theorem YiOn input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YaI s ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI s ->lower<=clock(snd(evaluate(Yi guestFn_process_unchecked_system_transaction,sys))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->YfZ s msg bs ->Ydf s child msg ->Yge s(child+n2w 168)%w ->Yak bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) ->Yan s msg 152 first ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YaI,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YJ0 s t tx/\
Yn6 t bs pl rows n bo arr tx log buf cell directory floor(YcS area tx).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut.
destruct(YiOl input ctxt s0 k out sys s t false rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut)as(post&last&value&Post&Continue&Return&Message&_&New&NewCatalog&FirstPost&HandlePost&WarmPost&_&TxRecip).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Post)))as Mp.
pose proof(YiOj post last false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover Mp Message Fr HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
destruct(YiOm input ctxt s0 k out sys s t post last lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Post U P
SystemTime Cut Fr Ev Link Run Return Cover Copy)as(_&BoundEnd&TxEnded).
split;[|exact BoundEnd].
refine(YJ1 s post t tx _ TxRecip TxEnded).
destruct Warm as(h&_&_&_&_&_&_&_&TF&_&_&_).
pose proof(w2n_lt fence);lia.
Qed.
End HistoryHeaderArea.
End QcTO.
Module QcTP.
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
Import Qeb Qb1 Qtx QaA Qb3 QaB Qcy QbT Qbd Qar QY QT QU QWJ QZC QnK Qav Qan QZ Qap Qcm Qaj QQ QacU Qa6 QgH QAI QQD Qa9 QuU QFo QavA Qab Qac7 Qai Qga Qbs QbJ QJ Qac QwC QcTB Qc0 Qfc QgG Qaa QN Qaq Qqq Qas QG Qaz QaQ Qae Qdc Qbq QaW Qcj QcTM QTi QcT1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
Local Abbreviation YrY:=(Yi guestFn_get_code).
 
Theorem YiOo input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys YaI dispatch ->reached YaI dispatch ext s ->lower<=clock(snd(evaluate(YaI,dispatch))) ->YUU bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YUU bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area t/\
(forall a,Ykz dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=YUU bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)in*.
pose proof(@YiOZ HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Entry Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mid:Catalog mid).
{ apply(YiOe input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns area
Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeS _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yh(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Yoe code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(YiNw input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor area CellFit BufFit KeyEarly ArrEnd
D Out(Yn _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit&Words).
pose proof(YiNg input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT&Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(YXk post t bs pl rows count bo arr tx log buf cell directory floor area(eq_trans Exit(eq_trans Exit'(YjL _ _ _ _ Ret)))(proj2 Done)).
Qed.
End QcTP.
Module QcTQ.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavD QavF QtD QTi Qa6 QZC Qga Qavn QE9 Qob QrH Qbv QavC Qtx Qqq Qfc QD1 Qav QAI Qbo QbJ QgG Qavm QFo QavA QavB QaA QacU QQD Qez QsO QsG Qd8 QdW Qdh Qb1 Qig Qfd Qaz Qcy QuU QbT Qaj Qan Qcz Qai QaB Qaf Qab Qaa Qb2 Qavl Qave Qgc Qgn QaM Qbs Qcm QaZ Qar QN QT QJ QG QQ Qeb QbQ QaQ QcC QeW Qae Qad Qac QaH QU Qaq Qfp QZ QY Qdn QfU Qgj Qgh Qg8 Qjf QCg Qdy QdO QcQ Qgg Qc6 QaG QqE Qp5 Qly Qdi QfF.
Import lemmas.
Import Qbm QaB Qfs Qaw Qv2 Qly QnK Qfp Qb3 Qag QvB.
Import Parameters.
Import alignment.
Import Qfn QaX QiH Qcy QAe Qdm QaW QeK Qgh Qbc Qam Q0O QLV Qbe Qah Qaf Qab QdI Qvb QcH QbB QgG QMS Qk2 Qbb Q9r QQq QEA QvJ Q5O QgN Q8C Qb1 Qaz QA4 Qbph Qbpr Qb4s QgJ QZ Qaq Qb4r Qb4x Qb4c Qb4d Qae Qavo Qavn Qavm QE9 Qcm Qbs Qbps.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
Local Abbreviation YrY:=(Yi guestFn_get_code).
Local Abbreviation getcode:=(Yi guestFn_get_code).
 
Theorem YiOp input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys YaI dispatch ->reached YaI dispatch ext s ->lower<=clock(snd(evaluate(YaI,dispatch))) ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->forall a,YB tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YEm HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Entry Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(MidWord:Catalog mid/\forall a,YB tx 72 a \/journal_header s tx a ->memory mid a=memory s a).
{ apply(Yh5K input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct MidWord as(Mid&Saved).
destruct(YeS _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yh(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Yoe code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(Yn _ _ _ _ _ _ Sys CodeSite)as Full.
destruct(Yo7 input ctxt s0 k out _ code_entry D Out Full)as(owner&Bs&Sk).
pose proof Active as(hp&os&fs&Ptr&A1&Max&BsEnd&TxEnd&B&_).
rewrite B in Bs;injection Bs as<-.
pose proof(Yvg input ctxt s0 k out _ code_entry _ _ D Out Full B Sk)as KeyLow.
pose proof(eq_trans Exit(eq_trans Exit'(YjL _ _ _ _ Ret)))as Result.
assert(FitC:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(BkLo:w2n bs+80<=w2n(YE bs))by lia.
assert(BkHi:w2n(YE bs)+64<=w2n tx)by lia.
intros a0 Sa;change(memory(Yl t)a0=memory s a0);rewrite Result;change(memory post a0=memory s a0).
assert(Kc:memory post a0=memory code_entry a0).
{ destruct Sa as[In|Ha].
- assert(Ap0:w2n a0+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a0)by(right;destruct In;lia).
exact(Yh52 code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v a0(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun tx 72(or_intror(conj eq_refl eq_refl))In Ap0).
- exact(Yh5L code_entry post bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v(path_mapped _ _ _ _ Mo Full)Active Sk BkLo BkHi CodeRun a0(Yeur code_entry s tx a0 FitC(fun c C0=>Saved c(or_introl C0))Ha)). }
rewrite Kc;exact(Saved a0 Sa).
Qed.
End QcTQ.
Module QcTR.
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
Import Qb1 Qtx QaA Qb3 QbT QB1 QbP Qar QavO QY QT Qag QbY Qky QU Qac1 QWJ QacH QacE Qbpj QavI QTi Qt4 QZ8 Qnm QBc Qav Q9b Qbpk Qb4x QbF QacW Qcc QacB Q6s QacA Qan QZ Qap QlP Qaj Qb4c Qb4y Qb4e QQw QaH QQ QacU Qa6 QmA QFo Qbps Qab Qac7 Qai Qbl Qjz Qga Q5P Qac6 QJ QaV Qac Qc0 QKN Qaa QN Qaq Qi0 Qas QG QCe Qaz QaQ QavH QavG Qae Qbq Qbf QaW QavK Q68 QavJ Qbpi Qmm QtD QcTM QcTB QcTN QwC QcTO QcTP QcTQ.
Open Scope N_scope.
Section HistoryHeaderArea.
Variable area:word 64->N->Prop.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
 
Theorem YiOq input ctxt s0 k out sys s t raised rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YaI s ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI s ->lower<=clock(snd(evaluate(YaI,s))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->YfZ s msg bs ->Ydf s child msg ->Yge s(child+n2w 168)%w ->Yak bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) ->Yan s msg 152 first ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YaI,s)=(Ydy raised rv,t) ->lower<=clock t ->exists post last YIG,reached YaI s Ywu post/\
evaluate(Ywu,post)=(Ydy raised rv,last) /\Yl t=Yl last/\
Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YIG/\
Ya1 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\
Yn6 post bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) /\
Yan post msg 152 first/\Ydf post child msg/\
YaT post bs tx msg fence first owns/\
(Yby s msg ->Yby post msg) /\
(forall a,YB tx 72 a \/journal_header s tx a ->memory post a=memory s a).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Slot:Yan s child 112 msg)by(split;[apply(Ycg s child 112 Ms Fr);[lia|reflexivity]|exact Link]).
destruct(YEq raised _ _ s t child msg rv(reached_root _ _) (proj1 Ms)Ev Slot(YEL s msg bs Inputs)Run)as(call&end_&target&Here&Same&Key&Match&Msg&Exit&R).
pose proof Inputs as(ptr&Lo&Hi&Word&_);rewrite Word in Match;injection Match as<-.
pose proof(path_mapped _ _ _ _ Ms Here)as Mc.
assert(Fn:FLOOKUP(code call)(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(rewrite(proj1 Mc);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")]Ywu,call)=(Ydy raised rv,end_))in R.
destruct(YEN raised YaI s call end_ _ _ _ _ _ _ _ ptr rv(proj1 Mc) (YhT(strlit "ext_code_of")eq_refl)Here Fn Key R)as(ent&ef&val&post&last&Visit&Addr&En&Call&Next&Tail&Frame&End&Code&Names).
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Visit)as H;rewrite Run,Call in H;cbn[snd]in H;lia. }
assert(Message:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Msg|discriminate]).
exists post,last,val;split;[exact Next|split;[exact Tail|split;[now rewrite Exit|split;[exact Message|split;[exact Code|]]]]].
assert(Operand:YaT ent bs tx msg fence first owns).
{ change(YaT(Yl ent)bs tx msg fence first owns);rewrite En,Same;exact Warm. }
pose proof Warm as(hp&old&fresh&warm&_&_&_&BsFit&_).
assert(Query:forall a,Ycz ptr 20 a ->exists b len,owns b len/\YB b len a).
{ intros a A;destruct(Yxw bs pl rows n log bo arr(BuilderKeyBuffer buf)tx ptr 20
ltac:(unfold sourceBase in Lo;lia)ltac:(lia)ltac:(pose proof(w2n_lt tx);lia)a A)as(b&len&Region&W).
exists b,len;exact(conj(Cover b len(or_introl Region))W). }
assert(Before:Yn6 ent bs pl rows n bo arr tx log buf cell directory floor(YcS area tx)).
{ exact(YXk s ent bs pl rows n bo arr tx log buf cell directory floor(YcS area tx)
(eq_trans En Same)C). }
assert(CopyFit:w2n ptr+20<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YiOo input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcS area tx)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand Before)Base Front(conj CopyFit Query)Addr U P Call Cut)as((WarmEnd&Catalog) &Keep).
assert(FinalTables:YaT post bs tx msg fence first owns).
{ change(YaT(Yl post)bs tx msg fence first owns);now rewrite Frame. }
split;[exact(Yoe post bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover FinalTables)|].
split;[exact(YXk ef post bs pl rows n bo arr tx log buf cell directory floor(YcS area tx)Frame Catalog)|].
assert(TxRecip:forall a,YB tx 72 a \/journal_header s tx a ->memory post a=memory s a).
{ pose proof(YiOp input ctxt s0 k out sys s ent ef ptr lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx)Cover CellFit BufFit KeyEarly ArrEnd Order D Out Sys Dispatch Visit SystemTime(conj Operand(YhdG _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before))Base Front(conj CopyFit Query)Addr U P Call Cut)as TxK.
intros a In;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
assert(In':YB tx 72 a \/journal_header ent tx a).
{ destruct In as[In|Ha];[left;exact In|right;change(journal_header(Yl ent)tx a);rewrite En,Same;exact Ha]. }
rewrite(TxK a In');change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
assert(Observed:forall a,Ykz s msg a ->memory post a=memory s a).
{ intros a A;change(memory(Yl post)a=memory s a);rewrite Frame;change(memory ef a=memory s a).
rewrite(Keep a A);change(memory(Yl ent)a=memory s a);now rewrite En,Same. }
split.
- destruct First as[Domain Value];split.
+now rewrite(YbD _ _ _ _ Next).
+unfold Yj in*;rewrite Observed;[exact Value|left;unfold YB].
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
- assert(Ordered:Yby s msg ->Yby post msg).
{ apply Yh56;intros i RangeI;unfold Yj;apply Observed;left.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
unfold YB;rewrite Yq by(pose proof(w2n_lt first);lia);lia. }
split;[|exact(conj FinalTables(conj Ordered TxRecip))].
destruct Handle as(tab&_&WarmChild&WarmMessage).
exists tab;split.
+rewrite(proj2(Yal _ _(proj1 active_writer_table)_ s _ _(proj1 Ms)dispatch_keeps_ev Next));exact Ev.
+split;unfold Yj in*;rewrite Observed;try assumption.
*right;split;[|exact SlotOrder].
destruct(Yts child Fr)as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*left;unfold YB.
pose proof Warm as(h&os&fs&ws&_&_&_&_&_&_&Room&_).
rewrite Yq by(pose proof(w2n_lt first);lia);lia.
Qed.
Theorem YiOr input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaI dispatch ->reached YaI dispatch Yjm warmed ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YaI,dispatch))) ->lower<=clock fin ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->let owns:=Yah base key stop in
YUU bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcS area tx)warmed ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yjm,warmed)=(None,fin) ->exists post last,reached Yjm warmed Yoa post/\
evaluate(Yoa,post)=(None,last) /\Yl fin=Yl last/\clock fin=clock last/\
YUU bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcS area tx)post/\
(forall a,YB tx 72 a \/journal_header warmed tx a ->memory post a=memory warmed a).
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yjm warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBG _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YrX key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(YiOZ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcS area tx)warmed ex eq_refl Catalog)as Before.
destruct(YiOo input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcS area tx)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active(Yn _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)as(Done&_).
assert(TxEf:forall a0,YB tx 72 a0 \/journal_header warmed tx a0 ->memory ef a0=memory warmed a0).
{ intros a0 In.
change(memory ef a0=memory ex a0).
refine(YiOp input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n tx)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D
Out Sys Active(Yn _ _ _ _ _ _ At Entry)Time(conj(proj1 Before)(YhdG _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj2 Before)))Bound Front Query eq_refl U P Call Cut a0 In). }
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|exact TxEf].
exact(YiOZ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcS area tx)ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
Theorem YiOs input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaI dispatch ->reached YaI dispatch Ywu post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YaI,dispatch))) ->lower<=clock ended ->YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->Yj dispatch child 112=Word msg ->evaluate(YaI,dispatch)=(Some(panSem.Return rv),ended) ->Yl ended=Yl resumed ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->YiOi area post resumed false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base ->YaT ended bs tx msg fence first base/\
Yn6 ended bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) /\
YJ0 post ended tx.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Copy.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:YdT child).
{ apply YkQ;rewrite<-(proj2 Md);apply(Ycg dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct Copy as(gate&last&Gate&TxGate&Exit&Name&First&WarmGate&Guard&Cases).
pose proof(Yn _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaO _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(Observe:forall s,reached YaI dispatch YfD s ->YaT s bs tx msg fence first base ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) ->evaluate(YfD,s)=(Some(panSem.Return rv),last) ->YaT ended bs tx msg fence first base/\
Yn6 ended bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) /\
YJ0 s ended tx).
{ intros s At Tables Catalog Final.
destruct(YhdJ area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime)as(After&Before).
pose proof(eq_trans Return Exit)as Frame.
split;[|split].
- change(YaT(Yl ended)bs tx msg fence first base);now rewrite Frame.
- exact(YXk last ended bs pl rows n bo arr tx log buf cell directory floor(YcS area tx)Frame Before).
- intros a H0;change(memory(Yl ended)a=memory s a);rewrite Frame;change(memory last a=memory s a).
assert(LN:w2n a<scratchStart/\a<>(msg+n2w 112)%w/\a<>(msg+n2w 120)%w).
{ destruct H0 as[In|Ha].
- destruct(Yh54 s bs tx msg fence first base a 112 Tables In ltac:(lia))as(Low&N1).
destruct(Yh54 s bs tx msg fence first base a 120 Tables In ltac:(lia))as(_&N2);auto.
- destruct(YeuQ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase Tables Ha)as(Sc&Nm).
split;[lia|split;apply Nm;lia]. }
destruct LN as(Low&N1&N2).
exact(YSe start dispatch s last lower child msg rv a M Base U P Dispatch Ev Cells Fr Link At Low N1 N2 Final LastTime). }
pose proof WarmGate as(hG&oG&fG&wG&_&_&_&_&TFG&FMG&MFG&_).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt first);lia).
destruct Cases as[(_& (At&Eval) &Group&Catalog)|
(end_arm&key&stop&copied&result&Copied&TxCopied&CopyRun&ArmFrame&Key&Al&Room&WarmCopy&Group&Catalog&Message&Handle& (AfterArm&Eval) &Warm)].
- destruct(Observe gate(Yn _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval)as(T1&C1&K1).
exact(conj T1(conj C1(YJ1 post gate ended tx Fit TxGate K1))).
- destruct(Warm eq_refl)as(warmed&fin&Warmed&WarmRun&FinFrame&Address&WarmTables&Before&TxWarm).
pose proof(Yn _ _ _ _ _ _ AtGate(Yn _ _ _ _ _ _ Copied Warmed))as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaO _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(YiOr input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room WarmRun)as(done_&tail&At&Tail&TailFrame&_& (Tables&Code) &TxDone).
pose proof(Yn _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yah base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(YhdI area dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail)as(AfterTables&AfterCatalog).
pose proof(eq_trans ArmFrame(eq_trans FinFrame TailFrame))as Frame.
assert(TxTail:YJ0 done_ tail tx).
{ intros a H0.
pose proof(YAY done_ bs tx msg fence first owns base Cover Tables)as TD.
refine(delegated_result_away dispatch child msg a(memory done_ a)Md Ev Cells Link _ _ done_ _ tail AtTail eq_refl Tail Logic.I).
- intros i Hi;assert(Hle:i+8<=176)by(destruct Hi as[<-|[<-|[<-|[<-|[]]]]];lia).
destruct H0 as[In|Ha];[exact(proj2(Yh54 done_ bs tx msg fence first base a i TD In ltac:(lia)))|].
exact(proj2(YeuQ done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a CoverBase TD Ha)i Hle).
- intros i Hi;assert(Hle:i<=280)by lia.
destruct H0 as[In|Ha];[exact(Yh53 done_ bs tx msg fence first base child a i TD Fr In Hle)|].
exact(YeuR done_ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first base a child CoverBase TD Ha Fr i Hle). }
destruct(Observe end_arm(Yn _ _ _ _ _ _ AtGate AfterArm))as(T1&C1&K1);[| |exact Eval|].
+change(YaT(Yl end_arm)bs tx msg fence first base);rewrite Frame.
exact(YAY tail bs tx msg fence first owns base Cover AfterTables).
+exact(YXk tail end_arm bs pl rows n bo arr tx log buf cell directory floor(YcS area tx)Frame AfterCatalog).
+split;[exact T1|split;[exact C1|]].
exact(YJ1 post gate ended tx Fit TxGate(YJ1 gate copied ended tx Fit TxCopied(YJ1 copied warmed ended tx Fit TxWarm(YJ1 warmed done_ ended tx Fit TxDone(YJ1 done_ tail ended tx Fit TxTail(YJ1 tail end_arm ended tx Fit(Yeut tail end_arm tx Frame)K1)))))).
Qed.
Theorem YiOt input ctxt s0 k out sys s t rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out YaI s ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys YaI s ->lower<=clock(snd(evaluate(YaI,s))) ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yj s child 112=Word msg ->YfZ s msg bs ->Ydf s child msg ->Yge s(child+n2w 168)%w ->Yak bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Yn6 s bs pl rows n bo arr tx log buf cell directory floor(YcS area tx) ->Yan s msg 152 first ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(YaI,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YaT t bs tx msg fence first owns/\YJ0 s t tx/\
Yn6 t bs pl rows n bo arr tx log buf cell directory floor(YcS area tx).
Proof.
intros D start Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut.
destruct(YiOq input ctxt s0 k out sys s t false rv child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out Site Sys Dispatch SystemTime Fr Ev Link Inputs Handle SlotOrder Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Warm C First U P Run Cut)as(post&last&value&Post&Continue&Return&Message&_&New&NewCatalog&FirstPost&HandlePost&WarmPost&_&TxRecip).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Post)))as Mp.
pose proof(YiOj area post last false rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor
owns Cover Mp Message Fr HandlePost New NewCatalog FirstPost WarmPost Continue)as Copy.
destruct(YiOs input ctxt s0 k out sys s t post last lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
CellFit BufFit KeyEarly ArrEnd Base Front Order D Out Sys Dispatch Post U P
SystemTime Cut Fr Ev Link Run Return Cover Copy)as(TablesEnd&BoundEnd&TxEnded).
split;[exact TablesEnd|split;[|exact BoundEnd]].
refine(YJ1 s post t tx _ TxRecip TxEnded).
destruct Warm as(h&_&_&_&_&_&_&_&TF&_&_&_).
pose proof(w2n_lt fence);lia.
Qed.
End HistoryHeaderArea.
End QcTR.
Module QcTS.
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
Import alignment.
Import QaA QlS Qjp QhH QB1 QY Qky QvW Qbg QD9 QaH QQ QaK Qdj Qe2 Qmi Qab Qbl Qjz Qga QJ Qac Qah QZ6 Q7s Qc0 Qe9 Qaa QN Qae Qbo QcF.
Import Base.
Import words.
Import Qav Qaj Qab Q7s QcSw Qi0 QlS Qjp QhH Qcf QB1 QjF QY QT Qky Qan Qbg QD9 QaN QaK Qw3 Qa6 QSV Qe2 Qmi Qai Qaf QJ Qb8 Qac Qb4 Qe9 Qaa QN Qas QG Qae Qbf Qad QcF QU QaG Qak QaL QaE Qat Qg2 Qyp QbY Qbl QaV QZ6 Qbo QAI QcSp QZ QgP QQ Qdj QvW Qjz QgE QVF QcSx QcSy QcSz QcT5 QbT QwC QcTM Qmm QJ0 Qbpj Qb4c Qb4y Qb4e QaH QcTC QtD QbP Qar Qc0 Qaz QaA QcTR.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
 
Theorem YiOu input ctxt s0 k out sys s post z x snap lower child bs pl rows n bo arr tx log buf cell dir floor msg te fence first area owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yay s ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(preparation,s)=(None,post) ->lower<=clock post ->evaluate(Yq0,z)=(None,x) ->Yy z=Yy post ->Ya z(strlit "snapshot")snap ->reached QG.entry_call start Yce x ->opened_child_layout s child ->Yj s child 112=panSem.Word msg ->Yg1 s msg te ->YfZ s msg bs ->Ydf s child msg ->Yan s msg 152 first ->Yak bs tx ->w2n bs<=floor ->w2n YG<=w2n bs ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Yn6 s bs pl rows n bo arr tx log buf cell dir floor(YcS area tx) ->YaT x bs tx msg fence first owns/\
Yn6 x bs pl rows n bo arr tx log buf cell dir floor(YcS area tx) /\YJ0 s x tx.
Proof.
intros D start Out Sub Visit Prior Saved Prep Cut Store Same Snap Launch Layout Link Empty Input Warm Slot0 Order Base Front CellFit BufFit KeyEarly ArrEnd Cover Group Scan.
pose proof(Yn _ _ _ _ _ _ Out Sub)as Sys.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Sys Visit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(PrepSite:reached Yay s preparation s).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]. }
assert(RootPrep:reached QG.entry_call start preparation s)by exact(Yn _ _ _ _ _ _ Root PrepSite).
pose proof(evaluate_clock _ _ _ _ Prep)as Earlier.
assert(U:YD QG.entry_call start(lower+1))by(intros p x0 f args b ls sh C0 S A E B;exact(Prior p x0 f args b ls sh C0 S A E ltac:(lia))).
assert(P:YC QG.entry_call start(lower+1))by(intros tag x0 sp fp S B;exact(Saved tag x0 sp fp S ltac:(lia))).
 
assert(Ready:YaT post bs tx msg fence first owns/\Yn6 post bs pl rows n bo arr tx log buf cell dir floor(YcS area tx) /\YJ0 s post tx).
{ assert(Step:forall finish:state 64 HostMemory.HostMemory,memaddrs finish=memaddrs s ->be finish=be s ->Yy post=Yy finish ->mapped finish ->YaT finish bs tx msg fence first owns ->Yn6 finish bs pl rows n bo arr tx log buf cell dir floor(YcS area tx) ->YJ0 s finish tx ->YaT post bs tx msg fence first owns/\Yn6 post bs pl rows n bo arr tx log buf cell dir floor(YcS area tx) /\YJ0 s post tx).
{ intros finish Domain Byte Eq Mf G C Tk.
destruct(evaluate_invariants _ _ _ _ Prep)as(Dp&_&Bp&_).
assert(Dom:memaddrs post=memaddrs finish)by now rewrite Dp,Domain.
assert(B:be post=be finish)by now rewrite Bp,Byte.
pose proof(f_equal fst Eq:memory post=memory finish)as Em;pose proof(f_equal snd Eq:globals post=globals finish)as Eg.
pose proof G as(h&o1&f1&w1&Hp&Al&Hi&_).
assert(Fr:table_heap_frame finish post h h).
{ constructor;try assumption;try lia;try now rewrite Eg.
- unfold Yo;rewrite Eg;exact Hp.
- intros;now rewrite Em. }
destruct(YiNy finish post h h bs pl rows n bo arr tx log buf cell dir floor msg fence first(YcS area tx)owns Cover Mf G C Fr ltac:(now rewrite Eg)ltac:(now rewrite Eg))as(Gp&Cp).
split;[exact Gp|split;[exact Cp|]].
intros a Ha;rewrite Em;exact(Tk a Ha). }
destruct(YaL YI preparation s)as(work&W).
destruct(YBp s post work(proj1 Ms)Prep W)as[(Data&_)|(depth&finish&v&j&_&Entry&Call&_&Data&_&_&At)].
- exact(Step s eq_refl eq_refl Data Ms Group Scan(fun _ _=>eq_refl)).
- pose proof(path_mapped _ _ _ _ Ms(Yn _ _ _ _ _ _ PrepSite At))as Md.
pose proof(f_equal fst Entry:memory depth=memory s)as Mem.
pose proof(f_equal snd Entry:globals depth=globals s)as Gl.
pose proof Layout as(Record&Active&_).
assert(Ev:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(K:Yj depth child 112=panSem.Word msg)by(unfold Yj;now rewrite Mem).
assert(Env:Yg1 depth msg te)by(unfold Yg1,Yj in*;now rewrite Mem).
destruct Env as(_&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycg depth child 112 Md Record);[lia|reflexivity]).
destruct(YPE false depth finish child msg te v(proj1 Md)Ev Dom K Te Zero Call)as(dispatch&ended&val&Here&Frame&Eval&End).
pose proof(Yn _ _ _ _ _ _ At Here)as PrepDispatch.
pose proof(Yn _ _ _ _ _ _ PrepSite PrepDispatch)as Route.
pose proof(Yn _ _ _ _ _ _ Visit Route)as Site.
pose proof(path_mapped _ _ _ _ Ms Route)as Mc.
assert(G:globals dispatch=globals s)by(exact(eq_trans(f_equal(@globals _ _)Frame)Gl)).
assert(Dt:memory dispatch=memory s)by(exact(eq_trans(f_equal(@memory _ _)Frame)Mem)).
assert(D1:memaddrs dispatch=memaddrs s)by(now rewrite(proj2 Mc),(proj2 Ms)).
pose proof(reached_byte_order _ _ _ _ Route)as Byte.
pose proof Group as(hp&old&fresh&warm&Ptr&Align&High&BT&TF&FM&MF&FH&_).
assert(Fr:table_heap_frame s dispatch hp hp).
{ constructor;try assumption;try lia;try now rewrite G.
- unfold Yo;rewrite G;exact Ptr.
- intros;now rewrite Dt. }
destruct(YiNy s dispatch hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first(YcS area tx)owns Cover Ms Group Scan Fr ltac:(now rewrite G)ltac:(now rewrite G))as(Own&Bound).
assert(Slot1:Yan dispatch msg 152 first)by(destruct Slot0 as(Dm&Cm);split;[now rewrite D1|unfold Yj in*;now rewrite Dt]).
assert(Args:YfZ dispatch msg bs)by(unfold YfZ,Yj in*;now rewrite Dt).
assert(Handle:Ydf dispatch child msg)by(unfold Ydf,Yj in*;now rewrite G,Dt).
assert(Slot:Yan dispatch child 112 msg)by(change(Yan(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(Cells:YdT child).
{ apply YkQ;rewrite<-(proj2 Mc);apply(Ycg dispatch child _ Mc Record);
[lia|reflexivity|lia|reflexivity]. }
assert(Ord:Yge dispatch(child+n2w 168)%w).
{ apply(Yug start s depth dispatch lower child _ M(Yae _ _ _ D)U P RootPrep ltac:(lia)Layout At Entry Here).
rewrite Yq by(pose proof(proj1 Cells);lia);lia. }
assert(Done:lower<=clock(snd(evaluate(YaI,dispatch)))).
{ pose proof(YaO _ _ _ _ PrepDispatch)as T;rewrite Prep in T;cbn[snd]in T;lia. }
assert(EvD:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(rewrite G;exact Active).
assert(KD:Yj dispatch child 112=panSem.Word msg)by exact(proj2 Slot).
assert(EndCut:lower<=clock ended)by(rewrite Eval in Done;exact Done).
destruct(YiOt area input ctxt s0 k out sys dispatch ended val child msg lower bs pl rows n bo arr tx log buf cell dir floor fence first owns
D Out(Yn _ _ _ _ _ _ Sub Site)Sub Site Done Record EvD KD Args Handle Ord Order Base Front CellFit BufFit KeyEarly ArrEnd
Cover Own Bound Slot1 Prior Saved Eval EndCut)as(Ge&Tx&Ce).
destruct(evaluate_invariants _ _ _ _ Eval)as(De&_&Be&_).
refine(Step ended _ _ _(YQ _ _ _ _ Eval Mc)Ge Ce _).
+now rewrite De,D1.
+now rewrite Be,Byte.
+rewrite Data;exact(f_equal Yy End:Yy(Yl finish)=Yy(Yl ended)).
+intros a Ha;rewrite<-Dt;apply Tx;destruct Ha as[Ha|Ha];[now left|right].
destruct Ha as(j0&tb&Ij&Gj&Ca);exists j0,tb;split;[exact Ij|split;[unfold Yj in*;now rewrite Dt|exact Ca]]. }
 
destruct Ready as(Tables&Reads&Tk).
pose proof(path_mapped _ _ _ _ M Launch)as Mx.
destruct(Yd9u input ctxt s0 k lower s D U P RootPrep ltac:(lia))as(rec&Cur&Bottom&Room).
pose proof(YMT s post(proj1 Ms)Prep(strlit "cur_cont")(or_intror eq_refl))as Key;rewrite Cur in Key.
pose proof(f_equal fst Same:memory z=memory post)as Mz;pose proof(f_equal snd Same:globals z=globals post)as Gz.
assert(Ea:eval z(Yfs(strlit "cur_cont")24)=Some(ValWord(rec+n2w 24)%w))by(apply YdC;rewrite Gz;exact Key).
assert(Ew:eval z(Var Local(strlit "snapshot"))=Some(ValWord snap))by exact Snap.
destruct(YbK _ _ _ _ _ _ Ea Ew Store)as(_&_&Keep).
destruct(Ybl _ _ _ _ Store)as(_&Gs).
assert(Gl:globals x=globals post)by now rewrite Gs.
destruct(evaluate_invariants _ _ _ _ Prep)as(Dp&_&Bp&_).
assert(Dom:memaddrs x=memaddrs post)by now rewrite(proj2 Mx),Dp,(proj2 Ms).
assert(Byte:be x=be post)by(rewrite Bp,(reached_byte_order _ _ _ _ Launch),(reached_byte_order _ _ _ _ Root);reflexivity).
pose proof Tables as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&_).
assert(Words:forall a,w2n a+8<=w2n hp ->memory x a=memory post a).
{ intros a Bound;rewrite<-Mz;apply Keep;intro Eq;subst a.
rewrite Yq in Bound by lia;change(w2n Yz)with scratchStart in Hi;lia. }
assert(Mp:mapped post)by exact(YQ _ _ _ _ Prep Ms).
assert(Fr:table_heap_frame post x hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
unfold Yo;rewrite Gl;exact Hp. }
destruct(YiNy post x hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first(YcS area tx)owns Cover Mp Tables Reads Fr ltac:(now rewrite Gl)ltac:(now rewrite Gl))as(Gx&Cx).
split;[exact Gx|split;[exact Cx|]].
intros a Ha;rewrite<-(Tk a Ha),<-Mz;apply Keep;intro Eq.
assert(Below:w2n a<scratchStart).
{ destruct Ha as[In|Hd];[exact(proj1(Yh54 s bs tx msg fence first owns a 0 Group In ltac:(lia)))|].
pose proof(proj1(YeuQ s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns a Cover Group Hd));lia. }
subst a;rewrite Yq in Below by lia;lia.
Qed.
End QcTS.
Module QcTT.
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
Import Qauy Qc0 QbF Qav2 QYi Qca Qez QaA Qb1 Qar Qo9 QJ6 QB1 Qa6 QxS QbN Qdm Qbr QaK QiV Qe6 QcH Qfc Qbc Qan QbT Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qav QY QZ QbB QaV QtD QaH Qr7 Q6H Qaz2 QazI QazJ QazK Qe9 Qbo Qky Qe2 Qac3 Qmi Qcx.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Theorem YiOv input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists process after last frame msg te tx log buf address fence first,reached body sys Ycj process/\reached Ycj process Yay after/\
evaluate(Yay,after)=(Some(panSem.Return(ValWord frame)),last) /\
opened_child_layout after frame/\Yj after frame 112=Word msg/\Yg1 after msg te/\
YcW after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
YfZ after msg bs/\Ydf after frame msg/\
YMB after tx log address/\w2n YG<=w2n bs/\Yak bs tx.
Proof.
intros D start Out Site U P Cut Run S CellFit.
destruct(Yebz input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)as(process&mid&frame&msg&te&wrapper&returned&before&last0&packet&tx&log&buf&directory&floor&fence&first& (address&Fields) &_&Wr&_&ToProcess&Body&_&_&_&_&_&Time&_&Msg&Empty&Order&Front&_&_&_&_&Group&Active&Inputs&_).
pose proof(Yn _ _ _ _ _ _ Wr ToProcess)as From.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site From))as Root.
assert(U1:YD QG.entry_call start(lower+1))by(intros p x f args b ls sh Pairs At Call Ent Enough;exact(U p x f args b ls sh Pairs At Call Ent ltac:(lia))).
assert(P1:YC QG.entry_call start(lower+1))by(intros tag x sp fp A B;exact(P tag x sp fp A ltac:(lia))).
destruct(Yec1 input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)address
D U1 P1 Root Msg Empty Group Fields Body Time)as(after&last&Visit&RunTail&_&_&_&Layout&_&Link&Env&_&hp&Post&Fr&_&Warm).
pose proof(YCg process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Active Fr)as ActiveAfter.
pose proof(YOU process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp Active Fr)as Fit.
exists process,after,last,frame,msg,te,tx,log,buf,address,fence,first.
exact(conj From(conj Visit(conj RunTail(conj Layout(conj Link(conj Env(conj ActiveAfter(conj(Y0H process after msg bs hp hp Inputs Fr Fit)(conj(Warm fence first Active)(conj Post(conj Front Order))))))))))).
Qed.
End QcTT.
Module QcTU.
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
Import QaA QaB QT QbY Q6H Qb0Q QbD QaF Qaj Qb5P Qb4y Qiz QbG QQ QaK Qab Qai Qbl Qeg Qaf QJ QZ6 Qbm Qb4 Qe9 Qaa QN Qb52 QG Qam Qbf QZ1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiOw input ctxt s0 k lower sys after s t head child bs pl rows n bo arr tx log builder msg fence first address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yay after ->reached Yay after Yce s ->lower<=clock s ->YF s child ->evaluate(Yce,s)=(Some(panSem.Return(ValWord child)),t) ->YjR s child ->reached Yce s driver head ->YcW after bs pl rows n bo arr tx log builder msg fence first ->YMB after tx log address ->YJ0 after s tx ->Yev2 s log ->YGp head tx log address.
Proof.
intros D start U Saved Sys After At Time Ev Run Quiet Visit Tables Fields Keep Journal.
pose proof(Yn _ _ _ _ _ _ After At)as Path.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Site.
pose proof(Yev3 after after s bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)address(fun _ _ H=>H)Tables(YiNM _ _ _ _ _ _ _ _ _ _ _ _ _ Tables)Fields(Yeuv after tx)Keep(YbD _ _ _ _ At)Journal)as Seed.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YWD input ctxt s0 k lower s child D U Saved Site Time Ev)as(rec&Fr&Cur&Floor&Gap).
destruct(Yeek _ _ _ Run)as(next&Call&Tail).
assert(Step:reached Yce s YuM next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaD drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back&Drive&Ret).
destruct(Yc5 next back None _ _ Drive)as(q&ds&rt&out&last&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yh(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&L&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(actual:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Yce s driver actual)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Empty:Ybh s)by exact(Yez input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:YdT child)by(apply YkQ;rewrite<-(proj2 Ms);apply(Ycg s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(Yew0 s next actual child rec tx log address Ms Ev Cur Floor Gap Cells Empty Quiet Call eq_refl Seed)as HeadSeed.
pose proof(YXh sys actual head(YP _ _(proj1 M)_ _ Sys)
(Yn _ _ _ _ _ _ Path Rhead)(Yn _ _ _ _ _ _ Path Visit))as Same.
now rewrite<-Same.
Qed.
End QcTU.
Module QcTV.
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
Import QaA Qc5q Qcf QbT QY QT Q6H Qabu QZ QaF Qaj Qb4y Qb4e QaM QaN QQ QbnQ QaK Qe2 Qmi Qab Qai Qga Qg2 Q5j Qeg Qaf QbnR QJ Qah QcTH QcTU Qb4 Qe9 QgE Qaa QN Qb52 Qaq QVF QG Qac Qdj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Theorem YiOx input ctxt s0 k lower out sys after last s t head child bs pl rows n bo arr tx log builder msg te fence first address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys Yay after ->evaluate(Yay,after)=(Some(panSem.Return(ValWord child)),last) ->reached Yay after Yce s ->lower<=clock s ->YF s child ->evaluate(Yce,s)=(Some(panSem.Return(ValWord child)),t) ->YjR s child ->reached Yce s driver head ->opened_child_layout after child ->Yj after child 112=Word msg ->Yg1 after msg te ->YcW after bs pl rows n bo arr tx log builder msg fence first ->YMB after tx log address ->
(forall depth dispatch ended v,reached preparation after YaY depth ->Yy depth=Yy after ->reached YaY depth YaI dispatch ->Yl dispatch=Yl depth ->evaluate(YaI,dispatch)=(Some(panSem.Return v),ended) ->YJ0 dispatch ended tx) ->YGp head tx log address.
Proof.
intros D start U Saved Out To After Done At Time Ev Run Quiet Visit Layout Link Empty Tables Fields Keep.
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
pose proof(Yn _ _ _ _ _ _ Sys After)as Root.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(YhXR after head(proj1 Ma)(Yn _ _ _ _ _ _ At Visit))as(q&Hit).
destruct(Yh0z after q(proj1 Ma)Hit)as(post&Prep).
assert(Ready:reached Yay after prepared post).
{ change(reached(Seq Skip(Seq preparation prepared))after prepared post).
eapply reached_child;[|apply seq_right_run;exact Prep].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(Ret:evaluate(prepared,post)=(Some(panSem.Return(ValWord child)),last)).
{ change(evaluate(Seq Skip(Seq preparation prepared),after)=(Some(panSem.Return(ValWord child)),last))in Done.
rewrite Y6w,evaluate_eqn in Done;cbn[evaluate_body]in Done;rewrite fix_clock_evaluate,Prep in Done;exact Done. }
destruct(YgK _ _ _ _ root_frame_launch_path _ _ _ _ _ Ready Ret)as(u&fin&Path&Launch&_&End).
pose proof(Yh0x sys u s(YP _ _(proj1 M)_ _ Sys)
(Yn _ _ _ _ _ _ After Launch)(Yn _ _ _ _ _ _ After At))as Same;subst u.
pose proof(Yn _ _ _ _ _ _ Root(Yqy after))as Here.
destruct(Yd9u input ctxt s0 k lower after D U Saved Here(N.le_trans _ _ _ Time(YaE _ _ _ _ At)))as(rec&Cur&Bottom&Room).
pose proof(YMT after post(proj1 Ma)Prep(strlit "cur_cont")(or_intror eq_refl))as Key.
rewrite Cur in Key.
destruct(YfJ _ _ _ _ _ Path)as(z&Snap&Data).
destruct(YUq post z rec(YP _ _(proj1 Ma)_ _ Ready)Key Snap)as(G&Words).
injection Data as Mt Gt.
destruct(YiOK after post child msg te tx Ma Layout Link Empty Prep Keep)as(K&J).
refine(YiOw input ctxt s0 k lower sys after s t head child bs pl rows n bo arr tx log builder msg fence first address
D U Saved Sys After At Time Ev Run Quiet Visit Tables Fields _ _).
- intros a H;rewrite<-Mt,Words;[exact(K a H)|].
assert(L:w2n a+8<=scratchStart).
{ destruct H as[Cell|Header].
- destruct Tables as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&_).
unfold YB in Cell;change(w2n hp<=scratchStart)in Hi;lia.
- exact(proj1(YeuQ after bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)a(fun _ _ O=>O)Tables Header)). }
intro Eq;subst a;rewrite Yq in L by lia;lia.
- pose proof(Yn _ _ _ _ _ _ To After)as A.
destruct(YSf start out s after _ _(proj1 M)Out(Yn _ _ _ _ _ _ A At)A)as(EJ&EC).
destruct Fields as(_&_&Zero&Name&Cap&_).
unfold Yev2;rewrite EJ,EC;split;[rewrite<-Gt,G,J;exact Zero|exact(conj Name Cap)].
Qed.
End QcTV.
Module QcTW.
Import QwC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QbY QvW QtA Qb4c Qb4y QQ QaK Qdj Qe2 Qmi Qab QaE Qbl Qga QJ Qah Qaa Qat Qac Qas QQw QfO Qm0 QdW Qj7 Qjs Qa3 Qaq QbP Qae Qaf QN QY Qls.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YiOy {F}(s t:state 64 F)dir ceiling:mapped s ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->FLOOKUP(globals t)(Yag false)=FLOOKUP(globals s)(Yag false) ->
(forall hp,Yo s hp ->forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YdK s dir ceiling ->YdK t dir ceiling.
Proof.
intros M D B G Ac Ix Frame(hp&parts&records&zones&Dir&Pieces&Idx&Lists).
pose proof(proj1 Dir)as H.
assert(Top:Yo t hp)by(unfold Yo;now rewrite G).
assert(Keep:forall b len,Yen s hp dir parts records zones b len ->forall a,YB b len a ->memory t a=memory s a).
{ intros b len P a(L&R);destruct(Ynk _ _ _ _ _ _ Dir b len P)as(_&_&End).
apply(Frame hp H);lia. }
exists hp,parts,records,zones;split.
- exact(Yps s t hp hp dir parts parts records zones Dir M D B Top(N.le_refl _)(or_introl eq_refl)Ac Keep).
- split.
+intros b len P;exact(Pieces b len(YvX s t hp hp dir parts parts records zones Dir Keep b len P)).
+split;[|exact(Yhb1 s t hp dir parts records zones ceiling Lists Keep)].
intros item Name(Lo&Width&Wide&Content)b len P;rewrite Ix in Name.
refine(Idx item Name(conj Lo(conj Width(conj Wide _)))b len P).
refine(YfL t s hp hp _ _ _(table_lanes item)_ Content(N.le_refl _)Width eq_refl(eq_sym D)(eq_sym B)_).
intros x n a S(L&R);destruct(Yhi _ _ _ _ _ _ Content Lo Wide x n S)as(_&_&End).
symmetry;apply(Frame hp H);lia.
Qed.
Lemma YiOz {F}(s t:state 64 F)child msg te area:mapped s ->opened_child_layout s child ->Yj s child 112=Word msg ->Yg1 s msg te ->evaluate(preparation,s)=(None,t) ->
(forall dir,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->YdK s dir area) ->
(forall depth dispatch ended v,reached preparation s YaY depth ->Yy depth=Yy s ->reached YaY depth YaI dispatch ->Yl dispatch=Yl depth ->evaluate(YaI,dispatch)=(Some(panSem.Return v),ended) ->forall dir,FLOOKUP(globals ended)(strlit "bal_accounts")=Some(ValWord dir) ->YdK ended dir area) ->forall dir,FLOOKUP(globals t)(strlit "bal_accounts")=Some(ValWord dir) ->YdK t dir area.
Proof.
intros M(Rec&Ev&_)Link(Size&_&Env&Zero)Run Seed Keep dir Account.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(YaL YI preparation s)as(k&Work).
destruct(YBp s t k(proj1 M)Run Work)as[(MG&_)|(depth&finish&rv&j&Code&InData&Body&_&OutData&_&_&At)].
{ injection MG as Mem Gl;rewrite Gl in Account.
exact(YiOy s t dir _ M D B ltac:(now rewrite Gl)ltac:(now rewrite Gl)ltac:(now rewrite Gl) (fun _ _ a _=>f_equal(fun m=>m a)Mem)(Seed dir Account)). }
pose proof(path_mapped _ _ _ _ M At)as Md.
injection InData as Mem Gl;injection OutData as Back Names.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by now rewrite Gl.
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
assert(E:Yj depth msg 8=Word te)by(unfold Yj;now rewrite Mem).
assert(Z:Yj depth te 152=Word(n2w 0))by(unfold Yj;now rewrite Mem).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycg depth child 112 Md Rec);[lia|reflexivity]).
destruct(YPE false depth finish child msg te rv Code Ed Dom L E Z Body)as(en&last&v&Site&Init&Call&End).
specialize(Keep depth en last v At ltac:(unfold Yy;now rewrite Mem,Gl)Site Init Call).
pose proof(path_mapped _ _ _ _ Md Site)as Me.
pose proof(YQ _ _ _ _ Call Me)as Ml.
assert(G:globals t=globals last)by(rewrite Names;exact(f_equal(@globals _ _)End)).
rewrite G in Account.
refine(YiOy last t dir _ Ml _ _ ltac:(now rewrite G)ltac:(now rewrite G)ltac:(now rewrite G)_(Keep dir Account)).
- rewrite D.
exact(eq_trans(proj2 M) (eq_sym(proj2 Ml))).
- destruct(evaluate_invariants _ _ _ _ Call)as(_&_&Byte&_).
rewrite B,Byte,(f_equal(@be _ _)Init:be en=be depth).
symmetry;exact(QQw.reached_byte_order _ _ _ _ At).
- intros hp H a L0;rewrite Back;exact(f_equal(fun x=>memory x a)End).
Qed.
End QcTW.
Module QcTX.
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
Import Qauy Qc0 QbF Qav2 QYi Qca Qez QaA Qb1 Qar Qo9 QJ6 Qmi QB1 Qa6 QxS QbN Qdm Qbr QaK QiV Qe6 QcH Qfc Qbc Qan QbT Qai QaB Qac QU QN QT QJ Qaf QQ QG Qab Qaa Qaj Qav QY Qbo QZ QbB QaV QtD QaH Qr7 QcTK QfO QavX Qls QwC QcTC.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Theorem YiP0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv process tx dir plan:Yih sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Ycj process ->FLOOKUP(globals process)(strlit "ts")=Some(ValWord tx) ->FLOOKUP(globals process)(strlit "bal_accounts")=Some(ValWord dir) ->YdK process dir(plan tx).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit Hit Ts Accounts.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
destruct(YiOV input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv plan SeedArea
D Out Site U P Cut Run S CellFit)as(call&end_&msg&owner&log&buf&directory&floor&fence&first&JournalName&CallSite&Wrap&Frame&Clock&Time&Msg&Front&Order&Floor&ArrBuf&Align&BufFit&G&Warm&C&First&Builder&target&Target&TargetLow&TargetNear&TargetWord&TargetRead).
pose proof(Yn _ _ _ _ _ _ At CallSite)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Mw.
destruct(YIt start call msg lower M Base Full U P Time Msg)as(ptr&Lo&Region&Field).
rewrite<-(proj1 actual_system_out_bind),(proj2 actual_system_out_bind)in CallSite,Wrap.
destruct(YeS _ _ _ _ _ _ _ _ _ _ CallSite Wrap)as(vs&pc&ls&rt&val&returned&last&Args&Lookup&E&R&Post&Tail&Exit&Cl).
assert(EvalArgs:extra.OPT_MMAP(eval call)[Var Local(strlit "m")]=Some[ValWord msg])by(cbn[extra.OPT_MMAP eval];unfold Ya in Msg;rewrite Msg;reflexivity).
rewrite EvalArgs in Args;injection Args as<-.
pose proof(Yo8 _ _ _ _ _ _ _ _ _ _ _ _ _ Wrap EvalArgs Lookup R)as Shape.
unfold lookup_code in Lookup;rewrite(proj1 Mw),output_wrapper_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
destruct(Yfh val Shape)as(packet& ->).
lazymatch type of R with evaluate(_,?st)=_=>set(wrapper:=st)in*end.
assert(Message:Ya wrapper(strlit "msg")msg)by reflexivity.
destruct(YiO1 wrapper returned bs pl rows n bo arr owner log buf cell directory floor
msg ptr packet(plan owner)Mw Message Region Field Lo G(YXk call wrapper bs pl rows n bo arr owner log buf cell directory floor _ eq_refl C)R)as(en&mid&frame&hp&top&Seen&_&_&_&Tables&Scan).
assert(en=process)by exact(YeH3 sys en process(proj1(path_mapped _ _ _ _ M At))
(Yn _ _ _ _ _ _ E Seen)Hit).
subst en.
destruct Tables as(_&_&_&_&_&_&_&_&_&T&_).
rewrite Ts in T;injection T as<-.
destruct Scan as(h&parts&records&zones&Dir&_&_&_&_&_&Reads).
pose proof(proj1(proj2 Dir))as Name;rewrite Accounts in Name;injection Name as<-.
exists h,parts,records,zones;auto.
Qed.
End QcTX.
Module QcTY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QbT QB1 QbP Qar QY QT Qky Qca Qav QbF QZ QlP Qaj Qb4y QQw QaH QQ QaK Qdj Qyp Qauv QFo Qab Qai Qga Qav7 Qaf QbnR QJ QaV Qac Qah QcTO Qe9 Qaa QN Qi0 QG Qav3 Qae Qbo Qbf QVO QcTX QfO Qls QtD QwC QcTC.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Theorem YiP1 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction dir plan:Yih sys plan ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Yay x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->FLOOKUP(globals x)(strlit "bal_accounts")=Some(ValWord dir) ->YdK x dir(plan transaction).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit X Tx Ac.
pose proof(YeGL input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Ycj process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YD QG.entry_call start(lower+1))by(intros p u0 f args b ls sh C0 S0 A E B Arenas;exact(U p u0 f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))by(intros tag u0 sp fp S0 B;exact(P tag u0 sp fp S0 ltac:(lia))).
pose proof Warm as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts0&_).
pose proof C as(_&_&_&_& (_&Account&_) &_).
pose proof(YiP0 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv process tx directory plan SeedArea
D Out Site U P Cut Run S CellFit Body Ts0 Account)as Lim.
pose proof(history_scan_region process bs pl rows n bo arr tx log buf cell directory floor _(YRJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ C)Lim)as Tight.
destruct(YiO0 input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(plan tx)owns
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs Tight Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(Yn _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
pose proof(Yn _ _ _ _ _ _ Body TailAt)as AtTail.
assert(x=after).
{ apply(YNi sys x after(YP _ _(proj1 Mo)_ _ Site)).
- exact(Yn _ _ _ _ _ _ X(Yqy x)).
- exact(Yn _ _ _ _ _ _ AtTail(Yqy after)). }
subst x.
pose proof Wa as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
rewrite Ts in Tx;injection Tx as<-.
destruct Ca as(h&parts&records&zones&Dir&_&_&_&_&_&Reads).
pose proof(proj1(proj2 Dir))as NameAfter;rewrite Ac in NameAfter;injection NameAfter as<-.
exists h,parts,records,zones;auto.
Qed.
End QcTY.
Module QcTZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QbT QB1 QbP Qar QY QT Qky Qca Qav QbF QZ QlP Qaj Qb4y QQw QaH QQ QaK Qdj Qyp Qauv QFo Qab Qai Qga Qav7 Qaf QbnR QJ QaV Qac Qah QcTO Qe9 Qaa QN Qi0 QG Qav3 Qae Qbo Qbf QVO QcTY Qls QfO QtD QwC QcTM QcTC Qmm Qdh.
Open Scope N_scope.
Lemma YiP2 {F}(s:state 64 F)bo arr pl rows n bs cell:YbR s bo arr pl rows n bs cell ->Yih s(YcS(fun _ _=>True)).
Proof.
intros S hp dir H A.
destruct(YhbV s bo arr pl rows n bs cell S hp dir H A)as(h&ps&rs&zs&D&B&I&Lists).
exists h,ps,rs,zs;split;[exact D|split].
- intros b len J;exact(conj(B b len J)Logic.I).
- split;[intros r N R b len J;exact(conj(I r N R b len J)Logic.I)|].
intros ad A0 k;exact(YD6 s(YPL hp) (YcS(fun _ _=>True)hp)ad _ _(fun b len P=>conj P Logic.I) (Lists ad A0 k)).
Qed.
Lemma YiP3 {F}(s:state 64 F)dir tx area:YdK s dir(YcS area tx) ->YyO s dir(w2n tx).
Proof.
intros(h&ps&rs&zs&D&B&I&_);exists h,ps,rs,zs;split;[exact D|split].
- intros b len J;exact(proj1(B b len J)).
- intros r N R b len J;exact(proj1(I r N R b len J)).
Qed.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Theorem YiP4 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v area:Yih sys(YcS area) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Yay x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->reached preparation x YaY depth ->Yy depth=Yy x ->reached YaY depth YaI dispatch ->Yl dispatch=Yl depth ->evaluate(YaI,dispatch)=(Some(panSem.Return v),ended) ->YJ0 dispatch ended transaction/\
(forall directory,FLOOKUP(globals ended)(strlit "bal_accounts")=Some(ValWord directory) ->YdK ended directory(YcS area transaction)).
Proof.
intros SeedArea D start Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval.
pose proof(YeGL input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out Site U P Cut Run S CellFit)as ProcessData.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct ProcessData as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(Yn _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Ycj process)by(exact(Yn _ _ _ _ _ _ Site Body)).
assert(Un:YD QG.entry_call start(lower+1))by(intros p u0 f args b ls sh C0 S0 A E B Arenas;exact(U p u0 f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YC QG.entry_call start(lower+1))by(intros tag u0 sp fp S0 B;exact(P tag u0 sp fp S0 ltac:(lia))).
destruct(YeGT input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns
D Un Pn Cover(Yn _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(Yn _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
pose proof(Yn _ _ _ _ _ _ Body TailAt)as AtTail.
assert(x=after).
{ apply(YNi sys x after(YP _ _(proj1 Mo)_ _ Site)).
- exact(Yn _ _ _ _ _ _ X(Yqy x)).
- exact(Yn _ _ _ _ _ _ AtTail(Yqy after)). }
subst x.
pose proof Wa as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
rewrite Ts in Tx;injection Tx as<-.
pose proof Ca as(_&_&_&_& (_&Ac&_) &_).
pose proof(YiP1 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx directory(YcS area)SeedArea
D Out Site U P Cut Run S CellFit AtTail Ts Ac)as Lim.
pose proof(history_scan_region after bs pl rows n bo arr tx log buf cell directory floor _(YRJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ca)Lim)as Tight.
pose proof(Yqy after)as Prep.
pose proof(Yn _ _ _ _ _ _ Prep(Yn _ _ _ _ _ _ Depth DepthDispatch))as Dispatch.
pose proof S as(_&_&_&hp&dir&parts&records&zones&keybuf&top&_&_&_&_&_&KeyEarly&_).
assert(DispatchTime:lower<=clock ended).
{ pose proof(YaO _ _ _ _ TailAt)as T;rewrite Process,Tail in T;cbn[snd]in T.
pose proof(YaO _ _ _ _ Dispatch)as E;rewrite Tail,Eval in E;cbn[snd]in E;lia. }
pose proof(proj1 Order)as KeyLow.
pose proof(Yn _ _ _ _ _ _ AtTail Dispatch)as AtDispatch.
assert(DispatchSlots:forall off,off<=168 ->Yge dispatch(child+n2w off)%w).
{ intros off Fits;pose proof(YaO _ _ _ _ TailAt)as TailTime;rewrite Process,Tail in TailTime;cbn[snd]in TailTime.
pose proof(evaluate_clock _ _ _ _ Tail)as TimeAfter.
apply(Yug start after depth dispatch lower child _ M(Yae _ _ _ D)Un Pn(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ After Prep))ltac:(lia)Layout Depth DepthData DepthDispatch).
destruct(Yts child(proj1 Layout))as(High&Low);change scratchEnd with 2965299200 in High.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
pose proof(DispatchSlots 168(N.le_refl _))as SlotOrder.
pose proof(path_mapped _ _ _ _ Ma(Yn _ _ _ _ _ _ Prep Depth))as Md.
pose proof(f_equal fst DepthData:memory depth=memory after)as Mem.
pose proof(f_equal snd DepthData:globals depth=globals after)as Globals.
assert(Ed:FLOOKUP(globals depth)(strlit "ev")=Some(ValWord child))by(rewrite Globals;exact(proj1(proj2 Layout))).
assert(L:Yj depth child 112=Word msg)by(unfold Yj;now rewrite Mem).
pose proof Wa as(hp0&old&fresh&warm&Ptr&Ali&Hi&_).
assert(Top:Yo depth hp0)by(unfold Yo;now rewrite Globals).
pose proof(YbD _ _ _ _ Depth)as Domain.
pose proof(QQw.reached_byte_order _ _ _ _ Depth)as Byte.
assert(Fr:table_heap_frame after depth hp0 hp0).
{ constructor;try assumption;try now rewrite Globals.
- exact(conj(N.le_refl _)Hi).
- intros;now rewrite Mem. }
pose proof(YiNy after depth hp0 hp0 bs pl rows n bo arr tx log buf cell directory floor
msg fence first(YcS area tx)owns Cover Ma Wa Tight Fr(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Globals)
(f_equal(fun g=>FLOOKUP g(Yag false))Globals))as Kept.
destruct(YiOZ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(YcS area tx)depth dispatch DispatchFrame Kept)as(WarmE&Bound).
assert(Ready:YfZ dispatch msg bs).
{ change(YfZ(Yl dispatch)msg bs);rewrite DispatchFrame;change(YfZ depth msg bs).
unfold YfZ,Yj in Recipient|-*;now rewrite Mem. }
assert(WarmHandle:Ydf dispatch child msg).
{ change(Ydf(Yl dispatch)child msg);rewrite DispatchFrame;change(Ydf depth child msg).
unfold Ydf,Yj in Handle|-*;now rewrite Globals,Mem. }
assert(De:FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yl dispatch))(strlit "ev")=Some(ValWord child));now rewrite DispatchFrame).
assert(Dl:Yj dispatch child 112=Word msg)by(change(Yj(Yl dispatch)child 112=Word msg);now rewrite DispatchFrame).
assert(Slot:Yan dispatch msg 152 first).
{ change(Yan(Yl dispatch)msg 152 first);rewrite DispatchFrame.
change(Yan depth msg 152 first).
destruct(FirstChild First)as[Dm F'];split;[now rewrite Domain|unfold Yj in F'|-*;now rewrite Mem]. }
destruct(YiOn area input ctxt s0 k out sys dispatch ended v child msg lower bs pl rows n bo arr tx log buf cell directory floor fence first owns
D Out(Yn _ _ _ _ _ _ After Dispatch)Site AtDispatch ltac:(rewrite Run;exact Cut)
(proj1 Layout)De Dl Ready WarmHandle SlotOrder Order ltac:(lia)Front CellFit BufFit KeyEarly ltac:(lia)Cover WarmE Bound Slot U P Eval DispatchTime)as(Keep&h&endParts&endRecords&endZones&Dir&_&_&_&_&_&Reads).
split;[exact Keep|intros d A].
pose proof(proj1(proj2 Dir))as Account;rewrite A in Account;injection Account as<-.
exists h,endParts,endRecords,endZones;auto.
Qed.
Theorem YiP5 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Yay x ->FLOOKUP(globals x)(strlit "ts")=Some(ValWord transaction) ->reached preparation x YaY depth ->Yy depth=Yy x ->reached YaY depth YaI dispatch ->Yl dispatch=Yl depth ->evaluate(YaI,dispatch)=(Some(panSem.Return v),ended) ->YJ0 dispatch ended transaction.
Proof.
intros D start Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval.
exact(proj1(YiP4 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x transaction depth dispatch ended v
_(YiP2 sys bo arr pl rows n bs cell S)D Out Site U P Cut Run S CellFit X Tx Depth DepthData DepthDispatch DispatchFrame Eval)).
Qed.
End QcTZ.
Module QcTa.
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
Import QaA QbT QB1 Qar QY QT Qky QU Qca QcQ Q8M Q5C Qan QZ QaH QaK Qa6 QmA Qe2 Qmi Qai QazK Qaf QbnR QJ Qe9 Qaa QN QG Qae Qbo QVO.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Theorem YiP6 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv x post child m te0 transaction lg buffer edge top:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Yay x ->opened_child_layout x child ->Yj x child 112=Word m ->Yg1 x m te0 ->YfZ x m bs ->Ydf x child m ->YcW x bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)m edge top ->Yak bs transaction ->w2n YG<=w2n bs ->evaluate(preparation,x)=(None,post) ->Ya x(strlit "msg")m/\Yby post m.
Proof.
intros D start Out Site U P Cut Run S CellFit Hit Lay MsgSlot Empty Inputs Handle Group Order Floor Prep.
destruct(Yedw input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(process&mid&frame&msg&te&wrapper&tx&log&buf&address&fence&first&ak&hpP&Wr&Pr&Body&Time&Msg&Env&Active&W&Fields&S152&S160&E1&E2&Hp&L1&L2&L3).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site(Yn _ _ _ _ _ _ Wr Pr)))as Root.
assert(U1:YD QG.entry_call start(lower+1))by(intros p x0 f args b ls sh Pairs At Call Ent Enough;exact(U p x0 f args b ls sh Pairs At Call Ent ltac:(lia))).
assert(P1:YC QG.entry_call start(lower+1))by(intros tag x0 sp fp A B;exact(P tag x0 sp fp A ltac:(lia))).
destruct(Yec1 input ctxt s0 k lower process mid frame msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)address
D U1 P1 Root Msg Env Active Fields Body Time)as(after&last&Visit&RunTail&_& (rec&Cur&Rs&Rd) & (_&Name) &Layout&_&Link&_&_&hp&Post&Fr&_&_).
pose proof(YCg process after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp W Fr)as ActiveAfter.
destruct Fr as[Hb Ha _ _ _ _ Dom _ Keep].
assert(Eh:hp=hpP)by(unfold Yo in*;rewrite Hp in Hb;injection Hb as E0;exact(eq_sym E0));subst hp.
assert(Slot:forall off t,off+8<=176 ->Yan process msg off t ->Yan after msg off t).
{ intros off t Lo0(Dm&Cm);split;[rewrite Dom;exact Dm|unfold Yj in*;rewrite Keep;[exact Cm|]].
rewrite Yq by(pose proof(w2n_lt hpP);lia);lia. }
assert(Root0:forall t,w2n t+88<=w2n hpP ->Yd7 process t ->Yd7 after t).
{ intros t Fit0 E0;unfold Yd7,Yj in*;rewrite Keep;[exact E0|].
rewrite Yq by(pose proof(w2n_lt hpP);lia);lia. }
pose proof(Yn _ _ _ _ _ _ Out Site)as Sys.
pose proof(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Sys)as C.
assert(x=after).
{ apply(YNi sys x after C).
- exact(Yn _ _ _ _ _ _ Hit(Yqy x)).
- exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Wr(Yn _ _ _ _ _ _ Pr Visit))(Yqy after)). }
subst x.
pose proof(proj1(proj2 Lay))as E;rewrite(proj1(proj2 Layout))in E;injection E as<-.
rewrite Link in MsgSlot;injection MsgSlot as<-.
split;[exact Name|].
pose proof(proj2(Slot 152 first ltac:(lia)S152))as Wa.
pose proof(proj2(Slot 160 ak ltac:(lia)S160))as Wz.
destruct(Yeeg after bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)msg edge top first Group Wa(Root0 first ltac:(lia)E1))as(h1&a&H1&Ta&A&Small).
destruct(Yeeh after bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)msg edge top ak Group Wz(Root0 ak ltac:(lia)E2))as(h2&z&H2&Tz&Z).
assert(T:lower<=clock(snd(evaluate(body,sys))))by(rewrite Run;exact Cut).
destruct(Yeei 152(or_introl eq_refl)input ctxt s0 k sys after post lower frame msg te0 bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)edge top h1 a D Sys Hit U P T Lay Link Empty Inputs Group Order Floor Handle Ta ltac:(rewrite A;exact Wa)H1(fun _=>Small)Prep)as(_&_&_&_&_&_&_&KeepA&_).
destruct(Yeei 160(or_intror eq_refl)input ctxt s0 k sys after post lower frame msg te0 bs pl rows n bo arr transaction lg(BuilderKeyBuffer buffer)edge top h2 z D Sys Hit U P T Lay Link Empty Inputs Group Order Floor Handle Tz ltac:(rewrite Z;exact Wz)H2 ltac:(intros F;discriminate F)Prep)as(_&_&_&_&_&_&_&KeepZ&_).
change(w2n msg+176<=w2n(theWord(Yj post msg 152)) /\w2n(theWord(Yj post msg 152))+88<=w2n(theWord(Yj post msg 160))).
rewrite KeepA,KeepZ,A,Z;exact(conj L1 L2).
Qed.
End QcTa.
Module QcTb.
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
Import QaB QbY Q6H Qb0Q QbD Qaj Qb5P Qiz QbG QQ Qab Qbl QZ6 Qbm Qam Qbf QZ1 QaA Qc5q QbT QB1 Qar QY QT Qag Qky Qca QNa Q5C Qan QaF Qb4y QcTT QbnQ QaK Qa6 Qe2 Qmi Qai Qga Q5j Qeg Qaf QbnR QJ QaV Qah QcTV Qb4 Qe9 Qaa QN Qb52 QG QVO Qac Qdj QZ Qg2 QcTW QcTY QcTZ QfO Qb5O QbP Qad Qae QcTa QmA QU Qls Qmm.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:= (Yi guestFn_process_unchecked_system_transaction).
Local Example child_tail_ts:keeps_key(strlit "ts")YeZA Yay=true.
Proof. vm_compute;reflexivity. Qed.
Local Example catalog_start_keys:Yevw(strlit "bal_accounts")=true/\ Yevw(Yag false)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YiP7 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after launch launched head child tx log dir area:Yih sys(YcS area) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys Yay after ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->reached Yay after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->YF launch child ->YjR launch child ->FLOOKUP(globals launch)(strlit "ts")=Some(ValWord tx) ->reached Yce launch driver head ->
(forall hp,Yo launch hp ->w2n hp<=scratchStart) ->FLOOKUP(globals head)(strlit "bal_accounts")=Some(ValWord dir) ->YdK head dir(YcS area tx) /\
(forall m,Ya after(strlit "msg")m ->Yby head m).
Proof.
intros SeedArea D start Out To U P Cut Run Prior Cell Tail J At Call Active Quiet T Head Cap Account.
pose proof(Yn _ _ _ _ _ _ Out To)as Sys.
assert(M:code start=Yh)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ M _ _ Sys)as C.
pose proof(YP _ _ C _ _ Tail)as A.
destruct(YiOv input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv
D Out To U P Cut Run Prior Cell)as(process&other&last&frame&msg&te&tx0&log0&buf&address&fence&first&En&Child&Ret&Layout&Link&Empty&Tables&Inputs&Handle&Fields&OldFloor&Order).
assert(other=after).
{ apply(YNi sys other after C).
- exact(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ En Child)(Yqy other)).
- exact(Yn _ _ _ _ _ _ Tail(Yqy after)). }
subst other.
destruct(proj2(proj2 Layout))as(rec&Cur&Gap).
destruct(Yedx after last _ rec A Cur Ret)as[(r&failed&Fail)|(post&u&z&Prep&Launch&Body&Words&Gl&Dom&Byte)].
{ destruct(YhXR after head A(Yn _ _ _ _ _ _ At Head))as(q&Hit).
destruct(Yh0z after q A Hit)as(mid&Normal).
rewrite Normal in Fail;discriminate Fail. }
pose proof(Yn _ _ _ _ _ _ Tail At)as Site.
pose proof(Yh0x sys u launch C(Yn _ _ _ _ _ _ Tail Launch)Site)as Same;subst u.
rewrite Call in Body;injection Body as FrameEq _;subst frame.
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(proj1(forallb_forall _ _)miss_layout_keys(strlit "ts")ltac:(cbn;tauto))as Keys.
apply andb_true_iff in Keys as[Closed _].
rewrite(proj2(Yal _ _ Closed _ _ _ _ A child_tail_ts At)),Ts in T;injection T as ->.
pose proof Fields as(_&_&_&J0&_).
rewrite(proj1(YSf start out after sys _ _ M Out(Yn _ _ _ _ _ _ To Tail)To)),J in J0.
injection J0 as<-.
assert(Time:lower<=clock launch).
{ pose proof(YaO _ _ _ _ Site)as B;rewrite Run,Call in B;cbn[snd]in B.
pose proof(evaluate_clock _ _ _ _ Call);lia. }
assert(U1:YD QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S B E L;exact(U p x f args b ls sh C0 S B E ltac:(lia))).
assert(P1:YC QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(P tag x sp fp S ltac:(lia))).
assert(Map:mapped start)by exact(conj M(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys Tail)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ma.
pose proof(Yn _ _ _ _ _ _ Sys Site)as Entry.
pose proof(path_mapped _ _ _ _ Map Entry)as Ms.
destruct(YWD input ctxt s0 k lower launch child D U1 P1 Entry Time Active)as(r&Fr&Cr&Floor&Bound).
pose proof(YMT after post A Prep(strlit "cur_cont")(or_intror eq_refl))as K.
rewrite Gl,K,Cur in Cr;injection Cr as<-.
assert(Lim:forall d,FLOOKUP(globals post)(strlit "bal_accounts")=Some(ValWord d) ->YdK post d(YcS area tx)).
{ refine(YiOz after post child msg te(YcS area tx)Ma Layout Link Empty Prep _ _).
- intros d Name;exact(YiP1 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx d(YcS area)SeedArea
D Out To U P Cut Run Prior Cell Tail Ts Name).
- intros depth dispatch ended v Depth Data Hit SameFrame Eval.
exact(proj2(YiP4 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tx depth dispatch ended v area SeedArea
D Out To U P Cut Run Prior Cell Tail Ts Depth Data Hit SameFrame Eval)). }
assert(Ready:forall d,FLOOKUP(globals launch)(strlit "bal_accounts")=Some(ValWord d) ->YdK launch d(YcS area tx)).
{ intros d Name;rewrite Gl in Name.
refine(YiOy post launch d _(YQ _ _ _ _ Prep Ma)Dom Byte
ltac:(now rewrite Gl)ltac:(now rewrite Gl)ltac:(now rewrite Gl)_(Lim d Name)).
intros hp H a L;assert(Hi:w2n hp<=scratchStart)by(apply Cap;unfold Yo;now rewrite Gl).
apply Words;intro E;subst a;rewrite Yq in L by(pose proof(w2n_lt child);lia);lia. }
destruct(Yeek _ _ _ Call)as(next&Start&Rest).
assert(Step:reached Yce launch YuM next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Start]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaD drive(panLang.Return(Var Local(strlit "child")))next launched _ eq_refl Rest)as(back&Drive&ReturnLast).
destruct(Yc5 next back None _ _ Drive)as(q&ds&rt&retvalue&drvlast&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yh(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mn)Fd Look)as ->.
set(actual:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Yce launch driver actual)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(EmptyL:Ybh launch)by exact(Yez input ctxt s0 k _ _ launch(strlit "evm_empty")D Entry ltac:(cbn;auto)).
assert(Cells:YdT child)by(apply YkQ;rewrite<-(proj2 Ms);apply(Ycg launch child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
assert(Eq:head=actual).
{ exact(YXh sys head actual C(Yn _ _ _ _ _ _ Site Head)(Yn _ _ _ _ _ _ Site Rhead)). }
subst head.
assert(CurL:FLOOKUP(globals launch)(strlit "cur_cont")=Some(ValWord rec))by now rewrite Gl,K,Cur.
destruct(Yeej launch next child rec Ms Active CurL Floor Bound Cells EmptyL(or_introl Quiet)Start)as(Low&Heap&_&Domain&OrderB).
pose proof(Yevy launch next child rec _ Ms Active CurL Floor Bound Cells EmptyL Quiet(proj1 catalog_start_keys)Start)as Ac.
pose proof(Yevy launch next child rec _ Ms Active CurL Floor Bound Cells EmptyL Quiet(proj2 catalog_start_keys)Start)as Ix.
change(FLOOKUP(globals next)(strlit "bal_accounts")=Some(ValWord dir))in Account;rewrite Ac in Account.
split.
{ refine(YiOy launch actual dir _ Ms Domain OrderB Heap Ac Ix _(Ready dir Account)).
intros hp H a L;apply Low;specialize(Cap hp H);lia. }
intros m LocalMsg.
destruct(YiP6 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after post child msg te _ _ buf fence first
D Out To U P Cut Run Prior Cell Tail Layout Link Empty Inputs Handle Tables Order OldFloor Prep)as(Name&Warm).
unfold Ya in Name,LocalMsg;rewrite Name in LocalMsg;injection LocalMsg as<-.
destruct Tables as(hp&os&fs&warms&_&_&Hi&_&_&_&Fit&Top&_).
change(w2n Yz)with scratchStart in Hi.
refine(Yrv post actual msg ltac:(pose proof(w2n_lt hp);lia)_ Warm).
intros a[_ End];change(memory next a=memory post a).
rewrite Low by lia;apply Words;intro E;subst a.
rewrite Yq in End by(pose proof(w2n_lt child);lia);lia.
Qed.
End QcTb.
Module QcTc.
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
Import QaA QlS QhH QT QZ QbD QaF Qaj Qiz QbG QYU QQ QaK QAI Qab Qai QbnP Qeg Q5P QJ Qac QcSp Qc0 QbnD Qb4 Qaa QN QG Qgx Qae QcF.
Import Base Classical.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import QlS QhH Qp6 Q8N QY QbV QaF QaD QaK Qa6 Qcg Qai Qeg QJ Qac Qfm Qid QcT9 Qct QN Qb52 Qaq Qas QG QcF Qam Qbm QQ QgP Qb4 Qfc QcT6 QcTA QbT QwC QcTM Qmm QJ0 Qbpj Qb4c Qb4y Qb4e QaH QcTC QtD Qar Qc0 Qaz QaA QcTR QbP QbY Qb0Q QbD Qiz QbG Qbl Qb5O Qbo QcTb QTL QcTS.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yh.
Import ListNotations.
Local Opaque evaluate Yh guestAst.
 
Lemma YiP8 input ctxt s0 k lower s y head child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yce s ->lower<=clock s ->YF s child ->YjR s child ->evaluate(start_call,s)=(None,y) ->Yl head=Yl y ->forall a,w2n a+8<=scratchStart ->memory head a=memory s a.
Proof.
intros D start Prior Saved Site Time Active Quiet StartRun Head.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YWD input ctxt s0 k lower s child D Prior Saved Site Time Active)as(rec&Fr&Cur&Floor&Bound).
assert(Empty:Ybh s)by exact(Yez input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:YdT child)by(apply YkQ;rewrite<-(proj2 Ms);apply(Ycg s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
destruct(Yeej s y child rec Ms Active Cur Floor Bound Cells Empty(or_introl Quiet)StartRun)as(Low&Heap&Tables&Domain&Byte).
intros a L;change(memory(Yl head)a=memory s a);rewrite Head;exact(Low a L).
Qed.
 
Theorem YiP9 input ctxt s0 k lower s y head child bs pl rows n bo arr tx log buf cell dir floor msg fence first area owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Yce s ->lower<=clock s ->YF s child ->YjR s child ->evaluate(start_call,s)=(None,y) ->Yl head=Yl y ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->Yn6 s bs pl rows n bo arr tx log buf cell dir floor area ->YaT head bs tx msg fence first owns/\
Yn6 head bs pl rows n bo arr tx log buf cell dir floor area/\
forall a,w2n a+8<=scratchStart ->memory head a=memory s a.
Proof.
intros D start Prior Saved Site Time Active Quiet StartRun Head Cover Own Scan.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YWD input ctxt s0 k lower s child D Prior Saved Site Time Active)as(rec&Fr&Cur&Floor&Bound).
assert(Empty:Ybh s)by exact(Yez input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:YdT child)by(apply YkQ;rewrite<-(proj2 Ms);apply(Ycg s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
destruct(Yeej s y child rec Ms Active Cur Floor Bound Cells Empty(or_introl Quiet)StartRun)as(Low&Heap&Tables&Domain&Byte).
pose proof(Yevy s y child rec _ Ms Active Cur Floor Bound Cells Empty Quiet ltac:(vm_compute;reflexivity)StartRun:FLOOKUP(globals y)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))as Ac.
pose proof(Yevy s y child rec _ Ms Active Cur Floor Bound Cells Empty Quiet ltac:(vm_compute;reflexivity)StartRun:FLOOKUP(globals y)(Yag false)=FLOOKUP(globals s)(Yag false))as Ix.
assert(BsKey:FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))by exact(Yevy s y child rec _ Ms Active Cur Floor Bound Cells Empty Quiet ltac:(vm_compute;reflexivity)StartRun).
assert(TsKey:FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by exact(Yevy s y child rec _ Ms Active Cur Floor Bound Cells Empty Quiet ltac:(vm_compute;reflexivity)StartRun).
pose proof Own as(hp&old&fresh&warm&Hp&Al&Hi&_).
assert(Fy:table_heap_frame s y hp hp).
{ constructor;try assumption;try lia.
- unfold Yo in*;now rewrite Heap.
- intros a L;apply Low;change(w2n hp<=scratchStart)in Hi;lia. }
destruct(YiNy s y hp hp bs pl rows n bo arr tx log buf cell dir floor msg fence first
area owns Cover Ms Own Scan Fy Ac Ix)as(Gy&Cy).
split;[change(YaT(Yl head)bs tx msg fence first owns);rewrite Head;exact Gy|].
split;[exact(YXk y head bs pl rows n bo arr tx log buf cell dir floor area Head Cy)|].
intros a L;change(memory(Yl head)a=memory s a);rewrite Head;exact(Low a L).
Qed.
End QcTc.
Module QcTd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QiF QFp Qmd Qi3 Qax QfE Qcn QaS QIj Qbr QbX.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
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
Import extra.
Import words alignment.
Import QH3 QIF QIQ QIC QJI QKg QI5 QJT QCQ QJV QKh QJW QKr Qm2 QKz QuQ QJU QKf QKn Qmv QJG QJF QKe QiW Qjq Qik QbH Qkl Qcw QIB QeM QnP Qiy Qdk Qf4 QaC QlR QhW Qj9 Qnf QiP Qnw Qh1 QnI QlV Qlb Qlf Qd1 QbR Qir QeD Qhm Qm7 Qk8 QoE Qng QaL QfT Qdf QnN QaG QpO Qqg Qa0 QdP QcX Qn8 Qmb Qji Qfv Qpd Qo7 Qok Qp0 QpZ QqH Qp1 Qqc Qp4 QjP Qqr Qpk Qmx Qfz Qp8 Qpo Qjy QnL QoC Qp9 Qo2 Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qkc Qj1 QmV Qld Qll QpR Qy4 Qpw QjL Qxe Qx6 QfR Qba QyB QxU Qy6 QzU QAE QIJ QIO Qx5 QIV QkU QIP QJn QKo Qj0 QiT QJY QKx Qkf Qb4 QdM QcP QgE Qfe Qc5 QcH QlW Qa8 Qfn Qhi Qnh QoL QoV QiY Qdd QmS QkR Qfs QqM QpN QAH Qp3 QpV QqW QiH QvS Quk Qvt Qew Qe8 QuT QrL QKV QKP QJ8 QAz QAg QKs QKy QoJ QJo QIR Qqj QKt Qq6 QjC QfK Qyv Qua QpB QKW QpI.
Import Parameters SourceSemantics.
Import option.
Import QJZ Qun QJf Qci QIt QIb QHC QGP QAA QHY QtQ QoM Qbf QFM QBV QBw QIa QcD Qyo QJX Qgu QnG QyL QmB QCr QGL QJD QJ3 Qwx QxA Qxk QFi QI3 QeB QdK Qq6 Qa7 QjC QpI QKX Qjg Qg1 Qlj QgM QlG QmD QmE Qjf QfU QcQ Qdi QdO Qjm Qgj QiU QhS QfF QmC Qip Ql6 QmK QeW Qg8 QkH Ql1 QmM QmN Qma Qfp Qgh QdB Qef Qnt Qeo Qk0 QgZ QjQ Qmc Qnb Qlu QjY Qlm Qjl Qiv Qol Qqh QnH QmF Qws QlD QvQ Qlh Qsb QfS QA3 Quo QDH QDY QDZ QD8 QDy QDz QK4 QrB Qxg QcO Qyl QxM Qxj QuX QGj QLd.
Import QKQ Qqp Qow QqO QlJ QKA LinRel QEp QBB QD2 QE7 LinDom.
Import QEZ QGJ QKu QLl QBu QxV QIv QoJ.
Import ZArith.
Import QxP QgC Qv4 QFq QFr QCA QGk QG9 QHK Qnq QvF QDM.
Import QdT QqK QwQ QBd QJJ QIK RmdEffect ShaEffect.
Import QLm.
Import QLe QJQ QpI QrB Qxg QcO QuQ QCl QFG QFk QpH QJH QKG Qqs QCH Qvh QFJ Qsv QtE QFx QFK QKi QIc QJ5 QFD QKH QJ4 QKI QGb QK8 QIU QvT QHI QK7 QzN QKO QKk QLn QtW QAf QLh QLp QJ0 QLw QE5 QLA QvR QLq.
Import Qun QiF Qoj Qkb QcA SiteTracker Qd0 Qkw.
Import Qdi Qph Qs1 Qmk Qnl QdO Qae QaH QlC QeP Qeo Qef QY QdR QqF Qa2 Qax Qbt Qdu.
Import Classical.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
 
Import QES QmI.
Import QN QQ SiteTracker QJ Qao QU QaI QtH QgU QA1 QaD Qad Qaw QeA Qbb QaZ Qi6 QdI QbB Qbe Qah QEY Qi5 Qjq Qj0 Qeq QtW Qd0 QcA QzJ QZ QlJ.
Import alignment.
Import Qd6 Qcd QpB QfH QaP QeA Qan Qsq QeU Qih QnV Qmg Qay Qak QhK Qbb Qbe QES QLr Qbd QBQ.
Import QCy QGZ QGc QAS Qn6 Qb5 Qby QaA Qap QlP Qax Qbr QIS QzE QN FirstDirectRows QgH QaW QaQ Qar Qa6 Qbv QaD.
Open Scope N_scope.
Import QJ1 QB4 QFY QKJ QFs QBQ Qay QhF QuY QtF Qbb QzJ Quw.
Import QCy Qn6 FirstDirectRows QvR Qci QmI QZ Qar QgH.
Import QNB QJa QNf QkZ QEX Qjq QzE SiteTracker QaC QHZ Qds QKw QKm QKU QiN Qab QI4 Qxm Qt6.
Import Qac Qd6 Qas QaA QbF Qcm Qbs Qbh QaR Qb9 Qcp QMj QJS Qbm QfS QaI Qi5 QFw QHl QEg QgU QeH Qa7 Qag QBf QMO Qw5 QQ QaB QDo QNa QAu QHH QyJ QnQ Qaq QNo QGS.
Import QaW Qa9 QaH QeQ QjS QtH QGl QBg QsD QKR Qkt QaP QLu QFF QIf Qp2 QpA Ql5 Qo0 QOY QMU QOo Qbq QOR QO8 QLX QNH QJ7 QPd QIX QzO QIm QDL QCX QPg QNV QPr QPx QH7 QOJ Qme QNb QQW QOK QPs QIu Qvl QOu QEY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI QcA Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt Qd0 QbX QsA.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Ql3 Qb0H QHa QazP QdN Qbe Qe0 Qbu QaU QQ QbX QkZ QaD Qbo Qad Q5B Qaf ProtectedGlobal Qsq.
Import Qb97 Qb98 Qb0L Qb96 Qb0K Qb93 Qb94 Qb0I Qb95 QQk QcR Qfb QazR QazQ QO9 QxL Qb0J QaxL Qb9A Qb9C Qb9B Qb0M Qb99 QOP QanC QaB Qhv Qag Qnq Qb9D Qlx Q2A QawQ.
Local Opaque Yh guestAst evaluate.
Local Opaque arithmetic_reader arithmetic_read_only YeN YnD.
 
 
 
Section RecordRead3.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Let P3:=fun x:state 64 F=>YrV x bs pl rows n bo arr tx floor log kbuf address builder msg fence first/\Yedq x bs tx msg.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YJ<=w2n tx.
 
End RecordRead3.
End QcTd.
Module QcTe.
Import panProps.
Import Qdm QY QaM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import Qp3 QaRX Qahb QqW QpV Qrh Qjg Qcz Qii Qan Qac QeE Qa4 Qa6 Qaz Qag QU QG QQ QN QT Qaf QJ Qaa.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst YcbN.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Import SourceSemantics.
Import QaNU QiH QpN Qbw Qai QbE QGu Qaj Qav.
Lemma YiPA {F}(start owner:state 64 F)cell:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start body owner ->Ya owner(strlit "target")cell ->aligned 3 cell.
Proof.
intros M Base Owned Target.
destruct(YcRU start owner cell(proj1 M)Owned Target)as(name&Member&Bind).
destruct(YcbO start owner(proj1 M)Owned)as(entry&final&ret&last&At&Run&Frame&OwnerPath&Code&Prefix).
destruct(YdaK start entry final name ret Member M Base At Run)as(ptr&nib&Name&Nib&Al&Nlo&Sp).
assert(Key:keeps_key name YEi YC1=true).
{ destruct sys_heap_checks as(_&_&_&_&Keys);exact((proj1(forallb_forall _ _))Keys name Member). }
assert(OwnerKey:FLOOKUP(globals last)name=FLOOKUP(globals owner)name).
{ pose proof((proj1(forallb_forall _ _))verify_system_target_allocations name Member)as Check.
unfold Y2w in Check;repeat rewrite Bool.andb_true_iff in Check.
destruct Check as((((((_&_) &Closed) &_) &_) &_) &_).
symmetry;exact(proj2(Yal _ _ Closed _ _ _ _ Code Key OwnerPath)). }
assert(GlobalEq:globals last=globals final)by exact(f_equal(@globals 64 F)Frame).
rewrite<-GlobalEq,OwnerKey,Bind in Name;injection Name as<-.
exact Al.
Qed.
Import QcTd QxL.
End QcTe.
Module QBa.
Import Ql7.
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
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Import QaA Qbo8 Qbd Qxz QeE Qar QY QT QU Qbnw QbF Qan QZ QfG Qb37 QboE QboG Qbnq Qd6 QLz Qarr QMV Qai Qbs QJ Qac Qb9 QBn QeJ QjH Qaa QHb QWM QaI QaR QN Qaq Qas QG Qvx Qkm Qae Qa3 Qbq Qcj.
Open Scope N_scope.
Local Abbreviation index_body:= (Yi guestFn_idx_start_storage).
Local Opaque evaluate Yh guestAst.
 
Definition YiPB {F}(s:state 64 F)bs(tx:word 64)(X:word 64->N->Prop) :=forall h r,Ybd s h r ->Yj s bs 72=panSem.Word(Yx r) ->forall b len,YZ r b len ->w2n b<w2n tx ->X b len.
Definition mark_step {F}(s t:state 64 F)bs tx:=forall X,YiPB s bs tx X ->YiPB t bs tx X.
Lemma YLZ {F}(s t:state 64 F)bs tx:Yl t=Yl s ->mark_step s t bs tx.
Proof.
intros E X Prev hp r(Base&Width&Wide&Live)Slot b len Seg Early.
assert(Mem:memory t=memory s)by exact(f_equal(@memory 64 _)E).
refine(Prev hp r(conj Base(conj Width(conj Wide _)))_ b len Seg Early).
- refine(YlA t s hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl(eq_sym(f_equal(@memaddrs 64 _)E)) (eq_sym(f_equal(@be 64 _)E))_).
intros;now rewrite Mem.
- unfold Yj in*;now rewrite Mem in Slot.
Qed.
Lemma YiPC {F}(s:state 64 F)(hp:word 64)top r q b k:Ybd s top q ->Yx q=Yx r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->YZ q b k ->YZ r b k \/w2n hp<=w2n b.
Proof.
intros(_&_&_&Live)Addr[->|Low]Seg;[left;exact Seg|].
destruct Live as(Min&Ak&An&Ao&End&Shape).
destruct Shape as(pos&next&live&slots& ((F0&N0&O0) &K0&K1&_) &_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.
Lemma YiPD {F}(s t:state 64 F)bs tx h top r q:Ybd s h r ->Yj s bs 72=panSem.Word(Yx r) ->Ybd t top q ->Yj t bs 72=panSem.Word(Yx q) ->w2n tx<=w2n h ->Yx q=Yx r ->
(q=r \/w2n h<=w2n(array_keys(table_arrays_at q))) ->mark_step s t bs tx.
Proof.
intros R A Q B Low Eq Loc X Prior hp u Ru Slot p len Seg Early.
rewrite B in Slot;injection Slot as Same.
assert(q=u)by exact(Ya8 t top hp q u Q Ru Same).
subst u;destruct(YiPC t h hp r q p len Ru Eq Loc Seg)as[Old|New];[exact(Prior h r R A p len Old Early)|lia].
Qed.
Theorem YiPE input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret(wanted:word 64->Prop)X(scope:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_process_unchecked_system_transaction)sys ->reached(Yi guestFn_process_unchecked_system_transaction)sys index_body en ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YdP en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X en dir packet) ->Ydn en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->YbA en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) ->
(forall a,wanted a ->exists b n,owns b n/\YB b n a) ->
(forall h,Yo en h ->w2n bo+72<=w2n h) ->
(forall addr,Ya en(strlit "addr")addr ->Ynq en tx addr) ->YVJ start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step en t bs tx.
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room ArgKey Sites Run Cut.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(YVg en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin&registry&R&ks&ns&ord&half&parts&records&zones&hp&r&ix&Name&Size& (Live&CProt) &H&Group&Priv&Dir&Db&AT&Bind&Ready&W&Str&Bound&Buffer&Apart&Ret&RowLow&PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr&slot&ws&item&A&S&Suffix&Alloc&CacheSites&WsLow&WC& (HeadEnd&CacheSeg) &Peer&InitialCache&PI).
pose proof(ArgKey addr A)as Key.
assert(SepBuf:forall b n,YFa bs r b n ->YV b n buf 64).
{ intros b0 size[(-> & ->)|Seg];[left;exact BsBuf|].
pose proof(proj1(Yeg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(ht&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&Gr&_).
assert(ht=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
destruct(Ybn en bs _ _ YaF Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &_).
assert(J:List.In q((os++fs)++ws0))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yj en bs 72=Word(Yx q))in Field.
assert(q=r)by(apply(Ya8 en hp hp q r(proj1(proj1 Gr q J))(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence);subst q.
assert(Scratch:owns buf 64)by(left;left;left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
pose proof(proj2(proj1 Gr r J)buf 64 b0 size Scratch Seg)as Apart0;unfold YV in*;lia. }
pose proof(Yeg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(proj1 Ts)as(ht&os&fs&ws0&Ptr&Pal&Lim&BL&TL&MF&Fst&Limit&_).
assert(ht=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
specialize(Room hp H).
set(Tables:=fun u:state 64 HostMemory.HostMemory=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
assert(Getter:forall g z v,reached index_body en(YRV true)g ->Ya g(strlit "addr")addr ->Tables g ->YbA g msg ->Ynq g tx addr ->evaluate(YRV true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg(outer&SlotField&Indexed)Get Time.
exact(proj1(proj1(Yh1f input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(Yn _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg SlotField Indexed Owned(fun u h Site=>Suffix u h(Yn _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en(YhH true)pre ->Tables pre ->Yo pre h ->exists Z,(forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n h) /\(forall b n,Z b n ->YV b n buf 64) /\YEb pre h buf Z/\Y7 pre bs tx msg fence first owns/\Yjy pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Alloc pre h Site Tb Ph)as(Z&B&Diff0&NewLive&C&Rest);exists Z;exact(conj B(conj Diff0(conj NewLive(conj(proj1 Tb)C)))). }
destruct(Yh23 input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first bo hp r addr slot ret
D Sys At U Pair Ret RowLow Room ltac:(lia)H Pal Lim Front Key A KB ltac:(pose proof(w2n_lt hp);lia)SepBuf CacheSites
ltac:(lia)ltac:(lia)ltac:(lia)Al BsBuf BufTx Ts Sep S Getter FreshRow Run Cut)as(h&q&P&_&_&Eq&Loc&Final&_).
exact(YiPD en t bs tx hp h r q(YaQ en hp r Ready) (proj2 Bind)
(proj1(proj2(proj2(proj2(proj2(proj2 Final)))))) (proj2(proj1(proj2 Final)))ltac:(lia)Eq Loc).
Qed.
Lemma YE5 {F}(s u t:state 64 F)bs tx:mark_step s u bs tx ->mark_step u t bs tx ->mark_step s t bs tx.
Proof. intros A B X H;exact(B X(A X H)). Qed.
Lemma YiPF {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yjy s bs tx msg owns X ->Yb9 X s t ->mark_step s t bs tx.
Proof.
intros((h&os&fs&ws&H&_&_&BT&TF&_&_&_&_&_&B&T&W&Group&_) &hp&parts&records&zones&old&fresh&index&_&_&Bl&_&_&Ready&_)Cover Keep.
specialize(Cover h os fs ws H B T W Group).
destruct(Yzr _ _ _ Bl YaF ltac:(apply in_or_app;right;now left))as(r&I& (_&Field) &_).
change(Yj s bs 72=panSem.Word(Yx r))in Field.
pose proof(Ready r(in_or_app _ _ _(or_introl I))(or_introl I))as R.
destruct(Yzr _ _ _ B YaF ltac:(apply in_or_app;right;now left))as(other&J& (_&Nm) &_).
change(Yj s bs 72=panSem.Word(Yx other))in Nm.
rewrite Field in Nm;injection Nm as Eq.
assert(Old:Yj t bs 72=panSem.Word(Yx r)).
{ rewrite<-Field;unfold Yj.
assert(InBs:YB bs 80(bs+n2w 72)%w)by(unfold YB;rewrite Yq by(pose proof(w2n_lt tx);lia);lia).
destruct(Cover(bs+n2w 72)%w(or_introl InBs))as(b&k&A&C);exact(Keep b k _ A C). }
intros Z Prev top q Q Fld b len Seg Early.
rewrite Old in Fld;injection Fld as Addr.
assert(q=r).
{ refine(YFX s t hp top r q(YaQ s hp r R)Q(eq_sym Addr)_).
intros a C.
assert(Cell:Yh8 bs tx msg((os++fs)++ws)a).
{ right;right;right;exists other,(Yx r),88;split.
- apply in_or_app;left;apply in_or_app;now left.
- exact(conj(or_introl(conj Eq eq_refl))C). }
destruct(Cover a Cell)as(p&l&A&D).
exact(Keep p l a A D). }
subst q;exact(Prev hp r(YaQ s hp r R)Field b len Seg Early).
Qed.
End QBa.
Module QDd.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbA Qbd QY QZ QMV Qa9 Qac Qb9 Qayc QaI QN QSh Qaq Qas Qkm QboF QaQ QaW Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition YiPG {F}(s t:state 64 F)bs:=forall spec,List.In spec block_rows ->forall z h br,YaB z h br ->Yj s bs(record_offset spec)=panSem.Word(Yx br) ->Yb9(YZ br)z s ->Yj t bs(record_offset spec)=panSem.Word(Yx br) /\
Yb9(YZ br)z t.
Lemma YiPH {F}(s:state 64 F)bs:YiPG s s bs.
Proof. intros spec I z h br R Name Keep;exact(conj Name Keep). Qed.
Lemma YiPI {F}(s u v:state 64 F)bs:Yl v=Yl u ->YiPG s u bs ->YiPG s v bs.
Proof.
intros Frame P spec I z h br R Name Keep.
change(Yj(Yl v)bs(record_offset spec)=panSem.Word(Yx br) /\
Yb9(YZ br)z(Yl v)).
rewrite Frame;exact(P spec I z h br R Name Keep).
Qed.
Lemma YiPJ {F}(s u v:state 64 F)bs:YiPG s u bs ->YiPG u v bs ->YiPG s v bs.
Proof.
intros A B spec I z h br R Name Keep.
destruct(A spec I z h br R Name Keep)as(Nm&K).
exact(B spec I z h br R Nm K).
Qed.
Lemma YiPK {F}(s t:state 64 F)bs tx hp os fs ws:List.Forall2(YaR s bs)(block_rows++[YaF])os ->List.Forall2(YaR s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybd s hp r) ->List.NoDup(map Yx((os++fs)++ws)) ->w2n bs+80<dimword 64 ->Yb9(scan_kept s bs tx(os++fs))s t ->YiPG s t bs.
Proof.
intros Bl Tl Rd ND Fit Keep spec J z h br R Name Old.
split.
- rewrite(YhTN s t _ bs 80(record_offset spec)Keep(or_introl(conj eq_refl eq_refl))ltac:(pose proof(Yh2D spec J);lia)Fit);exact Name.
- destruct(List.Forall2_app_inv_l _ _ Bl)as(prefix&tail&B&T& ->).
inversion T as[|spec0 mark sl ol Bound Nil];subst;inversion Nil;subst.
destruct(Yzr _ _ _ B spec J)as(q&I& (_&Stamp) &_).
rewrite Name in Stamp;injection Stamp as Addr.
assert(Incl:List.In q((prefix++[mark])++fs))by(apply in_or_app;left;apply in_or_app;now left).
assert(Head:YZ br(Yx br)88)by(left;auto).
pose proof(proj2(Yde z h br _ _ R Head))as Room.
pose proof(w2n_lt h)as Cap.
assert(W:forall i,i<=80 ->Yj s(Yx br)i=Yj z(Yx br)i).
{ intros i Low;unfold Yj;apply(Old _ _ _ Head).
unfold YB;rewrite Yq by lia;lia. }
assert(Same:br=q).
{ pose proof(YqV s hp q(Rd q Incl))as Read.
rewrite<-Addr in Read;unfold YBW,YN9 in Read.
rewrite !W in Read by lia.
exact(eq_trans(eq_sym(YqV z h br(YaQ z h br R)))Read). }
subst br;intros b k a Seg Cell;refine(eq_trans(Keep b k a _ Cell)(Old b k a Seg Cell)).
right;right;exists q;split;[exact Incl|split;[|split;[|exact Seg]]].
+destruct Bound as((_&M) &_);change(Yj s bs 72=panSem.Word(Yx mark))in M.
change(Yx q<>theWord(Yj s bs 72));rewrite M.
rewrite<-!List.app_assoc in ND;apply(YeYt prefix _ q mark ND I);now left.
+destruct(Yzr _ _ _ Tl(Build_record_table 40 52 56 8)ltac:(cbn;tauto))as(codeRow&Ic& (_&Code) &_).
change(Yj s tx 40=panSem.Word(Yx codeRow))in Code.
change(Yx q<>theWord(Yj s tx 40));rewrite Code.
rewrite<-List.app_assoc in ND.
apply(YeYt(prefix++[mark])_ q codeRow ND);[apply in_or_app;now left|apply in_or_app;now left].
Qed.
End QDd.
Module Q9x.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qbd QY QMV Qa9 QDd QAx QWM QN QSh Qas QboF QaQ Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YiPL {F}(mid s:state 64 F)bs tx sources:w2n bs+72<dimword 64 ->YqK mid s bs tx sources ->YiPG mid s bs.
Proof.
intros Fit(h&os&fs&Bl&_&Ready&_&Keep)spec J z h0 br R Name Old.
pose proof(eq_trans(YhTN mid s _ bs 72(record_offset spec)Keep(or_introl(conj eq_refl eq_refl))(Yh2D spec J)Fit)Name)as Slot.
split;[exact Slot|].
destruct(Yzr _ _ _ Bl spec J)as(cur&InB& (_&B) &_).
rewrite Slot in B;injection B as Addr.
pose proof(in_or_app os fs cur(or_introl InB))as I.
assert(Same:cur=br).
{ refine(YFX z s h0 h br cur(YaQ z h0 br R)
(Ready cur I)(eq_sym Addr)_).
intros a C;refine(eq_trans(Keep(Yx br)88 a _ C)
(Old _ _ a(or_introl(conj eq_refl eq_refl))C)).
right;right;exists cur;split;[exact I|left;auto]. }
subst cur;intros b k a Seg Cell.
exact(eq_trans(Keep b k a(or_intror(or_intror(ex_intro _ br(conj I Seg))))Cell)(Old b k a Seg Cell)).
Qed.
End Q9x.
Module Q9y.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import QbA Qbd QY QZ QMV Qa9 Qac Qb9 Qayc QaI QN QSh Qaq Qas Qkm QboF QaQ QaW Qcj QBa Q9x Qc3v Qby QWM.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Lemma YiPM {F}(s t:state 64 F)bs tx hp os fs ws:List.Forall2(YaR s bs)(block_rows++[YaF])os ->List.Forall2(YaR s tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybd s hp r) ->List.NoDup(map Yx((os++fs)++ws)) ->w2n bs+80<dimword 64 ->Yb9(scan_kept s bs tx(os++fs))s t ->
(forall r,List.In r os ->Yx r=Yaa(memory s)bs 72 ->YaB s hp r) ->
(forall r,List.In r os ->Yx r<>Yaa(memory s)tx 40 ->forall a,YB(Yx r)88 a ->memory t a=memory s a) ->mark_step s t bs tx.
Proof.
intros Bl Tl Rd ND Fit Keep Fresh Header X Old h row R Field b len Seg Early.
destruct(Yzr _ _ _ Bl YaF ltac:(apply in_or_app;right;now left))as(q&I& (_&Stamp) &_).
change(Yj s bs 72=panSem.Word(Yx q))in Stamp.
rewrite(YhTN s t _ bs 80 72 Keep(or_introl(conj eq_refl eq_refl))ltac:(lia)Fit),Stamp in Field.
injection Field as Addr.
assert(Q:YaB s hp q).
{ apply(Fresh q I);change(Yx q=theWord(Yj s bs 72));now rewrite Stamp. }
assert(row=q).
{ refine(YFX s t hp h q row(YaQ s hp q Q)R(eq_sym Addr) (Header q I _)).
destruct(Yzr _ _ _ Tl(Build_record_table 40 52 56 8)ltac:(cbn;tauto))as(codeRow&Ic& (_&Code) &_).
change(Yj s tx 40=panSem.Word(Yx codeRow))in Code.
change(Yx q<>theWord(Yj s tx 40));rewrite Code.
rewrite<-List.app_assoc in ND.
apply(YeYt os _ q codeRow ND I);apply in_or_app;now left. }
subst row;exact(Old hp q(YaQ s hp q Q)Stamp b len Seg Early).
Qed.
End Q9y.
Module QSi.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qae Qb7d Qas QbP Qcj Qb9 Qad.
Import QNc Qaq QzK.
Open Scope N_scope.
 
Definition YiPN(dir buf limit:word 64)(keep:word 64->N->Prop)b len:=w2n dir<=w2n b/\ w2n b+len<=w2n limit/\ YV b len buf 64/\
forall p k,keep p k ->YV b len p k.
Definition Yxp {F}(s:state 64 F)dir buf limit keep:=forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b len,YZ ix b len ->YiPN dir buf limit keep b len.
Lemma YiPO {F}(s t:state 64 F)dir buf limit keep:YrA s t ->Yxp s dir buf limit keep ->Yxp t dir buf limit keep.
Proof.
intros O W h r H N R;destruct(O h r H N R)as(h0&P&G&I);exact(W h0 r P G I).
Qed.
Lemma YiPP {F}(s:state 64 F)dir buf limit keep:Yxp s dir buf limit keep ->YMQ s dir limit.
Proof.
intros W h r H N R b len Seg;destruct(W h r H N R b len Seg)as(L&U&_);auto.
Qed.
Lemma YiPQ {F}(s:state 64 F)dir buf limit keep hp ix:FLOOKUP(globals s)(Yag true)=Some(ValWord(Yx ix)) ->YaB s hp ix ->(forall b len,YZ ix b len ->YiPN dir buf limit keep b len) ->Yxp s dir buf limit keep.
Proof.
intros Name Ready Span h q H Named Live;assert(ix=q).
{ apply(Ya8 s hp h ix q(YaQ s hp ix Ready)(YaQ s h q Live));rewrite Name in Named;now injection Named. }
subst q;exact Span.
Qed.
End QSi.
Module QcTf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA QgJ QpA QbP Qar Qjs QY QT Qag Qb73 QNT Qb79 QbF QZ QQ Qa6 QSi Qby Qb7j QBn QjH QaI Qaq Qas Qaz QzK Qaxl Qb76 Qb74 Qb75 Qb77 QaQ Qae Qa3 Qbq QaW.
Open Scope N_scope.
Local Abbreviation body:= (Yi guestFn_get_code).
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Theorem YiPR(reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X Y:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let key:=YE bs in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yak bs tx ->w2n key+52<=w2n arr+128 ->X key 52 ->(forall hp r,Yo s hp ->Ybd s hp r ->Yj s tx 40=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X s dir packet) ->Yxp s dir buf tx reserve ->w2n key+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n(Yaa(memory s)tx 40) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->
(forall hp top,Yo s hp ->Yo t top ->Yezt hp top X Y) ->YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE Y t dir packet) /\ YrA s t/\ Yxp t dir buf tx reserve/\ Yaa(memory t)tx 40=Yaa(memory s)tx 40.
Proof.
intros owns key M Sk Order Early Xkey Cover Initial Span KeyFloor DirBuf BufTx RowFloor Run Ext.
pose proof(Y9U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Initial)as Storage.
pose proof(Yeg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Storage)as Plain.
pose proof(Yezw s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y packet M Sk Order Early Xkey Cover Storage Run Ext)as Next.
destruct Initial as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Runtime as(h&os&fs&ws&Ptr&A&L&BT&TF&FM&MF&FP&_&Ts&_).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct Order as(Before&After);change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybn s tx _ _ spec T Member)as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row&Apart).
assert(Safe:forall p size,YZ q p size ->YV key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply QgJ.active_key_region)S)as Ap.
unfold YV in*;lia. }
destruct(Yezp s t hp tx key q rv M H A L Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot Row Safe Run)as(Top&KeptName&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Top as(top&Pt&Al&Grow).
assert(Addr:Yaa(memory s)tx 40=Yx q).
{ unfold Yaa;pose proof(proj2 Slot)as V;change(memory s(tx+n2w 40)%w=Word(Yx q))in V;now rewrite V. }
rewrite Addr in RowFloor.
assert(NamedT:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx item))).
{ rewrite(Yar _ _(proj1 storage_index_global_closed)(body,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Live:YaB t top item).
{ pose proof(Span hp item H Named Ready60)as Window.
destruct Ready60 as(Base0&Wi&Wide&Old).
refine(conj Base0(conj Wi(conj Wide _))).
apply(YfL s t hp top _ _ _(table_lanes item)_ Old(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C.
destruct(Yhi _ _ _ _ _ _ Old Base0 Wide b len Seg)as(Lo&Size&End).
destruct(Window b len Seg)as(Left&Right&_);apply(Keep b len a Lo Size End);[right;lia| |exact C].
intros c k Src;pose proof(Yt4 s hp q c k Row Src);left;lia. }
destruct Accounts as(_&Base&AC);destruct(YJ6 s hp dir _ _ AC)as(ks&ns&ord&half&AT).
split;cycle 1.
{ split;[exact(Yf0y s t hp top item H Named Ready60 NamedT Live)|].
split;[exact(YiPQ t dir buf tx reserve top item NamedT Live(Span hp item H Named Ready60))|].
unfold Yaa;rewrite(Keep tx 72(tx+n2w 40)%w);[reflexivity| |lia| |right;lia| |].
- destruct(proj1 G q InQ)as((Lq&_)&_);destruct Dir as(_&_&LD&_);lia.
- lia.
- intros c k S;exact(Apart tx 72 c k(or_intror(conj eq_refl eq_refl))S).
- unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
refine(Yf11 t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60(conj Live Guard)).
refine(Yps s t hp top dir parts parts records zones Dir M Dom Byte Pt(proj1 Grow)(or_introl eq_refl)KeptName _).
intros p len Piece a Cell;assert(Phys:Yezq s hp dir registry R ks ns ord half parts records zones p len)by(now right).
destruct(Yezr X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir p len Phys)as(Low&Width' &End).
apply(Keep p len a Low Width' End);[| |exact Cell].
- destruct Regions as(_&_&_&_&KeyPart);exact(Y4y X origin s hp dir registry R ks ns ord half parts records zones packet key 52 Group AT Dir Xkey KeyPart p len Phys).
- intros c k S;exact(Y4y X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir(Cover hp q H Row(proj2 Slot)c k S)(Sep q InQ c k S)p len Phys).
Qed.
End QcTf.
Module QcTg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbF Qcm QaP QMV QBa QeJ QZa QA6 Qb31 Qbh Qb1 Qb7K QaA QY Qb9 QaW Qa9 QZ QaQ QU Qa3 Qar QaI Qxz Qb7L Q7c QQ QG QN Qbs Qbq Qcj Qbd Qas Qaq QJ QaR Q1i Qae QbA QT Qac.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YiPS {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->
(forall h r,Yo t h ->YaB t h r ->Yj t bs 72=Word(Yx r) ->exists hp,Yo s hp/\YaB s hp r/\Yj s bs 72=Word(Yx r)) ->mark_step s t bs tx.
Proof.
intros(_&hp&parts&records&zones&old&fresh&index&H&_&Bl&_&_&Ready&_)Back X Prev h r R Name b len Seg Early.
destruct(Yzr _ _ _ Bl YaF ltac:(apply in_or_app;right;now left))as(q&I& (_&Stamp) &_).
change(Yj t bs 72=Word(Yx q))in Stamp.
pose proof(Ready q(in_or_app _ _ _(or_introl I))(or_introl I))as Q.
destruct(Back hp q H Q Stamp)as(h0&_&R0&Slot).
rewrite Name in Stamp;injection Stamp as Addr.
assert(r=q)by exact(Ya8 t h hp r q R(YaQ t hp q Q)Addr).
subst r;exact(Prev h0 q(YaQ s h0 q R0)Slot b len Seg Early).
Qed.
Theorem YiPT {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YBQ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(p,s)=(None,t) ->mark_step s t bs tx.
Proof.
intros owns Piece M K Low Hi Plain Run X Cov h r Rt Bd.
destruct(Yf0J s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final&Fd&Words).
destruct Plain as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Rest).
assert(Own:Ydo(Ybq bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Same:forall r,YaB s hp r ->(forall b len,YZ r b len ->YV buf 64 b len) ->YBW t(Yx r)=YBW s(Yx r)).
{ intros rr Rdy A;assert(S:YZ rr(Yx rr)88)by(left;auto).
pose proof(Yde s hp rr _ _ Rdy S)as(_&End);specialize(A _ _ S).
assert(W:forall off,List.In off[0;8;32;40;48;80] ->Yj t(Yx rr)off=Yj s(Yx rr)off).
{ intros off O;unfold Yj;apply Words;assert(off+8<=88)by(cbn in O;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);unfold YV in A;lia. }
unfold YBW,YN9;repeat rewrite W by(cbn;tauto);reflexivity. }
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ YaF B Member)as(xs&q&ys&Eq&Bind&_).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(proj2 Bind)as S;change(Yj s bs 72=Word(Yx q))in S.
assert(Kept:Yj t bs 72=Yj s bs 72)by(unfold Yj;apply Words;rewrite Yq by(pose proof(w2n_lt tx);lia);left;lia).
pose proof(Strong q InQ(or_introl Q))as Live.
rewrite Kept,S in Bd;injection Bd as Id.
assert(Away:forall b len,YZ q b len ->YV buf 64 b len)by(intros b len S0;exact(proj2(proj1 G q InQ)buf 64 b len Own S0)).
assert(E:r=q)by(rewrite<-(YqV t h r Rt),<-Id,(Same q Live Away);exact(YqV s hp q(YaQ s hp q Live))).
subst r;exact(Cov hp q(YaQ s hp q Live)S).
Qed.
End QcTg.
Module QcTh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbKW QYk Qb3Q Qb7V QaA QpA Qcy QA6 QbP Qxz Q7c Qev Qb7k Qar QsO Qd8 Qjs QT Qag Qb7A QU QbF Qan QZ Qaj Qasu Qb7K QfG QQ Qcz Qab Qai ProtectedGlobal QJ Qb9 QSi Qby Qb7j Qb7H QBn QjH Qcn Qaq Qas QG QzK Qaxl Qb76 Qb7J Qb74 Qb75 QEI Qae Qa3 Qcj QauB Qgc Qgn.
Open Scope N_scope.
Import panLang.
Import lemmas.
Import alignment.
Local Abbreviation allocation:=(YhH false).
Theorem YiPU(reserve:word 64->N->Prop) {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(X:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
YBQ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->X buf 64 ->YBC s bs X ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X s dir packet) ->Yxp s dir buf tx reserve ->evaluate(p,s)=(None,t) ->YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X t dir packet) /\YrA s t/\ Yxp t dir buf tx reserve/\Yaa(memory t)tx 40=Yaa(memory s)tx 40.
Proof.
intros owns Piece M K Low Hi Xb Cov Init Span Run.
pose proof(Y9U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yf0M s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X packet Piece M K Low Hi Xb Cov PlainStorage Run))as Next.
pose proof(Yeg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
destruct(Yf0J s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final&Fd&Words).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YJ6 s hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yv5 k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Stop:Yo t hp)by(unfold Yo;rewrite Gl;exact H).
pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
assert(Ret:YaB t hp item).
{ destruct Ready60 as(Base&WidthI&Wide&Live);split;[exact Base|split;[exact WidthI|split;[exact Wide|]]].
apply(YfL s t hp hp _ _ _(table_lanes item)_ Live(N.le_refl _)WidthI eq_refl Dom Byte).
intros b len a Seg C;apply Words;specialize(Span hp item H Named(conj Base(conj WidthI(conj Wide Live)))b len Seg);unfold YiPN,YV in*;unfold YB in C;lia. }
split;[|split;[exact(Yf0y s t hp hp item H Named Ready60 ltac:(now rewrite Gl)Ret)|split]].
- refine(Yf11 t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X hp parts records zones item Next _ _ Width60(conj Ret Guard));[|now rewrite Gl].
refine(Yps s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _)(or_introl eq_refl)(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)_).
intros b len Part a C;apply Words.
pose proof(Y4y X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb(proj1(proj2(proj2(proj2 Regions))))b len(or_intror Part))as Away.
unfold YB,YV in*;lia.
- apply(YiPQ t dir buf tx reserve hp item);[now rewrite Gl|exact Ret|exact(Span hp item H Named Ready60)].
- unfold Yaa;rewrite(Words(tx+n2w 40)%w);[reflexivity|].
destruct Runtime as(h&os&fs&ws&_&_&_&_&Tx&_).
rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
Theorem YiPV(reserve:word 64->N->Prop) {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=YgY s t X in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->X buf 64 ->(forall hp ix,Yo s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx ix)) ->YaB s hp ix ->forall b len,YZ ix b len ->X b len) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X s dir packet) ->YbA s msg ->Yxp s dir buf tx reserve ->YBo s ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE Y t dir packet) /\
YrA s t/\ Yxp t dir buf tx reserve/\YBo t/\Yaa(memory t)tx 40=Yaa(memory s)tx 40.
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Span Pairs Run.
pose proof(Y9U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yfr5 initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet M Base Root Low Before Hi Align KB Xb Cov PlainStorage Stable Run))as Next.
pose proof(Yf0G initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(Yeg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)Stable Run)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YJ6 s hp dir _ _ AC)as(ks&ns&ord&half&AT).
set(keep:=fun b len=>Yezq s hp dir registry R ks ns ord half parts records zones b len \/YZ item b len \/ (b=tx/\len=72)).
pose proof(proj2 Group)as(_&_&_&_&_&Hp&Al&Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap&os&fs&ws&P&_&_&BL&TL&MF&Fst&Limit0&_).
assert(heap=hp)by(unfold Yo in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs&Tx&Cell&Buf&Key).
assert(Bounds:forall b n0,Yuu keep buf b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros b n0[[Phys|[Seg|(-> & ->)]]|(-> & ->)];try(unfold sourceBase in Low;lia).
- exact(Yezr X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b n0 Phys).
- destruct Ready60 as(B0&W&Wide&Live);exact(Yhi _ _ _ _ _ _ Live B0 Wide b n0 Seg). }
assert(Apart:Yaw(Yuu keep buf)ix).
{ intros b n0 c k[[Phys|[Seg|TxSeg]]|BufReg]Piece;[|exact(Yf12 _ _(Pairs hp ix item H Name Named Ready Ready60)b n0 c k Seg Piece)|exact(IXapart _ _ _ _(or_intror(or_introl TxSeg))Piece)|exact(Scratch _ _ _ _ BufReg Piece)].
exact(Y4y X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir(Cov hp ix H Name Ready c k Piece)(SI c k Piece)b n0 Phys). }
destruct(YeDi initial s t hp ix buf rv keep M Base Root H Al ltac:(lia)Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Hit&A&Grow&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yar _ _(proj1 accounts_key_preserved)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run)).
assert(NamedT:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx item))).
{ rewrite(Yar _ _(proj1 storage_index_global_closed)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaB t top item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base0&Wi&Wide&Live);split;[exact Base0|split;[exact Wi|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes item)_ Live(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C;apply(Words b len a(or_intror(or_introl Seg))C);specialize(Slab b len Seg);unfold YiPN,YV in*;unfold YB in C;lia. }
split;[|split;[exact(Yf0y s t hp top item H Named Ready60 NamedT Ret)|split;[exact(YiPQ t dir buf tx reserve top item NamedT Ret(Span hp item H Named Ready60))|split]]].
- refine(Yf11 t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60(conj Ret Guard)).
refine(Yps s t hp top dir parts parts records zones Dir Ms Dom Byte Hit(proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:Yezq s hp dir registry R ks ns ord half parts records zones b len)by(now right).
apply(Words b len a(or_introl Phys)C).
pose proof(Y4y X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb Buf b len Phys);unfold YB,YV in*;lia.
- intros h ac st P0 Na Ns Ra Rs.
assert(st=item)by(apply(Ya8 t h top st item(YaQ t h st Rs)(YaQ t top item Ret));rewrite NamedT in Ns;now injection Ns).
assert(ac=YdD ix arrays).
{ apply(Ya8 t h top ac _(YaQ t h ac Ra)(YaQ t top _ New)).
assert(NamedA:FLOOKUP(globals t)(Yag false)=Some(ValWord(Yx ix)))by(rewrite(Yar _ _(proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index)_ _ Run);exact Name).
rewrite NamedA in Na;now injection Na. }
subst st ac;exact(Yf13 s t hp top ix item _ Ready60 New eq_refl Origin(Pairs hp ix item H Name Named Ready Ready60)).
- unfold Yaa;rewrite(Words tx 72 _(or_intror(or_intror(conj eq_refl eq_refl))));[reflexivity| |].
all:try unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
Theorem YiPW(reserve:word 64->N->Prop)input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->X(n2w 88)prefix ->lo<=88+prefix ->YdP en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X en dir packet) ->Yxp en dir buf tx reserve ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->YdP last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X last dir packet) /\ YrA en last/\ Yxp last dir buf tx reserve/\Yaa(memory last)tx 40=Yaa(memory en)tx 40.
Proof.
intros owns D start At Nib lo L F I U P Xprefix EndPrefix Init Span Run Time.
pose proof(Y9U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(Yf0a input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X packet prefix D At Nib L F I U P Xprefix EndPrefix PlainStorage Run Time)as Next.
pose proof(Yeg en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(YeqR input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Plain Run Time)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YJ6 en hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
destruct(Yhw after_block_read en last(w2n hp)rv(proj1 Me)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
pose proof(proj1 Final)as(other&os&fs&ws&Other&Align&Hi&_).
assert(E:other=next)by(unfold Yo in Other,Hn;rewrite Hn in Other;now injection Other);subst other.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yar _ _(proj1 witness_accounts_key)(after_block_read,en) (proj1 Me) (proj2 witness_accounts_key)_ _ Run)as Gl.
assert(Lower:Ywb dir records zones lo)by(destruct Floor as(Lo&Recs&Zones);split;[lia|split;[intros ad Member;specialize(Recs ad Member);lia|intros ad j p len Member Z;specialize(Zones ad j p len Member Z);lia]]).
assert(Keep:forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Low End;apply(YjW en last a rv(proj1 Me));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib);unfold lo in*;try assumption;lia. }
assert(NamedT:FLOOKUP(globals last)(Yag true)=Some(ValWord(Yx item))).
{ rewrite(Yar _ _(proj1 storage_index_global_closed)(after_block_read,en)(proj1 Me)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaB last next item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base&W&Wide&Live).
split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(YfL en last hp next _ _ _(table_lanes item)_ Live(proj1 Grow)W eq_refl Dom Byte).
intros b len a Seg C;destruct(Slab b len Seg)as(LowDir&_);pose proof(Yhi _ _ _ _ _ _ Live Base Wide b len Seg).
destruct Lower as(LD&_);apply Keep;unfold YB in C;lia. }
split;[|split;[exact(Yf0y en last hp next item H Named Ready60 NamedT Ret)|split]].
- refine(Yf11 last bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X next parts records zones item Next _ NamedT Width60(conj Ret Guard)).
refine(Yps en last hp next dir parts parts records zones Dir Me Dom Byte Hn(proj1 Grow)(or_introl eq_refl)Gl _).
intros b len Piece a C;assert(Phys:Yezq en hp dir registry R ks ns ord half parts records zones b len)by(now right).
pose proof(Yf0I X origin en hp dir registry R ks ns ord half parts records zones packet lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(Yezr X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(_&_&End).
apply Keep;unfold YB in C;lia.
- exact(YiPQ last dir buf tx reserve next item NamedT Ret(Span hp item H Named Ready60)).
- unfold Yaa;rewrite(Keep(tx+n2w 40)%w);[reflexivity| |].
all:destruct Runtime as(h&os0&fs0&ws0&Ptr&A&Lim&BT&TF&FM&MF&FP&_);unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcTh.
Module QcTi.
Import QBa QcTg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import lemmas.
Import alignment.
Import panLang.
Import QbKV QbKX QbKW QYk Qb7c Qbnk Qc3m Qb7Y Qb7N Qb7m Qb7a Qb7Z QaA QpA Qb7l Qb7W Qb7X Qcy QbT Qbd QA6 QbP Qxz Q7c Qc3l Qb7k QeE Qar QgV Qjs QY QT Qag Qb7A QU QnK Qav QbF Qan QZ Qaj QfG Qb7L Qb69 QDs Qb7h QbKT Q1x QQ QLz Qcz QTm Qab Qai Qb7r QiQ Qaf QJ QaV Qac Qb9 QSi QcTh Qby Qb7j Qb3m QZa QBn QeJ QjH Qoy Qaa QHb QaI QN QOS Qaq Qas QG QzK Qaxl Qb76 Qb74 Qb75 QaQ Qae Qa3 Qbq QaW Qcj.
Open Scope N_scope.
 
Lemma Y2l {F}(s t:state 64 F)dir buf tx reserve:Yl t=Yl s ->Yxp s dir buf tx reserve ->Yxp t dir buf tx reserve.
Proof. intros E;exact(YiPO s t dir buf tx reserve(YDg s t E)). Qed.
Theorem YiPX(reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv(X:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Y:=YgY s t X in mapped s ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X s dir packet) ->
(forall h r,Yo s h ->YaB s h r ->Yx r=dst ->forall c k,YZ r c k ->X c k) ->List.In br(block_rows++[YaF]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->Yh6 s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Yxp s dir buf tx reserve ->Yf14 s dst ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->
(br=YaF ->mark_step s t bs tx) /\
YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE Y t dir packet) /\
YrA s t/\ Yxp t dir buf tx reserve/\Yf14 t dst/\ Yaa(memory t)tx 40=Yaa(memory s)tx 40.
Proof.
intros owns Y M Init Cov Bin Tin Size D S Indexed Tab Key Val Span Away Run.
pose proof(Y9U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yf0c s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv X packet M PlainStorage Cov Bin Tin Size D S Indexed Tab Key Val Run))as Next.
pose proof(Yeg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(YerF s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Plain Bin Tin Size D S Indexed Tab Key Val Run)as Final.
destruct(Y0j s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as(Rt&Cat).
destruct(Yf0b s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Rt Cat Bin Tin Size D S Indexed Tab Key Val Run)as((h&top&r&q&Ph&Hit&A&Grow&Ready&New&Id&IdT&Origin) &W).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&IxReady&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item0&Named&Width60&Ready60&Guard) &IX).
assert(E:hp=h)by(unfold Yo in H,Ph;rewrite H in Ph;now injection Ph);subst h.
destruct Accounts as(_&Addr&AC);destruct(YJ6 s hp dir _ _ AC)as(ks&ns&ord&half&AT).
destruct(Ybn s bs _ _ br B Bin)as(xs&item&ys&Eq&Bind&_).
assert(InR:List.In item(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Er:r=item)by(apply(Ya8 s hp hp r item(YaQ s hp r Ready)(proj1(proj1 G item InR)));pose proof(proj2 Bind)as Fd;change(Yj s bs(record_offset br)=Word(Yx item))in Fd;congruence).
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yar _ _(proj1 accounts_key_preserved)(Yi guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)).
pose proof(Away hp item0 r H Named Ready60 Ready Id)as Separated.
assert(NamedT:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yx item0))).
{ rewrite(Yar _ _(proj1 storage_index_global_closed)(Yi guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaB t top item0).
{ destruct Ready60 as(Base&Wi&Wide&Live);split;[exact Base|split;[exact Wi|split;[exact Wide|]]].
apply(YfL s t hp top _ _ _(table_lanes item0)_ Live(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C;destruct(Yhi _ _ _ _ _ _ Live Base Wide b len Seg)as(L&Size0&End).
apply(Ykr s t hp r key value rv(YaQ s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
exact(proj1(Yfk(YZ item0)r)(Yf12 r item0 Separated)b len Seg). }
split.
{ intros ->.
pose proof Runtime as(h0&os0&fs0&ws0&Ptr&_&_&Low&High&FM&MF&FH&_).
assert(h0=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h0.
refine(YiPD s t bs tx hp top r q(YaQ s hp r Ready)_(YaQ t top q New)_ ltac:(lia) (eq_trans IdT(eq_sym Id))Origin).
- rewrite Id;exact D.
- rewrite IdT;change(Yj s bs 72=Word dst)in D;rewrite<-D;unfold Yj.
apply(W bs 80);[left;left;left;left;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
split;[|split;[exact(Yf0y s t hp top item0 H Named Ready60 NamedT Ret)|split;[exact(YiPQ t dir buf tx reserve top item0 NamedT Ret(Span hp item0 H Named Ready60))|split]]].
- refine(Yf11 t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item0 Next _ NamedT Width60(conj Ret Guard)).
refine(Yps s t hp top dir parts parts records zones Dir M Dom Byte Hit(proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:Yezq s hp dir registry R ks ns ord half parts records zones b len)by(now right).
destruct(Yezr X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(L&Size0&End).
apply(Ykr s t hp r key value rv(YaQ s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
apply(proj1(Yfk(fun c k=>c=b/\k=len)r));[|auto].
intros c k p size(-> & ->)Seg;exact(Y4y X origin s hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir(Cov hp r H Ready Id p size Seg)(Sep r InR p size Seg)b len Phys).
- intros h ix' r' P0 N0 ReadyI ReadyR Address.
assert(ix'=item0)by(apply(Ya8 t h top ix' item0(YaQ t h ix' ReadyI)(YaQ t top item0 Ret));rewrite NamedT in N0;now injection N0).
assert(r'=q)by(apply(Ya8 t h top r' q(YaQ t h r' ReadyR)(YaQ t top q New));congruence).
subst ix' r';exact(Yf13 s t hp top r item0 q Ready60 New(eq_trans IdT(eq_sym Id))Origin Separated).
- unfold Yaa;rewrite(W tx 72);[reflexivity|left;left;right;auto|].
destruct Runtime as(h&os&fs&ws&_&_&_&_&TF&_);unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
Theorem YiPY(reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv(X:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X s dir packet) ->
(forall h r,Yo s h ->YaB s h r ->Yj s bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yh6 s aw addr ->Yxp s dir buf tx reserve ->Yf14 s(Yaa(memory s)bs 72) ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->mark_step s t bs tx/\
YrA s t/\Yxp t dir buf tx reserve/\Yf14 t(Yaa(memory t)bs 72) /\Yaa(memory t)tx 40=Yaa(memory s)tx 40/\exists Y,(forall b len,X b len ->Y b len) /\YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE Y t dir packet) /\
forall h r,Yo t h ->YaB t h r ->Yj t bs 72=Word(Yx r) ->forall b len,YZ r b len ->Y b len.
Proof.
intros owns M Init Cover Addr Aw Indexed Span Away Run.
pose proof(proj1 Init)as(h&os&fs&ws&_&_&_&BL&TL&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ YaF Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(YoV s t bs(Yx q)rv(proj1 M)Bs Slot Run)as(en&fin&ret&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YIM s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaF)=Word(Yx q))by(change(Yj(Yl en)bs 72=Word(Yx q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(I:Yh6 en aw addr)by(change(Yh6(Yl en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
assert(Cov:forall h r,Yo en h ->YaB en h r ->Yx r=Yx q ->forall b len,YZ r b len ->X b len).
{ intros hp r P Rt E;apply(Cover hp r);[change(Yo(Yl en)hp)in P;now rewrite Entry in P|change(YaB(Yl en)hp r)in Rt;now rewrite Entry in Rt|rewrite E;exact(proj2 Slot)]. }
assert(Ls:Yaa(memory s)bs 72=Yx q)by(change(theWord(Yj s bs(record_offset YaF))=Yx q);rewrite(proj2 Slot);reflexivity).
rewrite Ls in Away.
destruct(YiPX reserve en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaF spec _ aw addr(n2w 1)ret X Me Ie Cov Member InSpec eq_refl D S I T K V(Y2l s en dir buf tx reserve Entry Span)(Yf17 s en _ Entry Away)Body)as(MarkStep&FinalIx&Origin&SpanF&ApartF&ReadF).
pose proof(Y9U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as Plain.
destruct(Yf0c en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaF spec _ aw addr(n2w 1)ret X packet Me Plain Cov Member InSpec eq_refl D S I T K V Body)as(Final&W&top&row&Hp&R&Id&All).
set(Y:=YgY en fin X)in*.
assert(Cell:Yj fin bs 72=Yj en bs 72).
{ unfold Yj;apply(W bs 80);[left;left;left;left;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(BindT:Yaa(memory t)bs 72=Yx q).
{ change(Yaa(memory(Yl t))bs 72=Yx q);rewrite Exit;unfold Yaa;change(theWord(Yj fin bs 72)=Yx q);rewrite Cell;change(theWord(Yj en bs(record_offset YaF))=Yx q);rewrite D;reflexivity. }
split;[exact(YE5 s en t bs tx(YLZ s en bs tx Entry)(YE5 en fin t bs tx(MarkStep eq_refl)(YLZ fin t bs tx Exit)))|].
split;[exact(YEJ s en t(YDg s en Entry)(YEJ en fin t Origin(YDg fin t Exit)))|].
split;[exact(Y2l fin t dir buf tx reserve Exit SpanF)|split;[rewrite BindT;exact(Yf17 fin t _ Exit ApartF)|split]].
- change(Yaa(memory(Yl t))tx 40=Yaa(memory(Yl s))tx 40);rewrite Exit,<-Entry;exact ReadF.
- exists Y;split;[intros b len H;now left|split;[exact(YIM fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit FinalIx)|]].
intros hp r P Rt Fd;assert(Rf:YaB fin hp r)by(change(YaB(Yl t)hp r)in Rt;rewrite Exit in Rt;exact Rt).
assert(Bind:Yj fin bs 72=Word(Yx r))by(change(Yj(Yl t)bs 72=Word(Yx r))in Fd;rewrite Exit in Fd;exact Fd).
assert(E:r=row)by(apply(Ya8 fin hp top r row(YaQ fin hp r Rf)(YaQ fin top row R));change(Yj en bs 72=Word(Yx q))in D;congruence).
subst r;exact All.
Qed.
Theorem YiPZ(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out block_lookup_tail s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->YaB s h r ->Yj s bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X s dir packet) ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yh6 s aw addr ->Yxp s dir buf tx reserve ->Ysv s bs ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step s t bs tx/\
YrA s t/\Yxp t dir buf tx reserve/\ Ysv t bs/\ Yaa(memory t)tx 40=Yaa(memory s)tx 40/\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yjy s bs tx msg owns X ->Yjy t bs tx msg owns Y) /\YLI s t/\Yf0l t bs Y/\YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Xprefix Wide Cover Init Arg Slot Row Span InitialSep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(Ypq block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- split;[exact(YLZ s t bs tx Eq)|]. split;[exact(YDg s t Eq)|]. split;[exact(Y2l s t dir buf tx reserve Eq Span)|split;[exact(YLo s t bs Eq InitialSep)|split;[exact(f_equal(fun z=>Yaa(memory z)tx 40)Eq)|]]].
exists X;split;[auto|];split;[exact(YSt s t bs tx msg owns X Eq)|];split;[exact(YFq s t Eq)|split;[exact(Yf0m s t bs X Eq Cover)|]];exact(YIM s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Eq Init).
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(YIM s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Te.
assert(SlotE:Yj en tx 16=Word aw)by(change(Yj(Yl en)tx 16=Word aw);now rewrite Entry).
assert(RowE:Yh6 en aw addr)by(change(Yh6(Yl en)aw addr);rewrite Entry;exact Row).
assert(Cov:forall h r,Yo en h ->YaB en h r ->Yj en bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len).
{ intros hp r Hp R S;apply(Cover hp r);[change(Yo(Yl en)hp)in Hp;now rewrite Entry in Hp|change(YaB(Yl en)hp r)in R;now rewrite Entry in R|change(Yj(Yl en)bs 72=Word(Yx r))in S;now rewrite Entry in S]. }
destruct(YiPY reserve en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv X Me Te Cov In SlotE RowE(Y2l s en dir buf tx reserve Entry Span)(proj2(YLo s en bs Entry InitialSep))Exec)as(MarkStep&OriginM&SpanM&ApartM&WM&Y&Ext&Reg&Block).
pose proof(Yn _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(Yk5 input ctxt s0 k out before _ D Root To),<-(Yk5 input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(Yeg fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Tf.
pose proof(YrG fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
pose proof(Yf0d en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me(Yeg en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te)In Exec)as Am.
pose proof(Yf0f input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia))as Aw.
pose proof(Yf0g input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia))as Bw.
destruct(YiPW reserve input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret Y prefix D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(Ext _ _ Xprefix)Wide(YIM fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Next Reg)(Y2l fin before dir buf tx reserve Next SpanM)RunW ltac:(lia))as(Done&OriginW&SpanW&WW).
assert(SepF:Ysv fin bs)by(exact(conj(Yf1J en fin Am OriginM(proj1(YLo s en bs Entry InitialSep)))ApartM)).
assert(SepW:Ysv last bs).
{ apply(Yf1K before last bs OriginW);[|exact(Yf1L last bs tx msg fence first owns(proj1 Done))|exact(YLo fin before bs Next SepF)].
intros h r P0 R0[B0|N0]W Older.
- destruct(Bw h r P0 R0 B0)as(h0&Ptr&R&B1);exact(Older h0 r Ptr R(or_introl B1)).
- destruct(Aw h r P0 R0 N0)as(h0&Ptr&R&N1);exact(Older h0 r Ptr R(or_intror N1)). }
split.
{ exact(YE5 s en t bs tx(YLZ s en bs tx Entry)
(YE5 en fin t bs tx MarkStep(YE5 fin before t bs tx(YLZ fin before bs tx Next)
(YE5 before last t bs tx(YiPS before last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yeg last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Done)Bw)
(YLZ last t bs tx Exit))))). }
split;[exact(YEJ s en _(YDg s en Entry) (YEJ en fin _ OriginM(YEJ fin before _(YDg fin before Next) (YEJ before last _ OriginW(YDg last t Exit)))))|].
split;[exact(Y2l last t dir buf tx reserve Exit SpanW)|split;[exact(YLo last t bs Exit SepW)|split]].
{ change(Yaa(memory(Yl t))tx 40=Yaa(memory(Yl s))tx 40);rewrite Exit,<-Entry;change(Yaa(memory last)tx 40=Yaa(memory en)tx 40);rewrite WW,<-WM;exact(f_equal(fun z=>Yaa(memory z)tx 40)Next). }
exists Y;split;[exact Ext|]. split.
{ intros Cs;pose proof(Yf0S en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y Me(proj1 Te)(Yeg fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)(YSt s en bs tx msg owns X Entry Cs)Ext Block Exec)as Cf.
apply(YSt last t bs tx msg owns Y Exit).
exact(Yf0j input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(YrG fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yeg fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)Y(YSt fin before bs tx msg owns Y Next Cf)). }
split.
{ refine(YCa s en t(YFq s en Entry)(YCa en fin t _(YCa fin before t(YFq fin before Next)(YCa before last t _(YFq last t Exit))))).
- exact(Yf0d en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me(Yeg en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te)In Exec).
- exact(Yf0f input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(YrG fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yeg fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)). }
split.
{ apply(Yf0m last t bs Y Exit);intros hp r H R S.
destruct(Yf0g input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(Yn _ _ _ _ _ _ Root To)Nb L F I U P(YrG fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(Yeg fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)hp r H R S)as(h0&P0&R0&S0).
exact(Yf0m fin before bs Y Next Block h0 r P0 R0 S0). }
exact(YIM last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit Done).
Qed.
Theorem YiPa(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yq3 false)s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->YaB s h r ->Yj s bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->
(forall h r,Yo s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) ->forall b len,YZ r b len ->X b len) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X s dir packet) ->YbA s msg ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yh6 s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yxp s dir buf tx reserve ->Ysv s bs ->evaluate(Yq3 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step s t bs tx/\
YrA s t/\Yxp t dir buf tx reserve/\Ysv t bs/\Yaa(memory t)tx 40=Yaa(memory s)tx 40/\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yjy s bs tx msg owns X ->Yjy t bs tx msg owns Y) /\YBC t bs Y/\YdP t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(C:code s=Yh)by exact(YP _ _(proj1 M)_ _ Full).
destruct(Ye7K false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:Yh6 g aw addr)by(change(Yh6(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaH=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaH=Some(ValWord nib));now rewrite En).
assert(SgT:=YIM s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,Yo g h ->YaB g h r ->Yj g bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yo(Yl g)hp)in Hp;now rewrite En in Hp|change(YaB(Yl g)hp r)in R;now rewrite En in R|change(Yj(Yl g)bs 72=Word(Yx r))in S;now rewrite En in S]. }
destruct(YiPZ reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(Y2l s g dir buf tx reserve En Span)(YLo s g bs En InitialSep)Read ltac:(lia))as(MarkStep&OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).
assert(IndexA:forall h r,Yo a h ->FLOOKUP(globals a)(Yag false)=Some(ValWord(Yx r)) ->YaB a h r ->forall b len,YZ r b len ->Y b len).
{ intros h r P0 N0 R0 q len Piece;destruct(YCa s g a(YFq s g En)(YCa g m a Origin(YFq m a After))h r P0 R0 N0)as(h0&H0&Ready0&Name0).
apply Ext;exact(Index h0 r H0 Ready0 Name0 q len Piece). }
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(Yfr2 input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P(Yeg g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SgT) (YnT s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Sep.
pose proof(YIM m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y After Reg)as RegA.
pose proof(YLo m a bs After SepM)as SepA.
destruct(YiPV reserve start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA RegA(YnT m a msg After Sep)(Y2l m a dir buf tx reserve After SpanM)(proj1 SepA)Alloc)as(DoneI&OriginS&SpanZ&PairZ&WZ).
destruct(Yfr5 start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y packet M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA(Y9U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) (YnT m a msg After Sep)Alloc)as(Done&top&ix&Ptr&IxR&NewCover&IxName).
assert(SepZ:Ysv z bs).
{ split;[exact PairZ|];intros h st r P0 N0 Rs Rr Eq.
destruct(Yf1L z bs tx msg fence first owns(proj1 DoneI))as(tab&Cell).
change(Yx r=theWord(Yj z bs 72))in Eq;rewrite Cell in Eq;cbn in Eq.
destruct(Yfr4 start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Yeg a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA)Alloc h r P0 Rr ltac:(rewrite Eq;exact Cell))as(h0&H0&Ready0&B0).
destruct(OriginS h st P0 N0 Rs)as(h1&H1&St&SR).
unfold Yo in H0,H1;rewrite H0 in H1;injection H1 as<-.
apply(proj2 SepA h0 st r H0 St SR Ready0);change(Yx r=theWord(Yj a bs 72));now rewrite B0. }
split.
{ exact(YE5 s g t bs tx(YLZ s g bs tx En)
(YE5 g m t bs tx MarkStep(YE5 m a t bs tx(YLZ m a bs tx After)
(YE5 a z t bs tx(YiPS a z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yeg z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DoneI)
(Yfr4 start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(Yeg a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA)Alloc))
(YLZ z t bs tx Exit))))). }
split;[exact(YEJ s g _(YDg s g En) (YEJ g m _ OriginM(YEJ m a _(YDg m a After) (YEJ a z _ OriginS(YDg z t Exit)))))|].
split;[exact(Y2l z t dir buf tx reserve Exit SpanZ)|split;[exact(YLo z t bs Exit SepZ)|split]].
{ change(Yaa(memory(Yl t))tx 40=Yaa(memory(Yl s))tx 40);rewrite Exit,<-En;change(Yaa(memory z)tx 40=Yaa(memory g)tx 40);rewrite WZ,<-WM;exact(f_equal(fun z=>Yaa(memory z)tx 40)After). }
exists(YgY a z Y);split;[intros b len H;left;now apply Ext|]. split.
{ intros Cs;pose proof(YSt m a bs tx msg owns Y After(Track(YSt s g bs tx msg owns X En Cs)))as Ca.
pose proof(Yfr6 start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(YrG m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After(Yeg m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) (YnT m a msg After Sep)Alloc Y Ca)as Cz.
apply(YSt z t bs tx msg owns _ Exit).
exact(Yf0R z bs tx msg owns Y(YgY a z Y)(fun b len Own=>or_introl Own)Cz). }
split;[|exact(YIM z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit DoneI)].
apply(Yf0L z t bs _ Exit);intros hp r H R[Field|Name]b0 len Piece.
- destruct(Yfr4 start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)B Low Hi Align Key(YrG m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After(Yeg m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))Alloc hp r H R Field)as(h0&P0&R0&Field0).
left;exact(Yf0m m a bs Y After BlockM h0 r P0 R0 Field0 b0 len Piece).
- assert(E:r=ix)by(apply(Ya8 z hp top r ix(YaQ z hp r R)(YaQ z top ix IxR));rewrite IxName in Name;now injection Name).
subst r;exact(NewCover b0 len Piece).
Qed.
Theorem YiPb(reserve:word 64->N->Prop)input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>YdP u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE Y u dir packet) /\ Yxp u dir buf tx reserve/\Ysv u bs/\Yaa(memory u)tx 40=Yaa(memory en)tx 40/\YrA en u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out Ydk x ->reached Ydk x(Yi guestFn_idx_start_account)en ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YBC en bs X ->Reg en X ->aligned 3 buf ->YbA en msg ->evaluate((Yi guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step en t bs tx/\
exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yjy en bs tx msg owns X ->Yjy t bs tx msg owns Y) /\YBC t bs Y/\Reg t Y.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Scan)as Sx;pose proof(Yn _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>mark_step en a bs tx/\Reg a X/\(Yjy en bs tx msg owns X ->Yjy a bs tx msg owns X) /\YBC a bs X/\YbA a msg).
set(Post:=fun a=>mark_step en a bs tx/\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yjy en bs tx msg owns X ->Yjy a bs tx msg owns Y) /\YBC a bs Y/\Reg a Y).
assert(RegFrame:forall u v Y,Yl v=Yl u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T&Span&S&W&OrU);split;[exact(YIM u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(Y2l u v dir buf tx reserve E Span)(conj(YLo u v bs E S)(conj(eq_trans(f_equal(fun z=>Yaa(memory z)tx 40)E)W)(YEJ en u v OrU(YDg u v E))))). }
assert(Fr:forall a b,Yl b=Yl a ->Pre a ->Pre b).
{ intros a b E(Hist&T&Cx&Mk&A);split;[exact(YE5 en a b bs tx Hist(YLZ a b bs tx E))|]. refine(conj(RegFrame a b X E T)(conj(fun Ce=>YSt a b bs tx msg owns X E(Cx Ce))(conj(Yf0L a b bs X E Mk)(YnT a b msg E A)))). }
assert(After:forall a b,Yl b=Yl a ->Post a ->Post b).
{ intros a b E(Hist&Y&Ext&Cx&C&T);split;[exact(YE5 en a b bs tx Hist(YLZ a b bs tx E))|]. exists Y;exact(conj Ext(conj(fun Ce=>YSt a b bs tx msg owns Y E(Cx Ce))(conj(Yf0L a b bs Y E C)(RegFrame a b Y E T)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
apply(After(Yl t)t(eq_sym(Id t))).
refine(YhUS false en buf Pre Post _ Me _ _ t ret KB(Fr en _(Id en)(conj(YLZ en en bs tx eq_refl)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable)))))Run).
- intros a(Hist&T&Trk&I0&_);split;[exact Hist|]. exists X;exact(conj(fun b len O=>O)(conj Trk(conj I0 T))).
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YLJ a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Fr b _(Id b));destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as(Hist& (Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(YiPU reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib&Origin&SpanB&WB).
pose proof(Yeg a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YhUT a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:Ysv b bs).
{ apply(Yf1K a b bs Origin);[|exact(Yf1L b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YEJ en a b OrA Origin)))))).
split;[exact(YE5 en a b bs tx Hist(YiPT a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev))|].
refine(conj Rb(conj _(conj Cb(Yf0K a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(Yeg a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(Yf0k a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(Yeg a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(Yh1Q start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(Yn _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaH=Some(ValWord nib))by(rewrite(Yk5 input ctxt s0 k out a _ D Root OA),<-(Yk5 input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached(Yi guestFn_idx_start_account)en(Yq3 false)a)in Reach;pose proof(YaO _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(After b _(Id b));destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as(Hist& (Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(YiPa reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root OA Na L F I U P Xb Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N))Ra Sa Arg Slot Row Key Low Hi Align SpanA SepA Ev ltac:(lia))as(MarkStep&Origin&SpanB&SepB&WB&Y&Ext&Step&Covered&Done).
split;[exact(YE5 en a b bs tx Hist MarkStep)|]. exists Y;exact(conj Ext(conj(fun Ce=>Step(Trk Ce))(conj Covered(conj Done(conj SpanB(conj SepB(conj(eq_trans WB WA)(YEJ en a b OrA Origin)))))))).
Qed.
End QcTi.
Module QLZ.
Import Qc3V.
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
Import SourceSemantics Parameters.
Import Qc3c QYk Qb67 Qayu Qc3q Qb7M Qb7O QaA QiA QbT QbP QeE Qar Qjw QgV Qob QY QT Qag Qc3Z Qb7A Qc3b QU QbF Qan QZ Qaj QfG Qx2 Qb69 QCs Qb7s Qb7h QauU Qc3X Qc3k Qc3Y Qc3W Qet QQ Qa6 Qcz Qab Qai QdB Qb7r Qb7D Qaf QJ QaV Qc3d Qac QSi QcTf QcTi Qby QawH QZa QBn QeJ QjH Qaa QaI QaR QN QOS Qb68 Q1i Qb66 Qaq Qas SiteTracker QG Qaz Qvx QzK QaQ QfJ Qck QbN Qae Qayw QOE QE4 Qasd.
Import QdR QjU.
Open Scope N_scope.
 
Definition Yr9(reserve:word 64->N->Prop) {F}(u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=YdP u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlE X u dir packet) /\
Yxp u dir buf tx reserve/\Ysv u bs/\w2n tx<=w2n(Yaa(memory u)tx 40) /\named_storage_index_covered u X.
Lemma YXj(reserve:word 64->N->Prop) {F}(u v:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:Yl v=Yl u ->Yr9 reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Yr9 reserve v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E(Reg&Span&S&Ptr&Cov);split;[exact(YIM u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)|split;[exact(Y2l u v dir buf tx reserve E Span)|split;[exact(YLo u v bs E S)|]]].
split;[change(w2n tx<=w2n(Yaa(memory(Yl v))tx 40));now rewrite E|exact(Yf1P u v X X(YDg u v E)(fun _ _ H=>H)Cov)].
Qed.
Theorem YiPc(reserve:word 64->N->Prop) {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv X:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm en ->List.In(f,cmd)Ys0 ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ybm en YbB b ->reached YbB b Ydk x ->reached Ydk x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->YdP u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlE X u dir packet) ->Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->YnH x u tx ->Yxp u dir buf tx reserve ->YrA u z/\ Yxp z dir buf tx reserve/\Yaa(memory z)tx 40=Yaa(memory u)tx 40.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span.
pose proof(Y9U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Plain.
pose proof(Yeg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as Tables.
destruct Input as(Runtime&Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb6 20(YZ r)key/\ Ybd u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y9d start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(Yeay x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
assert(Body:List.In cmd Y0N)by(change(List.In cmd(map snd Ys0));apply in_map_iff;exists(f,cmd);auto).
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Here)))as Code.
assert(Ks:forall flag,keeps_key(Yag flag)YeEc cmd=true).
{ intros[];destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat&Storage&ix&Named&Width60&Ready60&Guard) &IX).
destruct Runtime as(h&os&fs&ws&Ptr&A&Max&BT&TF&FM&MF&FP&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(YebB u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(Yf0v start en b u z hp dir parts records zones f vs cmd ls rt rv ix M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)Operand(conj Ready60 Guard))as(top&more&rs&zs&Grow&Step&End&Live&GuardT).
split;[exact(Yf0y u z hp top ix H Named Ready60 ltac:(rewrite(Yar _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named)Live)|].
split.
- apply(YiPQ z dir buf tx reserve top ix);[rewrite(Yar _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named|exact Live|exact(Span hp ix H Named Ready60)].
- destruct(Yeb2 start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(_top&_parts&_rs&_zs&_&_&_&Keep).
unfold Yaa;rewrite(Keep tx 72 _(proj1(proj2 Regions)));[reflexivity|unfold YB;rewrite Yq by(pose proof(w2n_lt fence);lia);lia].
Qed.
Theorem YiPd(reserve:word 64->N->Prop) {F}(start en b x z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 F->Prop):let Reg:=fun u X=>Yr9 reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydn u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u/\YbA u msg) /\YnH x u tx/\forall a,wanted a ->memory u a=memory x a in
let Inv2:=fun u=>Inv u/\Carry u in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm en ->reached Ybm en YbB b ->reached YbB b Ydk x ->
(forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->sourceBase<=w2n msg ->Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->YbA x msg ->
(forall u v,Yl v=Yl u ->Carry u ->Carry v) ->
(forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ys0 ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ydk x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->Carry x ->YlF Ydk x Inv2(Ywh Yeyb) ->evaluate(Ydk,x)=(None,z) ->Inv2 z.
Proof.
intros Reg Tables Inv Inv2 M Base Root Build Scan Range Low Rx Capture Init Stable CF CV Cx Rest Run.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan)))as C.
assert(Frame:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X&Inc&T) &Su) & (Slot&Fields) &Early);split;[split;[exists X;split;[exact Inc|];destruct T as[T Mk];split;[exact(YXj reserve u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E T)|exact(Yzv u v bs tx buf arr msg owns X E Mk)]|exact(YnT u v msg E Su)]|].
split;[split|];[change(Yj(Yl v)tx 16=Yj x tx 16);now rewrite E|intros aw H off I;change(Yj(Yl v)aw off=Yj x aw off);rewrite E;exact(Fields aw H off I)|].
intros a W;change(memory(Yl v)a=memory x a);rewrite E;exact(Early a W). }
assert(Frame2:forall u v,Yl v=Yl u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Fns:YlF Ydk x Inv2 Qb67.account_scan_writer).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
unfold Qb67.account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Other|Vec];[exact(Rest _ _ _ _ _ _ _ Here Call Other Entry _ _ Exec Pre)|].
destruct Pre as[Pre CPre].
pose proof(YeU Ydk x site caller f args body ls rt(Yac _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Yc2 _ _ _ _ C Here)in Look.
unfold Ywh in Vec;apply existsb_exists in Vec as(name&Ns&Eq);apply bool_decide_spec in Eq;subst name.
assert(Target:List.In(f,body)Ys0).
{ change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))in Ns;destruct Ns as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yi guestFn_add_balance_change)|lookup_merge_table_body Look(Yi guestFn_add_nonce_change)|lookup_merge_table_body Look(Yi guestFn_add_code_change)|lookup_merge_table_body Look(Yi guestFn_bal_remove_change)];cbn[Ys0 List.In];auto. }
set(u:=set_locals ls(dec_clock caller))in*.
destruct(Frame(Yl caller)u eq_refl Pre)as((Avail&Su) &Ret&Early).
destruct Avail as(X&Inc&Facts).
destruct(proj1 Facts)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Yeg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as T.
destruct(Y0j u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)as(Group&Cat).
pose proof(Yf1N start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret)as Next.
destruct(YiPc reserve start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret Span)as(Origin&SpanT&Word).
pose proof(Yf0O start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret)as Adv.
assert(SepT:Ysv last bs).
{ apply(Yf1K u last bs Origin);[|exact(Yf1L last bs tx msg fence first owns(proj1 Next))|exact Apart].
intros h r P R S W CW;exact(Adv W CW h r P R S). }
assert(FloorT:w2n tx<=w2n(Yaa(memory last)tx 40))by(now rewrite Word).
assert(Good:Reg last X)by(exact(conj Next(conj SpanT(conj SepT(conj FloorT(Yf1P u last X X Origin(fun _ _ O=>O)CovIx)))))).
destruct(Yeya start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Group Cat Rx Capture Ret)as(Keep&Slot&Fields).
enough(Old:Inv last).
{ split;[exact(Frame last(Yl last)eq_refl Old)|exact(CF last(Yl last)eq_refl(CV u last f vs body ls rt rv Target Look At Exec(Frame(Yl caller)u eq_refl Pre)Old(CF(Yl caller)u eq_refl CPre)))]. }
split;[split;[exists X;split;[exact Inc|];split;[exact Good|destruct(proj2 Facts)as(Mk&Buf&Prefix&Index&LC);split;[exact(Yf0B start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret Mk)|exact(conj Buf(conj Prefix(conj(Yf0O start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X Index)(Yf0T start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X LC))))]]|exact(Yeyc start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec T Su Rx Capture Ret)]|split;[split|]].
- exact(eq_trans Slot(proj1 Ret)).
- intros aw H off I;rewrite(Fields aw ltac:(now rewrite(proj1 Ret))off I);exact(proj2 Ret aw H off I).
- intros a W;destruct(Range a W)as(L&U);exact(eq_trans(Keep a L U)(Early a W)). }
assert(Calls:YlF Ydk x Inv2(fun f=>Ywh QawH.scan_readers f||Qb67.account_scan_writer f)).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
apply Bool.orb_true_iff in Allowed as[Reader|Writer];[|exact(Fns _ _ _ _ _ _ _ Here Call Writer Entry _ _ Exec Pre)].
eapply(YeIN Ydk x Inv2[]C);[intros site0 caller0 f0 args0 body0 ls0 rt0 R0 C0 Bad;discriminate Bad|exact Here|exact Call|apply Bool.orb_true_iff;now left|exact Entry|exact Exec|exact Pre]. }
apply(Frame2(Yl z)z eq_refl).
apply(Y2V Ydk x Inv2 C(fun _=>false)_ Calls ltac:(intros p Bad;discriminate Bad)_ checked_account_scan_writers _ _ _(lr0 _ _)Run Logic.I).
apply(Frame2 x(Yl x)eq_refl);split;[split;[exact(conj Init Stable)|split;[split;intros;reflexivity|intros;reflexivity]]|exact Cx].
Qed.
Theorem YiPe(reserve:word 64->N->Prop)input ctxt s0 k out en b x z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr9 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydn u bs tx buf arr msg owns X in
let Inv:=fun u=>(Tables u/\YbA u msg) /\YnH x u tx/\forall a,wanted a ->memory u a=memory x a in
let Inv2:=fun u=>Inv u/\Carry u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Ybm en ->reached Ybm en YbB b ->reached YbB b Ydk x ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yak bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
(forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->
(forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->sourceBase<=w2n msg ->(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)YbC=Some(ValWord buf) ->FLOOKUP(globals x)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA x msg ->
(forall a,wanted a ->YfA owns lo bs arr buf a) ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock z ->
(forall u v,Yl v=Yl u ->Carry u ->Carry v) ->
(forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Ys0 ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ydk x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->
(forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached Ydk x(Yi guestFn_idx_start_account)u ->evaluate(Yi guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(Yl caller) ->Inv(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->
(forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached Ydk x(Yi guestFn_get_code)u ->evaluate(Yi guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(Yl caller) ->Inv(Yl fin) ->Carry(Yl caller) ->Carry(Yl fin)) ->Carry x ->evaluate(Ydk,x)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 D start Base Root Sys Build Scan KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Init Key Nib lo L F I Before Hi Align Stable Words U P Cut CF CV CIdx CCode Cx Run.
destruct Init as(X0&Inc0&Initial&Mark0);pose proof(Yeg x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Initial))as Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Scan))as ToScan.
pose proof(Yn _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YP _ _(proj1 M)_ _ Sx)as C.
refine(YiPd reserve start en b x z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns wanted seed Carry M Base(Yn _ _ _ _ _ _ Root Sys)Build Scan Range Msg(Yqh x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Capture(ex_intro _ X0(conj Inc0(conj Initial Mark0)))Stable CF CV Cx _ Run).
intros site caller f args cmd ls rt Here Call Allowed Entry fin rv Ev[Pre CPre].
change(bool_decide(f=strlit "idx_start_account") ||Ywh[strlit "get_code"]f=true)in Allowed.
apply Bool.orb_true_iff in Allowed as[Idx|Code].
- apply bool_decide_spec in Idx;subst f.
pose proof(YeU Ydk x site caller _ args cmd ls rt(Yac _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Yc2 _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yi guestFn_idx_start_account).
set(u:=set_locals ls(dec_clock caller))in*.
pose proof(YhUB start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)YbC=Some(ValWord buf))by(change(FLOOKUP(globals(Yl u))YbC=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaH=Some(ValWord nib))by(change(FLOOKUP(globals(Yl u))YaH=Some(ValWord nib));now rewrite Fr).
pose proof(YaO _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(YhUA input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture(Yqh x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))
(YrG x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YnT x u msg Fr Stable)Ev ltac:(lia))as((Tf&Sf) &Obs).
destruct(YXj reserve x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X0 Fr Initial)as(Input&Span&Apart&ReadFloor&CovIx).
destruct(Yzv x u bs tx buf arr msg owns X0 Fr Mark0)as(MkX&Xb&Xp&IndexCov&LookupCov).
set(prefix:=w2n arr+128-88);assert(Wide:lo<=88+prefix)by(unfold prefix;lia).
destruct(YiPb reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X0 prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture(Yqh x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Xb Xp Wide IndexCov(conj Input(conj Span(conj Apart(conj eq_refl(YDg u u eq_refl)))))Align(YnT x u msg Fr Stable)Ev ltac:(lia))as(_&Y&Ext&LookupAfter&NewIndexes&Got&NewSpan&NewSep&Eq40&EndOrigin).
assert(FloorT:w2n tx<=w2n(Yaa(memory fin)tx 40))by(now rewrite Eq40).
assert(PrevMk:Yf09 u bs tx Y)by(destruct MkX as(Key0&Cover);split;[exact(Ext _ _ Key0)|intros h r H R S b0 len Piece;exact(Ext _ _(Cover h r H R S b0 len Piece))]).
destruct(YhUO input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(Build_record_table 40 52 56 8)ltac:(cbn;tauto)D Root ToScan At Ku Nu L F I Before Hi U P Capture(Yqh x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))
(YrG x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YnT x u msg Fr Stable)Ev ltac:(lia))as(_&Peer).
pose proof(YhUH u fin bs tx msg fence first owns Y(proj1(YrG x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init))Peer PrevMk)as Mk.
enough(Old:Inv(Yl fin))by(exact(conj Old(CIdx caller ls fin rv At Ev ltac:(lia)Pre Old CPre))).
split;[split;[exists Y;split;[intros p k0 A0;exact(Ext p k0(Inc0 p k0 A0))|];split;[|exact(Yzv fin(Yl fin)bs tx buf arr msg owns Y eq_refl(conj Mk(conj(Ext _ _ Xb)(conj(Ext _ _ Xp)(conj NewIndexes(LookupAfter LookupCov))))))];exact(YXj reserve fin(Yl fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y eq_refl(conj Got(conj NewSpan(conj NewSep(conj FloorT(Yf1P u fin X0 Y EndOrigin Ext CovIx))))))|exact(YnT fin(Yl fin)msg eq_refl Sf)]|].
pose proof(Yvr x u fin tx(YfA owns lo bs arr buf) (YHf x u tx _ Fr)Obs)as(Dsc&W).
split;[exact Dsc|intros a Own;exact(W a(Words a Own))].
- unfold Ywh in Code;apply existsb_exists in Code as(nm& [<-|[]] &E);apply bool_decide_spec in E;subst f.
pose proof(YeU Ydk x site caller _ args cmd ls rt(Yac _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Yc2 _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yi guestFn_get_code).
set(u:=set_locals ls(dec_clock caller))in*.
pose proof(Yn _ _ _ _ _ _ ToScan At)as To.
pose proof Pre as PreKeep;destruct Pre as(((X&Inc&T&Mk) &Sc) & (Slot&Fields) &Early).
destruct(YXj reserve(Yl caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Y9U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Plain.
destruct(Yzv(Yl caller)u bs tx buf arr msg owns X eq_refl Mk)as(Cover&Xb&Xp&Cov&LC).
pose proof(Yeg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(Yo7 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
destruct(Yf0C u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet Mu Sk Ord Low Cover Plain Ev)as(_&Mf).
destruct(YiPR reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(YgY u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>Yezx u fin hp top X H T))as(Done&Origin&NewSpan&Eq40).
assert(FloorT:w2n tx<=w2n(Yaa(memory fin)tx 40))by(now rewrite Eq40).
assert(NewSep:Ysv fin bs).
{ apply(Yf1K u fin bs Origin);[|exact(Yf1L fin bs tx msg fence first owns(proj1 Done))|exact Apart].
intros heap1 row1 Hp1 Ready1 Slot1 Zone CZ;exact(YhUG u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Zone Mu Sk Ord Low Tu Ev CZ heap1 row1 Hp1 Ready1 Slot1). }
pose proof(YhUG u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Mu Sk Ord Low Tu Ev Cov)as CI.
assert(CY:YBC fin bs(YgY u fin X))by(intros hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece;left;exact(CI hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece)).
pose proof(YhUD u fin bs pl rows n bo arr tx log buf packet stop msg fence first rv X(YgY u fin X)Mu Sk Ord(proj1 Tu)LC(fun p len O=>or_introl O)Mf Ev)as FinalCov.
pose proof(YhUC u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(YnT(Yl caller)u msg eq_refl Sc)Ev)as Sf.
destruct(YhU8 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev)as((Slot' &Fields') &W).
enough(Old:Inv(Yl fin))by(exact(conj Old(CCode caller ls fin rv At Ev PreKeep Old CPre))).
split;[split;[exists(YgY u fin X);split;[intros p k0 A0;exact(or_introl(Inc p k0 A0))|];split;[exact(YXj reserve fin(Yl fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Done(conj NewSpan(conj NewSep(conj FloorT(Yf1P u fin X(YgY u fin X)Origin(fun _ _ A=>or_introl A)CovIx))))))|exact(Yzv fin(Yl fin)bs tx buf arr msg owns _ eq_refl(conj Mf(conj(or_introl Xb)(conj(or_introl Xp)(conj CY FinalCov)))))]|exact(YnT fin(Yl fin)msg eq_refl Sf)]|].
split;[split|];[exact(eq_trans Slot' Slot)|intros aw H off J;exact(eq_trans(Fields' aw(eq_trans Slot H)off J)(Fields aw H off J))|].
intros a A;destruct(Words a A)as(_&_&_&_&base&len&Own&Word).
exact(eq_trans(W base len a Own Word(Selected a A))(Early a A)).
Qed.
End QLZ.
Module QcTj.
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
Import SourceSemantics Parameters.
Import QYk Qb7c Qbnk Qc3m Qb7N QXo QaA Qcy QbT Qbd QbP Q7c Qc3l Qev QeE Qar QgV QY QT QU QnK Qav QbF Qan QZ Qaj QfG Qb7L Qb69 QDs Qb7h Q1x QaH QQ QLz Qcz QTm Qab Qai Qbs Qb7r ProtectedGlobal QiQ Qaf QJ QaV Qac Qb9 QSi QcTi QcTh Qby QBn QjH Qcn Ql7 Qoy Qaa QHb QaI QN QOS Qaq Qas QG Qkm QzK Qae Qa3 Qbq Qcj QauB Qgc Qgn.
Open Scope N_scope.
 
Theorem YiPf(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix(K:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yq3 false)s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in
lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->
(forall h r,Yo s h ->YaB s h r ->Yj s bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len) ->
(forall h r,Yo s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) ->forall b len,YZ r b len ->X b len) ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X s dir packet) ->YbA s msg ->Ya s(strlit "addr")addr ->Yj s tx 16=Word aw ->Yh6 s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Yxp s dir buf tx reserve ->Ysv s bs ->(forall h b len,Yo s h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) ->
(forall b len,K b len ->YV b len buf 64) ->
(forall h r,Yo s h ->Ybd s h r ->Yj s bs 72=Word(Yx r) ->Yaw K r) ->
(forall h r,Yo s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yx r)) ->Yaw(Yuu K buf)r) ->evaluate(Yq3 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yb9 K s t.
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep KBd KBf K72 KAI Run Cut.
pose proof(Yn _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
assert(C:code s=Yh)by exact(YP _ _(proj1 M)_ _ Full).
destruct(Ye7K false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yj g tx 16=Word aw)by(change(Yj(Yl g)tx 16=Word aw);now rewrite En).
assert(Rg:Yh6 g aw addr)by(change(Yh6(Yl g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaH=Some(ValWord nib))by(change(FLOOKUP(globals(Yl g))YaH=Some(ValWord nib));now rewrite En).
assert(SgT:=YIM s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,Yo g h ->YaB g h r ->Yj g bs 72=Word(Yx r) ->forall b len,YZ r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yo(Yl g)hp)in Hp;now rewrite En in Hp|change(YaB(Yl g)hp r)in R;now rewrite En in R|change(Yj(Yl g)bs 72=Word(Yx r))in S;now rewrite En in S]. }
destruct(YiPZ reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(Yn _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(Y2l s g dir buf tx reserve En Span)(YLo s g bs En InitialSep)Read ltac:(lia))as(_&OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).
pose proof(proj1 Init)as(hs&os&fs&ws&Hs&Als&Ms&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&Wl&Gr&ND&OB).
destruct(Ybn s bs _ _ YaF Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
pose proof(proj1(proj1 Gr q Iq))as Rq.
assert(G72:Yj s bs 72=Word(Yx q))by(exact(proj2 Slot72)).
pose proof(K72 hs q Hs Rq G72)as Kq.
assert(Lm:lower<=clock m)by lia.
assert(Hg:Yo g hs)by(change(Yo(Yl g)hs);rewrite En;exact Hs).
assert(Cg:code g=Yh)by(change(code(Yl g)=Yh);rewrite En;exact C).
destruct(Yhw(YRV false)g m(w2n hs)v Cg eq_refl eq_refl eq_refl(ex_intro _ hs(conj Hg(conj(N.le_refl _)Ms)))Read)as(hm&Hm&HmB).
assert(KeepM:Yb9 K s m).
{ destruct(Ypq block_lookup_tail g g m addr v(reached_root _ _)Cg Ga Read)as[Fm|(en2&fin2&before&last2&rv2&Mk&Entry2&In2&Exec2&Next2&_&Visit2&RunW&Exit2)].
- intros b len c Kb Cc;change(memory(Yl m)c=memory s c);rewrite Fm;change(memory(Yl g)c=memory s c);rewrite En;reflexivity.
- assert(Ce2:code en2=Yh)by(change(code(Yl en2)=Yh);rewrite Entry2;exact Cg).
assert(Bs2:FLOOKUP(globals en2)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl en2))(strlit "bs")=Some(ValWord bs));rewrite Entry2;change(FLOOKUP(globals(Yl g))(strlit "bs")=Some(ValWord bs));rewrite En;exact Bsg).
assert(Sl2:Yan en2 bs 72(Yx q))by(change(Yan(Yl en2)bs 72(Yx q));rewrite Entry2;change(Yan(Yl g)bs 72(Yx q));rewrite En;exact Slot72).
destruct(YoV en2 fin2 bs(Yx q)rv2 Ce2 Bs2 Sl2 Exec2)as(en3&fin3&v3&key3&Entry3&Exit3&_&T3&K3&V3&Body3).
assert(R3:Ybd en3 hs q)by(exact(YBu en2 en3 hs q Entry3(YBu g en2 hs q Entry2(YBu s g hs q En Rq)))).
assert(H3:Yo en3 hs)by(change(Yo(Yl en3)hs);rewrite Entry3;change(Yo(Yl en2)hs);rewrite Entry2;exact Hg).
assert(M3:mapped en3)by(change(mapped(Yl en3));rewrite Entry3;change(mapped(Yl en2));rewrite Entry2;change(mapped(Yl g));rewrite En;exact(path_mapped _ _ _ _ M Full)).
assert(Keep3:forall b len c,K b len ->YB b len c ->memory fin3 c=memory en3 c).
{ intros b len c Kb Cc;destruct(KBd hs b len Hs Kb)as(B1&B2&B3&_).
exact(Ykr en3 fin3 hs q key3(n2w 1)v3 R3 H3 Ms M3 T3 K3 V3 Body3 b len c B1 B2 B3(proj1(Yfk K q)Kq b len Kb)Cc). }
assert(He2:Yo en2 hs)by(change(Yo(Yl en2)hs);rewrite Entry2;exact Hg).
destruct(Yhw(Yi guestFn_record_pre_state_read)en2 fin2(w2n hs)rv2 Ce2 eq_refl eq_refl eq_refl(ex_intro _ hs(conj He2(conj(N.le_refl _)Ms)))Exec2)as(hb&Hf2&HbB).
assert(Hb:Yo before hb)by(change(Yo(Yl before)hb);rewrite Next2;exact Hf2).
assert(Cb:code before=Yh)by(exact(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Full(Yn _ _ _ _ _ _ G Visit2)))).
assert(ToB:reached QG.entry_call start after_block_read before)by(exact(Yn _ _ _ _ _ _ Full(Yn _ _ _ _ _ _ G Visit2))).
assert(NibB:FLOOKUP(globals before)YaH=Some(ValWord nib)).
{ rewrite(Yk5 input ctxt s0 k out before _ D Root(Yn _ _ _ _ _ _ At(Yn _ _ _ _ _ _ G Visit2))),<-(Yk5 input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaO _ _ _ _ Visit2)as TimeW;change(evaluate(YRV false,g))with(evaluate(block_lookup_tail,g))in Read;rewrite Read,RunW in TimeW;cbn[snd]in TimeW.
assert(KeepW:forall b len c,K b len ->YB b len c ->memory last2 c=memory before c).
{ intros b len c Kb(C1&C2);destruct(KBd hs b len Hs Kb)as(B1&B2&B3&B4).
assert(Lo1:w2n nib+64<=w2n c/\w2n YG<=w2n c)by(unfold lo in B4;lia).
apply(YjW before last2 c v Cb);[|exact RunW].
exact(initialized_witness_word input ctxt s0 k before last2 hb nib c lower v D ToB Hb(proj2 HbB)ltac:(lia)NibB(proj1 Lo1)(proj2 Lo1)U P RunW ltac:(lia)). }
intros b len c Kb Cc.
change(memory(Yl m)c=memory s c);rewrite Exit2;change(memory last2 c=memory s c);rewrite(KeepW b len c Kb Cc).
change(memory(Yl before)c=memory s c);rewrite Next2;change(memory(Yl fin2)c=memory s c);rewrite Exit3;change(memory fin3 c=memory s c);rewrite(Keep3 b len c Kb Cc).
change(memory(Yl en3)c=memory s c);rewrite Entry3;change(memory(Yl en2)c=memory s c);rewrite Entry2;change(memory(Yl g)c=memory s c);rewrite En;reflexivity. }
destruct Reg as(RtM&hp2&parts&records&zones&old&fresh&ai&Ptr&Dir&B&T&G2&Strong&Sep&NameAI&WidthAI&StartAI&ReadyAI&_).
assert(hp2=hm)by(unfold Yo in Ptr,Hm;rewrite Hm in Ptr;now injection Ptr);subst hp2.
pose proof RtM as(hm' &_&_&_&Hm' &AlM&_).
assert(hm'=hm)by(unfold Yo in Hm',Hm;rewrite Hm in Hm';now injection Hm');subst hm'.
assert(OriginB:YLI s m)by(exact(YCa s g m(YFq s g En)Origin)).
destruct(OriginB hm ai Hm ReadyAI NameAI)as(h0&H0&R0&N0).
assert(h0=hs)by(unfold Yo in H0,Hs;rewrite Hs in H0;now injection H0);subst h0.
pose proof(KAI hs ai Hs R0 N0)as ApartAI.
assert(Ha:Yo a hm)by(change(Yo(Yl a)hm);rewrite After;exact Hm).
assert(RA:YaB a hm ai)by(change(YaB(Yl a)hm ai);rewrite After;exact ReadyAI).
assert(NA:FLOOKUP(globals a)(Yag false)=Some(ValWord(Yx ai)))by(change(FLOOKUP(globals(Yl a))(Yag false)=Some(ValWord(Yx ai)));rewrite After;exact NameAI).
assert(AlA:aligned 3 hm)by exact AlM.
assert(SB:sourceBase<=w2n hm)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
assert(Bounds:forall b len,Yuu K buf b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hm).
{ intros b len[Kb|(-> & ->)];[destruct(KBd hs b len Hs Kb)as(B1&B2&B3&_);lia|unfold lo in L;change(w2n YG)with 2701132496 in L;lia]. }
destruct(YeDi start a z hm ai buf ret K M(Yae _ _ _ D)(Yn _ _ _ _ _ _ Full A)Ha AlA SB(proj2 HmB)WidthAI RA ApartAI Bounds Align ltac:(pose proof(w2n_lt tx);lia)Key NA Alloc)as(top&arrays&_&_&_&_&_&_&KeepZ).
intros b len c Kb Cc.
change(memory(Yl t)c=memory s c);rewrite Exit;change(memory z c=memory s c).
rewrite(KeepZ b len c Kb Cc);[|pose proof(KBf b len Kb)as Sa;destruct Cc;unfold YV in Sa;lia].
change(memory(Yl a)c=memory s c);rewrite After;change(memory m c=memory s c);exact(KeepM b len c Kb Cc).
Qed.
Theorem YiPg(reserve:word 64->N->Prop)input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix(K:word 64->N->Prop):let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u Y=>YdP u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE Y u dir packet) /\ Yxp u dir buf tx reserve/\Ysv u bs/\Yaa(memory u)tx 40=Yaa(memory en)tx 40/\YrA en u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out Ydk x ->reached Ydk x(Yi guestFn_idx_start_account)en ->FLOOKUP(globals en)YbC=Some(ValWord buf) ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YBC en bs X ->Reg en X ->aligned 3 buf ->YbA en msg ->(forall h b len,Yo en h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) ->
(forall b len,K b len ->YV b len buf 64) ->
(forall h r,Yo en h ->Ybd en h r ->Yj en bs 72=Word(Yx r) ->Yaw K r) ->
(forall h r,Yo en h ->YaB en h r ->FLOOKUP(globals en)(Yag false)=Some(ValWord(Yx r)) ->Yaw(Yuu K buf)r) ->evaluate((Yi guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yb9 K en t.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable KBd KBf K72 KAI Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Root Scan)as Sx;pose proof(Yn _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X/\(Yjy en bs tx msg owns X ->Yjy a bs tx msg owns X) /\YBC a bs X/\YbA a msg).
set(Same:=fun a:state 64 HostMemory.HostMemory=>(forall key,FLOOKUP(globals a)key=FLOOKUP(globals en)key) /\memaddrs a=memaddrs en/\be a=be en/\forall c,(w2n c+8<=w2n buf \/w2n buf+64<=w2n c) ->memory a c=memory en c).
assert(RegFrame:forall u v Y,Yl v=Yl u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T&Span&S&W&OrU);split;[exact(YIM u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(Y2l u v dir buf tx reserve E Span)(conj(YLo u v bs E S)(conj(eq_trans(f_equal(fun z=>Yaa(memory z)tx 40)E)W)(YEJ en u v OrU(YDg u v E))))). }
assert(Fr:forall a b,Yl b=Yl a ->Pre a ->Pre b).
{ intros a b E(T&Cx&Mk&A);refine(conj(RegFrame a b X E T)(conj(fun Ce=>YSt a b bs tx msg owns X E(Cx Ce))(conj(Yf0L a b bs X E Mk)(YnT a b msg E A)))). }
assert(SameFr:forall a b,Yl b=Yl a ->Same a ->Same b).
{ intros a b E(G&Dm&Bm&Mm);split;[intro gk;change(FLOOKUP(globals(Yl b))gk=FLOOKUP(globals en)gk);rewrite E;exact(G gk)|split;[change(memaddrs(Yl b)=memaddrs en);rewrite E;exact Dm|split;[change(be(Yl b)=be en);rewrite E;exact Bm|intros c Cc;change(memory(Yl b)c=memory en c);rewrite E;exact(Mm c Cc)]]]. }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yl(Yl a)=Yl a)by(intros[];reflexivity).
 
pose proof Initial as(Ren&SpanEn&SepEn&_&_).
pose proof(proj1 Ren)as(hen&os&fs&ws&Hen&_&Mx&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&_&Gr&_).
destruct(Ybn en bs _ _ YaF Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(BufOwn:owns buf 64)by(left;left;left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
assert(QBuf:forall c w,YZ q c w ->YV c w buf 64).
{ intros c w S;pose proof(proj2(proj1 Gr q Iq)buf 64 c w BufOwn S)as A;unfold YV in*;lia. }
destruct(proj2 Ren)as(hc&parts&records&zones&old&fresh&ai&Pc&Dir&B&T&G&Strong&Sep&NameAI&WidthAI&_&ReadyAI&_&BufAI&_).
assert(hc=hen)by(unfold Yo in Pc,Hen;rewrite Hen in Pc;now injection Pc);subst hc.
assert(Moved:forall a,Same a ->
(forall h b len,Yo a h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) /\
(forall h r,Yo a h ->Ybd a h r ->Yj a bs 72=Word(Yx r) ->Yaw K r) /\
(forall h r,Yo a h ->YaB a h r ->FLOOKUP(globals a)(Yag false)=Some(ValWord(Yx r)) ->Yaw(Yuu K buf)r)).
{ intros a(Ga&Da&Ba&Ma).
assert(HA:forall h,Yo a h ->h=hen)by(intros h H;unfold Yo in H,Hen;rewrite Ga,Hen in H;now injection H).
split;[intros h b len H Kb;rewrite(HA h H);exact(KBd hen b len Hen Kb)|split].
- intros h r H R Gr72;rewrite(HA h H)in R.
destruct(proj1(proj1 Gr q Iq))as(Lq&Wq&Wideq&Cq).
assert(Rqa:Ybd a hen q).
{ split;[exact Lq|split;[exact Wq|split;[exact Wideq|]]].
refine(YlA en a hen hen _ _ _(table_lanes q)_ Cq(N.le_refl _)Wq eq_refl Da Ba _).
intros b bn c S C;apply Ma;destruct(QBuf b bn S);destruct C;lia. }
assert(Cell:Yj a bs 72=Yj en bs 72).
{ unfold Yj;apply Ma;rewrite Yq by(pose proof(w2n_lt buf);lia);left;lia. }
assert(r=q).
{ apply(Ya8 a hen hen r q R Rqa);pose proof(proj2 Slot72)as G72;change(Yj en bs 72=Word(Yx q))in G72;rewrite Cell,G72 in Gr72;now injection Gr72. }
subst r;exact(K72 hen q Hen(proj1(proj1 Gr q Iq))(proj2 Slot72)).
- intros h r H R N;rewrite(HA h H)in R.
destruct ReadyAI as(La&Wa&Widea&Ca).
assert(Raa:YaB a hen ai).
{ split;[exact La|split;[exact Wa|split;[exact Widea|]]].
refine(YfL en a hen hen _ _ _(table_lanes ai)_ Ca(N.le_refl _)Wa eq_refl Da Ba _).
intros b bn c S C;apply Ma;pose proof(BufAI buf 64 b bn(conj eq_refl eq_refl)S)as A;unfold YV in A;destruct C;lia. }
assert(r=ai).
{ apply(Ya8 a hen hen r ai(YaQ a hen r R)(YaQ a hen ai Raa)).
rewrite Ga,NameAI in N;now injection N. }
subst r;exact(KAI hen ai Hen(conj La(conj Wa(conj Widea Ca)))NameAI). }
cut(Yb9 K en(Yl t));[intros Kt b0 len c Kb C;exact(Kt b0 len c Kb C)|].
refine(YhUS false en buf(fun a=>Pre a/\Same a)(fun a=>Yb9 K en a)_ Me _ _ t ret KB(conj(Fr en _(Id en)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))))(SameFr en _(Id en)(conj(fun _=>eq_refl)(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))))Run).
- intros a(_& (_&_&_&Ma))b0 len c Kb C;apply Ma;pose proof(KBf b0 len Kb)as A;unfold YV in A;destruct C;lia.
- intros p a b Piece Reach Key Ev(Ta&Sa0);pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(YLJ a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Around).
split;[exact Loc|split;cycle 1].
{ apply(SameFr b _(Id b));destruct(SameFr(Yl a)a(eq_sym(Id a))Sa0)as(Ga&Da&Ba&Mm).
destruct(evaluate_invariants _ _ _ _ Ev)as(Db&_&Bb&_).
split;[intro gk;rewrite<-(Ga gk);refine(ProtectedGlobal.globals_check_sound gk _(Yv5 gk 5)p _ a b _(proj1 Ma)Ev);destruct Piece as[->|[->| ->]];reflexivity|].
split;[rewrite Db;exact Da|split;[rewrite Bb;exact Ba|intros c Cc;rewrite(Around c Cc);exact(Mm c Cc)]]. }
clear Loc Around.
apply(Fr b _(Id b));destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(YiPU reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib&Origin&SpanB&WB).
pose proof(Yeg a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YhUT a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:Ysv b bs).
{ apply(Yf1K a b bs Origin);[|exact(Yf1L b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YEJ en a b OrA Origin)))))).
refine(conj Rb(conj _(conj Cb(Yf0K a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(Yeg a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(Yf0k a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(Yeg a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key(Ta&Sa0)Ev.
pose proof(SameFr(Yl a)a(eq_sym(Id a))Sa0)as Sa.
destruct(Yh1Q start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(Yn _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaH=Some(ValWord nib))by(rewrite(Yk5 input ctxt s0 k out a _ D Root OA),<-(Yk5 input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached(Yi guestFn_idx_start_account)en(Yq3 false)a)in Reach;pose proof(YaO _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Fr(Yl a)a(eq_sym(Id a))Ta)as((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa1).
pose proof(Moved a Sa)as(MB&M72&MAI).
pose proof(YiPf reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix K D Root OA Na L F I U P Xb Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N))Ra Sa1 Arg Slot Row Key Low Hi Align SpanA SepA MB KBf M72 MAI Ev ltac:(lia))as KeepAB.
intros b0 len c Kb C;change(memory b c=memory en c);rewrite(KeepAB b0 len c Kb C).
apply(proj2(proj2(proj2 Sa)));pose proof(KBf b0 len Kb)as A;unfold YV in A;destruct C;lia.
Qed.
End QcTj.
Module Qdo.
Import QBa Q9y Qac QDd.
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
Import SourceSemantics.
Import words alignment.
Import QYk Qayu QaA QgJ Qc30 QbT Qbd QbP Qev QeE Qar QgV Qob QY QT Qag Qb73 Qb7A QNT QU QbF Qan QZ Qaj QfG QauU QQ Qa6 Qcz Qa9 Qab Qai QdB Qbs Qaf QJ Qb9 QSi QcTf QLZ QcTj QcTi Qby QBn QeJ QjH Qcn Ql7 Qaa Qbh QaI QN Qc4Z Qc3v QSh QOS Q1i Qaq Qas QG Qaz Qvx Qkm QzK QyD QaQ Qck QbN Qae Qbq Qbng QaW Qcj Qayw QOE.
Open Scope N_scope.
Example vector_storage_index_closed:forallb(Qag.entry_ok(Yag true)YeEc)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition account_snapshot {F}(s t:state 64 F)bs tx:=YiPG s t bs/\mark_step s t bs tx.
Lemma Yjd {F}(s:state 64 F)bs tx:account_snapshot s s bs tx.
Proof. exact(conj(YiPH s bs)(YLZ s s bs tx eq_refl)). Qed.
Lemma YdX {F}(s u v:state 64 F)bs tx:Yl v=Yl u ->account_snapshot s u bs tx ->account_snapshot s v bs tx.
Proof.
intros E(B&M);exact(conj(YiPI s u v bs E B)
(YE5 s u v bs tx M(YLZ u v bs tx E))).
Qed.
Lemma Ych {F}(s u v:state 64 F)bs tx:account_snapshot s u bs tx ->account_snapshot u v bs tx ->account_snapshot s v bs tx.
Proof.
intros(B&M)(C&N);exact(conj(YiPJ s u v bs B C)(YE5 s u v bs tx M N)).
Qed.
 
Theorem YiPh(reserve:word 64->N->Prop) {F}(u v:state 64 F)bs tx buf arr dir hu os fs:memaddrs v=memaddrs u ->be v=be u ->Yo u hu ->List.Forall2(YaR u bs)(block_rows++[YaF])os ->List.Forall2(YaR u tx)tx_rows fs ->
(forall r,List.In r(os++fs) ->Ybd u hu r) ->w2n bs+80<w2n tx ->w2n tx+72<w2n hu ->
(forall h,Yo v h ->w2n hu<=w2n h) ->Yb9(scan_kept u bs tx(os++fs))u v ->YrA u v ->Yxp v dir buf tx reserve ->w2n tx<=w2n(Yaa(memory v)tx 40) ->
(forall h r,Yo v h ->Ybd v h r ->Yx r=Yaa(memory v)bs 72 ->YaB v h r) ->Ysv v bs ->Yj2 u bs tx buf arr ->Yj2 v bs tx buf arr.
Proof.
intros D Be Hu Bl Tr Rd BsTx TxHu Grow Keep Origin Span Floor Fresh72 Sep P hv old' fresh' ix Hv B' T' R' G' I'.
destruct(Origin hv ix Hv G' I')as(h0&H0&G0&I0).
assert(h0=hu)by(unfold Yo in H0,Hu;rewrite Hu in H0;now injection H0);subst h0.
destruct(P hu os fs ix Hu Bl Tr Rd G0 I0)as(S1&S2&S3).
pose proof(Grow hv Hv)as Le;pose proof(w2n_lt hu).
assert(Slot72:Yaa(memory v)bs 72=Yaa(memory u)bs 72).
{ change(theWord(Yj v bs 72)=theWord(Yj u bs 72));f_equal;apply(YhTN u v _ bs 80 72 Keep(or_introl(conj eq_refl eq_refl)));lia. }
assert(Slot40:Yaa(memory v)tx 40=Yaa(memory u)tx 40).
{ change(theWord(Yj v tx 40)=theWord(Yj u tx 40));f_equal;apply(YhTN u v _ tx 72 40 Keep(or_intror(or_introl(conj eq_refl eq_refl))));lia. }
 
assert(KeptReady:forall r,List.In r(os++fs) ->Yx r<>Yaa(memory u)bs 72 ->Yx r<>Yaa(memory u)tx 40 ->Ybd v hv r).
{ intros r In N72 N40;destruct(Rd r In)as(L&W&Wide&Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(YlA u v hu hv _ _ _(table_lanes r)_ Content Le W eq_refl D Be _).
intros b n a S C;exact(Keep b n a(or_intror(or_intror(ex_intro _ r(conj In(conj N72(conj N40 S))))))C). }
 
assert(Same:forall base specs rows p spec len,(base=bs/\len=80 \/base=tx/\len=72) ->(forall sp,List.In sp specs ->record_offset sp+8<=len) ->List.Forall2(YaR u base)specs rows ->(forall r,List.In r rows ->List.In r(os++fs)) ->List.In spec specs ->YaR v base spec p ->Ybd v hv p ->Yx p<>Yaa(memory v)bs 72 ->Yx p<>Yaa(memory v)tx 40 ->List.In p(os++fs)).
{ intros base specs rows p spec len Base Off Rows Sub Ins Rp Ready N72 N40.
destruct(Ybn u base specs rows spec Rows Ins)as(pre&r&post&Eq&Rr).
assert(Ir:List.In r rows)by(rewrite Eq;apply List.in_elt).
destruct Rp as((_&Gp) &_);destruct Rr as((_&Gr) &_).
assert(Cell:Yj v base(record_offset spec)=Yj u base(record_offset spec)).
{ pose proof(Off spec Ins);destruct Base as[(-> & ->)|(-> & ->)];
[apply(YhTN u v _ bs 80 _ Keep(or_introl(conj eq_refl eq_refl)));lia|apply(YhTN u v _ tx 72 _ Keep(or_intror(or_introl(conj eq_refl eq_refl))));lia]. }
rewrite Cell,Gr in Gp;apply YhTO in Gp.
rewrite Slot72 in N72;rewrite Slot40 in N40.
assert(r=p).
{ apply(Ya8 v hv hv r p);[apply KeptReady;[exact(Sub r Ir)|rewrite Gp;exact N72|rewrite Gp;exact N40]|exact Ready|exact Gp]. }
subst r;exact(Sub p Ir). }
split;[exact S1|split;[|exact S3]].
intros b len c k Prot Sg.
destruct Prot as[(-> & ->)|[(-> & ->)|(p&In&PS)]].
- exact(S2 _ _ c k(or_introl(conj eq_refl eq_refl))Sg).
- exact(S2 _ _ c k(or_intror(or_introl(conj eq_refl eq_refl)))Sg).
- pose proof(R' p In)as Rp.
destruct(classic(Yx p=Yaa(memory v)bs 72))as[E72|N72].
{ exact(proj2 Sep hv ix p Hv G' I'(Fresh72 hv p Hv Rp E72)E72 b len c k PS Sg). }
destruct(classic(Yx p=Yaa(memory v)tx 40))as[E40|N40].
{ pose proof(Yt4 v hv p b len Rp PS)as Above.
pose proof(proj1(proj2(Span hv ix Hv G' I' c k Sg)))as Below.
right;rewrite E40 in Above;lia. }
assert(Ip:List.In p(os++fs)).
{ apply List.in_app_iff in In;destruct In as[In|In].
- destruct(YhTM _ _ _ _ B' In)as(spec&Is&Rs).
exact(Same bs _ os p spec 80(or_introl(conj eq_refl eq_refl))Yf1f Bl(fun r I=>List.in_or_app _ _ _(or_introl I))Is Rs Rp N72 N40).
- destruct(YhTM _ _ _ _ T' In)as(spec&Is&Rs).
exact(Same tx _ fs p spec 72(or_intror(conj eq_refl eq_refl))Yf1g Tr(fun r I=>List.in_or_app _ _ _(or_intror I))Is Rs Rp N72 N40). }
exact(S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS))))Sg).
Qed.
Theorem YiPi(reserve:word 64->N->Prop) {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes
f(vs:list(panSem.v 64))cmd ls rt rv X Y:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybm en ->List.In(f,cmd)Ys0 ->lookup_code Yh f vs=Some(cmd,(ls,rt)) ->reached Ybm en YbB b ->reached YbB b Ydk x ->reached Ydk x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->Yr9 reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Yr9 reserve z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y ->Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->YnH x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Yj2 u bs tx buf arr ->(YPf u z tx/\account_snapshot u z bs tx) /\Yj2 z bs tx buf arr/\(forall a,YB tx 72 a ->memory z a=memory u a).
Proof.
intros M Base Root Target Look Build Scan At Run Low Ru Rz Rx Capture Retained BsBuf BufTx P.
destruct Ru as(Input&Span&Apart&ReadFloor&CovIx).
destruct Rz as(InputZ&SpanZ&SepZ&FloorZ&_).
destruct(YiPc reserve start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv X M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span)as(Origin&_&_).
pose proof(YhUc u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Fresh.
destruct Input as(Runtime&Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Yb6 20(YZ r)key/\ Ybd u h r/\Yj u tx 16=Word(Yx r)).
{ intros key K;destruct(Y9d start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M)
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(Yeay x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
pose proof(Yn _ _ _ _ _ _ Scan At)as Here.
destruct Cat as(hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&_&_&_&_&_&_&_&_&_&Regions&_).
pose proof Runtime as(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tl&_&Gr&ND&_).
assert(h=hp)by(unfold Yo in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(YebB u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(Yeb2 start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(top&more&rs&zs&Grow&_&End&Keep).
assert(Rd:forall r,List.In r(os++fs) ->Ybd u hp r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(Eo:old=os).
{ apply(YsJ u hp hp bs _ old os B Bl);[intros r I;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_introl I))))|intros r I;apply Rd;apply List.in_or_app;now left]. }
assert(Ef:fresh=fs).
{ apply(YsJ u hp hp tx _ fresh fs T Tl);[intros r I;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_intror I))))|intros r I;apply Rd;apply List.in_or_app;now right]. }
subst old fresh.
destruct Regions as(Bs&Trr&_).
assert(Kept:Yb9(scan_kept u bs tx(os++fs))u z).
{ intros b0 len a K C;apply(Keep b0 len a);[|exact C].
destruct K as[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]];[exact Bs|exact Trr|exact(Sep r Ir b0 len S)]. }
assert(Grows:forall h',Yo z h' ->w2n hp<=w2n h').
{ intros h' P';pose proof(proj1 End)as Pt;unfold Yo in Pt,P';rewrite Pt in P';injection P' as<-;exact(proj1 Grow). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(MarkStep:mark_step u z bs tx).
{ refine(YiPM u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept _ _).
- intros r Ir;exact(Fresh hp r H(Rd r(in_or_app _ _ _(or_introl Ir)))).
- intros r Ir _ a C;exact(Keep _ _ a(Sep r(in_or_app _ _ _(or_introl Ir))_ _(or_introl(conj eq_refl eq_refl)))C). }
split;[split;[exact(YhVK u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(conj(YiPK u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)MarkStep)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YiPh reserve u z bs tx buf arr dir hp os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanZ FloorZ(YhUc z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputZ)SepZ P).
Qed.
Theorem YiPj(reserve:word 64->N->Prop)input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_get_code)u ->evaluate(Yi guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Yr9 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Ydn u bs tx buf arr msg owns X ->Yr9 reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yak bs tx ->w2n(YE bs)+52<=w2n arr+128 ->88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Yj2 u bs tx buf arr ->(YPf u fin tx/\account_snapshot u fin bs tx) /\Yj2 fin bs tx buf arr/\(forall a,YB tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow BsBuf BufTx P.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root To))as Mu.
destruct Ru as(Strong&Span&Apart&ReadFloor&CovIx).
destruct Rf as(StrongF&SpanF&SepF&FloorF&_).
destruct Wu as(Cover&Xb&Xp&Cov&LC).
pose proof(Yeg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(Yo7 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
pose proof(proj1 Tu)as(hu&os&fs&ws&H&A&L&BsTx&TxF&FM&MF&FH&Block&Ts&Bl&Tl&_&Gr&ND&_).
rewrite Block in B;injection B as<-.
destruct(YiPR reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(YgY u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>Yezx u fin hp top X H T))as(_&Origin&_&_).
set(key:=YE bs)in*.
destruct Ord as(KeyLo&KeyHi);change(w2n bs+80<=w2n key)in KeyLo;change(w2n key+64<=w2n tx)in KeyHi.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybn u tx _ fs spec Tl Member)as(xs&q&ys&Eq&Rq).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
assert(Rd:forall r,List.In r(os++fs) ->Ybd u hu r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(KeyOwn:owns key 64)by(left;left;exact(active_key_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf))).
assert(BsOwn:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(Safe:forall p size,YZ q p size ->YV key 52 p size).
{ intros p size S;pose proof(proj2(proj1 Gr q Iq)key 64 p size KeyOwn S)as Ap;unfold YV in*;lia. }
destruct Rq as(Slot&_).
pose proof(w2n_lt fence).
destruct(Yezp u fin hu tx key q rv Mu H A L Sk ltac:(lia)ltac:(lia)Ts Slot(proj1(proj1 Gr q Iq))Safe Ev)as((top&Pt&_&Grow&_) &_&Keep).
assert(Q40:Yx q=Yaa(memory u)tx 40).
{ destruct Slot as(_&G40);change(Yj u tx 40=Word(Yx q))in G40;change(Yx q=theWord(Yj u tx 40));rewrite G40;reflexivity. }
assert(Kept:Yb9(scan_kept u bs tx(os++fs))u fin).
{ intros b0 len a K C;destruct K as[(-> & ->)|[(-> & ->)|(r&Ir&N72&N40&S)]].
- apply(Keep bs 80 a);[lia|lia|lia|unfold YV;lia| |exact C].
intros c w Sc;exact(proj2(proj1 Gr q Iq)bs 80 c w BsOwn Sc).
- apply(Keep tx 72 a);[lia|lia|lia|unfold YV;lia| |exact C].
intros c w Sc;exact(proj2(proj1 Gr q Iq)tx 72 c w TxOwn Sc).
- assert(Ir':List.In r((os++fs)++ws))by(apply List.in_or_app;now left).
destruct(Rd r Ir)as(Lr&Wr&Wide&Live).
destruct(Ycw u hu _ _ _ _ Live Lr Wide b0 len S)as(B1&B2&B3).
apply(Keep b0 len a B1 B2 B3);[|intros c w Sc|exact C].
+pose proof(proj2(proj1 Gr r Ir')key 64 b0 len KeyOwn S)as Ap;unfold YV in*;lia.
+refine(proj2 Gr q r Iq Ir' _ b0 len c w S Sc);rewrite Q40;intros E;apply N40;now rewrite E. }
assert(Grows:forall h',Yo fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold Yo in Pt,P';rewrite Pt in P';injection P' as<-;lia. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(MarkStep:mark_step u fin bs tx).
{ refine(YiPM u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(lia)Kept _ _).
- intros r Ir;exact(YhUc u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong hu r H(Rd r(in_or_app _ _ _(or_introl Ir)))).
- intros r J N40 a C.
assert(Ir:List.In r(os++fs))by(apply in_or_app;now left).
assert(S:YZ r(Yx r)88)by(left;auto).
assert(Ir':List.In r((os++fs)++ws))by(apply List.in_or_app;now left).
destruct(Rd r Ir)as(Lr&Wr&Wide&Live).
destruct(Ycw u hu _ _ _ _ Live Lr Wide(Yx r)88 S)as(B1&B2&B3).
apply(Keep(Yx r)88 a B1 B2 B3);[|intros c w Sc|exact C].
+pose proof(proj2(proj1 Gr r Ir')key 64(Yx r)88 KeyOwn S)as Ap;unfold YV in*;lia.
+refine(proj2 Gr q r Iq Ir' _(Yx r)88 c w S Sc);rewrite Q40;intros E;apply N40;now rewrite E. }
split;[split;[exact(YhVK u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(conj(YiPK u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)MarkStep)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YiPh reserve u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanF FloorF(YhUc fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ StrongF)SepF P).
Qed.
Theorem YiPk(reserve:word 64->N->Prop)input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix Y:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out Ydk x ->reached Ydk x(Yi guestFn_idx_start_account)u ->FLOOKUP(globals u)YbC=Some(ValWord buf) ->FLOOKUP(globals u)YaH=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall aw,Ya x(strlit "aw")aw ->Yj x tx 16=Word aw) ->Yao x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YBC u bs X ->Yr9 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->aligned 3 buf ->YbA u msg ->evaluate(Yi guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Yr9 reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->Yj2 u bs tx buf arr ->(YPf u fin tx/\account_snapshot u fin bs tx) /\Yj2 fin bs tx buf arr/\(forall a,YB tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf Prot.
destruct Ru as(Input&Span&Apart&ReadFloor&CovIx).
destruct Rf as(InputF&SpanF&SepF&FloorF&_).
assert(Initial:YdP u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlE X u dir packet) /\ Yxp u dir buf tx reserve/\Ysv u bs/\Yaa(memory u)tx 40=Yaa(memory u)tx 40/\YrA u u)by exact(conj Input(conj Span(conj Apart(conj eq_refl(YDg u u eq_refl))))).
destruct(YiPb reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable Ev Cut)as(MarkStep&Y' &_&_&_& (_&_&_&_&Origin)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ ToScan At)))as Cu.
pose proof(proj1 Input)as(hu&os&fs&ws&H&A&Lim&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&_&Gr&ND&_).
destruct(proj2 Input)as(hc&parts&records&zones&old&fresh&ai&Pc&Dir&B&T&G&Strong&Sep&NameAI&WidthAI&StartAI&ReadyAI&ApartAI&BufAI&_).
assert(hc=hu)by(unfold Yo in Pc,H;rewrite H in Pc;now injection Pc);subst hc.
assert(Rd:forall r,List.In r(os++fs) ->Ybd u hu r)by(intros r Ir;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl Ir))))).
assert(Eo:old=os).
{ apply(YsJ u hu hu bs _ old os B Bl);[intros r Ir;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_introl Ir))))|intros r Ir;apply Rd;apply List.in_or_app;now left]. }
assert(Ef:fresh=fs).
{ apply(YsJ u hu hu tx _ fresh fs T Tl);[intros r Ir;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_intror Ir))))|intros r Ir;apply Rd;apply List.in_or_app;now right]. }
subst old fresh.
destruct(Ybn u bs _ _ YaF Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q(os++fs))by(apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(Q72:Yx q=Yaa(memory u)bs 72).
{ destruct Slot72 as(_&G72);change(Yj u bs 72=Word(Yx q))in G72;change(Yx q=theWord(Yj u bs 72));rewrite G72;reflexivity. }
assert(PreOwn:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold Ybq;right;right;right;right;right;split;reflexivity).
assert(BufOwn:owns buf 64)by(left;left;left;unfold Ybq;cbn[Ypr Yp6];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(InAll:forall r,List.In r(os++fs) ->List.In r((os++fs)++ws))by(intros r Ir;apply List.in_or_app;now left).
assert(Above:forall r b len,List.In r(os++fs) ->YZ r b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hu/\24<=len).
{ intros r b len Ir S;destruct(Rd r Ir)as(Lr&Wr&Wide' &Live).
destruct(Ycw u hu _ _ _ _ Live Lr Wide' b len S)as(B1&B2&B3).
pose proof(proj2(proj1 Gr r(InAll r Ir))_ _ b len PreOwn S)as Ap;unfold YV in Ap;change(w2n(n2w 88:word 64))with 88 in Ap;lia. }
set(K:=scan_kept u bs tx(os++fs)).
assert(LoB:lo<=w2n bs)by exact L.
assert(KBd:forall h b len,Yo u h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b).
{ intros h b len Hh Kb;assert(h=hu)by(unfold Yo in Hh,H;rewrite H in Hh;now injection Hh);subst h.
unfold lo in LoB;change(w2n YG)with 2701132496 in LoB.
destruct Kb as[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]];[lia|lia|destruct(Above r b len Ir S);unfold lo;lia]. }
assert(KBf:forall b len,K b len ->YV b len buf 64).
{ intros b len[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]];unfold YV;[lia|lia|].
pose proof(proj2(proj1 Gr r(InAll r Ir))buf 64 b len BufOwn S)as Ap;unfold YV in Ap;lia. }
assert(K72:forall h r,Yo u h ->Ybd u h r ->Yj u bs 72=Word(Yx r) ->Yaw K r).
{ intros h r Hh R Gr72;assert(h=hu)by(unfold Yo in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(r=q).
{ apply(Ya8 u hu hu r q R(Rd q Iq));rewrite Q72;change(Yx r=theWord(Yj u bs 72));rewrite Gr72;reflexivity. }
subst r;intros b len c w Kb Sc;destruct(Above q c w Iq Sc)as(Cq&_).
destruct Kb as[(-> & ->)|[(-> & ->)|(r&Ir&N72&_&S)]].
- unfold YV;lia.
- exact(proj2(proj1 Gr q(InAll q Iq))tx 72 c w TxOwn Sc).
- refine(proj2 Gr q r(InAll q Iq)(InAll r Ir)_ b len c w S Sc);rewrite Q72;intros E;apply N72;now rewrite E. }
assert(KAI:forall h r,Yo u h ->YaB u h r ->FLOOKUP(globals u)(Yag false)=Some(ValWord(Yx r)) ->Yaw(Yuu K buf)r).
{ intros h r Hh R N;assert(h=hu)by(unfold Yo in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(r=ai).
{ apply(Ya8 u hu hu r ai(YaQ u hu r R)(YaQ u hu ai ReadyAI));rewrite NameAI in N;now injection N. }
subst r;intros b len c w[Kb|Bf]Sc;[|exact(BufAI b len c w Bf Sc)].
destruct Kb as[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]].
- pose proof(ApartAI(n2w 88)(w2n bs+80-88)c w(or_introl(conj eq_refl eq_refl))Sc)as Ap;unfold YV in Ap|-*;change(w2n(n2w 88:word 64))with 88 in Ap;unfold lo in LoB;change(w2n YG)with 2701132496 in LoB;lia.
- exact(ApartAI tx 72 c w(or_intror(or_introl(conj eq_refl eq_refl)))Sc).
- exact(ApartAI b len c w(or_intror(or_intror(ex_intro _ r(conj Ir S))))Sc). }
pose proof(YiPg reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
destruct(Yhw(Yi guestFn_idx_start_account)u fin(w2n hu)rv Cu eq_refl eq_refl eq_refl(ex_intro _ hu(conj H(conj(N.le_refl _)Lim)))Ev)as(top&Pt&GrowT).
assert(Grows:forall h',Yo fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold Yo in P';rewrite Pt in P';injection P' as<-;exact(proj1 GrowT). }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
pose proof(w2n_lt fence).
split;[split;[exact(YhVK u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(conj(YiPK u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)MarkStep)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YiPh reserve u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanF FloorF(YhUc fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputF)SepF Prot).
Qed.
End Qdo.
Module QcTk.
Import Ql7.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qbd QY QMV Qa9 QDd QAx QWM QN QSh Qas QboF QaQ Qcj QBa Qdo Qkm QZ Qa3 QaR Qaq QaI Qb9 Qae QbA.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Lemma YiPl {F}(t before:state 64 F)bs tx h os:memaddrs before=memaddrs t ->be before=be t ->List.Forall2(YaR t bs)(block_rows++[YaF])os ->
(forall i,i<=48 \/i=72 ->Yj before bs i=Yj t bs i) ->
(forall q,List.In q os ->Ybd t h q/\Yb9(YZ q)t before) ->account_snapshot t before bs tx.
Proof.
intros Dom Byte Bl Slots Keep.
split.
- intros spec J origin hp r R Name Old.
split;[rewrite Slots;[exact Name|left;cbn[block_rows List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate]|].
destruct(Yzr _ _ _ Bl spec(in_or_app _ _ _(or_introl J)))as(q&I& (_&Field) &_).
rewrite Name in Field;injection Field as Addr.
destruct(Keep q I)as(Q&Same).
assert(q=r).
{ refine(YFX origin t hp h r q(YaQ origin hp r R)Q(eq_sym Addr)_).
intros a C;exact(Old _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;intros b k a Seg Cell;exact(eq_trans(Same b k a Seg Cell)(Old b k a Seg Cell)).
- intros X Prev hp r R Name b len Seg Early.
destruct(Yzr _ _ _ Bl YaF ltac:(apply in_or_app;right;now left))as(q&I& (_&Field) &_).
change(Yj t bs 72=panSem.Word(Yx q))in Field.
rewrite Slots,Field in Name by lia;injection Name as Addr.
destruct(Keep q I)as(Q&Same).
assert(r=q).
{ refine(YFX t before h hp q r Q
R(eq_sym Addr)_).
intros a C;exact(Same _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;refine(Prev hp q _ Field b len Seg Early).
destruct R as(Base&Width&Stride&Contents).
split;[exact Base|split;[exact Width|split;[exact Stride|]]].
refine(YlA before t hp hp _ _ _(table_lanes q)_ Contents(N.le_refl _)Width eq_refl(eq_sym Dom)(eq_sym Byte)_).
intros p k a Piece C;exact(eq_sym(Same p k a Piece C)).
Qed.
Lemma Y3s {F}(t before:state 64 F)bs tx h os:memaddrs before=memaddrs t ->be before=be t ->List.Forall2(YaR t bs)(block_rows++[YaF])os ->
(forall i,i<=72 ->Yj before bs i=Yj t bs i) ->
(forall q,List.In q os ->Ybd t h q/\Yb9(YZ q)t before) ->account_snapshot t before bs tx.
Proof.
intros Dom Byte Bl Slots Keep;exact(YiPl t before bs tx h os Dom Byte Bl(fun i J=>Slots i ltac:(lia))Keep).
Qed.
End QcTk.
Module QcTl.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qb1 Qbd QY Qib QZ Qa9 QcTk Qdo Qbh Qaq Qas Qae Qcj.
Open Scope N_scope.
Import ListNotations.
Lemma YiPm {F}(s t:state 64 F)bs tx hp old:88<=w2n bs ->w2n bs+80<=w2n hp ->List.Forall2(YaR s bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB s hp r) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->account_snapshot s t bs tx.
Proof.
intros Low Fit Bl Ready D B Keep.
refine(Y3s s t bs tx hp old D B Bl _ _).
- intros i I;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r I;pose proof(YaQ s hp r(Ready r I))as R.
split;[exact R|];intros b size x Seg Cell.
destruct R as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str b size Seg)as(L&_&End).
unfold YB in Cell;apply Keep;lia.
Qed.
Lemma YiPn {F}(s t:state 64 F)bs pl rows n bo arr tx:YHA s bs pl rows n bo arr ->Yo s tx ->88<=w2n bs ->w2n bs+80<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a) ->account_snapshot s t bs tx.
Proof.
intros(hp&log&buf&old&r&H&_&_&_&_&_&Bl&Gr&_)Ptr Low Fit.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(YiPm s t bs tx tx old Low Fit Bl(fun q I=>proj1(proj1 Gr q I))).
Qed.
Lemma YiPo {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp:Ya1 s bs pl rows n bo arr tx log builder ->Yo s hp ->88<=w2n bs ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,88<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->account_snapshot s t bs tx.
Proof.
intros(top&old&fresh&H&_&_&BT&Th&_&_&Bl&_&_&Gr&_)Ptr Low.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
exact(YiPm s t bs tx hp old Low ltac:(lia)Bl(fun q I=>proj1(proj1 Gr q(in_or_app _ _ _(or_introl I))))).
Qed.
Lemma YiPp {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp:Ya1 s bs pl rows n bo arr tx log builder ->Yo s hp ->88<=w2n bs ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->account_snapshot s t bs tx.
Proof.
intros(top&old&fresh&H&_&_&BT&Th&_&_&Bl&_&_&Gr&_)Ptr Low D B Keep.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
refine(Y3s s t bs tx hp old D B Bl _ _).
- intros i I;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r I;destruct(proj1 Gr r(in_or_app _ _ _(or_introl I)))as(Fresh&Apart).
pose proof(YaQ s hp r Fresh)as R.
split;[exact R|];intros b size x Seg Cell.
destruct R as(Base&_&Str&Rep).
destruct(Ycw s hp _ _ _ _ Rep Base Str b size Seg)as(L&_&End).
destruct(Apart(n2w 88)(w2n bs+80-88)b size ltac:(left;do 5 right;split;reflexivity)Seg)as[A|A];change(w2n(n2w 88:word 64))with 88 in A;unfold YB in Cell;apply Keep;lia.
Qed.
End QcTl.
Module QcTm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QY QU QWJ QaH QQ Qac Qc0 Qb8O QN Qaq Qas Qbq Qcj Q68.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem YiPq {F}(s t:state 64 F)child tab key bs tx msg fence first owns:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yj s msg 152=Word tab ->YaT s bs tx msg fence first owns ->evaluate(delegated_warm,s)=(None,t) ->forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n tab ->YB b len x ->memory t x=memory s x.
Proof.
intros M K Ev Frame Slot G Run b len x Low Size Fit Cell.
destruct(Yd8M s t child tab key M K Ev Frame Run)as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
assert(Ms:mapped setter)by(change(mapped(Yl setter));rewrite Input;exact M).
assert(Gs:YaT setter bs tx msg fence first owns)by(change(YaT(Yl setter)bs tx msg fence first owns);rewrite Input;exact G).
destruct Gs as(hp&old&fresh&ws&H&_&Cap&_&_&_&_&_&_&_&_&_&Warm&Gr&_).
destruct(Ybn _ _ _ _ _ Warm(or_introl eq_refl))as(pre&selected&post&Where& ((_&Field) &_)).
change(Yj setter msg 152=Word(Yx selected))in Field.
assert(Name:Yj setter msg 152=Word tab)by(change(Yj(Yl setter)msg 152=Word tab);rewrite Input;exact Slot).
rewrite Field in Name;injection Name as<-.
assert(I:List.In selected((old++fresh)++ws))by(apply in_or_app;right;rewrite Where;apply in_or_app;right;now left).
pose proof(YaQ setter hp selected(proj1(proj1 Gr selected I)))as Ready.
change(memory(Yl t)x=memory(Yl s)x);rewrite Output,<-Input.
exact(Yf31 setter last hp selected key(n2w 1)rv b len x Ready H Cap Ms T Key V SetRun Low Size Fit Cell).
Qed.
End QcTm.
Module QcTn.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbd QY QjS QZ Qd6 Qb9 Qayc QN Qaq Qas QaQ Qae Qea Qbq QaW QeQ Qcp Qcu.
Open Scope N_scope.
Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Import SourceSemantics Parameters.
Local Opaque evaluate Yh.
Lemma YiPr {F}(s t:state 64 F)bs tx msg fence first hp top old fresh warm owns:YGt s bs tx msg fence first hp old fresh warm owns ->
(forall a,Yh8 bs tx msg(old++fresh)a ->memory t a=memory s a) ->Yo t top ->w2n hp<=w2n top ->FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx) ->memaddrs t=memaddrs s ->be t=be s ->Yax s ->Yax t.
Proof.
intros(H&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Cold Stop Grow BG TG Dom Byte Links b u B U.
pose proof H as Ptr;unfold Yo in Ptr.
rewrite BG in B;injection B as<-;rewrite TG in U;injection U as<-.
destruct(Links bs tx Bs Ts)as(Order&Fields&hb&q&Pb&Sb&Rb&Wb).
assert(Row:forall base spec r,
(base=tx/\List.In spec tx_rows \/base=bs/\spec=YaF) ->Yj s base(record_offset spec)=Word(Yx r) ->YaP s hp r ->YaP t top r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\
Yj s base(record_offset spec)=Word(Yx item)).
{ destruct Kind as[[->I]|[-> ->]].
- destruct(Ybn s tx _ _ spec Tx I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ _ Block I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item&I&Cell).
destruct(proj1 Gr item(in_or_app _ _ _(or_introl I)))as(Ready&Apart).
assert(Eq:item=r)by(apply(Ya8 s hp hp item r Ready(proj1 Tr));congruence).
subst item;apply(YqF t hp top r Grow);apply(Yeq s t hp r Tr Dom Byte).
intros x len a Seg C;apply Cold;right;right;right;exists r,x,len;auto. }
assert(Cells:forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold Yj;apply Cold;right;left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(YhK s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite Ptr in Pr;injection Pr as<-.
exists top,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r(or_introl(conj eq_refl I))Sr Tr)]].
- unfold Yo in Pb;rewrite Ptr in Pb;injection Pb as<-.
exists top,q;split;[exact Stop|split].
+destruct Sb as(D&Val);split;[now rewrite Dom|unfold Yj;rewrite Cold;[exact Val|]].
left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+exact(conj(Row bs YaF q(or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)Wb).
Qed.
Lemma YiPs {F}(s t:state 64 F)bs tx msg fence first hp old fresh warm owns:YGt s bs tx msg fence first hp old fresh warm owns ->
(forall a,Yh8 bs tx msg(old++fresh)a ->memory t a=memory s a) ->
(forall k,FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->Yax s ->Yax t.
Proof.
intros L Cold Keys Dom Byte.
pose proof L as(H&_&_&_&_&_&_&_&Bs&Ts&_).
refine(YiPr s t bs tx msg fence first hp hp old fresh warm owns L Cold _(N.le_refl _)_ _ Dom Byte);unfold Yo;now rewrite Keys.
Qed.
End QcTn.
Module QcTo.
Import Qdo QcTk QZ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 QY QU QWJ QaH QQ Qac QcTn QaS Qc0 Qayc QaI QN Qaq Qas Qip Qae Qbq Qcj Q68 QavJ Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem YiPt {F}(s t:state 64 F)child tab key bs tx msg fence first owns:mapped s ->Ya s(strlit "daddr")key ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yan s child 168 tab ->Yj s msg 152=Word tab ->YaT s bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b len,owns b len/\YB b len a) ->evaluate(delegated_warm,s)=(None,t) ->Yax s ->Yax t/\account_snapshot s t bs tx.
Proof.
intros M K Ev Frame Slot G BsO TxO MsgO Fit Query Run.
pose proof G as(hp&o&f&w&Hp&Al&Cap&B0&T0&F0&F1&F2&Bs&Ts&_&_&_&_&_&Bounds).
destruct(Yd8N s t child tab key bs tx msg fence first owns M K Ev Frame Slot G
BsO TxO MsgO Fit Query Run)as(_&Updated&Kept).
destruct(Yd8M s t child tab key M K Ev Frame Run)as(setter&last&rv&Input&Output&_&T&Key&V&SetRun).
assert(Ms:mapped setter)by(change(mapped(Yl setter));rewrite Input;exact M).
assert(Front:YaJ(w2n hp)(globals setter)).
{ pose proof G as(h&os&fs&ws&H&A&Limit&_).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
exists hp;split;[change(Yo(Yl setter)hp);rewrite Input;exact Hp|lia]. }
destruct(YGG(w2n hp)setter last _ Ms Front SetRun Logic.I)as(top&Pt&Span).
assert(Top:Yo t top)by(change(Yo(Yl t)top);rewrite Output;exact Pt).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
destruct(YeGg s t child tab key bs tx msg fence first owns M K Ev Frame Slot G Run)as(h&old&fresh&ws&H&Bl&Tr&Warm&Full&Unique&Peers).
unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
assert(OldPeers:forall r,List.In r(old++fresh) ->Yx r<>tab).
{ destruct(Ybn _ _ _ _ _ Warm(or_introl eq_refl))as(pre&selected&post&Where& ((_&Field) &_)).
change(Yj s msg 152=Word(Yx selected))in Field;rewrite Slot in Field;injection Field as Addr.
rewrite Where,map_app in Unique;rewrite(map_app Yx pre)in Unique;cbn[map]in Unique.
intros r In Eq;apply(List.NoDup_remove_2(map Yx(old++fresh)++map Yx pre)
(map Yx post)(Yx selected)).
- now rewrite<-List.app_assoc.
- apply in_or_app;left;apply in_or_app;left;rewrite<-Addr,<-Eq;apply in_map;exact In. }
assert(Reusable:Yc1 s hp owns((old++fresh)++ws)).
{ split;[|exact(proj2 Full)]. intros r I;destruct(proj1 Full r I)as(R&A).
exact(conj(YaQ s hp r R)A). }
pose proof Updated as(_&_&_&_&_&_&_&_&_&_&_&_&BG&TG&_).
intro Links;split.
2:{ refine(Y3s s t bs tx hp old Domain Byte Bl _ _).
- intros i J;unfold Yj;apply(Kept bs 80 _ BsO);unfold YB.
rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- intros r I;assert(R:List.In r(old++fresh))by(apply in_or_app;auto).
assert(A:List.In r((old++fresh)++ws))by(apply in_or_app;auto).
split;[exact(proj1(proj1 Reusable r A))|].
intros b len x Seg Cell;exact(Peers r b len x A(OldPeers r R)Seg Cell). }
refine(YiPr s t bs tx msg fence first hp top old fresh ws owns _ _ Top(proj1 Span)BG TG Domain Byte Links).
- unfold YGt;repeat first[assumption|split].
- intros a[B|[T0'|[W|(r&b&len&I&Seg&C)]]].
+exact(Kept bs 80 a BsO B).
+exact(Kept tx 72 a TxO T0').
+apply(Kept fence(w2n first-w2n fence)a MsgO);unfold YB in*;lia.
+exact(Peers r b len a(in_or_app _ _ _(or_introl I))(OldPeers r I)Seg C).
Qed.
End QcTo.
Module Q5U.
Import QcTm QcTl Qdo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import Qac7 QZ QaY Qad QcTo QcQJ Qcu QacA QavI QavK QtD Qtx QaA Qc0 QacU Qar Qap QaH QWJ Qt4 Qez Qae Qb3 Qaq QY QN QT QJ Qaf QQ QG QU Qac Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate.
Definition YJL {F}(s t:state 64 F)(tx:word 64):=forall b len x,88<=w2n b ->24<=len ->w2n b+len<=w2n tx ->YB b len x ->memory t x=memory s x.
Theorem YiPu {F}(copied last:state 64 F)child key bs pl rows n bo arr tx log buf cell directory floor
msg fence first owns:let builder:=BuilderKeyBuffer buf in(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yan copied child 168 first ->Yan copied msg 152 first ->YaT copied bs tx msg fence first owns ->Ygd copied bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->w2n key+20<=dimword 64 ->
(forall a,Ycz key 20 a ->exists b len,owns b len/\YB b len a) ->Yax copied ->evaluate(Ykt,copied)=(None,last) ->exists warmed fin,reached Ykt copied Yjm warmed/\evaluate(Yjm,warmed)=(None,fin) /\Yl last=Yl fin/\
Ya warmed(strlit "daddr")key/\YaT warmed bs tx msg fence first owns/\
Ygd warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yax warmed/\account_snapshot copied warmed bs tx/\YJL copied warmed tx.
Proof.
intros builder Cover M Fr K Ev Slot Msg Warm Bound Fit Query Links Run.
pose proof(Yoe copied bs pl rows n bo arr tx log builder msg fence first owns Cover Warm)as Group.
pose proof Warm as(h&old&fresh&ws&Hp&Align&High&_&TxFit&Mf&Top&_).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(MsgO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
assert(Low:88<=w2n bs).
{ destruct Warm as(h0&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
exact(proj1(Bounds bs 80 BsO)). }
refine(Yd8h copied last child first key bs tx msg fence first owns(fun s=>Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yax s/\account_snapshot copied s bs tx/\YJL copied s tx)
(fun s=>Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yax s/\account_snapshot copied s bs tx/\YJL copied s tx)M Fr K Ev Slot(proj2 Msg)Warm BsO TxO MsgO Fit Query _ _ _ _ Run).
- intros mid Mem Globals Domain Byte.
assert(TopPtr:Yo mid h)by(unfold Yo;now rewrite Globals).
destruct(YeFi copied mid h h bs pl rows n bo arr tx log buf cell directory floor(w2n fence)M Group Bound Hp TopPtr Align(conj(N.le_refl _)High)Domain Byte(fun a _ _=>f_equal(fun m=>m a)Mem) (fun name _=>f_equal(fun g=>FLOOKUP g name)Globals))as(G&C).
split;[exact C|split].
2:{ split;[|intros b len x _ _ _ _;exact(f_equal(fun m=>m x)Mem)]. exact(YiPo copied mid bs pl rows n bo arr tx log builder h Group Hp Low Domain Byte(fun a _ _=>f_equal(fun m=>m a)Mem)). }
exact(Y52 copied mid bs pl rows n bo arr tx log builder Group G h h Hp TopPtr(N.le_refl _)Domain Byte(fun _ a _ _ _=>f_equal(fun m=>m a)Mem)Links).
- intros s t fee Ms Es Tables Charge(Before&Live&Snap&Hold).
pose proof(Yoe s bs pl rows n bo arr tx log builder msg fence first owns Cover Tables)as G.
destruct(YeGf s t child fee bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Ms Fr Es G Before Charge)as(Gt&C).
destruct(returning_delegation_fee s t child fee Ms Es Charge)as(_&Globals&Words).
pose proof G as(hp&os&fs&Ptr&A&Limit&_).
assert(Stop:Yo t hp)by(unfold Yo;now rewrite Globals).
destruct(evaluate_invariants _ _ _ _ Charge)as(Domain&_&Byte&_).
split;[exact C|split].
2:{ split.
2:{ intros b len x L Size Fit0 Cell.
refine(eq_trans _(Hold b len x L Size Fit0 Cell)).
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;pose proof Tables as(hh&_&_&_&_&_&Upper&_&_&_&_&HH&_);change(w2n hh<=scratchStart)in Upper;unfold YB in Cell;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Ych copied s t bs tx Snap(YiPo s t bs pl rows n bo arr tx log builder hp G Ptr Low Domain Byte _)).
intros a _ End;change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Y52 s t bs pl rows n bo arr tx log builder G Gt hp hp Ptr Stop(N.le_refl _)Domain Byte _ Live).
intros p a P _ End;unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-.
change(w2n hp<=scratchStart)in Limit.
apply Words;intro Eq;apply(f_equal w2n)in Eq;pose proof(proj1 Fr)as Below;pose proof(proj1(proj2 Fr))as FrameEnd;change scratchEnd with 2965299200 in FrameEnd;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros s t Ms Name Es Ss Field Tables Write(Before&Live&Snap&Hold).
split;[exact(proj2(YeGi s t child first key bs pl rows n bo arr tx log buf cell floor
msg fence first owns directory(w2n fence)Cover Tables Before ltac:(lia)Ms Name Es Ss Field Fit Query Write))|].
destruct(YiPt s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables BsO TxO MsgO Fit Query Write Live)as(Lt&Step).
split;[exact Lt|split;[exact(Ych copied s t bs tx Snap Step)|]].
intros b len x L Size End Cell.
exact(eq_trans(YiPq s t child first key bs tx msg fence first owns Ms Name Es Ss Field Tables Write
b len x L Size ltac:(lia)Cell)(Hold b len x L Size End Cell)).
- intros s Before;exact Before.
Qed.
End Q5U.
Module QcTp.
Import Qaq QcTl Qdo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qb1 Qtx QaA Qgf QcQJ QbP Qar QY Qky QU QWJ QacH QbF QacB QZ Qap QQw QaH QQ Qab Qbl Qjz QJ Qac Q5U Qc0 QKN Qaa QavH Qae Qbf Qcu QtD.
Open Scope N_scope.
Local Opaque evaluate.
Theorem YiPv {F}(s t:state 64 F)rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->mapped s ->Ya s(strlit "msg")msg ->YH child ->Ydf s child msg ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan s msg 152 first ->YaT s bs tx msg fence first owns ->Yax s ->evaluate(Ywu,s)=(Ydy false rv,t) ->exists gate ended,reached Ywu s Yfl gate/\Yl t=Yl ended/\
evaluate(Yfl,gate)=(Ydy false rv,ended) /\
((Yd8k gate ended gate false rv/\YaT gate bs tx msg fence first owns/\
Ygd gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yax gate/\account_snapshot s gate bs tx/\YJL s gate tx)
\/exists end_arm key stop warmed fin,reached Yfl gate Yjm warmed/\
evaluate(Yjm,warmed)=(None,fin) /\Yl end_arm=Yl fin/\
Ya warmed(strlit "daddr")key/\aligned 3 key/\w2n bs<=w2n key/\w2n key+24<=w2n stop/\
YaT warmed bs tx msg fence first(Yah owns key stop) /\
Ygd warmed bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\
Yax warmed/\account_snapshot s warmed bs tx/\YJL s warmed tx/\Yd8k gate ended end_arm false rv).
Proof.
intros Cover M Msg Fr Handle G C First Warm Links Run.
destruct(YJQ _ _ _ _ msg rv(proj1 M) (reached_root _ s)Msg Run)as(gate&ended&Here&Name&Frame&Eval&Exit).
pose proof(Ycc s gate Frame Links)as Live.
pose proof(path_mapped _ _ _ _ M Here)as Mg.
assert(Gate:Ya1 gate bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ change(Ya1(Yl gate)bs pl rows n bo arr tx log(BuilderKeyBuffer buf));now rewrite Frame. }
pose proof(YAk s gate bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame C)as Catalog.
assert(FirstGate:Yan gate msg 152 first).
{ change(Yan(Yl gate)msg 152 first);now rewrite Frame. }
assert(HandleGate:Ydf gate child msg).
{ change(Ydf(Yl gate)child msg);now rewrite Frame. }
assert(WarmGate:YaT gate bs tx msg fence first owns)by(change(YaT(Yl gate)bs tx msg fence first owns);rewrite Frame;exact Warm).
exists gate,ended;split;[exact Here|split;[exact Exit|split;[exact Eval|]]].
destruct(YHv gate ended false rv bs tx msg fence first owns Mg WarmGate Eval)as[(_&Skip)|(end_arm&hp&stop&copied&last&At&Tail&End&Key& (Al&Room&Ptr&Gl&Keep) &New&Back)].
{ left;refine(conj Skip(conj WarmGate(conj Catalog(conj Live(conj(YdX s s gate bs tx Frame(Yjd s bs tx))_))))).
intros b len x _ _ _ _;change(memory(Yl gate)x=memory s x);now rewrite Frame. }
right.
pose proof New as(h&old&fresh&warm&Ptr0&Aa&Hi&_).
assert(Top:Yo copied stop)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
unfold Yo in Ptr0;rewrite Top in Ptr0;injection Ptr0 as<-.
pose proof(YbD _ _ _ _ At)as Domain.
pose proof(QQw.reached_byte_order _ _ _ _ At)as Byte.
assert(Keys:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals copied)k=FLOOKUP(globals gate)k).
{ intros k In;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,FLOOKUP_UPDATE;reflexivity. }
destruct(YeFi gate copied hp stop bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Mg Gate Catalog
Ptr Top Aa ltac:(lia)Domain Byte(fun a _ H=>Keep a(or_introl H))Keys)as(Gc&Cc).
assert(FirstCopied:Yan copied msg 152 first).
{ destruct FirstGate as[D V];split;[now rewrite Domain|].
unfold Yj;rewrite Keep;[exact V|left].
pose proof WarmGate as(h0&os&fs&ws&H&_&_&_&_&_&Fit&End0&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
pose proof(YKL gate copied child bs tx msg fence first owns hp stop
Fr WarmGate HandleGate(conj Ptr(conj Gl Keep)))as WarmHandle.
assert(Low:w2n bs<=w2n hp).
{ pose proof Gate as(h0&os&fs&H&_&_&A&B&_);unfold Yo in H;rewrite Ptr in H;injection H as<-;lia. }
assert(Linked:Yax copied).
{ refine(Y52 gate copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Gate Gc hp stop Ptr Top ltac:(lia)Domain Byte _ Live).
intros x a X _ L;unfold Yo in X;rewrite Ptr in X;injection X as<-;exact(Keep a(or_introl L)). }
destruct WarmHandle as(tab&Ev&WarmCell&MsgCell).
rewrite(proj2 FirstCopied)in MsgCell;injection MsgCell as<-.
pose proof(path_mapped _ _ _ _ Mg At)as Mc.
assert(Slot:Yan copied child 168 first).
{ split;[exact(Ycg copied child 168 Mc Fr ltac:(lia)eq_refl)|exact WarmCell]. }
destruct(YiPu copied last child hp bs pl rows n bo arr tx log buf cell directory floor
msg fence first(Yah owns hp stop) (fun b len Own=>or_introl(Cover b len Own))Mc Fr Key Ev Slot FirstCopied New Cc ltac:(pose proof(w2n_lt stop);lia)
(YrX hp stop owns Al Room)Linked Tail)as(warmed&fin&Site&Finish&Last&Addr&Tables&Before&Good&Snap&Hold).
assert(Pre:account_snapshot s copied bs tx).
{ refine(Ych s gate copied bs tx(YdX s s gate bs tx Frame(Yjd s bs tx))_).
refine(YiPo gate copied bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp Gate Ptr _
Domain Byte(fun a _ E=>Keep a(or_introl E))).
destruct Gate as(h0&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
exact(proj1(Bounds bs 80(or_introl(or_introl(conj eq_refl eq_refl))))). }
assert(Held:YJL s warmed tx).
{ intros b len x L Size Fit0 Cell.
pose proof Gate as(h0&os&fs&H&_&_&A&B&_);unfold Yo in H;rewrite Ptr in H;injection H as<-.
assert(XEnd:w2n x+8<=w2n hp)by(unfold YB in Cell;lia). refine(eq_trans(Hold b len x L Size Fit0 Cell)(eq_trans(Keep x(or_introl XEnd))_)).
change(memory(Yl gate)x=memory s x);now rewrite Frame. }
exists end_arm,hp,stop,warmed,fin.
exact(conj(Yn _ _ _ _ _ _ At Site)(conj Finish(conj(eq_trans End Last)
(conj Addr(conj Al(conj Low(conj Room(conj Tables(conj Before(conj Good(conj(Ych s copied warmed bs tx Pre Snap)(conj Held Back)))))))))))).
Qed.
End QcTp.
Module QcTq.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QUt QY Qa3 Qb8x Qabi Qas Qo0 QiN Qb8w Qkm QZ Qaq QcQ QN QT.
Open Scope N_scope.
 
Theorem YiPw {F}(s t:state 64 F)hp stop bs tx old others rows peers outer:YtO s hp bs tx old others ->Yj s bs 32=panSem.Word(Yx outer) ->Yj t bs 32=Yj s bs 32 ->List.In outer old ->YaB s hp outer ->
(forall r,List.In r rows ->Yx r=Yx outer ->r=outer) ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->Yb9(YZ outer)s t ->
(forall r,List.In r others ->Yau r=32 ->YaB s hp r ->w2n(Yx r)<w2n tx ->List.In r peers/\Yb9(YZ r)s t) ->YtO t stop bs tx rows peers.
Proof.
intros Prior Slot Field I Ready Unique Grow Dom Byte Keep Carry bw Name.
rewrite Field,Slot in Name;injection Name as<-.
destruct(Prior _ Slot)as(Entries&Links).
split.
- refine(YeJj t _ _ _ _ _(Y3L s t hp outer _ _ Ready Entries Dom Keep)).
intros v((q&J&Addr&Width&Good) &Low).
destruct(Carry q J Width Good ltac:(now rewrite Addr))as(Hit&Same).
split;[|exact Low].
exists q;refine(conj Hit(conj Addr(conj Width _))).
destruct Good as(Base&Key&Stride&Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(YfL s t hp stop _ _ _(table_lanes q)_ Contents Grow Key eq_refl Dom Byte Same).
- intros r J Eq;rewrite(Unique r J Eq).
destruct(Links outer I eq_refl)as[Zero|(pos&next&live&tag&slots&root&P&Linked)].
+left;unfold Yd7,Yj in*.
destruct Ready as(Base&Key&Stride&Contents).
destruct(Yhi s hp _ _ _ _ Contents Base Stride(Yx outer)88(or_introl(conj eq_refl eq_refl)))as(_&_&End).
rewrite<-Zero;apply(Keep(Yx outer)88);[left;auto|].
unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+right;exists pos,next,live,tag,slots,root;split;[exact P|].
destruct Ready as(_&Key&_&_&Al&_).
exact(Yd7E s t outer pos next live tag slots root Al Key Dom Byte Keep Linked).
Qed.
End QcTq.
Module QcTr.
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
Import Qij QcI QbmB Qbli Qag FrameIterationWork Qba QcM Qbx Qa1 QQ Qab Qpf QN Qaq Qas Qae.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition YiPx(head:S)lower(packet:word 64):Prop:=forall x y,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->forall hp ws item next,Yo x hp ->YaC x ws item ->YaC y ws next ->Y7f x y ws(Yx item) ->w2n packet+96<=w2n hp/\YpP hp item next.
End QcTr.
Module Qr4.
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
Import Qij QcI QbmB Qbli Qag FrameIterationWork Qba QcM Qbx Qa1 QQ Qab Qpf QN Qaq Qas Qae.
Import QcTr QeT QfM QcF Qb9 Qfh.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition YmP(bs arr tx packet:word 64)item:=forall b len,YZ item b len ->w2n b+len<=w2n bs \/ (w2n arr+128<=w2n b/\w2n b+len<=w2n tx) \/w2n packet+96<=w2n b.
Lemma YiPy(s:S)h hp ws w item next:YbX s h ws item ->YbX s hp w next ->next=item.
Proof.
intros(Key& (_&At) &_&_&B' &W' &S' &T') (K& (_&Slot) &_&_&B&W&St&T).
rewrite K in Key;injection Key as<-.
rewrite Slot in At;injection At as Same.
pose proof(YqV s h item(conj B'(conj W'(conj S'(YJz _ _ _ _ _ _ T')))))as X.
pose proof(YqV s hp next(conj B(conj W(conj St(YJz _ _ _ _ _ _ T)))))as Y.
rewrite Same in Y;rewrite X in Y;exact(eq_sym Y).
Qed.
Lemma YiPz(bs arr tx packet hp:word 64)item next:88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->w2n packet+96<=w2n hp ->YpP hp item next ->YmP bs arr tx packet item ->YmP bs arr tx packet next.
Proof.
intros L A B C D Step Old c k Seg.
assert(Block:YV bs(w2n arr+128-w2n bs)c k).
{ apply Step;try lia;[|exact Seg].
intros b len Part;specialize(Old b len Part);unfold YV;lia. }
assert(Tx:YV tx(w2n packet+96-w2n tx)c k).
{ apply Step;try lia;[|exact Seg].
intros b len Part;specialize(Old b len Part);unfold YV;lia. }
unfold YV in*;lia.
Qed.
Theorem YiQ0(start sys head:S)lower bs arr tx packet:mapped head ->88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->YdW start sys bs arr ->
(exists w q,YaC sys w q/\YbX head tx w q) ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->exists ws item,YaC x ws item) ->YiPx head lower packet ->forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->forall ws item,YaC x ws item ->YmP bs arr tx packet item.
Proof.
intros M L A B C(h&world&old&_&_&Witness&_&Layout)
(w0&q& (top&_&_&_&Base&First) &Second)Ready Grow x Pr.
induction Pr as[|a b P IH On Step];intros Again Lt.
- intros w next(hp&_&_&_&_&New).
rewrite(YiPy head tx hp w0 w q next Second New).
pose proof(YiPy sys h top world w0 old q Witness First)as E;subst q.
intros c k Seg;destruct(Layout c k Seg)as[Low|[High _]];[now left|right;left].
exact(conj High(proj2(proj2(Yk3 head tx w0 old Base Second c k(or_intror Seg))))).
- pose proof(evaluate_clock _ _ _ _ Step)as Time;change(clock b<=clock a-1)in Time.
specialize(IH On ltac:(lia)).
destruct(Ready a P On ltac:(lia))as(ws&item&Cache).
intros w next New.
pose proof Cache as(hp&Ptr&_&_&_&K&_).
pose proof New as(_&_&_&_&_&Kw&_).
pose proof(path_mapped _ _ _ _ M(Yck head a P))as Ma.
pose proof(Yar _ _(proj1 ws_pointer_after_init) (YU,dec_clock a) (proj1 Ma)eq_refl _ _ Step)as Eq.
change(FLOOKUP(globals b)(strlit "ws")=FLOOKUP(globals a)(strlit "ws"))in Eq.
rewrite Eq,K in Kw;injection Kw as<-.
destruct(classic(Y7f a b ws(Yx item)))as[Change|Same].
+destruct(Grow a b P On Step Again Lt hp ws item next Ptr Cache New Change)as(Fit&Carry).
exact(YiPz bs arr tx packet hp item next L A B C Fit Carry(IH ws item Cache)).
+pose proof(YgxO a b ws item next Cache New Same)as E;subst next.
exact(IH ws item Cache).
Qed.
End Qr4.
Module QCJ.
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
Import QcI Qn7 Qbd QcK QY QT Qag QU QoY Qax Qan QZ QdA Q64 QND QaZ Qd6 QQ Qa9 Qai Qaf QJ QaV Qac QeT Qn0 Qaa Qbh QaR Qaq QC7 Qas QG Qne Qc29 QaD0 QbN Qae Qa3 Qbq Qcj QcF.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.
Lemma YiQ1:keeps_key(strlit "ws")Ynm YoN=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate guestAst.
Lemma YiQ2 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns:word 64->N->Prop)property:Y7 s bs tx msg fence first owns ->Yyy s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->w2n msg+176<=w2n packet ->owns packet bytes ->memaddrs t=memaddrs s ->be t=be s ->
(forall h,Yo s h ->forall a,w2n a+8<=w2n h ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->Yuq s bs property ->Yuq t bs property.
Proof.
intros Runtime(hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&_)After Own Dom Byte WriteAll R0.
pose proof Runtime as(h&os&fs&ws&Ptr&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tr&Warm&Gr&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(WriteAll hp H)as Write.
assert(Frame:forall a,Yh8 bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a[BB|[TT|[Msg| (r&b&size&I&Seg&Cell)]]];apply Write;unfold YB in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(Ycw s hp _ _ _ _ Live Base Wide b size Seg)as(_&_&End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b size Own Seg)as Ext;unfold YV in Ext;destruct Ext;[right|left];lia. }
assert(BoEq:old=os).
{ apply(Yhx s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(YaR t bs)(block_rows++[YaF])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(YiG _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaB t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(YfL s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
intros top other Bt Rt.
pose proof(YuK t top hp bs _ other old Bt BlT Rt ReadyT)as ->.
exact(R0 hp old B(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))).
Qed.
Theorem YiQ3(start s t:state 64 HostMemory.HostMemory)lower rv bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(owns:word 64->N->Prop):w2n YG<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YoN s ->Ya s(strlit "out")packet ->evaluate(YoN,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y7 s bs tx msg fence first owns ->Yyy s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->YdW start s bs arr ->
(forall hp world item,Yo s hp ->YbX s hp world item ->forall b len,YZ item b len ->~YB b len(packet+n2w 40)%w) ->YdW start t bs arr.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own(h&world&item&Ptr&Work&Cache&Place&Gap)Apart.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:YtC hp).
{ unfold YtC;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhRa start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top&Top&AlTop&Span&Dom&Byte&Names&Write).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(Yk3 s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Early:forall a,w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a Small;apply Write;[lia|intros ->;rewrite Yq in Small by(pose proof(w2n_lt hp);lia);lia]. }
exists top,world,item;refine(conj Top(conj Work(conj _(conj _ _)))).
- refine(Yiz s t hp top world item Cache(proj1 Span)_ Dom Byte _).
+exact(Yar _ _(proj1 decoder_keeps_ws)(YoN,s)
(YP _ _(proj1 M)_ _ Site)YiQ1 _ t Done).
+intros b len a Reg Cell;specialize(Fit b len Reg).
destruct Reg as[(-> & ->)|Seg];[apply Early;unfold YB in Cell;lia|].
apply Write;[unfold YB in Cell;lia|intros E;subst a;exact(Apart hp world item H Cache b len Seg Cell)].
- exists lo,hi;split;[exact Min|].
apply(Yrr s t world bs lo hi(Yx item)Forest Eq Room).
intros a L R;apply Early;lia.
- intros b len Seg;destruct(Gap b len Seg)as[EarlySeg|[Late Sep]];[now left|right;split;[exact Late|]].
refine(YiQ2 s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns _ Tables Catalog Msg Own Dom Byte _ Sep).
intros h Ptr a Small Away.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
apply Write;[exact Small|intros ->;rewrite Yq in Away by(pose proof(w2n_lt hp);lia);lia].
Qed.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Definition YiQ4(start sys:state 64 HostMemory.HostMemory)bs arr:=exists before mark packet,reached body sys Yfb before/\
Ya before(strlit "out")packet/\evaluate(Ybm,before)=(None,mark) /\
YdW start mark bs arr/\
forall hp world item,Yo mark hp ->YbX mark hp world item ->forall b len,YZ item b len ->~YB b len(packet+n2w 40)%w.
Theorem YiQ5(start sys fin:state 64 HostMemory.HostMemory)rv lower bs pl rows n bo arr cell:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->YPR sys fin rv bs pl rows n bo arr cell ->YiQ4 start sys bs arr ->YdW start fin bs arr.
Proof.
intros M Base U P Root Run Cut Sponge Merge(u&v&out&Ru&Out&Ev&Cache&Apart).
destruct Merge as(before&mark&last&packet&tx&log&buf&directory&floor&msg&fence&tab&stop&At&Packet&Inc&Mark&RetFrame&Geo&J&Early&Room&Ext&Rows&Output&Keep&Gr&Safe).
assert(u=before)by exact(YGo sys u before(YP _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in Ev;injection Ev as<-.
unfold Ya in Out;rewrite Packet in Out;injection Out as<-.
assert(Visit:reached body sys YoN mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(YhL _ _ _ _ Inc);exact Packet).
pose proof(YaO _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
change(YdW start(Yl fin)bs arr);rewrite RetFrame.
exact(YiQ3 start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _
Sponge M Base U P(Yn _ _ _ _ _ _ Root Visit)OutM Mark ltac:(lia)Gr Safe Room Ext(or_intror(conj eq_refl eq_refl))Cache Apart).
Qed.
End QCJ.
Module QGx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QhH Qpp Qxf QoY QZ Qvv Qb8 Qac Qb9 Qn0 QN Qaq Qas Qkm QsS Qae Qcj QcF QcI Qr4 Qpf Qc90 Qfm QeT QCJ Qag QbnE Qne QaD0 QbN QU QT QJ QND Qboj QyY Qck Qaf QY Qn7 Qa3 Qaa.
Open Scope N_scope.
Import Ast.
Import HostMemory.
Import lemmas.
Local Opaque guestAst Yh.
 
Definition Ydz(arr:word 64):word 64:=n2w(w2n arr-48).
Lemma YiQ6(arr:word 64):48<=w2n arr ->w2n(Ydz arr)+176=w2n arr+128.
Proof.
intros A;unfold Ydz;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt arr);lia);lia.
Qed.
Lemma YiQ7(s:state 64 HostMemory.HostMemory)ws item bs arr tx packet:88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->YaC s ws item ->Ycf s ws bs ->YmP bs arr tx packet item ->Yg9 s ws bs(n2w 88) (Ydz arr) (YdF(Ydz arr)item)item/\
(forall b len,YdF(Ydz arr)item b len ->YV b len packet 96).
Proof.
intros L A B C(h&Ptr&_&_&Base&W&Slot&Size&Older&Ready)Place Bands.
pose proof(YiQ6 arr ltac:(lia))as Cut.
unfold sourceBase in Base.
split.
- refine(conj _(conj Place(conj Slot(conj Size(conj Older(conj(ex_intro _ h Ready)(conj _ _))))))).
+change(w2n(n2w 88:word 64))with 88;lia.
+intros c k Seg.
pose proof(YIN s h item c k(YaQ s h item Ready)Seg)as Span.
specialize(Bands c k Seg);change(w2n(n2w 88:word 64))with 88;lia.
+exact(fun _ _ J=>J).
- intros c k(Seg&High);specialize(Bands c k Seg);unfold YV;lia.
Qed.
Lemma YiQ8 {F}(s t:state 64 F)ws bs pl msg X item:YaC s ws item ->memaddrs t=memaddrs s ->be t=be s ->Yb9 X s t ->(forall a,w2n ws+24<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) ->Yg9 s ws bs pl msg X item ->Yg9 t ws bs pl msg X item.
Proof.
intros(hp&_&_&_&_&_&_&_&_&Ready)Dom Byte Keep Early(PW&Placed& (D&Slot) &Size&Older& (h&L&W&Wide&Live) &Loc&High).
pose proof Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&bound&kinds&live&child&At&End&_).
unfold Yj in Slot;rewrite Slot in At;injection At as<-.
split;[exact PW|split].
- exists lo,hi;split;[exact Min|].
refine(Yrr s t ws bs lo hi _ Forest Slot Older _).
intros a A B;apply Early;lia.
- split;[split;[now rewrite Dom|unfold Yj;rewrite Early;[exact Slot|rewrite Yq by(pose proof(w2n_lt bs);lia);lia|rewrite Yq by(pose proof(w2n_lt bs);lia);lia]]|].
refine(conj Size(conj Older(conj _(conj Loc High)))).
exists h;refine(conj L(conj W(conj Wide _))).
refine(YfL s t h h _ _ _(table_lanes item)_ Live(N.le_refl _)W eq_refl Dom Byte _).
intros b len a J C.
pose proof(YIN s hp item b len(YaQ s hp item Ready)J)as Span.
destruct(Loc b len J)as[(P&E)|A].
+unfold YB in C;apply Early;lia.
+exact(Keep b len a(High b len(conj J A))C).
Qed.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
 
Theorem YiQ9(start sys before mark:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first packet:code sys=Yh ->YdW start sys bs arr ->reached body sys Yfb before ->Ya before(strlit "out")packet ->evaluate(Ybm,before)=(None,mark) ->88<=w2n bs ->w2n bs<=w2n arr ->w2n arr+128<=w2n tx ->w2n tx<=w2n packet ->w2n packet+96<=dimword 64 ->Ykw before bs pl rows n bo arr tx log builder msg fence first ->
(forall w q,YaC before w q ->YmP bs arr tx packet q) ->
(forall ws item,YaC before ws item ->Ycf before ws bs ->YmP bs arr tx packet item ->Yba start ws ->forall build mid,reached Ybm before YbB build ->Yl build=Yl before ->evaluate(YbB,build)=(None,mid) ->exists next,Yg9 mid ws bs(n2w 88) (Ydz arr)
(fun p k=>YV p k packet 96)next/\
forall en z ret,reached Ybm before(Yi guestFn_merge_tx_into_block)en ->Yl en=Yl mid ->evaluate(Yi guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->Yl mark=Yl z ->clock mark=clock z ->exists w hp old others region,region(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,YdF(Ydz arr)next c k ->region c k) /\
Yb9 region en z/\Yl w=Yl z/\YhE w hp region bs tx arr old others) ->YiQ4 start sys bs arr.
Proof.
intros M(_&world&q&_&Work& (Name&_) &_)At Out Inc L A B C End(ws&item&_&Place&Cache&_)Layout Merge.
pose proof Cache as(_&_&_&_&_&Key&_).
rewrite(proj2(Yal _ _(proj1 decoder_keeps_ws)body sys _ _ M system_keeps_cache_pointer At)),Name in Key.
injection Key as<-.
assert(Visit:reached body sys YoN mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(W:FLOOKUP(globals mark)(strlit "ws")=Some(ValWord world)).
{ rewrite(proj2(Yal _ _(proj1 decoder_keeps_ws)body sys _ _ M system_keeps_cache_pointer Visit));exact Name. }
specialize(Layout world item Cache).
destruct(Y4a before mark(YP _ _ M _ _ At)Inc)as(build&mid&en&z&ret&Br&Run&Fb&Er&Fe&Done&Fz&Time).
destruct(Merge world item Cache Place Layout Work build mid Br Fb Run)as(next&Data&Finish).
destruct(evaluate_invariants _ _ _ _ Run)as(Db&_&Bb&_).
assert(Dom:memaddrs mid=memaddrs before)by exact(eq_trans Db(f_equal(@memaddrs 64 HostMemory.HostMemory)Fb)).
assert(Byte:be mid=be before)by exact(eq_trans Bb(f_equal(@be 64 HostMemory.HostMemory)Fb)).
pose proof Data as(_&_&_&_&_&_&_&Gap).
pose proof(YwI mid world bs(n2w 88) (Ydz arr)_(YdF(Ydz arr)next)next Data(fun p k J _=>J))as Next.
destruct(Finish en z ret Er Fe Done Fz Time)as(w&hp&old&others&region&Early&Late&Keep&Fw&Top).
assert(Frame:Yb9 region mid mark).
{ intros c k a J K;exact(eq_trans(f_equal(fun x=>memory x a)Fz)(eq_trans(Keep c k a J K)(f_equal(fun x=>memory x a)Fe))). }
destruct(evaluate_invariants _ _ _ _ Inc)as(D&_&E&_).
assert(Min:88<=w2n(n2w 88:word 64))by(change(w2n(n2w 88:word 64))with 88;lia).
exists before,mark,packet;refine(conj At(conj Out(conj Inc _))).
exact(YhdQ start mid mark w bs(n2w 88) (Ydz arr)tx arr hp old others region world next packet
Min ltac:(rewrite YiQ6 by lia;lia)ltac:(lia)End Work W
Next
Gap Early Late(eq_trans D(eq_sym Dom))(eq_trans E(eq_sym Byte))Frame(eq_trans Fw(eq_sym Fz))Top).
Qed.
End QGx.
Module QcTs.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QUt QcTq QY Qas Qb8w Qvv QaI QsT Qc52 Qt6 Qcj Qb9 Qkm QGx Qxf Qc8i QQ QG QJ Qu4 Qea Qac Qa3 QN QT.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Lemma YiQA {F}(s:state 64 F)hp(owns:word 64->N->Prop)bs tx arr old others prior:YhE s hp(fun b n=>owns b n \/Ydp prior b n)bs tx arr old others ->owns bs 80 ->owns tx 72 ->
(forall r,List.In r prior ->YaB s hp r/\Yaw owns r/\Yaw(YCl bs arr)r) ->
(forall r q,List.In r prior ->List.In q prior ->Yx r<>Yx q ->Yaw(YZ r)q) ->exists peers,YhE s hp owns bs tx arr old peers/\
(forall r,List.In r others ->List.In r peers) /\
(forall r,List.In r prior ->Yau r=32 ->List.In r peers).
Proof.
intros(H&A&Max&Bs&Ts&Old&Fresh&Ready&Group&ND&Gap&Bounds&K&L&T&_)OB OT Good Pair.
destruct(YhWA s hp owns(old++others)prior Group ND(fun r I _=>conj(YaQ s hp r(proj1(Good r I)))(proj1(proj2(Good r I))))Pair)as(xs&All&Unique&Sub&Cover).
exists(others++xs);split.
- unfold YhE;rewrite !app_assoc.
refine(conj H(conj A(conj Max(conj Bs(conj Ts(conj Old(conj _(conj Ready(conj All(conj Unique _)))))))))).
+intros spec I;destruct(Fresh spec I)as(q&J&Row).
exists q;split;[apply in_or_app;now left|exact Row].
+split.
*intros r I;apply in_app_or in I as[J|J];[exact(Gap r J)|exact(proj2(proj2(Good r(proj1(Sub r J))))) ].
*exact(conj(fun b n O=>Bounds b n(or_introl O))(conj K(conj L(conj T(conj OB OT))))).
- split;[intros r I;apply in_or_app;now left|].
intros r I Width.
destruct(Cover(Yx r)(ex_intro _ r(conj I(conj eq_refl Width))))as(q&J&Eq&_).
assert(Same:q=r).
{ exact(Ya8 s hp hp q r(YaQ s hp q(proj1(Good q(proj1(Sub q J)))))
(YaQ s hp r(proj1(Good r I)))Eq). }
subst q;apply in_or_app;now right.
Qed.
Import QaQ Qc59 Qb8w Qkm Qc8i QGx.
Theorem YiQB {F}(initial s z:state 64 F)ret hp bs tx arr old others hp0 outer sources next:let region:=merge_protected bs tx(YdF(Ydz arr)next)in
mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)s ->YhE s hp region bs tx arr old others ->Yia s tx hp0 outer sources ->
(forall v,Yf8 sources v ->Y1y others v) ->YtO s hp bs tx old others ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->Yb1 s tx ->evaluate(Yi guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists w h rows peers R,R(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,YdF(Ydz arr)next c k ->R c k) /\
Yb9 R s z/\Yl w=Yl z/\YhE w h R bs tx arr rows peers.
Proof.
intros region M At Top Directory Members Prior Floor Fields Run.
pose proof(Fields(Build_record_table 32 20 24 8) (Yx outer)ltac:(cbn;tauto) (proj2(proj1(proj2 Directory))))as Bound.
destruct(YhcD initial s z ret hp region bs tx arr old others hp0 outer sources
M At Top Directory Members Prior Floor ltac:(lia)Run)as(Keep&w&h&rows&peers&Frame&Final).
exists w,h,rows,peers,region.
split;[right;left;split;reflexivity|split;[intros c k J;right;now right|]].
exact(conj Keep(conj Frame Final)).
Qed.
Theorem YiQC {F}(initial s z:state 64 F)ret hp bs tx arr old others hp0 outer sources next(prev:state 64 F)h0 previous prior br:let region:=merge_protected bs tx(YdF(Ydz arr)next)in
mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)s ->YhE s hp(fun b n=>region b n \/Ydp prior b n)bs tx arr old others ->Yia s tx hp0 outer sources ->
(forall v,Yf8 sources v ->Y1y others v) ->YtO prev h0 bs tx previous prior ->Yj prev bs 32=panSem.Word(Yx br) ->Yj s bs 32=Yj prev bs 32 ->List.In br previous ->YaB prev h0 br ->
(forall r,List.In r old ->Yx r=Yx br ->r=br) ->w2n h0<=w2n hp ->memaddrs s=memaddrs prev ->be s=be prev ->Yb9(YZ br)prev s ->
(forall r,List.In r prior ->YaB prev h0 r/\Yb9(YZ r)prev s/\
Yaw region r/\Yaw(YCl bs arr)r) ->
(forall r q,List.In r prior ->List.In q prior ->Yx r<>Yx q ->Yaw(YZ r)q) ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->Yb1 s tx ->evaluate(Yi guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists w h rows peers R,R(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,YdF(Ydz arr)next c k ->R c k) /\
Yb9 R s z/\Yl w=Yl z/\YhE w h R bs tx arr rows peers.
Proof.
intros region M At Top Directory Members Prior Slot Field I Ready Unique Grow Dom Byte Keep Carry Pair Floor Fields Run.
assert(Good:forall r,List.In r prior ->YaB s hp r/\Yaw region r/\Yaw(YCl bs arr)r).
{ intros r J;destruct(Carry r J)as((Base&Key&Stride&Contents) &Same&Rest).
split;[|exact Rest].
refine(conj Base(conj Key(conj Stride _))).
exact(YfL prev s h0 hp _ _ _(table_lanes r)_ Contents Grow Key eq_refl Dom Byte Same). }
destruct(YiQA s hp region bs tx arr old others prior Top(or_introl(or_introl(conj eq_refl eq_refl)))(or_introl(or_intror(conj eq_refl eq_refl)))Good Pair)as(peers&Final&New&Old).
refine(YiQB initial s z ret hp bs tx arr old peers hp0 outer sources next
M At Final Directory _ _ Floor Fields Run).
- intros v V;destruct(Members v V)as(q&J&E);exists q;exact(conj(New q J)E).
- refine(YiPw prev s h0 hp bs tx previous prior old peers br Prior Slot Field I Ready Unique Grow Dom Byte Keep _).
intros r J Width _ _;exact(conj(Old r J Width)(proj1(proj2(Carry r J)))).
Qed.
End QcTs.
Module QU8.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QUt QY Qas Qb8w QaH Qbc QmF QnH Qvv QaQ QMV Qb8E QaI.
Open Scope N_scope.
 
Definition Yzz {F}(s:state 64 F)bs v:=exists tab nodes next(i:word 64),Yj s bs 32=panSem.Word tab/\
Yan s tab 40 nodes/\Yan s tab 64 next/\
0<w2n i<w2n next/\Yft s nodes i 24(n2w 20*n2w 8)%w/\Yft s nodes i 8 v.
Lemma YiQD(P:table_instance->Prop) (xs:list table_instance):exists ys,forall q,List.In q ys<->List.In q xs/\P q.
Proof.
induction xs as[|r xs(ys&Y)].
- exists nil;intros q;cbn;tauto.
- destruct(classic(P r))as[Yes|No].
+exists(r::ys);intros q;cbn;rewrite Y;split.
*intros[<-|[I Q]];auto.
*intros([E|I] &Q);auto.
+exists ys;intros q;rewrite Y;cbn;split;[tauto|].
intros([<-|I] &Q);[contradiction|auto].
Qed.
Theorem YiQE {F}(s:state 64 F)hp owns bs tx arr old others later:YhE s hp owns bs tx arr old others ->YtO s hp bs later old others ->exists prior,YtO s hp bs later old prior/\
(forall q,List.In q prior ->List.In q others/\Yau q=32/\
YaB s hp q/\Yzz s bs(Yx q)) /\
(forall q,List.In q prior ->Yaw owns q/\Yaw(YCl bs arr)q) /\
(forall r q,List.In r prior ->List.In q prior ->Yx r<>Yx q ->Yaw(YZ r)q).
Proof.
intros(_&_&_&_&_&_&_&_&Group&_&Gap&_)Prior.
destruct(YiQD(fun q=>Yau q=32/\YaB s hp q/\
Yzz s bs(Yx q))others)as(prior&Pick).
exists prior;split.
- intros bw Slot;destruct(Prior bw Slot)as((nodes&next&Ns&Nx&Targets) &Links).
split;[|exact Links].
exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i v Index Tag Value.
destruct(Targets i v Index Tag Value)as((q&I&Addr&Width&Ready) &Low).
split;[|exact Low];exists q;split;[|auto].
apply Pick;refine(conj I(conj Width(conj Ready _))).
rewrite Addr;exists bw,nodes,next,i;auto 8.
- split;[intros q;apply Pick|split].
+intros q I;apply Pick in I.
pose proof(in_or_app old others q(or_intror(proj1 I)))as J.
exact(conj(proj2(proj1 Group q J))(Gap q J)).
+intros r q I J E;apply Pick in I;apply Pick in J.
exact(proj2 Group q r(in_or_app _ _ _(or_intror(proj1 J)))
(in_or_app _ _ _(or_intror(proj1 I)))(fun Eq=>E(eq_sym Eq))).
Qed.
End QU8.
Module QcTt.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QUt QcTq QcTs QU8 QMV QaQ Qaq QY Qas Qb8w Qvv QaI QsT Qc52 Qt6 Qcj Qb9 Qkm QGx Qxf Qc8i QQ QG QJ Qu4 Qea Qac Qa3 QN QT.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Theorem YiQF {F}(initial s z:state 64 F)ret bs tx arr hp0 outer sources next(prev:state 64 F)h0 previous prior oldTx oldOwn:let region:=merge_protected bs tx(YdF(Ydz arr)next)in
mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)s ->YhE prev h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->YtO prev h0 bs tx previous prior ->Yj s bs 32=Yj prev bs 32 ->memaddrs s=memaddrs prev ->be s=be prev ->
(forall br,List.In br previous ->Yj prev bs 32=panSem.Word(Yx br) ->Yb9(YZ br)prev s) ->
(forall q,List.In q prior ->Yau q=32 ->YaB prev h0 q ->Yzz prev bs(Yx q) ->Yb9(YZ q)prev s/\Yaw(YdF(Ydz arr)next)q) ->
(forall targets,(forall q,List.In q targets ->List.In q prior/\Yau q=32/\
YaB prev h0 q/\Yzz prev bs(Yx q)) ->exists hp old others,YhE s hp(fun b n=>region b n \/Ydp targets b n)bs tx arr old others/\
(forall v,Yf8 sources v ->Y1y others v)) ->Yia s tx hp0 outer sources ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->Yb1 s tx ->evaluate(Yi guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists w h rows peers R,R(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,YdF(Ydz arr)next c k ->R c k) /\
Yb9 R s z/\Yl w=Yl z/\YhE w h R bs tx arr rows peers.
Proof.
intros region M At Prev Prefix Limit Registry Field Dom Byte Outer Targets Group Directory Floor Fields Run.
destruct(YiQE prev h0 oldOwn bs oldTx arr previous prior tx Prev Registry)as(xs&Pr&Sub&Avoid&Pair).
destruct(Group xs Sub)as(hp&old&others&Top&Members).
pose proof Prev as(_&_&_&_&_&Rows&_&R&_&_&_&_&_&_&_&OB&_).
destruct(Yzr _ _ _ Rows(Build_record_table 32 20 24 32)ltac:(cbn;tauto))as(br&I& (_&Slot) &_).
change(Yj prev bs 32=panSem.Word(Yx br))in Slot.
pose proof(Outer br I Slot)as Keep.
pose proof Top as(_&_&_&_&_&_&_&Fresh&_&_&_&Bounds&_&_&_&_&OT).
destruct(Bounds tx 72 OT)as(_&_&End).
assert(Grow:w2n h0<=w2n hp)by lia.
refine(YiQC initial s z ret hp bs tx arr old others hp0 outer sources next prev h0 previous xs br
M At Top Directory Members Pr Slot Field I(R br I)_ Grow Dom Byte Keep _ Pair Floor Fields Run).
- intros r J Eq.
refine(Ya8 s hp hp r br(YaQ s hp r(Fresh r J))
(YaQ s hp br _)Eq).
destruct(R br I)as(Base&Key&Stride&Contents).
refine(conj Base(conj Key(conj Stride _))).
exact(YfL prev s h0 hp _ _ _(table_lanes br)_ Contents Grow Key eq_refl Dom Byte Keep).
- intros q J;destruct(Sub q J)as(InQ&Width&Ready&Target).
destruct(Targets q InQ Width Ready Target)as(Same&High).
destruct(Avoid q J)as(Low&Gap).
refine(conj Ready(conj Same(conj _ Gap))).
intros b n c k[[(-> & ->)|(-> & ->)]|[(-> & ->)|Hi]]Seg.
+exact(Low bs 80 c k OB Seg).
+destruct Ready as(Base&Key&Stride&Contents).
destruct(Yhi prev h0 _ _ _ _ Contents Base Stride c k Seg)as(_&_&Bound).
right;lia.
+exact(Low _ _ c k Prefix Seg).
+exact(High _ _ c k Hi Seg).
Qed.
End QcTt.
Module Q3E.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import asm.
Import Parameters.
Import QaA Qfo Qbd Qar QA8 QY QT QNT QbF QGl Qt6 QboE Qc8i QMV Qvv Qa9 Qb9 QAx QBn QeJ QjH QaI QaR QN QSh Qas Qaz Qvx QyD QsT Qb8w QsS Qae Qea Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import Qc8w QUt QcTq QcTs QU8 QMV QaQ Qaq QY Qas Qb8w Qvv QaI QsT Qc52 Qt6 Qcj Qb9 Qkm QGx Qxf Qc8i QQ QG QJ Qu4 Qea Qac Qa3 QN QT QcTt Qb8E.
 
Definition YiQG(h:word 64)previous(oldOwn:word 64->N->Prop)b k:=w2n h<=w2n b \/oldOwn b k \/exists r,List.In r previous/\YZ r b k.
Lemma YiQH {F}(prev:state 64 F)h oldOwn bs oldTx arr previous prior q:YhE prev h oldOwn bs oldTx arr previous prior ->List.In q prior ->YaB prev h q ->Yaw(YiQG h previous oldOwn)q.
Proof.
intros(_&_&_&_&_&_&_&_&Group&ND&_)J Ready b n c k[Late|[Own|(r&I&Seg)]]S.
- destruct Ready as(Base&Key&Stride&Contents).
destruct(Yhi prev h _ _ _ _ Contents Base Stride c k S)as(_&_&End).
right;lia.
- exact(proj2(proj1 Group q(in_or_app _ _ _(or_intror J)))b n c k Own S).
- exact(proj2 Group q r(in_or_app _ _ _(or_intror J))(in_or_app _ _ _(or_introl I))
(fun Eq=>Yf2W previous prior r q ND I J(eq_sym Eq))b n c k Seg S).
Qed.
Theorem YiQI {F}(initial start s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X next(prev:state 64 F)h0 previous prior oldTx oldOwn:let owns:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let bytes:=w2n stop-w2n packet in
mapped initial ->reached QG.entry_call initial(Yi guestFn_merge_tx_into_block)s ->YhE prev h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->YtO prev h0 bs tx previous prior ->Yj s bs 32=Yj prev bs 32 ->memaddrs s=memaddrs prev ->be s=be prev ->
(forall br,List.In br previous ->Yj prev bs 32=panSem.Word(Yx br) ->Yb9(YZ br)prev s) ->
(forall q,List.In q prior ->Yau q=32 ->YaB prev h0 q ->Yzz prev bs(Yx q) ->Yb9(YZ q)prev s) ->
(forall q,List.In q prior ->YaB prev h0 q ->Yaw(YdF(Ydz arr)next)q) ->
(forall h old,List.Forall2(YaR s bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB s h r) ->forall r,List.In r old ->forall b k,YZ r b k ->YiQG h0 previous oldOwn b k) ->Yia s tx hp0 outer sources ->YdP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlE X s dir packet) ->Ydn s bs tx buf arr msg owns X ->YqK start s bs tx sources ->YlX s bs bo buf(Ydp sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->YeZ s bs arr ->Yb1 s tx ->YhN s hp0 sources X ->
(forall r,List.In r sources ->w2n tx+72<=w2n(Yx r)) ->
(forall r q,List.In r sources ->List.In q sources ->Yx r<>Yx q ->Yaw(YZ r)q) ->Y7 s bs tx msg fence first(YdF(Ydz arr)next) ->
(forall r,List.In r sources ->Yau r=32 ->Yaw(YdF(Ydz arr)next)r) ->evaluate(Yi guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists w h finalRows peers R,R(n2w 88:word 64)(w2n bs+80-88) /\
(forall c k,YdF(Ydz arr)next c k ->R c k) /\
Yb9 R s z/\Yl w=Yl z/\YhE w h R bs tx arr finalRows peers.
Proof.
intros owns bytes M At Prev Prefix Limit Registry Field Dom Byte Outer Targets High Blocks Directory
Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep Run.
refine(YiQF initial s z ret bs tx arr hp0 outer sources next prev h0 previous prior oldTx oldOwn
M At Prev Prefix Limit Registry Field Dom Byte Outer _ _ Directory Floor Fields Run).
- intros q I W Ready Target;split;[exact(Targets q I W Ready Target)|].
exact(High q I Ready).
- intros targets Pick.
refine(YhdC start s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources X(YdF(Ydz arr)next)(Ydp targets)Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields R Floor Pair Extra Sep _ _).
+intros b k(q&J&W&Seg).
destruct(Pick q J)as(_&_& (Base&Key&Stride&Contents) &_).
destruct(Yhi prev h0 _ _ _ _ Contents Base Stride b k Seg)as(A&B&C);lia.
+intros h old O D r I b k c l(q&J&W&Seg)S.
destruct(Pick q J)as(InQ&_&Ready&_).
destruct(YiQH prev h0 oldOwn bs oldTx arr previous prior q Prev InQ Ready c l b k(Blocks h old O D r I c l S)Seg)as[A|B];[now right|now left].
Qed.
End Q3E.
Module QO2.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import alignment.
Import lemmas.
Import extra.
Import Qbd QY QMV Qa9 QDd QAx QWM QN QSh Qas QboF QaQ Qcj Qkm Qdo QBa Qb9.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Lemma YiQJ {F}(z sys:state 64 F)bs tx h rows:List.Forall2(YaR z bs)(block_rows++[YaF])rows ->
(forall r,List.In r rows ->YaB z h r) ->
(forall i,i<=72 ->Yj sys bs i=Yj z bs i) ->
(forall r,List.In r rows ->Yb9(YZ r)z sys) ->account_snapshot z sys bs tx.
Proof.
intros Rows Ready Slot Keep;split.
- intros spec J origin hp r R Name Old.
split;[rewrite Slot;[exact Name|pose proof(Yh2D spec J);lia]|].
destruct(Yzr _ _ _ Rows spec(in_or_app _ _ _(or_introl J)))as(q&I& (_&Field) &_).
rewrite Name in Field;injection Field as Addr.
assert(r=q).
{ symmetry;refine(YFX origin z hp h r q(YaQ origin hp r R)
(YaQ z h q(Ready q I))(eq_sym Addr)_).
intros a C;exact(Old _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;intros b k a Seg Cell;exact(eq_trans(Keep q I b k a Seg Cell)(Old b k a Seg Cell)).
- intros X Prev hp r R Name b len Seg Early.
destruct(Yzr _ _ _ Rows YaF ltac:(apply in_or_app;right;now left))as(q&I& (_&Field) &_).
change(Yj z bs 72=panSem.Word(Yx q))in Field.
rewrite Slot,Field in Name by lia;injection Name as Addr.
assert(r=q).
{ refine(YFX z sys h hp q r(YaQ z h q(Ready q I))R(eq_sym Addr)_).
intros a C;exact(Keep q I _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;exact(Prev h q(YaQ z h q(Ready q I))Field b len Seg Early).
Qed.
Lemma Y6U {F}(z t:state 64 F)bs tx h rows:List.Forall2(YaR z bs)(block_rows++[YaF])rows ->
(forall r,List.In r rows ->YaB z h r) ->account_snapshot z t bs tx ->forall hp old,List.Forall2(YaR t bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB t hp r) ->forall r,List.In r old ->forall b k,YZ r b k ->w2n b<w2n tx ->exists r0,List.In r0 rows/\YZ r0 b k.
Proof.
intros Rows Ready(Snap&Mark)hp old Final End r I b k Seg Early.
destruct(YhTM _ _ _ _ Final I)as(spec&J& (_&Slot) &_).
destruct(Yzr _ _ _ Rows spec J)as(q&Q& (_&Name) &_).
apply in_app_or in J as[J|[<-|[]]].
- destruct(Snap spec J z h q(Ready q Q)Name(fun _ _ _ _ _=>eq_refl))as(Same&Keep).
rewrite Slot in Same;injection Same as E.
assert(r=q).
{ refine(YFX z t h hp q r(YaQ z h q(Ready q Q))
(YaQ t hp r(End r I))E _).
intros a C;exact(Keep _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;exists q;auto.
- refine(Mark(fun c len=>exists r0,List.In r0 rows/\YZ r0 c len)_ hp r(YaQ t hp r(End r I))Slot b k Seg Early).
intros ht u U Bind c len Piece _.
change(Yj z bs 72=panSem.Word(Yx q))in Name.
rewrite Name in Bind;injection Bind as Addr.
assert(q=u)by exact(Ya8 z h ht q u(YaQ z h q(Ready q Q))U Addr).
subst u;exists q;auto.
Qed.
End QO2.
Module Qsj.
Import HostMemory.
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
Import lemmas.
Import Parameters.
Import QcI Qbd Qvv Qa9 Q3E Qvm QO2 Qdo QN Qas Qa3.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition target_clear(sys:S)bs tx arr q:=
(forall c len,YZ q c len ->w2n bs+80<=w2n c/\24<=len/\w2n c+len<=w2n tx) /\
Yaw(YCl bs arr)q/\
(exists w prev,YaC sys w prev/\Yaw(YZ prev)q) /\
(forall u,account_snapshot sys u bs tx ->forall hp old,List.Forall2(YaR u bs)(block_rows++[YaF])old ->
(forall r,List.In r old ->YaB u hp r) ->forall r,List.In r old ->Yaw(YZ r)q).
Theorem YRy(z sys:S)h oldOwn bs oldTx arr previous prior tx w prev q:YhE z h oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->YaC sys w prev ->(forall b k,YxS bs prev b k ->oldOwn b k) ->w2n h<=w2n tx ->account_snapshot z sys bs tx ->List.In q prior ->YaB z h q ->target_clear sys bs tx arr q.
Proof.
intros Top Prefix Live More End Seed I R.
pose proof Top as(_&_&_&_&_&Rows&_&Ready&_&_&Gap&_).
pose proof(YiQH z h oldOwn bs oldTx arr previous prior q Top I R)as Away.
assert(Span:forall c len,YZ q c len ->w2n bs+80<=w2n c/\24<=len/\w2n c+len<=w2n tx).
{ intros c len Seg;destruct R as(Base&_&Stride&Contents).
destruct(Yhi z h _ _ _ _ Contents Base Stride c len Seg)as(Beg&Size&Fit).
destruct(Away _ _ c len(or_intror(or_introl Prefix))Seg)as[A|B];change(w2n(n2w 88:word 64))with 88 in*;lia. }
split;[exact Span|split;[exact(Gap q(in_or_app _ _ _(or_intror I)))|split]].
- exists w,prev;split;[exact Live|].
intros b k c len Piece Seg.
destruct(N.lt_ge_cases(w2n bs)(w2n b+k))as[High|Low].
+exact(Away b k c len(or_intror(or_introl(More b k(conj Piece High))))Seg).
+left;pose proof(proj1(Span c len Seg));lia.
- intros u Step hp old O D r J b k c len Piece Seg.
apply(Away b k c len);[|exact Seg].
destruct(N.lt_ge_cases(w2n b)(w2n tx))as[Early|Late];[|left;lia].
right;right;exact(Y6U z u bs tx h previous Rows Ready(Ych z sys u bs tx Seed Step)hp old O D r J b k Piece Early).
Qed.
End Qsj.
Module QcTu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qeb Qez QT QNT QU QQ QFl QFo Qsj Qdo QN QSh Qas Qaz Qkm Qae Qea Qcj.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PriorInner.
Context(sys:S)(bs pl rows count bo arr tx log buf:word 64)(extra:word 64->N->Prop)(q:table_instance).
Local Abbreviation extended:= (fun b len=>extra b len \/YZ q b len).
Lemma target_mark_layout(s:S):target_clear sys bs tx arr q ->account_snapshot sys s bs tx ->Yb1 s tx ->Ycy bs pl rows count bo arr tx log buf extra s ->Ycy bs pl rows count bo arr tx log buf extended s.
Proof.
intros(Span&_&_&Block)Snap Tx(Active&Bounds&Apart).
split;[exact Active|split].
- intros hp Ptr b len[E|Seg];[exact(Bounds hp Ptr b len E)|].
pose proof Active as(h0&_&_&_&_&_&_&_&_&_&_&_&_&_&Range).
destruct Active as(h&old&fresh&H&_&_&_&Fit&_).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(proj1(Range bs 80(or_introl(or_introl(conj eq_refl eq_refl)))))as Low.
destruct(Span b len Seg)as(L&K&F);lia.
- intros hp old fresh Ptr Rows Fresh Group item I b len c k[E|Seg]Piece.
+exact(Apart hp old fresh Ptr Rows Fresh Group item I b len c k E Piece).
+apply in_app_or in I as[J|J].
*assert(Ready:forall r,List.In r old ->YaB s hp r)by(intros r R;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl R))))).
destruct(Block s Snap hp old Rows Ready item J c k b len Piece Seg)as[A|A];[now right|now left].
*destruct(YhTM _ _ _ _ Fresh J)as(spec&Member& (_&Slot) &_).
pose proof(Tx spec(Yx item)Member Slot)as Low.
pose proof(proj1(proj1 Group item(in_or_app _ _ _(or_intror J))))as Ready.
pose proof(Yt4 s hp item c k(YaQ s hp item Ready)Piece)as Above.
left;pose proof(Span b len Seg);lia.
Qed.
Context(cell directory:word 64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
End PriorInner.
End QcTu.
Module QcTv.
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
Import QgJ QbT Qez Qob QT QU Qan Qaj QQ Qcz QFl Q8x Q2O Q3D QRc QrH QFo Qab Qai QJ Qac Qsj QgF QcTu Qdo Qfc QgG Qaa QN Qaq Qas QG Qaz Qkm Qea.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import alignment.
Import lemmas.
Local Abbreviation YrY:= (Yi guestFn_get_code).
Theorem target_ext_code sys q input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_ext_code_of)s ->Ycy bs pl rows n bo arr tx log buf(YmS(Ype bs pl rows n bo arr tx log buf)addr)s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs<=floor ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 addr ->w2n addr+24<=dimword 64 ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->target_clear sys bs tx arr q ->account_snapshot sys s bs tx ->Yb1 s tx ->evaluate(Yi guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yb9(YZ q)s t.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Clear Snap Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
set(extra:=YmS(Ype bs pl rows n bo arr tx log buf)addr).
set(wide:=fun b len=>extra b len \/YZ q b len).
pose proof(target_mark_layout sys bs pl rows n bo arr tx log buf extra q s Clear Snap Floor Tables)as Full.
pose proof Clear as(Span&Gap&_).
assert(Q:query_owned wide addr).
{ destruct(YejJ(Ype bs pl rows n bo arr tx log buf)addr Al Fit)as(F&Covered).
split;[exact F|]. intros x X;destruct(Covered x X)as(b0&len&R&C).
exists b0,len;exact(conj(or_introl R)C). }
destruct(ordinary_account_return input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
wide nib addr a D(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Out Site)Account)Name ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros b0 len[[[_ Hi]|[-> ->]]|Seg];try pose proof(Span b0 len Seg);split;lia)Cell Buf ltac:(lia)U P
Full(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan)Q eq_refl Get TimeMid)as(Layout&Catalog&Keep).
destruct(YeS _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yh(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(eq_trans Exit(eq_trans Exit'(YjL _ _ _ _ Ret)))as Final.
pose proof(Yn _ _ _ _ _ _ Site CodeSite)as Hit.
destruct(Yo7 input ctxt s0 k out YrY code_entry D Out Hit)as(block&NameB&KeyB).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals code_entry)(strlit "bs")=Some(ValWord bs))in Bs;rewrite Bs in NameB;injection NameB as<-.
pose proof(Yvg input ctxt s0 k out YrY code_entry _ _ D Out Hit Bs KeyB)as Ord.
assert(Own:wide(YE bs)64)by(left;left;split;[apply active_key_region|lia]).
destruct(Yemp bs pl rows n bo arr tx log buf wide code_entry post v(path_mapped _ _ _ _ Mo Hit)Layout Own KeyB ltac:(lia)ltac:(lia)CodeRun)as(_&Words).
intros c len x Seg CellX.
change(memory(Yl t)x=memory s x);rewrite Final.
refine(eq_trans(Words c len x(or_intror Seg)CellX _) (Keep c len x(or_intror Seg)CellX)).
destruct(Gap(YE bs) (Yc6(YE bs)arr)c len(conj eq_refl eq_refl)Seg);unfold Yc6 in*;unfold YB in CellX;lia.
Qed.
End QcTv.
Module QcTw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qb3 Qbd Qar Qez QY QT QU QZ Qcm Qb2w QQ Qa9 QFl Qbs Qb9 QDd QcTk QBa Qdo QaI QN Qaq Qas QaQ Qae Qbq QaW Qcp Qcj Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (Ydo(Ybq bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma YiQK(s t:state 64 F) (in_block:bool)row tab key value ret:Ycy bs pl rows count bo arr tx log buf extra s ->Yax s ->
(in_block=true ->row=YaF) ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycz key(record_key_size row)a ->exists b len,extra b len/\YB b len a) ->evaluate(Yi guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->account_snapshot s t bs tx.
Proof.
intros((hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds) &Ext&Apart)Links BlockOnly Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:Yc1 s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A).
split;[exact(YaQ s hp r R)|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp)by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,Ycz key(record_key_size row)a ->exists b len,combined b len/\YB b len a)by(intros a Q;destruct(Covered a Q)as(b&len&E&C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[YaF]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaR s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybn _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybn _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. pose proof Unique as ND;rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yx item))by(congruence).
destruct(Links bs tx Bs Ts)as(Floor&Fields&hb&br&Pb&Sb&Rb&Wb).
unfold Yo in Pb;rewrite H in Pb;injection Pb as<-.
assert(Live:YaP s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(Ya8 s hp hp item br Ready(proj1 Rb));pose proof(proj2 Sb);change(Yj s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as<-.
assert(E:item=r)by(apply(Ya8 s hp hp item r Ready(proj1 Tr));congruence).
now subst item. }
destruct(YeoM s t hp combined pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])ltac:(rewrite Size;exact Fit)H Al Limit Live Full Run)as(stop&a&P&Align&Span&Origin&New&Kept&Keep).
assert(W:forall b len x,combined b len ->YB b len x ->memory t x=memory s x)by(intros;apply(Keep b len x);[left;assumption|assumption]).
assert(Peer:forall q,List.In q(old++fresh) ->q<>item ->forall b len x,YZ q b len ->YB b len x ->memory t x=memory s x).
{ intros q I NE b len x Seg C;apply(Keep b len x);[|exact C]. right;exists q;split;[|exact Seg].
rewrite ListEq,in_app_iff in I;apply in_or_app;destruct I as[I|[Eq|I]];congruence||auto. }
assert(Ready:forall q,List.In q(old++fresh) ->Ybd s hp q).
{ intros q I;rewrite ListEq in I;exact(proj1(proj1 Full q I)). }
assert(End:w2n bs+80<dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Slots:forall i,i<=72 ->Yj t bs i=Yj s bs i).
{ intros i Low;unfold Yj;apply(W bs 80);[left;left;left;auto|].
unfold YB;rewrite Yq by lia;lia. }
destruct in_block.
- specialize(BlockOnly eq_refl);subst row;unfold owner in Slot.
change(Yj s bs 72=Word tab)in Slot.
assert(SlotI:Yj s bs 72=Word(Yx item))by congruence.
split.
+refine(YiPK s t bs tx hp old fresh[]Block Tx Ready _ End _).
*now rewrite app_nil_r.
*intros b len x[(-> & ->)|[(-> & ->)|(q&I&Ne&_&Seg)]]Cell.
-- exact(W bs 80 x(or_introl(or_introl(or_introl(conj eq_refl eq_refl))))Cell).
-- exact(W tx 72 x(or_introl(or_intror(conj eq_refl eq_refl)))Cell).
-- refine(Peer q I _ b len x Seg Cell).
intro Eq;subst q;apply Ne;change(Yx item=theWord(Yj s bs 72));now rewrite SlotI.
+refine(YiPD s t bs tx hp stop item(YdD item a) (proj1 Live)SlotI(proj1 New)_ ltac:(lia)eq_refl Origin).
rewrite Slots by lia;exact SlotI.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Y3s s t bs tx hp old D B Block Slots _).
intros q I;assert(J:List.In q(old++fresh))by(apply in_or_app;auto).
split;[exact(Ready q J)|];refine(Peer q J _).
intro Eq;subst q.
unfold specs in Member.
destruct(Ybn _ _ _ _ _ Tx Member)as(xs&r&ys&EF& ((_&Sl) &_)).
assert(Ir:List.In r fresh)by(rewrite EF;apply in_elt).
assert(E:item=r)by(apply(Ya8 s hp hp item r(proj1 Live)(Ready r(in_or_app _ _ _(or_intror Ir))));unfold owner in Slot;congruence).
subst r;rewrite map_app,EF,map_app in ND;cbn[map]in ND.
rewrite app_assoc in ND;apply(List.NoDup_remove_2 _ _ _ ND);apply in_or_app;left;apply in_or_app;left;apply in_map;exact I.
Qed.
End OrdinaryMarks.
End QcTw.
Module QcTx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qeb QgJ Qgf QcS3 Qb3 QbT Qar Qez Qob Qau5 QY QT QU QZ Qaj QQ Qbb QFl Q2O Q3D QRc QrH Qab QJ Qac QcTw QcTk Qdo Qaa QN Qaq Qas QG Qaz QaQ Qae Qbq QaW Qcj Qcu.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import panLang.
Local Abbreviation body:=(Yi guestFn_get_code).
Section Code.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (Ycy bs pl rows n bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YE bs).
Lemma YiQL(s t:state 64 F):mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->Ya s(strlit "k")addr ->evaluate(YdZ 40 "k",s)=(None,t) ->Yax s ->account_snapshot s t bs tx.
Proof.
intros M Layout Own Bound Addr Run Links.
pose proof Layout as((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybn s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Ylk s t 40 "k" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Le:layout en)by(change(layout(Yl en));rewrite Entry;exact Layout).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,Ycz addr(record_key_size row)a ->exists b len,extra b len/\YB b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold YB;rewrite(YnA addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
refine(YdX s fin t bs tx Exit(Ych s en fin bs tx(YdX s s en bs tx Entry(Yjd s bs tx))_)).
exact(YiQK bs pl rows n bo arr tx log buf extra en fin false row(Yx item)addr(n2w 1)rv
Le(Ycc s en Entry Links)ltac:(intro E;discriminate E)Member Se Me T K V Fit Query Body).
Qed.
Lemma YiQM(s t:state 64 F):layout s ->w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->YdH s t(w2n addr)52 ->account_snapshot s t bs tx.
Proof.
intros((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_&Gr&_) &_)Low Bound D B Around.
refine(Y3s s t bs tx hp old D B Bl _ _).
- intros i J;unfold Yj;apply Around;left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r I;destruct(proj1 Gr r(in_or_app _ _ _(or_introl I)))as(Fresh&Away).
split;[exact(YaQ s hp r Fresh)|].
intros b len x Seg Cell;apply Around.
destruct(Away addr 64 b len(QgJ.active_key_region _ _ _ _ _ _ _ _ _)Seg)as[L|R];unfold YB in Cell;lia.
Qed.
Theorem YiQN(s t:state 64 F)rv:mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->Yax s ->account_snapshot s t bs tx.
Proof.
intros M Layout Own Key Low Bound Run Links.
destruct(YeDX s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia)Run)as[(Data&Dom&Byte)|(u&mid&At&K&Gl&Dom&Byte&Around&Mark&Final&Df&Bf)].
- exact(YiQM s t Layout Low Bound Dom Byte(fun a _=>f_equal(fun m=>m a)(f_equal fst Data))).
- pose proof(Yemn s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
destruct(Yemo bs pl rows n bo arr tx log buf extra u mid(path_mapped _ _ _ _ M At)Lu Own Bound K Mark)as(Lm&_).
refine(Ych s u t bs tx(YiQM s u Layout Low Bound Dom Byte Around)
(Ych u mid t bs tx _(YiQM mid t Lm Low Bound Df Bf(fun a _=>f_equal(fun m=>m a)(f_equal fst Final))))).
apply(YiQL u mid(path_mapped _ _ _ _ M At)Lu Own Bound K Mark).
pose proof Layout as((h&_&_&H&_) &_).
assert(Hu:Yo u h)by(unfold Yo;now rewrite Gl).
refine(YiM6 s u bs pl rows n bo arr tx log(BuilderKeyBuffer buf) (proj1 Layout)Low Bound(ex_intro _ h(ex_intro _ h(conj H(conj Hu(N.le_refl _)))))Dom Byte _ _(fun h0 x _ _ _=>Around x)Links);now rewrite Gl.
Qed.
End Code.
Theorem YiQO input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:let regions:=YmS(Ype bs pl rows n bo arr tx log buf)sender in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body s ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Ycy bs pl rows n bo arr tx log buf regions s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->evaluate(body,s)=(Some(panSem.Return rv),t) ->Yax s ->account_snapshot s t bs tx.
Proof.
intros regions D start Out Site Cell Buf Early End Layout Scan Run Links.
destruct(Yo7 input ctxt s0 k out body s D Out Site)as(block&Name&Key).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in Name;injection Name as<-.
pose proof(Yvg input ctxt s0 k out body s _ _ D Out Site Bs Key)as Ord.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
refine(YiQN bs pl rows n bo arr tx log buf regions s t rv(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))Layout _ Key ltac:(lia)ltac:(lia)Run Links).
left;split;[apply active_key_region|lia].
Qed.
End QcTx.
Module QcTy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qaux Qez Qar QtD QaA Qc0 Qas Qeb QnK Qbq Qcm Qbs QaW Qa9 QaQ Qbd Qaz QY QU Qac QaH QN QT QJ Qaf QQ QG Qae Qb3 Qaq.
Local Opaque evaluate Yh guestAst.
Import QavA Qcy QiQ QaB QcK QoX Qd4 QwT Qcj Qf6 Qgr QiS QaW QaP QFo QDa Qb1 Qdc Qa3 QbA Qad QZ.
Import QFl Qb2x Qcu.
Import Qea QlH QgT Qcp Qgf QcTw Qdo.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import ListNotations.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (Ydo(Ybq bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation Lyt:= (Ycy bs pl rows count bo arr tx log buf extra).
Lemma YiQP(s t:state 64 F)addr ret:mapped s ->Lyt s ->Yax s ->Ya s(strlit "addr")addr ->query_owned extra addr ->evaluate(Yi guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->account_snapshot s t bs tx.
Proof.
intros M Layout Links Addr[Fit Query]Run.
pose proof Layout as((hp&old&fresh&_&_&_&_&_&Bs&_&Block&_) &_).
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ old YaF Block In)as(pre&item&post&_& (Slot&_)).
destruct(YoV s t bs(Yx item)ret(proj1 M)Bs Slot Run)as(ent&fin&v&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
assert(L:Lyt ent)by(change(Lyt(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yx item))by(change(Yj(Yl ent)bs 72=Word(Yx item));rewrite En;exact(proj2 Slot)).
assert(Le:Yax ent)by exact(Ycc s ent En Links).
refine(YdX s fin t bs tx Exit(Ych s ent fin bs tx(YdX s s ent bs tx En(Yjd s bs tx))_)).
exact(YiQK bs pl rows count bo arr tx log buf extra ent fin true YaF(Yx item)addr(n2w 1)v
L Le(fun _=>eq_refl)In SlotE Me T K V Fit Query Body).
Qed.
Lemma YiQQ(s t:state 64 F)addr:mapped s ->Lyt s ->Yax s ->Ya s(strlit "addr")addr ->query_owned extra addr ->evaluate(YdZ 8 "addr",s)=(None,t) ->account_snapshot s t bs tx.
Proof.
intros M Layout Links Addr[Fit Query]Run.
pose proof Layout as((hp&old&fresh&_&_&_&_&_&_&Ts&_&Tx&_) &_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybn s tx _ fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Ylk s t 8 "addr" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)as(ent&fin&v&T&K&V&En&Body&Exit).
assert(L:Lyt ent)by(change(Lyt(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yx item))by(change(Yj(Yl ent)tx 8=Word(Yx item));rewrite En;exact(proj2 Slot)).
assert(Le:Yax ent)by exact(Ycc s ent En Links).
refine(YdX s fin t bs tx Exit(Ych s ent fin bs tx(YdX s s ent bs tx En(Yjd s bs tx))_)).
exact(YiQK bs pl rows count bo arr tx log buf extra ent fin false row(Yx item)addr(n2w 1)v
L Le(ltac:(intro E;discriminate E))In SlotE Me T K V Fit Query Body).
Qed.
End OrdinaryMarks.
End QcTy.
Module QcTz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters SourceSemantics.
Import alignment.
Import Qgf QcQJ Qar Qez QT Qag QU Qan Qaj QQ Qcz QFl QHm QFo QavA Qab Qai Qaf QJ Qac QcTy QcTl Qdo Qaa QN QG Qaz Qcu Qgc Qgn Qii.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation optional:= (Yi guestFn_get_account_optional).
Theorem YiQR input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start optional s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ycy bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yax s ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ycy bs pl rows n bo arr tx log buf extra t/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\
Yax t/\account_snapshot s t bs tx.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Lyt:=Ycy bs pl rows n bo arr tx log buf extra).
set(scan:=fun x:state 64 HostMemory.HostMemory=>withdrawal_scan_catalog x bs pl rows n bo arr tx log buf cell directory floor).
refine(owned_catalog_optional_observer extra(fun u=>Lyt u/\scan u/\Yax u/\account_snapshot s u bs tx)_ _ _ s t addr rv Ms(conj L(conj C(conj Links(Yjd s bs tx))))Q Addr _ Run).
- intros u v Frame(Lu&Cu&W&Snap);split.
+change(Lyt(Yl v));rewrite Frame;exact Lu.
+split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
exact(conj(Ycc u v Frame W)(YdX s u v bs tx Frame Snap)).
- intros u v key Mu(Lu&Cu&W&Snap)Covered K Mark.
destruct(ordinary_transaction_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v key Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
exact(conj Lv(conj Cv(conj(YeoP bs pl rows n bo arr tx log buf extra u v key Mu Lu W K Covered Mark)
(Ych s u v bs tx Snap(YiQQ bs pl rows n bo arr tx log buf extra u v key Mu Lu W K Covered Mark))))).
- intros u v key r Mu(Lu&Cu&W&Snap)Covered K Mark.
destruct(ordinary_record_mark bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key u v key r Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
exact(conj Lv(conj Cv(conj(YeoO bs pl rows n bo arr tx log buf extra u v key r Mu Lu W K Covered Mark)
(Ych s u v bs tx Snap(YiQP bs pl rows n bo arr tx log buf extra u v key r Mu Lu W K Covered Mark))))).
- intros u v r Here(Lu&Cu&Live&Snap)Body Time.
assert(Nu:FLOOKUP(globals u)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yal _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)YehF Here));exact Nib. }
destruct(YiIT input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D(Yn _ _ _ _ _ _ At Here)Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia))as(Lv&Cv&W).
refine(conj Lv(conj Cv(conj(W Live)(Ych s u v bs tx Snap _)))).
pose proof(proj1 Lu)as(hp&old&fresh&Ptr&_&Hi&_).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(YiPp u v bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp(proj1 Lu)Ptr
ltac:(change(2701132496<=w2n bs)in SB;lia)Dom Byte _).
intros x Low End;apply(YjW u v x r(YP _ _(proj1 Ms)_ _ Here));[|exact Body].
exact(initialized_witness_word input ctxt s0 k u v hp nib x lower r D(Yn _ _ _ _ _ _ At Here)Ptr Hi End Nu ltac:(lia)ltac:(lia)U P Body ltac:(lia)).
Qed.
End QcTz.
Module QcU0.
Import QcTl QcTz Qdo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QFl QFo QsG QsO Qd8 Qdh Qez Qfd Qog Qgn Qgc Qcz Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qae QbA Qa9 Qbq Qcj QcK Qbs QaW QaQ Qcm Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qad Qab Qcy QaP.
Open Scope N_scope.
Local Opaque guestAst Yh.
Import extra.
Import panLang.
Import QHm Qtx Qqq Qfc Qbo QD1 Qav QT QgG QaB QbT QbJ.
Local Abbreviation account:= (Yi guestFn_get_account).
Import QcQJ Qgf Qcu.
Theorem YiQS input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start account s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ycy bs pl rows n bo arr tx log buf extra s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->Yax s ->query_owned extra addr ->Ya s(strlit "addr")addr ->evaluate(account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ycy bs pl rows n bo arr tx log buf extra t/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\
Yax t/\account_snapshot s t bs tx.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=Ycy bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->Layout u/\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->Layout v/\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yl v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite Yv1 in Run,At.
destruct(YeS _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yi guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le&Ce).
destruct(YiQR input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce(Ycc s en eq_refl Links)Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz&Cz&Saved&Snap).
pose proof(Ycc z b eq_refl Saved)as LbLinks.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb&Cb).
destruct(YaD(If Yqz Ygj Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(YjL _ _ _ _ End))as Result.
assert(Transition:Layout mid/\Catalog mid bs pl rows n bo arr tx log buf cell directory floor/\
Yax mid/\account_snapshot b mid bs tx).
{ destruct(Yqs _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact(conj Lb(conj Cb(conj LbLinks(Yjd b bs tx))))].
assert(E:reached QG.entry_call start Ygj b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygj Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group&Ext&_).
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yae _ _ _ D)E Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
destruct(active_catalog_older_frame b mid hp top bs pl rows n bo arr tx log buf cell directory floor(path_mapped _ _ _ _ M E)Group Cb Hp Top AlignStop Span Dom Byte(fun a _ H=>Keep a H)Keys)as(Gm&Cm).
split;[exact(YZ0 b mid bs pl rows n bo arr tx log buf extra hp top
Lb Gm Hp Top(proj1 Span)Dom Byte(fun a _ H=>Keep a H))|split;[exact Cm|]].
split.
2:{ exact(YiPo b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp Group Hp
ltac:(change(2701132496<=w2n bs)in SB;lia)Dom Byte(fun a _=>Keep a)). }
refine(Y52 b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Gm hp top Hp Top(proj1 Span)Dom Byte _ LbLinks).
intros h x Hh _ Hx;unfold Yo in Hh;rewrite Hp in Hh;injection Hh as<-;exact(Keep x Hx). }
destruct Transition as(Lm&Cm&W&More);destruct(Frame mid t Result(conj Lm Cm))as(Lt&Ct).
refine(conj Lt(conj Ct(conj(Ycc mid t Result W)_))).
exact(YdX s mid t bs tx Result(Ych s b mid bs tx(YdX s z b bs tx eq_refl(Ych s en z bs tx(YdX s s en bs tx eq_refl(Yjd s bs tx))Snap))More)).
Qed.
End QcU0.
Module QcU1.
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
Import Qb1 QcQK QcS4 Qgf QbT Qar Qez QT QU Qan Qaj QQ Qcz QFl Q3D QRc Qab Qai QJ Qfc QgG Qaa QN Qaq QG Qaz Qae Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import alignment.
Import lemmas.
Local Abbreviation YrY:= (Yi guestFn_get_code).
 
Lemma YiQT {F}(s:state 64 F)bs pl rows n bo arr tx log buf addr:Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->Ycy bs pl rows n bo arr tx log buf(YmS(Ype bs pl rows n bo arr tx log buf)addr)s.
Proof.
intros Group Low Bound.
destruct(Yeml s bs pl rows n bo arr tx log buf Group)as(_&Size&Apart).
pose proof Group as(h&old&fresh&Ptr&_&_&BT&Th&_).
assert(Lo:88<=w2n addr)by(unfold sourceBase in Low;lia).
split;[exact Group|split].
- intros hp H b len[Owned|[-> ->]];[exact(Size hp H b len Owned)|].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;lia.
- intros hp os fs H Bl Tr G q I b len c k[Owned|[-> ->]]Seg.
+exact(Apart hp os fs H Bl Tr G q I b len c k Owned Seg).
+destruct(proj2(proj1 G q I)(n2w 88)(w2n bs+80-88)c k
ltac:(left;do 5 right;split;reflexivity)Seg)as[L|R];change(w2n(n2w 88:word 64))with 88 in*;unfold YV;lia.
Qed.
Theorem YiQU input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_ext_code_of)s ->Ycy bs pl rows n bo arr tx log buf(YmS(Ype bs pl rows n bo arr tx log buf)addr)s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs<=floor ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 addr ->w2n addr+24<=dimword 64 ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yax s ->evaluate(Yi guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yax t.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Seen Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
set(extra:=YmS(Ype bs pl rows n bo arr tx log buf)addr).
destruct(YiIV input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
extra nib addr a D(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Out Site)Account)Name ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros b0 len[[_ Hi]|[-> ->]];split;lia)Cell Buf ltac:(lia)U P
Tables(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) (Ycc s account_entry eq_refl Seen)
(YejJ _ addr Al Fit)eq_refl Get TimeMid)as(Layout&Catalog&Links).
destruct(YeS _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yh(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(eq_trans Exit(eq_trans Exit'(YjL _ _ _ _ Ret)))as Final.
apply(Ycc post t Final).
exact(YiM9 input ctxt s0 k out code_entry post v bs pl rows n bo arr tx log buf cell dir floor addr
D Out(Yn _ _ _ _ _ _ Site CodeSite)Cell Buf Key Arr Layout(withdrawal_scan_catalog_frame mid code_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Catalog)CodeRun(Ycc mid code_entry eq_refl Links)).
Qed.
Theorem YiQV input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_ext_code_of)s ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs<=floor ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 addr ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yax s ->evaluate(Yi guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yax t.
Proof.
intros D start Out Site Tables Scan Bound Name Nib Sponge Cell Buf Key Arr Al Lo Near Addr U P Seen Run Time.
exact(YiQU input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib
D Out Site(YiQT s bs pl rows n bo arr tx log buf addr Tables Lo Near)Scan Bound Name ltac:(lia)ltac:(lia)Nib Sponge Cell Buf Key Arr Al ltac:(pose proof(w2n_lt bs);lia)Addr U P Seen Run Time).
Qed.
End QcU1.
Module QcU2.
Import QcTx QcU0 QcU1 Qdo.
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
Import Qb1 QcQK QcS4 Qgf QbT Qar Qez QT QU Qan Qaj QQ Qcz QFl Q3D QRc Qab Qai QJ Qfc QgG Qaa QN Qaq QG Qaz Qae Qcu.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import alignment.
Import lemmas.
Local Abbreviation YrY:= (Yi guestFn_get_code).
Theorem YiQW input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_ext_code_of)s ->Ycy bs pl rows n bo arr tx log buf(YmS(Ype bs pl rows n bo arr tx log buf)addr)s ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs<=floor ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 addr ->w2n addr+24<=dimword 64 ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yax s ->evaluate(Yi guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->account_snapshot s t bs tx.
Proof.
intros D start Out Site Tables Scan Bound Name BN BS Nib Sponge Cell Buf Key Arr Al Fit Addr U P Seen Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
set(extra:=YmS(Ype bs pl rows n bo arr tx log buf)addr).
destruct(YiQS input ctxt s0 k account_entry mid lower bs pl rows n bo arr tx log buf cell dir floor
extra nib addr a D(Yn _ _ _ _ _ _(Yn _ _ _ _ _ _ Out Site)Account)Name ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros b0 len[[_ Hi]|[-> ->]];split;lia)Cell Buf ltac:(lia)U P
Tables(withdrawal_scan_catalog_frame s account_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Scan) (Ycc s account_entry eq_refl Seen)
(YejJ _ addr Al Fit)eq_refl Get TimeMid)as(Layout&Catalog&Links&Snap).
destruct(YeS _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yh(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(eq_trans Exit(eq_trans Exit'(YjL _ _ _ _ Ret)))as Final.
refine(YdX s post t bs tx Final(Ych s code_entry post bs tx(YdX s mid code_entry bs tx eq_refl(Ych s account_entry mid bs tx(YdX s s account_entry bs tx eq_refl(Yjd s bs tx))Snap))_)).
exact(YiQO input ctxt s0 k out code_entry post v bs pl rows n bo arr tx log buf cell dir floor addr
D Out(Yn _ _ _ _ _ _ Site CodeSite)Cell Buf Key Arr Layout(withdrawal_scan_catalog_frame mid code_entry bs pl rows n bo arr tx log buf cell dir floor eq_refl Catalog)CodeRun(Ycc mid code_entry eq_refl Links)).
Qed.
Theorem YiQX input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out(Yi guestFn_ext_code_of)s ->Ya1 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->w2n bs<=floor ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n addr ->w2n YG<=w2n addr ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->aligned 3 addr ->sourceBase<=w2n addr ->w2n addr+24<=w2n bs ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Yax s ->evaluate(Yi guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->account_snapshot s t bs tx.
Proof.
intros D start Out Site Tables Scan Bound Name Nib Sponge Cell Buf Key Arr Al Lo Near Addr U P Seen Run Time.
exact(YiQW input ctxt s0 k out s t addr lower rv bs pl rows n bo arr tx log buf cell dir floor nib
D Out Site(YiQT s bs pl rows n bo arr tx log buf addr Tables Lo Near)Scan Bound Name ltac:(lia)ltac:(lia)Nib Sponge Cell Buf Key Arr Al ltac:(pose proof(w2n_lt bs);lia)Addr U P Seen Run Time).
Qed.
End QcU2.
Module QcU3.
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
Import QaA Qar QacU QFl Q3D QRc Qc0 Qaq Qae Qcj.
Open Scope N_scope.
 
Lemma YiQY {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first owns addr:
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YaT s bs tx msg fence first owns ->
(exists b len,owns b len/\w2n b<=w2n addr/\w2n addr+24<=w2n b+len) ->Ycy bs pl rows n bo arr tx log buf(YmS(Ype bs pl rows n bo arr tx log buf)addr)s.
Proof.
intros Cover Group(b&len&Own&L&R).
pose proof(Yoe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Group)as G.
destruct(Yeml s bs pl rows n bo arr tx log buf G)as(_&Size&Apart).
destruct Group as(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&B&T&_&Rows&_&Bounds).
destruct(Bounds b len Own)as(Lo&_&Hi).
split;[exact G|split].
- intros hp H c k[Owned|[-> ->]];[exact(Size hp H c k Owned)|].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as<-;lia.
- intros hp os fs H Bl Tr Gr q I c k x y[Owned|[-> ->]]Seg.
+exact(Apart hp os fs H Bl Tr Gr q I c k x y Owned Seg).
+assert(E:old=os).
{ refine(YuK s h hp bs _ old os B Bl _ _);intros r J.
- exact(proj1(proj1 Rows r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl J)))))).
- exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl J)))). }
assert(Fs:fresh=fs).
{ refine(YuK s h hp tx _ fresh fs T Tr _ _);intros r J.
- exact(proj1(proj1 Rows r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror J)))))).
- exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror J)))). }
subst os fs.
destruct(proj2(proj1 Rows q(in_or_app _ _ _(or_introl I)))b len x y Own Seg)as[A|A];unfold YV;lia.
Qed.
End QcU3.
Module QcU4.
Import HostMemory.
Import QcTv Qsj Qkm Qas Q5U Qdo QcU2.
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
Import QaA Qgf QbT Qar QT QU QWJ QacH QbF Qan Qaj QQ Qa6 QuU QFo Qab Qai Qga Qac6 QJ QaV Qac QcU1 QcU3 Qaa QN QG QCe Qaz QavG Qcu QtD.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
Definition target_step(sys s t:state 64 HostMemory.HostMemory)bs tx arr:=account_snapshot s t bs tx/\
(account_snapshot sys s bs tx ->forall q,target_clear sys bs tx arr q ->Yb9(YZ q)s t).
Lemma target_step_trans sys s u t bs tx arr:target_step sys s u bs tx arr ->target_step sys u t bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros(A&L)(B&R);split;[exact(Ych s u t bs tx A B)|].
intros Seed q Clear b len x Seg Cell.
exact(eq_trans(R(Ych sys s u bs tx Seed A)q Clear b len x Seg Cell)
(L Seed q Clear b len x Seg Cell)).
Qed.
Lemma target_step_frame sys s u t bs tx arr:Yl t=Yl u ->target_step sys s u bs tx arr ->target_step sys s t bs tx arr.
Proof.
intros E(Snap&Carry);split;[exact(YdX s u t bs tx E Snap)|].
intros Seed q Clear b len x Seg Cell.
change(memory(Yl t)x=memory s x);rewrite E;exact(Carry Seed q Clear b len x Seg Cell).
Qed.
Lemma target_step_earlier sys s t bs tx arr:88<=w2n bs ->account_snapshot s t bs tx ->YJL s t tx ->target_step sys s t bs tx arr.
Proof.
intros Low Snap Prior;split;[exact Snap|].
intros Seed q Clear b len x Seg Cell.
destruct(proj1 Clear b len Seg)as(L&Size&End).
exact(Prior b len x ltac:(lia)Size End Cell).
Qed.
Theorem history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaI dispatch ->reached YaI dispatch Yjm warmed ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock fin ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->let owns:=Yah base key stop in
Ys5 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->w2n bs<=w2n key ->Yax warmed ->evaluate(Yjm,warmed)=(None,fin) ->exists post last,reached Yjm warmed Yoa post/\
evaluate(Yoa,post)=(None,last) /\Yl fin=Yl last/\clock fin=clock last/\
Ys5 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post/\
Yax post/\target_step sys warmed post bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Low Links Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yjm warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBG _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YrX key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(YEm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ex eq_refl Catalog)as Before.
destruct(YeGd input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active(Yn _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)as(Done&_).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active(Yn _ _ _ _ _ _ At Entry)))as Hit.
destruct(YEv input ctxt s0 k out ext ex D Out Hit)as(owner&nib&B&Nib&Above).
destruct Before as(Tables&Before).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bs in B;injection B as<-.
assert(Area:exists b len,owns b len/\w2n b<=w2n key/\w2n key+24<=w2n b+len).
{ exists key,(w2n stop-w2n key);split;[right;auto|lia]. }
pose proof(YiQY ex bs pl rows n bo arr tx log buf msg fence first owns key(fun b len Own=>or_introl(Cover b len Own))Tables Area)as Layout.
pose proof(YiQU input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout(YRJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front
ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P(Ycc warmed ex eq_refl Links)Call Cut)as Kept.
pose proof(YiQW input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout(YRJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front
ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P(Ycc warmed ex eq_refl Links)Call Cut)as Snap.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|split].
3:{ split.
2:{ intros Seed q Clear.
exact(target_ext_code sys q input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout(YRJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front
ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P
Clear(YdX sys warmed ex bs tx eq_refl Seed)
(proj1(Ycc warmed ex eq_refl Links bs tx Bs Ts))Call Cut). }
exact(YdX warmed ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))bs tx eq_refl(Ych warmed ex ef bs tx(YdX warmed warmed ex bs tx eq_refl(Yjd warmed bs tx))Snap)). }
2:{ exact(Ycc ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Kept). }
exact(YEm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
End QcU4.
Module QcU5.
Import panLang.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qbd QY QZ Qb9 Qc0 QN Qas QaQ Qae Qa3 Qea Qbq QaW QeQ Qcp Qcj Qcu.
Open Scope N_scope.
Import lemmas.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Import SourceSemantics Parameters.
Local Opaque evaluate Yh.
Lemma YiQZ {F}(s t:state 64 F)bs tx msg fence first owns:YaT s bs tx msg fence first owns ->YaT t bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a<scratchStart ->w2n a+8<=w2n msg \/w2n msg+176<=w2n a ->memory t a=memory s a) ->Yax s ->Yax t.
Proof.
intros(hp&old&fresh&warm&H&Al&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)
(_&_&_&_&_&_&_&_&_&_&_&_&BG&TG&_)Area Same Dom Byte Keep Links b u B U.
change(w2n hp<=scratchStart)in Max.
assert(Stop:Yo t hp)by(unfold Yo;now rewrite Same).
pose proof H as Ptr;unfold Yo in Ptr.
rewrite BG in B;injection B as<-;rewrite TG in U;injection U as<-.
destruct(Links bs tx Bs Ts)as(Order&Fields&hb&q&Pb&Sb&Rb&Wb).
assert(Row:forall base spec r,
(base=tx/\List.In spec tx_rows \/base=bs/\spec=YaF) ->Yj s base(record_offset spec)=Word(Yx r) ->YaP s hp r ->YaP t hp r).
{ intros base spec r Kind Slot Tr.
assert(Member:exists item,List.In item(old++fresh) /\
Yj s base(record_offset spec)=Word(Yx item)).
{ destruct Kind as[[->I]|[-> ->]].
- destruct(Ybn s tx _ _ spec Tx I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;right;rewrite Eq;apply in_elt|exact Sl].
- assert(I:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybn s bs _ _ _ Block I)as(pre&item&post&Eq& (_&Sl) &_).
exists item;split;[apply in_or_app;left;rewrite Eq;apply in_elt|exact Sl]. }
destruct Member as(item&I&Cell).
destruct(proj1 Gr item(in_or_app _ _ _(or_introl I)))as(Ready&Apart).
assert(Eq:item=r)by(apply(Ya8 s hp hp item r(YaQ s hp item Ready)(proj1 Tr));congruence).
subst item;apply(Yeq s t hp r Tr Dom Byte).
intros x len a Seg(Lo&Hi).
destruct Ready as(Base&Width&Stride&Contents).
pose proof(Yhi _ _ _ _ _ _ Contents Base Stride x len Seg)as(_&_&Cap).
destruct(Apart fence(w2n first-w2n fence)x len Area Seg);apply Keep;lia. }
assert(Cells:forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)).
{ intros spec I;pose proof(transaction_field_fits spec I).
unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact(YhK s t tx Order Cells)|split].
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite Ptr in Pr;injection Pr as<-.
exists hp,r;split;[exact Stop|split;[now rewrite Cells|exact(Row tx spec r(or_introl(conj eq_refl I))Sr Tr)]].
- unfold Yo in Pb;rewrite Ptr in Pb;injection Pb as<-.
exists hp,q;split;[exact Stop|split].
+destruct Sb as(D&Val);split;[now rewrite Dom|unfold Yj;rewrite Keep;[exact Val| |]].
all:rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
+exact(conj(Row bs YaF q(or_intror(conj eq_refl eq_refl))(proj2 Sb)Rb)Wb).
Qed.
End QcU5.
Module QcU6.
Import Q5U Qdo QcTk QZ Qbh Qcj Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaA Qar QavO QY QbY Qa2 QacE QZ8 QacW QZ Qap QQ Qai Qga Qaf Qac6 QJ QcU5 Qc0 QN QG Qcu QtD.
Open Scope N_scope.
Local Opaque evaluate Yh.
Section DispatchCatalog.
Context {F} (en:state 64 F) (child msg bs pl rows n bo arr tx log buf cell directory:word 64) (floor:N) (fence first:word 64).
Context(owns:word 64->N->Prop).
Hypothesis Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len.
Hypothesis M:mapped en.
Hypothesis Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord child).
Hypothesis Cells:YdT child.
Hypothesis Fr:YH child.
Hypothesis Link:Yj en child 112=Word msg.
Local Lemma YiQa(s t:state 64 F)p res depth:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")depth)p=true ->reached YaI en p s ->YaT s bs tx msg fence first owns ->YaT t bs tx msg fence first owns ->evaluate(p,s)=(res,t) ->
(forall a,w2n a<scratchStart ->(forall i,i<=168 ->a<>(msg+n2w i)%w) ->
(forall i,i<=192 ->a<>(child+n2w i)%w) ->memory t a=memory s a) ->Yax s ->Yax t/\account_snapshot s t bs tx/\YJL s t tx.
Proof.
intros Check At G New Run Keep.
pose proof G as(hp&old&fresh&warm&Ptr&A&Hi&_&_&_&MsgEnd&End&_).
pose proof(YbI(strlit "heap_ptr")_(Ybx(strlit "heap_ptr")depth)p Check s t _(YP _ _(proj1 M)_ _ At)Run)as EqHeap.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
intro Links.
assert(OutsideWords:forall a,w2n a<scratchStart ->w2n a+8<=w2n msg \/w2n msg+176<=w2n a ->memory t a=memory s a).
{ intros a Old Outside.
apply Keep;[exact Old| |].
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt hp);lia);lia.
- intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia.
}
split.
- exact(YiQZ s t bs tx msg fence first owns G New(Cover _ _(or_intror(conj eq_refl eq_refl)))EqHeap Domain Byte OutsideWords Links).
- split.
2:{ intros b len x L Size Fit Cell.
pose proof G as(h&os&fs&ws&_&_&Max&BT&TF&FM&MF&FH&_).
change(w2n h<=scratchStart)in Max;unfold YB in Cell;apply OutsideWords;lia. }
pose proof G as(h&os&fs&ws&_&_&Max&BT&TF&FM&MF&FH&_&_&Bl&_&_&Gr&_).
change(w2n h<=scratchStart)in Max.
refine(Y3s s t bs tx h os Domain Byte Bl _ _).
+intros i J;unfold Yj;apply OutsideWords;rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
+intros r I;assert(A0:List.In r((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;auto).
destruct(proj1 Gr r A0)as(R&Away).
pose proof(YaQ s h r R)as Ready.
split;[exact Ready|].
intros b len x Seg Cell.
destruct Ready as(Base&_&Str&Rep).
destruct(Ycw s h _ _ _ _ Rep Base Str b len Seg)as(_&_&End0).
destruct(Away fence(w2n first-w2n fence)b len(Cover _ _(or_intror(conj eq_refl eq_refl)))Seg);unfold YB in Cell;apply OutsideWords;lia.
Qed.
Theorem YiQb(s t:state 64 F):reached YaI en Yoa s ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(Yoa,s)=(None,t) ->Yax s ->YaT t bs tx msg fence first owns/\
Ygd t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yax t/\account_snapshot s t bs tx/\YJL s t tx.
Proof.
intros At G Bound Run Links.
destruct(YeGn en child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
Cover M Ev Cells Fr Link s t At G Bound Run)as(New&C).
split;[exact New|split;[exact C|]].
refine(YiQa s t Yoa _ 0 ltac:(vm_compute;reflexivity)At G New Run _ Links).
intros a Below Outside Above;refine(delegated_result_away en child msg a(memory s a)M Ev Cells Link _ Above s _ t At eq_refl Run Logic.I).
intros i[<-|[<-|[<-|[<-|[]]]]];apply Outside;lia.
Qed.
Theorem YiQc(start s t:state 64 F)lower rv:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start YaI en ->reached YaI en YfD s ->YaT s bs tx msg fence first owns ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(YfD,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yax s ->YaT t bs tx msg fence first owns/\
Ygd t bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yax t/\account_snapshot s t bs tx/\YJL s t tx.
Proof.
intros Mapped Base Un Saved AtDispatch At G Bound Run Time Links.
destruct(YeGo en child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns
Cover M Ev Cells Fr Link start s t lower rv Mapped Base Un Saved AtDispatch At G Bound Run Time)as(New&C).
split;[exact New|split;[exact C|]].
refine(YiQa s t YfD _ 6 ltac:(vm_compute;reflexivity)At G New Run _ Links).
intros a Low Outside _.
exact(YSe start en s t lower child msg rv a
Mapped Base Un Saved AtDispatch Ev Cells Fr Link At Low(Outside 112 ltac:(lia)) (Outside 120 ltac:(lia))Run Time).
Qed.
End DispatchCatalog.
End QcU6.
Module QcU7.
Import Qdo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb1 QaA Qgf QbT Qar QY QT QbY Qky QU QZ8 Qav QbF Qan Qap Qaj QaH QQ Qa6 Qab Qai Qbl Qjz Qga Q5P QJ QaV Qac QcTp QcU4 QcU6 Qc0 Qaa QN QG Qaz QavH Qcu QtD.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Theorem history_suffix_links input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaI dispatch ->reached YaI dispatch Ywu post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(body,sys))) ->lower<=clock ended ->YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->Yj dispatch child 112=Word msg ->evaluate(YaI,dispatch)=(Some(panSem.Return rv),ended) ->Yl ended=Yl resumed ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->Ya post(strlit "msg")msg ->Ydf post child msg ->Ya1 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ygd post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan post msg 152 first ->YaT post bs tx msg fence first base ->Yax post ->evaluate(Ywu,post)=(Ydy false rv,resumed) ->Yax ended/\target_step sys post ended bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Name Handle Group BoundPost First TablesPost Live TailPost.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:YdT child).
{ apply YkQ;rewrite<-(proj2 Md);apply(Ycg dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(YiPv post resumed rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base
CoverBase(path_mapped _ _ _ _ Md Post)Name Fr Handle Group BoundPost First TablesPost Live TailPost)as(gate&last&Gate&Exit&Guard&Cases).
pose proof(Yn _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaO _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(BsLow:88<=w2n bs)by(change(2701132496<=w2n bs)in Front;lia).
assert(Observe:forall s,reached YaI dispatch YfD s ->YaT s bs tx msg fence first base ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(YfD,s)=(Some(panSem.Return rv),last) ->Yax s ->target_step sys post s bs tx arr ->Yax ended/\target_step sys post ended bs tx arr).
{ intros s At Tables Catalog Final Links Snap.
destruct(YiQc dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime Links)as(_&_&Kept&Step&Saved).
split;[|exact(target_step_frame sys post last ended bs tx arr(eq_trans Return Exit)(target_step_trans sys post s last bs tx arr Snap(target_step_earlier sys s last bs tx arr BsLow Step Saved)))].
exact(Ycc last ended(eq_trans Return Exit)Kept). }
destruct Cases as[((At&Eval) &WarmGate&Catalog&L&SkipSnap&SkipKeep)|
(end_arm&key&stop&warmed&fin&Warmed&WarmRun&ArmFrame&Address&Al&Low&Room&WarmTables&Before&Good&WarmSnap&WarmKeep&AfterArm&Eval)].
- exact(Observe gate(Yn _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval L(target_step_earlier sys post gate bs tx arr BsLow SkipSnap SkipKeep)).
- pose proof(Yn _ _ _ _ _ _ AtGate Warmed)as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaO _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(history_delegated_links input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room Low Good WarmRun)as(done_&tail&At&Tail&TailFrame&_& (Tables&Code) &Links&ExtSnap).
pose proof(Yn _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yah base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(YiQb dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail Links)as(AfterTables&AfterCatalog&Held&ResultSnap&ResultKeep).
pose proof(eq_trans ArmFrame TailFrame)as Frame.
assert(EndSnap:target_step sys post end_arm bs tx arr).
{ exact(target_step_frame sys post tail end_arm bs tx arr Frame(target_step_trans sys post warmed tail bs tx arr(target_step_earlier sys post warmed bs tx arr BsLow WarmSnap WarmKeep)
(target_step_trans sys warmed done_ tail bs tx arr ExtSnap(target_step_earlier sys done_ tail bs tx arr BsLow ResultSnap ResultKeep)))). }
apply(Observe end_arm(Yn _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval|exact(Ycc tail end_arm Frame Held)|exact EndSnap].
+change(YaT(Yl end_arm)bs tx msg fence first base);rewrite Frame.
exact(YAY tail bs tx msg fence first owns base Cover AfterTables).
+exact(YAk tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End QcU7.
Module QcU8.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavD QFo QavF QtD QTi Qez QaA Qa6 QZC Qga QacU Qar Qaz QbT Qaj Qan Qfc QgG Qac Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa QavG QcT1.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation sys_body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
Local Abbreviation YrY:=(Yi guestFn_get_code).
 
Theorem YiQd input ctxt s0 k out sys dispatch s t addr lower rv
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling:
(forall b len,YS bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached sys_body sys YaI dispatch ->reached YaI dispatch ext s ->lower<=clock(snd(evaluate(YaI,dispatch))) ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling s ->w2n bs<=floor ->w2n YG<=w2n bs ->query_owned owns addr ->Ya s(strlit "addr")addr ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->evaluate(ext,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling t/\
(forall a,Ykz dispatch msg a ->memory t a=memory s a).
Proof.
intros Cover CellFit BufFit KeyEarly ArrEnd Order D start Out Sys Scope Site SysTime C Bound Front Query Addr U P Run Time.
pose proof(Yn _ _ _ _ _ _ Sys Scope)as DispatchOut.
pose proof(Yn _ _ _ _ _ _ Out Sys)as SysRoot.
pose proof(Yn _ _ _ _ _ _ Scope Site)as Entry.
set(Catalog:=Ys5 bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)in*.
pose proof(@YEm HostMemory.HostMemory bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling)as AtFrame.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ DispatchOut Site))as Ms.
destruct(YeS _ _ _ _ _ _ _ _ _ _ Entry Run)as(vs&pc&ls&rt&a&mid&last&Args&Look&Account&Get&Next&Rest&Exit&Cl).
assert(Fn:FLOOKUP Yh(strlit "get_account")=Some([(strlit "addr",One)],(Yi guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mid:Catalog mid).
{ apply(YeGZ input ctxt s0 k out sys account_entry mid addr lower a
bs pl rows count bo arr tx log buf cell directory msg fence first floor owns ceiling
Cover CellFit BufFit ltac:(lia)D Out Sys Account(AtFrame s account_entry eq_refl C)Bound Front Query eq_refl U P Get).
pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YeS _ _ _ _ _ _ _ _ _ _ Next Rest)as(args&body&ls' &sh&v&post&last' &A&L&CodeSite&CodeRun&After&Ret&Exit' &_).
assert(Def:FLOOKUP Yh(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(YrY,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Mo(Yn _ _ _ _ _ _ Sys Next))as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in*end.
pose proof(AtFrame mid code_entry eq_refl Mid)as(Warm&Cc).
pose proof(Yoe code_entry bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover Warm)as Active.
pose proof(YeGc input ctxt s0 k out code_entry post v
bs pl rows count bo arr tx log buf cell directory floor ceiling CellFit BufFit KeyEarly ArrEnd
D Out(Yn _ _ _ _ _ _ Sys CodeSite)Active Cc CodeRun)as Done.
destruct Query as(Fit&Words).
pose proof(YiNg input ctxt s0 k sys dispatch s t addr rv lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)msg fence first owns Cover D SysRoot Scope Site U P SysTime(proj1 C)Order Front Addr Fit Words Run)as(WarmT&Keep).
split;[split;[exact WarmT|]|exact Keep].
exact(YAk post t bs pl rows count bo arr tx log buf cell directory floor ceiling(eq_trans Exit(eq_trans Exit'(YjL _ _ _ _ Ret)))(proj2 Done)).
Qed.
End QcU8.
Module QcU9.
Import HostMemory.
Import QcTv Qsj Qkm Qas Q5U Qdo QcU2.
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
Import QaA Qgf QbT Qar QT QU QWJ QacH QbF Qan Qaj QQ Qa6 QuU QFo Qab Qai Qga Qac6 QJ QaV Qac QcU1 QcU3 Qaa QN QG QCe Qaz QavG Qcu QtD QcU4 QcU8.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
Local Abbreviation ext:=(Yi guestFn_ext_code_of).
 
Theorem YiQe input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaI dispatch ->reached YaI dispatch Yjm warmed ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YaI,dispatch))) ->lower<=clock fin ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->let owns:=Yah base key stop in
Ys5 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ->Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->w2n bs<=w2n key ->Yax warmed ->evaluate(Yjm,warmed)=(None,fin) ->exists post last,reached Yjm warmed Yoa post/\
evaluate(Yoa,post)=(None,last) /\Yl fin=Yl last/\clock fin=clock last/\
Ys5 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)post/\
Yax post/\target_step sys warmed post bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active At U P Time FinTime Cover owns Catalog Key Al Room Low Links Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Mw.
pose proof(reached_root Yjm warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBG _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
assert(Query:query_owned owns key).
{ split;[pose proof(w2n_lt stop);lia|exact(YrX key stop base Al Room)]. }
assert(Cut:lower<=clock ef).
{ pose proof(YaO _ _ _ _ Entry)as Cl;rewrite Run,Call in Cl;cbn[snd]in Cl;lia. }
lazymatch type of Call with evaluate(_,?st)=_=>set(ex:=st)in*end.
pose proof(YEm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)warmed ex eq_refl Catalog)as Before.
destruct(YiQd input ctxt s0 k out sys dispatch ex ef key lower val
bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)
(fun b len Own=>or_introl(Cover b len Own))Cell Buf KeyEarly ArrEnd Order D Out Sys Active(Yn _ _ _ _ _ _ At Entry)Time Before Bound Front Query eq_refl U P Call Cut)as(Done&_).
pose proof(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active(Yn _ _ _ _ _ _ At Entry)))as Hit.
destruct(YEv input ctxt s0 k out ext ex D Out Hit)as(owner&nib&B&Nib&Above).
destruct Before as(Tables&Before).
pose proof Tables as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&Ts&_).
rewrite Bs in B;injection B as<-.
assert(Area:exists b len,owns b len/\w2n b<=w2n key/\w2n key+24<=w2n b+len).
{ exists key,(w2n stop-w2n key);split;[right;auto|lia]. }
pose proof(YiQY ex bs pl rows n bo arr tx log buf msg fence first owns key(fun b len Own=>or_introl(Cover b len Own))Tables Area)as Layout.
pose proof(YiQU input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout(YRJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front
ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P(Ycc warmed ex eq_refl Links)Call Cut)as Kept.
pose proof(YiQW input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout(YRJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front
ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P(Ycc warmed ex eq_refl Links)Call Cut)as Snap.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|split;[reflexivity|]]]].
split;[|split].
3:{ split.
2:{ intros Seed q Clear.
exact(target_ext_code sys q input ctxt s0 k out ex ef key lower val bs pl rows n bo arr tx log buf cell directory floor nib
D Out Hit Layout(YRJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before)Bound Nib Above Front
ltac:(lia)ltac:(lia)Cell Buf KeyEarly ArrEnd Al ltac:(pose proof(w2n_lt stop);lia)eq_refl U P
Clear(YdX sys warmed ex bs tx eq_refl Seed)
(proj1(Ycc warmed ex eq_refl Links bs tx Bs Ts))Call Cut). }
exact(YdX warmed ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))bs tx eq_refl(Ych warmed ex ef bs tx(YdX warmed warmed ex bs tx eq_refl(Yjd warmed bs tx))Snap)). }
2:{ exact(Ycc ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Kept). }
exact(YEm bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)ef(set_var(strlit "dcode")val(set_locals(locals warmed)ef))eq_refl Done).
Qed.
End QcU9.
Module QcUA.
Import Qdo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb1 QaA Qgf QbT Qar QY QT QbY Qky QU QZ8 Qav QbF Qan Qap Qaj QaH QQ Qa6 Qab Qai Qbl Qjz Qga Q5P QJ QaV Qac QcTp QcU4 QcU6 Qc0 Qaa QN QG Qaz QavH Qcu QtD QcU7 QcU9.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation body:=(Yi guestFn_process_unchecked_system_transaction).
 
Theorem YiQf input ctxt s0 k out sys dispatch ended post resumed lower rv
child msg bs pl rows n bo arr tx log buf cell directory floor fence first base:w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n bs<=floor ->w2n YG<=w2n bs ->Yak bs tx ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body sys ->reached body sys YaI dispatch ->reached YaI dispatch Ywu post ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock(snd(evaluate(YaI,dispatch))) ->lower<=clock ended ->YH child ->FLOOKUP(globals dispatch)(strlit "ev")=Some(ValWord child) ->Yj dispatch child 112=Word msg ->evaluate(YaI,dispatch)=(Some(panSem.Return rv),ended) ->Yl ended=Yl resumed ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->Ya post(strlit "msg")msg ->Ydf post child msg ->Ya1 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->Ygd post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->Yan post msg 152 first ->YaT post bs tx msg fence first base ->Yax post ->evaluate(Ywu,post)=(Ydy false rv,resumed) ->Yax ended/\target_step sys post ended bs tx arr.
Proof.
intros Cell Buf KeyEarly ArrEnd Bound Front Order D start Out Sys Active Post U P SysTime Time Fr Ev Link Run Return CoverBase Name Handle Group BoundPost First TablesPost Live TailPost.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Sys Active))as Dispatch.
pose proof(path_mapped _ _ _ _ M Dispatch)as Md.
assert(Cells:YdT child).
{ apply YkQ;rewrite<-(proj2 Md);apply(Ycg dispatch child _ Md Fr);[lia|reflexivity|lia|reflexivity]. }
destruct(YiPv post resumed rv child msg fence first bs pl rows n bo arr tx log buf cell directory floor base
CoverBase(path_mapped _ _ _ _ Md Post)Name Fr Handle Group BoundPost First TablesPost Live TailPost)as(gate&last&Gate&Exit&Guard&Cases).
pose proof(Yn _ _ _ _ _ _ Post Gate)as AtGate.
assert(LastTime:lower<=clock last).
{ pose proof(YaO _ _ _ _ AtGate)as Cl;rewrite Run,Guard in Cl;cbn[snd]in Cl;lia. }
assert(BsLow:88<=w2n bs)by(change(2701132496<=w2n bs)in Front;lia).
assert(Observe:forall s,reached YaI dispatch YfD s ->YaT s bs tx msg fence first base ->Ygd s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->evaluate(YfD,s)=(Some(panSem.Return rv),last) ->Yax s ->target_step sys post s bs tx arr ->Yax ended/\target_step sys post ended bs tx arr).
{ intros s At Tables Catalog Final Links Snap.
destruct(YiQc dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first base
CoverBase Md Ev Cells Fr Link start s last lower rv M Base U P Dispatch At Tables Catalog Final LastTime Links)as(_&_&Kept&Step&Saved).
split;[|exact(target_step_frame sys post last ended bs tx arr(eq_trans Return Exit)(target_step_trans sys post s last bs tx arr Snap(target_step_earlier sys s last bs tx arr BsLow Step Saved)))].
exact(Ycc last ended(eq_trans Return Exit)Kept). }
destruct Cases as[((At&Eval) &WarmGate&Catalog&L&SkipSnap&SkipKeep)|
(end_arm&key&stop&warmed&fin&Warmed&WarmRun&ArmFrame&Address&Al&Low&Room&WarmTables&Before&Good&WarmSnap&WarmKeep&AfterArm&Eval)].
- exact(Observe gate(Yn _ _ _ _ _ _ AtGate At)WarmGate Catalog Eval L(target_step_earlier sys post gate bs tx arr BsLow SkipSnap SkipKeep)).
- pose proof(Yn _ _ _ _ _ _ AtGate Warmed)as AtWarm.
assert(FinTime:lower<=clock fin).
{ pose proof(YaO _ _ _ _ AtWarm)as Cl;rewrite Run,WarmRun in Cl;cbn[snd]in Cl;lia. }
destruct(YiQe input ctxt s0 k out sys dispatch warmed fin key stop lower
bs pl rows n bo arr tx log buf cell directory floor msg fence first base Cell Buf KeyEarly ArrEnd Bound Front Order D Out Sys
Active AtWarm U P SysTime FinTime CoverBase(conj WarmTables Before)Address Al Room Low Good WarmRun)as(done_&tail&At&Tail&TailFrame&_& (Tables&Code) &Links&ExtSnap).
pose proof(Yn _ _ _ _ _ _ AtWarm At)as AtTail.
set(owns:=Yah base key stop)in*.
assert(Cover:forall b len,base b len ->owns b len)by(intros;now left).
destruct(YiQb dispatch child msg bs pl rows n bo arr tx log buf cell directory floor fence first owns(fun b len Own=>or_introl(CoverBase b len Own))Md Ev Cells Fr Link done_ tail AtTail Tables Code Tail Links)as(AfterTables&AfterCatalog&Held&ResultSnap&ResultKeep).
pose proof(eq_trans ArmFrame TailFrame)as Frame.
assert(EndSnap:target_step sys post end_arm bs tx arr).
{ exact(target_step_frame sys post tail end_arm bs tx arr Frame(target_step_trans sys post warmed tail bs tx arr(target_step_earlier sys post warmed bs tx arr BsLow WarmSnap WarmKeep)
(target_step_trans sys warmed done_ tail bs tx arr ExtSnap(target_step_earlier sys done_ tail bs tx arr BsLow ResultSnap ResultKeep)))). }
apply(Observe end_arm(Yn _ _ _ _ _ _ AtGate AfterArm));[| |exact Eval|exact(Ycc tail end_arm Frame Held)|exact EndSnap].
+change(YaT(Yl end_arm)bs tx msg fence first base);rewrite Frame.
exact(YAY tail bs tx msg fence first owns base Cover AfterTables).
+exact(YAk tail end_arm bs pl rows n bo arr tx log buf cell directory floor(w2n fence)Frame AfterCatalog).
Qed.
End QcUA.
Module QxE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QY QT Qd5 Qap Qak QnA Qai QdG QpW Qer Qaf QJ Qac Qb4 Qq5 QN QG QjG QXI QjM Q9P.
Open Scope N_scope.
Import QbM4 QX5 Q6f Qct Qn3 Qdj QbY QjA QjW Qi0 QdF QZp Qga QQ Qaj Qab Qao Qw7.
Import QkT Qj4 QoB Qj8 Qc7 Q2D.
 
Definition Yif {F}(start:state 64 F)(cut:N):=forall x en r fin ev rec msg,cut<=clock x ->reached QG.entry_call start Yce x ->reached QG.entry_call start prologue en ->Yl en=Yl x ->YpN x ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->Yb68 r ->cut<=clock fin ->Yj en ev 112=Word msg ->~YiC en msg ->Yfvy en.
Lemma Y4B {F}(start:state 64 F)low high:low<=high ->Yif start low ->Yif start high.
Proof.
intros Le Sites x en r fin ev rec msg Cut Origin Site Frame Root Fr Floor Gap Run End Time Ptr Busy.
exact(Sites x en r fin ev rec msg ltac:(lia)Origin Site Frame Root Fr Floor Gap Run End ltac:(lia)Ptr Busy).
Qed.
End QxE.
Module QcUB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPm QZ QCb QbNw QzP QaR QbC QaK Qag QiZ Qai QdL Qmi QY Qfe QJ Qaf QG Qah QQ QN QT Qab Qe9 QbB Qae QaG Qad Qaj QU.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbPn Qe2 Qdj QaM QaF Qcc QqG QbPp QAl QbPq QbPr.
Import Qaa QbPs Qej QcCE QbIA QbLX Q6f QbY Qbl QPW Qbf Qbg Qn1 QeJ QfG QM3 QbI8 QtK SiteTracker Qao QbNw.
Theorem YiQg input ctxt s0 k prep depth entry lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yg5P start(lower+1) ->reached QG.entry_call start preparation prep ->lower<=clock prep ->reached preparation prep YaY depth ->Yy depth=Yy prep ->reached YaY depth Yct entry ->Yfjg entry.
Proof.
intros D start U P Cases At Time Step Same Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ At Step)as Depth;pose proof(path_mapped _ _ _ _ M Depth)as Md.
destruct(Yg5Q start prep(proj1 M)At)as(o&ls&rt&ev&t&arg&Ro&Enter&Run&Eq&_).
assert(T:lower<=clock t)by(now rewrite Eq in Time).
destruct(Y1R input ctxt s0 k o ls rt t ev lower D U P Ro Enter Run T)as(_&Fr&Ev&_).
assert(Active:YF prep ev)by(rewrite Eq;exact Ev).
destruct(Yd9I input ctxt s0 k prep ev lower D U P At Time Active)as(msg&Message&_).
assert(ActiveDepth:YF depth ev)by(unfold YF;rewrite(f_equal snd Same:globals depth=globals prep);exact Active).
assert(Link:Yj depth ev 112=panSem.Word msg)by(unfold Yj;rewrite(f_equal fst Same:memory depth=memory prep);exact Message).
assert(Cells:YdT ev)by(apply YkQ;rewrite<-(proj2 Md);apply(Ycg depth ev _ Md Fr);[lia|reflexivity|lia|reflexivity]).
destruct(YfBt depth entry ev msg Md ActiveDepth Cells Link Visit)as(te&cnt&Env&Count&Pos).
pose proof(Yg5R input ctxt s0 k prep depth lower ev msg te cnt D U P Cases At Time Same ActiveDepth Link Env Count Pos)as Words.
pose proof(Yg1V depth entry ev msg Md ActiveDepth(Ycg depth ev 112 Md Fr ltac:(lia)eq_refl)Link Visit Words)as Seed.
exact(YfuH input ctxt s0 k entry D(Yn _ _ _ _ _ _ Depth Visit)Seed).
Qed.
End QcUB.
Module QcUC.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbKh QbLV QbLS QbKf QM3 QbMB QbM9 QbI8 QtK QbKg QbKd QbLU QaA QgJ Qar QaR QG Qaf QJ SiteTracker Qci QT QN QU Qd0 Qaz Qao.
Open Scope N_scope.
 
Definition YiQh {F}(en:state 64 F):=forall gate g u,lreach Yct en Yjz gate ->reached Yjz gate(bodyof g)u ->
(In g Yfre \/g=strlit "get_code") ->exists written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns,Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\
Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\
(g=strlit "get_code" ->forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len).
Lemma YiQi {F}(en:state 64 F):code en=Yh ->YiQh en ->Yftg en/\Yfw7 en/\Yfw3 en.
Proof.
intros C Cats.
split.
- intros gate w d Pre Order W D;split.
+intros g u I At.
destruct(Cats gate g u Pre At(or_introl I))as(w' &d' &bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&msg&fence&first&owns&W' &D' &Layout&_).
unfold Ya in W,D,W',D';rewrite W in W';rewrite D in D';injection W' as<-;injection D' as<-.
eapply Yfrc;exact Layout.
+intros u hp a b At Ptr Pair.
rewrite<-YfrN in At.
destruct(Cats gate(strlit "get_code")u Pre At(or_intror eq_refl))as(w' &d' &bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&msg&fence&first&owns&W' &D' &Layout&Regions).
unfold Ya in W,D,W',D';rewrite W in W';rewrite D in D';injection W' as<-;injection D' as<-.
eapply YftX;[exact Layout|exact(Regions eq_refl)|exact Ptr|exact Pair].
- split.
+intros g u I At.
destruct(Yfrl en u _ C At(or_introl(ex_intro _ g(conj I eq_refl))))as(gate&Pre&Sub).
destruct(Cats gate g u Pre Sub(or_introl I))as(w&d&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&msg&fence&first&owns&_&_&Layout&_).
destruct Layout as(h&a&b&X&_&_&_&_&_&_&_&Scan&_).
exists bs,tx,msg,fence,first,owns;exact(proj1 Scan).
+intros u At;destruct(Yfrl en u _ C At(or_intror eq_refl))as(gate&Pre&Sub).
rewrite<-YfrN in Sub.
destruct(Cats gate(strlit "get_code")u Pre Sub(or_intror eq_refl))as(w&d&bs&pl&rows&n&bo&arr&tx&log&buf&ws&dir&floor&packet&stop&msg&fence&first&owns&_&_&Layout&Regions).
destruct Layout as(h&a&b&X&_&_&_&_&_&_&_&Scan&_).
exists bs,tx,msg,fence,first,owns,64;split;[exact(proj1 Scan)|split;[apply(Regions eq_refl);left;apply active_key_region|lia]].
Qed.
Import QbMA QbM6 QbM5 QbJ7 QbIC QaD QeJ QbIP QbIR QbIb Qaj QQ Qaa.
Import finite_map.
End QcUC.
Module QcUD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3 QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbJ4 QbIb QbJ5 QIw Qcp QQW QY Qdc QbJ6 QacQ QbC Qcl QaT QbX Qgg Qak Ql7 Qfh QbI2 QmI Qnq Qc6 QaI QcR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPm QZ QCb QbNw QzP QaR QbC QaK Qag QiZ Qai QdL Qmi QY Qfe QJ Qaf QG Qah QQ QN QT Qab Qe9 QbB Qae QaG Qad Qaj QU.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbPn Qe2 Qdj QaM QaF Qcc QqG.
Import QbPq.
Import QbPs QcCE QbIA QbLX Q6f QbY Qbl QPW Qbf Qbg Qn1 QfG QtK SiteTracker Qao QbNw.
Import Qav Quk Qdm QcCC Qul QbPr Qw3 QbPp Qdg Qfn Qa4 QaX QAl QcUB QbLS QbKf QbKg QbKd QbIC QaD QeJ QbKh Qaa Qci QHr QaA Qar.
Import QWn QcUC Qej QbLR QbLT QbLV QbM5 QbJ7 QM3 QbI8.
Local Opaque evaluate Yh guestAst.
 
Definition YiQj {F}(lower:N):YftN F:=fun s written claim=>lower<=clock s ->Yfta s written ->claim.
 
 
Definition YiQk {F}(lower:N)(en:state 64 F):=forall gate g u,lreach Yct en Yjz gate ->reached Yjz gate(bodyof g)u ->lower<=clock u ->
(In g Yfre \/g=strlit "get_code") ->exists written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns,Ya gate(strlit "written")written/\Ya gate(strlit "set_for")second/\
Yk2 written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns u(fun _ _=>False) /\
(g=strlit "get_code" ->forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len).
Definition YiQl {F}(lower:N)(en:state 64 F):=forall site u xs b ls rt,reached Yct en site u ->YN site(strlit "warm_address")xs ->QJ.entry_call u(strlit "warm_address")xs b ls rt ->let e:=set_locals ls(dec_clock u)in lower<=clock e ->exists hp child warm,Yo e hp/\w2n hp<=w2n Yz/\
FLOOKUP(globals e)(strlit "ev")=Some(ValWord child) /\Yj e child 168=Word(Yx warm) /\
Ybd e hp warm/\
(forall gate written second a d,lreach Yct en Yjz gate ->lreach Yjz gate site u ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->YdQ u hp(YsS Yml written)[auth_row written a;auth_row second d] ->forall row,List.In row[auth_row written a;auth_row second d] ->Yaw(YZ row)warm).
 
End QcUD.
Module QcUE.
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
Import list.
Import pan_commonProps.
Import words.
Import alignment.
Import lemmas.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbI5 Q6O QmI Qd0 QG QbEA Qeq QDb QDC Q2B Qav Qaj Qay QbI6 QbI9 QcA QbIA QbIU Qiv QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QbU Q1p QpQ QbIb QdK QjC Q9E QbIz QbJ0 QbJ1 QbJ7 QbKc QbHk Qb3h QxK Qkx Qo3 QyG QbEC QjO Qcd Qkc Qqs Qj1 Qaz Qca Qcq QeR Qan Qez Qb1 Qfd Qig Qcj QmQ Qib Qbs Qep QkB Qev Qcm QnF Qk4 QeS Qys Qkt QCw Ql5 QOk QaP QbP Qjs QdW Qbh Qdh Qbd QcK Qm0 Qd8 QiG Qb2y Qb30 QDp QTJ Qb3p QiL Qb3q QFQ QFt Qi5 Qtn QbKx Qb8S QCc QIw Qdc QbA Qa3 Qaq Qjn QU QaB Qad Qae QGM QQ QQW Qhv Qcp QbQ QaU Q0h QT Qoy Qip Qlx Qah Qnq QN Ql7 Qaf Qb73 Qbq Qa9 QaH QaQ QaW Qax9 Qnm QqJ QwG Qci Q18 QbL Qcs Qi3 QaM Qco Qao Qfl QfE QdA Qax Qbj QfR QhC SiteTracker Qab Qaa QJ QKZ QcN Qc6 QgU QaD Qar QZ QZi QaA QY Qbe QbF QdB QaR Qb8R Qbo QbKs Qdz QbKw Q6C QbLG Q19 QaS QpD QHM QWY QZX Q2a QbKy QaI Qfh Qas Qb9 QbKz QbKv QbI8 Qac QbKd QbLH QbLI.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Local Abbreviation publish:=(Yi guestFn_jset).
Local Abbreviation code_row:=(Build_record_table 48 32 32 8).
Local Abbreviation YrY:=(Yi guestFn_set_code).
Definition YiQm {F}(s:state 64 F)(dst:word 64):=exists hp row,Yo s hp/\Yx row=dst/\YaB s hp row.
Lemma YiQn {F}(s t:state 64 F)bs tx msg fence first owns h top spec dst log:Y7 s bs tx msg fence first owns ->Yo s h ->Yo t top ->w2n h<=w2n top ->owns log YJ ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word dst ->YiQm s dst ->memaddrs t=memaddrs s ->be t=be s ->Yxo s t h log ->Yeoh t spec dst.
Proof.
intros(hp&os&fs&ws&Hp&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_)H T Span Own Member Field(h1&row&H1&Addr1&Rdy)Dom Byte Write.
pose proof(eq_trans(eq_sym Hp)H)as Equal;injection Equal as<-.
pose proof(eq_trans(eq_sym Hp)H1)as Equal;injection Equal as<-.
destruct(Ybn s tx _ fs _ Tx Member)as(xs&q&ys&Eq& (_&Sl) &_).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq&Apart).
assert(q=row)by(apply(Ya8 s hp hp q row Rq(YaQ s hp row Rdy));congruence).
subst q.
assert(After:YaB t top row).
{ apply(ready_frame s t hp top row Rdy Span Dom Byte).
intros b len a Seg[Lo Hi];pose proof(Apart _ _ _ _ Own Seg)as Far.
pose proof Rq as(Base&Width&Wide&Live).
pose proof(Ycw _ _ _ _ _ _ Live Base Wide b len Seg).
apply Write;unfold YV in Far;lia. }
right;intros p item Ptr Same Item;pose proof(eq_trans(eq_sym T)Ptr)as Ident;injection Ident as<-.
assert(item=row)by(apply(Ya8 t top top item row Item(YaQ t top row After));congruence).
subst item;exact After.
Qed.
Theorem YiQo {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns spec dst key val rv:let base:=Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybs st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped s ->(forall b len,base b len ->owns b len) ->Ybt s log ->YbO bs tx log bo arr floor ->List.In spec tx_rows ->record_offset spec<=64 ->Yj s tx(record_offset spec)=Word dst ->YiQm s dst ->Yb6(record_key_size spec)owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->reg s ->evaluate(publish,s)=(Some(panSem.Return rv),t) ->reg t/\forall b len a,owns b len ->YB b len a ->
~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a.
Proof.
intros base reg Ms Base(J&Cap) (Before&Bo&Arr&Tx&Floor)Member Off Slot Ready Query Tab K0 Value R Run.
pose proof(proj1 R)as(h&os&fs&ws0&Ptr&_&Max&BL&TL&MF&Ff&Fh&_&Ts&_&_&_&_&_&Bounds).
destruct(YYF publish s s t h log dst key val rv Ms Ptr Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value(reached_root _ _)Run)as(en&fin&v&top&count&Visit&Exec&End&_&T&K&V&Al&Span&_&Names&Dom&Byte&Write).
assert(Jown:owns log YJ)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yag false] ->FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YerQ s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R Ptr Top Al Span Before ltac:(lia)ltac:(lia)ltac:(lia)Jown Nm Dom Byte Write)as Ren.
assert(Strong:Yeoh en spec dst).
{ exact(YiQn s en bs tx msg fence first owns h top spec dst log(proj1 R)Ptr Top(proj1 Span)Jown Member Slot Ready Dom Byte Write). }
assert(Field:Yj en tx(record_offset spec)=Word dst).
{ rewrite<-Slot;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
destruct(Yer7 false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop spec dst key val v owns
Base(path_mapped _ _ _ _ Ms Visit)Ren Member Strong Field(proj1 Query)(proj2 Query)T K V Exec)as(_&RF&Cells).
split;[exact(Ygb fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End RF)|].
intros b len a O Cell Away;change(memory(Yl t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
Definition YiQp {F}(en:state 64 F)written second tx dst key:=forall hp a d,Yo en hp ->YdQ en hp(YsS Yml written)[auth_row written a;auth_row second d] ->exists bs pl rows n bo arr log buf ws dir floor msg fence first packet stop owns,Ybs en bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
YiQm en dst/\Yb6 32 owns key/\
(forall b len,Yah(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) /\
Ybt en log/\YbO bs tx log bo arr floor/\w2n log+YJ<=w2n written/\
forall row,List.In row[auth_row written a;auth_row second d] ->forall c k,YZ row c k ->exists b len,owns b len/\w2n b<=w2n c/\w2n c+k<=w2n b+len.
Theorem YiQq {F}(en t:state 64 F)written second tx tab key val rv:mapped en ->w2n written<=w2n second ->Yip en written second ->YiQp en written second tx tab key ->Ya en(strlit "t")tab ->Ya en(strlit "key")key ->Ya en(strlit "value")val ->Yj en tx 48=Word tab ->evaluate(publish,en)=(Some(panSem.Return rv),t) ->Yip t written second.
Proof.
intros M Order(hp&a&d&H&A&Cap&Group)Reg Tab Key Val Slot Run.
destruct(Reg hp a d H Group)as(bs&pl&rows&n&bo&arr&log&buf&ws&dir&floor&msg&fence&first&packet&stop&owns&R&Linked&Owned&Included&Names&Bounds&Before&Cover).
destruct(YiQo en t bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns code_row tab key val rv
M Included Names Bounds ltac:(unfold tx_rows;cbn[List.In];tauto)ltac:(cbn;lia)Slot
Linked Owned Tab Key Val R Run)as((Final&_) &Keep).
destruct publish_frontier_checks as(Mark&Pure&No).
destruct Final as(top&os&fs&ws0&Ptr&Al&Max&_).
assert(Init:YaJ(w2n hp)(globals en))by(exists hp;exact(conj H(conj(N.le_refl _)Cap))).
destruct(YVC _ _ _ _ _(proj1 M)Mark Pure No Init Run Logic.I)as(h&P&Size).
unfold Yo in Ptr;rewrite Ptr in P;injection P as<-.
exists top,a,d;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Size)|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);apply(Yxd en t hp top _ _ Group(proj1 Size)D B).
intros row c k cell I Seg In;destruct(Cover row I c k Seg)as(b&len&O&L&U).
apply(Keep b len cell O);destruct In as(Lo&Hi).
- unfold YB;lia.
- pose proof(proj1(Yde en hp row c k(proj1(proj1 Group row I))Seg))as Low.
destruct I as[<-|[<-|[]]];cbn[auth_row Yx]in Low;lia.
Qed.
Theorem YiQr {F}(en t:state 64 F)written second tx ptr n hash rv:mapped en ->base_addr en=n2w sourceBase ->w2n written<=w2n second ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Ya en(strlit "h")hash ->Ya en(strlit "code")ptr ->Ya en(strlit "code_len")n ->
(forall x tab,reached YiJ en publish x ->Ya x(strlit "key")hash ->Yj x tx 48=Word tab ->YiQp x written second tx tab hash) ->
(forall x,reached YiJ en(Yi guestFn_get_account)x ->YfrK(Yi guestFn_get_account)x written second) ->
(forall x,reached YiJ en(Yi guestFn_modify_state_commit)x ->YfsR x written second) ->Yip en written second ->evaluate(YiJ,en)=(Some(panSem.Return rv),t) ->Yip t written second.
Proof.
intros M Base Order Ts Hash Code Len Pub Get Commit Pair Run.
refine(Yfsu en(fun v=>Yip v written second)tx ptr n hash M _ _ _ _ _ t rv Ts Hash Code Len Run Pair).
- intros x y E;change(Yip(Yl x)written second ->Yip(Yl y)written second);now rewrite E.
- intros x(h&a&d&H&A&Cap&_);eauto.
- intros x y h top _ Fr _ Live.
exact(YuJ x y written second h top Live(table_heap_before _ _ _ _ Fr)(table_heap_after _ _ _ _ Fr)
(table_heap_aligned _ _ _ _ Fr)(table_heap_span _ _ _ _ Fr)(table_memory_domain _ _ _ _ Fr)
(table_byte_order _ _ _ _ Fr) (fun c _ Hi=>table_older_words _ _ _ _ Fr c Hi)Order).
- intros x y v tab desc Visit Tab K V Slot Live Ev.
exact(YiQq x y written second tx tab hash desc v(path_mapped _ _ _ _ M Visit)Order Live(Pub x tab Visit K Slot)Tab K V Slot Ev).
- intros b x y v[->| ->]Visit _ Live Ev.
+exact(YfsT x y written second v(path_mapped _ _ _ _ M Visit)
(eq_trans(YO1 _ _ _ _ Visit)Base)Order Live(Get x Visit)Ev).
+exact(YfsS x y written second v(path_mapped _ _ _ _ M Visit)Order Live(Commit x Visit)Ev).
Qed.
Theorem YiQs {F}(start en t:state 64 F)written second tx ptr n r:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YrY en ->w2n YG<=w2n written ->w2n written<=w2n second ->FLOOKUP(globals en)(strlit "ts")=Some(ValWord tx) ->Ya en(strlit "code")ptr ->Ya en(strlit "code_len")n ->
(forall u x tab hash,reached YrY en YiJ u ->Ya u(strlit "h")hash ->reached YiJ u(Yi guestFn_jset)x ->Ya x(strlit "key")hash ->Yj x tx 48=Word tab ->YiQp x written second tx tab hash) ->
(forall x,reached YrY en(Yi guestFn_get_account)x ->YfrK(Yi guestFn_get_account)x written second) ->
(forall x,reached YrY en(Yi guestFn_modify_state_commit)x ->YfsR x written second) ->Yip en written second ->evaluate(YrY,en)=(r,t) ->Yaf r ->Yip t written second.
Proof.
intros M Base Visit Low Order Ts Code Len Pub Get Commit Pair Run Good.
pose proof(path_mapped _ _ _ _ M Visit)as Me.
destruct r as[[| | | |rv|tag err|ev]|];try contradiction.
- pose proof Pair as(hp&a&d&H&A&Cap&G).
destruct(Yfsy en t hp n _ _ _ rv Me H Cap Len(Yft1 start en M Base Visit)Run)as(u&fin&At&Hash&Narg&Names&Ptr&Room&Keys&Dom&Byte&Mem&Rest&Back).
assert(Live:Yip u written second).
{ refine(YuJ en u written second hp _ Pair H Ptr(Ylx _ _)ltac:(lia)Dom Byte _ Order).
intros c L U;apply Mem;lia. }
change(Yip(Yl t)written second);rewrite Back.
refine(YiQr u fin written second tx ptr n hp rv(path_mapped _ _ _ _ Me At)
(eq_trans(YO1 _ _ _ _(Yn _ _ _ _ _ _ Visit At))Base)Order _ Hash _ Narg _ _ _ Live Rest).
+rewrite Keys;[exact Ts|cbn;tauto].
+unfold Ya;rewrite Names by discriminate;exact Code.
+intros x tab V K Slot;exact(Pub u x tab hp At Hash V K Slot).
+intros x V;exact(Get _(Yn _ _ _ _ _ _ At V)).
+intros x V;exact(Commit _(Yn _ _ _ _ _ _ At V)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YcCu(strlit "EvmErr")err(YrY,en)t Run)as(label&ex&v&At& -> &_).
pose proof(YaU _ _(proj1 code_avoids_evm)YrY en _ _(proj1 Me)(proj2 code_avoids_evm)At)as Bad;discriminate Bad.
Qed.
End QcUE.
Module QcUF.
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
Import words.
Import QbI3 QbHj QVw QbI4 QbHi QbQ QbI5 Q6O QGM Qbe Qd0 QbEA Qeq Qax Qbj QDb QDC Q2B Qay QbI6 QbI9 QCc QcA QbIU Qjn QbA Qas Qaq Qiv Qa3 QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qac Qbn QbI Qbt QbIa QrE QCM Qdy QbU Q1p QpQ QbJ4 QbIb QbJ5 QIw Qcp QQW Qdc QbJ6 QacQ Qcl QaT QbX Qgg Qak Ql7 Qfh QbI2 QmI Qnq Qc6 QaI QcR QbPm QZ QCb QzP QaR QbC QaK Qag QiZ Qai QdL Qmi QY Qfe QJ Qaf QG Qah QQ QN QT Qab Qe9 QbB Qae QaG Qad Qaj QU QbPn Qe2 Qdj QaM QaF Qcc QqG QbPq QbPs QcCE QbIA QbLX Q6f QbY Qbl QPW Qbf Qbg Qn1 QfG QtK SiteTracker Qao QbNw Qav Quk Qdm QcCC Qul QbPr Qw3 QbPp Qdg Qfn Qa4 QaX QAl QcUB QbLS QbKf QbKg QbKd QbIC QaD QeJ QbKh Qaa Qci QHr QaA Qar QWn QcUC Qej QbM5 QbJ7 QM3 QbI8 QbLR QbLV QbLT QbKv QbLH QHM QcUD QcUE.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition YiQt {F}(guard:YftN F)(query:YftI F)root(gate:state 64 F)site xs written second:=forall u b ls rt,lreach root gate site u ->QJ.entry_call u(strlit "set_code")xs b ls rt ->let e:=set_locals ls(dec_clock u)in
exists tx,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
(forall v x tab hash,reached b e YiJ v ->Ya v(strlit "h")hash ->reached YiJ v(Yi guestFn_jset)x ->Ya x(strlit "key")hash ->Yj x tx 48=Word tab ->guard x written(YiQp x written second tx tab hash)) /\
(forall x,reached b e(Yi guestFn_get_account)x ->query(Yi guestFn_get_account)x written second) /\
(forall x,reached b e(Yi guestFn_modify_state_commit)x ->guard x written(YfsR x written second)).
Definition YiQu {F}(guard:YftN F)(lookup:YftJ F)(query:YftI F)(en:state 64 F):=forall gate written second,lreach Yct en Yjz gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->forall site f xs,Yfl7 f=true ->Yo4 f=false ->YN site f xs ->f<>strlit "warm_address" ->if bool_decide(f=strlit "get_code")then lookup Yjz gate site xs written second
else if bool_decide(f=strlit "htab_set")then True
else if bool_decide(f=strlit "recover_authority")then True
else if account_query f then YftK query Yjz gate site f xs written second
else if bool_decide(f=strlit "increment_nonce")then YftP guard query Yjz gate site xs written second
else YiQt guard query Yjz gate site xs written second.
Definition YiQv {F}:=YiQu(@Yftb F)
(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True).
Definition YiQw {F}(lower:N):=YiQu(@YiQj F lower)
(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True).
Definition YiQx {F}(lower:N)(entry:state 64 F):=YiQk lower entry/\YiQw lower entry/\
(forall u,reached Yct entry(YKY false)u ->lower<=clock u ->exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\
owns log YJ/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall u,reached Yct entry(Yi guestFn_destroy_storage)u ->lower<=clock u ->Y29 u) /\YiQl lower entry.
Definition YiQy {F}(start:state 64 F)lower:=forall prep depth entry,reached QG.entry_call start preparation prep ->reached preparation prep YaY depth ->Yy depth=Yy prep ->reached YaY depth Yct entry ->YiQx lower entry.
Lemma YiQz {F}(g h:YftN F)(en:state 64 F):(forall s w c,g s w c ->h s w c) ->YiQu g(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True)en ->YiQu h(fun _ _ _ _ _ _=>True)(fun _ _ _ _=>True)en.
Proof.
intros Map Old gate written second Gate Order W S site f xs Ok Fee Here Warm.
specialize(Old gate written second Gate Order W S site f xs Ok Fee Here Warm).
destruct(bool_decide(f=strlit "get_code"));[exact Old|].
destruct(bool_decide(f=strlit "htab_set"));[exact Old|].
destruct(bool_decide(f=strlit "recover_authority"));[exact Old|].
destruct(account_query f);[exact Old|].
destruct(bool_decide(f=strlit "increment_nonce")).
- intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(Q&C);split;[exact Q|].
intros x X;exact(Map x written _(C x X)).
- intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(tx&Ts&J&Q&C).
exists tx;split;[exact Ts|split;[|split;[exact Q|]]].
+intros v x tab hash V H X K T;exact(Map x written _(J v x tab hash V H X K T)).
+intros x X;exact(Map x written _(C x X)).
Qed.
 
Theorem YiR0 {F}(entry:state 64 F):YiQx 0 entry ->YiQh entry/\YiQv entry/\
(forall u,reached Yct entry(YKY false)u ->exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\
owns log YJ/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall u,reached Yct entry(Yi guestFn_destroy_storage)u ->Y29 u) /\Yfn1 entry.
Proof.
intros(R&G&J&Dt&Wm);split;[|split;[|split;[|split]]].
- intros gate g u A B C;exact(R gate g u A B(N.le_0_l _)C).
- refine(YiQz _ _ entry _ G);intros s w c Old;exact(Old(N.le_0_l _)).
- intros u At;exact(J u At(N.le_0_l _)).
- intros u At;exact(Dt u At(N.le_0_l _)).
- intros site u xs b ls rt At Here Enter;exact(Wm site u xs b ls rt At Here Enter(N.le_0_l _)).
Qed.
End QcUF.
Module QcUG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc QdK QjC Q9E QbIz QbJ0 QbJ1 QbJ7 QbKc QbHk Qb3h QxK Qnm Qkx Qo3 QaU QyG Qco QaS QbKd.
Local Opaque arithmetic_reader arithmetic_read_only YeN bodyof Yh guestAst.
Import Q0h QbLJ QbIf QbLK QbLL.
Import QbLM QbLN QbIy QbKp QbLO QbKt Qvu QbG Qya Qau.
Import Q1u QO0 QbLP.
Import QbLQ QqJ QwG.
Definition prefix_accounts:=map strlit["account_exists";"get_pre_state_account"].
Example prefix_accounts_checked:forallb(fun f=>account_query f&&YeN Ylr(query_check 5)(bodyof f))prefix_accounts=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YiR1 {F}(start parent gate x z:state 64 F)written second tab q f xs b ls rt o:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct parent ->lreach Yct parent Yjz gate ->Ya gate(strlit "written")written ->w2n written<=w2n second ->
(tab=written \/tab=second) ->List.In f prefix_accounts ->lreach Yjz gate q x ->YN q f xs ->QJ.entry_call x f xs b ls rt ->Yip x written second ->evaluate(b,set_locals ls(dec_clock x))=(o,z) ->Yaf o ->
(forall k,List.In k YzQ ->YhR start k) ->
(forall v,reached Yct parent YvV v ->Y8 v) ->YftH gate written second ->Yip z written second/\Yxb z tab=Yxb x tab.
Proof.
intros M Base Root Pre W Order Which Member At Here Ent Pair E Good Cs Arena Inputs.
pose proof(proj1(forallb_forall _ _)prefix_accounts_checked f Member)as Checks;apply andb_true_iff in Checks as(Q&Checked).
pose proof(Yac _ _ _ _ At)as P.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _(Yac _ _ _ _ Pre)P))as ToX.
pose proof(entry_body _ _ _ _ _ _(YP _ _(proj1 M)_ _ ToX)Ent)as Id.
pose proof(YRW _ _ _ _ _ _ _ _ _ P Here Ent _ _(reached_root _ _))as V.
pose proof(YfsL start parent gate _ written second f b M Base Root Cs Arena Pre W V Q Id(Inputs q f xs x b ls rt At Q Here Ent))as Layout.
rewrite<-Id in Checked.
exact(YftC _(set_locals ls(dec_clock x))z written second tab 5 o(path_mapped _ _ _ _ M ToX)
(eq_trans(YO1 _ _ _ _ ToX)Base)Order Which Checked Layout(YYj x _ written second Order eq_refl eq_refl eq_refl Pair)E Good).
Qed.
Theorem YiR2 {F}(gate x z:state 64 F)written second q xs b ls rt o:mapped gate ->lreach Yjz gate q x ->w2n written<=w2n second ->Yfmq Yjz gate q xs written second ->Yip x written second ->QJ.entry_call x(strlit "get_code")xs b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(o,z) ->Yaf o ->Yip z written second/\Yxb z second=Yxb x second.
Proof.
intros M Path Order Catalog Pair Ent E Good.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Path))as Mx.
pose proof(entry_body _ _ _ _ _ _(proj1 Mx)Ent)as Id;rewrite YfrN in Id;subst b.
set(call:=set_locals ls(dec_clock x))in*.
destruct o as[[| | | |rv|tag err|ev]|];try contradiction.
- destruct Pair as(hp&a&d&H&A&Cap&G).
assert(Ge:YdQ call hp(YsS Yml written)[auth_row written a;auth_row second d]).
{ apply(Yxd x call hp hp _ _ G ltac:(lia)eq_refl eq_refl);reflexivity. }
destruct(Yfmo call z hp written second a d rv Mx Order H A Cap Ge(Catalog x _ ls rt Path Ent hp a d H G)E)as(top&Pt&Al&Size&New);split;[exists top,a,d;auto|].
exact(Yft7 x z hp top _(proj1(proj1 G _(or_intror(or_introl eq_refl))))(proj1(proj1 New _(or_intror(or_introl eq_refl))))).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct Ent as(vs&_&L&_);rewrite(proj1 Mx)in L;exfalso.
exact(YhT(strlit "get_code")ltac:(vm_compute;reflexivity)_ _ _ _ L call z err(proj1 Mx)E).
Qed.
End QcUG.
Module QcUH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc QdK QjC Q9E QbIz QbJ0 QbJ1 QbJ7 QbKc QbHk Qb3h QxK Qnm Qkx Qo3 QaU QyG Qco QaS QbKd.
Local Opaque arithmetic_reader arithmetic_read_only YeN bodyof Yh guestAst.
Import Q0h QbLJ QbIf QbLK QbLL.
Import QbLM QbLN QbIy QbKp QbLO QbKt Qvu QbG Qya Qau.
Import Q1u QO0 QbLP.
Import QbLQ QbIe Qnq QbI2 Qalg Qm8 QbIX.
Import QcUG.
Example valid_insert_sites:allcalls(strlit "htab_set")YiA=
[YflK(strlit "written");YflK(strlit "set_for")].
Proof. vm_compute;reflexivity. Qed.
Theorem YiR3 {F}(start parent gate chosen x t:state 64 F)ev written second key q xs b ls rt o:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct parent ->FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach Yct parent Yjz gate ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->lreach Yjz gate YiA chosen ->w2n written+88<=w2n second ->Yip chosen written second ->Yxb chosen written<=w2n key ->Ya chosen(strlit "authority")key ->lreach YiA chosen q x ->Yfs2(strlit "set_for")q=false ->YN q(strlit "htab_set")xs ->QJ.entry_call x(strlit "htab_set")xs b ls rt ->Yip x written second ->evaluate(b,set_locals ls(dec_clock x))=(o,t) ->Yaf o ->
(forall k,List.In k YzQ ->YhR start k) ->
(forall v,reached Yct parent YvV v ->Y8 v) ->YftH gate written second ->Yip t written second/\Yxb t second=Yxb x second.
Proof.
intros M Base Root Ev EvLo EvHi Pre W S Body Order Pair Bound Kc Path Off Here Ent Rows E Good Cs Arena Inputs.
pose proof(YfF _ _ _ _ _ _ Path Here)as In;rewrite valid_insert_sites in In.
assert(Args:xs=YflK(strlit "written")).
{ destruct In as[<-|[<-|[]]];[reflexivity|]. destruct q;try contradiction;destruct Here as[-> ->];discriminate Off. }
subst xs.
assert(Mark:Yfs2(strlit "written")q=true)by(destruct q;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(Yp0 _ _ _ _ _ _ Body Path)as Full.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Pre))as Gate.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Gate(Yac _ _ _ _ Full)))as C.
destruct(Ydl x _ _ b ls rt _ _ _ 0%nat _ _ C Ent YfjF eq_refl eq_refl)as(tab&_&Read&Tab).
change(Ya x(strlit "written")tab)in Read.
unfold Ya in Read;rewrite(YiR _ _ _ _ _(proj1(proj2 pair_local_scope))Full),W in Read;injection Read as<-.
destruct selection_shapes as(_&_&_&_&_&_&_&Stable).
assert(Kx:Ya x(strlit "authority")key)by(unfold Ya;rewrite(YiR _ _ _ _ _ Stable Path);exact Kc).
pose proof(proj2(YftF start parent gate chosen x ev written second q key M Base Root Ev EvLo EvHi Pre W Body ltac:(lia)Pair Bound Path Mark Cs Arena(fun site args v bd loc sh At Call Enter=>Inputs site(strlit "account_exists")args v bd loc sh(Yp0 _ _ _ _ _ _ Body At)ltac:(vm_compute;reflexivity)Call Enter)))as End.
destruct(Yfmm start gate q _ written second M Base Gate Order W S Here x b ls rt o t Full Rows Ent E Good)as(New&Keep).
- intros dst k T K;unfold Ya in T,Tab,K,Kx;rewrite Tab in T;rewrite Kx in K;injection T as<-;injection K as<-;exact End.
- split;[exact New|apply(Keep second(or_intror eq_refl));intro Bad;unfold Ya in Tab,Bad;rewrite Tab in Bad;injection Bad as Eq;rewrite Eq in Order;lia].
Qed.
End QcUH.
Module QcUI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc QdK QjC Q9E QbIz QbJ0 QbJ1 QbJ7 QbKc QbHk Qb3h QxK Qnm Qkx Qo3 QaU QyG Qco QaS QbKd.
Local Opaque arithmetic_reader arithmetic_read_only YeN bodyof Yh guestAst.
Import Q0h QbLJ QbIf QbLK QbLL.
Import QbLM QbLN QbIy QbKp QbLO QbKt Qvu QbG Qya Qau.
Example account_exists_end_quote:YeN Ylr(query_check 5)(Yi guestFn_account_exists)=true.
Proof. vm_compute;reflexivity. Qed.
Import QcUH QbLQ QcUG.
Lemma YiR4 f:Yfs4 f=true ->Yo4 f=false ->arithmetic_reader 8 f=false ->List.In f prefix_accounts \/f=strlit "get_code" \/f=strlit "htab_set".
Proof.
intros Write Fee No;unfold Yfs4 in Write;apply orb_true_iff in Write as[Left|Right].
- unfold Yfs3 in Left;apply existsb_exists in Left as(g&In&Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]];first[solve[left;cbn;tauto]|solve[vm_compute in Fee,No;congruence]].
- apply existsb_exists in Right as(g&In&Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];first[solve[left;cbn;tauto]|solve[right;auto]|solve[vm_compute in No;congruence]].
Qed.
Theorem YiR5 {F}(start parent gate chosen u:state 64 F)ev written second site(key:word 64):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct parent ->FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach Yct parent Yjz gate ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->lreach Yjz gate YiA chosen ->w2n written+88<=w2n second ->Yip chosen written second ->Yxb chosen written<=w2n key ->Yxb chosen second<=w2n key ->Ya chosen(strlit "authority")key ->lreach YiA chosen site u ->Yfs2(strlit "set_for")site=true ->
(forall k,List.In k YzQ ->YhR start k) ->
(forall v,reached Yct parent YvV v ->Y8 v) ->YftH gate written second ->
(forall q xs,YN q(strlit "get_code")xs ->Yfmq Yjz gate q xs written second) ->Yip u written second/\Yxb u second<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Prefix W S Suffix Order Pair BoundW Bound Kc Site Hit Cs Arena Inputs Codes.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix))as Gate.
pose proof(Yn _ _ _ _ _ _ Gate(Yac _ _ _ _ Suffix))as Chosen.
pose proof(path_mapped _ _ _ _ M Chosen)as Mc.
set(P:=fun x:state 64 F=>Yip x written second/\Yxb x second<=w2n key).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Data Dom Byte(Rows&End);split;[exact(YYj x y written second ltac:(lia)Data Dom Byte Rows)|].
assert(Keep:Yxb y second=Yxb x second).
{ apply YflN;unfold Yj;now rewrite(f_equal fst Data:memory y=memory x). }
now rewrite Keep. }
refine(YftA YiA chosen P(Yfs2(strlit "set_for"))Ylr Yfs4
Mc(fun x y _=>Same x y)_ _(proj2 authority_setter_prefixes)site u(conj Pair Bound)Site Hit).
- intros q Leaf x o z Path Live E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(Same x z(Ydq no_reads Yhb q Leaf x z o(Yc2 _ _ _ _(proj1 Mc)Path)E)D B Live).
- intros q f xs Off Ok Here x b ls rt o z Path(Rows&End)Ent E Good.
pose proof(Yp0 _ _ _ _ _ _ Suffix Path)as Full.
assert(Step:Yip z written second/\Yxb z second=Yxb x second).
{ destruct(Yo4 f)eqn:Fee.
- exact(YftE parent gate ev written second second q f xs(path_mapped _ _ _ _ M Root)Ev EvLo EvHi
Prefix ltac:(lia)(or_intror eq_refl)Fee x b ls rt o z Full Rows Ent E).
- destruct(arithmetic_reader 8 f)eqn:Read.
+destruct Ent as(vs&_&Look&_);pose proof(Yc2 _ _ _ _(proj1 Mc)Path)as C;rewrite C in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
pose proof(YbV 8 f Read _ _ _ _ Look(set_locals ls(dec_clock x))z o C E)as Data.
split;[exact(YYj x z written second ltac:(lia)Data D B Rows)|].
apply YflN;unfold Yj;now rewrite(f_equal fst Data:memory z=memory x).
+destruct(YiR4 f Ok Fee Read)as[Account|[->| ->]].
*exact(YiR1 start parent gate x z written second second q f xs b ls rt o M Base Root Prefix W ltac:(lia)
(or_intror eq_refl)Account Full Here Ent Rows E Good Cs Arena Inputs).
*exact(YiR2 gate x z written second q xs b ls rt o(path_mapped _ _ _ _ M Gate)Full ltac:(lia)
(Codes q xs Here)Rows Ent E Good).
*exact(YiR3 start parent gate chosen x z ev written second key q xs b ls rt o M Base Root Ev EvLo EvHi
Prefix W S Suffix Order Pair BoundW Kc Path Off Here Ent Rows E Good Cs Arena Inputs). }
split;[exact(proj1 Step)|rewrite(proj2 Step);exact End].
Qed.
End QcUI.
Module QcUJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc QdK QjC Q9E QbIz QbJ0 QbJ1 QbJ7 QbKc QbHk Qb3h QxK Qnm Qkx Qo3 QaU QyG Qco QaS QbKd.
Local Opaque arithmetic_reader arithmetic_read_only YeN bodyof Yh guestAst.
Import Q0h QbLJ QbIf QbLK QbLL.
Import QbLM QbLN QbIy QbKp QbLO QbKt Qvu QbG Qya Qau.
Import QO0 Qalg.
Definition Y6W:=match Ygk with While _ body=>body|_=>Skip end.
Example before_selection_quote:before_setter YfmU Ylr(arithmetic_reader 8)Y6W=true/\
YfmU Y0v=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YiR6 {F}(en before:state 64 F)written second:mapped en ->w2n written<=w2n second ->Yip en written second ->lreach Y6W en Y0v before ->Yip before written second.
Proof.
intros M Order Init Path.
refine(YftA Y6W en(fun v=>Yip v written second)YfmU Ylr(arithmetic_reader 8)M(fun x y _=>YYj x y written second Order)_ _(proj1 before_selection_quote)Y0v before Init Path(proj2 before_selection_quote)).
- intros q Leaf x o z P Pair E Flow;destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(YYj x z written second Order(Ydq no_reads Yhb q Leaf x z o(Yc2 _ _ _ _(proj1 M)P)E)D B Pair).
- intros q f xs Off Read Here x b ls rt o z P Pair(vs&Args&Look&Tick)E Flow.
pose proof(Yc2 _ _ _ _(proj1 M)P)as C;rewrite C in Look.
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(YYj x z written second Order(YbV 8 f Read _ _ _ _ Look(set_locals ls(dec_clock x))z o C E)D B Pair).
Qed.
Example iteration_setter_scope:inside_mark YfmS YfmT Y6W=true/\
List.filter YfmS(subs Y6W)=[Dec(strlit "authority")One(panLang.Const(n2w 0))YfmV].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YiR7 {F}(en u:state 64 F)q args key written second:mapped en ->w2n written<=w2n second ->Yip en written second ->lreach Y6W en q u ->YN q(strlit "htab_set")args ->Ya u(strlit "authority")key ->exists before chosen,lreach Y6W en Y0v before/\Yip before written second/\
Ya before(strlit "authority")(n2w 0) /\evaluate(YC7,before)=(None,chosen) /\
Ya chosen(strlit "authority")key/\key<>n2w 0/\lreach YiA chosen q u.
Proof.
intros M Order Init Path Here K.
destruct(YfmY Y6W en u q args key(proj1 iteration_setter_scope)(proj2 iteration_setter_scope)Path Here K)as(before&chosen&Visit&Rest).
exists before,chosen;exact(conj Visit(conj(YiR6 en before written second M Order Init Visit)Rest)).
Qed.
End QcUJ.
Module QcUK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc QdK QjC Q9E QbIz QbJ0 QbJ1 QbJ7 QbKc QbHk Qb3h QxK Qnm Qkx Qo3 QaU QyG Qco QaS QbKd.
Local Opaque arithmetic_reader arithmetic_read_only YeN bodyof Yh guestAst.
Import Q0h QbLJ QbIf QbLK QbLL.
Import QbLM QbLN QbIy QbKp QbLO QbKt Qvu QbG Qya Qau.
Import Q1u QO0 QbLP.
Import QbLQ QbIe Qnq QbI2 Qalg Qm8 QbIX.
Import QcUI QcUJ QcUH.
Theorem YiR8 {F}(start parent gate iter u:state 64 F)ev written second site xs b ls rt tab key:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct parent ->FLOOKUP(globals parent)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->lreach Yct parent Yjz gate ->Yfn1 parent ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->FLOOKUP(globals start)Yhy=Some(ValWord(n2w 0)) ->w2n written+88<=w2n second ->YN site(strlit "htab_set")xs ->lreach Yjz gate Y6W iter ->Yip iter written second ->lreach Y6W iter site u ->(forall k,List.In k YzQ ->YhR start k) ->
(forall v,reached Yct parent YvV v ->Y8 v) ->YftH gate written second ->
(forall q args,YN q(strlit "get_code")args ->Yfmq Yjz gate q args written second) ->QJ.entry_call u(strlit "htab_set")xs b ls rt ->Ya(set_locals ls(dec_clock u))(strlit "t")tab ->Ya u(strlit "authority")key ->Yxb u tab<=w2n key.
Proof.
intros M Base Root Ev EvLo EvHi Pre Warm W S Zero Order Here Iter Init Visit Cs Arena Queries Codes Ent Tab K.
pose proof(Yp0 _ _ _ _ _ _ Iter Visit)as Path.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Pre))as Gate.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Gate(Yac _ _ _ _ Iter)))as Mi.
destruct(YiR7 iter u site xs key written second Mi ltac:(lia)Init Visit Here K)as(before&chosen&P&Seed&K0&Test&Kc&NZ&Suffix).
destruct(YftG _ gate before chosen key(Yp0 _ _ _ _ _ _ Iter P)Test Kc NZ)as(Cond&Body).
assert(Bounds:forall local,local=written \/local=second ->Yip chosen written second/\Yxb chosen local<=w2n key).
{ intros local Which;exact(YftD start parent gate before chosen written second local key M Base Root Pre Warm W S Zero
Cond ltac:(lia)Which Seed K0 Test Kc NZ Cs Arena(fun q args x bd loc sh V Call Enter=>Queries q(strlit "validate_authorization_checks")args x bd loc sh(Yp0 _ _ _ _ _ _ Cond V)ltac:(vm_compute;reflexivity)Call Enter)). }
destruct(Bounds written(or_introl eq_refl))as(Pair&Bw).
pose proof(YfF _ _ _ _ _ _ Suffix Here)as Args;rewrite valid_insert_sites in Args.
destruct Args as[<-|[<-|[]]].
- assert(Dest:Yfs2(strlit "written")site=true)by(destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _(Yac _ _ _ _ Pre)(Yac _ _ _ _ Path)))as From.
destruct(Ydl u _ _ b ls rt _ _ _ 0%nat _ _(YP _ _(proj1 M)_ _ From)Ent YfjF eq_refl eq_refl)as(dst&_&Read&Arg).
unfold Ya in Arg,Tab;rewrite Tab in Arg;injection Arg as<-.
change(Ya u(strlit "written")tab)in Read.
unfold Ya in Read;rewrite(YiR _ _ _ _ _(proj1(proj2 pair_local_scope))Path),W in Read;injection Read as<-.
exact(proj2(YftF start parent gate chosen u ev written second site key M Base Root Ev EvLo EvHi Pre W Body ltac:(lia)Pair Bw Suffix Dest Cs Arena(fun q args x b ls rt Path Call Ent=>Queries q(strlit "account_exists")args x b ls rt(Yp0 _ _ _ _ _ _ Body Path)ltac:(vm_compute;reflexivity)Call Ent))).
- assert(Dest:Yfs2(strlit "set_for")site=true)by(destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _(Yac _ _ _ _ Pre)(Yac _ _ _ _ Path)))as From.
destruct(Ydl u _ _ b ls rt _ _ _ 0%nat _ _(YP _ _(proj1 M)_ _ From)Ent YfjF eq_refl eq_refl)as(dst&_&Read&Arg).
unfold Ya in Arg,Tab;rewrite Tab in Arg;injection Arg as<-.
change(Ya u(strlit "set_for")tab)in Read.
unfold Ya in Read;rewrite(YiR _ _ _ _ _(proj2(proj2 pair_local_scope))Path),S in Read;injection Read as<-.
exact(proj2(YiR5 start parent gate chosen u ev written second site key M Base Root Ev EvLo EvHi Pre W S Body Order Pair
Bw(proj2(Bounds second(or_intror eq_refl)))Kc Suffix Dest Cs Arena Queries Codes)).
Qed.
End QcUK.
Module QcUL.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Open Scope N_scope.
Local Opaque evaluate.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3.
Import QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc QdK QjC Q9E QbIz QbJ0 QbJ1 QbJ7 QbKc QbHk Qb3h QxK Qnm Qkx Qo3 QaU QyG Qco QaS QbKd.
Local Opaque arithmetic_reader arithmetic_read_only YeN bodyof Yh guestAst.
Import Q0h QbLJ QbIf QbLK QbLL.
Import QbLM QbLN QbIy QbKp QbLO QbKt Qvu QbG Qya Qau.
Import QO0 Qalg Qcl QcUJ.
Definition YiR9(p:prog 64):=match p with|Dec k _ _ _=>bool_decide(k=strlit "auth")|_=>false end.
Definition YiRA(p:prog 64):=YiR9 p||Ylr p.
Example iteration_traversal_checks:YeN YiRA(fun _=>false)Yjz=true/\
forallb(fun p=>negb(YiRA p) ||forallb(fun q=>negb(Yfml q))(subs p))(subs Yjz)=true/\
List.filter YiR9(subs Yjz)=[Y6W] /\
List.filter(Yi4 YiR9)(subs Yjz)=[Ygk] /\
inside_mark YiR9 Yfku Yjz=true/\
YeN YflA YflB Y6W=true/\
forallb(fun p=>negb(YflA p) ||forallb(fun q=>negb(Yfku q))(subs p))(subs Y6W)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YiRB {F} mark p(s:state 64 F)q u:lchild p s q u ->mark q=true ->Yi4 mark p=true.
Proof.
intros Edge M;destruct Edge;cbn[Yi4];try exact M;try(apply orb_true_iff;auto;fail);destruct(negb _)in M;apply orb_true_iff;auto.
Qed.
Lemma YiRC {F} root(start t:state 64 F)q mark parent:mark root=false ->List.filter(Yi4 mark)(subs root)=[parent] ->lreach root start q t ->mark q=true ->exists s,lreach root start parent s/\lchild parent s q t.
Proof.
intros Off Only At M;inversion At as[|p s x v P Edge];subst;[congruence|].
assert(In:List.In p(List.filter(Yi4 mark)(subs root)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ P)|exact(YiRB _ _ _ _ _ Edge M)]).
rewrite Only in In;destruct In as[<-|[]];eauto.
Qed.
Theorem YiRD {F}(gate iter:state 64 F)written second:mapped gate ->w2n written<=w2n second ->Yip gate written second ->
(forall x,lreach Yjz gate Y6W x ->forall r t,Yip x written second ->evaluate(Y6W,x)=(r,t) ->YaX r ->Yip t written second) ->lreach Yjz gate Y6W iter ->Yip iter written second.
Proof.
intros M Order Init Complete Path.
destruct iteration_traversal_checks as(Check&Scope&Only&Parent&_).
assert(On:YiR9 Y6W=true)by(vm_compute;reflexivity).
destruct(YiRC Yjz gate iter _ YiR9 _ ltac:(vm_compute;reflexivity)Parent Path On)as(h&Visit&Edge).
pose(P:=fun x:state 64 F=>Yip x written second).
assert(Head:P h).
{ refine(Yfkt Yjz gate P(fun x y=>YYj x y written second Order)YiRA Yfml(fun _=>false)Ygk h M Check Scope _ _ Init Visit ltac:(vm_compute;reflexivity)).
- intros p Leaf x r t R Live E Flow;apply orb_true_iff in Leaf as[Bind|Pure].
+assert(In:List.In p(List.filter YiR9(subs Yjz)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ R)|exact Bind]).
rewrite Only in In;destruct In as[<-|[]];exact(Complete x R r t Live E Flow).
+destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
exact(YYj x t written second Order(Ydq no_reads Yhb p Pure x t r(Yc2 _ _ _ _(proj1 M)R)E)D B Live).
- intros p f args Bad;discriminate. }
assert(FromWhile:forall p(x:state 64 F)q y,lchild p x q y ->Yfml p=true ->Yfml q=false ->y=dec_clock x).
{ intros p x q y E;destruct E;cbn[Yfml];intros;congruence. }
pose proof(FromWhile _ _ _ _ Edge eq_refl eq_refl)as Step.
subst iter;exact(YYj h _ written second Order eq_refl eq_refl eq_refl Head).
Qed.
End QcUL.
Module QcUM.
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
Import words.
Import QbJg QbKs QbJi QbJh Qc4 Qdx QbKw QbKv QbLI QbLH QHM QbEB Qiw Qdz QaD QaN QtI Qbc Q0O Qor QMS QdI Qam Qeb QsL Qbb QaC Qaw QbKi QoX Q5O QaR Ql7 QaW Qbq QAe QbT Qoy Qak QaH QaQ Qb1 Qbo Qa9 QWY QbF QgK QRu Qd6 QbKE QbKl QbKm Qa7 Qbi Qaz Qbv QbKq QbKr QbKg Qvd QbLU QbLS QeJ Qar QaA QaI QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3 QbIW QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbIb QIw Qcp QQW QY Qdc QdK QjC Q9E QbIz QbJ0 QbJ1 QbJ7 QbKc QbHk Qb3h QxK Qnm Qkx Qo3 QaU QyG Qco QaS Q0h QbLJ QbIf QbLK QbLL QbLM QbLN QbIy QbKp QbLO QbKt Qvu QbG Qya Qau Q1u QO0 QbLP QbLQ QbIe Qnq QbI2 Qalg Qm8 QbIX QcUI QcUJ QcUH QcUK QcUL QbKe QbKd QbLR QbLT QbLV QcUD QcUE QcUF QaV SiteTracker QcR.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Local Opaque arithmetic_reader arithmetic_read_only YeN.
Definition YiRE {F}:=YiQu(@YftO F)(@Yfmq F)(@YfsK F).
Definition YiRF {F}:=YiQu(@Yftb F) (@YftY F)(@YftZ F).
Lemma YiRG {F}(en gate:state 64 F)written second:YiRE en ->lreach Yct en Yjz gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->YftH gate written second.
Proof.
intros Inputs Pre Order W S site f xs u b ls rt Path Q Here Ent.
unfold account_query in Q;apply existsb_exists in Q as(k&K&Eq);apply bool_decide_spec in Eq;subst f.
destruct K as[<-|[<-|[<-|[<-|[]]]]].
4:{ pose proof(YfF _ _ _ _ _ _ Path Here)as Bad;rewrite no_loop_get_account in Bad;contradiction. }
all:lazymatch type of Here with YN _ ?f _=>pose proof(Inputs gate written second Pre Order W S site f xs ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Here ltac:(discriminate))as Source;change(YftL Yjz gate site f xs written second)in Source;exact(Source u b ls rt Path Ent)end.
Qed.
Theorem YiRH {F}(start en:state 64 F)ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct en ->FLOOKUP(globals start)Yhy=Some(ValWord(n2w 0)) ->(forall key,List.In key YzQ ->YhR start key) ->(forall v,reached Yct en YvV v ->Y8 v) ->Yfn1 en ->YiRE en ->forall gate written second,lreach Yct en Yjz gate ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->forall site f xs,Yfl7 f=true ->Yo4 f=false ->YN site f xs ->f<>strlit "htab_set" ->Yhn Yjz gate(fun t=>Yip t written second)site f xs.
Proof.
intros ActiveEv EvLo EvHi Ms Base Root Zero Constants Arena Rows Sources gate written second Prefix Order W S site f xs Writer Fee Here OtherSetter.
specialize(Sources gate written second Prefix Order W S site f xs Writer Fee Here).
destruct(classic(f=strlit "warm_address"))as[->|Other].
2: { specialize(Sources Other);destruct(bool_decide(f=strlit "get_code"))eqn:Code.
2: { destruct(bool_decide(f=strlit "htab_set"))eqn:Setter.
2: { destruct(bool_decide(f=strlit "recover_authority"))eqn:Recovery.
2:{ destruct(account_query f)eqn:Q.
2:{ destruct(bool_decide(f=strlit "increment_nonce"))eqn:N.
2:{ pose proof(YftR f Writer Fee Q Other Code Setter Recovery N)as ->.
intros u b ls rt r t Path Pair Ent Run Good.
pose proof(YRW _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here Ent _ _(reached_root _ _))as ToB.
pose proof(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _(Yac _ _ _ _ Prefix)ToB))as Full.
destruct(Sources u b ls rt Path Ent)as(tx&Ts&Pub&Get&Commit).
destruct(YfX9 en u site xs b ls rt(YP _ _(proj1 Ms)_ _ Root)
(Yn _ _ _ _ _ _(Yac _ _ _ _ Prefix)(Yac _ _ _ _ Path))Here Ent)as(-> &ptr&n&Ptr&Len&_).
refine(YiQs start _ t written second tx ptr n r Ms Base Full(Yfoi start en gate written Ms Base Root Prefix W)ltac:(lia)Ts Ptr Len Pub _ Commit(YYj u _ written second ltac:(lia)eq_refl eq_refl eq_refl Pair)Run Good).
intros x V;exact(YfsL start en gate x written second(strlit "get_account")_ Ms Base Root Constants Arena Prefix W(Yn _ _ _ _ _ _ ToB V)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (Get _ V)). }
apply bool_decide_spec in N;subst f;intros u b ls rt r t Path Pair Ent Run Good.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix))as At.
pose proof(YRW _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here Ent _ _(reached_root _ _))as ToB.
pose proof(Yn _ _ _ _ _ _ At ToB)as Full.
destruct(Sources u b ls rt Path Ent)as(Get&Commit).
pose proof(entry_body _ _ _ _ _ _(Yc2 _ _ _ _(YP _ _(proj1 Ms)_ _ At)Path)Ent)as Id.
change(b=Yi guestFn_increment_nonce)in Id;subst b.
refine(YfsW _ t written second r(path_mapped _ _ _ _ Ms Full)(eq_trans(YO1 _ _ _ _ Full)Base)ltac:(lia) (YYj u _ written second ltac:(lia)eq_refl eq_refl eq_refl Pair)_ Commit Run Good).
intros x V;exact(YfsL start en gate x written second(strlit "get_account")_ Ms Base Root Constants Arena Prefix W(Yn _ _ _ _ _ _ ToB V)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (Get _ V)). }
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix))as At.
intros u b ls rt r t Path Pair Ent Run Good.
refine(YfsJ _ gate written second 5(path_mapped _ _ _ _ Ms At)
(eq_trans(YO1 _ _ _ _ At)Base)ltac:(lia)f site xs u b ls rt r t(YftM f Q)(Yac _ _ _ _ Path)Here Ent _ Pair Run Good).
pose proof(YRW _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here Ent _ _(reached_root _ _))as ToB.
exact(YfsL start en gate _ written second f b Ms Base Root Constants Arena Prefix W ToB Q(entry_body _ _ _ _ _ _(Yc2 _ _ _ _(YP _ _(proj1 Ms)_ _ At)Path)Ent)
(Sources u b ls rt Path Ent)). }
apply bool_decide_spec in Recovery;subst f.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix))as At.
exact(YflF _ gate site xs written second(path_mapped _ _ _ _ Ms At)
(eq_trans(YO1 _ _ _ _ At)Base)ltac:(lia) (Yfoj start en gate site xs written second Ms Base Root Prefix W Zero Here)). }
apply bool_decide_spec in Setter;contradiction. }
apply bool_decide_spec in Code;subst f.
exact(Yfmr Yjz gate site xs written second(path_mapped _ _ _ _ Ms(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix)))ltac:(lia)Sources). }
intros u b ls rt r t Path Pair Enter Run Good.
pose proof(path_mapped _ _ _ _ Ms Root)as M.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _(Yp0 _ _ _ _ _ _ Prefix Path)))as Mu.
pose proof(entry_body _ _ _ _ _ _(proj1 Mu)Enter)as Id.
unfold bodyof in Id;rewrite warm_address_lookup in Id;subst b.
set(e:=set_locals ls(dec_clock u))in*.
destruct Pair as(hp&a&d&H&A&Cap&Group).
destruct(Rows site u xs _ ls rt(Yac _ _ _ _(Yp0 _ _ _ _ _ _ Prefix Path))Here Enter)as(h&child&warm&Heap&Limit&Ev&Slot&Ready&AwayRows).
assert(Eq:h=hp)by(change(Yo u h)in Heap;unfold Yo in H,Heap;rewrite H in Heap;now injection Heap).
subst h.
pose proof(AwayRows gate written second a d Prefix Path W S Group)as Peers.
assert(Ge:YdQ e hp(YsS Yml written)[auth_row written a;auth_row second d]).
{ apply(Yxd u e hp hp _ _ Group ltac:(lia)eq_refl eq_refl);reflexivity. }
exact(warm_peer_frame e t child warm hp written second a d r Mu Ev Slot Ready H A Cap Ge Peers Run Good).
Qed.
Local Opaque bodyof.
Local Abbreviation getcode:=(Yi guestFn_get_code).
Theorem YiRI input ctxt s0 k en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yct en ->YiRF en ->YiRE en.
Proof.
intros D start Root Raw gate written second Prefix Order W S site f xs Writer Fee Here Other.
specialize(Raw gate written second Prefix Order W S site f xs Writer Fee Here Other).
assert(Query:forall b e,reached Yjz gate b e ->YftZ b e written second ->YfsK b e written second).
{ intros b e Visit(Setters&Codes);split;[exact Setters|].
intros v hp a d Code H Pair;exact(Yfrs input ctxt s0 k en gate written second _ v a d D Root Prefix W(Yn _ _ _ _ _ _ Visit Code)(Codes _ _ _ _ Code H Pair)). }
assert(Into:forall u b ls rt,lreach Yjz gate site u ->QJ.entry_call u f xs b ls rt ->reached Yjz gate b(set_locals ls(dec_clock u))).
{ intros u b ls rt Path Ent;exact(YRW _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here Ent _ _(reached_root _ _)). }
assert(Journal:forall p x,reached Yjz gate p x ->Yfta x written).
{ intros p x At log J;exact(YftT start en gate x written p log(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR _ _ _ D))
(Qav.Yae _ _ _ D)Root Prefix W At J). }
cbv beta iota zeta delta[YiRF YiRE YiQu]in Raw|- *.
destruct(bool_decide(f=strlit "get_code"))eqn:Code.
- apply bool_decide_spec in Code;subst f;intros u b ls rt Path Ent hp a d H Pair.
exact(Yfrs input ctxt s0 k en gate written second _ _ a d D Root Prefix W(Into _ _ _ _ Path Ent)
(Raw u b ls rt Path Ent hp a d H Pair)).
- destruct(bool_decide(f=strlit "htab_set"))eqn:Setter;[exact Logic.I|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:Recover;[exact Logic.I|].
destruct(account_query f)eqn:Account.
+intros u b ls rt Path Ent;exact(Query _ _(Into _ _ _ _ Path Ent)(Raw _ _ _ _ Path Ent)).
+destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nonce.
*apply bool_decide_spec in Nonce;subst f;intros u b ls rt Path Ent.
destruct(Raw _ _ _ _ Path Ent)as(Get&Commit);split.
2:{ intros x At;apply(Commit x At);eapply Journal;exact(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)At). }
intros x Visit;exact(Query _ _(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)Visit)(Get x Visit)).
*pose proof(YftR f Writer Fee Account Other Code)as Last.
specialize(Last Setter Recover Nonce);subst f.
intros u b ls rt Path Ent;destruct(Raw _ _ _ _ Path Ent)as(tx&Ts&Pub&Get&Commit).
exists tx;split;[exact Ts|split].
{ intros v x tab hash V Hash X Key Slot;apply(Pub v x tab hash V Hash X Key Slot);eapply Journal.
exact(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)(Yn _ _ _ _ _ _ V X)). }
split.
2:{ intros x At;apply(Commit x At);eapply Journal;exact(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)At). }
intros x Visit;exact(Query _ _(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)Visit)(Get x Visit)).
Qed.
Theorem YiRJ input ctxt s0 k en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yct en ->Yftg en ->YiQv en ->YiRF en.
Proof.
intros D start Root Reads Mut gate written second Pre Order W S site f xs Writer Fee Here Other.
destruct(Reads gate written second Pre Order W S)as(Accounts&Codes).
specialize(Mut gate written second Pre Order W S site f xs Writer Fee Here Other).
assert(Into:forall u b ls rt,lreach Yjz gate site u ->QJ.entry_call u f xs b ls rt ->reached Yjz gate b(set_locals ls(dec_clock u))).
{ intros u b ls rt Path Ent;exact(YRW _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Path)Here Ent _ _(reached_root _ _)). }
assert(Query:forall name e,account_query name=true ->reached Yjz gate(bodyof name)e ->YftZ(bodyof name)e written second).
{ intros name e Ok At;apply(Yftf input ctxt s0 k en gate written second name e D Root Pre W ltac:(lia)At Ok);split.
- intros g u I Path;exact(Accounts g u I(Yn _ _ _ _ _ _ At Path)).
- intros u hp a d Path;exact(Codes u hp a d(Yn _ _ _ _ _ _ At Path)). }
assert(C:code gate=Yh)by exact(YP QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Pre))).
cbv beta iota zeta delta[YiQv YiRF YiQu]in Mut|- *.
destruct(bool_decide(f=strlit "get_code"))eqn:Code.
- apply bool_decide_spec in Code;subst f;intros u b ls rt Path Ent hp a d H Pair.
pose proof(entry_body _ _ _ _ _ _(Yc2 _ _ _ _ C Path)Ent)as Id;change(b=getcode)in Id;subst b.
apply(Codes _ hp a d(Into _ _ _ _ Path Ent)H).
apply(Yxd u _ hp hp _ _ Pair(N.le_refl _)eq_refl eq_refl);reflexivity.
- destruct(bool_decide(f=strlit "htab_set"))eqn:Setter;[exact Logic.I|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:Recover;[exact Logic.I|].
destruct(account_query f)eqn:Account.
+intros u b ls rt Path Ent;pose proof(entry_body _ _ _ _ _ _(Yc2 _ _ _ _ C Path)Ent)as ->.
exact(Query f _ Account(Into _ _ _ _ Path Ent)).
+destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nonce.
*apply bool_decide_spec in Nonce;subst f;intros u b ls rt Path Ent.
destruct(Mut _ _ _ _ Path Ent)as(_&Commit);split;[|exact Commit].
intros x At;exact(Query(strlit "get_account")x eq_refl(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)At)).
*pose proof(YftR f Writer Fee Account Other Code)as Last;specialize(Last Setter Recover Nonce);subst f.
intros u b ls rt Path Ent;destruct(Mut _ _ _ _ Path Ent)as(tx&Ts&Pub&_&Commit).
exists tx;split;[exact Ts|split;[exact Pub|split;[|exact Commit]]].
intros x At;exact(Query(strlit "get_account")x eq_refl(Yn _ _ _ _ _ _(Into _ _ _ _ Path Ent)At)).
Qed.
Theorem YiRK {F}(start en:state 64 F)ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct en ->FLOOKUP(globals start)Yhy=Some(ValWord(n2w 0)) ->
(forall k,List.In k YzQ ->YhR start k) ->
(forall v,reached Yct en YvV v ->Y8 v) ->Yfn1 en ->YiRE en ->forall gate written second site s xs,lreach Yct en Yjz gate ->lreach Yjz gate site s ->Yfku site=true ->YN site(strlit "htab_set")xs ->w2n written+88<=w2n second ->Ya gate(strlit "written")written ->Ya gate(strlit "set_for")second ->Yip gate written second ->Yip s written second/\
forall b ls rt tab key,QJ.entry_call s(strlit "htab_set")xs b ls rt ->Ya(set_locals ls(dec_clock s))(strlit "t")tab ->Ya s(strlit "authority")key ->Yxb s tab<=w2n key.
Proof.
intros Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second site s xs Prefix Path Mark Here Order W S Init.
pose proof(Yn _ _ _ _ _ _ Root(Yac _ _ _ _ Prefix))as Gate.
pose proof(path_mapped _ _ _ _ M Gate)as Mg.
pose(P:=fun x:state 64 F=>Yip x written second).
assert(Codes:forall q args,YN q(strlit "get_code")args ->Yfmq Yjz gate q args written second).
{ intros q args Call;exact(Inputs gate written second Prefix Order W S q(strlit "get_code")args
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Call ltac:(discriminate)). }
pose proof(YiRG en gate written second Inputs Prefix Order W S)as Queries.
assert(Rules:forall iter,lreach Yjz gate Y6W iter ->P iter ->
(forall p,YflA p=true ->ProofBatch0063.QhC.YwE Y6W iter P p) /\
(forall p f args,YflB f=true ->YN p f args ->Yhn Y6W iter P p f args)).
{ intros iter Iter Initial.
refine(YflC start iter Y6W written second M(Yn _ _ _ _ _ _ Gate(Yac _ _ _ _ Iter))ltac:(lia)_).
intros q f args Write Call u b ls rt r t LocalPath Pair Ent Run Good.
pose proof(Yp0 _ _ _ _ _ _ Iter LocalPath)as Full.
destruct(classic(f=strlit "htab_set"))as[->|Other].
- exact(proj1(Yfmm start gate q args written second M Base Gate Order W S Call
u b ls rt r t Full Pair Ent Run Good(fun tab key=>YiR8 start en gate iter u ev written second q args b ls rt tab key
M Base Root Ev Low Room Prefix Warm W S Zero Order Call Iter Initial LocalPath Cs Arena Queries Codes Ent))).
- destruct(Yo4 f)eqn:Fee.
+exact(proj1(YftE en gate ev written second written q f args(path_mapped _ _ _ _ M Root)Ev Low Room Prefix
ltac:(lia)(or_introl eq_refl)Fee u b ls rt r t Full Pair Ent Run)).
+exact(YiRH start en ev Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second Prefix Order W S
q f args Write Fee Call Other u b ls rt r t Full Pair Ent Run Good). }
destruct iteration_traversal_checks as(_&_&Only&_&Inside&Check&Scope).
assert(Each:forall iter,lreach Yjz gate Y6W iter ->P iter).
{ intros iter Visit;apply(YiRD gate iter written second Mg ltac:(lia)Init);[|exact Visit].
intros x At r t Initial Run Flow;destruct(Rules x At Initial)as(Leaves&Calls).
exact(YEt Y6W x P YflA YflB(path_mapped _ _ _ _ Mg(Yac _ _ _ _ At))
(fun x y _=>YYj x y written second ltac:(lia))Leaves Calls Check r t Initial Run Flow). }
destruct(Y1H YiR9 Yfku Yjz gate s site Inside Path Mark)as(body&iter&Bind&Visit&LocalPath).
assert(In:List.In body(List.filter YiR9(subs Yjz)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Bind]).
rewrite Only in In;destruct In as[<-|[]].
pose proof(Each iter Visit)as Initial;destruct(Rules iter Visit Initial)as(Leaves&Calls).
split.
2:{ intros b ls rt tab key Ent T K;exact(YiR8 start en gate iter s ev written second site xs b ls rt tab key
M Base Root Ev Low Room Prefix Warm W S Zero Order Here Visit Initial LocalPath Cs Arena Queries Codes Ent T K). }
exact(Yfkt Y6W iter P(fun x y=>YYj x y written second ltac:(lia))YflA Yfku YflB site s(path_mapped _ _ _ _ Mg(Yac _ _ _ _ Visit))Check Scope Leaves Calls Initial LocalPath Mark).
Qed.
Theorem YiRL {F}(start en:state 64 F)ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yct en ->FLOOKUP(globals start)Yhy=Some(ValWord(n2w 0)) ->
(forall k,List.In k YzQ ->YhR start k) ->
(forall v,reached Yct en YvV v ->Y8 v) ->Yfn1 en ->YiRE en ->Yfkw en.
Proof.
intros Ev Low Room M Base Root Zero Cs Arena Warm Inputs gate written second site s xs Prefix Path Mark Here Order W S Init.
exact(proj1(YiRK start en ev Ev Low Room M Base Root Zero Cs Arena Warm Inputs
gate written second site s xs Prefix Path Mark Here Order W S Init)).
Qed.
Lemma YiRM {F} root(start:state 64 F)lower:lower<=clock(snd(evaluate(root,start))) ->forall p x,reached root start p x ->lower<=clock x.
Proof.
intros Time p x At.
pose proof(YaO _ _ _ _ At)as T.
destruct(evaluate(p,x))as[r last]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.
Lemma YiRN {F}(en:state 64 F)lower:lower<=clock(snd(evaluate(Yct,en))) ->YiQx lower en ->YiQx 0 en.
Proof.
intros End(R&Old&J0&Dt&Wm).
pose proof(YiRM _ _ _ End)as Time.
split;[|split;[|split;[|split]]].
- intros gate g u A B _ C.
exact(R gate g u A B(Time _ _(Yn _ _ _ _ _ _(Yac _ _ _ _ A)B))C).
- unfold YiQw in*.
intros gate written second Gate Order W S site f xs Ok Fee Here Warm.
specialize(Old gate written second Gate Order W S site f xs Ok Fee Here Warm).
pose proof(Yac _ _ _ _ Gate)as G.
destruct(bool_decide(f=strlit "get_code"))eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "htab_set"))eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "recover_authority"))eqn:?;[exact Old|].
destruct(account_query f)eqn:?;[exact Old|].
destruct(bool_decide(f=strlit "increment_nonce"))eqn:Nc.
+intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(Q&C);split;[exact Q|].
pose proof(Yn _ _ _ _ _ _ G(Yac _ _ _ _ At))as Site.
assert(Fun:f=strlit "increment_nonce")by(apply bool_decide_spec in Nc;exact Nc).
rewrite Fun in Here.
pose proof(YbN _ _ _ _ _ _ _ _ _ Site Here Enter)as Run.
intros x X _;exact(C x X(Time _ _(Yn _ _ _ _ _ _ Run X))).
+intros u b ls rt At Enter;destruct(Old u b ls rt At Enter)as(tx&Ts&J&Q&C).
pose proof(Yn _ _ _ _ _ _ G(Yac _ _ _ _ At))as Site.
assert(Fun:f=strlit "set_code")by(eapply YftR;eassumption).
rewrite Fun in Here.
pose proof(YbN _ _ _ _ _ _ _ _ _ Site Here Enter)as Run.
exists tx;split;[exact Ts|split;[|split;[exact Q|]]].
*intros v x tab hash V H X K T _;exact(J v x tab hash V H X K T(Time _ _(Yn _ _ _ _ _ _ Run(Yn _ _ _ _ _ _ V X)))).
*intros x X _;exact(C x X(Time _ _(Yn _ _ _ _ _ _ Run X))).
- intros u At _;exact(J0 u At(Time _ _ At)).
- intros u At _;exact(Dt u At(Time _ _ At)).
- intros site u xs b ls rt At Here Enter e _.
exact(Wm site u xs b ls rt At Here Enter(Time _ _(YbN _ _ _ _ _ _ _ _ _ At Here Enter))).
Qed.
End QcUM.
Module QLB.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QdN Qbu Qds Qir QJ Qaf Qao Qbn Qah QN SiteTracker QfN QaU QDU.
Open Scope N_scope.
Import QhC QQ Qab Qaa Qbg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYO Qbu QdN Qah Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.
Import QOv QgI Qbe QcD QN QT QaV Qbn QaU QcR Qbg Qam.
Import QpQ Q9l SiteTracker QdN Qac Qah.
Local Opaque evaluate Yh guestAst.
 
Section Site.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop)(cut:N)(phrase:prog 64->bool)(callee:funname->bool).
Hypothesis M:mapped en.
Hypothesis Same:forall x y,mapped x ->Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Hypothesis Atom:forall a s o t,phrase a=true ->lreach root en a s ->evaluate(a,s)=(o,t) ->YaX o ->cut<=clock t ->P s ->P t.
Hypothesis Calls:forall a f xs u b ls rt o t,callee f=true ->lreach root en a u ->YN a f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in evaluate(b,call)=(o,t) ->Yaf o ->cut<=clock t ->P call ->P t.
Lemma lexical_done p s o t:YeN phrase callee p=true ->lreach root en p s ->evaluate(p,s)=(o,t) ->YaX o ->cut<=clock t ->P s ->P t.
Proof.
intros Ok At Run Flow Cut Ps.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Ms.
refine(YEt p s P phrase callee Ms Same _ _ Ok o t Ps Run Flow).
- intros a Hit u r z Lex Pu E Fl;pose proof(YaO _ _ _ _(Yac _ _ _ _ Lex))as Time.
rewrite Run,E in Time;cbn[snd]in Time;exact(Atom a u r z Hit(Yp0 _ _ _ _ _ _ At Lex)E Fl ltac:(lia)Pu).
- intros a f xs Ok1 Here u b ls rt r z Lex Pu Enter E Fl.
pose proof(YbN _ _ _ _ _ _ _ _ _(Yac _ _ _ _ Lex)Here Enter)as Inside.
pose proof(YaO _ _ _ _ Inside)as Time;rewrite Run,E in Time;cbn[snd]in Time.
exact(Calls a f xs u b ls rt r z Ok1(Yp0 _ _ _ _ _ _ At Lex)Here Enter E Fl ltac:(lia)
(Same u(set_locals ls(dec_clock u))(path_mapped _ _ _ _ Ms(Yac _ _ _ _ Lex))eq_refl eq_refl eq_refl Pu)).
Qed.
Lemma child_clock p(s:state 64 F)q u:child_run p s q u ->clock u<=clock s.
Proof.
destruct 1;cbn[set_var set_locals dec_clock set_clock clock];try lia;repeat match goal with E:evaluate _=_|-_=>apply evaluate_clock in E;cbn[set_var set_locals dec_clock set_clock clock]in E end;lia.
Qed.
Definition YiRO q u:=exists a v,phrase a=true/\lreach root en a v/\cut<=clock v/\P v/\reached a v q u.
Definition YiRP q u:=exists a v f xs b ls rt,callee f=true/\lreach root en a v/\YN a f xs/\
QJ.entry_call v f xs b ls rt/\let call:=set_locals ls(dec_clock v)in cut<=clock call/\P call/\reached b call q u.
Theorem YiRQ q u:YeN phrase callee root=true ->P en ->reached root en q u ->cut<=clock u ->
(lreach root en q u/\YeN phrase callee q=true/\P u) \/YiRO q u \/YiRP q u.
Proof.
intros Check Init At;induction At as[|p s q u At IH Edge];intro Cut;[left;split;[apply lr0|auto]|].
pose proof(child_clock _ _ _ _ Edge)as Le.
destruct(IH ltac:(lia))as[(Lex&Ok&Ps)|[(a&v&Hit&Lex&Cv&Pv&In)|(a&v&f&xs&b&ls&rt&Hit&Lex&Here&Enter&Cv&Pv&In)]].
2:{ right;left;exists a,v;split;[exact Hit|split;[exact Lex|split;[exact Cv|split;[exact Pv|exact(reached_child _ _ _ _ _ _ In Edge)]]]]. }
2:{ right;right;exists a,v,f,xs,b,ls,rt;split;[exact Hit|split;[exact Lex|split;[exact Here|split;[exact Enter|split;[exact Cv|split;[exact Pv|exact(reached_child _ _ _ _ _ _ In Edge)]]]]]]. }
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(phrase p)eqn:Hit.
{ right;left;exists p,s;split;[exact Hit|split;[exact Lex|split;[lia|split;[exact Ps|exact(reached_child _ _ _ _ _ _(reached_root _ _)Edge)]]]]. }
destruct(YdOP _ _ _ _ Edge)as[Step|(f&xs&ls&rt&Here&Enter& ->)].
2:{ right;right;exists p,s,f,xs,q,ls,rt;split.
- destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[YeN]in Ok;rewrite Hit in Ok.
+lazymatch type of Ok with(match ?k with _=>_ end)=true=>destruct k as[[dst[h|]]|]end;try discriminate;apply andb_true_iff in Ok;exact(proj2 Ok).
+apply andb_true_iff in Ok;exact(proj1 Ok).
- split;[exact Lex|split;[exact Here|split;[exact Enter|split;[exact Cut|split;[exact(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)|apply reached_root]]]]]. }
left;split;[exact(lrs _ _ _ _ _ _ Lex Step)|].
pose proof Step as Step0;destruct Step;cbn[YeN]in Ok;rewrite Hit in Ok;repeat rewrite andb_true_iff in Ok.
- exact(conj Ok(Same s(set_var x val s)Ms eq_refl eq_refl eq_refl Ps)).
- exact(conj(proj1 Ok)Ps).
- exact(conj(proj2 Ok)(lexical_done _ _ _ _(proj1 Ok)(lrs _ _ _ _ _ _ Lex(l_seql _ _ _))H I Cut Ps)).
- destruct Ok as[A B];destruct(negb _);auto.
- exact(conj(proj2 Ok)(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- destruct Ok as[Ord Body];split;[cbn[YeN];now rewrite Hit,Ord,Body|].
destruct H3 as[->|Next];[|subst r;pose proof(YfT p Ord _ _ _ H2)as Exit;contradiction].
exact(lexical_done _ _ _ _ Body(lrs _ _ _ _ _ _ Lex(l_wbody _ _ _ _ H H0 H1))H2 I Cut(Same s(dec_clock s)Ms eq_refl eq_refl eq_refl Ps)).
- discriminate.
- destruct Ok as[K B];split;[exact B|].
pose proof(YbN _ _ _ _ f args _ _ _ At(conj eq_refl eq_refl)H)as Inside.
refine(Same u(set_var key val(set_locals(locals s)u))(YQ _ _ _ _ H0(path_mapped _ _ _ _ M Inside))eq_refl eq_refl eq_refl _).
exact(Calls _ f args s body ls rt _ u K Lex(conj eq_refl eq_refl)H H0 I Cut(Same s(set_locals ls(dec_clock s))Ms eq_refl eq_refl eq_refl Ps)).
Qed.
End Site.
End QLB.
Module QcUN.
Import Base Classical.
Import words.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QdN Qbu Qds Qir QJ Qaf Qao Qbn Qah QN SiteTracker QfN QaU QDU.
Open Scope N_scope.
Import QhC QQ Qab Qaa Qbg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QYO Qbu QdN Qah Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.
Import QOv QgI Qbe QcD QN QT QaV Qbn QaU QcR Qbg Qam.
Import QpQ Q9l SiteTracker QdN Qac Qah.
Local Opaque evaluate Yh guestAst.
Import QLB.
Local Opaque evaluate Yh guestAst.
Import Q8H.
Local Opaque evaluate Yh guestAst.
 
Lemma YiRR {F} p q(s:state 64 F)r u:reached(Seq p q)s r u ->r=Seq p q \/reached p s r u \/exists m,evaluate(p,s)=(None,m) /\reached q m r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;[right;left;exact In|right;right;eexists;split;eassumption].
Qed.
Lemma YiRS {F} g p q(s:state 64 F)r u:reached(If g p q)s r u ->r=If g p q \/exists w,eval s g=Some(ValWord w) /\((w<>n2w 0/\reached p s r u) \/(w=n2w 0/\reached q s r u)).
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;right;eexists;split;[eassumption|].
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in In;[apply bool_decide_spec in Z;right;auto|].
left;split;[intro E;subst w;vm_compute in Z;discriminate Z|exact In].
Qed.
Lemma YiRT {F} x sh e p(s:state 64 F)r u:reached(Dec x sh e p)s r u ->r=Dec x sh e p \/exists val,eval s e=Some val/\sh=shape_of val/\reached p(set_var x val s)r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;right;eexists;split;[eassumption|auto].
Qed.
Lemma YiRU {F} key sh f args tail(s:state 64 F)r u:reached(DecCall key sh f args tail)s r u ->r=DecCall key sh f args tail \/exists b ls rt,QJ.entry_call s f args b ls rt/\
(reached b(set_locals ls(dec_clock s))r u \/exists val z,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh/\shape_of val=rt/\reached tail(set_var key val(set_locals(locals s)z))r u).
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;right;do 3 eexists;(split;[eassumption|]);[left;exact In|right;do 2 eexists;repeat split;try eassumption].
Qed.
Lemma YiRV {F} dst f args(s:state 64 F)r u:reached(Call(Some(dst,None))f args)s r u ->r=Call(Some(dst,None))f args \/exists b ls rt,QJ.entry_call s f args b ls rt/\reached b(set_locals ls(dec_clock s))r u.
Proof.
intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&In)];[auto|].
inversion Edge;subst;right;do 3 eexists;split;eassumption.
Qed.
Lemma YiRW {F} k x e(s:state 64 F)r u:reached(Assign k x e)s r u ->r=Assign k x e.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&_)];[reflexivity|inversion Edge]. Qed.
Lemma YiRX {F} (s:state 64 F)r u:reached Skip s r u ->r=Skip.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&_)];[reflexivity|inversion Edge]. Qed.
Lemma YiRY {F} e(s:state 64 F)r u:reached(panLang.Return e)s r u ->r=panLang.Return e.
Proof. intros At;destruct(reached_first_step _ _ _ _ At)as[(-> &_)|(a&v&Edge&_)];[reflexivity|inversion Edge]. Qed.
End QcUN.
Module QcUO.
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
Import SourceSemantics Parameters.
Import Qak QaH QcQ QYq QaY Qaw QZ Qah Qbe QfI QGA Qbc QU QY QbIO QbIN QbID QbI5 QbI6 QtK Qm8 SiteEm SiteTracker Qci QJ Qao Qaf QG QQ QT QN Qab QmI Qd0 QcUN QWn QbM6 Qnq QcR Qax QbIC.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Local Abbreviation destroy:=(Yi guestFn_destroy_storage).
Definition YiRZ(q:prog 64):bool:=Yfw0 q||
(bool_decide(List.length(ep_subs q)=List.length(ep_subs(YKY true))) &&bool_decide(ep_callees q=ep_callees(YKY true))).
Definition YiRa:=match destroy with Dec _ _ _ p=>p|_=>panLang.Skip end.
Definition YiRb:=match YiRa with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition destroy_guard:=match YiRb with Seq p _=>p|_=>panLang.Skip end.
Definition destroy_rest:=match YiRb with Seq _ p=>p|_=>panLang.Skip end.
Definition YiRc:=Eval vm_compute in Nat.iter 14(fun l=>List.nodup mlstring_eq_dec(l++List.flat_map(fun f=>ep_callees(YnD f))l))[strlit "htab_get"].
Definition in_lookup(f:funname):bool:=existsb(fun g=>bool_decide(f=g))YiRc.
Lemma YiRd:forallb(YaG YiRZ in_lookup)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example destroy_shape:destroy=Dec(strlit "outer")One(panLang.Load One(Op asm.Add[Var Global(strlit "ts");panLang.Const(n2w 32)]))YiRa.
Proof. reflexivity. Qed.
Example lookup_shape:YiRa=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "outer");Var Local(strlit "addr")]YiRb.
Proof. reflexivity. Qed.
Example YiRe:YiRb=Seq destroy_guard destroy_rest.
Proof. reflexivity. Qed.
Example guard_shape:destroy_guard=If(Cmp asm.Equal(RField 0(Var Local(strlit "m")))(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip.
Proof. reflexivity. Qed.
Example destroy_plain:forallb(fun q=>negb(YiRZ q))[destroy;YiRa;YiRb;destroy_guard;panLang.Return(panLang.Const(n2w 0));panLang.Skip]=true.
Proof. vm_compute;reflexivity. Qed.
Lemma guard_returns {F}(s m:state 64 F):FLOOKUP(locals s)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]) ->evaluate(destroy_guard,s)=(None,m) ->False.
Proof.
intros Miss Run;rewrite guard_shape in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run;rewrite Miss in Run.
change((Some(panSem.Return(ValWord(n2w 0:word 64))),empty_locals s)=(@None(panSem.result 64),m))in Run;discriminate Run.
Qed.
Theorem YiRf {F}(s:state 64 F)q u:mapped s ->Y29 s ->reached destroy s q u ->YiRZ q=true ->False.
Proof.
intros M(ts&tab&Ts& (Dom&Stored) &Empty)At Want.
pose proof destroy_plain as Plain;cbn[forallb]in Plain;repeat rewrite andb_true_iff in Plain;destruct Plain as(P1&P2&P3&P4&P5&P6&_).
rewrite destroy_shape in At;destruct(YiRT _ _ _ _ _ _ _ At)as[Eq|(v&LoadedValue&_&In)].
{ rewrite<-destroy_shape in Eq;rewrite Eq in Want;rewrite Want in P1;discriminate P1. }
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Ts in LoadedValue.
change(mem_load One(ts+(n2w 32+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v)in LoadedValue.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue];unfold Yj in Stored;rewrite Stored in LoadedValue;injection LoadedValue as<-.
set(entry:=set_var(strlit "outer")(ValWord tab)s)in*.
rewrite lookup_shape in In;destruct(YiRU _ _ _ _ _ _ _ _ In)as[Eq|(pc&ls&rt&Enter&In1)].
{ rewrite<-lookup_shape in Eq;rewrite Eq in Want;rewrite Want in P2;discriminate P2. }
assert(C:panSem.code entry=Yh)by exact(proj1 M).
destruct In1 as[In1|(old&z&Get&_&_&In1)].
{ pose proof(YaU YiRZ in_lookup YiRd pc(set_locals ls(dec_clock entry))q u C(Yer YiRZ in_lookup YiRd entry(strlit "htab_get")_ pc ls rt C Enter ltac:(vm_compute;reflexivity))In1)as Y;rewrite Want in Y;discriminate Y. }
assert(Fn:FLOOKUP Yh(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yi guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
destruct(Ydl entry(strlit "htab_get")_ pc ls rt _ _ _ 0%nat(strlit "t")(Var Local(strlit "outer"))C Enter Fn eq_refl eq_refl)as(w0& -> &V0&K0).
destruct(Ydl entry(strlit "htab_get")_ _ ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))C Enter Fn eq_refl eq_refl)as(w1&_&_&K1).
assert(T:eval entry(Var Local(strlit "outer"))=Some(ValWord tab))by(apply YaS).
rewrite T in V0;injection V0 as<-.
pose proof(Yczj(set_locals ls(dec_clock entry))z tab(ValWord w1)old C K1 K0 Empty Get)as ->.
set(cont:=set_var(strlit "m")(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])(set_locals(locals entry)z))in*.
assert(Miss:FLOOKUP(locals cont)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite YiRe in In1;destruct(YiRR _ _ _ _ _ In1)as[Eq|[In2|(m&Run&_)]].
- rewrite<-YiRe in Eq;rewrite Eq in Want;rewrite Want in P3;discriminate P3.
- rewrite guard_shape in In2;destruct(YiRS _ _ _ _ _ _ In2)as[Eq|(w&_& [(_&In3)|(_&In3)])].
+rewrite<-guard_shape in Eq;rewrite Eq in Want;rewrite Want in P4;discriminate P4.
+rewrite(YiRY _ _ _ _ In3)in Want;rewrite Want in P5;discriminate P5.
+rewrite(YiRX _ _ _ In3)in Want;rewrite Want in P6;discriminate P6.
- exact(guard_returns _ _ Miss Run).
Qed.
Example delete_is_a_write:YiRZ(YKY true)=true.
Proof. vm_compute;reflexivity. Qed.
 
Theorem YiRg {F}(s u:state 64 F):mapped s ->Y29 s ->reached destroy s(YKY true)u ->False.
Proof. intros M E At;exact(YiRf s _ u M E At delete_is_a_write). Qed.
Theorem YiRh {F}(s u:state 64 F)site:mapped s ->Y29 s ->reached destroy s site u ->Yfw0 site=true ->False.
Proof. intros M E At K;refine(YiRf s site u M E At _);unfold YiRZ;rewrite K;reflexivity. Qed.
End QcUO.
Module QcUP.
Import QcUF QcUM QWn QcUO.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbLT QbJ7 QbLR QbIb QbIa QbLX QbIX QbIA QbM6 Qak QbM5 QbLY QEy QbIQ QbIU QbIT QbIP QbI5 QbI6 QtK QbIC QJ Qao Qaf QG QaR QaD QQ QT QN Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate.
Import QbM9 QbMA.
Definition YiRi {F}(en:state 64 F):=
(forall u,reached Yct en(YKY false)u ->exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\
owns log YJ/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall writer,reached Yct en(Yi guestFn_destroy_storage)writer ->Y29 writer) /\
Yfn1 en/\YiRF en/\
(Yfw5 en(fun _=>True) \/Yfw3 en/\Yfw5 en(fun x=>x<>Ya9(strlit "ts")40)).
Import SourceSemantics Parameters.
Import QjC Qav Qaj Qvu Qya Qau.
Theorem YiRj input ctxt s0 k en ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yct en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->
(forall v,reached Yct en YvV v ->Y8 v) ->YfuF en ->YiRi en ->Yfka en.
Proof.
intros D start Root Active Low Room Arena Seed(Journal&Destroy&Warm&Nonfee&Insert);assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D));pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(YfuH input ctxt s0 k en D Root Seed)as Keys.
pose proof(YiRL start en ev Active Low Room M(Yae _ _ _ D)Root(YGW _ _ D)(Qvu.YZG _ _ _ _ D)Arena Warm(YiRI input ctxt s0 k en D Root Nonfee))as Carry;split.
- intros del u At;destruct del.
+destruct(YfuK en u(proj1 Me)At)as(writer&Prior&Path).
exfalso;exact(YiRg writer u(path_mapped _ _ _ _ Me Prior)(Destroy writer Prior)Path).
+destruct(Journal u At)as(bs&tx&msg&fence&first&owns&log&Rows&Own&G).
exact(Yfko en u bs tx msg fence first owns log(proj1 Me)At Rows Own G).
- intros site s xs b ls rt Visit H Fw S R Enter.
destruct(classic(exists k v,xs=[Ya9(strlit "ev")168;k;v]))as[(k1&v& ->)|Cold].
{ exact(Yfn3 start en s site k1 v b ls rt M Root Warm Visit H Enter). }
destruct(classic(exists key value,xs=[Ya9(strlit "ts")40;key;value]))as[CodeMark|NoCode].
{ destruct CodeMark as(key&value& ->);destruct Insert as[Legacy|(Rows&_)].
- apply(Yfkr en s site _ b ls rt Me Visit H Fw S R Enter).
intros x key' value' [= <- <- <-];apply(Legacy site s _ key value b ls rt Visit H Fw S R Enter).
+destruct site;try contradiction;destruct H as[-> ->];reflexivity.
+discriminate.
+discriminate.
+exact Logic.I.
- exact(Yfw4 input ctxt s0 k en site s key value b ls rt D Root Rows Visit H Enter). }
apply(Yfkr en s site xs b ls rt Me Visit H Fw S R Enter).
intros x key value ->;destruct(classic(x=Ya9(strlit "ts")24))as[->|Other].
+assert(Mark:Yfw0 site=true)by(destruct site;try contradiction;destruct H as[-> ->];reflexivity).
destruct(YfuI Yfw0 en s site(proj1 destruction_mark_scope)(proj2 destruction_mark_scope) (proj1 Me)Visit Mark)as(w&Hit&Path).
exfalso;exact(YiRh w s site(path_mapped _ _ _ _ Me Hit)(Destroy w Hit) (SiteTracker.Yac _ _ _ _ Path)Mark).
+destruct(Yfku site)eqn:Pair.
2:{ assert(ColdRow:x<>Ya9(strlit "ev")168)by(intros ->;apply Cold;eauto).
destruct Insert as[Legacy|(_&Rows)].
- exact(Legacy site s x key value b ls rt Visit H Fw S R Enter Pair Other ColdRow Logic.I).
- apply(Rows site s x key value b ls rt Visit H Fw S R Enter Pair Other ColdRow);intros ->;apply NoCode;eauto. }
pose proof(Yfky site x key value H Pair)as LocalArg.
destruct LocalArg as(name& -> &N);exact(Yfkx input ctxt s0 k en site s name key value _ D Root Keys Carry Visit H S R N).
Qed.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbLT QbJ7 QbLR QbIb QbIa QbLX QbIX QbIA QbM6 Qak QbM5 QbLY QEy QbIQ QbIU QbIT QbIP QbI5 QbI6 QtK QbIC QJ Qaf QG QaR QaD QQ QT QN Qaa Qab QbM9.
Import QbKg QbMA QbIR Qvd Qae Qao SiteTracker Qci Qnq Qd0.
Import QbMB.
Theorem YiRk {F}(en:state 64 F):code en=Yh ->
(forall u,reached Yct en(YKY false)u ->exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\
owns log YJ/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) ->
(forall writer,reached Yct en(Yi guestFn_destroy_storage)writer ->Y29 writer) ->Yfn1 en ->YiRF en ->Yfw3 en ->Yfw7 en ->YiRi en.
Proof.
intros C Journal Destroy Warm Physical Code Account.
exact(conj Journal(conj Destroy(conj Warm(conj Physical(or_intror(conj Code(Yfw8 en C Account))))))).
Qed.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbKh QbLV QbLS QbKf QM3 QbMB QbM9 QbI8 QtK QbKg QbKd QbLU QaA QgJ Qar QaR QG Qaf QJ SiteTracker Qci QT QN QU Qd0 Qaz Qao.
Import QbMA QbM6 QbM5 QbJ7 QbIC QaD QeJ QbIP QbIR QbIb Qaj QQ Qaa.
Import finite_map.
Import QcUC.
Theorem YiRl input ctxt s0 k en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yct en ->YiQh en ->YiQv en ->
(forall u,reached Yct en(YKY false)u ->exists bs tx msg fence first owns log,Y7 u bs tx msg fence first owns/\
owns log YJ/\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) ->
(forall writer,reached Yct en(Yi guestFn_destroy_storage)writer ->Y29 writer) ->Yfn1 en ->YiRi en.
Proof.
intros D start Root Cats Mut Journal Destroy Warm.
pose proof(YP QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Root)as C.
destruct(YiQi en C Cats)as(Reads&Accounts&Codes).
exact(YiRk en C Journal Destroy Warm(YiRJ input ctxt s0 k en D Root Reads Mut)Codes Accounts).
Qed.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QRQ QqG Qag Qcc QaF Qah Qap QbMA QbIQ QbIN QbPj QbI5 QbI6 QtK QbIC Qaa QJ Qao Qaf QG QcR QbEB QbEE QQ QN QT QbEF Qab Qav Qaj Qyu Qam Qdj QY QKd QbJR QDb QaF6 Qau Qya Q7n QbX QZs QX5 QbNw Qc7 QbY QXw QNJ QNZ Q6f QaK Qfe Qai QdL QbPs QbPq Qul Qej.
Definition YiRm {F}(en:state 64 F):=forall ev msg te count,YF en ev ->scratchStart<=w2n ev ->w2n ev+280<=dimword 64 ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->Yj en msg 8=panSem.Word te ->Yj en te 152=panSem.Word count ->count<>n2w 0 ->forall entry,reached YaY en Yct entry ->Yg1U en msg/\YiRi entry.
Theorem YiRn input ctxt s0 k en entry ev msg addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YiRm en ->reached QG.entry_call start YaY en ->reached YaY en Yct entry ->Y8 en ->YF en ev ->scratchStart<=w2n ev ->YdT ev ->Yj en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->Yd8(w2n addr)(globals en) ->
(forall i,List.In i[64;72;184;192] ->addr<>(ev+n2w i)%w) ->Ye0 Yct entry addr.
Proof.
intros D start Raw Depth Deleg Arena Ev Low Cells Message Ext High Order Away.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
pose proof(Yn _ _ _ _ _ _ Depth Deleg)as At.
pose proof(eq_trans(proj2(Yal _ _(proj1 active_writer_table)_ en _ _(proj1 Me)depth_keeps_active Deleg))Ev)as Active.
destruct(YfBt en entry ev msg Me Ev Cells Message Deleg)as(te&count&Te&Count&Pos).
destruct(Raw ev msg te count Ev Low(proj1 Cells)Message Ext Te Count Pos entry Deleg)as(Recipient&Inputs).
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 Me);apply(proj2 Cells);[lia|reflexivity]).
pose proof(Yg1V en entry ev msg Me Ev Dom Message Deleg Recipient)as Seed.
pose proof(Yfkb input ctxt s0 k entry D At(YiRj input ctxt s0 k entry ev D At Active Low(proj1 Cells)
(fun v V=>YbqM start en v YvV M(Yae _ _ _ D)Depth Arena(Yn _ _ _ _ _ _ Deleg V)eq_refl)Seed Inputs))as Tables.
apply(YfXT input ctxt s0 k entry ev addr D At Active High Away).
intros q u f xs b ls rt Visit Here Class Diff Enter;destruct(YbpD f Class)as[->|[->|Other]].
- exact(Ybp9 start u q xs b ls rt addr M(Yae _ _ _ D)(Yn _ _ _ _ _ _ At Visit)Here Enter High).
- exact(YbpB input ctxt s0 k entry q u xs b ls rt addr D At Visit Here Enter High).
- exact(Yg5D input ctxt s0 k en entry q u f xs b ls rt addr D Depth Deleg Visit Here Enter High Order(Yg5E entry(YP _ _(proj1 M)_ _ At)Tables q u f xs b ls rt Visit Here Other Diff Enter addr)).
Qed.
End QcUP.
Module QcUQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbI3 QbHj QVw QbI4 QbHi QtK QbQ QbI5 Q6O QGM Qbe Qae Qad QmI Qd0 QG Qaa Qaf QJ Qao SiteTracker QbEA Qeq QU Qax Qbj Qci QDb QDC Q2B QQ QN QT Qab Qav Qaj.
Import extra.
Import Qay QbI6 QbI9 QCc QbI8 QcA QbIA QbIU Qjn QbA Qas Qaq Qiv Qa3 QbIW QbIX QbIY Q9n QbIZ QcD QgI QdN QhC Qah Qac Qbn Qbg QbI Qbt QbIa QqG QrE QCM Qag Qcc Qdy QZ QbU Q1p QpQ QbJ4 QbIb QbJ5 QIw Qcp QQW QY Qdc QbJ6 QacQ QbC Qcl QaT QbX Qgg Qak Ql7 Qfh QbI2 QmI Qnq Qc6 QaI QcR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import QbPm QZ QCb QbNw QzP QaR QbC QaK Qag QiZ Qai QdL Qmi QY Qfe QJ Qaf QG Qah QQ QN QT Qab Qe9 QbB Qae QaG Qad Qaj QU.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Import QbPn Qe2 Qdj QaM QaF Qcc QqG.
Import QbPq.
Import QbPs QcCE QbIA QbLX Q6f QbY Qbl QPW Qbf Qbg Qn1 QfG QtK SiteTracker Qao QbNw.
Import Qav Quk Qdm QcCC Qul QbPr Qw3 QbPp Qdg Qfn Qa4 QaX QAl QcUB QbLS QbKf QbKg QbKd QbIC QaD QeJ QbKh Qaa Qci QHr QaA Qar.
Import QcUC Qej QbLR QbLT QbLV QbM5 QbJ7 QM3 QbI8.
Local Opaque evaluate Yh guestAst.
Import QcUD QaV SiteTracker QcR.
Import panProps.
Import Lia.
 
Lemma writer_clock {F} root(start:state 64 F)lower:lower<=clock(snd(evaluate(root,start))) ->forall p x,reached root start p x ->lower<=clock x.
Proof.
intros Time p x At.
pose proof(YaO _ _ _ _ At)as T.
destruct(evaluate(p,x))as[r last]eqn:E;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ E);lia.
Qed.
End QcUQ.
Module QcUR.
Import QcUF QcUM QcUP.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import finite_map.
Import QbNw QRQ QqG Qag Qcc QaF Qah Qap QbY QbMA QbIQ QbIN QbPj QbI5 QbI6 QtK QbIC Qaa QJ Qao Qaf QG QXw QcR QbEB QbEE QQ QN QT QbEF Qab Qav Qaj Qyu Qam Qdj QY QKd QbJR QDb.
Open Scope N_scope.
Local Opaque evaluate.
Import QaF6 Qau Qya Q7n QbX QZs QX5 QbNw Qc7 QbY QXw QNJ QNZ Q6f QaK Qfe Qai QdL QbPs QbPq Qul Qej QcUQ QcUD QaV QcUC.
Open Scope N_scope.
Definition YZp {F}(start:state 64 F)lower:=forall prep en,reached QG.entry_call start preparation prep ->lower<=clock prep ->reached preparation prep YaY en ->Yy en=Yy prep ->lower+1<=clock(snd(evaluate(preparation,prep))) ->YiRm en.
Theorem YiRo input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->Yg5Y start(lower+1) ->Y9D start(lower+1) ->YiQy start(lower+1) ->YZp start lower.
Proof.
intros D start U P Catalog Create Writers prep en At Time Step Same ClockEnd ev msg te count Active Lo Hi Msg End Te Cnt Pos entry Visit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
split.
2:{ pose proof(Yn _ _ _ _ _ _ Step Visit)as ToEntry.
pose proof(YaO _ _ _ _ ToEntry)as Bound.
destruct(YiR0 entry(YiRN entry(lower+1) (N.le_trans _ _ _ ClockEnd Bound)
(Writers prep en entry At Step Same Visit)))as(Cat&Gate&J&Dt&W).
exact(YiRl input ctxt s0 k entry D(Yn _ _ _ _ _ _ At ToEntry)Cat Gate J Dt W). }
exact(Yg5R input ctxt s0 k prep en lower ev msg te count D U P(Yg5a start(lower+1)M(Yae _ _ _ D)U P Catalog Create)At Time Same Active Msg Te Cnt Pos).
Qed.
End QcUR.
Module Qh6.
Import Lia.
Import Base.
Import string.
Import mlstring.
Import panSem panProps.
Import QG QJ Qaf Qga Qao Qah QaN4 QZp Qc6 QeF QdF QaU QaV QcR QQ Qai.
Local Open Scope N_scope.
Local Opaque evaluate.
 
Definition setter_tables_from {F}(start:state 64 F)(c:N):Prop:=forall en r fin,reached QG.entry_call start YaI en ->evaluate(YaI,en)=(r,fin) ->Yaf r ->c<=clock fin+1 ->forall site s xs b ls rt,reached YaI en site s ->YN site(strlit "htab_set")xs ->QJ.entry_call s(strlit "htab_set")xs b ls rt ->c<=clock s ->forall field h tab key,YDU(set_locals ls(dec_clock s))field h tab key ->YcPT(set_locals ls(dec_clock s))tab \/Yd7K(set_locals ls(dec_clock s))tab.
 
Definition YiRp {F}(start:state 64 F):Prop:=forall lower,YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->setter_tables_from start(lower+1).
Lemma setter_tables_up {F}(start:state 64 F)c d:c<=d ->setter_tables_from start c ->setter_tables_from start d.
Proof.
intros Le H en r fin At Run Flow Exit site s xs b ls rt Hit Here Enter Time.
exact(H en r fin At Run Flow ltac:(lia)site s xs b ls rt Hit Here Enter ltac:(lia)).
Qed.
Lemma Yix {F}(start:state 64 F)c:setter_tables_from start c ->setter_tables_from start(c+1).
Proof. exact(setter_tables_up start c(c+1)ltac:(lia)). Qed.
Lemma setter_tables_untimed {F}(start:state 64 F)c:YfBw start ->setter_tables_from start c.
Proof.
intros H en r fin At _ _ _ site s xs b ls rt Hit Here Enter _.
exact(H en site s xs b ls rt At Hit Here Enter).
Qed.
 
Coercion setter_tables_untimed:YfBw>->setter_tables_from.
Lemma YiRq {F} root(en fin s z:state 64 F)r q p:evaluate(root,en)=(r,fin) ->reached root en p s ->evaluate(p,s)=(q,z) ->clock fin<=clock z.
Proof. intros Run Hit Inner;pose proof(YaO _ _ _ _ Hit)as T;rewrite Run,Inner in T;exact T. Qed.
Lemma YiRr {F} root(en s z:state 64 F)q p:reached root en p s ->evaluate(p,s)=(q,z) ->clock(snd(evaluate(root,en)))<=clock z.
Proof. intros Hit Inner;pose proof(YaO _ _ _ _ Hit)as T;rewrite Inner in T;exact T. Qed.
Lemma YiRs {F} root(en fin s:state 64 F)r p:evaluate(root,en)=(r,fin) ->reached root en p s ->clock fin<=clock(snd(evaluate(p,s))).
Proof. intros Run Hit;pose proof(YaO _ _ _ _ Hit)as T;rewrite Run in T;exact T. Qed.
 
Lemma call_above_exit {F} root(en fin s:state 64 F)r site f xs b ls rt:evaluate(root,en)=(r,fin) ->reached root en site s ->YN site f xs ->QJ.entry_call s f xs b ls rt ->clock fin+1<=clock s.
Proof.
intros Run Hit Here Enter.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[q z]eqn:E.
pose proof(YiRq _ _ _ _ _ _ _ _ Run(YbN _ _ _ _ _ _ _ _ _ Hit Here Enter)E)as T.
pose proof(evaluate_clock _ _ _ _ E)as Z;change(clock z<=clock s-1)in Z.
destruct Enter as(vs&_&_&Tick);lia.
Qed.
Lemma timed_setter_frames {F}(start en fin:state 64 F)r c addr:setter_tables_from start c ->reached QG.entry_call start YaI en ->evaluate(YaI,en)=(r,fin) ->Yaf r ->c<=clock fin+1 ->Yd7M en addr.
Proof.
intros Sites At Run Flow Exit site s xs b ls rt Hit Here Enter field h tab key Fields;left.
pose proof(call_above_exit _ _ _ _ _ _ _ _ _ _ _ Run Hit Here Enter)as T.
exact(Sites en r fin At Run Flow Exit site s xs b ls rt Hit Here Enter ltac:(lia)field h tab key Fields).
Qed.
End Qh6.
Module QcUS.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qvz QBW QbU Qfe QwF Qab QZ QcR QbPj QZs.
Open Scope N_scope.
Import Qd5 Qsk Qx3 Qak QY QN QT QU QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD.
Import Qa2 ProtectedGlobal Qde QGD QGh Qf9.
Import Qf5 Qd2 Qi1 Qjo QbV Qbl QQ QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qui QqB.
Local Opaque evaluate.
Import QcP Qq5 QaK Qb4 Qay QdM Qbf Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qag Qcc Qbt QbX Qbu Qao QaU Qct Qw2 Qq5 QbG QcP QD5 QnJ QjM QbC QgP QJm QcZ Qab QNd QWG Qdd QaA5 QgI Q89 QdN QA0 Qbe QcD QaA3 Qbn Qap QaG QaL Qn3 Qdj QbY QhO QQB QaA8 QjO Qax Qbj QaO Qbw QZ Qmy QaA9.
Import asm.
Import panLang.
Import Qga Q1p QVq.
Import Parameters.
Import QoM QBc QrE Qt4 Qaa QJs QJx QQv Qbv QwY Qzv QbG QjC Qaj Qav.
Import SourceSemantics Parameters.
Import QaEr Quf QKd QqG QCM QNJ QNZ QtK QXw QaEw QaEx QaEy QaEv QQ7 QaF3 Qno QVN QaF6 Qc7 Qau QaAa Qa5t Qkx QwG QqJ Qi0 QbPj QZs Qyu QdF QZp Qej.
Definition YiRt {F}(start en:state 64 F):=forall ev rec msg,reached QG.entry_call start YaY en ->YpN en ev rec ->w2n rec+104<=w2n ev ->YdT ev ->scratchStart<=w2n rec ->w2n msg+176<=scratchStart ->Yj en ev 112=panSem.Word msg ->Y8 en ->YbpZ en ev rec.
End QcUS.
Module QrY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import HostMemory.
Import Parameters SourceSemantics.
Import Ast.
Import Qey Qox Qdb QkD FrameIterationWork Qba QbK Qbx Qa1 QaK Qcg Qai QaE QoH Qej Qer QdF QJ Qkq Qcb QN Qn4 QG Qat.
Import Qiu QcKE Q0Y QaR Qct Qan Qzt QlX QpG QHx.
Open Scope N_scope.
Local Opaque Yh guestAst evaluate.
Lemma YiRu {F}(P:state 64 F->Prop)head x:live_history P head x ->live_history(fun u=>P u/\live_history P head u)head x.
Proof.
intros Hist;induction Hist as[|a b H IH Past On Run La Lb].
- constructor.
- refine(history_next _ _ a b IH Past On Run(conj La H)_).
intros More;exact(conj(Lb More)(history_next _ _ a b H Past On Run La Lb)).
Qed.
Definition payment_packet {F}(start:state 64 F)bs tx msg fence first x:=YuE start x/\Ysk x msg/\Yr3 x bs tx msg fence first/\Yui x.
 
End QrY.
Module Qie.
Import Qkf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qey QkF Q8N Qar Qgq QkD Qh5 Qfa Qes QaJ QcW FrameIterationWork Qba QbZ Qak QbV QaF Qaj QcM QaD Qbx Qa1 QQ QaK QbO Qcg Qab QjN Qzt Qai QaE Qcr QzT QqQ QoH Qej Qer QdF Qm9 QJ Qac Qah QtZ Q8q Qq0 Q0Y QpG QlX QHx Qid QyH Qct Qaa QN Qn4 QG Qat Qa8.
Import Qiu QrY.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Protected.
Context {F:Type}(start:state 64 F)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Definition YhW(x:state 64 F) :=forall ev rec tail,YaM x ev rec tail ->YfG bs pl rows n bo arr tx log buf msg fence first x((ev,rec)::tail).
Definition Yro(x:state 64 F) :=YuE start x/\Ysk x msg/\Yr3 x bs tx msg fence first/\Yui x/\
YhW x.
End Protected.
 
Lemma YiRv(start x a u y:S)root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first:Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->nested_frames root stack((ev,rec)::tail) ->spill_chain x ev rec((ev,rec)::tail) ->launch_chain start x root rec stack ->xinv ev rec tail l u ->Yd1 a u ev rec ->YfG bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) ->YhW bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros Entry End Time Nest Spill Launch Xu Obs Su.
pose proof(Yhq u y root stack ev rec tail l Nest(f_equal(@Yy _)End)(f_equal(@memaddrs 64 _)End)Xu)as Xy.
assert(O:Yd1 x y ev rec).
{ intros addr A;rewrite(f_equal(@memory 64 _)End:memory y=memory u),<- (f_equal(@memory 64 _)Entry:memory a=memory x);exact(Obs addr A). }
pose proof(proj1(proj1 Xy))as(Ey&Cy&_).
destruct(YVs start x y root stack ev rec tail Nest Spill Launch Time O)as(Sp&_).
intros e r rest(E' &R' &C').
unfold YF in Ey;rewrite Ey in E';injection E' as<-;rewrite Cy in R';injection R' as<-.
pose proof(YlC y ev rec _ Sp _ C')as Eq;injection Eq as<-.
exact(Yh5 bs pl rows n bo arr tx log buf msg fence first u y _ End Su).
Qed.
Theorem YiRw input ctxt s0 k(x a u y:S)bs pl rows n bo arr tx log buf msg fence first(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->YeK a op ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,u) ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->Yro start bs pl rows n bo arr tx log buf msg fence first x ->YhW bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros D start Site Entry End Time Price Fetch Call Before After(Full&Old&Owned&Order&Store).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Full as((ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_) &Pack).
pose proof(proj1 Exec)as(E&Cur&_).
assert(Cx:YaM x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(Pack ev rec tail Cx)as((l&X) &_).
assert(Ca:YaM a ev rec tail).
{ pose proof(f_equal(@globals 64 _)Entry:globals a=globals x)as G.
unfold YaM;rewrite G;exact(conj E(conj Cur(Yie x a ev rec _(f_equal(@memory 64 _)Entry)Spill))). }
pose proof(Yhq x a root stack ev rec tail l Nest(f_equal(@Yy _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj2(proj1(Yil start x bs tx msg fence first Full Old Owned))ev rec tail Cx)as R.
pose proof(Yku x a bs tx msg fence first _(f_equal(@memory 64 _)Entry)
(f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)R)as Ra.
pose proof(YiLl input ctxt s0 k a u root stack ev rec tail op l bs pl rows n bo arr tx log buf msg fence first
D Site Price Fetch Ma Nest Xa Call Before After Ra Ca(YEB x a Entry Order)
(Yh5 bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Cx)))as Su.
destruct(YA0 x a bs tx msg fence first Entry Owned)as(owns&Rt&_).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&_).
pose proof(YEB x a Entry Order)as Ord.
pose proof(fun Q=>Yi1m input ctxt s0 k a u root stack ev rec tail op hp l Q D Site Price Fetch Ma Nest Xa Hp Hi Ca Call)as Step.
destruct(Step(Yi1f msg)(conj(Yyt x a msg Entry Old)Ord))as(Xu&Obs&_).
exact(YiRv start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first
Entry End Time Nest Spill Launch Xu Obs Su).
Qed.
Section Prefix.
Context(start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=Yro start bs pl rows n bo arr tx log buf msg fence first.
Definition YiRx(Live:S->Prop):=forall x,live_history Live head x ->Yam Yap x=true ->lower+1<=clock x ->payment_packet start bs tx msg fence first x.
Definition YiRy(Live:S->Prop):=forall x y j,Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->source_work YI YU(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->
(YbP(dec_clock x)y j ->YhW bs pl rows n bo arr tx log buf msg fence first y) /\
(forall pc u(op:word 8),let a:=Ybk(Ya0(dec_clock x))pc in
~YbP(dec_clock x)y j ->eval(dec_clock x)(Ya9(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(YA,a)=(None,u) ->Yl y=Yl u ->
~YeK a op ->YhW bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.
Theorem YYo input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(lower<=clock head ->Yro start bs pl rows n bo arr tx log buf msg fence first(Yc0 head)) ->YiRx start head lower bs tx msg fence first Live ->YiRy start head lower bs pl rows n bo arr tx log buf msg fence first Live ->forall z,live_history Live head z ->Yam Yap z=true ->lower<=clock z ->YhW bs pl rows n bo arr tx log buf msg fence first z.
Proof.
intros D start At Before After Seed Packets Steps z History On Time.
induction History as[|x y Previous IH Past Enabled Run Lx Ly].
- exact(proj2(proj2(proj2(proj2(Seed Time))))).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(Qcg.YeL x Enabled)as(w&Guard&NZ&Cl).
destruct(Packets x Previous Enabled ltac:(lia))as(Full&Stack&Owner&Order).
assert(Old:Yro start bs pl rows n bo arr tx log buf msg fence first x)by exact(conj Full(conj Stack(conj Owner(conj Order(IH Enabled ltac:(lia)))))).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(reached_child _ _ _ _ _ _ Visit(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(path_mapped _ _ _ _ M Inside)as Mi.
destruct(YaL YI YU(dec_clock x))as(j&W).
destruct(Steps x y j Past Enabled Run On Time W Lx Previous(Ly On)Old)as(Clean&Other).
destruct(classic(YbP(dec_clock x)y j))as[Finish|NC];[exact(Clean Finish)|].
destruct(YmY _ _ _(proj1 Mi)Run W)as[Finish|(pc&u&op&cost&Pc&Fetch&Call&_&End&_)];[contradiction|].
pose proof(YkU _ start(dec_clock x)y j pc(proj1 Mi)Inside Run W NC Pc)as Site.
set(a:=Ybk(Ya0(dec_clock x))pc)in*.
destruct(classic(YeK a op))as[Price|Rest].
+exact(YiRw input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op D Site eq_refl End ltac:(lia)Price Fetch Call Before After Old).
+exact(Other pc u op NC Pc Site Fetch Call End Rest).
Qed.
Theorem YiRz input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(lower<=clock head ->Yro start bs pl rows n bo arr tx log buf msg fence first(Yc0 head)) ->YiRx start head lower bs tx msg fence first Live ->YiRy start head lower bs pl rows n bo arr tx log buf msg fence first Live ->YiLc start head lower bs tx msg fence first Live pl rows n bo arr log buf/\
YiHX start head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At Before After Seed Packets Steps.
apply(YiLh start head lower bs pl rows n bo arr tx log buf msg fence first Live);[lia|].
intros z _ On Time _ History.
exact(YYo input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first Live
D At Before After Seed Packets Steps z History On Time).
Qed.
Theorem YiS0 input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start driver head ->YD QG.entry_call start(cut+1) ->YC QG.entry_call start(cut+1) ->cut<=clock head+1 ->Yne head ->Y4c head ->YIA head ->
(Yne(Yc0 head) ->YIA head ->forall ev rec tail,YaM(Yc0 head)ev rec tail ->YfG bs pl rows n bo arr tx log buf msg fence first(Yc0 head) ((ev,rec)::tail)) ->Yro start bs pl rows n bo arr tx log buf msg fence first(Yc0 head).
Proof.
intros D start At U P Low Root RootPlace Seed Head.
pose proof(YfG2 start(Yc0 head)Root(Ye1O input ctxt s0 k cut head D U P At ltac:(lia)Root RootPlace))as Bank.
specialize(Head Root Seed).
split;[|split;[exact(Yi1X head msg Root Seed)|]].
2:{ split;[|exact(conj(Yi1Z head Root Seed)Head)].
destruct Bank as(ev&rec&tail&root&stack&Exec&_&Spill&_).
pose proof(proj1 Exec)as(E&Cur&_).
destruct(Head ev rec tail(conj E(conj Cur Spill)))as((ws&item&_&_&_&Tables) &_).
exact(Yi1n head bs tx msg fence first _ Root Seed Tables). }
refine(YfT3 start(Yc0 head)Root Bank _).
intros ev rec Ev Cur.
destruct Bank as(e&r&tail&root&stack&Exec&_).
pose proof(proj1 Exec)as(A&C&_).
unfold YF in Ev,A;rewrite Ev in A;injection A as<-;rewrite Cur in C;injection C as<-.
destruct(Seed ev rec Ev Cur)as(l&Packet&Place&Slot&_).
exists l;split;[exact Exec|split;[split;[exact Packet|split;[intros p r[]|intros tab stride _ _ _ p r b len[]]]|split;[exact Place|exact Slot]]].
Qed.
End Qie.
Module QsI.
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
Import Qij QlS QcI QgK Qar QY Qag QUe Qba QbV QaT Qa7 Qmp Qbi Qaf QJ Qb8 QlX Qie QyH QhD Q8D QN Qaq QG Qaz Qaxn.
Open Scope N_scope.
Local Opaque evaluate.
Local Example loop_after_setup:Yfc Yd4 YeYX YeYW Yb7=false.
Proof. vm_compute;reflexivity. Qed.
Lemma YiS1 input ctxt s0 k sys ws:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yb7 sys ->FLOOKUP(globals sys)(strlit "ws")=Some(ValWord ws) ->Yba start ws/\exists kb,FLOOKUP(globals sys)Yef=Some(ValWord kb) /\w2n kb+128<=w2n ws.
Proof.
intros D start Root Ws.
assert(C:code start=Yh).
{ change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Safe loop_after_setup Root)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _ C _ _ Visit)as Cs.
rewrite(proj2(Yal _ _(proj1 ws_pointer_after_init)_ st _ sys Cs(proj2 ws_pointer_after_init)From))in Ws.
split.
2:{ destruct(YfaI input ctxt s0 k st D Visit)as(key&world&Named&Other&Room).
exists key;split;[|rewrite Other in Ws;injection Ws as<-;exact Room].
rewrite(proj2(Yal _ _(proj1(proj2(proj2 evm_startup_checks)))Yeo st _ sys Cs eq_refl From));exact Named. }
destruct(Y5G input ctxt s0 k st D Visit)as(hp&other&bs&item&_&_&_&_&_&Work& (Name&_) &_).
rewrite Ws in Name;injection Name as<-;exact Work.
Qed.
Local Opaque guestAst Yh.
Theorem YiS2 input ctxt s0 k x child rec frames bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
reached QG.entry_call start Yb7 x ->YaM x child rec frames ->w2n bs<=w2n log ->Yro start bs pl rows n bo arr tx log buf msg fence first x ->exists ws kb,Yba start ws/\
FLOOKUP(globals x)Yef=Some(ValWord kb) /\
Yjc x bs pl rows n bo arr tx log buf msg fence first ws kb(Yn0 x((child,rec)::frames)).
Proof.
intros D start builder Site C Before(Full&Floor&Own&Order&Store).
pose proof(Store child rec frames C)as Entry.
destruct(proj1 Entry)as(ws&item&Loc&Placed&Cache&Group).
pose proof Group as(hp&o&f&w&H&Al&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof Cache as(top&_&_&_&_&Name& (_&Tab) &_&Room&Ready).
destruct(YiS1 input ctxt s0 k x ws D Site Name)as(Work&kb&Key&PW).
pose proof(YlR bs ltac:(lia))as KeyLo.
assert(WS:w2n ws+40<=w2n bs).
{ pose proof Placed as(lo&hi&_&tab&bound&kinds&live&child0&Slot&End&_).
unfold Yj in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
lia. }
assert(Band:forall b len,YnZ ws item b len ->w2n ws<=w2n b/\(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b)).
{ intros b len[(-> & ->)|Seg];[lia|].
pose proof(YRp x top item Ready b len Seg).
split;[lia|exact(proj1(Loc b len Seg))]. }
exists ws,kb;split;[exact Work|split;[exact Key|]].
refine(YJa x bs pl rows n bo arr tx log buf msg fence first _ ws item kb Entry _(proj2(proj1(Yil start x bs tx msg fence first Full Floor Own))child rec frames C)Before _).
- destruct Own as(owns&Rt&All).
exists owns;split;[exact Rt|].
intros p r J b len A;exact(conj(All child rec frames C p r J b len A)(Floor child rec frames C p r J b len A)).
- refine(YPq x ws item kb bs pl rows n bo arr tx log builder msg fence first Cache _ _ Group).
+intros b len R;specialize(Band b len R);unfold YV;lia.
+intros b len R;specialize(Band b len R);unfold YV;lia.
Qed.
End QsI.
Module QrN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import QeZ QkQ Qi8 BBCopy QtP QqY Qqm Qdb Qav Qb0 Qaj Qta QQ Qai QtR QeX Que QN QjE QG QvH Qu9 QpF Qh9 Qi4 Quj Qvn Qve QtY QvK QvM QvO.
Open Scope N_scope.
Local Opaque evaluate guestAst Yh.
Import Parameters SourceSemantics.
Lemma YiS3 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ymg start lower ->YqA start lower ->YiBp start lower ->YiBn start lower ->YgC2 start lower.
Proof.
intros D start U P Warm LightSites Launch Memory head x y j At Past On Step Next Cut Bx W pc u op a
AS NC N1 N2 Skip NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena.
destruct(classic(YNZ a(w2n op)))as[Light|Heavy].
{ apply(Yg7L _ _ _ _ _ Bx Step Ey P2).
intros ev rec Ex Pb Fr Gap.
exact(YiGb input ctxt s0 k lower D U P Warm LightSites head x y j At Past On Step Next Cut Bx W
pc u op AS NC N1 N2 Skip NK Pc Site Body Ey Fetch Light ev rec Ex Pb Fr Gap Arena). }
assert(Other:~List.In(w2n op)[84;93;59;63;49;71]).
{ intro I;apply Heavy;unfold YNZ.
repeat destruct I as[E|I];try contradiction;symmetry in E;tauto. }
pose proof(YiAz(dec_clock x)y j pc op AS NC Pc Fetch N1 N2 NK Other)as Cases.
unfold YiAw in Cases;rewrite !List.in_app_iff in Cases.
assert(NCp:~(List.In(w2n op)[60;55;57;62;94;82;83] /\Yd9(dec_clock x))).
{ intros([E|I] &C);[apply Heavy;unfold YNZ;assert(Ca:Yd9 a)by exact C;symmetry in E;tauto|exact(Skip(conj I C))]. }
destruct Cases as[I|[I|[I|I]]].
- refine(Memory head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ _).
+apply in_or_app;left;exact I.
+intro C;exact(NCp(conj I C)).
- refine(Memory head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena _ _).
+apply in_or_app;right;exact I.
+intro C;apply Heavy;assert(Ca:Yd9 a)by exact C;unfold YNZ;tauto.
- exfalso;apply Heavy;unfold YNZ;destruct I as[E|[E|[]]];symmetry in E;tauto.
- assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
destruct(classic(YbS start y))as[Done|Missing];[exact Done|].
refine(YiAN _ x a y lower M(Qav.Yae _ _ _ D)U P Cut Site eq_refl _ _ Bx _).
+rewrite Body,Ey;exact(N.le_refl _).
+pose proof(evaluate_clock _ _ _ _ Step)as T0;change(clock(dec_clock x))with(clock x-1)in T0;lia.
+intros ev rec tail root stack Chain Current Nest Buf.
destruct(Launch head x y j At Past On Step Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch L44 L42 L41 LC P2 Arena I
ev rec tail root stack Chain(Yep x a ev rec eq_refl Current)Nest Buf)as[Keep|(Pub&_)].
*exfalso;apply Missing;apply(Yg7L _ _ _ _ _ Bx Step Ey P2).
intros e r Ex _ _ _.
pose proof Current as((V0&R0&_) &_);pose proof Ex as((V&R&_) &_).
pose proof(eq_trans(eq_sym V)V0)as Q;injection Q as ->.
pose proof(eq_trans(eq_sym R)R0)as Q;injection Q as ->;exact Keep.
*rewrite Ey;exact Pub.
Qed.
Import Qre.
Lemma YiS4 input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->Ymg start lower ->YqA start lower ->YA4 start lower ->YzY start lower ->YiBn start lower ->YgBQ start lower/\payment_rejected start lower.
Proof.
intros D start U P Warm Sites Paid Cr Memory.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(proj2(proj2(proj2(proj2(proj2(proj2 Sites))))))as Core.
pose proof(YiGc input ctxt s0 k lower D U P Warm Core Paid Cr)as Launch.
pose proof(YiS3 input ctxt s0 k lower D U P Warm Sites Launch Memory)as DR.
pose proof(YiAA input ctxt s0 k lower D M U P Warm(YiAJ _ _ Cr))as Fields.
pose proof(Yi9n _ _ M(Yi9q input ctxt s0 k lower D M U P(Yi9x _ _ M Fields)))as W4.
pose proof(YiBM _ _(YiBO _ _ _ Core))as B1.
pose proof(YiFG _ _ Paid)as G2.
split.
{ exact(Yi6i input ctxt s0 k lower D U P(Yi6o _ _(Yi8A _ _ B1))Warm(Yi8E input ctxt s0 k lower D U P B1 Warm G2(selected_call input ctxt s0 k lower D U P B1 Warm G2(Yi9J input ctxt s0 k lower D U P Warm W4 DR)))). }
intros head x y j At Past On Run Next Cut Bx W pc u op a AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena I Missing.
assert(Cases:(w2n op=244 \/w2n op=250) \/w2n op=242 \/w2n op=241 \/(w2n op=240 \/w2n op=245)).
{ unfold Yn2 in I;cbn[List.In]in I;intuition congruence. }
destruct Cases as[E|[E|[E|E]]].
- refine(Yi6h input ctxt s0 k lower D U P(Yi6o _ _(Yi8A _ _ B1))Warm
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(Yi8D input ctxt s0 k lower D U P B1 Warm G2
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(Yi8F input ctxt s0 k lower D U P B1 Warm G2
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
- refine(Yi9I input ctxt s0 k lower D U P Warm W4
head x y j At Past On Run Next Cut Bx W pc u op AS NC N1 N2 NCp NK Pc Site Body Ey Fetch Arena E _).
intro Hit;apply Missing;split;[exact I|].
split;[|split;[|split]];intro Code;first[exact Hit|exfalso;lia].
Qed.
End QrN.
Module Qkv.
Import QaM Qaz Qq8 QsZ Qsf QsM QaD QsY Qs9 Qsx Qr3 QsQ QT Qoz QsP QnE Qs8 QjD Qnc QU Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QQ QaK QJ Qba.
Import FrameIterationWork.
Import Parameters.
Import SourceSemantics.
Import Qbk.
Import Qba Qnu QbK Qau Qcw QcM Qaa Qlw QoU Qh8 Qk9 QdE QaF Qb0 QkJ Qd2 QY QaJ QZ Qac Qab Qi2 QiC QnC Qlr QdH Qgv Qce Qdv Qnj Qpt Qae Qmj Qrb Qbh Qoo Qps Qan Qro QiM QiE QfL Qa8 Qqf Qfq Qr2 Qcr Qoc Qbx Qcg QcW Qat QaE Qa1 QbZ Qak QiR Qe7 Qjc QmP QcF Qb8.
Import QcE Qbi Qa7 QaB Qmp QcO Qdl QaT Qko QfS QsI Qaj Qav QQ Qai Qox Qdb BBCopy.
Import QjD QnE Qnc QfP QgR.
Import SourceSemantics Parameters.
Import Qi4.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
 
Definition YiS5(start:state 64 HostMemory.HostMemory)lower:=forall head x y,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->evaluate(YU,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->Yra head(clock y) ->YbS start x ->Y8 x ->forall base credit,YCm x base credit ->credit<=30000002 ->forall j,source_work YI YU(dec_clock x)=Some j ->YgG3(dec_clock x)y j ->YBa y base/\YEO x y credit.
Definition YiS6(start:state 64 HostMemory.HostMemory)lower:=forall head x,reached QG.entry_call start driver head ->Qbx.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->YgDH x.
 
Lemma YiS7(head:state 64 HostMemory.HostMemory)low high:low<=high ->Yra head low ->Yra head high.
Proof. intros Le P x Past On Time;exact(P x Past On ltac:(lia)). Qed.
Theorem YiS8 input ctxt s0 k lower cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=cut ->YiS5 start lower ->YiS6 start lower ->forall head,reached QG.entry_call start driver head ->YkE(Qcg.Yc0 head) ->
(forall x,Qbx.driver_prefix head x ->Yam Yap x=true ->cut<clock x ->YbS start x) ->Yra head cut.
Proof.
intros D start U P Low Debits Blocks head Root Seed Banks.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Go:forall n c,clock head<=c+n ->cut<=c ->meter_steps head c).
{ induction n as[|n IH]using N.peano_ind;intros c Span Le.
- intros x y Past On Run Next Time.
pose proof(YaE _ _ _ _(Yck head y(Qbx.prefix_next head x y Past On Run)));lia.
- pose proof(YgD6 head(c+1)Seed(IH(c+1)ltac:(lia)ltac:(lia)))as Prev.
refine(YgD9 start head lower c M(Yae _ _ _ D)Root U P ltac:(lia)
(fun x Past On Time=>Banks x Past On ltac:(lia))_).
refine(YgG6 input ctxt s0 k head c D M Root(fun x Past On Time=>Blocks head x Root Past On ltac:(lia))_).
intros x y Past On Run Next Time Bank Arena base credit Meter Cap j Work Pending.
exact(Debits head x y Root Past On Run Next ltac:(lia)
(YiS7 head(c+1) (clock y)ltac:(lia)Prev)Bank Arena base credit Meter Cap j Work Pending). }
exact(YgD6 head cut Seed(Go(clock head)cut ltac:(lia) (N.le_refl _))).
Qed.
 
End Qkv.
Module QvX.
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
Import Qij QlS QcI QgK Qar QY Qag QUe Qba QbV QaT Qa7 Qmp Qbi Qaf QJ Qb8 QlX Qie QyH QhD Q8D QN Qaq QG Qaz Qaxn QcE QjD QaK Qbx Qa1 Qcg Qc9 Qad QsI QQ Qaa Qdl QfS Qox.
Import SourceSemantics Parameters.
Open Scope N_scope.
Local Opaque evaluate.
Local Example loop_after_block_setup:Yfc Yd4 YeYX YeYW Yb7=false.
Proof. vm_compute;reflexivity. Qed.
 
Theorem YiS9 input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yb7 s ->YgDH s.
Proof.
intros D start Root.
assert(C:code start=Yh).
{ change(code s0=Yh);unfold Yh;exact(evaluate_decls_functions _ guestAst s0 D). }
destruct dispatch_after_init_checked as(Closed&Safe&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _ C Safe loop_after_block_setup Root)as(q&st&K&Visit&From).
pose proof(Yc4 Yd4 _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YP _ _ C _ _ Visit)as Cs.
destruct(YcTH input ctxt s0 k st D Visit)as(hp&_&Hi&bs&tab&B&_&_&Gap&End&_).
exists bs;split.
- rewrite(proj2(Yal _ _(proj1 block_pointer_after_init)_ st _ s Cs(proj2 block_pointer_after_init)From));exact B.
- change(w2n Yz)with scratchStart in Hi;lia.
Qed.
End QvX.
Module QvY.
Import QY.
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
Import QG Qiz Qmh Qai Qag Qcc Qb4 Qcg QJ Qaf QT QN Qaj QbG Qav Qap QdM QaK QaF Qaa Qac Qba FrameIterationWork.
Import Qrk Qh4 Qct Qa1 Qbx QKF QkD QMs Qk1 Qqn Qce Qcw Qau QtU Qno Qc7 QcM Qw3 Qg2 QJm QgP QgE QdZ Qam QZ Qak QQ QbD Qbl QPW Qab QbC QaG QaL.
Import Q0c QdF QbK Qayl Qd3 QaiS QOq Qdf QbS Qao Qn3 Qc5F Qc8 ProtectedGlobal Qa2 QaX Qat QaE Qdj.
Import lemmas.
Import QBW QbU QwF Qd5 Qsk Qx3 QY QN QT QbZ Qbk Qat QaC.
Import QG3 Qvz FrameIterationWork Qeh Qfe.
Import QcZ Qto QcY Qa5 Qa8 QCo QCp Qba QFH QGK Qju Qyi QJ QiD Qa2 Qde QGD QGh Qf9 Qf5 Qd2 Qi1 Qjo QbV Qbl QGW QnO QbD QZ QIN QzM QxC QdG Qe5 QaJ Qah Qac QbG Qap QaG.
Import QF9 Qeg Q8u ProtectedGlobal Qag Qj4 Qack QU Qab Qad Qae QAI QaA Qak QQ.
Import Parameters.
Import Qby QaAH QaRL QaJ Qa5B QaRK QNz Qdj Qat QaE QbY QnZ Qgx QaU Qui Qah Qeg Qay QJm QdG QcZ QbS QlO Qw2 QdN Qbn Qbe QcD Q1t QaM Qao Qbu Qil Q0c QdF QbK QlN Q6g Qiz Qd2 Qaym QqU Qe7 Qd3.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Definition YiSA {F}(s:state 64 F)ev:=Yj s ev 32=panSem.Word(n2w 0).
Lemma YiSB {F}(s t:state 64 F)ev:Yy t=Yy s ->YiSA s ev ->YiSA t ev.
Proof. intros E L;unfold YiSA,Yj in*;rewrite(f_equal fst E:memory t=memory s);exact L. Qed.
Lemma YiSC {F}(s t:state 64 F)ev:(forall i,YmO i ->Yj t ev i=Yj s ev i) ->YiSA s ev ->YiSA t ev.
Proof. intros K L;unfold YiSA;rewrite K by(unfold YmO;auto);exact L. Qed.
Lemma YiSD {F}(s t:state 64 F)child rec ret:mapped s ->Ybh s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->YjR s child ->evaluate(Yi guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->YiSA s child ->YiSA t child.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run P;destruct(YdAH s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_&Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|intro E;apply(f_equal w2n)in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold YiSA,Yj in*;rewrite Fields by auto;exact P.
Qed.
 
End QvY.
