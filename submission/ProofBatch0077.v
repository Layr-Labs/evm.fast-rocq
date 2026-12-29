From Candidate Require Import ProofBatch0076 ProofBatch0000 ProofBatch0023 ProofBatch0014 ProofBatch0015 ProofBatch0001 ProofBatch0035 ProofBatch0070 ProofBatch0053 ProofBatch0046 ProofBatch0043 ProofBatch0059 ProofBatch0026 ProofBatch0022 ProofBatch0024 ProofBatch0055 ProofBatch0064 ProofBatch0074 ProofBatch0069 ProofBatch0013 ProofBatch0045 ProofBatch0057 ProofBatch0054 ProofBatch0004 ProofBatch0009 ProofBatch0047 ProofBatch0075 ProofBatch0036 ProofBatch0042 ProofBatch0044 ProofBatch0068 ProofBatch0071 ProofBatch0005 ProofBatch0037 ProofBatch0038 ProofBatch0012 ProofBatch0030 ProofBatch0018 ProofBatch0049 ProofBatch0006 ProofBatch0056 ProofBatch0058 ProofBatch0028 ProofBatch0039 ProofBatch0061 ProofBatch0062 ProofBatch0051 ProofBatch0034 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0016 ProofBatch0065 ProofBatch0041 ProofBatch0067 ProofBatch0011 ProofBatch0008 ProofBatch0027 ProofBatch0007 ProofBatch0063 ProofBatch0073 ProofBatch0019 ProofBatch0003 ProofBatch0066 ProofBatch0020 ProofBatch0010 ProofBatch0072 ProofBatch0033 ProofBatch0025 ProofBatch0031 ProofBatch0017 ProofBatch0032 ProofBatch0060.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.

Module Q9P.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QG QT QN QU QQ QJ Qaf Qaa Qaj Qau Qm8 Qb4 Qba Qby QgF Qbk Qkb QaU QbR Qao Qbt Qf8 QaQ Qft QhK Qc5 Q18 QagL Qh5 Qht Qa6 Qdl Qam Qd7 QaR Qes Qfn QaA Qaq Qad QfG QbC Qas QZ QY Qab QbX Qbn Qaz QgA QcU QaV Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qa2Z QajF Qcp Qrc Qai QfN QfW QMX Qcs Qan Qdj QQA QsQ QPq QdZ QakB QeV Qpp Qj6 QAg Qbr.

Lemma wrapper_path_nibble input ctxt s0 k lower root after msg packet p en pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
wrapper_packet_origin start lower root after msg packet ->reached root after p en ->Ya9 start pl ->
exists nib,FLOOKUP(globals en)YaD=Some(ValWord nib) /\w2n nib+64<=w2n pl.
Proof.
intros D start(site & ls & ret & At & Enter & Run & Time & Named & Heap & Path)To Bound.
pose proof(evaluate_decls_functions _ guestAst s0 D:code start=Yi)as C.
assert(Wrapper:reached QG.entry_call start Ybe(set_locals ls(dec_clock site))).
{ eapply reached_child;[exact At|eapply bound_run;exact Enter]. }
destruct block_output_dominates_messages as(Closed & Base & Bad & Only & _).
destruct(Yft _ _ _ Closed _ _ _ _ C Base Bad Wrapper)as(q & out & Mark & R & Sub).
pose proof(Yc9 _ _ _ _ _ C R Mark)as Member;rewrite Only in Member;destruct Member as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Sub(Yn _ _ _ _ _ _ Path To))as Later.
destruct(YDr input ctxt s0 k out p en D R Later)as(bs & nib & B & N & Fit).
exists nib;split;[exact N|apply(Bound nib);rewrite(YkW input ctxt s0 k out en p D R Later)in N;exact N].
Qed.
Lemma Y4L {F}(en z:state 64 F)r:
code en=Yi ->evaluate(after_block_read,en)=(r,z) ->YaU r ->exists v,r=Some(panSem.Return v).
Proof.
intros C E Flow;destruct r as[[| | | |v|tag v|]|];try contradiction.
- now exists v.
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yjh(after_block_read,en)C ltac:(vm_compute;reflexivity)_ _ E v eq_refl).
- change(evaluate(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))),en)=(None,z))in E.
destruct(YA4 _ _ _ _ _ _ _ _ _(reached_root _ _)E)as(vs & b & ls & rt & val & mid & last & _ & _ & _ & _ & _ & _ & Tail & _).
exfalso;exact(YbxW _ _ _ Tail).
Qed.

Theorem YjZ1 input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r(owns:word 64->N->Prop):
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA s msg in
(forall b len,Yag base packet stop b len ->owns b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->
w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(after_block_read,en)=(r,z) ->YaU r ->lower<=clock z ->scan en ->
scan z /\forall a,YiS pl bo a ->memory z a=memory en a.
Proof.
intros base scan Sub D start At Nib NB SB Pbs Bbo Bar Floor Before Buf Pl Bo U P Run Flow Cut(Gr & Ix).
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ At)as C.
destruct(Y4L en z r C Run Flow)as[v ->].
split;[split|].
- refine(Y65 input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v owns _ D At Nib ltac:(lia)ltac:(lia)ltac:(lia)U P Gr Run Cut).
apply Sub;left;left;left;unfold Ybp;right;right;right;right;right;auto.
- refine(YaFa input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop nib v D At Nib ltac:(lia)ltac:(lia)ltac:(lia)U P _ Before Buf Ix Run Cut).
exact(conj(Yd4 en bs tx msg fence first owns _ Sub(proj1 Gr))(proj2 Gr)).
- destruct(proj1 Gr)as(h & os & fs & ws0 & Ptr & Al & Max & Bl & Tr & Fence & End & Top & _).
intros a A;assert(Bounds:w2n pl<=w2n a /\w2n a+8<=w2n h).
{ destruct A as[L|[Lo Hi]];[|lia];destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
apply(YjH en z a v C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en z h nib a lower v D At Ptr Max ltac:(lia)Nib);try assumption;lia.
Qed.


Theorem YeNs input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r:
let base:=YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first in
let owns:=Yag(fun b len=>base b len \/(b=bo /\len=Yc5 bo arr))packet stop in
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)msg fence first owns /\YbA s msg in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->
w2n nib+64<=w2n pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n bo ->
w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(after_block_read,en)=(r,z) ->YaU r ->lower<=clock z ->scan en ->
scan z /\forall a,YiS pl bo a ->memory z a=memory en a.
Proof.
intros base owns scan.
apply(YjZ1 input ctxt s0 k en z lower bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first nib r owns).
intros b len[I|I];[left;now left|now right].
Qed.
End Q9P.

Module Q7V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QMe QhN Qbe Qcv QN QT QaW Qbr QaV Qc5 Qbg Qam.
Local Opaque evaluate Yi guestAst.

Fixpoint phrase_tree_check(phrase:prog 64->bool)(leaf:funname->bool)(fuel:nat)f:bool:=
if leaf f then true else if arithmetic_reader 8 f then true else match fuel with
|O=>false
|S n=>match FLOOKUP Yi f with
|Some(_,(body,_))=>YeM(fun q=>phrase q ||Yk6 q) (phrase_tree_check phrase leaf n)body
|None=>false end end.

Theorem YaGc {F} root(start:state 64 F)(P:state 64 F->Prop)lower phrase leaf:
mapped start ->
(forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) ->
(forall q u r z,phrase q=true ->reached root start q u ->evaluate(q,u)=(r,z) ->YaU r ->lower<=clock z ->P u ->P z) ->
(forall q f xs u b ls rt r z,leaf f=true ->reached root start q u ->YJ q f xs ->
QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(r,z) ->Yaf r ->lower<=clock z ->P call ->P z) ->
forall fuel q f xs u b ls rt r z,phrase_tree_check phrase leaf fuel f=true ->reached root start q u ->
YJ q f xs ->QJ.entry_call u f xs b ls rt ->let call:=set_locals ls(dec_clock u)in
evaluate(b,call)=(r,z) ->Yaf r ->lower<=clock z ->P call ->P z.
Proof.
intros M Same Atom Terminal;induction fuel as[|n IH];intros q f xs u b ls rt r z Pass At Here Enter call Eval Flow Cut Live;
cbn[phrase_tree_check]in Pass;destruct(leaf f)eqn:Base in Pass;
try solve[exact(Terminal _ _ _ _ _ _ _ _ _ Base At Here Enter Eval Flow Cut Live)].
all:pose proof(path_mapped _ _ _ _ M At)as Mu;pose proof Enter as(vs & Args & Look & Tick);rewrite(proj1 Mu)in Look.
all:destruct(arithmetic_reader 8 f)eqn:Read in Pass;
try solve[destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(Same call z Mu(YbP 8 f Read _ _ _ _ Look call z r(proj1 Mu)Eval)D B Live)].
- discriminate Pass.
- destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn in Pass;[|discriminate Pass].
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(YbQ root start q u f xs p ls rt At Here Enter)as Root;fold call in Root.
assert(Plan:YdX p call P p).
{ refine(YZN p call P _(phrase_tree_check phrase leaf n)p Mu Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaN _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test(Yn _ _ _ _ _ _ Root V)Run Out ltac:(lia)Old). }
pose proof(path_mapped p call _ _ Mu V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Same s t Ms(Ydf no_reads YgZ a Good s t o(proj1 Ms)Run)D B Old).
- intros a name args Good H s body loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in *;pose proof(YbQ p call a s name args body loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaN _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(IH _ _ _ _ _ _ _ _ _ Good(Yn _ _ _ _ _ _ Root V)H En Run Out ltac:(lia)
(Same s entry(path_mapped p call _ _ Mu V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)Live Eval);destruct r;exact Flow || contradiction.
Qed.
Definition YbDB:=phrase_tree_check(fun _=>false).
Definition YfB1 {F} root(start:state 64 F)P lower leaf M Same:=
YaGc root start P lower(fun _=>false)leaf M Same(fun q u r z Bad=>ltac:(discriminate)).
End Q7V.

Module Qdpj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qg6 Qbb.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import QeR QW9.
Import Qf8 Qbc.
Lemma YeSE {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:
YaV s bs pl rows n bo arr tx log builder ->Yo s hp ->
List.In spec(if blk then block_rows++[YaC]else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yaj s base(record_offset spec)(Yv item) ->
YaM s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->YdA s t(w2n(YE bs))52 ->
Yaj t base(record_offset spec)(Yv item) /\YaM t stop item.
Proof.
intros(h & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds)Ptr Member base Off Slot R Grow Dom Byte Lo Roof Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
pose proof(Y2c s hp _ _ Group)as Gr.
assert(Rep:List.Forall2(YaP s base)(if blk then block_rows++[YaC]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybg s base _ _ spec Rep Member)as(pre & q & post & Eq & Sq & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite Eq;apply in_elt).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(Ya6 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item;split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold Yj in *;rewrite Keep;[exact Cell|]];unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);[left|right];lia.
- apply(YpT t hp stop q Grow);apply(Yed s t hp q R Dom Byte).
intros b len a Seg[L Top];pose proof(Apart _ _ _ _(active_key_region bs pl rows n bo arr tx log builder)Seg)as Sep.
unfold YS in Sep;apply Keep;lia.
Qed.
Theorem Yker {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:
YaV s bs pl rows n bo arr tx log builder ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
YfC s tx(YE bs) ->YbS s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->YdA s t(w2n(YE bs))52 ->
YfC t tx(YE bs) /\YbS t bs tx.
Proof.
intros G H P Grow(hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb)Dom Byte Lo Roof Keep.
unfold Yo in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(YeSE s t bs pl rows n bo arr tx log builder hp stop false _ c G H Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Lo Roof Keep)as(Cs & Cr).
destruct(YeSE s t bs pl rows n bo arr tx log builder hp stop false(Build_record_table 8 20 24 32)a G H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Lo Roof Keep)as(As & Ar).
destruct(YeSE s t bs pl rows n bo arr tx log builder hp stop true _ b G H Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Lo Roof Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End Qdpj.

Module QcXA.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qg6 Qbb.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Lemma YgFt {F}(s:state 64 F)bs pl rows n bo arr tx log builder hp q r spec:
YaV s bs pl rows n bo arr tx log builder ->Yo s hp ->
List.In spec tx_rows ->Yaj s tx(record_offset spec)(Yv q) ->
YaM s hp q ->Yaj s bs 72(Yv r) ->YaM s hp r ->
Yat(YV q)r /\w2n bs+80<=w2n(Yv r).
Proof.
intros(h & old & fresh & H & Al & Lim & BsLo & TxLo & BG & TG & Block & Tx & ND & Group & Bounds)Ptr In Sq Rq Sr Rr.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
assert(Mem:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block Mem)as(pre & ab & post & Eo & Sb & _).
destruct(Ybg s tx _ fresh spec Tx In)as(pr & aq & ps & Ef & Sa & _).
assert(Ib:List.In ab(old++fresh))by(apply in_or_app;left;rewrite Eo;apply in_elt).
assert(Iq:List.In aq fresh)by(rewrite Ef;apply in_elt).
assert(Ia:List.In aq(old++fresh))by(apply in_or_app;auto).
pose proof(Y2c s hp _ _ Group)as Gr.
destruct(proj1 Gr ab Ib)as(Rb & Away).
assert(Eb:r=ab)by(apply(Ya6 s hp hp r ab(proj1 Rr)Rb);pose proof(proj2 Sr);pose proof(proj2 Sb);change(record_offset YaC)with 72 in *;congruence).
assert(Ea:q=aq)by(apply(Ya6 s hp hp q aq(proj1 Rq)(proj1(proj1 Gr aq Ia)));pose proof(proj2 Sq);pose proof(proj2 Sa);congruence).
subst r q;split.
- apply(proj2 Gr ab aq Ib Ia);intro Same.
assert(Cut:old++fresh=pre++ab::(post++fresh))by(rewrite Eo,<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yv pre)(map Yv(post++fresh))(Yv ab)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;auto.
- assert(O:Yda(Ybp bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold Ybp;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
destruct(Away _ _ _ _ O(or_introl(conj eq_refl eq_refl)))as[L|L];change(w2n(n2w 88:word 64))with 88 in *;destruct Rb as(Base & _);unfold sourceBase in Base;lia.
Qed.
End QcXA.

Module QcXB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 QPs Qcd QaA.
Import Qjc Qoi Qapa Qsz Ql2 QrC.
Theorem YgtA {F}(s t:state 64 F)owner hp item off name key:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yaj s owner off(Yv item) ->
YaM s hp item ->w2n key+Yas item+7<=w2n(Yv item) ->
Ya s(strlit name)key ->evaluate(YdR off name,s)=(None,t) ->
exists stop out,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
Yv out=Yv item /\Yas out=Yas item /\YaM t stop out.
Proof.
intros M H Al Lim Ts Slot Row Older Key Run.
destruct(YkP s t _ name owner(Yv item)key(proj1 M)Ts Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
pose proof(YhL s en hp item Entry Row)as Re.
destruct(Yoy en fin hp rv Me He Al Lim Body)as(_ & stop & P & A & Span).
assert(Pt:Yo t stop)by(change(Yo(Yl t)stop);rewrite Exit;exact P).
destruct(YcwB en fin hp item key _ rv Re He Al Lim(or_introl Older)Me T K V Body)as[Same|(ns & ord & endp & Hp & _ & Grown)].
- exists stop,item;split;[exact Pt|split;[exact A|split;[exact Span|split;[reflexivity|split;[reflexivity|]]]]].
exact(YpT t hp stop item(proj1 Span)(YhL fin t hp item Exit Same)).
- unfold Yo in Hp;rewrite P in Hp;injection Hp as <-.
exists stop,(relocated_row item hp ns ord);split;[exact Pt|split;[exact A|split;[exact Span|split;[reflexivity|split;[reflexivity|]]]]].
exact(YhL fin t stop _ Exit Grown).
Qed.
End QcXB.

Module Qdpk.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qg6 Qbb.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import QcXA Qrx QeR Qapa Qoi QW9.
Theorem Ykeo {F}(s t:state 64 F)bs pl rows n bo arr tx log builder addr ret:
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
YfC s tx(YE bs) ->YbS s bs tx ->
96<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
YaV t bs pl rows n bo arr tx log builder /\YfC t tx(YE bs) /\YbS t bs tx.
Proof.
intros M G(hc & c & Hc & Sc & Rc & Wc & Floor) ((ha & a & Ha & Sa & Ra & Wa) & hp & r & H & Sr & R & Width)Low High Addr Run.
pose proof G as(h & old & fresh & Pg & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds).
unfold Yo in Pg,Hc,Ha;rewrite H in Pg,Hc,Ha;injection Pg as <-;injection Hc as <-;injection Ha as <-.
destruct(YgFt s bs pl rows n bo arr tx log builder hp a r(Build_record_table 8 20 24 32)G H(or_introl eq_refl)Sa Ra Sr R)as(AwayA & Base).
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
destruct(YgFt s bs pl rows n bo arr tx log builder hp c r _ G H Cin Sc Rc Sr R)as(AwayC & _).
destruct(Ya6e s t bs pl rows n bo arr tx log builder addr ret M G Low High Addr Run)as(Gt & Outer).
destruct(Yoj s t bs(Yv r)ret(proj1 M)BG Sr Run)as(en & fin & rv & key & Entry & Exit & Key & T & K & V & Body).
unfold Ya in Key,Addr;rewrite Addr in Key;injection Key as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
pose proof(YhL s en hp r Entry R)as Re.
destruct(Yoy en fin hp rv Me He Al Lim Body)as(_ & stop & Pf & As & Span).
assert(Pt:Yo t stop)by(change(Yo(Yl t)stop);rewrite Exit;exact Pf).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
pose proof(YjU en fin hp r addr(n2w 1)rv(proj1 Re)He Lim Me T K V Body)as Keep.
assert(Peer:forall q,YaM s hp q ->Yat(YV q)r ->YaM t stop q).
{ intros q Rq Away;apply(YpT t hp stop q(proj1 Span));apply(Yed s t hp q Rq Dom Byte).
intros b len cell Seg Word;pose proof Rq as((BaseQ & W & Str & Rep) & _).
destruct(Ycu s hp _ _ _ _ Rep BaseQ Str b len Seg)as(L & Nn & End).
change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;exact(Keep b len cell L Nn End(proj1(YeZ _ _)Away b len Seg)Word). }
assert(TxSlot:forall off tab,off+8<=72 ->Yaj s tx off tab ->Yaj t tx off tab).
{ intros off tab Off(D & Cell);split;[now rewrite Dom|unfold Yj in *;rewrite(Outer tx 72 _(or_intror(conj eq_refl eq_refl)));[exact Cell|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
split;[exact Gt|split].
- exists stop,c;split;[exact Pt|split;[exact(TxSlot 40 _ ltac:(lia)Sc)|exact(conj(Peer c Rc AwayC)(conj Wc Floor))]].
- split;[exists stop,a;exact(conj Pt(conj(TxSlot 8 _ ltac:(lia)Sa)(conj(Peer a Ra AwayA)Wa)))|].
assert(Bslot:Yaj t bs 72(Yv r)).
{ destruct Sr as(D & Cell);split;[now rewrite Dom|].
assert(O:Yda(Ybp bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold Ybp;right;right;right;right;right;auto).
unfold Yj in *;rewrite(Outer _ _ _ O);[exact Cell|unfold YA;change(w2n(n2w 88:word 64))with 88;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
assert(Older:w2n addr+Yas r+7<=w2n(Yv r))by(rewrite Width;lia).
destruct(YcwB en fin hp r addr(Word(n2w 1))rv Re He Al Lim(or_introl Older)Me T K V Body)as[Same|(ns & ord & endp & Pe & _ & Grow)].
+ exists stop,r;exact(conj Pt(conj Bslot(conj(YpT t hp stop r(proj1 Span)(YhL fin t hp r Exit Same))Width))).
+ unfold Yo in Pe;rewrite Pf in Pe;injection Pe as <-;exists stop,(relocated_row r hp ns ord);exact(conj Pt(conj Bslot(conj(YhL fin t stop _ Exit Grow)Width))).
Qed.
End Qdpk.

Module QchR.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qg6 Qbb.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import QeR QW9.
Lemma YeSD {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:
YaV s bs pl rows n bo arr tx log builder ->Yo s hp ->
List.In spec(if blk then block_rows++[YaC]else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yaj s base(record_offset spec)(Yv item) ->
YaM s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yaj t base(record_offset spec)(Yv item) /\YaM t stop item.
Proof.
intros(h & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds)Ptr Member base Off Slot R Grow Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
pose proof(Y2c s hp _ _ Group)as Gr.
assert(Rep:List.Forall2(YaP s base)(if blk then block_rows++[YaC]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybg s base _ _ spec Rep Member)as(pre & q & post & Eq & Sq & _).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite Eq;apply in_elt).
destruct(proj1 Gr q I)as(Ready & Apart).
assert(E:item=q)by(apply(Ya6 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item;split.
- destruct Slot as(D & Cell);split;[now rewrite Dom|unfold Yj in *;rewrite Keep;[exact Cell| |]];unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YpT t hp stop q Grow);apply(Yed s t hp q R Dom Byte).
assert(O:Yda(Ybp bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))by(left;unfold Ybp;right;right;right;right;right;auto).
destruct(Bounds _ _ O)as(_ & Len & _).
intros b len a Seg[L Top];pose proof Ready as(Base & W & Str & Contents).
destruct(Ycu s hp _ _ _ _ Contents Base Str b len Seg)as(First & Width & End).
destruct(Apart _ _ _ _ O Seg)as[Hi|Hi];change(w2n(n2w 88:word 64))with 88 in Hi;apply Keep;lia.
Qed.
Theorem YdMY {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop:
YaV s bs pl rows n bo arr tx log builder ->Yo s hp ->Yo t stop ->w2n hp<=w2n stop ->
YfC s tx(YE bs) ->YbS s bs tx ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YfC t tx(YE bs) /\YbS t bs tx.
Proof.
intros G H P Grow(hc & c & Hc & Sc & Rc & Wc & Floor)((ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb)Dom Byte Keep.
unfold Yo in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(YeSD s t bs pl rows n bo arr tx log builder hp stop false _ c G H Cin ltac:(change(40+8<=72);lia)Sc Rc Grow Dom Byte Keep)as(Cs & Cr).
destruct(YeSD s t bs pl rows n bo arr tx log builder hp stop false(Build_record_table 8 20 24 32)a G H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra Grow Dom Byte Keep)as(As & Ar).
destruct(YeSD s t bs pl rows n bo arr tx log builder hp stop true _ b G H Bin ltac:(change(72+8<=80);lia)Sb Rb Grow Dom Byte Keep)as(Bs & Br).
split;[exists stop,c;exact(conj P(conj Cs(conj Cr(conj Wc Floor))))|split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))]].
Qed.
End QchR.

Module Qdpl.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QchR QrT QeR.
Theorem Ykes input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaV en bs pl rows n bo arr tx log builder ->YfC en tx(YE bs) ->YbS en bs tx ->w2n YF<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
YfC last tx(YE bs) /\YbS last bs tx.
Proof.
intros D start Sys Site U P G Cache Indexes Floor Run Time;pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof G as(hp & old & fresh & Hp & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
destruct(Yac9 input ctxt s0 k sys after_block_read en D Sys Site)as(owner & nib & B & Nib & Nlo);rewrite Bs in B;injection B as <-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjH en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yhk after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
exact(YdMY en last bs pl rows n bo arr tx log builder hp next G Hp H(proj1 Span)Cache Indexes Dom Byte Old).
Qed.
End Qdpl.

Module Qb9v.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QDX Qrx Qip.
Import Qdpk Qdpl QrT QeR Qwh.
Definition Ya5a {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
YaV s bs pl rows n bo arr tx log builder /\YfC s tx(YE bs) /\YbS s bs tx.
Lemma YbIl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
Yl t=Yl s ->Ya5a s bs pl rows n bo arr tx log builder ->Ya5a t bs pl rows n bo arr tx log builder.
Proof.
intros E(G & Cache & Ix);split;[change(YaV(Yl t)bs pl rows n bo arr tx log builder);now rewrite E|exact(conj(YiI s t _ _ E Cache)(YdD s t _ _ E Ix))].
Qed.
Theorem Yi9g input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Ya5a st bs pl rows n bo arr tx log builder ->w2n YF<=w2n bs ->
Ya st(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
Ya5a last bs pl rows n bo arr tx log builder.
Proof.
intros D start Sys Site U P G Floor Addr Low High Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
destruct(YoL _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en & fin & before & done_ & v & AtMark & Entry & Key & Mark & Next & _ & AtW & Read & Exit)].
- exact(YbIl st last bs pl rows n bo arr tx log builder Eq G).
- destruct(YbIl st en bs pl rows n bo arr tx log builder Entry G)as(MarkG & Cache & Ix).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(Ykeo en fin bs pl rows n bo arr tx log builder target v Me MarkG Cache Ix Low High Key Mark)as Fin.
destruct(YbIl fin before bs pl rows n bo arr tx log builder Next Fin)as(Gw & Cw & Iw).
pose proof(YaN _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
pose proof(Yd8A input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Floor Read ltac:(lia))as Gt.
pose proof(Ykes input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder rv D Sys AtW U P Gw Cw Iw Floor Read ltac:(lia))as Both.
exact(YbIl done_ last bs pl rows n bo arr tx log builder Exit(conj Gt Both)).
Qed.
End Qb9v.

Module Qdpm.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qg6 Qbb.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import QcXA Qrx QeR Qapa Qoi QW9.
Import QcXB Qb9v Q4A.
Theorem Ykep {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
mapped s ->Ya5a s bs pl rows n bo arr tx log builder ->
Ya s(strlit "k")(YE bs) ->evaluate(YdR 40 "k",s)=(None,t) ->
Ya5a t bs pl rows n bo arr tx log builder.
Proof.
intros M(G & (hc & c & Hc & Sc & Rc & Wc & Floor) & (ha & a & Ha & Sa & Ra & Wa) & hb & b & Hb & Sb & Rb & Wb)Key Run.
pose proof G as(hp & old & fresh & H & Al & Lim & BT & Th & BG & TG & Block & Tx & ND & Group & Bounds).
unfold Yo in Hc,Ha,Hb;rewrite H in Hc,Ha,Hb;injection Hc as <-;injection Ha as <-;injection Hb as <-.
set(buf:=YE bs)in *.
assert(Fit:w2n buf+64<=dimword 64).
{ pose proof(proj1 Rc)as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & ((Off & Nn & Or) & _ & _ & _) & _).
change(w2n buf+64<=18446744073709551616);change(w2n hp<=2952790016)in Lim;lia. }
destruct(YaCl s t bs pl rows n bo arr tx log builder M G Fit Key Run)as(Gt & Outer).
destruct(YgtA s t tx hp c 40 "k" buf M H Al Lim TG Sc Rc ltac:(rewrite Wc;lia)Key Run)as(stop & out & P & Al0 & Grow & Same & Size & Ro).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
assert(Record:forall base len off tab,Yda(Ybp bs pl rows n log bo arr builder tx)tx base len ->off+8<=len ->Yaj s base off tab ->Yaj t base off tab).
{ intros base len off tab O Off(D & V);split;[now rewrite Dom|unfold Yj in *;rewrite(Outer base len _ O);[exact V|unfold YA;destruct(Bounds _ _ O)as(_ & _ & Top);rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
assert(TxO:Yda(Ybp bs pl rows n log bo arr builder tx)tx tx 72)by(right;auto).
assert(BO:Yda(Ybp bs pl rows n log bo arr builder tx)tx bs 80)by(left;left;auto).
destruct(YkP s t 40 "k" tx(Yv c)buf(proj1 M)TG Sc Key Run)as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact H).
pose proof(YjU en fin hp c buf(n2w 1)rv(proj1(YhL s en hp c Entry Rc))He Lim Me T K V Body)as Keep.
pose proof(Y2c s hp _ _ Group)as Gr.
assert(Member:forall base specs items spec q,(forall x,List.In x items ->List.In x(old++fresh)) ->List.Forall2(YaP s base)specs items ->List.In spec specs ->
Yaj s base(record_offset spec)(Yv q) ->YaM s hp q ->List.In q(old++fresh)).
{ intros base specs items spec q Side Re In Slot R.
destruct(Ybg s base specs items spec Re In)as(pr & actual & po & E & S0 & _).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite E;apply in_elt).
assert(Eq:q=actual)by(apply(Ya6 s hp hp q actual(proj1 R)(proj1(proj1 Gr actual I)));pose proof(proj2 Slot);pose proof(proj2 S0);congruence).
now rewrite Eq. }
assert(Cin:List.In(Build_record_table 40 52 56 8)tx_rows)by(cbn[tx_rows List.In];tauto).
assert(Bin:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
assert(L:forall q,List.In q old ->List.In q(old++fresh))by(intros;apply in_or_app;auto).
assert(Ri:forall q,List.In q fresh ->List.In q(old++fresh))by(intros;apply in_or_app;auto).
pose proof(Member tx tx_rows fresh _ c Ri Tx Cin Sc Rc)as Ic.
assert(Peer:forall q,List.In q(old++fresh) ->YaM s hp q ->Yas q=20 ->YaM t stop q).
{ intros q Iq Rq Width;assert(Ne:Yv c<>Yv q)by(intro Eq;pose proof(Ya6 s hp hp c q(proj1 Rc)(proj1 Rq)Eq)as ->;lia).
apply(YpT t hp stop q(proj1 Grow));apply(Yed s t hp q Rq Dom Endian);intros base len cell Seg Cont.
pose proof Rq as((B & W & Str & Rep) & _);destruct(Ycu s hp _ _ _ _ Rep B Str base len Seg)as(Low & Bytes & End).
change(memory(Yl t)cell=memory(Yl s)cell);rewrite Exit,<-Entry;exact(Keep base len cell Low Bytes End(proj1(YeZ _ _)(proj2 Gr c q Ic Iq Ne)base len Seg)Cont). }
split;[exact Gt|split].
- exists stop,out;split;[exact P|rewrite Same;split;[exact(Record tx 72 40 _ TxO ltac:(lia)Sc)|exact(conj Ro(conj(eq_trans Size Wc)Floor))]].
- split.
+ exists stop,a;exact(conj P(conj(Record tx 72 8 _ TxO ltac:(lia)Sa)(conj(Peer a(Member tx tx_rows fresh(Build_record_table 8 20 24 32)a Ri Tx(or_introl eq_refl)Sa Ra)Ra Wa)Wa))).
+ exists stop,b;exact(conj P(conj(Record bs 80 72 _ BO ltac:(lia)Sb)(conj(Peer b(Member bs _ old _ b L Block Bin Sb Rb)Rb Wb)Wb))).
Qed.
End Qdpm.

Module QcE8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Lemma active_same_data {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
YaV s bs pl rows n bo arr tx log builder ->
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
YaV t bs pl rows n bo arr tx log builder.
Proof.
intros G Data Dom Byte;pose proof G as(hp & old & fresh & Ptr & Al & Hi & _).
pose proof(f_equal snd Data:globals t=globals s)as Gl.
apply(Yab5 s t bs pl rows n bo arr tx log builder hp hp);try assumption;try lia;try now rewrite Gl.
- unfold Yo;rewrite Gl;exact Ptr.
- intros;now rewrite(f_equal fst Data:memory t=memory s).
Qed.
Import Qdpj Qdpm Qb9v QeR QrT Qwh.
Lemma Yez7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
Ya5a s bs pl rows n bo arr tx log builder ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ya5a t bs pl rows n bo arr tx log builder.
Proof.
intros(G & C & I)Data Dom Byte;pose proof(f_equal fst Data:memory t=memory s)as Mem;pose proof(f_equal snd Data:globals t=globals s)as Gl.
exact(conj(active_same_data s t bs pl rows n bo arr tx log builder G Data Dom Byte)(conj(Yxr s t _ _ C Gl Dom Byte Mem)(YDv s t _ _ I Gl Dom Byte Mem))).
Qed.
Theorem Ykeq {F}(s t:state 64 F)bs pl rows n bo arr tx log builder ret:
let buf:=YE bs in mapped s ->Ya5a s bs pl rows n bo arr tx log builder ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Ya5a t bs pl rows n bo arr tx log builder.
Proof.
intros buf M Ready Buf Lo Floor Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- exact(Yez7 s t bs pl rows n bo arr tx log builder Ready Data Dom Byte).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite <-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Yez7 s en bs pl rows n bo arr tx log builder Ready Before De Be)as Ren.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz & Around);
destruct(YbIl en entry bs pl rows n bo arr tx log builder eq_refl Ren)as(Ge0 & Ce & Ie);pose proof Ge0 as(hp & _ & _ & H & _);
assert(Hz:Yo z hp)by(unfold Yo;rewrite Gz;exact H);
pose proof(Yker entry z bs pl rows n bo arr tx log builder hp hp Ge0 H Hz(N.le_refl _)Ce Ie(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Lo Floor Around)as Both;
pose proof(Y2C entry z bs pl rows n bo arr tx log builder Ge0 Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite <-EqualKey;unfold u;apply YaS).
pose proof(Ykep u mid bs pl rows n bo arr tx log builder Mu(YbIl z u bs pl rows n bo arr tx log builder eq_refl(conj Gz0 Both))Key Write)as Gm.
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
apply(Yez7 mid t bs pl rows n bo arr tx log builder Gm All);[now rewrite(proj2 Mt),(proj2 Mm)|].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End QcE8.

Module QcXC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QaG QPP Qgr QcD.
Import Qar Qbm QxQ Qbf.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import QbW Qmy Ql2 QPs QxW QeE.
Import QZy.
Import Qjc.
Import Qbb Qb5 Qa9 QdD QdR QKh Qg6 Qfd Qe0.
Import QBo Qui QazF.
Theorem YiMZ {F}(s t:state 64 F)owner hp tab stop row name key:
mapped s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord owner) ->Yo s hp ->
sourceBase<=w2n owner ->w2n owner+72<=w2n tab ->w2n stop<=w2n hp<=w2n Yy ->
record_offset row+8<=72 ->YMH row ->YzJ s owner tab stop row ->
Ya s(strlit name)key ->evaluate(YdR(record_offset row)name,s)=(None,t) ->
globals t=globals s /\exists item,Yaj t owner(record_offset row)(Yv item) /\
Yv item=tab /\Yas item=record_key_size row /\YaM t hp item.
Proof.
intros M Ts H Base Gap Lim Off Compat Stored Key Run.
destruct(ProofBatch0049.Qui.Ybpx s t owner hp tab stop row name key M Ts H ltac:(unfold sourceBase in Base;lia)Gap Lim Off Stored Key Run)as(G & SlotT & _).
destruct Stored as(Slot & Span & Empty).
destruct(YaNF s tab stop row ltac:(lia)Compat Empty)as(item & Addr & Size & Str & Before).
destruct(YkP s t _ name owner tab key(proj1 M)Ts Slot Key Run)as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(R:Ybb en stop item).
{ change(Yay(Yl s)stop item)in Before;rewrite <-Entry in Before;destruct Before as(B & W & Wide & C);split;[exact B|split;[exact W|split;[exact Wide|now apply YJM]]]. }
assert(Root:Yd5 en(Yv item)).
{ rewrite Addr;change(Yd5(Yl en)tab);rewrite Entry;destruct Empty as(ks & ns & ord & half & _ & _ & Root & _);exact Root. }
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
rewrite <-Addr in T.
destruct(YaGV en fin stop item _ rv R Root Me T V Body)as(_ & Row).
split;[exact G|exists item;split;[now rewrite Addr|split;[exact Addr|split;[exact Size|]]]].
apply(YpT t stop hp item(proj1 Lim));exact(YhL fin t stop item Exit Row).
Qed.
End QcXC.

Module Qdpn.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qfd Qaz.
Import Qhi Qg6.
Import QKh QrT QeR QjX QdD.
Import Qac QdV QaO QcXC QcDl QdR Qa9 Qb5 QaT QazF.
Theorem YiM0 {F}(start sys mid mark after:state 64 F)target lower bs:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->
sourceBase<=w2n bs ->YrC sys bs ->YaG(w2n(YE bs)+64)(globals sys) ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdR 8 "addr",mark)=(None,after) ->
exists tx,FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx) /\YfC after tx(YE bs) /\YbS after bs tx.
Proof.
intros M B At U S Time Base Init(h & Ph & Floor)New E Key Mark.
destruct(YtK start sys mid lower M B At U S Time New)as(tx & Ptr & Ts & Gbs & Dmid & _ & Older).
change(Yo sys h)in Ph;unfold Yo in Ph;rewrite Ptr in Ph;injection Ph as <-.
pose proof(proj1(proj2 Init))as LowKey.
destruct(YMe start sys mid M B At New)as(owner & hp & _ & Step & To & Hp & Al & Lim & Rows).
rewrite Ts in To;injection To as <-.
assert(MarkM:mapped mark)by(change(mapped(Yl mark));rewrite E;exact(YP _ _ _ _ New(path_mapped _ _ _ _ M At))).
assert(Tm:FLOOKUP(globals mark)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl mark))(strlit "ts")=Some(ValWord tx));rewrite E;exact Ts).
assert(Hm:Yo mark hp)by(change(Yo(Yl mark)hp);rewrite E;exact Hp).
change(records_in_order(Yl mid)tx(Yaa tx(n2w 72))hp tx_rows)in Rows;rewrite <-E in Rows.
destruct Rows as(src & stop & Start & Stored & Bound & More).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(YiMZ mark after tx hp src stop row "addr" target MarkM Tm Hm ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(8+8<=72);lia) (Qb5.tx_row_compatible row In)Stored Key Mark)as(Gl & item & Slot & Addr & Width & R).
assert(Ha:Yo after hp)by(unfold Yo;rewrite Gl;exact Hm).
assert(Ta:FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx))by(now rewrite Gl).
destruct(YdwQ start sys mid mark after target M B At New E Key Mark)as(o & top & src2 & end2 & _ & _ & Before & Span & _ & T2 & H2 & _ & _ & Later).
rewrite Ta in T2;injection T2 as <-;unfold Yo in H2;rewrite Ha in H2;injection H2 as <-.
set(codeRow:=Build_record_table 40 52 56 8).
assert(Member:List.In codeRow(List.tl tx_rows))by(unfold codeRow;cbn[tx_rows List.tl List.In];tauto).
destruct(Later codeRow Member ltac:(cbv[codeRow record_offset];lia))as(ct & ce & Code & Gap & End).
assert(One:records_in_order after tx ct ce[codeRow])by(exists ct,ce;repeat first[exact Code|split|apply N.le_refl]).
destruct(YctW after tx ct ce hp[codeRow]codeRow ltac:(lia)End(Qb5.tx_row_compatible _(or_intror Member)) (or_introl eq_refl)One)as(c & Sc & Rc & Wc & Lc).
assert(Ib:YrC mid bs)by(apply(Yant sys mid bs Init Dmid);intros a Lo Fit;apply Older;[unfold sourceBase in Base;lia|lia]).
change(YrC(Yl mid)bs)in Ib;rewrite <-E in Ib.
destruct(Yf1B start sys mid mark after target tx M B At New E Key Mark Ts ltac:(unfold sourceBase in Base;lia))as(_ & D & _ & Keep).
assert(Ia:YrC after bs)by(apply(Yant mark after bs Ib D);intros a Lo Fit;apply Keep;[unfold sourceBase in Base;lia|lia]).
exists tx;split;[exact Ta|split].
- exists hp,c;split;[exact Ha|split;[exact Sc|split;[exact Rc|split;[exact Wc|lia]]]].
- split;[exists hp,item;exact(conj Ha(conj Slot(conj R Width)))|apply(YdwN after bs hp);[pose proof(proj1 Init);lia|lia|exact Ha|exact Ia]].
Qed.
End Qdpn.

Module Qdpo.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qfd Qaz.
Import Qhi Qg6.
Import QKh QrT QeR QjX QdD.
Import Qac QdV QaO QcXC QcDl QdR Qa9 Qb5 QaT QazF.
Import Qdk QfL Qar Qaq Qdpn QcXB QbX QNJ QahR Qa4 Qap.
Theorem Yk4w {F}(start sys mid mark after second t:state 64 F)target lower bs pl rows n bo arr tx log builder:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->
sourceBase<=w2n bs ->YrC sys bs ->YaG(w2n(YE bs)+64)(globals sys) ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->Yl mark=Yl mid ->
Ya mark(strlit "addr")target ->evaluate(YdR 8 "addr",mark)=(None,after) ->
Yl second=Yl after ->YaV second bs pl rows n bo arr tx log builder ->
96<=w2n target ->w2n target+24<=w2n bs ->Ya second(strlit "addr")target ->evaluate(YdR 8 "addr",second)=(None,t) ->
YaV t bs pl rows n bo arr tx log builder /\YfC t tx(YE bs) /\YbS t bs tx.
Proof.
intros M Base At U S Time Low Init Floor New E Key Mark Frame G L Fit Addr Run.
destruct(YiM0 start sys mid mark after target lower bs M Base At U S Time Low Init Floor New E Key Mark)as(o & To & _ & Acc & _).
destruct(YdwQ start sys mid mark after target M Base At New E Key Mark)as(owner & hp & src & edge & Ma & _ & Before & Span & Limit & Ts & H & Slot & Live & Later).
pose proof G as(h & _ & _ & Hg & Al & _ & Bg & Tg & _ & Tx & _).
change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord tx))in Tx;rewrite Frame in Tx;change(FLOOKUP(globals after)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in Ts,To;injection Ts as <-;injection To as <-.
change(Yo(Yl second)h)in Hg;rewrite Frame in Hg;change(Yo after h)in Hg;unfold Yo in Hg;rewrite H in Hg;injection Hg as <-.
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Frame;exact Ma).
assert(Ts2:FLOOKUP(globals second)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yl second))(strlit "ts")=Some(ValWord tx));rewrite Frame;exact Tx).
assert(Hs:Yo second hp)by(change(Yo(Yl second)hp);rewrite Frame;exact H).
destruct(Y0B after second tx Frame Acc)as(h & item & Ptr & Si & Row & Width);unfold Yo in Ptr;rewrite Hs in Ptr;injection Ptr as <-.
assert(Src:Yaj second tx 8 src)by(change(Yaj(Yl second)tx 8 src);rewrite Frame;exact Slot).
assert(Ai:Yv item=src)by(pose proof(proj2 Si)as X;pose proof(proj2 Src)as Y;congruence).
destruct(YgtA second t tx hp item 8 "addr" target Ms Hs Al Limit Ts2 Si Row ltac:(rewrite Ai,Width;lia)Addr Run)as(stop & out & P & _ & Grow & Aout & Wout & R).
destruct(Ybus second t bs pl rows n bo arr tx log builder target Ms G L ltac:(lia)Addr Run)as(Gt & Keep).
assert(Sout:Yaj t tx 8(Yv out)).
{ rewrite Aout;destruct Si as(D & V);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|unfold Yj in *;rewrite(Keep tx 72 _(or_intror(conj eq_refl eq_refl)));[exact V|unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
set(codeRow:=Build_record_table 40 52 56 8).
assert(In:List.In codeRow(List.tl tx_rows))by(unfold codeRow;cbn[tx_rows List.tl List.In];tauto).
destruct(Later codeRow In ltac:(cbv[codeRow record_offset];lia))as(ct & ce & Code & Gap & End).
assert(Cs:YzJ second tx ct ce codeRow)by(change(YzJ(Yl second)tx ct ce codeRow);rewrite Frame;exact Code).
assert(Ls:YGA second edge src 20 24)by(change(YGA(Yl second)edge src 20 24);rewrite Frame;exact Live).
pose proof(YcWr second t tx hp src edge ct ce 20 24 codeRow "addr" target Ms Ts2 Hs ltac:(unfold sourceBase in Low;lia)Before Gap ltac:(lia)ltac:(cbv[codeRow record_offset];lia)Src Ls ltac:(unfold YkQ;lia)Span Cs Addr Run)as Ct.
assert(One:records_in_order t tx ct ce[codeRow])by(exists ct,ce;repeat first[exact Ct|split|apply N.le_refl]).
destruct(YctW t tx ct ce stop[codeRow]codeRow ltac:(lia)ltac:(lia) (Qb5.tx_row_compatible _(or_intror In)) (or_introl eq_refl)One)as(c & Sc & Rc & Wc & Lc).
destruct(Yf1T start sys mid mark after second t target lower tx hp M Base At New E Key Mark Frame Addr Run Ts2 Hs U S Time)as(H0 & Old).
destruct Floor as(h & Ph & Bound);unfold Yo in H0;rewrite Ph in H0;injection H0 as ->.
destruct(Old ltac:(unfold sourceBase in Low;lia))as(_ & Dom & _ & Mem).
assert(It:YrC t bs)by(apply(Yant sys t bs Init Dom);intros a Lo BoundA;apply Mem;[unfold sourceBase in Low;lia|lia]).
assert(Co:w2n(YE bs)+59<=w2n(Yv c))by lia.
split;[exact Gt|split;[exists stop,c;exact(conj P(conj Sc(conj Rc(conj Wc Co))))|split]].
- exists stop,out;exact(conj P(conj Sout(conj R(eq_trans Wout Width)))).
- apply(YdwN t bs stop);[pose proof(proj1 Init);lia|lia|exact P|exact It].
Qed.
End Qdpo.

Module Qdpp.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp QdD.
Import QcDU.
Import Qdpo QeR QrT.
Theorem YkRx input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YEJ sys bs pl rows n bo arr ->YrC sys bs ->YaG(w2n(YE bs)+64)(globals sys) ->
exists st last rv target tx log builder,Ya sys(strlit "target")target /\memory st target=memory sys target /\reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st /\
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) /\lower<=clock last /\
Ya st(strlit "addr")target /\w2n(YE bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\YaV st bs pl rows n bo arr tx log builder /\YfC st tx(YE bs) /\YbS st bs tx /\exists result,Yl result=Yl last /\YayU sys result fin target ret.
Proof.
intros D start At U P Cut Run Base Bs Init Initial Floor;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yb9r input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Run Base Bs Init)
as(mid & mark & after & target & tx & log & builder & Fresh & Target & Frame & Addr & Mark & Group & _ & KeyEnd & Low & High & AfterAt & result & value & Tail & Cont).
destruct(ProofBatch0049.Qui.YbcQ start sys mid mark after target M(Yad _ _ _ D)At Fresh Frame Addr Mark)
as(owner & hp & src & frontier & Ma & OwnerLo & Span & Span' & Hi & Ts & H & Src & Live & Later).
set(wr:=Build_record_table 16 20 24 32).
destruct(Later wr ltac:(unfold wr;cbn[tx_rows List.tl List.In];tauto)ltac:(reflexivity || (vm_compute;discriminate)))
as(tab & stop & (Field & Fit & ks & ns & ord & half & Lay & Head & Empty & _) & _).
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(YcW mark after None _ _ Mark)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold Ya;rewrite Names;exact Addr. }
destruct(YbPu _ _ after result owner tab target value AfterAt(proj1 Ma)Ts Field Empty AddrA Tail)
as(second & st & last & rv & SecondAddr & Entry & Second & St & Read & Final).
assert(Ms:mapped second)by(change(mapped(Yl second));rewrite Entry;exact Ma).
assert(Gs:YaV second bs pl rows n bo arr tx log builder)
by(change(YaV(Yl second)bs pl rows n bo arr tx log builder);rewrite Entry;exact Group).
destruct(Ybus second st bs pl rows n bo arr tx log builder target Ms Gs Low ltac:(lia)SecondAddr Second)as(Post & Keep).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(YcW second st None _ _ Second)as(pc & l & sh & v & m & Ent & Ev & Eq & Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaN _ _ _ _ St)as End;rewrite Run,Read in End;cbn[snd]in End.
assert(Enough:lower<=clock last)by lia.
pose proof Gs as(h & old & fresh & Hp & Al & FitHeap & TxGap & _ & _ & Tx & _).
assert(KeepWord:memory st target=memory sys target)by(exact(YhfG start sys mid mark after second st target lower tx h M(Yad _ _ _ D)At Fresh Frame Addr Mark Entry SecondAddr Second Tx Hp U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)ltac:(lia)ltac:(lia)ltac:(lia))).
assert(Fsite:reached QG.entry_call start Qc1.fresh_tx_call sys)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(Yk4w start sys mid mark after second st target lower bs pl rows n bo arr tx log builder M(Yad _ _ _ D)Fsite U P ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)Base Initial Floor Fresh Frame Addr Mark Entry Gs Low High SecondAddr Second)as(_ & Cache & Indexes).
exists st,last,rv,target,tx,log,builder;split;[exact Target|split;[exact KeepWord|]];exact(conj St(conj Read(conj Enough(conj AddrS(conj KeyEnd(conj Low(conj High(conj Post(conj Cache(conj Indexes(ex_intro _ result(conj Final Cont)))))))))))).
Qed.
End Qdpp.

Module QcE9.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import QcDV Qbb0 QC0 Qb4.
Import Qb9v QchR Qdpp.
Theorem YkQm input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YEJ sys bs pl rows n bo arr ->
YrC sys bs ->YaG(w2n(YE bs)+64)(globals sys) ->w2n YF<=w2n bs ->w2n bs+80<=w2n(YE bs) ->
exists lookup codefin cv target tx log builder,Ya sys(strlit "target")target /\memory codefin target=memory sys target /\reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_code)lookup /\
evaluate(Yh guestFn_get_code,lookup)=(Some(panSem.Return cv),codefin) /\Ya lookup(strlit "addr")target /\
w2n(YE bs)+64<=w2n tx /\96<=w2n target /\w2n target+24<=w2n bs /\Ya5a lookup bs pl rows n bo arr tx log builder /\YbTu sys codefin fin ret.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor BlockOrder.
destruct(YkRx input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor)
as(st & last & rv & target & tx & log & builder & Target & Word & Site & Read & Enough & Addr & KeyEnd & Low & High & G & Cache & Ix & result & Final & lookup & codefin & cv & CodeAt & Code & Key & Done & Memory).
assert(End:lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))))by(rewrite Run;exact Cut).
pose proof(Yi9g input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P(conj G(conj Cache Ix))Floor Addr Low ltac:(lia)Read End)as After.
destruct(YbIl last result bs pl rows n bo arr tx log builder Final After)as(Gr & Cr & Ir).
pose proof Gr as(hp & old & fresh & Ptr & Al & Hi & Fit & TFit & B & _).
destruct(Memory hp Ptr Hi)as(next & Hn & Span & Ts & Dom & Byte & Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Aln:aligned 3 next)by(exact(YWr start lookup next M(Yad _ _ _ D) (Yn _ _ _ _ _ _ At CodeAt)Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B,<-Bs;exact(proj2(Yam _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ lookup(proj1(path_mapped _ _ _ _ M At))eq_refl CodeAt)). }
assert(Gl:YaV lookup bs pl rows n bo arr tx log builder).
{ apply(Yab5 result lookup bs pl rows n bo arr tx log builder hp next);try assumption;intros a _ Bound;exact(Keep a Bound). }
destruct(YmH input ctxt s0 k sys _ lookup D At CodeAt)as(owner & Bval & Buf).
rewrite Bn,B in Bval;injection Bval as <-.
assert(Back:memory codefin target=memory sys target).
{ rewrite(YbBP lookup codefin bs pl rows n bo arr tx log builder cv target(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ At CodeAt))Gl Buf BlockOrder KeyEnd Code ltac:(lia)ltac:(lia)),(Keep target ltac:(lia));change(memory(Yl result)target=memory sys target);rewrite Final;change(memory last target=memory sys target).
rewrite(Yd8l input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder target rv D At Site U P G Floor Addr Low ltac:(lia)Read End Target);exact Word. }
exists lookup,codefin,cv,target,tx,log,builder;split;[exact Target|split;[exact Back|]];split;[exact CodeAt|split;[exact Code|split;[exact Key|split;[exact KeyEnd|split;[exact Low|split;[exact High|]]]]]].
pose proof(YdMY result lookup bs pl rows n bo arr tx log builder hp next Gr Ptr Hn(proj1 Span)Cr Ir Dom Byte(fun a _=>Keep a))as Both.
exact(conj(conj Gl Both)Done).
Qed.
End QcE9.

Module QcXD.
Import QaA QCt Qbo.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp QdD.
Import Q6o Q6c QgJ Qxw.
Import Q6T QuF QRY QMu QQg QRl QA0 Qb4 Qdy Qdb.
Import Qa6.
Import Qbq6 QalC QaWI Qdm Qir.
Import QcE8 QcE9 Qb9v QchR QrT QeR QaG QbA QcK.
Definition YlSd {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
(Yak s bs pl rows n bo arr tx log builder msg fence first /\ YfC s tx(YE bs) /\YbS s bs tx) /\
(w2n bs<=w2n(Y8(memory s)msg 152) /\w2n bs<=w2n(Y8(memory s)msg 160)).
Theorem YkR6 input ctxt s0 k sys fin lower bs pl rows n bo arr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YEJ sys bs pl rows n bo arr ->YrC sys bs ->YaG(w2n(YE bs)+64)(globals sys) ->
w2n YF<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->
exists wrapper last msg tx log builder target,Ya sys(strlit "target")target /\memory wrapper target=memory sys target /\Yj wrapper msg 24=Word target /\reached(Yh guestFn_process_unchecked_system_transaction)sys Yg0 wrapper /\
evaluate(Yg0,wrapper)=(Some(panSem.Return ret),last) /\Yl fin=Yl last /\clock fin=clock last /\
Ya wrapper(strlit "m")msg /\(Yah bs tx /\w2n YF<=w2n bs) /\YaV wrapper bs pl rows n bo arr tx log builder /\exists fence first,YcR wrapper bs pl rows n bo arr tx log builder msg fence first /\YlSd wrapper bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo.
destruct(YkQm input ctxt s0 k sys fin lower bs pl rows n bo arr ret D At U P Cut Run Base Bs Init Initial HeapFloor Floor Lo)
as(lookup & codefin & cv & target & tx & log & builder & Target & Word & CodeAt & Code & Key & End & Low & High & Group & ready & extlast & Ready & Frame & Ext & Exit & Time).
destruct(YmH input ctxt s0 k sys _ lookup D At CodeAt)as(owner & B & Buf).
pose proof(proj1 Group)as(h & old & fresh & _ & _ & _ & _ & _ & BG & _);rewrite BG in B;injection B as <-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(Ykeq lookup codefin bs pl rows n bo arr tx log builder cv(path_mapped _ _ _ _ Ms CodeAt)Group Buf Lo End Code)as Fin.
destruct(YbIl codefin ready bs pl rows n bo arr tx log builder Frame Fin)as(Gr & Cr & Ir).
destruct(YafW YFr YkT Yg0 ready extlast ret returning_system_constructor_path Ext)
as(wrapper & last & Route & Wrap & Frames & Times).
pose proof(Yd3 _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W;pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof Gr as(hp & o & f & Ptr & Al & Hi & _).
destruct(Y05 sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg & Name & LowMsg & (next & Hn & Span) & Keep).
pose proof(YaeF start wrapper next M(Yad _ _ _ D) (Yn _ _ _ _ _ _ At W)Hn)as Aln.
pose proof(YaN _ _ _ _ W)as T;rewrite Run,Wrap in T;cbn[snd]in T.
pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(Yada input ctxt s0 k wrapper msg lower D(Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name)
as(first & ak & stop & P1 & P2 & BaseF & BeforeF & GapF & Cold & Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as <-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YGQ _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YGQ _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- clear -From;induction From;[reflexivity|];rewrite <-IHFrom;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
}

destruct(YasZ _ _ _ _(Yh guestFn_process_unchecked_system_transaction)start sys wrapper system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 M)At W)as(par & Self & Path).
pose proof(YaED sys par(proj1 Ms)Self)as <-.
assert(Twarg:Ya wrapper(strlit "target")target)by(unfold Ya;rewrite(Yre _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (proj1 Ms)Path);exact Target).
pose proof(Ybad start wrapper msg target lower M(Yad _ _ _ D) (Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name Twarg)as To.
pose proof Gr as(h0 & o0 & f0 & Ptr0 & _ & _ & BsFit & TxFit & _);unfold Yo in Ptr,Ptr0;rewrite Ptr in Ptr0;injection Ptr0 as <-.
exists wrapper,last,msg,tx,log,builder,target;split;[exact Target|split;[rewrite(Keep target ltac:(lia));change(memory(Yl ready)target=memory sys target);rewrite Frame;exact Word|split;[exact To|]]];split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
split;[exact(conj(conj Lo End)Floor)|].
split;[exact(Y3n ready wrapper bs pl rows n bo arr tx log builder hp next Gr Fr)|].
exists hp,first;destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
pose proof(YaHT ready wrapper bs pl rows n bo arr tx log builder msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
split;[exact Active|split;[split;[exact(Y84 wrapper bs pl rows n bo arr tx log builder msg hp first Active)|]|]].
- apply(YdMY ready wrapper bs pl rows n bo arr tx log builder hp next Gr Ptr Hn ltac:(lia)Cr Ir Dom Byte);intros a _ Fit;exact(Keep a Fit).
- pose proof(proj2 P1)as FirstSlot;pose proof(proj2 P2)as OtherSlot.
unfold Y8,Yj in *;rewrite FirstSlot,OtherSlot;cbn;lia.
Qed.
End QcXD.

Module Qajc.
Import Qbn Q9b QaA Qaq.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QgJ.
Import QcP.

Import Q9o Qcd Qjc QaDK.
Import QaKz Qamo QasJ QXN Qip QaC2 Qsz.
Import QKs QbF8 QaNj Qvd QbM.
Import QaHV Qew.
Import QbtR.
Import QiW Qei Qcg QdF QaW QfO QmM.
Import Qa1P Qarn QcT QfT QeE Qmy QcG Qlf Qd8 Qc8.
Import Qa9 Qbwk.
Import Q9m Qsi Qab Qaw QMu Qbt QtI Qf0 Qnc Qr1 Qbl.
Import QjN.
Import QalP Ql8.
Import Qa9s QEM QcE Qi9 QaQ.
Import Qbo QbW.
Import QaGv QaoM QaCC Qap QaGt Qa2 QaE.
Import Ql2 Qbc Qa6.
Import QfY QcZ Qhz Q7j Qbs Qbq Q68 Qbf QaG QaF Qfe QcXD Qah Qy7 QfU QchF Qce QbL.
Import Qvc QhU QdK QaS Qhp QbP Qae ProtectedGlobal Qbv.
Definition Yiz4:=Yp4 YK9(strlit "acct_new").
Lemma YfST:arena_check Yiz4(Yh guestFn_acct_empty)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Y3g {F} low:@Y5i(YaG low)F(Yh guestFn_acct_empty).
Proof.
refine(Yp8 _(Ytr low)_ _ _ YfST).
exact(@YCI(YaG low)(Ytr low)F YK9(strlit "acct_new")(YazF low)).
Qed.
Lemma Y3f {F}:@Y5i YEs F(Yh guestFn_acct_empty).
Proof.
refine(Yp8 _ Y6U _ _ _ YfST).
exact(@YCI YEs Y6U F YK9(strlit "acct_new")YaMd).
Qed.
End Qajc.

Module Qafw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QV7 Qbv Qd1 Qag Qab QQ QG Qaf QJ Qao Qaa.
Open Scope N_scope.

Import QMe QhN Qbe Qcv QN QT QaW Qbr QaV Qc5 Qbg Qam.
Local Opaque evaluate Yi guestAst.

Import Q7V.
Theorem YaMU {F}(x z:state 64 F)f args b ls rt r(P:state 64 F->Prop)lower phrase leaf n:
let call:=set_locals ls(dec_clock x)in
mapped call ->
(forall s t,mapped s ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t) ->
(forall q u r z,phrase q=true ->reached b call q u ->evaluate(q,u)=(r,z) ->YaU r ->lower<=clock z ->P u ->P z) ->
(forall q g xs u child ll sh o t,leaf g=true ->reached b call q u ->YJ q g xs ->
QJ.entry_call u g xs child ll sh ->let sub:=set_locals ll(dec_clock u)in
evaluate(child,sub)=(o,t) ->Yaf o ->lower<=clock t ->P sub ->P t) ->
leaf f=false ->phrase_tree_check phrase leaf(S n)f=true ->
QJ.entry_call x f args b ls rt ->evaluate(b,call)=(r,z) ->Yaf r ->lower<=clock z ->P call ->P z.
Proof.
intros call Mu Same Atom Terminal Base Pass(vs & Args & Look & Tick)Eval Flow Cut Live.
rewrite(proj1 Mu:code x=Yi)in Look.
cbn[phrase_tree_check]in Pass;rewrite Base in Pass.
destruct(arithmetic_reader 8 f)eqn:Read in Pass.
{ destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);exact(Same call z Mu(YbP 8 f Read _ _ _ _ Look call z r(proj1 Mu)Eval)D B Live). }
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn in Pass;[|discriminate Pass].
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as Eq _ _;subst p|discriminate Look].
assert(Plan:YdX b call P b).
{ refine(YZN b call P _(phrase_tree_check phrase leaf n)b Mu Same _ _ Pass).
- intros a Good s o t V Old Run Out;apply orb_true_iff in Good as[Test|Good].
{ pose proof(YaN _ _ _ _ V)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(Atom a s o t Test V Run Out ltac:(lia)Old). }
pose proof(path_mapped b call _ _ Mu V)as Ms.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Same s t Ms(Ydf no_reads YgZ a Good s t o(proj1 Ms)Run)D B Old).
- intros a name argv Good H s body loc sh0 o t V Old En Run Out.
set(entry:=set_locals loc(dec_clock s))in *;pose proof(YbQ b call a s name argv body loc sh0 V H En)as Vis;fold entry in Vis.
pose proof(YaN _ _ _ _ Vis)as Time;rewrite Eval,Run in Time;cbn[snd]in Time.
exact(YaGc b call P lower phrase leaf Mu Same Atom Terminal n _ _ _ _ _ _ _ _ _ Good V H En Run Out ltac:(lia)
(Same s entry(path_mapped b call _ _ Mu V)eq_refl eq_refl eq_refl Old)). }
apply(Plan call r z(reached_root _ _)Live Eval);destruct r;exact Flow || contradiction.
Qed.
End Qafw.

Module QQP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFo QaV Qaw Qag6 Qajz QacV Qj6 QtS Qpp Qat QJ QQ Qd1 QaR QhK QfG Qaq Qm9 Qes Qfn Qae Qad Qbx Qa9 QZ QU QbU Qab Qaj QN QT QN5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qqv Q7V Qbe Qag Qac QMe Qao QaW Qbg Qc5 Qa2 Qah ProtectedGlobal Qajc Qvc QaN Qd7 Qadw Qam.
Import Qcp Qbr QfT QwC.
Definition YRs(p:prog 64):bool:=
match p with DecCall k One f[Var Local addr] (panLang.Return(Var Local x)) =>
bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&
bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a")
| _=>false end.

Lemma Y2B q:YRs q=true ->q=after_block_read.
Proof.
unfold YRs;repeat match goal with
| |- context[match ?v with _=>_ end]=>destruct v;try discriminate end.
intro H;repeat rewrite Bool.andb_true_iff in H;decompose[and]H;
repeat match goal with H0:bool_decide(_ = _)=true |- _=>apply bool_decide_spec in H0;subst end;reflexivity.
Qed.
Definition account_leaf f:=existsb(fun k=>bool_decide(f=k))(map strlit
["sk_make";"acct_empty"]).
Definition YuB q:=YRs q ||Yepr q.
Definition Yaix q g:=account_leaf g=true \/(g=strlit "htab_set" /\exists tab,q=YkU tab).
Example account_calls_checked:forallb(phrase_tree_check YuB account_leaf 6)
(map strlit["ext_code_of";"get_pre_state_account";"is_account_alive";"warm_address"])=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YaL3 f:Yyh f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
phrase_tree_check YuB account_leaf 6 f=true.
Proof.
intros Pass NC NB;pose proof account_calls_checked as Pos;rewrite List.forallb_forall in Pos;apply Pos.
unfold Yyh in Pass;apply existsb_exists in Pass as(g & In & E);apply bool_decide_spec in E;subst g.
cbn[map List.In]in In|-*;repeat destruct In as[<-|In];intuition congruence.
Qed.
Example empty_account_keys:forallb(fun key=>call_global_check key(preserves_key key 5)(Yh guestFn_acct_empty))dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YfTb {F}(x z:state 64 F)args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
mapped x ->QJ.entry_call x(strlit "acct_empty")args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA s msg in
scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
scan z /\forall a,YiS pl bo a ->memory z a=memory call a.
Proof.
intros M Enter call Eval Flow scan(Gr & Ix)Region Pl Bo.
destruct(YcG x z(strlit "acct_empty")args body ls rt r(proj1 M)ltac:(vm_compute;reflexivity)Enter Eval Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
pose proof(proj1 Gr)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & Fit & End & _).
destruct(Y3g(w2n h)call z _ M(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Eval I)as(top & Top & Grow).
destruct(Y3f call z _ M(ex_intro _ h(conj Ptr Al))Eval I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(YXs call z h v M Ptr Max Eval)as Keep.
destruct(evaluate_invariants _ _ _ _ Eval)as(D & _ & B & _);split.
- refine(Yad5 call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns h top 48 ltac:(lia)ltac:(lia)ltac:(lia)
M Gr Ix Region Ptr Top Align Grow _ D B(fun a Bound _=>Keep a ltac:(lia))).
intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(YbD k _(Ybw k 5) (Yh guestFn_acct_empty) (Keys k K)call z _(proj1 M)Eval).
- intros a[L|[_ Bound]];apply Keep;[|lia].
destruct L as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt h);lia);lia.
Qed.

Import Qafw.
Theorem YfQr {F}(x z:state 64 F)lower site f args body ls rt r bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns:
mapped x ->Yyh f=true ->f<>strlit "memcpy" ->f<>strlit "compute_jumpdests" ->
YJ site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
let scan:=fun s=>registered_scan_tables s bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns /\YbA s msg in
scan call ->owns fence(w2n first-w2n fence) ->w2n pl+64<=w2n msg ->w2n bo+72<=w2n msg ->
(forall u o t,reached body call after_block_read u ->evaluate(after_block_read,u)=(o,t) ->
YaU o ->lower<=clock t ->scan u ->scan t /\forall a,YiS pl bo a ->memory t a=memory u a) ->
(forall q g xs u p loc sh o t,Yaix q g ->g<>strlit "acct_empty" ->
reached body call q u ->YJ q g xs ->QJ.entry_call u g xs p loc sh ->
let sub:=set_locals loc(dec_clock u)in evaluate(p,sub)=(o,t) ->Yaf o ->lower<=clock t ->scan sub ->
scan t /\forall a,YiS pl bo a ->memory t a=memory sub a) ->
scan z /\forall a,YiS pl bo a ->memory z a=memory call a.
Proof.
intros M W NC NB Here Enter call Eval Flow Cut scan Init Region Pl Bo Witness Calls.
set(P:=fun s=>scan s /\forall a,YiS pl bo a ->memory s a=memory call a).
assert(Non:account_leaf f=false).
{ unfold Yyh in W;apply existsb_exists in W as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
cbn[map List.In]in In;repeat destruct In as[<-|In];try contradiction;reflexivity. }
refine(YaMU x z f args body ls rt r P lower YuB account_leaf 5 M _ _ _ Non
(YaL3 f W NC NB)Enter Eval Flow Cut(conj Init(fun a _=>eq_refl))).
- intros u t Mu E D B(Gr & Words).
split;[exact(Yyt u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu(f_equal fst E)(f_equal snd E)D B Region Gr)|].
intros a A;rewrite(f_equal fst E:memory t=memory u);exact(Words a A).
- intros a u o t A At Run Out Time(Gr & Words);apply orb_true_iff in A as[A|A].
+ apply Y2B in A;subst a.
destruct(Witness u o t At Run Out Time Gr)as(Next & Keep).
split;[exact Next|intros w Bound;exact(eq_trans(Keep w Bound)(Words w Bound))].
+ destruct(YacD a A)as[tab ->].
destruct(YTh tab u t o(proj1(path_mapped _ _ _ _(M:mapped call)At))Run Out)as(b & ll & rs & v & fin & En & SetRun & ->).
pose proof(path_mapped _ _ _ _(M:mapped call)At)as Mu.
assert(Gsub:scan(set_locals ll(dec_clock u))).
{ exact(Yyt u(set_locals ll(dec_clock u))_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Mu eq_refl eq_refl eq_refl eq_refl Region Gr). }
destruct(Calls(YkU tab)(strlit "htab_set")(Ynp tab)u b ll rs _ fin
(or_intror(conj eq_refl(ex_intro _ tab eq_refl)))ltac:(discriminate)At(conj eq_refl eq_refl)En SetRun I Time Gsub)as(Next & Keep).
split;[|intros w Bound;exact(eq_trans(Keep w Bound)(Words w Bound))].
exact(Yyt fin(set_locals(locals u)fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(YP _ _ _ _ SetRun Mu)eq_refl eq_refl eq_refl eq_refl Region Next).
- intros q g xs u p loc sh o t Good At H En sub Run Out Time(Gr & Words).
assert(Next:scan t /\forall a,YiS pl bo a ->memory t a=memory sub a).
{ destruct(decide(g=strlit "acct_empty"))as[->|Other].
- exact(YfTb u t xs p loc sh o _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ owns
(path_mapped _ _ _ _(M:mapped call)At)En Run Out Gr Region Pl Bo).
- exact(Calls q g xs u p loc sh o t(or_introl Good)Other At H En Run Out Time Gr). }
split;[exact(proj1 Next)|intros a A;exact(eq_trans(proj2 Next a A)(Words a A))].
Qed.
End QQP.

Module QY4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q9P Qcp Q7V QMe Qd1 Qbv Qbe Qcv Qag Qac Qaa QJ Qao QaW Qbr QaV QhN QQ QG Qaf Qab Qbo Qad QcU QaR QbM QU QN QT Qat Qae QQP Qajc Qvc QFo Qd7 Qam Qa2 Qah ProtectedGlobal QtS Qc5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Abbreviation deploy:=(Yh guestFn_account_deployable).
Definition Y5j f:=bool_decide(f=strlit "htab_set") || bool_decide(f=strlit "ws_storage_root_of") || bool_decide(f=strlit "acct_empty").
Example deployable_body_checked:YeM Yk6(phrase_tree_check YRs Y5j 7)deploy=true.
Proof. vm_compute;reflexivity. Qed.

Section Registration.
Context {F:Type}(entry:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation registered s:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Hypotheses(Room:w2n msg+176<=w2n packet)(Owned:owns packet bytes)(Before:forall a,watch a ->w2n a+8<=w2n packet).

Definition YeWH(root:prog 64):=forall site f args x body ls rt r z,
f=strlit "htab_set" ->
reached root entry site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
lower<=clock z ->registered call ->registered z /\forall a,watch a ->memory z a=memory call a.

Definition Yahe(root:prog 64):=YeWH root /\
(forall body x z v,(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->
reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->
lower<=clock z ->registered x ->registered z /\forall a,watch a ->memory z a=memory x a).



Definition YiqD:=YeWH deploy.
Definition YenM:=Yahe deploy.
Theorem Yc3Y(root:prog 64)
(Checked:YeM Yk6(phrase_tree_check YRs Y5j 7)root=true)
(Q:state 64 F->Prop)t rv:
(forall s z h top,registered s ->table_heap_frame s z h top ->
(memory z=memory s \/(reached root entry(Yh guestFn_acct_empty)s /\
exists v,evaluate(Yh guestFn_acct_empty,s)=(Some(panSem.Return v),z))) ->Q s ->Q z) ->
(forall site f args x body ls rt r z,f=strlit "htab_set" ->
reached root entry site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
lower<=clock z ->registered call ->Q call ->Q z) ->
(forall body x z v,(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->
reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->
lower<=clock z ->registered x ->Q x ->Q z) ->
mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->
lower<=clock t ->Yahe root ->registered entry ->Q entry ->
Q t /\registered t /\forall a,watch a ->memory t a=memory entry a.
Proof.
intros FrameQ SetterQ WitnessQ M Run Time(Updates & Witness)Init InitialQ.
set(P:=fun s:state 64 F=>Q s /\registered s /\forall a,watch a ->memory s a=memory entry a).
assert(Same:forall s z,mapped s ->Yx z=Yx s ->memaddrs z=memaddrs s ->be z=be s ->P s ->P z).
{ intros s z Ms Eq Dom Byte(Observe & (Gr & Cat) & W).
pose proof(f_equal fst Eq:memory z=memory s)as Mem;pose proof(f_equal snd Eq:globals z=globals s)as Gl.
pose proof Gr as(h & old & fresh & warm & Ptr & Align & High & _).
assert(Fr:table_heap_frame s z h h).
{ constructor;[exact Ptr|unfold Yo;now rewrite Gl|exact Align|exact(conj(N.le_refl _)High)|now rewrite Gl|now rewrite Gl|exact Dom|exact Byte|intros a Bound;now rewrite Mem]. }
split;[exact(FrameQ s z h h(conj Gr Cat)Fr(or_introl Mem)Observe)|].
split;[refine(YgJ s z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h h Ms(conj Gr Cat)Owned Room Fr _ _);now rewrite Gl|
intros a A;rewrite Mem;exact(W a A)]. }
assert(Leaves:forall site f args x body ls rt r z,Y5j f=true ->reached root entry site x ->YJ site f args ->
QJ.entry_call x f args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->P call ->P z).
{ intros site f args x body ls rt r z Leaf At Here Enter call Ev Flow Cut(Observe & Reg & W).
unfold Y5j in Leaf;apply orb_true_iff in Leaf as[Other|Empty].
- apply orb_true_iff in Other as[Setter|Storage];apply bool_decide_spec in Setter ||apply bool_decide_spec in Storage.
+ destruct(Updates site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg)as(R & K).
split;[exact(SetterQ site f args x body ls rt r z Setter At Here Enter Ev Flow Cut Reg Observe)|].
split;[exact R|intros a Seen;exact(eq_trans(K a Seen)(W a Seen))].
+ subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "ws_storage_root_of")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbQ root entry site x _ args body ls rt At Here Enter)as Root.
assert(Fn:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Witness _ call z v(or_intror eq_refl)Root Ev Cut Reg)as(R & K).
split;[exact(WitnessQ _ call z v(or_intror eq_refl)Root Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))).
- apply bool_decide_spec in Empty;subst f;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "acct_empty")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
assert(Fn:FLOOKUP Yi(strlit "acct_empty")=Some([],(Yh guestFn_acct_empty,One)))by(vm_compute;reflexivity).
pose proof(YbQ root entry site x _ args body ls rt At Here Enter)as Inside.
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
pose proof(proj1 Reg)as(h & old & fresh & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
destruct(Y3g(w2n h)call z _ Mx(ex_intro _ h(conj Ptr(conj(N.le_refl _)Max)))Ev I)as(top & Top & Grow).
destruct(Y3f call z _ Mx(ex_intro _ h(conj Ptr Al))Ev I)as(h1 & Hp & Align).
rewrite Top in Hp;injection Hp as <-.
pose proof(YXs call z h v Mx Ptr Max Ev)as Keep.
assert(Names:forall k,List.In k dispatch_names ->FLOOKUP(globals z)k=FLOOKUP(globals call)k).
{ intros k K;pose proof empty_account_keys as Keys;rewrite List.forallb_forall in Keys.
exact(YbD k _(Ybw k 5) (Yh guestFn_acct_empty) (Keys k K)call z _(proj1 Mx)Ev). }
destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
assert(Frame:table_heap_frame call z h top).
{ constructor;[exact Ptr|exact Top|exact Align|exact Grow|apply Names;cbn;tauto|apply Names;cbn;tauto|exact D|exact B|intros a Low;apply Keep;lia]. }
split;[exact(FrameQ call z h top Reg Frame(or_intror(conj Inside(ex_intro _ v Ev)))Observe)|].
split;[refine(YgJ call z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Mx Reg Owned Room Frame _ _);apply Names;cbn;tauto|].
intros a Seen;rewrite <-(W a Seen);apply Keep;pose proof(Before a Seen);pose proof(Fits packet bytes Owned);lia. }
assert(Atom:forall q x r z,YRs q=true ->reached root entry q x ->evaluate(q,x)=(r,z) ->
YaU r ->lower<=clock z ->P x ->P z).
{ intros q x r z Match At Ev Flow Cut(Observe & Reg & W);apply Y2B in Match;subst q.
destruct(Y4L x z r(YN _ _(proj1 M)_ _ At)Ev Flow)as[v ->].
destruct(Witness _ x z v(or_introl eq_refl)At Ev Cut Reg)as(R & K).
split;[exact(WitnessQ _ x z v(or_introl eq_refl)At Ev Cut Reg Observe)|].
exact(conj R(fun a Seen=>eq_trans(K a Seen)(W a Seen))). }
assert(Plan:YdX root entry P root).
{ apply(YZN root entry P Yk6(phrase_tree_check YRs Y5j 7)root M Same).
- intros p Pure s o z At Live Ev Flow;destruct(evaluate_invariants _ _ _ _ Ev)as(D & _ & B & _).
pose proof(path_mapped _ _ _ _ M At)as Ms.
exact(Same s z Ms(Ydf no_reads YgZ p Pure s z o(proj1 Ms)Ev)D B Live).
- intros site f args Good Here x body ls rt r z At Live Enter Ev Flow.
pose proof(YbQ root entry site x f args body ls rt At Here Enter)as Inside.
pose proof(YaN _ _ _ _ Inside)as Clock;rewrite Run,Ev in Clock;cbn[snd]in Clock.
exact(YaGc root entry P lower YRs Y5j M Same Atom Leaves 7 _ _ _ _ _ _ _ _ _ Good At Here Enter Ev Flow ltac:(lia)
(Same x(set_locals ls(dec_clock x)) (path_mapped _ _ _ _ M At)eq_refl eq_refl eq_refl Live)).
- exact Checked. }
exact(Plan entry _ t(reached_root _ _)(conj InitialQ(conj Init(fun _ _=>eq_refl)))Run I).
Qed.
Theorem Yabl(root:prog 64)
(Checked:YeM Yk6(phrase_tree_check YRs Y5j 7)root=true)
(Q:state 64 F->Prop)t rv:
(forall s z h top,registered s ->table_heap_frame s z h top ->Q s ->Q z) ->
(forall site f args x body ls rt r z,f=strlit "htab_set" ->
reached root entry site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->
let call:=set_locals ls(dec_clock x)in evaluate(body,call)=(r,z) ->Yaf r ->
lower<=clock z ->registered call ->Q call ->Q z) ->
(forall body x z v,(body=after_block_read \/body=Yh guestFn_ws_storage_root_of) ->
reached root entry body x ->evaluate(body,x)=(Some(panSem.Return v),z) ->
lower<=clock z ->registered x ->Q x ->Q z) ->
mapped entry ->evaluate(root,entry)=(Some(panSem.Return rv),t) ->
lower<=clock t ->Yahe root ->registered entry ->Q entry ->
Q t /\registered t /\forall a,watch a ->memory t a=memory entry a.
Proof.
intros Frame;apply(Yc3Y root Checked Q t rv).
intros s z h top Reg Heap _;exact(Frame s z h top Reg Heap).
Qed.




End Registration.
End QY4.

Module Q6f.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakz Qfv Qar Qa4 Qaq QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_set).

Import QYu QUb QaG.
Import Q8e QbT QxM.
Theorem Ya6s {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->Ya s(strlit "t")(Yv dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
(forall x,Yct key(Yas dst)x ->exists b n,Ymx owns rows b n /\YA b n x) ->
w2n key+Yas dst<=dimword 64 ->(forall q,List.In q rows ->Yv dst<>Yv q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
YcF s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->
Yay s hp dst ->YcS s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->Ytz segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=Yvu segments hp top in
Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
YcF t top directory more records zones /\YoA hp segments records zones more records zones /\
Yay t top(Ydt dst arrays) /\YcS t top owns(Ydt dst arrays::rows) /\
(forall r,List.In r(Ydt dst arrays::rows) ->Ytz more records zones r) /\
(forall b len a,Yea s hp directory segments records zones b len ->YA b len a ->memory t a=memory s a) /\
(forall b len a,Ymx owns rows b len ->YA b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Query Width ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=Yea s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:YcS s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready & Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered & AwayRecords & Lists).
exact(YA7 s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(YmL s hp directory segments records zones Dir b len Piece)]. }
assert(Q:forall x,Yct key(Yas dst)x ->exists b n,Ymx protected rows b n /\YA b n x).
{ intros x X;destruct(Query x X)as(b & n & [O|Peer] & W);exists b,n;split;[left;left;exact O|exact W|right;exact Peer|exact W]. }
destruct(YcUu s t hp protected dst rows key value rv Strong WithDirectory ND Fit Q Width(proj1 Dir)Align Limit Ms T K V Run)as(top & arrays & Ptr & A & Span & Origin & NewStrong & Final & Keep).
set(more:=Yvu segments hp top).
assert(Shape:more=segments \/(more=YoK segments hp top /\w2n hp+24<=w2n top)).
{ unfold more,Yvu;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(YoN s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)
Shape).
+ exact(Yao _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+ intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+ split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> & _)];[exact R|left;exact R].
+ split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+ intros r[<-|In].
* exact(YXd s t hp top directory segments records zones dst(Ydt dst arrays)Dir
(Sep dst(or_introl eq_refl))NewStrong eq_refl Origin).
* intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p & size & Range & L & H) & Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> & _)];[exact Range|left;exact Range]|auto]|exact Outside].
+ split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
* exact(Keep b len a(or_introl(or_introl O))Cell).
* exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Q6f.

Module Q6V.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import QOr QdL.
Import Qk2.
Import QqU.
Theorem Ya2T {F}(s t:state 64 F)hp top dir parts records zones more rs zs msg:
YcF s hp dir parts records zones ->YoA hp parts records zones more rs zs ->
w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->YzQ s hp parts records zones msg ->
(forall a,YA msg 176 a ->memory t a=memory s a) ->
(forall warm,List.Forall2(YaP s msg)message_access_rows warm ->(forall r,List.In r warm ->Ybb s hp r) ->forall r,List.In r warm ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) ->
YzQ t top more rs zs msg.
Proof.
intros Dir Step Grow Dom Byte(Msg & warm & Bind & Items)Fields Keep.
assert(Below:forall b len,Ycr parts records zones b len ->w2n b+len<=w2n hp).
{ intros b len((q & cap & Known & Lower & Upper) & _);pose proof(proj1(proj2(proj2(proj2 Dir)))q cap Known);lia. }
assert(Protect:forall b len,Ycr parts records zones b len ->Ycr more rs zs b len).
{ intros b len R;exact(YVE hp _ _ _ _ _ _ _ _ R(Below b len R)Step). }
split;[apply Protect;exact Msg|exists warm;split].
- apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(Below _ _ Msg);pose proof(w2n_lt hp);lia));[|exact(conj Dom Fields)|exact Bind].
intros row[<-|[<-|[]]];vm_compute;discriminate.
- intros r I;destruct(Items r I)as((Base & W & Wide & Live) & Sep);split.
+ split;[exact Base|split;[exact W|split;[exact Wide|]]].
exact(Ylh s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte(Keep warm Bind(fun q J=>proj1(Items q J))r I)).
+ intros b len Seg;apply Protect;exact(Sep b len Seg).
Qed.
End Q6V.

Module QTq.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import QbT QWm Qes Q6V QqU.
Import Qalu QhX.
Theorem YeZb(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->YaLk s spec dst ->Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Yct key(record_key_size spec)x ->exists b len,owns b len /\YA b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
(exists hp row,Yo t hp /\Yv row=dst /\Yay t hp row) /\
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Tin Supported D Fits Q Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:YxM s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(YYu s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply Yc48;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YcJB s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns BsO TxO FenceO M(proj1 Init)Cat Tin Supported D Fits Q Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
destruct Init as[(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Extra & IndexGap)].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(Yg8 s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:YcS s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YS in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybg s tx _ _ spec Tx Tin)as(pre & item & post & FreshEq & ((_ & Slot) & Size & _)).
set(front:=old++pre);set(peers:=front++post).
assert(ListEq:old++fresh=front++item::post)by(unfold front;rewrite FreshEq,<-app_assoc;reflexivity).
assert(Item:List.In item fresh)by(rewrite FreshEq;apply in_elt).
assert(Rdy:Yay s hp item).
{ destruct Supported as[Offset|AtTarget].
- exact(Strong item(in_or_app _ _ _(or_intror Item))(or_intror(ex_intro _(record_offset spec)(conj Offset Slot)))).
- apply AtTarget;[exact H|congruence|exact(proj1(proj1 Group item(in_or_app _ _ _(or_intror Item))))]. }
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yv item<>Yv q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yv front)(map Yv post)(Yv item)Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
assert(Query:forall x,Yct key(Yas item)x ->exists b len,Ymx extended peers b len /\YA b len x).
{ rewrite Size;intros x W;destruct(Q x W)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R))C). }
assert(Fit:w2n key+Yas item<=dimword 64)by congruence.
destruct(Ya6s s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
(Yz2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=Yvu parts hp top)in *.
set(new:=Ydt item arrays)in *.
set(freshNew:=pre++new::post).
assert(NewList:old++freshNew=front++new::post)by(unfold front,freshNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(old++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(Yz2 t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:Yay t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
split.
{ exists top,new;split;[exact P|split;[change(Yv item=dst);congruence|exact New]]. }
split;[split;[exact FinalRuntime|]|exact Protected].
exists top,more,records,zones,old,freshNew,index;split;[exact P|split;[exact FinalDir|split]].
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(YSN t tx _ pre item post arrays);rewrite <-FreshEq.
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- now left.
- right;exists i;split;[exact Off|]. unfold Yj in *;rewrite <-SlotAfter;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YA5 s t ret M Run(Yae false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes[Prefix|[TxPart|(r & I & R)]]Part.
** exact(IndexApart b len p bytes(or_introl Prefix)Part).
** exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YS in *;tauto.
++ split;[exact IndexBuf|split;[exact(YXd s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,Ycr parts records zones b len ->Ycr more records zones b len).
{ intros b len((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
assert(MovePacket:Ycr parts records zones packet(w2n stop-w2n packet) ->
Ycr more records zones packet(w2n stop-w2n packet)).
{ intros((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet & Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Ya2T s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YA in *;lia].
Qed.

Theorem YkER(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->YaLk s spec dst ->Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Yct key(record_key_size spec)x ->exists b len,owns b len /\YA b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M Init In Supported Slot Fit Query T K V Run.
exact(proj2(YeZb track s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover M Init In Supported Slot Fit Query T K V Run)).
Qed.

Theorem Yc49(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Yct key(record_key_size spec)x ->exists b len,owns b len /\YA b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof. intros regular base Cover Map Init In Offset;apply(YkER track s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns Cover Map Init In(or_introl Offset)). Qed.

Theorem YgRi {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret(owns:word 64->N->Prop):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Yct key(record_key_size spec)x ->exists b len,owns b len /\YA b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof. apply(Yc49 true). Qed.


Theorem YgRj {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret:
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In spec tx_rows ->List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word dst ->
w2n key+record_key_size spec<=dimword 64 ->
(forall x,Yct key(record_key_size spec)x ->exists b len,regular b len /\YA b len x) ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros regular owns M Init Tin Supported Slot Fit Q D K V Run.
refine(proj1(YgRi s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop spec dst key value ret owns(fun _ _ H=>H)M Init Tin Supported Slot Fit _ D K V Run)).
intros a W;destruct(Q a W)as(b & len & R & C);exists b,len;exact(conj(or_introl(or_introl R))C).
Qed.
End QTq.

Module QaIo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QmF Qbf Qmy Qfv Qbb QuG Qy2 Qbn.
Theorem YcgF {F}(s t:state 64 F)bs tx msg fence first owns spec dst key value ret:
YZ s bs tx msg fence first owns ->List.In spec(block_rows++[YaC]) ->
Yj s bs(record_offset spec)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
forall h ws,List.Forall2(YaP s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybb s h r) ->
forall r,List.In r ws ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a.
Proof.
intros(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)Member Slot M T K V Run h ws Binding Live r InR b len a Seg Cell.
destruct(Ybg s bs _ _ spec Block Member)as(pre & target & post & Old & ((_ & Dptr) & _)).
rewrite Slot in Dptr;injection Dptr as Addr;subst dst.
set(tail:=post++fresh++warm).
assert(Eq:(old++fresh)++warm=pre++target::tail)by(unfold tail;rewrite Old;repeat rewrite <-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
assert(Inside:forall q,List.In q warm ->List.In q(pre++tail)).
{ intros q I;unfold tail;repeat rewrite in_app_iff;tauto. }
assert(Placed:forall q,List.In q warm ->List.In q(pre++target::tail)).
{ intros q I;exact(proj2(middle_members pre tail target q)(or_intror(Inside q I))). }
assert(Same:ws=warm)by(exact(Yg8 s h hp msg _ _ _ Binding Warm Live(fun q I=>proj1(proj1 Gr q(Placed q I))))).
subst ws;pose proof(Placed r InR)as R;assert(U:List.In target(pre++target::tail))by apply in_elt.
assert(Ne:Yv target<>Yv r).
{ intro E;rewrite map_app in ND;cbn[map]in ND;apply(List.NoDup_remove_2(map Yv pre)(map Yv tail)(Yv target)ND);rewrite <-map_app,E;apply in_map;exact(Inside r InR). }
destruct(proj1(proj1 Gr r R))as(Base & Width & Wide & Contents).
destruct(Ycu s hp _ _ _ _ Contents Base Wide b len Seg)as(L & Size & Hi).
exact(YjU s t hp target key value ret(proj1(proj1 Gr target U))Ptr Max M T K V Run b len a L Size Hi
(proj1(YeZ _ _)(proj2 Gr target r U R Ne)b len Seg)Cell).
Qed.
End QaIo.

Module QapZ.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Import QYu QhA QjO QgC QVJ QeU Qc4 QjS QbM Qcb QCf.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import Q6U QuG QaR QaG QaA QAh QYP QbW Qcb QbC QFv Qjj QmF Qd2 Qem.
Import QAH QON Q6f.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qes Q6V QqU QaIo.
Import Qalu QhX.
Theorem YeYP(track:bool) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->mapped s ->
registered_by_mode track s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In br(block_rows++[YaC]) ->Yj s bs(record_offset br)=Word dst ->
Yaqg s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_by_mode track t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M Init Bin D Operand Dst Key Value Run.
pose proof(proj1 Init)as Runtime.
assert(Cat:YxM s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)).
{ destruct track.
- exact(proj2(YYu s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)).
- apply Yc48;exact(proj2 Init). }
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(Ydko s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns BsO TxO FenceO M Runtime Cat Bin D Operand Dst Key Value Run)as(FinalRuntime & Protected).
pose proof(YcgF s t bs tx msg fence first owns br dst key value ret Runtime Bin D M Dst Key Value Run)as WarmRead.
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Init as[(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds)
(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Extra & IndexGap)].
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(Yg8 s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len).
assert(WithIndex:YcS s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes[O|Ix]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YS in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[O|Part];[exact(Bounds b len O)|].
destruct IndexReady as(L & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ybg s bs _ _ br Block Bin)as(pre & item & post & OldEq & ((_ & Dptr) & Dsize & _)).
rewrite D in Dptr;injection Dptr as Di.
set(peers:=pre++(post++fresh)).
assert(ListEq:old++fresh=pre++item::(post++fresh))by(rewrite OldEq,<-app_assoc;reflexivity).
assert(Item:List.In item old)by(rewrite OldEq;apply in_elt).
pose proof(Strong item(in_or_app _ _ _(or_introl Item))(or_introl Item))as Rdy.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yv item<>Yv q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yv pre)(map Yv(post++fresh))(Yv item)Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members pre(post++fresh)item r))as Incl.
assert(FreshPeer:forall r,List.In r fresh ->List.In r peers /\Ybb s hp r).
{ intros r InR;split;[unfold peers;repeat rewrite in_app_iff;tauto|exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror InR))))]. }
destruct(YbC1 s hp tx br extended key owns peers item fresh Operand Dsize(fun b len H=>or_introl H)Tx FreshPeer)as(Fit & Query).
destruct(Ya6s s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value Query Fit Ne ExtBounds Dir Al Limit Rdy
(Yz2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=Yvu parts hp top)in *.
set(new:=Ydt item arrays)in *.
set(oldNew:=pre++new::post).
assert(NewList:oldNew++fresh=pre++new::(post++fresh))by(unfold oldNew;rewrite <-app_assoc;reflexivity).
assert(InclNew:forall r,List.In r(oldNew++fresh) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
pose proof(Yz2 t top extended _ _ InclNew GrNew)as WideGroup.
assert(W:forall b len a,regular b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl(or_introl(Reg b len O)))Cell)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Bframe:Yne s t bs 80).
{ split;[exact Dom|intros a C;apply(W bs 80 a);[left;left;auto|exact C]]. }
assert(Tframe:Yne s t tx 72).
{ split;[exact Dom|intros a C;apply(W tx 72 a);[right;auto|exact C]]. }
assert(Ix:Yay t top index).
{ destruct IndexReady as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror Seg))Cell). }
exists top,more,records,zones,oldNew,fresh,index;split;[exact P|split;[exact FinalDir|split]].
- apply(YSN t bs _ pre item post arrays);rewrite <-OldEq.
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR];[exact New|].
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Which as[OldR|(i & Off & Slot)].
- destruct(classic(r=new))as[->|Different];[|left;unfold oldNew in OldR;rewrite OldEq;apply in_app_or in OldR as[L|[E|R]];[apply in_or_app;auto|congruence|apply in_or_app;right;now right]].
exfalso;exact(Ne new PeerR eq_refl).
- right;exists i;split;[exact Off|]. unfold Yj in *;rewrite <-Slot;symmetry;apply(proj2 Tframe);unfold YA;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct(Strong r OldPeer Orig)as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg C;exact(Keep b len a(or_intror(ex_intro _ r(conj PeerR Seg)))C).
-- split;[intros r I;exact(SepNew r(InclNew r I))|].
split;[rewrite(YA5 s t ret M Run(Yae false)ltac:(cbn;tauto));exact IndexName|].
split;[exact IndexWidth|split;[exact IndexOrder|split;[exact Ix|split]]].
++ intros b len p bytes[Prefix|[TxPart|(r & I & R)]]Part.
** exact(IndexApart b len p bytes(or_introl Prefix)Part).
** exact(IndexApart b len p bytes(or_intror(or_introl TxPart))Part).
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror Part)R);unfold YS in *;tauto.
++ split;[exact IndexBuf|split;[exact(YXd s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** destruct Regions as(B & T & C & K & S0).
assert(Ext:forall b len,Ycr parts records zones b len ->Ycr more records zones b len).
{ intros b len((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** split;[|exact IndexGap].
assert(MovePacket:Ycr parts records zones packet(w2n stop-w2n packet) ->
Ycr more records zones packet(w2n stop-w2n packet)).
{ intros((p & size & Cover & L & R) & Sep);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Sep]. }
destruct track;[destruct Extra as(Packet & Heat);split;[now apply MovePacket|]|now apply MovePacket].
apply(Ya2T s t hp top directory parts records zones more records zones msg Dir Growth(proj1 Span)Dom Byte Heat);[|exact(WarmRead hp)].
intros a C;apply(Protected fence(w2n first-w2n fence)a);[exact FenceO|unfold YA in *;lia].
Qed.

Theorem YeYO {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret(owns:word 64->N->Prop):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->mapped s ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In br(block_rows++[YaC]) ->Yj s bs(record_offset br)=Word dst ->
Yaqg s tx br owns key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof. apply(YeYP true). Qed.


Theorem Ycyt {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br tr dst src key value ret:
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->
registered_scan_tables s bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns ->
List.In br(block_rows++[YaC]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->
Yj s bs(record_offset br)=Word dst ->Yj s tx(record_offset tr)=Word src ->
YhJ s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell directory floor packet(w2n stop-w2n packet)msg fence first owns.
Proof.
intros regular owns M Init Bin Tin Sz D S Row T K V Run.
refine(proj1(YeYO s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop br dst key value ret owns(fun _ _ H=>H)M Init Bin D _ T K V Run)).
right;exists tr,src;auto.
Qed.
End QapZ.

Module QafO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QY4 QcU QaR QTq QapZ QON Qdp QaA QbC Qas Qab QQ QfT QcT QtD Qa9 QaO Qbb QaT QJ Qaf Qaa Qao QZ QU QN QT Qad Qaq QaI Qag Qd7 Qam QtS Qc5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
Local Abbreviation setter:=(Yh guestFn_htab_set).

Import Qama QwC Qh3 Qch Qax Qt4.
Definition YfZL q:=match q with
|Call _ f _ |DecCall _ _ f _ _=>YJk f &&negb(read_mark q)
|_=>false end.
Example deploy_reads_only:forallb(YaE YfZL YcNY)(functions guestAst)=true /\
excludes_site YfZL YcNY deploy=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition YTd(p:prog 64):=p=deploy \/p=Yh guestFn_get_account \/p=Yh guestFn_get_pre_state_account.
Lemma Y5f {F}(root:prog 64)(en u:state 64 F)key actual:YTd root ->
code en=Yi ->Ya en(strlit "addr")key ->reached root en setter u ->Ya u(strlit "key")actual ->actual=key.
Proof.
intros Source C Addr At Local;destruct setter_incoming_checked as(Decl & Parents).
destruct(Ygb YF5(fun _=>false)YJk Decl Parents root en u setter C ltac:(destruct Source as[->|[->| ->]];reflexivity)ltac:(destruct Source as[->|[->| ->]];reflexivity)At eq_refl)
as(site & x & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaT _ _(proj1 deploy_reads_only)root en site x C ltac:(destruct Source as[->|[->| ->]];first[exact(proj2 deploy_reads_only)|vm_compute;reflexivity])Visit)as Allowed.
assert(Mark:read_mark site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
lazymatch goal with |- ?test=true=>change(negb test=false)in Allowed;now apply Bool.negb_false_iff in Allowed end. }
pose proof(YbwV root en key C ltac:(destruct Source as[->|[->| ->]];first[exact deploy_read_path|vm_compute;reflexivity])Addr site x Visit Mark)as Word.
unfold read_mark in Mark;apply orb_true_iff in Mark as[Mark|Mark].
all:unfold YaCo in Mark;destruct site;try discriminate Mark;
repeat match type of Mark with context[match ?o with _=>_ end]=>destruct o;try discriminate Mark end;
apply andb_true_iff in Mark as(_ & Args);apply YaPn in Args;
cbn[YJ]in Here;destruct Here as[-> Eq];rewrite <-Eq,Args in Enter.
all:match type of Enter with context[Ynp ?f]=>destruct(YA0 x f _ _ _(YN _ _ C _ _ Visit)Enter)
as(_ & holder & dst & k & (_ & _ & _ & _ & Key & _) & Arg)end;
cbn[YT0]in Arg;unfold Ya in *;rewrite Key in Local;rewrite Arg in Word;injection Local as <-;now injection Word.
Qed.

Theorem YaJJ {F}(root:prog 64)(s u:state 64 F):YTd root ->
code s=Yi ->reached root s setter u ->
exists field holder tab key,(field=QfT.Ysz \/field=block_reads) /\
YDl u field holder tab key.
Proof.
intros Source C At;destruct setter_incoming_checked as(Decl & Parents).
destruct(Ygb YF5(fun _=>false)YJk Decl Parents root s u setter
C ltac:(destruct Source as[->|[->| ->]];reflexivity)ltac:(destruct Source as[->|[->| ->]];reflexivity)At eq_refl)as(site & caller & Visit & _ & [Bad|(fn & args & ls & rt & Name & Here & Enter & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst fn.
pose proof(YaT _ _(proj1 deploy_set_sites_checked)root s site caller C ltac:(destruct Source as[->|[->| ->]];first[exact(proj2 deploy_set_sites_checked)|vm_compute;reflexivity])Visit)as Good.
assert(Mat:YbdP args=true).
{ destruct site;cbn[YJ]in Here;try contradiction;
destruct Here as[-> ->];change(negb(YbdP args)=false)in Good;now apply Bool.negb_false_iff in Good. }
unfold YbdP in Mat;apply Bool.orb_true_iff in Mat as[Tx|Blk].
all:match goal with H:Y8b ?f ?xs=true |- _ =>
rewrite(YaPn f xs H)in Enter;
destruct(YA0 caller f setter ls rt(YN _ _ C _ _ Visit)Enter)
as(_ & h & tab & key & Fields & _);exists f,h,tab,key;auto end.
Qed.
Definition Ya3J {F}(en:state 64 F)bs tx msg fence first owns :=
exists key(extra:word 64->N->Prop),Ya en(strlit "addr")key /\
YZ en bs tx msg fence first(fun b len=>owns b len \/extra b len) /\
Yb5 20(fun b len=>owns b len \/extra b len)key.

Theorem Y5g {F}(root:prog 64)(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:
YTd root ->mapped en ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
(exists key,Ya en(strlit "addr")key /\Yb5 20 owns key) ->
YeWH en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch root.
Proof.
intros Source M Sub Watched(arg & Addr & Operand)site f args x body ls rt r z -> At Here Enter call Ev Flow Cut Reg.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbQ root en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(setter,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YaJJ root en call Source(proj1 M)Inside)as(field & holder & dst & key & Kind & Fields).
pose proof(proj1 Reg)as(h & os & fs & warm & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
assert(Effects:Ybr z bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) /\
forall b len a,owns b len ->YA b len a ->memory z a=memory call a).
{ destruct Kind as[->| ->];cbn[YDl YT0]in Fields;destruct Fields as(G & _ & Slot & Dst & Key & Val).
- rewrite Ts in G;injection G as <-;pose proof(Y5f root en call arg key Source(proj1 M)Addr Inside Key)as ->;destruct Operand as(Fit & Words).
exact(Yc49 false call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
(Build_record_table 8 20 24 32)dst arg(n2w 1)v owns Sub Mx Reg ltac:(left;reflexivity)ltac:(left;reflexivity)Slot Fit Words Dst Key Val Ev).
- rewrite Bs in G;injection G as <-;pose proof(Y5f root en call arg key Source(proj1 M)Addr Inside Key)as ->.
exact(YeYP false call z bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop
YaC dst arg(n2w 1)v owns Sub Mx Reg ltac:(apply in_or_app;right;left;reflexivity)Slot
(or_introl Operand)Dst Key Val Ev). }
destruct Effects as(Final & Keep);split;[exact Final|].
intros a W;destruct(Watched a W)as(b & len & O & C);exact(Keep b len a O C).
Qed.
Theorem YcN0 {F}(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns watch:
mapped en ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(forall a,watch a ->exists b len,owns b len /\YA b len a) ->
(exists key,Ya en(strlit "addr")key /\Yb5 20 owns key) ->
YiqD en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet(w2n stop-w2n packet)owns watch.
Proof. apply(Y5g deploy);left;reflexivity. Qed.
End QafO.

Module QamX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QmF Qbf Qmy Qfv Qbb QuG Qy2 Qbn.

Import QON QrE QcD Qac0.
Import pan_commonProps.
Import QbCU QRV Qcb QlC.
Theorem YfK5 {F}(s t:state 64 F)bs tx msg fence first owns bound
(in_block:bool)row dst key value ret:
YZ s bs tx msg fence first owns ->
List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
(if in_block then True else row<>YvT) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YNS s tx bound ->Yj t tx 16=Yj s tx 16 ->
YNS t tx bound.
Proof.
intros R Member Diff Slot M T K V Run Seed Field.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(YVK s t tx bound Seed D B Field);intros item Cell Ready.
exact(YbW9 s t bs tx msg fence first owns in_block row dst key value ret
YvT 1%nat item bound R Member eq_refl Diff Slot Cell
(YaO s bound item Ready)M T K V Run).
Qed.

Theorem YhVs {F}(s t:state 64 F)bs tx msg fence first owns bound:
YZ s bs tx msg fence first owns ->
owns(n2w 88)(w2n bs+80-88) ->w2n tx+72<=w2n bound ->YNS s tx bound ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->
YNS t tx bound.
Proof.
intros(h & os & fs & ws & Hp & _ & _ & Bt & Tf & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _)Own TxEnd Seed D B Keep.
apply(YVK s t tx bound Seed D B).
- unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt bound);lia);lia.
- intros r Cell Ready b len a Seg[Lo Hi].
assert(Member:List.In YvT tx_rows)by(unfold YvT,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Field) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Gr q Iq)as(Rq & Apart).
assert(Same:q=r).
{ apply(Ya6 s h bound q r Rq(YaO s bound r Ready)).
change(Yj s tx 16=Word(Yv q))in Field;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Separation.
destruct(Yc1 s bound r b len Ready Seg)as(L & H).
unfold YS in Separation;change(w2n(n2w 88:word 64))with 88 in Separation.
pose proof(proj1 Ready);apply Keep;unfold sourceBase in *;lia.
Qed.

Lemma YNH {F}(s:state 64 F)bs tx msg fence first owns bound hp:
YZ s bs tx msg fence first owns ->Yo s hp ->
YNS s tx bound ->YNS s tx hp.
Proof.
intros(h & os & fs & ws & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _)Ptr(r & Slot & Ready).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(In:List.In YvT tx_rows)by(unfold YvT,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx _ fs _ Tx In)as(pre & q & post & Eq & (_ & Field) & _).
assert(Member:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
pose proof(proj1(proj1 Gr q Member))as Rq.
change(Yj s tx 16=Word(Yv q))in Field.
pose proof(Ya6 s h bound q r Rq(YaO s bound r Ready)ltac:(congruence))as ->.
exists r;split;[exact Slot|]. destruct Ready as(L & W & S & Min & K & N & O & End & C).
destruct Rq as(_ & _ & _ & _ & _ & _ & _ & Top & _).
exact(conj L(conj W(conj S(conj Min(conj K(conj N(conj O(conj Top C)))))))).
Qed.
End QamX.

Module Qaah.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QasT Qes QUI QXn QaR QQ QG Qaa Qac Qab QN QT Qaf QJ Qm8 QbR Qaz Qzu QC4 Qei QdF Qym QiW Qak Qa6 Qaj.
Open Scope N_scope.
Local Abbreviation body := (Yh guestFn_get_code).
Import QaI Q9b Qas QaA QaG Qbf Qarn QcT QfT QaxT Qmy Qaq Qar QaT Qa9 Qbx QbW Qad QY Qa4 QZ QaO QU QbC QkQ Qbm QbI QaL.
Import lemmas.
Import QmF Qbf Qmy Qfv Qbb QuG Qy2 Qbn.

Import QON QrE QcD Qac0.
Import pan_commonProps.
Import QbCU QRV.
Theorem YbE5 {F}(s t:state 64 F)bs tx msg fence first owns
(in_block:bool)row dst key value ret:
YZ s bs tx msg fence first owns ->
List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
(if in_block then True else record_offset row<>32) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word dst ->
mapped s ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
storage_before s tx fence ->Yj t tx 32=Yj s tx 32 ->
storage_before t tx fence.
Proof.
intros R Member Different Slot M T K V Run(tab & TxName & (Dom & Field) & Root & Below & End)Preserve.
pose proof R as(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybg s tx _ fresh peer Tx InPeer)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(Ne:if in_block then True else row<>peer)by(destruct in_block;[exact I|intros ->;apply Different;reflexivity]).
pose proof(YbW9 s t bs tx msg fence first owns in_block row dst key value ret peer 3%nat q hp
R Member eq_refl Ne Slot Sl(proj1(proj1 Gr q Iq))M T K V Run)as Keep.
change(Yj s tx 32=Word(Yv q))in Sl;rewrite Field in Sl;injection Sl as ->.
exists(Yv q);split;[rewrite(YA5 s t ret M Run)by(cbn;tauto);exact TxName|].
split;[split;[now rewrite(proj1(evaluate_invariants _ _ _ _ Run))|now rewrite Preserve]|].
split;[|auto];unfold Yd5,Yj in *.
rewrite(Keep _ 88 _(or_introl(conj eq_refl eq_refl)));[exact Root|].
unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.

Import QY4 QcU QaR QTq QapZ QON Qdp QaA QbC Qas Qab QQ QfT QcT QtD Qa9 QaO Qbb QaT QJ Qaf Qaa Qao QZ QU QN QT Qad Qaq QaI Qag Qd7 Qam QtS Qc5.
Import panLang.
Import QafO QaV.

Import QamX.
Theorem YcM7 {F}(root:prog 64)(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns bound:
YTd root ->mapped en ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key /\Yb5 20 owns key) ->
forall site args x body ls rt r z,
reached root en site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
Ybr call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
(storage_before call tx fence /\YNS call tx bound) ->storage_before z tx fence /\YNS z tx bound.
Proof.
intros Source M Sub Key site args x body ls rt r z At Here Enter call Ev Flow Cut Reg(Storage & Account).
pose proof(proj1 Reg)as(h & os & fs & ws0 & Ptr & _ & _ & Bl & TxFit & _).
set(seen:=fun a:word64=>a=(tx+n2w 32)%w \/a=(tx+n2w 16)%w).
assert(Watch:forall a,seen a ->exists b len,owns b len /\YA b len a).
{ intros a Which;exists tx,72;split;[apply Sub;left;left;right;auto|].
destruct Which as[->| ->];unfold YA;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
destruct(Y5g root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns
_ Source M Sub Watch Key site _ args x body ls rt r z eq_refl At Here Enter Ev Flow Cut Reg)as(_ & Keep).
assert(Preserve:Yj z tx 32=Yj call tx 32)by(apply Keep;left;reflexivity).
assert(Acct:Yj z tx 16=Yj call tx 16)by(apply Keep;right;reflexivity).
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YcG x z(strlit "htab_set")args body ls rt r(proj1 Mx)ltac:(vm_compute;reflexivity)Enter Ev Flow)as[v ->].
pose proof(YbQ _ en site x _ args body ls rt At Here Enter)as Inside.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
destruct Enter as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(YaJJ root en call Source(proj1 M)Inside)as(field & holder & dst & key & Kind & Fields).
pose proof(proj1 Reg)as(h0 & os0 & fs0 & ws1 & _ & _ & _ & _ & _ & _ & _ & _ & Bs & Ts & _).
destruct Kind as[->| ->];cbn[YDl YT0]in Fields;destruct Fields as(G & _ & Slot & Dst & K & Val).
- rewrite Ts in G;injection G as <-;split;[exact(YbE5 call z bs tx msg fence first owns false
(Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg) (or_introl eq_refl)ltac:(discriminate)Slot Mx Dst K Val Ev Storage Preserve)|].
exact(YfK5 call z bs tx msg fence first owns bound false
(Build_record_table 8 20 24 32)dst key(n2w 1)v(proj1 Reg) (or_introl eq_refl)ltac:(discriminate)Slot Mx Dst K Val Ev Account Acct).
- rewrite Bs in G;injection G as <-;split;[exact(YbE5 call z bs tx msg fence first owns true
YaC dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst K Val Ev Storage Preserve)|].
exact(YfK5 call z bs tx msg fence first owns bound true
YaC dst key(n2w 1)v(proj1 Reg)ltac:(apply in_or_app;right;left;reflexivity)I Slot Mx Dst K Val Ev Account Acct).
Qed.

Theorem YekX {F}(root:prog 64)(en:state 64 F)lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns:
YTd root ->mapped en ->
(forall b len,Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop b len ->owns b len) ->
(exists key,Ya en(strlit "addr")key /\Yb5 20 owns key) ->
forall site args x body ls rt r z,
reached root en site x ->YJ site(strlit "htab_set")args ->
QJ.entry_call x(strlit "htab_set")args body ls rt ->let call:=set_locals ls(dec_clock x)in
evaluate(body,call)=(r,z) ->Yaf r ->lower<=clock z ->
Ybr call bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet) ->
(storage_before call tx fence /\YNS call tx fence) ->storage_before z tx fence /\YNS z tx fence.
Proof. exact(YcM7 root en lower bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns fence). Qed.
End Qaah.

Module QabZ.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qae Qac2.
Theorem Yjk2 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes hp top:
mapped s ->YlH s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n arr+128 ->w2n log+YH<=floor ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
memaddrs t=memaddrs s ->be t=be s ->YwP s t hp log ->
YlH t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Packet & IndexGap)
Ptr Stop Grow TxEnd Before After IdxLo FloorLo Accounts K Dom Byte Write.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(Own:reg log YH)by(left;right;right;right;left;right;split;reflexivity).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(Ycu s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
specialize(Far log YH b len Own Seg);unfold YS in Far;apply Write;lia. }
assert(Ix:Yay t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Yc1 s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(Yegt s t hp top dir parts records zones floor log M Dir Floor FloorLo Stop Grow Dom Byte Accounts Write).
- split.
+ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
+ split.
* apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
* split;[exact(Yki s t hp top reg _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
-- intros r I Case;assert(Pre:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply Write;destruct Off as[<-|[<-|[<-|[<-|[]]]]];rewrite w2n_add,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;pose proof(w2n_lt hp);change(dimword 64)with 18446744073709551616 in *;repeat rewrite N.mod_small by lia;lia. }
destruct(Strong r I Pre)as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes r)_ Live Grow W eq_refl Dom Byte);exact(RowWords r I).
-- split;[exact Sep|split;[now rewrite K|split;[exact Width|split;[exact Start|split;[exact Ix|split;[exact Apart|split;[exact Scratch|split;[exact Safe|split;[exact Floor|split;[lia|split;[exact Regions|]]]]]]]]]]].
exact(conj Packet IndexGap).
Qed.

Theorem YbIM {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top:
mapped s ->Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n arr+128 ->w2n log+YH<=floor ->owns log YH ->
(forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)nm=FLOOKUP(globals s)nm) ->
memaddrs t=memaddrs s ->be t=be s ->YwP s t hp log ->
Ybr t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M(Gr & Cat)Ptr Stop Al Span Before After IxLo FloorLo Own Names Dom Byte Write.
split.
- refine(YU5 s t bs tx msg fence first hp top owns log Gr Ptr Stop Al Span Before After Own _ _ Dom Byte Write);
apply Names;cbn;tauto.
- pose proof Gr as(h & os & fs & ws0 & Ph & _ & _ & _ & Tf & MF & Ff & Fh & _).
pose proof(eq_trans(eq_sym Ph)Ptr)as E;injection E as <-.
refine(Yjk2 s t bs pl rows n bo arr tx log buf ws dir floor packet bytes h top M Cat Ptr Stop(proj1 Span)
ltac:(lia)Before After IxLo FloorLo _ _ Dom Byte Write);apply Names;cbn;tauto.
Qed.

Import QBS QRV QrE QZ.
Theorem YdBY {F}(s t:state 64 F)bs tx msg fence first owns hp log cap:
YZ s bs tx msg fence first owns ->Yo s hp ->
owns log YH ->w2n log+YH<=w2n tx ->
w2n cap<=w2n hp ->storage_before s tx fence ->YNS s tx cap ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->YwP s t hp log ->
storage_before t tx fence /\YNS t tx cap.
Proof.
intros(h & os & fs & ws & H & _ & _ & Bt & Tf & MF & Ff & Fh & _ & _ & _ & Tx & _ & Group & _)Ptr
Own Before Cap Storage Account Name Dom Byte Write.
pose proof(eq_trans(eq_sym H)Ptr)as E;injection E as <-;split.
- apply(YDb s t tx fence Storage Dom Name);intros;apply Write;lia.
- apply(YVK s t tx cap Account Dom Byte).
+ unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia.
+ intros item Field Ready b len a Seg[Lo Hi].
assert(Member:List.In YvT tx_rows)by(unfold YvT,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx _ fs _ Tx Member)as(xs & q & ys & Eq & (_ & Sl) & _).
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1 Group q Iq)as(Rq & Apart).
assert(Same:q=item).
{ apply(Ya6 s h cap q item Rq(YaO s cap item Ready)).
change(Yj s tx 16=Word(Yv q))in Sl;congruence. }
subst q;pose proof(Apart _ _ _ _ Own Seg)as Far.
destruct(Yc1 s cap item b len Ready Seg);apply Write;unfold YS in Far;lia.
Qed.
End QabZ.

Module QDp.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import QcT QY QT QU Qax Qak Qch Qdc QbD Qac Qaf Qao QJ QN Qam.

Open Scope N_scope.

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation jset := (Yh guestFn_jset).

Local Definition journal_set_entry(p:prog 64):bool:=
match p with DecCall k _ f _(Seq(If(Cmp asm.NotLower _ _)_ _)_) =>
bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")
|_=>false end.
Local Definition Yd7P(e:exp 64):bool:=
match e with
| panLang.Load One addr=>
match addr with
| Op asm.Add args=>
match args with
| [a;b]=>match a with
| Var Global g=>match b with
| Const off=>bool_decide(g=strlit "ts")&&bool_decide(off=n2w 16)
| _=>false end
| _=>false end
| _=>false end
| _=>false end
| _=>false end.
Local Definition YeGw key(e:exp 64):bool:=
match e with Var Local k=>bool_decide(k=key)|_=>false end.
Local Definition YeW7(xs:list(exp 64)):bool:=
match xs with[field;key;value]=>
Yd7P field&&YeGw(strlit "addr")key&&YeGw(strlit "a")value
|_=>false end.
Local Definition Yfmu:=[Ya7(strlit "ts")16;Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition Yd6s(p:prog 64):bool:=
match p with panLang.Call _ f xs|DecCall _ _ f xs _=>
bool_decide(f=strlit "jset")&&negb(YeW7 xs)
|_=>false end.
Local Definition Yh6C:=Eval vm_compute in call_closure 5000[](Qdc.callees commit).
Local Definition YeiS f:=existsb(fun k=>bool_decide(k=f))Yh6C.
Local Definition is_jset f:=bool_decide(f=strlit "jset").

Local Example commit_jset_checked:
forallb(YqF journal_set_entry is_jset)(functions guestAst)=true /\
forallb(YaE(YhI journal_set_entry(fun _=>false))(fun _=>true))(functions guestAst)=true /\
excludes_site(YhI journal_set_entry(fun _=>false))(fun _=>true)commit=true /\
journal_set_entry commit=false /\journal_set_entry jset=true /\
forallb(YaE Yd6s YeiS)(functions guestAst)=true /\
excludes_site Yd6s YeiS commit=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example journal_set_decl:
FLOOKUP Yi(strlit "jset")=Some(
[(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)).
Proof. vm_compute;reflexivity. Qed.

Local Opaque Yi.

Local Lemma Yhvi e:Yd7P e=true ->e=Ya7(strlit "ts")16.
Proof.
destruct e as[ | | | | | |sh addr| | | | | | | | | ];try discriminate.
destruct sh;try discriminate.
destruct addr as[ | | | | | | | | |op args| | | | | | ];try discriminate.
destruct op;try discriminate.
destruct args as[|a[|b[|c args]]];try discriminate.
destruct a as[ |kind name| | | | | | | | | | | | | | ];try discriminate.
destruct kind;try discriminate.
destruct b as[off| | | | | | | | | | | | | | | ];try discriminate.
intro Good;cbn[Yd7P]in Good;apply andb_true_iff in Good as[Name Offset].
apply bool_decide_spec in Name,Offset;subst;reflexivity.
Qed.

Local Lemma Ygkw key e:YeGw key e=true ->e=Var Local key.
Proof.
destruct e as[ |kind name| | | | | | | | | | | | | | ];try discriminate.
destruct kind;try discriminate.
intro Good;apply bool_decide_spec in Good;subst;reflexivity.
Qed.

Local Lemma Yhvw xs:YeW7 xs=true ->xs=Yfmu.
Proof.
destruct xs as[|a[|b[|c[|d xs]]]];cbn[YeW7];try discriminate.
intro Check;apply andb_true_iff in Check as[Pair Value];apply andb_true_iff in Pair as[Field Key].
rewrite(Yhvi a Field),(Ygkw _ _ Key),(Ygkw _ _ Value).
reflexivity.
Qed.

Theorem YyG {F}(en s:state 64 F)tx:
code en=Yi ->reached commit en jset s ->
FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->
exists tab key value,memaddrs s(tx+n2w 16)%w /\Yj s tx 16=Word tab /\
Ya s(strlit "t")tab /\Ya s(strlit "key")key /\Ya s(strlit "value")value.
Proof.
intros Code Visit Tx.
destruct commit_jset_checked as(Decl & Parents & Root & Off & Mark & Closed & Safe).
destruct(Ygb journal_set_entry(fun _=>false)is_jset Decl Parents
commit en s jset Code Root Off Visit Mark)
as(site & caller & Path & _ & [No|(f & args & ls & rt & Tag & Called & Entry & Eq)]);[discriminate No|].
apply bool_decide_spec in Tag;subst f.
pose proof(YaT Yd6s YeiS Closed commit en site caller Code Safe Path)as Good.
assert(Exact:args=Yfmu).
{ apply Yhvw;destruct site;cbn[YJ]in Called;try contradiction;
destruct Called as[-> ->];cbn[Yd6s]in Good;
apply Bool.negb_false_iff;exact Good. }
subst args;destruct Entry as(vs & Args & Lookup & Tick).
change(extra.OPT_MMAP(eval caller)[Ya7(strlit "ts")16;Var Local(strlit "addr");Var Local(strlit "a")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(Ya7(strlit "ts")16))as[ptr|]eqn:E;[|discriminate Args].
destruct(Ybai caller(strlit "ts")16 ptr E)as(holder & tab & T & Access & Cell & ->).
rewrite Eq in Tx;change(FLOOKUP(globals caller)(strlit "ts")=Some(ValWord tx))in Tx.
rewrite Tx in T;injection T as <-.
destruct(eval caller(Var Local(strlit "addr")))as[key|]in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "a")))as[value|]in Args;[|discriminate Args].
injection Args as <-.
unfold lookup_code in Lookup;rewrite(YN _ _ Code _ _ Path),journal_set_decl in Lookup.
lazymatch type of Lookup with context[if ?guard then _ else _]=>destruct guard eqn:Shape in Lookup end;
[injection Lookup as <- <-|discriminate Lookup].
apply andb_true_iff in Shape as(_ & Types);apply bool_decide_spec in Types.
inversion Types as[|? a ? ? A Rest1];subst.
inversion Rest1 as[|? b ? ? B Rest2];subst.
inversion Rest2 as[|? c ? ? C Rest3];subst.
destruct(Ye4 key(eq_sym B))as(k & ->).
destruct(Ye4 value(eq_sym C))as(v & ->).
exists tab,k,v;repeat split;try assumption;reflexivity.
Qed.
End QDp.

Module QCT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.

Import panLang.
Import panSem.
Import Ast.
Import QT QU Qax Qbz QaP Qdc Qaf QJ QN.

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation destroy := (Yh guestFn_destroy_account).
Local Abbreviation account := (Yh guestFn_set_account).
Local Abbreviation jset := (Yh guestFn_jset).
Local Definition addr:=strlit "addr".
Local Definition key:=strlit "key".

Local Definition journal_set_entry(p:prog 64):bool:=
match p with DecCall k _ f _(Seq(If(Cmp asm.NotLower _ _)_ _)_) =>
bool_decide(k=strlit "old")&&bool_decide(f=strlit "htab_get")
|_=>false end.

Local Definition outside_names:=Eval vm_compute in call_closure 5000[]
(List.map strlit["acct_is_empty";"destroy_storage";"htab_get";"trap_with";"alloc";"memcpy";"htab_set"]).
Local Definition outside f:=existsb(fun k=>bool_decide(k=f))outside_names.
Local Definition YcG1(e:exp 64):bool:=
match e with Var Local n=>bool_decide(n=addr)|_=>false end.
Local Definition forwarded f args:=
match args with
| [a] => bool_decide(f=strlit "destroy_account")&&YcG1 a
| [a;_] => bool_decide(f=strlit "set_account")&&YcG1 a
| [_;a;_] => bool_decide(f=strlit "jset")&&YcG1 a
| _=>false end.
Local Fixpoint follows_addr(p:prog 64):bool:=
negb(journal_set_entry p)&&
match p with
| Seq a b=>framed addr a&&follows_addr a&&follows_addr b
| If _ a b=>follows_addr a&&follows_addr b
| Dec n _ _ b=>negb(bool_decide(addr=n))&&follows_addr b
| DecCall n _ f _ b=>outside f&&negb(bool_decide(addr=n))&&follows_addr b
| Call None f args|Call(Some(_,None))f args=>outside f||forwarded f args
| Call(Some(_,Some _))_ _|While _ _=>false
| _=>true
end.
Local Definition YeCM :=
match jset with
| DecCall _ _ f _ b=>outside f&&excludes_site journal_set_entry outside b
| _=>false
end.
Local Example commit_key_checked:
forallb(YaE journal_set_entry outside)(functions guestAst)=true /\
follows_addr commit=true /\follows_addr destroy=true /\follows_addr account=true /\
journal_set_entry jset=true /\YeCM=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Example commit_key_declarations:
FLOOKUP Yi(strlit "destroy_account")=Some([(addr,One)],(destroy,One)) /\
FLOOKUP Yi(strlit "set_account")=Some([(addr,One);(strlit "a",One)],(account,One)) /\
FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(key,One);(strlit "value",One)],(jset,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque functions Yi evaluate.
Local Strategy opaque[outside].

Local Lemma YhxB e:YcG1 e=true ->e=Var Local addr.
Proof.
destruct e;try discriminate;destruct v;try discriminate;cbn[YcG1].
intro E;apply bool_decide_spec in E;now subst.
Qed.

Local Lemma YiO7 {F}(s:state 64 F)f args body ls rt w:
code s=Yi ->forwarded f args=true ->
Ya s addr w ->entry_call s f args body ls rt ->
(body=jset /\Ya(set_locals ls(dec_clock s))key w) \/
(follows_addr body=true /\Ya(set_locals ls(dec_clock s))addr w).
Proof.
intros Code Check Ptr(vs & Args & Lookup & Tick).
destruct args as[|a[|b[|c[|d more]]]];cbn[forwarded]in Check;try discriminate Check.
all:apply andb_true_iff in Check as[Name Arg];apply bool_decide_spec in Name;subst f;
apply YhxB in Arg;subst;
unfold Ya in Ptr;
cbn[extra.OPT_MMAP eval]in Args;rewrite Ptr in Args.
- injection Args as <-.
unfold lookup_code in Lookup;rewrite Code,(proj1 commit_key_declarations)in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
right;split;[exact(proj1(proj2(proj2 commit_key_checked)))|].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- destruct(eval s b)as[value|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite Code,(proj1(proj2 commit_key_declarations))in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
right;split;[exact(proj1(proj2(proj2(proj2 commit_key_checked))))|].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- destruct(eval s a)as[tab|]in Args;[|discriminate Args].
destruct(eval s c)as[value|]in Args;[injection Args as <-|discriminate Args].
unfold lookup_code in Lookup;rewrite Code,(proj2(proj2 commit_key_declarations))in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- _|discriminate Lookup].
left;split;[reflexivity|].
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Local Definition YeDA {F} p(s:state 64 F)w:=
(p=jset /\Ya s key w) \/
(follows_addr p=true /\Ya s addr w) \/excludes_site journal_set_entry outside p=true.

Local Lemma YhxK {F} p(s:state 64 F)q u w:
code s=Yi ->follows_addr p=true ->Ya s addr w ->
child_run p s q u ->YeDA q u w.
Proof.
intros Code Check Ptr Step;destruct Step;cbn[follows_addr]in Check;
apply andb_true_iff in Check as[_ Check];try discriminate Check;unfold YeDA.
- apply andb_true_iff in Check as[Keep Next].
right;left;split;[exact Next|].
unfold Ya,set_var,upd_locals;cbn[set_locals locals];rewrite(Y0p _ _ _ _ Keep);exact Ptr.
- repeat rewrite andb_true_iff in Check;tauto.
- repeat rewrite andb_true_iff in Check;destruct Check as((Frame & _) & Next).
right;left;split;[exact Next|].
unfold Ya;rewrite(Ybl _ _ Frame _ _ _ H Logic.I);exact Ptr.
- apply andb_true_iff in Check as[Left Right];destruct(negb _);tauto.
- destruct kind as[[dst[[tag[n h]]|]]|];try discriminate Check;
apply orb_true_iff in Check as[Outside|Forward].
all:try solve[right;right;eapply Yeh;[exact(proj1 commit_key_checked)|exact Code|eassumption|exact Outside]].
all:destruct(YiO7 _ _ _ _ _ _ w Code Forward Ptr H)as[At|Keep];tauto.
- repeat rewrite andb_true_iff in Check;destruct Check as((Outside & _) & _).
right;right;eapply Yeh;[exact(proj1 commit_key_checked)|exact Code|eassumption|exact Outside].
- repeat rewrite andb_true_iff in Check;destruct Check as((_ & Keep) & Next).
right;left;split;[exact Next|].
unfold Ya,set_var,upd_locals;cbn[set_locals locals];rewrite(Y0p _ _ _ _ Keep);exact Ptr.
Qed.

Theorem Yx3 {F}(en s:state 64 F)w:
code en=Yi ->Ya en addr w ->reached commit en jset s ->Ya s key w.
Proof.
intros Code Ptr Visit.
assert(Flow:forall p z,reached commit en p z ->YeDA p z w).
{ intros p z R;induction R as[|p u q v Reach IH Step].
- right;left;exact(conj(proj1(proj2 commit_key_checked))Ptr).
- pose proof(YN _ _ Code _ _ Reach)as C.
destruct IH as[(-> & _)|[(Follow & Same)|Excluded]].
+ right;right.
assert(Desc:YeCM=true)by exact(proj2(proj2(proj2(proj2(proj2 commit_key_checked))))).
revert Step Desc;cbn[YeCM Yh guestFn_jset];intros Step Desc.
apply andb_true_iff in Desc as(Outside & Suffix);inversion Step;subst;[|exact Suffix].
eapply Yeh;[exact(proj1 commit_key_checked)|exact C|eassumption|exact Outside].
+ exact(YhxK p u q v w C Follow Same Step).
+ right;right;exact(YDk _ _(proj1 commit_key_checked)_ _ _ _ C Step Excluded). }
destruct(Flow _ _ Visit)as[(_ & Key)|[(Bad & _)|Bad]];[exact Key|discriminate Bad|discriminate Bad].
Qed.
End QCT.

Module QW1.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Abbreviation jset:=(Yh guestFn_jset).
Definition commit_rows {F}(s:state 64 F)tx fence:=
storage_before s tx fence /\exists hp,Yo s hp /\YNS s tx hp.

Theorem YaxW {F}(entry s t:state 64 F)bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop owns key rv:
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let reg:=fun st=>Ybr st bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet(w2n stop-w2n packet)in
mapped entry ->reached commit entry jset s ->Ya entry(strlit "addr")key ->Yb5 20 owns key ->
(forall b len,base b len ->owns b len) ->reg s ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n arr+128 ->w2n log+YH<=floor ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
commit_rows s tx fence ->evaluate(jset,s)=(Some(panSem.Return rv),t) ->
commit_rows t tx fence /\reg t /\forall b len a,owns b len ->YA b len a ->
~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a.
Proof.
intros base reg M At Addr Q Base R Before After IxLo FloorLo J Cap(Storage & hp & H & Account)Run.
pose proof(proj1 R)as(h & os & fs & ws0 & Ptr & _ & Max & BL & TL & MF & Ff & Fh & _ & Ts & _ & _ & _ & _ & _ & Bounds).
pose proof(eq_trans(eq_sym Ptr)H)as Equal;injection Equal as <-.
destruct(YyG entry s tx(proj1 M)At Ts)as(tab & arg & val & _ & Slot & Tab & Key & Value).
pose proof(Yx3 entry s key(proj1 M)Addr At)as K0.
change(Ya s(strlit "key")key)in K0;unfold Ya in K0,Key;rewrite K0 in Key;injection Key as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YWF commit entry s t h log tab key val rv Ms H Max ltac:(pose proof(w2n_lt tx);lia)J Cap Tab K0 Value At Run)
as(en & fin & v & top & count & Visit & Exec & End & _ & T & K & V & Al & Span & _ & Names & Dom & Byte & Write).
assert(Jown:owns log YH)by(apply Base;left;left;left;right;right;right;left;right;auto).
assert(Top:Yo en top)by(unfold Yo;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Nm:forall nm,List.In nm[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals en)nm=FLOOKUP(globals s)nm).
{ intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Names,!FLOOKUP_UPDATE;reflexivity. }
pose proof(YbIM s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h top Ms R H Top Al Span Before After IxLo FloorLo Jown Nm Dom Byte Write)as Ren.
destruct(YdBY s en bs tx msg fence first owns h log h(proj1 R)H Jown After
(N.le_refl _)Storage Account(Nm _(or_intror(or_introl eq_refl)))Dom Byte Write)as(Empty & Ready).
assert(TxWord:forall i,i<=64 ->Yj en tx i=Yj s tx i).
{ intros i Bound;unfold Yj;apply Write;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Field:Yj en tx 16=Word tab)by(now rewrite TxWord by lia).
assert(Strong:YaLk en YvT tab).
{ apply(YfJq en tx h tab Ready Field);intros hp P.
pose proof(eq_trans(eq_sym Top)P)as E;injection E as <-;lia. }
assert(Member:List.In YvT tx_rows)by(unfold YvT,tx_rows;cbn[List.In];tauto).
pose proof(path_mapped _ _ _ _ M Visit)as Me.
destruct(YeZb false en fin bs pl rows n bo arr tx log buf ws dir floor msg fence first packet stop YvT tab key val v owns
Base Me Ren Member Strong Field(proj1 Q)(proj2 Q)T K V Exec)as((hi & row & Hp & Address & New) & Rfin & Cells).
assert(Slots:forall i,i<=64 ->Yj fin tx i=Yj en tx i).
{ intros i Bound;unfold Yj;apply(Cells tx 72);[apply Base;left;left;right;auto|].
unfold YA;rewrite Yq by(pose proof(w2n_lt h);lia);lia. }
assert(Sf:storage_before fin tx fence).
{ exact(YbE5 en fin bs tx msg fence first owns false YvT tab key val v(proj1 Ren)Member
ltac:(discriminate)Field Me T K V Exec Empty(Slots 32 ltac:(lia))). }
split.
- change(commit_rows(Yl t)tx fence);rewrite End;split;[exact Sf|exists hi;split;[exact Hp|exists row;split;[|exact New]]].
change(Yj fin tx 16=Word(Yv row));rewrite Slots by lia;congruence.
- split;[exact(YfV fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Rfin)|].
intros b len a O Cell Away;change(memory(Yl t)a=memory s a);rewrite End.
exact(eq_trans(Cells b len a O Cell)(Write a ltac:(destruct Cell;pose proof(Bounds b len O);lia)Away)).
Qed.
End QW1.

Module QAy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qah Qdc QJ QN.

Local Abbreviation commit := (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage := (Yh guestFn_destroy_storage).
Local Abbreviation move := (Yh guestFn_move_ether).

Definition transfer_table_bindings:=List.map strlit["bs";"ts";"sk_buf";"journal";"journal_cap"].

Local Definition Yd91 p:=call_closure 5000[](Qdc.callees p).
Local Definition YeiU:=Eval vm_compute in Yd91 commit.
Local Definition clear_names:=Eval vm_compute in Yd91 clear_storage.
Local Definition move_names:=Eval vm_compute in Yd91 move.

Local Definition Ykff p allowed key:=
forallb(Qah.entry_ok key allowed)(functions guestAst) &&
keeps_key key allowed p.
Local Definition Yc2s p(names:list funname):=
forallb(Ykff p(fun f=>existsb(fun k=>bool_decide(k=f))names))transfer_table_bindings.

Local Example transfer_bindings_checked:
Yc2s commit YeiU=true /\
Yc2s clear_storage clear_names=true /\
Yc2s move move_names=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque Yi YeiU clear_names move_names.
Local Opaque functions keeps_key Qah.entry_ok forallb.

Local Lemma Yehx {F}(en s:state 64 F)root site names key:
Yc2s root names=true ->code en=Yi ->reached root en site s ->
List.In key transfer_table_bindings ->FLOOKUP(globals s)key=FLOOKUP(globals en)key.
Proof.
intros Checked Code Visit Key;unfold Yc2s in Checked.
apply forallb_forall with(x:=key)in Checked;[|exact Key].
apply andb_true_iff in Checked as[Closed Keeps].
exact(proj2(Yam _ _ Closed _ _ _ _ Code Keeps Visit)).
Qed.

Theorem Ym2 {F}(en s:state 64 F)root site:
(root=commit \/root=clear_storage \/root=move) ->
code en=Yi ->reached root en site s ->
forall key,List.In key transfer_table_bindings ->
FLOOKUP(globals s)key=FLOOKUP(globals en)key.
Proof.
intros Scope Code Visit key Key;destruct transfer_bindings_checked as(C & D & M).
destruct Scope as[->|[->| ->]].
- exact(Yehx en s commit site YeiU key C Code Visit Key).
- exact(Yehx en s clear_storage site clear_names key D Code Visit Key).
- exact(Yehx en s move site move_names key M Code Visit Key).
Qed.
End QAy.

Module QbSC.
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
Import Qbt QEM QtI Ql8 Qi9 Qdv Qnc Qsi QzB QZp QiH Qf0 QaZ QaM QaB Qfe Qam Qbl Qad Qbo QbM QjN QaW QaQ QcE QOW QY QNI QU Qab QZ Qaw Qae QQ QG QN QT QJ Qaf Qaa Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QahH Qic QaR QhX QbC.

Import QalP Ql8 Q9b Qbwj Qaq QcP QaA Qsw Qas QEJ ProtectedGlobal Qah Qa2 Qad Qae QU QZ QQ QG QN QT QJ Qaf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import QmF QaR Qv9 QatL.
Import Q4L QBH QbF.

Example collision_catalog_keys:
forallb(fun k=>call_global_check k(preserves_key k 5)Yua)YqA=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YeiP {F}(s t:state 64 F)packet rv bs pl rows n bo arr tx log buf ws dir floor msg fence first owns bytes:
owns packet bytes ->96<=bytes ->mapped s ->Ya s(strlit "out")packet ->
Ybd s ->w2n msg+176<=w2n packet ->
YZ s bs tx msg fence first owns ->
YlH s bs pl rows n bo arr tx log buf ws dir floor packet bytes ->
evaluate(Yua,s)=(Some(panSem.Return rv),t) ->
YZ t bs tx msg fence first owns /\
YlH t bs pl rows n bo arr tx log buf ws dir floor packet bytes /\
forall a,w2n a+8<=w2n packet ->memory t a=memory s a.
Proof.
intros Owned End M Out Empty AfterMsg Tables Catalog Run.
pose proof Tables as(hp & os & fs & warm & Ptr & Align & High & BsEnd & TxEnd & Fence & _ & FirstEnd & _ & _ & _ & _ & _ & _ & _ & Bounds).
assert(Keys:forall k,List.In k YqA ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof collision_catalog_keys as Check;rewrite forallb_forall in Check.
exact(YbD k _(Ybw k 5)Yua(Check k K)s t _(proj1 M)Run). }
assert(Top:Yo t hp)by(unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain & _ & Byte & _).
pose proof(proj2(proj2(Bounds packet bytes Owned)))as Region.
assert(Keep:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+96<=w2n a) ->
memory t a=memory s a).
{ rewrite collision_writes in Run.
assert(Fields:forall d e,List.In(d,e)YUi ->scalar_field[]e).
{ intros d e I;cbn[YUi List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;reflexivity. }
destruct(YbLn YUi s t packet rv Out Empty Fields Run)as(_ & Away).
intros a Upper Apart;apply Away;intros d e I Eq;subst a.
assert(Off:d=32 \/d=56 \/d=64 \/d=40).
{ cbn[YUi List.In]in I;repeat destruct I as[E|I];try contradiction;injection E as <- <-;auto. }
rewrite Yq in Apart by(pose proof(w2n_lt hp);lia);lia. }
assert(Same:forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a).
{ intros a Fit Apart;apply Keep;[exact Fit|destruct Apart;[left|right];lia]. }
split.
- refine(YbxO s t bs tx msg fence first hp hp owns packet bytes Tables Ptr Top Align(conj(N.le_refl _)High)AfterMsg Owned _ _ Domain Byte Same);apply Keys;cbn;tauto.
- split.
+ refine(YdKw s t bs pl rows n bo arr tx log buf ws dir floor hp hp msg fence first owns packet bytes M Catalog Ptr Top(N.le_refl _)Tables Owned AfterMsg _ _ Domain Byte Same);apply Keys;cbn;tauto.
+ intros a Small;apply Keep;[lia|now left].
Qed.
End QbSC.

Module QbfX.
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
Import Qbt QEM QtI Ql8 Qi9 Qdv Qnc Qsi QzB QZp QiH Qf0 QaZ QaM QaB Qfe Qam Qbl Qad Qbo QbM QjN QaW QaQ QcE QOW QY QNI QU Qab QZ Qaw Qae QQ QG QN QT QJ Qaf Qaa Qac.
Open Scope N_scope.
Local Opaque evaluate Yi.


Import QbL QJX QBH QbF QaC Qat QjZ QajC QqR Qcv QpH.

Local Opaque YFH create_branch Yua YdI Yku guestAst.
Lemma Ye5P {F}(s:state 64 F)g w p q:eval s g=Some(ValWord w) ->
evaluate(If g p q,s)=evaluate(if negb(bool_decide(w=n2w 0))then p else q,s).
Proof. intro G;rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;cbn[ValWord];destruct(bool_decide(w=n2w 0));reflexivity. Qed.

Section Creation.
Context {F:Type}(s:state 64 F)(packet:word 64)(P:state 64 F->Prop).
Hypothesis Frame:forall u v,Yl v=Yl u ->P u ->P v.
Hypothesis M:mapped s.
Hypothesis Out:Ya s(strlit "out")packet.

Theorem Ydpp(Q:state 64 F->Prop)t r:
(forall u v,Yl v=Yl u ->Q u ->Q v) ->
evaluate(create_branch,s)=(r,t) ->finishes r ->P s ->
(forall ls rt mid val,let en:=set_locals ls(dec_clock s)in
QJ.entry_call s(strlit "account_deployable")YI9(Yh guestFn_account_deployable)ls rt ->
reached create_branch s(Yh guestFn_account_deployable)en ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return val),mid) ->
clock t<=clock mid ->P en ->P mid /\Q mid /\Ybd mid) ->
(forall en mid val,reached create_branch s(Yh guestFn_process_create_message)en ->
evaluate(Yh guestFn_process_create_message,en)=(Some(panSem.Return val),mid) ->
clock t<=clock mid ->(forall ptr,Ya s(strlit "msg")ptr ->Ya en(strlit "msg")ptr) ->Q en ->P en ->P mid) ->
(forall en mid val,reached create_branch s Yua en ->Ya en(strlit "out")packet ->
Ybd en ->evaluate(Yua,en)=(Some(panSem.Return val),mid) ->P en ->P mid) ->
P t /\(r=None ->Ya t(strlit "out")packet).
Proof.
intros FrameQ Run Good Initial Deploy Create Collision;pose proof Run as Orig;rewrite creation_shape in Run.
set(tail:=Seq(If YFH Yua Skip)creation_call)in *.
assert(Split:exists vs pc ls rt val mid last,
extra.OPT_MMAP(eval s)YI9=Some vs /\lookup_code(code s)(strlit "account_deployable")vs=Some(pc,(ls,rt)) /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) /\
evaluate(tail,set_var(strlit "dep")val(set_locals(locals s)mid))=(r,last) /\t=YcP s last(strlit "dep")).
{ destruct Good as[->|(v & ->)];[exact(Yhj _ _ _ _ _ _ _ Run)|exact(Ya8 _ _ _ _ _ _ _ _ Run)]. }
destruct Split as(vs & pc & ls & rt & val & mid & last & Args & Look & Body & Tail & ->).
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *;set(after:=set_var(strlit "dep")val(set_locals(locals s)mid))in *.
assert(Clock:clock s<>0 /\shape_of val=One /\shape_of val=rt).
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Args,Look in Run;destruct(clock s=?0)eqn:Tick.
- destruct Good as[->|(v & ->)];discriminate Run.
- rewrite fix_clock_evaluate in Run;fold en in Run;rewrite Body in Run;destruct(_ && _)%bool eqn:B in Run.
+ apply andb_true_iff in B as(A & B);apply bool_decide_spec in A,B;apply N.eqb_neq in Tick;auto.
+ destruct Good as[->|(v & ->)];discriminate Run. }
destruct Clock as(Tick & Sh & Shape).
assert(Enter:QJ.entry_call s(strlit "account_deployable")YI9(Yh guestFn_account_deployable)ls rt)
by(exists vs;auto).
assert(At:reached create_branch s(Yh guestFn_account_deployable)en)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]).
assert(Cont:reached create_branch s tail after)by(rewrite creation_shape;eapply reached_child;[apply reached_root|eapply continuation_run;eassumption]).
pose proof(YaN _ _ _ _ At)as Time;rewrite Orig,Body in Time;cbn[snd]in Time.
destruct(Deploy ls rt mid val Enter At Body Time(Frame s en eq_refl Initial))as(Ok & Between & Empty).
assert(Pa:P after)by(exact(Frame mid after eq_refl Ok)).
assert(Oa:Ya after(strlit "out")packet)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out).
assert(Sel:reached create_branch s(If YFH Yua Skip)after)
by(eapply reached_child;[exact Cont|apply seq_left_run]).
unfold tail in Tail;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
set(cond:=If YFH Yua Skip).
assert(Guard:exists w,eval after YFH=Some(ValWord w)).
{ rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after YFH)as[[[w]| |]|]eqn:G;[exists w;reflexivity|..];destruct Good as[->|(v & ->)];discriminate Tail. }
destruct Guard as(w & G).
assert(IfRun:evaluate(cond,after)=evaluate(if negb(bool_decide(w=n2w 0))then Yua else Skip,after))
by(exact(Ye5P after YFH w Yua Skip G)).
fold cond in Tail;rewrite IfRun in Tail.
destruct(negb(bool_decide(w=n2w 0)))eqn:Arm.
- assert(Here:reached create_branch s Yua after)
by(pose proof(branch_run YFH Yua Skip after w G)as Edge;rewrite Arm in Edge;eapply reached_child;eassumption).
destruct(evaluate(Yua,after))as[[res|]z]eqn:Writes.
+ injection Tail as <- <-;destruct Good as[Bad|(v & E)];[discriminate Bad|injection E as ->].
split;[exact(Frame z(YcP s z(strlit "dep"))eq_refl(Collision after z v Here Oa Empty Writes Pa))|discriminate].
+ exfalso;exact(Y5r Yua eq_refl after z Writes).
- rewrite(evaluate_eqn Skip)in Tail;cbn[evaluate_body]in Tail.
destruct Good as[->|(v & ->)];[|exfalso;exact(Yih creation_call eq_refl _ _ _ Tail)].
assert(SkipRun:evaluate(cond,after)=(None,after))by(rewrite IfRun,evaluate_eqn;reflexivity).
assert(Call:reached create_branch s creation_call after)by(eapply reached_child;[exact Cont|apply seq_right_run;exact SkipRun]).
destruct(YqM _ _ _ _ _ Tail)as(args & b & env & sh & value & z & A & L & B & ->).
assert(D:FLOOKUP Yi(strlit "process_create_message")=Some([(strlit "msg",One)],(Yh guestFn_process_create_message,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M Call))D L)as ->.
set(child:=set_locals env(dec_clock after))in *.
assert(Here:reached create_branch s(Yh guestFn_process_create_message)child)
by(eapply reached_child;[exact Call|unfold creation_call,child;eapply called_run;exists args;exact(conj A(conj L(YE6 _ _ _ _ _ Tail)))]).
pose proof(YaN _ _ _ _ Here)as End;rewrite Orig,B in End;cbn[snd]in End.
assert(ChildMsg:forall ptr,Ya s(strlit "msg")ptr ->Ya child(strlit "msg")ptr).
{ intros ptr Named.
assert(N:Ya after(strlit "msg")ptr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Named).
pose proof L as Lookup;rewrite(YN _ _(proj1 M)_ _ Call)in Lookup.
destruct(QbL.YdY _ _ _ _ _ _ _ _ D Lookup)as(m & -> & ChildLocal & _).
change(extra.OPT_MMAP(eval after)[Var Local(strlit "msg")]=Some[ValWord m])in A.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in N;rewrite N in A;injection A as ->;exact ChildLocal. }
split;[exact(Frame z(YcP s(set_var(strlit "frame")value(set_locals(locals after)z))(strlit "dep"))eq_refl(Create child z value Here B End ChildMsg(FrameQ mid child eq_refl Between) (Frame after child eq_refl Pa)))|].
intros _;apply YcI;[discriminate|];unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Oa.
Qed.







End Creation.

Lemma Ybp3 {F}(s t:state 64 F)msg rv:
Ya s(strlit "msg")msg ->Yj s msg 24=Word(n2w 0) ->
evaluate(YdI,s)=(Some(panSem.Return rv),t) ->eval s YKa=Some(ValWord(n2w 1)).
Proof.
intros Msg Cell Run;rewrite(proj2 Ytt),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(eval s YKa)as[[[w]| |]|]eqn:G;try discriminate Run.
change(eval s(Cmp asm.Equal YX3(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s YX3)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YJb s _ 24 v V)as(m & Ptr & Read);unfold Ya in Msg,Ptr;rewrite Msg in Ptr;injection Ptr as <-.
rewrite Cell in Read;injection Read as <-;exact(eq_sym G).
Qed.

Theorem YdpS {F}(s t:state 64 F)rv msg packet(P:state 64 F->Prop):
mapped s ->Ya s(strlit "out")packet ->Ya s(strlit "msg")msg ->Yj s msg 24=Word(n2w 0) ->
evaluate(YdI,s)=(Some(panSem.Return rv),t) ->P s ->
(forall r mid,evaluate(create_branch,s)=(r,mid) ->finishes r ->clock t<=clock mid ->
P mid /\(r=None ->Ya mid(strlit "out")packet)) ->
(forall post,reached YdI s Yku post ->evaluate(Yku,post)=(Some(panSem.Return rv),t) ->
Ya post(strlit "out")packet ->P post ->P t) ->P t.
Proof.
intros M Out Msg Zero Run Start Branch Results.
pose proof(Ybp3 s t msg rv Msg Zero Run)as Guard.
set(sel:=If YKa create_branch YII).
assert(Call:evaluate(sel,s)=evaluate(create_branch,s))by(unfold sel;rewrite evaluate_eqn;cbn[evaluate_body];now rewrite Guard).
pose proof Run as Whole;rewrite(proj2 Ytt)in Whole;change(evaluate(Seq sel Yku,s)=(Some(panSem.Return rv),t))in Whole.
rewrite evaluate_eqn in Whole;cbn[evaluate_body]in Whole;rewrite fix_clock_evaluate,Call in Whole.
destruct(evaluate(create_branch,s))as[[r|]mid]eqn:E.
- injection Whole as -> ->;exact(proj1(Branch _ t eq_refl(or_intror(ex_intro _ rv eq_refl)) (N.le_refl _))).
- assert(At:reached YdI s Yku mid)by(rewrite(proj2 Ytt);eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
destruct(Branch _ mid eq_refl(or_introl eq_refl) (evaluate_clock _ _ _ _ Whole))as(Live & O).
exact(Results mid At Whole(O eq_refl)Live).
Qed.
End QbfX.

Module QQ5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QG Qaf Qaa Qac QU Qbt QeK Qwk QaEa Qh5 Qbb3 QaA QaR QcP QbC Qdv Qi9 Qas Qrk Qsw QhX Qv9 QfG Qck Qbn Qfy Qb5 QaL Qbo Qad QJ Qaz QaD QY Qly QiK Qrw QaQ Qb7.
Import QgA QZ Qby QaW Qaj Qa8.
Import QQ Qab Qam Qae Qde.
Import QbaS Qic.
Import QT QhK QbSC QbfX QJX QBH Q4L QbK QbF Ql8 QqR QajC QaZ QaBj QEM.
Import Ast.
Import SourceSemantics.
Open Scope N_scope.

Section Creation.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Local Abbreviation inv:=(Yk8 bo arr pl rows n bs(fun c=>c=ws)).
Local Abbreviation regions tx log buf fence first:=
(fun b len=>YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/
(b=bo /\ len=Yc5 bo arr)).


Definition YbEV msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):=forall en mid child val packet stop,
let owns:=Yag base packet stop in
let registered:=fun s=>YZ s bs tx msg fence first owns /\
YlH s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
((child=Yh guestFn_account_deployable /\seed en packet stop) \/ (child=Yh guestFn_process_create_message /\Ya en(strlit "msg")msg /\bridge en packet stop)) ->
wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered en ->(child=Yh guestFn_account_deployable ->bridge mid packet stop) /\registered mid /\forall a,watch a ->memory mid a=memory en a.










Theorem YiiA msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):
(forall s t packet stop,Yl t=Yl s ->bridge s packet stop ->bridge t packet stop) ->
mapped start ->Ybd start ->
(forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
YbEV msg tx log buf dir floor fence first base watch seed bridge ->forall route last packet stop,
let owns:=Yag base packet stop in
let registered:=fun s=>YZ s bs tx msg fence first owns /\
YlH s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower YdI route msg packet ->reached QG.entry_call start YdI route ->
evaluate(YdI,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->
Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall ls rt,QJ.entry_call route(strlit "account_deployable")YI9(Yh guestFn_account_deployable)ls rt ->seed(set_locals ls(dec_clock route))packet stop) ->
registered route ->registered last /\forall a,watch a ->memory last a=memory route a.
Proof.
intros FrameBridge M Empty Included Calls route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Before Seed Init.
set(P:=fun s:state 64 F=>registered s /\forall a,watch a ->memory s a=memory route a).
assert(Fr:forall u v,Yl v=Yl u ->P u ->P v).
{ intros u v E(T & W);split;[exact(YfV u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(I:P route)by(split;[exact Init|reflexivity]).
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached YdI route create_branch route).
{ rewrite(proj2 Ytt);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _(Ybp3 route last msg _ Msg Zero Run)). }
assert(Outer:reached QG.entry_call start create_branch route)by(exact(Yn _ _ _ _ _ _ Visit At)).
assert(Use:forall p en mid v,((p=Yh guestFn_account_deployable /\seed en packet stop) \/(p=Yh guestFn_process_create_message /\Ya en(strlit "msg")msg /\bridge en packet stop)) ->
reached create_branch route p en ->evaluate(p,en)=(Some(panSem.Return v),mid) ->lower<=clock mid ->P en ->(p=Yh guestFn_account_deployable ->bridge mid packet stop) /\P mid).
{ intros p en mid v Kind To Ev T(Reg & W).
destruct(Calls en mid p v packet stop Kind
ltac:(destruct Origin as(site & ls & ret & V & E & R & C & N & Hp & Path);
exists site,ls,ret;exact(conj V(conj E(conj R(conj C(conj N(conj Hp
(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ At To)))))))))
(Yn _ _ _ _ _ _ Outer To)Ev T Room Span Before Reg)as(Next & R & K);split;[exact Next|].
split;[exact R|intros a A;exact(eq_trans(K a A)(W a A))]. }
change(P last).
refine(YdpS route last _ msg packet P Mr Out Msg Zero Run I _ _).
- intros r mid Ev Good Time.
refine(Ydpp route packet P Fr Mr Out(fun s=>bridge s packet stop)mid r(fun u v=>FrameBridge u v packet stop)Ev Good I _ _ _).
+ intros ls rt z v en Enter To Ex T Live;destruct(Use _ en z v(or_introl(conj eq_refl(Seed ls rt Enter)))To Ex ltac:(lia)Live)as(Next & Pz);split;[exact Pz|split;[apply Next;reflexivity|]].
exact(YsF _ en z _(strlit "evm_empty")
(Yqg _ _ _ _ _(Yn _ _ _ _ _ _ Outer To)Empty)Ex).
+ intros en z v To Ex T Name Next Live;exact(proj2(Use _ en z v(or_intror(conj eq_refl(conj(Name msg Msg)Next)))To Ex ltac:(lia)Live)).
+ intros en z v To Output E Ex((Tables & Catalog) & W).
destruct(YeiP en z packet v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(or_intror(conj eq_refl eq_refl))ltac:(lia) (path_mapped _ _ _ _ Mr To)Output E Room Tables Catalog Ex)
as(T & C & K);split;[exact(conj T C)|intros a A;exact(eq_trans(K a(Before a A))(W a A))].
- intros post To Ex Output((Tables & Catalog) & W).
destruct(Yd6d post last packet _ bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(fun b len R=>or_introl(Included b len R))(or_intror(conj eq_refl eq_refl))ltac:(lia)
(path_mapped _ _ _ _ Mr To)Output Room Tables Catalog Ex)as(T & C & K).
split;[exact(conj T C)|intros a A;exact(eq_trans(K a(Before a A))(W a A))].
Qed.









End Creation.
End QQ5.

Module QdI.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import QhX Q81 QcU Qac2.
Import QBS QRV Qab Qac QWm Qaah QTq Qic QabZ QDp QCT Qie QrE Qdp QbC QZ Qae.
Import panLang.
Import QW1 Qbe Qei QAy QT9 Qag Qbo QZ.
Import Qba QeH Qah Qck Qrk QhK Qh5 QiK Qaz QaD QQ5 QcQ.
Definition Ybt {F}(s:state 64 F)log:=
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)).
Definition YbH(bs tx log bo arr:word64)floor:=
w2n bs+80<=w2n log /\w2n log+YH<=w2n bo /\w2n bo+88<=w2n arr /\
w2n arr+128<=w2n tx /\w2n arr+128<=floor.

Lemma Yaun {F}(s:state 64 F)bo arr pl rows n bs ws msg ptr tx log buf dir floor fence first:
Yk8 bo arr pl rows n bs(fun x=>x=ws)s ->
YaSO bo arr pl rows n bs ws s msg ptr tx log buf dir floor fence first ->
Ybt s log /\YbH bs tx log bo arr floor.
Proof.
intros(_ & All)(_ & _ & _ & _ & Geo & Sk & J & _).
destruct(All ws eq_refl)as(_ & idxJ & _);destruct idxJ as(idx & hp & key & j & owner & tab & _ & Key & Log & Cap & _ & After & End & Gap & _).
rewrite Sk in Key;injection Key as <-;rewrite J in Log;injection Log as <-.
destruct Geo as[Buf[BsLo Tail]KeyArr ArrBuf Al Fit Floor].
split;[exact(conj J Cap)|unfold YbH;repeat split;lia].
Qed.

Definition YTp(p:prog 64):=keeps_key(strlit "journal")Ydm p=true /\
keeps_key(strlit "journal_cap")Ydm p=true.

Lemma YlK {F} p(s:state 64 F)q t log:
code s=Yi ->YTp p ->reached p s q t ->
Ybt s log ->Ybt t log.
Proof.
intros C(J & Cap)At(Name & Limit);split.
- rewrite(proj2(Yam _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ C J At));exact Name.
- rewrite(proj2(Yam _ _(proj2(proj2 journal_globals_fixed))_ _ _ _ C Cap At));exact Limit.
Qed.
Lemma YbW3 {F} p(s t:state 64 F)r log:
code s=Yi ->YTp p ->evaluate(p,s)=(r,t) ->
Ybt s log ->Ybt t log.
Proof.
intros C(J & Cap)Ev(Name & Limit);split.
- rewrite(Yao _ _(proj2(proj1 journal_globals_fixed))(p,s)C J _ _ Ev);exact Name.
- rewrite(Yao _ _(proj2(proj2 journal_globals_fixed))(p,s)C Cap _ _ Ev);exact Limit.
Qed.
End QdI.

Module Q9q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Definition stack_tables_state {F}(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:=
YD s ev /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Ybd s /\Yge s ev /\YcR s bs pl rows n bo arr tx log builder msg fence first.
Import QBl Qni Qcf Qv9 QaR Qas.
Theorem YliX {F}(s t:state 64 F)ev rec op fuel:
YvU YcE fuel op=true ->eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Static Fetch M Fr Low Gap St Call;set(en:=YaY s op).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->
Ya0 z ev rec /\(forall k,List.In k YOW ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros z r Run Good;unfold YvU in Static;destruct(YfR op dispatcher)as[[depth[p|]]|]eqn:R in Static;try discriminate Static.
destruct(YkK _ _ _ R en eq_refl)as(_ & Same & _);rewrite Same in Run.
apply(Ysx p en z ev rec fuel r Static M Fr(YhF s en ev rec eq_refl St)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction. }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K & Words);split;[exact(YhF z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(YUx entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(YsT entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(YhF u t ev rec(f_equal(@Yx F)End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.
End Q9q.

Module Q9r.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QBl Qni Qcf Qbrd.
Lemma Yf6K {F}(s t:state 64 F)ev rec hp op:
eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
Yo s hp ->w2n hp<=w2n Yy ->
(forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yaf r ->
Ya0 z ev rec /\(forall k,List.In k YOW ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory z a=memory s a) ->evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Hp Hi Transfer Call;set(en:=YaY s op)in *.
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(S & K & Words);split;[exact(YhF z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez & Cz & Bz & Sz) & Keys & Words).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
pose proof(YUx entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(YsT entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku & Wu).
split;[apply(YhF u t ev rec(f_equal(@Yx F)End));exact Su|split].
+ intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+ intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
change(w2n Yy)with scratchStart in Hi;exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.


Theorem Yklb {F}(s t:state 64 F)ev rec hp b:
95<=b<=127 ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
Yo s hp ->w2n hp<=w2n Yy ->evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Range Fetch M Fr Low Gap St Hp Hi.
apply(Yf6K s t ev rec hp _ Fetch M Fr Low Gap St Hp Hi).
intros z r;exact(YgID b(YaY s(n2w b))z ev rec hp r Range eq_refl M Fr St Hp Hi).
Qed.
End Q9r.

Module Qdpq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import QBl Qni Qcf.
Import QuB QahS.
Theorem YhT5 {F}(s t:state 64 F)ev rec hp r:
mapped s ->YG ev ->
Ya0 s ev rec ->Yo s hp ->w2n hp<=w2n Yy ->evaluate(Yafn,s)=(r,t) ->Yaf r ->
Ya0 t ev rec /\(forall k,List.In k YOW ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr(V & C & B & Stack)Hp Hi Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\
w2n hp+32<=w2n Yy /\evaluate(Ya2K,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdlG s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdlF s t hp ex M Hp Hi Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\YdA x u(w2n hp)32 /\evaluate(Yacl,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdlI x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdlH x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Fit;lia. }
assert(Lu:Ya0 u ev rec).
{ split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts.
}
destruct(Ysx Yacl u z ev rec 2 r calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as(St & Keys & Low).
pose proof(eq_trans End Last)as Exit;split;[exact(YhF z t ev rec Exit St)|split].
- intros k InK;rewrite(f_equal snd Exit:globals t=globals z),(Keys k InK),Gl;reflexivity.
- intros a Small;rewrite(f_equal fst Exit:memory t=memory z),(Low a ltac:(change(w2n Yy)with scratchStart in Hi;lia)).
rewrite Outside by(left;exact Small);now rewrite Mem.
Qed.
End Qdpq.

Module Qdpr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import QBl Qni Qcf.
Import QuB QahS.
Import Qdpq QbNs Qd1 QV7 Qbe.
Definition Yb0z {F}(origin x:state 64 F)ev rec(hp:word 64):=
Ya0 x ev rec /\(forall k,List.In k YOW ->FLOOKUP(globals x)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=w2n hp ->memory x a=memory origin a.
Lemma Yeye {F}(origin x y:state 64 F)ev rec hp:
Yx y=Yx x ->Yb0z origin x ev rec hp ->Yb0z origin y ev rec hp.
Proof.
intros Same(S & K & W);split;[exact(YhF x y ev rec Same S)|split].
- intros k InK;rewrite(f_equal snd Same:globals y=globals x);exact(K k InK).
- intros a Low;rewrite(f_equal fst Same:memory y=memory x);exact(W a Low).
Qed.
Theorem YhTV {F}(s t:state 64 F)ev rec hp r:
mapped s ->YG ev ->Yo s hp ->w2n hp<=w2n Yy ->Ya0 s ev rec ->
evaluate(Yh guestFn_op_calldataload,s)=(r,t) ->YaU r ->Yb0z s t ev rec hp.
Proof.
intros M Fr Hp Hi St Run Flow;set(root:=Yh guestFn_op_calldataload)in *.
set(P:=fun x=>Yb0z s x ev rec hp).
assert(Move:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y E _ _;exact(Yeye s x y ev rec hp E)).
assert(Join:forall x y,P x ->Yb0z x y ev rec hp ->P y).
{ intros x y(_ & K & W)(Sy & Ky & Wy);exact(conj Sy(conj(fun k I=>eq_trans(Ky k I)(K k I))(fun a L=>eq_trans(Wy a L)(W a L)))). }
assert(Short:forall x y:state 64 F,Yg94 x ev rec y ->Yb0z x y ev rec hp).
{ intros x y(S & K & W);split;[exact S|split;[exact K|intros a Low;apply W;change(w2n Yy)with scratchStart in Hi;lia]]. }
refine(YaHn root s P Move _ _ _ _ M root QbNs.calldata_load_checked s r t
(reached_root _ _) (conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Run Flow).
- intros q Ch x out z At L E Good;apply orb_true_iff in Ch as[Spec|Chk];apply(Join x z L).
+ unfold ProofBatch0057.QbNs.chosen_calldata in Spec;destruct(classical_dec _)as[->|];[|discriminate].
assert(Hx:Yo x hp)by(unfold Yo;rewrite(proj1(proj2 L))by(apply in_or_app;right;now left);exact Hp).
destruct out as[o|];[|exfalso;exact(QbNs.calldata_suffix_exits x z E)].
apply(YhT5 x z ev rec hp(Some o)(path_mapped _ _ _ _ M At)Fr(proj1 L)Hx Hi E);destruct o;exact Good || contradiction.
+ apply Short;exact(Ysx q x z ev rec 2 out Chk(path_mapped _ _ _ _ M At)Fr(proj1 L)E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt out z At L Enter E Good;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look.
refine(Yeye s x z ev rec hp _ L). exact(YbP 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z out(proj1 Mx)E).
+ refine(Yoq root s P Move YcE _ M 2 site f args Write Here).
intros site' g argv C H' x body ls rt out z At L Enter E Good.
apply(Join x z L),Short.
exact(YCm root s x ev rec M Fr site' g argv C H' x body ls rt out z At
(conj(proj1 L)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter E Good).
Qed.
End Qdpr.

Module Q9x.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import extra.
Import QQ QG QaV Qag.
Import Qchn Q2A QUY QLs Qcf Qni QgZ.
Import Qdpr Qsg Q9r QuB Qae Qad.
Local Transparent dispatcher Yi.
Lemma YhT4:
(exists cost,YfR(n2w 53)dispatcher=Some(cost,Some(YkV(strlit "op_calldataload")))) /\
lookup_code Yi(strlit "op_calldataload") (@nil(panSem.v 64))=Some(Yh guestFn_op_calldataload,(FEMPTY,One)).
Proof.
split;[vm_compute;eexists;reflexivity|].
unfold lookup_code;match goal with |-context[FLOOKUP Yi ?f]=>match goal with |-_=Some(?p,_) =>
assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;
match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem YhTY {F}(s t:state 64 F)ev rec hp:
eval s Yan=Some(ValWord(n2w 53)) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
Yo s hp ->w2n hp<=w2n Yy ->evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Hp Hi;apply(Yf6K s t ev rec hp _ Fetch M Fr Low Gap St Hp Hi).
intros z r Run Good;set(en:=YaY s(n2w 53))in *;destruct YhT4 as(Route & Look).
apply(Yx6 en z _ _ _(fun x=>Yb0z s x ev rec hp)r Route Look eq_refl M
(fun x y=>Yeye s x y ev rec hp));[|exact Run|exact Good].
intros t' out Body Flow;apply(YhTV(set_locals FEMPTY(dec_clock en))t' ev rec hp out M Fr Hp Hi St Body).
destruct out as[[| | | |v|tag ex|evt]|];exact Flow || contradiction.
Qed.
End Q9x.

Module Que.
Import lemmas.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QX9 Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qpp QtS Qj6 QuS Qm5 Qow Qqk QY.
Import Qyl QTF.
Import asm.
Import QwA QyE QU QaP QiG QB2.
Import Qak QcZ Qhz Qac QaV QaF.
Local Abbreviation guard_body:=(Yh guestFn_require_not_static).
Definition YdZd:exp 64:=panLang.Load One(Op Add[Yf3 112;panLang.Const(n2w 144)]).
Definition YdaJ {F}(s:state 64 F)ev msg flag:=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\memaddrs s(ev+n2w 112)%w /\Yj s ev 112=panSem.Word msg /\
memaddrs s(msg+n2w 144)%w /\Yj s msg 144=panSem.Word flag /\flag<>n2w 0.
Lemma Ylkt {F}(s:state 64 F)ev msg flag:
YdaJ s ev msg flag ->eval s YdZd=Some(ValWord flag).
Proof.
intros(Ev & D & M & Dm & Cell & NZ);pose proof(YeC s ev 112 msg Ev D M)as Read.
unfold YdZd;cbn[eval extra.OPT_MMAP];rewrite Read.
change(mem_load One(word_add msg(word_add(n2w 144)(n2w 0))) (memaddrs s)(memory s)(structs s)=Some(ValWord flag)).
rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f is_wf_shape];destruct(classical_dec _)as[Ok|Bad];[unfold Yj in Cell;rewrite Cell;reflexivity|contradiction].
Qed.
Lemma Ylku {F}(s:state 64 F)ev msg flag:
YdaJ s ev msg flag ->
evaluate(guard_body,s)=(Some(Exception(strlit "EvmErr")(ValWord(n2w 8))),empty_locals s) \/
evaluate(guard_body,s)=(Some Error,s).
Proof.
intros S;pose proof(Ylkt _ _ _ _ S)as Read;destruct S as(_ & _ & _ & _ & _ & NZ).
assert(G:eval s(Cmp NotEqual YdZd(panLang.Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Read;cbn[ValWord word_cmp];destruct(bool_decide(flag=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
change guard_body with(Seq(If(Cmp NotEqual YdZd(panLang.Const(n2w 0)))(Raise(strlit "EvmErr")(panLang.Const(n2w 8)))panLang.Skip)(panLang.Return(panLang.Const(n2w 0)))).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite G;cbn[ValWord bool_decide negb].
rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(FLOOKUP(eshapes s)(strlit "EvmErr"));[destruct(_ && _)%bool|];auto.
Qed.
Definition static_check:prog 64:=panLang.Call(Some(None,None))(strlit "require_not_static")[].
Lemma YwS(f:mlstring)(body:prog 64):
FLOOKUP Yi f=Some([],(body,One)) ->lookup_code Yi f([]:list(panSem.v 64))=Some(body,(FEMPTY,One)).
Proof. unfold lookup_code;intros Fn;rewrite Fn;repeat match goal with |-context[bool_decide ?P]=>let B:=fresh in assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. Qed.
Theorem YhaQ {F}(s t:state 64 F)ev msg flag tail r:
code s=Yi ->YdaJ s ev msg flag ->evaluate(Seq static_check tail,s)=(r,t) ->Yaf r ->
r=Some(Exception(strlit "EvmErr")(ValWord(n2w 8))) /\Yl t=Yl s.
Proof.
intros Code Static Run Good;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn static_check)in Run;cbn[static_check evaluate_body extra.OPT_MMAP]in Run.
assert(Fn:lookup_code Yi(strlit "require_not_static")([]:list(panSem.v 64))=Some(guard_body,(FEMPTY,One)))by(apply YwS;vm_compute;reflexivity).
rewrite Code,Fn in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(Ylku(set_locals FEMPTY(dec_clock s))ev msg flag Static)as[R|R];rewrite R in Run;injection Run as <- <-;[split;reflexivity|contradiction].
Qed.
End Que.

Module QbSD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd QcZ Qbq.
Import Qaaw QT2 Qvk Qpf QaL Qcf.
Lemma Yhez {F}(s t:state 64 F)ev rec parent base cap dst a e r:
YG ev ->YG parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
Yj s ev 8=panSem.Word base ->Yj s ev 232=panSem.Word cap ->
w2n base<=w2n dst ->w2n dst+32<=w2n base+32*w2n cap ->
eval s a=Some(ValWord dst) ->(forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->
YJB s ev rec parent ->evaluate(panLang.Store a e,s)=(r,t) ->
YJB t ev rec parent /\Yj t ev 8=panSem.Word base /\Yj t ev 232=panSem.Word cap.
Proof.
intros Fr Fp Gap Above Ptr Cap Lo Hi A Width((Ev & C & Empty & Stack) & Bank & P)E.
destruct Stack as(b & h & c & fp & top & B & H & K & Size & Limit & Floor & Fit & T & FpKey & FL & FT & Top).
rewrite Ptr in B;injection B as <-;rewrite Cap in K;injection K as <-.
destruct Bank as(b' & c' & top' & B & K & T' & Below & Apart).
rewrite Ptr in B;injection B as <-;rewrite Cap in K;injection K as <-;rewrite T in T';injection T' as <-.
destruct(YKr a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v Read;pose proof(Width v Read);lia)E)as(Gl & Keep).
assert(Header:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Keep;right;rewrite Yq by(destruct Fr as(_ & Bound & _);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|rewrite(Header 8 ltac:(lia)),(Header 232 ltac:(lia));auto].
split;[|split].
- split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
exists base,h,cap,fp,top;rewrite(Header 8 ltac:(lia)),(Header 16 ltac:(lia)),(Header 232 ltac:(lia)),Gl;repeat split;try assumption;lia.
- exists base,cap,top;rewrite(Header 8 ltac:(lia)),(Header 232 ltac:(lia)),Gl;auto 7.
- apply(holds_local _(memory s)(memory t));[|exact P];intros addr In.
pose proof(Yfck parent ev rec addr Fp Gap Above In);apply Keep;unfold Ylg;lia.
Qed.
Lemma YheF {F}(s t:state 64 F)ev rec parent i j sp rv:
mapped s ->YG ev ->YG parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
YJB s ev rec parent ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
YJB t ev rec parent.
Proof.
intros M Fr Fp Rec Above I J Height Li Lj Live Run;pose proof Live as((Ev & _ & _ & St) & _);pose proof St as(base & h & cap & fp & top & Ptr & Ht & Cap & Size & Limit & Floor & Gap & Rest).
rewrite Height in Ht;injection Ht as <-.
assert(Rd:forall k v,List.In k[8;16] ->Yj s ev k=panSem.Word v ->eval s(Ya7(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(YeC s ev k v Ev);[apply(Yca s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1 & u1 & A1 & B1 & ->).
change(eval s(Ya7(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as <-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2 & u2 & A2 & B2 & ->).
change(eval s1(Ya7(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Ya7(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as <-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3 & u3 & A3 & B3 & ->).
change(eval s2(Ya0F(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaS).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yav;[discriminate|apply YaS]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yav;try discriminate;exact I).
rewrite(YblG s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as <-.
set(pa:=YaeD base sp i);set(pb:=YaeD base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4 & u4 & A4 & B4 & ->).
change(eval s3(Ya0F(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yav;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yav;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yav;[discriminate|exact Sh]).
rewrite(YblG s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as <-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va & u5 & ReadA & B5 & ->).
pose proof(YaYu _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb & u6 & ReadB & B6 & ->).
pose proof(YaYu _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(YcM _ _ _ _ _ _ B6)as(u & WriteA & After);destruct(YcM _ _ _ _ _ _ After)as(z & WriteB & End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbRg base sp i cap ev Gap Size Li)as(LoA & HiA);destruct(YbRg base sp j cap ev Gap Size Lj)as(LoB & HiB).
assert(Bound:forall k,w2n k<w2n sp ->w2n(YaeD base sp k)+32<=w2n base+32*w2n cap).
{ intros k K;unfold YaeD;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
destruct(Yhez s6 u ev rec parent base cap pa _ _ None Fr Fp Rec Above Ptr Cap LoA(Bound i Li)A ltac:(intros v H;rewrite VB in H;injection H as <-;exact WidthB)Live WriteA)as(Lu & Pu & Cu).
destruct(Ybi _ _ _ _ WriteA)as(Loc & _).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Yhez u z ev rec parent base cap pb _ _ None Fr Fp Rec Above Pu Cu LoB(Bound j Lj)B ltac:(intros v H;rewrite VA in H;injection H as <-;exact WidthA)Lu WriteB)as(Lz & _).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-;exact Lz|discriminate End].
Qed.
End QbSD.

Module QbSE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qah Qcf Qaaw QFU Qav6 QE6 Qx9 Qdi Qca.
Lemma Ylro {F}(s t:state 64 F)ev rec parent hp nbytes r:
mapped s ->YG ev ->YG parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
YJB s ev rec parent ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->YJB t ev rec parent.
Proof.
intros M Fr Fp Low Gap Above Hp Hi Arg Size(Stack & Bank & Packet)Run Good;rewrite(YaBF s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YOc,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as <- <-;exact(YbRf(push_charge nbytes)s u ev rec parent 1 _(push_charge_checked nbytes)M Fr Fp Gap Above Stack Bank Packet E Good).
- pose proof(YbRf(push_charge nbytes)s u ev rec parent 1 _(push_charge_checked nbytes)M Fr Fp Gap Above Stack Bank Packet E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yhv s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yao _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(Ylrq u t ev rec parent hp nbytes r(YP _ _ _ _ E M)Fr Fp Low Gap Above(eq_trans Ptr Hp)Hi A Size Lu Run Good).
Qed.
Theorem Ylrp {F} b(s t:state 64 F)ev rec parent hp r:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YG ev ->YG parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
YJB s ev rec parent ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
YJB t ev rec parent.
Proof.
intros Range O M Fr Fp Low Gap Above Hp Hi Live Run Good;pose proof(YasF b Range)as L.
unfold routed_leaf in L;destruct(YfR _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkK _ _ _ R s O)as(_ & Path & _);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yaf result /\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YaJA b s t v Range(proj1 M)O Run)as(value & u & Body & End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YaJz b s t ex Range(proj1 M)O Run)as(u & Body & End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result & u & Body & G & End).
apply(Ybzs u t ev rec parent End);exact(Ylro en u ev rec parent hp _ result M Fr Fp Low Gap Above Hp Hi A Size Live Body G).
Qed.
Theorem Ylrt {F}(s t:state 64 F)ev rec parent hp b:
YaJl b=true ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->YG ev ->YG parent ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YJB s ev rec parent ->
evaluate(Yz,s)=(None,t) ->YJB t ev rec parent.
Proof.
intros Test Fetch M Fr Fp Low Gap Above Hp Hi Live Call;apply Bool.orb_true_iff in Test as[Imm|Static].
2:{ exact(Ylrz s t ev rec parent _ 3 Static Fetch M Fr Fp Gap Above Live Call). }
apply Bool.andb_true_iff in Imm as(A & B);apply N.leb_le in A,B.
set(en:=YaY s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YJB z ev rec parent).
{ intros z r Run Good;exact(Ylrp b en z ev rec parent hp r(conj A B)eq_refl M Fr Fp Low Gap Above Hp Hi Live Run Good). }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t(n2w b)k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *;apply(Ybzs u t ev rec parent(f_equal(@Yx _)End)).
exact(Yfcj entry u ev rec parent err v Mz Fr Fp Gap Above Lz Arg Body).
Qed.
End QbSE.

Module Qac3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qafd Qaa1 QaX Qbd.
Import Qj6 Qpp Qd6 QE6 Qa0 QcZ Qbq.
Import asm.
Import lemmas.
Import QbyS QBE QoH QbJl QPC QHo.
Import Qaaw QFU QbSD QbSE Qdi Qca Qx9 Qr9.
Import Que.
Definition Yfau:list N:=[85;93;240;245;255].
Definition Yf4S(f:mlstring):prog 64:=Seq(panLang.Call(Some(None,None))f[])(panLang.Return(panLang.Const(n2w 0))).
Lemma Ylkv b:List.In b Yfau ->exists f tail,
QPC.routed_leaf b=Some(Yf4S f) /\
lookup_code Yi f([]:list(panSem.v 64))=Some(Seq static_check tail,(FEMPTY,One)).
Proof.
intros[<-|[<-|[<-|[<-|[<-|[]]]]]].
all:lazymatch goal with
| |- context[QPC.routed_leaf 85]=>exists(strlit "op_sstore")
| |- context[QPC.routed_leaf 93]=>exists(strlit "op_tstore")
| |- context[QPC.routed_leaf 240]=>exists(strlit "op_create")
| |- context[QPC.routed_leaf 245]=>exists(strlit "op_create2")
| |- context[QPC.routed_leaf 255]=>exists(strlit "op_selfdestruct")end.
all:eexists;split;[vm_compute;reflexivity|apply YwS;vm_compute;reflexivity].
Qed.
Theorem YdaK {F} b(s t:state 64 F)ev msg flag r:
List.In b Yfau ->Ya s(strlit "op")(n2w b) ->code s=Yi ->
YdaJ s ev msg flag ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
r=Some(Exception(strlit "EvmErr")(ValWord(n2w 8))) /\Yl t=Yl s.
Proof.
intros Byte Op Code Static Run Good;destruct(Ylkv b Byte)as(fn & tail & L & Fn).
unfold QPC.routed_leaf in L;destruct(YfR _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkK _ _ _ R s Op)as(_ & Path & _);rewrite Path in Run.
unfold Yf4S in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run.
cbn[evaluate_body extra.OPT_MMAP]in Run;rewrite Code,Fn in Run;destruct(clock s=?0);[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(en:=set_locals FEMPTY(dec_clock s))in *.
destruct(evaluate(Seq static_check tail,en))as[[o|]u]eqn:Body;[destruct o|];try solve[injection Run as <- <-;contradiction].
- destruct(YhaQ en u ev msg flag tail _ Code Static Body Logic.I)as[Bad _];discriminate.
- injection Run as <- <-;destruct(YhaQ en u ev msg flag tail _ Code Static Body Good)as[Tag Eq];split;[exact Tag|exact Eq].
Qed.
End Qac3.

Module QacE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import asm.
Import panLang.
Import Qak QaJ Qoc Qyd Qbj Qdu QqQ QZ QaF QiR Qay QaH Qcy Qca Qdi.
Import lemmas.
Import Qbd Qrq QaP QbN QaC QdG.
Import QQl Que.
Local Opaque Yi evaluate dispatcher.

Lemma YgRJ f args tail params b sh:
FLOOKUP Yi f=Some(params,(b,sh)) ->YaJ4 b ->
YaJ4(Seq(Call(Some(None,None))f args)tail).
Proof.
intros Fn Body F st C Empty.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _));cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _);[|split;exact I || reflexivity];unfold lookup_code;rewrite C,Fn.
destruct(_ && _)%bool;[|split;exact I || reflexivity];destruct(clock st=?0);[split;exact I || reflexivity|];rewrite fix_clock_evaluate.
lazymatch goal with |-context[evaluate(b,?st)]=>set(en:=st)end.
pose proof(Body F en C Empty)as Out.
destruct(evaluate(b,en))as[[r|]z];[destruct r|];destruct Out as(No & Same);try contradiction No;split;exact I || exact Same.
Qed.

Lemma YgRI k sh e tail:YaJ4 tail ->YaJ4(Dec k sh e tail).
Proof.
intros Body F st C Empty;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval st e);[destruct(bool_decide _)|];try solve[split;exact I || reflexivity].
lazymatch goal with |-context[evaluate(tail,?en)]=>pose proof(Body F en C Empty)as Out;
destruct(evaluate(tail,en))as[r z]end;exact Out.
Qed.

Definition YhaR(f:mlstring):bool:=bool_decide(f=strlit "require_not_static").
Lemma Yf4u {F}(s t:state 64 F)r:code s=Yi ->evaluate(static_check,s)=(r,t) ->
Yl t=Yl s /\forall v,r<>Some(panSem.Return v).
Proof.
intros C Run;split.
- eapply(@YBX F _(fun x:state 64 F=>x)YhaR _ static_check ltac:(vm_compute;reflexivity)s t r C Run).
Unshelve.
intros f H;unfold YhaR in H;apply bool_decide_spec in H;subst f;intros vs p ls sh L.
assert(Fn:FLOOKUP Yi(strlit "require_not_static")=Some([],(Yh guestFn_require_not_static,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
exact(@YBX F _(fun x:state 64 F=>x)(fun _=>false)
ltac:(intros f H;discriminate H) (Yh guestFn_require_not_static)eq_refl).
- intros v ->;unfold static_check in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[b[ls sh]]|]in Run;[|discriminate Run];destruct(clock s=?0)in Run;[discriminate Run|].
rewrite fix_clock_evaluate in Run;destruct(evaluate(b,_))as[[res|]u]in Run;[destruct res|];try discriminate Run.
destruct(bool_decide _)in Run;discriminate Run.
Qed.

Lemma YgRK tail:YaJ4 tail ->YaJ4(Seq static_check tail).
Proof.
intros Body F s C Zero;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(static_check,s))as[r u]eqn:Guard.
destruct(Yf4u s u r C Guard)as(Same & Bad).
destruct r as[r|].
- destruct r;split;first[exact I|exact Same|exact(False_rect _(Bad _ eq_refl))].
- assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Guard)C).
assert(Zu:eval u(Ya7(strlit "ev")16)=Some(ValWord(n2w 0)))by(change(eval(Yl u)(Ya7(strlit "ev")16)=Some(ValWord(n2w 0)));now rewrite Same).
pose proof(Body F u Cu Zu)as Out;destruct(evaluate(tail,u))as[v z];exact(conj(proj1 Out)(eq_trans(proj2 Out)Same)).
Qed.

Fixpoint rejection_check(fuel:nat)(p:prog 64):bool:=
if YaRZ p then true else match fuel with O=>false|S d=>
match p with
| Dec _ _ _ tail=>rejection_check d tail
| Seq(Call(Some(None,None))f args)tail=>
if bool_decide(f=strlit "require_not_static") && (match args with[]=>true|_=>false end)then rejection_check d tail
else match FLOOKUP Yi f with Some(_,(b,_))=>rejection_check d b|None=>false end
| _=>false end end.

Local Opaque YaRZ YaJ4.
Lemma YgRL fuel p:rejection_check fuel p=true ->YaJ4 p.
Proof.
revert p;induction fuel as[|d IH];intro p.
- change((if YaRZ p then true else false)=true ->YaJ4 p).
destruct(YaRZ p)eqn:First;[intros _;exact(YdY4 p First)|discriminate].
- cbn[rejection_check];destruct(YaRZ p)eqn:First;[intros _;exact(YdY4 p First)|].
destruct p;try solve[intro Bad;change(false=true)in Bad;discriminate Bad].
all:try solve[intro C;apply YgRI;exact(IH _ C)].
destruct p1;try discriminate.
match goal with k:option(option _ * option _) |- _=>destruct k as[[[a|][h|]]|]end;try discriminate.
destruct(bool_decide _ && _)%bool eqn:G.
+ apply andb_true_iff in G as(Name & Args);apply bool_decide_spec in Name;subst.
destruct l;[intro C;apply YgRK;now apply IH|discriminate Args].
+ destruct(FLOOKUP Yi _)as[[ps[b sh]]|]eqn:Fn;[intro C;exact(YgRJ _ _ _ _ _ _ Fn(IH b C))|discriminate].
Qed.

Definition YdRg(op:word 64):=match YfR op dispatcher with
|Some(_,Some leaf)=>rejection_check 4 leaf|_=>false end.
Lemma YdRf {F}(s t:state 64 F)op r:
YdRg op=true ->Ya s(strlit "op")op ->code s=Yi ->
eval s(Ya7(strlit "ev")16)=Some(ValWord(n2w 0)) ->evaluate(dispatcher,s)=(r,t) ->
Yl t=Yl s.
Proof.
intros Check Arg C Zero Run;unfold YdRg in Check;destruct(YfR op dispatcher)as[[d[p|]]|]eqn:R;try discriminate Check.
destruct(YkK _ _ _ R s Arg)as(_ & Eq & _);rewrite Eq in Run.
pose proof(YgRL 4 p Check F s C Zero)as Out;rewrite Run in Out;exact(proj2 Out).
Qed.
End QacE.

Module QbXv.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QdN QO3 QQX Qcf.
Import Qd1 Qbe Qar Qeg QV7.
Import Qm4 Qav5 QyH.
Section Regions.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yd0 x ev rec bs pl rows n bo arr tx log builder msg fence first.
Lemma indexed_stack_writer:
mapped start ->YG ev ->
forall site f args,YcE f=true ->YJ site f args ->YcC root start P site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex & Cur & Empty & St) & Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybw k 7 f((proj1(forallb_forall _ _))Ks f(YAd f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YD;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w & W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(YaK4 x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YatR(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width);exact(Ya0r(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ exact(Ye8U x z f args p ls rt ev o bs pl rows n bo arr tx log builder msg fence first Slot Mx Ex Fr Gx Enter Body).
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YeR0(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Ex Fr(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args p ls rt(proj1 Mx)Enter)as(-> & Width).
exact(YeUu(set_locals ls(dec_clock x))z ev o bs pl rows n bo arr tx log builder msg fence first Mx Fr Ex St Width(lookup_handles_data x(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first Gx eq_refl eq_refl eq_refl)Body Good).
Qed.
Lemma YfCf(leaf:prog 64->bool)fuel:
mapped start ->YG ev ->
(forall p,leaf p=true ->YdX root start P p) ->
forall p,YeM(fun q=>leaf q ||Yd9(effect_function YcE fuel)q)
(YDL(effect_function YcE fuel))p=true ->YdX root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(exact(fun x y=>YaHP x y ev rec bs pl rows n bo arr tx log builder msg fence first)).
refine(YaHn root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(Yqa q x t ev rec fuel r bs pl rows n bo arr tx log builder msg fence first Old(path_mapped _ _ _ _ M At)Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+ intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs & A & Look & _);rewrite(proj1 Mx)in Look;pose proof(YbP 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)E)as Eq.
exact(T x z Eq(proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))L).
+ exact(Yoq root start P T YcE(indexed_stack_writer M Fr)M fuel site f args Write Here).
Qed.
End Regions.
End QbXv.

Module Qdps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QdN QO3 QQX Qcf.
Import Qd1 Qbe Qar Qeg QV7.
Import Qm4 Qav5 QyH.
Import QQy Qrq Qbh Qvf QdX QbXv.
Import Qj6 Qpp QSV Ql3 Qh1 Qgf.
Lemma YjR7 {F} (site:prog 64)(s:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first f args cost:
Yrh f=Some cost ->mapped s ->YG ev ->YJ site f args ->
forall p ls rt r z,Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->
Yd0 z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Price M Fr Here p ls rt r z Live Entry Body Good.
unfold Yrh in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;exact(indexed_stack_writer site s ev rec bs pl rows n bo arr tx log builder msg fence first M Fr site(strlit "stack_pop")args eq_refl Here s p ls rt r z(reached_root _ _)Live Entry Body Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
pose proof Entry as(vs & Args & Look & _);rewrite(proj1 M)in Look.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
destruct Live as((Ev & Cur & Empty & St) & Ix).
set(cont:=set_var(strlit "masked")v(set_locals(locals s)z)).
assert(At:Yw5 s cont(strlit "masked")(strlit "to_address_masked")args)by(exists vs,p,ls,rt,v,z;rewrite(proj1 M);auto).
pose proof(YYa s cont(strlit "masked")(strlit "to_address_masked")args ev 0 bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Ev At Ix)as Iz.
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(L0:lookup_code(code s)(strlit "to_address_masked")vs=Some(p,(ls,rt)))by(now rewrite(proj1 M)).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L0)as ->.
destruct(Ywr(set_locals ls(dec_clock s))z ev v(proj1 M)Ev ltac:(lia)Body)as(Gl & Mem).
assert(Header:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Mem;left;rewrite Yq by lia;lia).
split;[|exact(lookup_handles_data cont z bs pl rows n bo arr tx log builder msg fence first Iz eq_refl eq_refl eq_refl)].
split;[unfold YD;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold Ybd;rewrite Gl;exact Empty|]]].
destruct St as(base & sp & cap & fp & top & P & H & C & Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
Qed.
End Qdps.

Module QL9.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QdN QO3 QQX Qcf.
Import Qd1 Qar Qeg QV7.
Import Qm4 Qav5 QyH.
Import QQy Qrq Qbh Qvf QdX QbXv.
Import Qdps.
Import Qbe QHg.
Fixpoint leading_pops(p:prog 64):N :=
match p with DecCall _ _ f _ q=>match Yrh f with Some cost=>cost+leading_pops q|None=>0 end
|Seq a q=>if arithmetic_read_only(arithmetic_reader 3)a then leading_pops q else 0
|Dec _ _ _ q=>leading_pops q
| _=>0 end.
Lemma Yc1L {F}(s:state 64 F)ev:Yge s ev ->YahW s ev.
Proof. intros(base & h & cap & fp & top & _ & H & C & Le & Sz & _);unfold YahW,Ybh;rewrite H,C;cbn;lia. Qed.
Section Prefix.
Context {F:Type}(ev rec bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Definition P(s:state 64 F):=Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first.
Lemma Yg6Y p:forall(s t:state 64 F)r,mapped s ->YG ev ->P s ->Ybh s ev 16<leading_pops p ->
evaluate(p,s)=(r,t) ->Yaf r ->P t.
Proof.
induction p;intros st t r M Fr Live Short E Flow;try solve[change(Ybh st ev 16<0)in Short;lia].
{ lazymatch type of E with evaluate(Dec _ _ ?expr ?q,_)=_ =>
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st expr)as[v|]eqn:Read in E;[|injection E as <- <-;contradiction];
destruct(bool_decide _)in E;[|injection E as <- <-;contradiction];
lazymatch type of E with context[evaluate(q,?entry)]=>set(en:=entry)in E end;
destruct(evaluate(q,en))as[o last]eqn:Tail in E;injection E as <- <-;
pose proof(IHp en last o M Fr(Yjw st en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Short Tail Flow)as Out;
match goal with |- P ?dst=>exact(Yjw last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Out)end end. }
{ lazymatch type of E with evaluate(Seq ?a ?b,_)=_=>
cbn[leading_pops]in Short;destruct(arithmetic_read_only(arithmetic_reader 3)a)eqn:R in Short;[|lia];
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
destruct(evaluate(a,st))as[o u]eqn:A in E;
pose proof(Ydf _(YbP 3)a R st u o(proj1 M)A)as Same;
pose proof(YP _ _ _ _ A M)as Mu;
pose proof(YaHP st u ev rec bs pl rows n bo arr tx log builder msg fence first Same ltac:(now rewrite(proj2 Mu),(proj2 M)) (evaluated_byte_order _ _ _ _ A)Live)as Lu;
assert(H:Ybh u ev 16=Ybh st ev 16)by(unfold Ybh,Yj;now rewrite(f_equal fst Same:memory u=memory st));
destruct o;[injection E as <- <-;exact Lu|apply(IHp2 u t r Mu Fr Lu ltac:(lia)E Flow)]end. }
cbn[leading_pops]in Short;destruct(Yrh m0)as[cost|]eqn:Price in Short;[|lia].
set(site:=DecCall m s m0 l p).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[body0[ls rt]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock st=?0)eqn:Clock in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body0,set_locals ls(dec_clock st)))as[o u]eqn:Body.
assert(Entry:QJ.entry_call st m0 l body0 ls rt)by(exists vs;auto).
assert(Kept:Yaf o ->P u).
{ exact(YjR7 site st ev rec bs pl rows n bo arr tx log builder msg fence first m0 l cost Price M Fr(conj eq_refl eq_refl)body0 ls rt o u Live Entry Body). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
set(cont:=set_var m v(set_locals(locals st)u)).
assert(At:Yw5 st cont m m0 l)by(exists vs,body0,ls,rt,v,u;auto).
destruct(YctN st cont m m0 l ev cost Price M Fr(proj1(proj1 Live)) (Yc1L st ev(proj2(proj2(proj2(proj1 Live)))))At)as(_ & _ & Height & _).
change(evaluate(p,cont))with(evaluate(p,set_var m v(set_locals(locals st)u)))in E;fold cont in E.
destruct(evaluate(p,cont))as[o last]eqn:Tail in E;injection E as <- <-.
assert(Next:P cont)by(exact(Yjw u cont ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl(Kept Logic.I))).
pose proof(IHp cont last o(YP _ _ _ _ Body M)Fr Next ltac:(lia)Tail Flow)as Last.
match goal with |- P ?dst=>exact(Yjw last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Last)end.
- injection E as <- <-;match goal with |- P ?dst=>exact(Yjw u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl(Kept Flow))end.
Qed.
End Prefix.
End QL9.

Module Qdpt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qm4 Ql3.
Lemma Yjaj {F}(s t:state 64 F)ev rec a e r bs pl rows n bo arr tx log builder msg fence first:
YG ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Store a e,s)=(r,t) ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Fr A Width((V & C & B & Stack) & G)E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YKr a e s t r(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Read;destruct(Width v Read)as(w & ->);cbn;lia)E)as(Gl & Keep).
split.
{ split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Fields);exists base,h,cap,fp,top;unfold Yj in *;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
pose proof(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
apply(YQG s t bs pl rows n bo arr tx log builder msg fence first G);try assumption.
- intros;now rewrite Gl.
- intros;apply Keep;left;rewrite Off by lia;lia.
Qed.
End Qdpt.

Module Qcsk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw QIS Qa7 QlM.
Import QdS QHe QiG QhI QGC QdX QaJ QaC Qbc.
Import asm.
Import lemmas.
Import Qeg QdN Qafd.
Import Qauj QauR Qauk Qd1 QRT Qbz Qax QasH QbV.
Definition jump_body(conditional:bool):prog 64:=Yh(if conditional then guestFn_op_jumpi else guestFn_op_jump).
Definition jump_dest_write(p:prog 64):bool:=match p with panLang.Store addr(RField 0(Var Local k))=>
match frame_offset addr with Some w=>bool_decide(w=n2w 0) && bool_decide(k=strlit "dest")|_=>false end|_=>false end.
Definition jump_dest_helpers:=Ydv(map strlit["stack_pop";"charge_gas";"is_valid_jumpdest";"pc_add";"u256_is_zero"]).
Example jump_helpers_exclude_dest:forallb(YaE jump_dest_write jump_dest_helpers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example jump_scoped_dest conditional:projection_store_scope jump_dest_write jump_dest_helpers FEMPTY(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Example jump_checked_dest conditional:YeM(fun q=>jump_dest_write q ||Yd9(effect_function YcE 2)q)(YDL(effect_function YcE 2))(jump_body conditional)=true.
Proof. destruct conditional;vm_compute;reflexivity. Qed.
Lemma jump_mark_shape p:jump_dest_write p=true ->p=panLang.Store(Yfl(strlit "ev")0)(RField 0(Var Local(strlit "dest"))).
Proof.
destruct p;cbn[jump_dest_write];try discriminate.
lazymatch goal with |-context[match ?e with _=>_ end]=>destruct e end;try discriminate.
repeat first[match goal with |-context[match ?v with _=>_ end]=>destruct v eqn:? end|discriminate];intro H;apply andb_true_iff in H as(W & D);apply bool_decide_spec in W,D;subst.
match goal with A:frame_offset _=Some _ |- _=>unfold frame_offset in A;
repeat first[discriminate A|match type of A with context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:K in A;[apply bool_decide_spec in K;subst|discriminate A]end|match type of A with context[match ?x with _=>_ end]=>destruct x end];injection A as ->;reflexivity end.
Qed.
Import Qm4 Qdpt QbXv.
Theorem YgeC {F} conditional(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(jump_body conditional,s)=(r,t) ->YaU r ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr L Run Flow.
refine(YfCf _ s ev rec bs pl rows n bo arr tx log builder msg fence first jump_dest_write 2 M Fr _ _(jump_checked_dest conditional)s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(Yjaj x y ev rec _ _ res bs pl rows n bo arr tx log builder msg fence first Fr(Ydy x _ ev 0 Ev)_ Live E).
exact(YbyH jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Ch).
Qed.
End Qcsk.

Module QalE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Qf8 Q4A QbX Qaz.
Import QA0 Qbn.
Import QbQ QmT Q9M.
Import QfY QPP Qgr QcD.
Import Qar Qbm QxQ.
Import Qa4 Qsz Qcd QaA.
Import QYO Q39.
Import QrT.
Import Qjc QbW Ql2 QPs QxW QeE.
Import Qg6 Qbb.
Import QKh.
Import Qii Qmy Qa9 Qb5.
Import QeR QW9.
Import QaG Qgf Qhk Qaaf QbA.
Import QbaM QaHn.
Import QaZQ QdN Qbf QdO.
Lemma YeHm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
Yo s hp ->Yo t hp ->Yee s bs pl rows n bo arr tx log builder msg fence first ->
(forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
Yee t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Pin P((Rt & Cache & Idx) & Handles)Keys D B Keep.
pose proof Rt as(h & _ & _ & _ & H & Al & Lim & _ & _ & _ & Top & End & _).
unfold Yo in H;rewrite Pin in H;injection H as <-.
split;[split;[apply(YTM s t bs pl rows n bo arr tx log builder msg fence first hp hp Rt Pin P Al(conj(N.le_refl _)Lim));try assumption;apply Keys;cbn;auto|eapply(YcgS s t bs pl rows n bo arr tx log builder msg fence first hp hp);try eassumption;[apply N.le_refl|intros;now apply Keep]]|].
assert(Slots:forall j,j+8<=176 ->Y8(memory t)msg j=Y8(memory s)msg j).
{ intros j Off;unfold Y8;rewrite Keep;[reflexivity|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
unfold ordered_message_handles in *;rewrite !Slots by lia;exact Handles.
Qed.
End QalE.

Module Qdpu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.


Import Qeg QdN Qbf Qtv QaG QgW Qcj.
Import QuB.
Example calldata_end_checked:Yd9(effect_function YcE 2)Yacl=true.
Proof. vm_compute;reflexivity. Qed.
Import Qm4 QalE Qgf.
Theorem YhT6 {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yafn,s)=(r,t) ->Yaf r ->
Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Good;pose proof Live as((V & C & B & Stack) & Ix).
pose proof Ix as((G & _) & _).
pose proof G as(hp & old & fresh & warm & Hp & Al & Hi & _).
assert(Buf:exists(x last:state 64 F),be x=be s /\mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\
w2n hp+32<=w2n Yy /\evaluate(Ya2K,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdlG s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdlF s t hp ex M Hp Hi Run)]. }
destruct Buf as(x & last & Bx & Mx & Mem & Gx & Mk & Tmp & Fit & Buf & End).
assert(Tail:exists u z,be u=be x /\mapped u /\globals u=globals x |+ (strlit "heap_ptr",ValWord hp) /\YdA x u(w2n hp)32 /\evaluate(Yacl,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdlI x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdlH x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u & z & Bu & Mu & Gu & Outside & Tail & Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low & Top & _);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Fit;lia. }
assert(Lu:Yd0 u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ split.
{ split;[unfold YD;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybd in *;now rewrite Gl|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
apply(YeHm s u bs pl rows n bo arr tx log builder msg fence first hp Hp);[unfold Yo;now rewrite Gl|exact Ix|intros;now rewrite Gl|now rewrite(proj2 Mu),(proj2 M)|congruence|intros addr Bound;rewrite Outside by(left;exact Bound);now rewrite Mem]. }
pose proof(Yqa Yacl u z ev rec 2 r bs pl rows n bo arr tx log builder msg fence first calldata_end_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good || contradiction))as Lz.
apply(YaHP z t ev rec bs pl rows n bo arr tx log builder msg fence first(eq_trans End Last));[rewrite(proj2(YP _ _ _ _ Run M)),(proj2(YP _ _ _ _ Tail Mu));reflexivity|rewrite(evaluated_byte_order _ _ _ _ Run),(evaluated_byte_order _ _ _ _ Tail);congruence|exact Lz].
Qed.
End Qdpu.

Module Qcsl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.


Import Qeg QdN Qbf Qtv QaG QgW Qcj.
Import QuB.
Import QaY Qaf2 Qauk QahS QOh Qd1 Ql4.
Local Definition chosen_calldata(p:prog 64):bool:=if classical_dec(p=Yafn)then true else false.
Local Definition data_leaf p:=chosen_calldata p ||Yd9(effect_function YcE 2)p.
Local Definition data_call:=YDL(effect_function YcE 2).
Lemma calldata_load_checked:YeM data_leaf data_call(Yh guestFn_op_calldataload)=true.
Proof.
cbn[Yh guestFn_op_calldataload body];apply YdmC;[vm_compute;reflexivity|apply YfCz].
- apply YbD2;unfold data_leaf;apply Bool.orb_true_iff;right;vm_compute;reflexivity.
- apply YfB4,YdmC;[vm_compute;reflexivity|].
change(YeM data_leaf data_call Yafn=true);apply YbD2;unfold data_leaf,chosen_calldata;destruct(classical_dec _);[reflexivity|contradiction].
Qed.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(Yafn,s)<>(None,t).
Proof.
intro E;unfold Yafn in E;cbn[Yh guestFn_op_calldataload body]in E.
destruct(YaFG _ _ _ _ _ s t E)as(vs & p & ls & rt & v & u & z & _ & _ & _ & E1 & _).
destruct(YaFG _ _ _ _ _ _ _ E1)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & z2 & _ & _ & _ & E2 & _).
destruct(Ya3 _ _ _ _ E2)as(mid & _ & E3).
destruct(YaFG _ _ _ _ _ _ _ E3)as(vs3 & p3 & ls3 & rt3 & v3 & u3 & z3 & _ & _ & _ & E4 & _).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(Yctb p eq_refl u z3 E4)end.
Qed.
Import Qm4 Qdpu QbXv.
Theorem YhT0 {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_op_calldataload,s)=(r,t) ->YaU r ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr L Run Flow;set(prog:=Yh guestFn_op_calldataload)in *.
refine(YfCf prog s ev rec bs pl rows n bo arr tx log builder msg fence first chosen_calldata 2 M Fr _ prog calldata_load_checked s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;unfold chosen_calldata in Ch;destruct(classical_dec _)as[->|];[|discriminate].
destruct res as[o|];[|exfalso;exact(calldata_suffix_exits x y E)].
apply(YhT6 x y ev rec(Some o)bs pl rows n bo arr tx log builder msg fence first(path_mapped _ _ _ _ M At)Fr Live E);destruct o;exact Good || contradiction.
Qed.
End Qcsl.

Module QcFa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QdN Qamn Qeg Qcf.
Import QgZ Q5c Qrd QB3.
Import Q2A QbNs Qb8O QGs Qr9.
Import QboX Qcsk Qcsl Qb9e Qcg4 QUS Qm4.
Theorem Yjab {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:
Ybt8 b=true ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yz,s)=(None,t) ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|exact(Yf9i s t ev rec b bs pl rows n bo arr tx log builder msg fence first Old Fetch M Fr Low Gap Live Call)].
apply(YbsM s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=YaY s(n2w b))in *.
pose proof(Yjw s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)as Le.
unfold Yb2T in New;repeat rewrite orb_true_iff in New;destruct New as[[E|E]|E];apply N.eqb_eq in E;subst b.
- apply(YcZl en z(n2w 53)(strlit "op_calldataload")(Yh guestFn_op_calldataload)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code;match goal with |- context[FLOOKUP Yi ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(YhT0 entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(Yjw en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
- apply(YcZl en z(n2w 86)(strlit "op_jump")(jump_body false)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code;match goal with |- context[FLOOKUP Yi ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(YgeC false entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(Yjw en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
- apply(YcZl en z(n2w 87)(strlit "op_jumpi")(jump_body true)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code;match goal with |- context[FLOOKUP Yi ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(YgeC true entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(Yjw en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.
End QcFa.

Module Qqr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QdN Qamn Qeg Qcf.
Import QgZ Q5c Qrd QB3.
Import Q2A QbNs Qb8O QGs Qr9.
Import QboX Qcsk Qcsl Qb9e Qcg4 QUS Qm4.
Import QcFa QbSi QbSk.
Import QL9 Qbh.
Definition YaXt(p:prog 64):option(mlstring*list(exp 64)):=
match p with Seq(panLang.Call(Some(None,None))f args)(panLang.Return(panLang.Const w))=>if bool_decide(w=n2w 0)then Some(f,args)else None|_=>None end.
Lemma YctP p f args:YaXt p=Some(f,args) ->p=Seq(panLang.Call(Some(None,None))f args)(panLang.Return(panLang.Const(n2w 0))).
Proof.
destruct p;cbn[YaXt];try discriminate;destruct p1;try discriminate.
repeat first[discriminate|match goal with |-context[if bool_decide ?Q then _ else _]=>destruct(bool_decide Q)eqn:Z;[apply bool_decide_spec in Z;subst;intros[= <- <-];reflexivity|discriminate]end|match goal with |-context[match ?x with _=>_ end]=>destruct x end].
Qed.
Definition YcQU(p:prog 64):N:=
match YaXt p with Some(f,_)=>match FLOOKUP Yi f with Some(_, (b,_))=>leading_pops b|_=>0 end|_=>0 end.
Lemma YiPe {F}(en z:state 64 F)p ev rec r bs pl rows n bo arr tx log builder msg fence first:
Ybh en ev 16<YcQU p ->mapped en ->YG ev ->Yd0 en ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(p,en)=(r,z) ->Yaf r ->Yd0 z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Short M Fr Live Run Good;unfold YcQU in Short;destruct(YaXt p)as[[f args]|]eqn:Shape;[apply YctP in Shape;subst p|lia].
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn;[|lia].

rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as <- <-;contradiction].
assert(Code:code en=Yi)by exact(proj1 M);pose proof(Yai _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in *.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as <- <-;contradiction. }
assert(Kept:Yaf(Some o) ->Yd0 u ev rec bs pl rows n bo arr tx log builder msg fence first)by(exact(Yg6Y ev rec bs pl rows n bo arr tx log builder msg fence first p entry u _ M Fr(Yjw en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Short Body)).
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction];eapply(Yjw u);[reflexivity|exact(Kept Logic.I)].
- injection Run as <- <-;eapply(Yjw u);[reflexivity|exact(Kept Good)].
Qed.
Fixpoint nested_operand_count(p:prog 64):N:=match p with Dec _ _ _ q=>nested_operand_count q|_=>YcQU p end.
Lemma YiO9 {F}p:forall(en z:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first,
Ybh en ev 16<nested_operand_count p ->mapped en ->YG ev ->Yd0 en ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(p,en)=(r,z) ->Yaf r ->Yd0 z ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
induction p;intros en z ev rec r bs pl rows n bo arr tx log builder msg fence first Short M Fr Live Run Good;
try solve[eapply YiPe;[exact Short|exact M|exact Fr|exact Live|exact Run|exact Good]].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval en e)as[v|]in Run;[|injection Run as <- <-;contradiction];destruct(bool_decide _)in Run;[|injection Run as <- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(entry:=st)in Run end.
destruct(evaluate(p,entry))as[o u]eqn:Tail in Run;injection Run as <- <-.
pose proof(IHp entry u ev rec o bs pl rows n bo arr tx log builder msg fence first Short M Fr(Yjw en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Tail Good)as Out.
eapply(Yjw u);[reflexivity|exact Out].
Qed.
Definition Ytd(op:word 64):N:=
match YfR op dispatcher with Some(_,Some leaf)=>
match YaXt leaf with Some(f,_)=>match FLOOKUP Yi f with
|Some(_,(p,_))=>N.max(leading_pops p)(nested_operand_count p)|_=>0 end|_=>0 end|_=>0 end.
Theorem Yg6X {F}(s t:state 64 F)ev rec op bs pl rows n bo arr tx log builder msg fence first:
Ybh s ev 16<Ytd op ->eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yz,s)=(None,t) ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Short Fetch M Fr Low Gap Live Call;unfold Ytd in Short.
destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:Route;try lia.
destruct(YaXt leaf)as[[f args]|]eqn:Name;[apply YctP in Name;subst leaf|lia].
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn;[|lia].
apply(YbsM s t ev rec op bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Good;set(en:=YaY s op)in *.
destruct(YkK _ _ _ Route en eq_refl)as(_ & Path & _);rewrite Path in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as <- <-;contradiction].
assert(Code:code en=Yi)by exact(proj1 M);pose proof(Yai _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in *.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as <- <-;contradiction. }
assert(Kept:Yaf(Some o) ->Yd0 u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ destruct(N.lt_ge_cases(Ybh s ev 16)(leading_pops p))as[Direct|Rest].
- exact(Yg6Y ev rec bs pl rows n bo arr tx log builder msg fence first p entry u _ M Fr(Yjw s entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Direct Body).
- assert(Forward:Ybh s ev 16<nested_operand_count p)by lia;exact(YiO9 p entry u ev rec _ bs pl rows n bo arr tx log builder msg fence first Forward M Fr(Yjw s entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Body). }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction];eapply(Yjw u);[reflexivity|exact(Kept Logic.I)].
- injection Run as <- <-;eapply(Yjw u);[reflexivity|exact(Kept Good)].
Qed.
End Qqr.

Module QbGk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QL9 Qqr Qcf QQy Qrq Qbh QQ QG Qac Qbe Qag QJ Qaf QT QN Qaa QZ Qap QaV Qbp Qrd QaK Qam Qd6 QdX Qvf Qao QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher.
Section Prefix.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya0 s ev rec.
Hypothesis Data:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis Calls:forall site s f args cost,Yrh f=Some cost ->mapped s ->YG ev ->YJ site f args ->
forall p ls rt r z,P s ->QJ.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->P z.
Local Lemma Same(s t:state 64 F):Yl t=Yl s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal(@Yx F)E)). Qed.
Lemma Ygui p:forall(s t:state 64 F)r,mapped s ->YG ev ->P s ->Ybh s ev 16<leading_pops p ->
evaluate(p,s)=(r,t) ->Yaf r ->P t.
Proof.
induction p;intros st t r M Fr Live Short E Flow;try solve[change(Ybh st ev 16<0)in Short;lia].
{ lazymatch type of E with evaluate(Dec _ _ ?expr ?q,_)=_ =>
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st expr)as[v|]eqn:Read in E;[|injection E as <- <-;contradiction];
destruct(bool_decide _)in E;[|injection E as <- <-;contradiction];
lazymatch type of E with context[evaluate(q,?entry)]=>set(en:=entry)in E end;
destruct(evaluate(q,en))as[o last]eqn:Tail in E;injection E as <- <-;
pose proof(IHp en last o M Fr(Same st en eq_refl Live)Short Tail Flow)as Out;
match goal with |- P ?dst=>exact(Same last dst eq_refl Out)end end. }
{ lazymatch type of E with evaluate(Seq ?a ?b,_)=_=>
cbn[leading_pops]in Short;destruct(arithmetic_read_only(arithmetic_reader 3)a)eqn:R in Short;[|lia];
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;
destruct(evaluate(a,st))as[o u]eqn:A in E;
pose proof(Ydf _(YbP 3)a R st u o(proj1 M)A)as Eq;
pose proof(YP _ _ _ _ A M)as Mu;
pose proof(Data st u Eq Live)as Lu;
assert(H:Ybh u ev 16=Ybh st ev 16)by(unfold Ybh,Yj;now rewrite(f_equal fst Eq:memory u=memory st));
destruct o;[injection E as <- <-;exact Lu|apply(IHp2 u t r Mu Fr Lu ltac:(lia)E Flow)]end. }
cbn[leading_pops]in Short;destruct(Yrh m0)as[cost|]eqn:Price in Short;[|lia].
set(site:=DecCall m s m0 l p).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in E;[|injection E as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[body0[ls rt]]|]eqn:L;[|injection E as <- <-;contradiction].
destruct(clock st=?0)eqn:Clock in E;[injection E as <- <-;contradiction|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(body0,set_locals ls(dec_clock st)))as[o u]eqn:Body.
assert(Entry:QJ.entry_call st m0 l body0 ls rt)by(exists vs;auto).
assert(Kept:Yaf o ->P u).
{ exact(Calls site st m0 l cost Price M Fr(conj eq_refl eq_refl)body0 ls rt o u Live Entry Body). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as <- <-;contradiction].
- destruct(_ && _)%bool in E;[|injection E as <- <-;contradiction].
set(cont:=set_var m v(set_locals(locals st)u)).
assert(At:Yw5 st cont m m0 l)by(exists vs,body0,ls,rt,v,u;auto).
destruct(YctN st cont m m0 l ev cost Price M Fr(proj1(Stack st Live)) (Yc1L st ev(proj2(proj2(proj2(Stack st Live)))))At)as(_ & _ & Height & _).
change(evaluate(p,cont))with(evaluate(p,set_var m v(set_locals(locals st)u)))in E;fold cont in E.
destruct(evaluate(p,cont))as[o last]eqn:Tail in E;injection E as <- <-.
assert(Next:P cont)by(exact(Same u cont eq_refl(Kept Logic.I))).
pose proof(IHp cont last o(YP _ _ _ _ Body M)Fr Next ltac:(lia)Tail Flow)as Last.
match goal with |- P ?dst=>exact(Same last dst eq_refl Last)end.
- injection E as <- <-;match goal with |- P ?dst=>exact(Same u dst eq_refl(Kept Flow))end.
Qed.
Lemma YiPb(en z:state 64 F)p r:
Ybh en ev 16<YcQU p ->mapped en ->YG ev ->P en ->
evaluate(p,en)=(r,z) ->Yaf r ->P z.
Proof.
intros Short M Fr Live Run Good;unfold YcQU in Short;destruct(YaXt p)as[[f args]|]eqn:Shape;[apply YctP in Shape;subst p|lia].
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn;[|lia].

rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as <- <-;contradiction].
assert(Code:code en=Yi)by exact(proj1 M);pose proof(Yai _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock en=?0)in Run;[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock en))in *.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as <- <-;contradiction. }
assert(Kept:Yaf(Some o) ->P u)by(exact(Ygui p entry u _ M Fr(Same en entry eq_refl Live)Short Body)).
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction];eapply(Same u);[reflexivity|exact(Kept Logic.I)].
- injection Run as <- <-;eapply(Same u);[reflexivity|exact(Kept Good)].
Qed.
Lemma YiPc p:forall(en z:state 64 F)r,
Ybh en ev 16<nested_operand_count p ->mapped en ->YG ev ->P en ->
evaluate(p,en)=(r,z) ->Yaf r ->P z.
Proof.
induction p;intros en z r Short M Fr Live Run Good;
try solve[eapply YiPb;[exact Short|exact M|exact Fr|exact Live|exact Run|exact Good]].
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval en e)as[v|]in Run;[|injection Run as <- <-;contradiction];destruct(bool_decide _)in Run;[|injection Run as <- <-;contradiction].
lazymatch type of Run with context[evaluate(p,?st)]=>set(entry:=st)in Run end.
destruct(evaluate(p,entry))as[o u]eqn:Tail in Run;injection Run as <- <-.
pose proof(IHp entry u o Short M Fr(Same en entry eq_refl Live)Tail Good)as Out.
eapply(Same u);[reflexivity|exact Out].
Qed.
Theorem Yby6(s t:state 64 F)op r:
Ybh s ev 16<Ytd op ->Ya s(strlit "op")op ->mapped s ->YG ev ->P s ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->P t.
Proof.
intros Short Op M Fr Live Run Good;unfold Ytd in Short.
destruct(YfR op dispatcher)as[[cost[leaf|]]|]eqn:Route;try lia.
destruct(YaXt leaf)as[[f args]|]eqn:Name;[apply YctP in Name;subst leaf|lia].
destruct(FLOOKUP Yi f)as[[params[p sh]]|]eqn:Fn;[|lia].
destruct(YkK _ _ _ Route s Op)as(_ & Path & _);rewrite Path in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args in Run;[|injection Run as <- <-;contradiction].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:Look in Run;[|injection Run as <- <-;contradiction].
assert(Code:code s=Yi)by exact(proj1 M);pose proof(Yai _ _ _ _ _ _ _ _ _ Code Fn Look)as ->.
destruct(clock s=?0)in Run;[injection Run as <- <-;contradiction|];rewrite fix_clock_evaluate in Run.
set(entry:=set_locals ls(dec_clock s))in *.
destruct(evaluate(p,entry))as[[o|]u]eqn:Body in Run.
2:{ injection Run as <- <-;contradiction. }
assert(Kept:Yaf(Some o) ->P u).
{ destruct(N.lt_ge_cases(Ybh s ev 16)(leading_pops p))as[Direct|Rest].
- exact(Ygui p entry u _ M Fr(Same s entry eq_refl Live)Direct Body).
- assert(Forward:Ybh s ev 16<nested_operand_count p)by lia;exact(YiPc p entry u _ Forward M Fr(Same s entry eq_refl Live)Body). }
destruct o;try solve[injection Run as <- <-;contradiction].
- destruct(negb _)in Run;[injection Run as <- <-;contradiction|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as <- <-;[|contradiction];eapply(Same u);[reflexivity|exact(Kept Logic.I)].
- injection Run as <- <-;eapply(Same u);[reflexivity|exact(Kept Good)].
Qed.
End Prefix.
End QbGk.

Module Qkf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QmC QlM.
Import QdN QO3 QQX Qcf.
Import Qd1 Qbe Qar Qeg QV7.
Import Qm4 Qav5 QyH.
Import QQy Qrq Qbh Qvf QdX QbXv.
Import Qj6 Qpp QSV Ql3 Qh1 Qgf.
Import QbGk QBl QUY QLs Qni Qqr QjF.
Lemma YbKQ {F}(origin:state 64 F)(site:prog 64)(s:state 64 F)ev rec f args cost:
Yrh f=Some cost ->mapped s ->YG ev ->YJ site f args ->
forall p ls rt r z,YOH origin s ev rec ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,z) ->Yaf r ->
YOH origin z ev rec.
Proof.
intros Price M Fr Here p ls rt r z Live Entry Body Good.
unfold Yrh in Price;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;exact(YCm site s origin ev rec M Fr site(strlit "stack_pop")args eq_refl Here s p ls rt r z(reached_root _ _)Live Entry Body Good).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
pose proof Entry as(vs & Args & Look & _);rewrite(proj1 M)in Look.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Look(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
destruct Live as((Ev & Cur & Empty & St) & Keys & Words).
assert(Roof:w2n ev+280<=dimword 64)by(destruct Fr as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(L0:lookup_code(code s)(strlit "to_address_masked")vs=Some(p,(ls,rt)))by(now rewrite(proj1 M)).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L0)as ->.
destruct(Ywr(set_locals ls(dec_clock s))z ev v(proj1 M)Ev ltac:(lia)Body)as(Gl & Mem).
assert(Header:forall i,i<=232 ->Yj z ev i=Yj s ev i)by(intros;unfold Yj;apply Mem;left;rewrite Yq by lia;lia).
split.
2:{ split;[intros k In;rewrite Gl;exact(Keys k In)|intros a Low;rewrite Mem;[exact(Words a Low)|left;pose proof(proj1 Fr);lia]]. }
split;[unfold YD;rewrite Gl;exact Ev|split;[rewrite Gl;exact Cur|split;[unfold Ybd;rewrite Gl;exact Empty|]]].
destruct St as(base & sp & cap & fp & top & P & H & C & Rest);exists base,sp,cap,fp,top;rewrite !Header by lia;rewrite Gl;auto.
Qed.

Definition Ytl {F}(s:state 64 F)(op:word 8):=
exists ev,YD s ev /\Ybh s ev 16<Ytd(w2w op).
Theorem YcaU {F}(s t:state 64 F)ev rec(op:word 8):
Ytl s op ->eval s Yan=Some(ValWord(w2w op)) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros(other & Active & Short)Fetch M Fr Low Gap St.
unfold YD in Active;rewrite(proj1 St)in Active;injection Active as <-.
apply(YcOF s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=YaY s(w2w op))in *.
refine(Yby6 ev rec(fun x=>YOH s x ev rec) (fun x H=>proj1 H)
(fun x y=>Yaps s x y ev rec)_ en z(w2w op)r Short eq_refl M Fr
(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Run Good).
intros site x;exact(YbKQ s site x ev rec).
Qed.
End Qkf.

Module QbCV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QjF QaA QcP Qbo QQ Qah ProtectedGlobal QbU Qad Qae Qaa.
Import QdO QfF.
Import Qak QeN QiY Qjt QjE QdS QY QZ.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 QaV Qab Qhw QeT Qaf.
Import Qd6 Qjg QeO QbF QaK Qkt QaH Qay Qbr Qag.
Import Qi6 QjP QdX Qh9.
Local Opaque Yi guestAst evaluate dispatcher.
Import QzF.
Import QdN Qamn Qeg Qcf.
Import QgZ Q5c Qrd QB3.
Import Q2A QbNs Qb8O QGs Qr9.
Import QboX Qcsk Qcsl Qb9e Qcg4 QUS Qm4.
Import QcFa QbSi QbSk.
Definition Ya37 b:=((b=?231)||(b=?232))||Yb2T b.
Theorem YfWA {F}(s t:state 64 F)ev rec b bs pl rows n bo arr tx log builder msg fence first:
Ya37 b=true ->eval s Yan=Some(ValWord(n2w b)) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yz,s)=(None,t) ->Yd0 t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C Fetch M Fr Low Gap Live Call;apply orb_true_iff in C as[New|Old];[|apply(Yjab s t ev rec b bs pl rows n bo arr tx log builder msg fence first ltac:(unfold Ybt8;now rewrite Old)Fetch M Fr Low Gap Live Call)].
apply(YbsM s t ev rec(n2w b)bs pl rows n bo arr tx log builder msg fence first Fetch M Fr Low Gap Live);[|exact Call].
intros z r Run Flow;set(en:=YaY s(n2w b))in *.
pose proof(Yjw s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)as Le.
apply orb_true_iff in New as[Sw|Ex];[apply N.eqb_eq in Sw|apply N.eqb_eq in Ex];subst b.
- apply(YcZl en z(n2w 231)(strlit "op_swapn")(Yh guestFn_op_swapn)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code;match goal with |- context[FLOOKUP Yi ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(YjRg entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(Yjw en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
- apply(YcZl en z(n2w 232)(strlit "op_exchange")(Yh guestFn_op_exchange)ev rec r bs pl rows n bo arr tx log builder msg fence first);try exact Run;try exact Flow;try exact M;try exact Le.
+ vm_compute;eexists;reflexivity.
+ unfold lookup_code;match goal with |- context[FLOOKUP Yi ?f] => match goal with |- _=Some(?p,_) => assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end.
match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
+ reflexivity.
+ intros u result Body Good;set(entry:=set_locals FEMPTY(dec_clock en))in *;apply(YjQ8 entry u ev rec result bs pl rows n bo arr tx log builder msg fence first M Fr(Yjw en entry ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Le)Body);destruct result as[[| | | |v|tag ex|evt]|];exact Good || contradiction.
Qed.
End QbCV.

Module QbNZ.
Import Base.
Import words.
Import Qqr QbCV Qr9 Qbp.
Open Scope N_scope.
 
Definition check_operands:list nat:=
[4;5;6;7;8;9;32;49;55;57;59;60;62;63;64;71;74;81;82;83;84;85;92;93;94;
160;161;162;163;164;231;232;240;241;242;243;244;245;250;253;255]%nat.
Definition YfS7(b:N):bool:=
if List.existsb(Nat.eqb(N.to_nat b))check_operands then
(0 <? Ytd(n2w b)) || Ya37 b || (b=?71) || (b=?74)
else Ya37 b || Y9n b.
Example empty_operand_alphabet:forallb(fun i=>YfS7(N.of_nat i))YyO=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfTc(b:word 8):Ytd(w2w b)=0 ->Ya37(w2n b)=false ->
Y9n(w2n b)=false ->w2n b=71 \/ w2n b=74.
Proof.
intros P E S;pose proof empty_operand_alphabet as All.
apply forallb_forall with(x:=N.to_nat(w2n b))in All.
- rewrite N2Nat.id in All;unfold YfS7 in All;change(Ytd(n2w(w2n b))=0)in P;rewrite P,E,S in All.
destruct(List.existsb _ _)in All;[|discriminate All].
cbn in All;apply orb_true_iff in All as[A|B];[left|right];now apply N.eqb_eq.
- unfold YyO;apply in_seq;pose proof(w2n_lt b)as B;change(w2n b<256)in B;lia.
Qed.
End QbNZ.

Module QcO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import Qcf Qni Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x QBL.
Definition Yce {F}(s:state 64 F):=exists ev rec,YG ev /\scratchStart<=w2n rec /\w2n rec+104<=w2n ev /\Ya0 s ev rec.
Definition Yabi(op:word 8):=YvU YcE 3(w2w op)=true \/95<=w2n op<=127 \/144<=w2n op<=159 \/w2n op=53 \/ (exists conditional,w2n op=YED conditional) \/exists exchange,w2n op=YJL exchange.
Import QQl Qak QUY Que Qac3 QacE.
Definition YtJ {F}(s:state 64 F)(op:word 8):=
(YdRg(w2w op)=true /\eval s(Ya7(strlit "ev")16)=Some(ValWord(n2w 0))) \/
(List.In(w2n op)Yfau /\exists owner msg flag,YdaJ s owner msg flag).
Import Qkf.
Definition Yer {F}(s:state 64 F)(op:word 8):=Yabi op \/YtJ s op \/Ytl s op.

Import QbNZ QbCV Qqr Qr9 Qx9 QboX Qbh.
Theorem YbAE {F}(s:state 64 F)(op:word 8)ev:
~Yer s op ->YD s ev ->
Ytd(w2w op)<=Ybh s ev 16 /\
(Ybh s ev 16=0 ->List.In(w2n op)[71;74]).
Proof.
intros No Ev.
assert(Enough:Ytd(w2w op)<=Ybh s ev 16).
{ apply N.nlt_ge;intro Short;apply No;right;right;exists ev;auto. }
split;[exact Enough|intro Zero].
assert(P:Ytd(w2w op)=0)by lia.
destruct(Ya37(w2n op))eqn:E.
- unfold Ya37,Yb2T in E.
repeat rewrite orb_true_iff in E;repeat rewrite N.eqb_eq in E.
exfalso;apply No;left;unfold Yabi.
destruct E as[[A|A]|[[A|A]|A]].
+ right;right;right;right;right;exists false;exact A.
+ right;right;right;right;right;exists true;exact A.
+ right;right;right;left;exact A.
+ right;right;right;right;left;exists false;exact A.
+ right;right;right;right;left;exists true;exact A.
- destruct(Y9n(w2n op))eqn:S.
+ exfalso;apply No;left;unfold Y9n,YaJl in S.
repeat rewrite orb_true_iff in S;repeat rewrite andb_true_iff in S;repeat rewrite N.leb_le in S.
destruct S as[Swap|[Push|Static]];unfold Yabi;tauto.
+ destruct(YfTc op P E S)as[A|A];cbn;auto.
Qed.

Lemma YbYd {F}(s t:state 64 F)ev rec(op:word 8):
YtJ s op ->eval s Yan=Some(ValWord(w2w op)) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 s ev rec ->
evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Check Fetch M Fr Low Gap St.
apply(YcOF s t ev rec(w2w op)Fetch M Fr Low Gap St).
intros z r Run Good.
assert(Same:Yl z=Yl s).
{ destruct Check as[(Pop & Zero)|(Byte & owner & msg & flag & Static)].
- exact(YdRf(YaY s(w2w op))z(w2w op)r Pop eq_refl(proj1 M)Zero Run).
- exact(proj2(YdaK(w2n op)(YaY s(w2w op))z owner msg flag r Byte eq_refl(proj1 M)Static Run Good)). }
apply(Yaps s s z ev rec);[exact(f_equal(@Yx F)Same)|].
exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))).
Qed.

Theorem YEK {F}(a out:state 64 F)ev rec hp(op:word 8):
Yer a op ->eval a Yan=Some(ValWord(w2w op)) ->mapped a ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya0 a ev rec ->Yo a hp ->w2n hp<=w2n Yy ->
evaluate(Yz,a)=(None,out) ->
Ya0 out ev rec /\(forall k,List.In k Yie ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\
forall p,w2n p+8<=w2n hp ->memory out p=memory a p.
Proof.
intros Test Fetch Ma Fr Low Gap St H Max Body.
destruct Test as[[Static|[Range|[Range|[Data|[(conditional & Byte)|(exchange & Byte)]]]]]|[Early|Short]].
- destruct(YliX a out ev rec(w2w op)3 Static Fetch Ma Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yy)with scratchStart in Max;lia]].
- exact(Yklb a out ev rec hp(w2n op)Range Fetch Ma Fr Low Gap St H Max Body).
- destruct(YlrI a out ev rec(w2n op)Range Fetch Ma
Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yy)with scratchStart in Max;lia]].
- change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Data in Fetch.
exact(YhTY a out ev rec hp Fetch Ma Fr Low Gap St H Max Body).
- change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(YjlT conditional a out ev rec Fetch Ma
Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yy)with scratchStart in Max;lia]].
- change(eval a Yan=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Byte in Fetch.
destruct(YiHo exchange a out ev rec Fetch Ma Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yy)with scratchStart in Max;lia]].
- destruct(YbYd a out ev rec op Early Fetch Ma
Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yy)with scratchStart in Max;lia]].
- destruct(YcaU a out ev rec op Short Fetch Ma Fr Low Gap St Body)as(S & K & W).
split;[exact S|split;[exact K|intros p Fit;apply W;change(w2n Yy)with scratchStart in Max;lia]].
Qed.

Theorem Yj9S {F}(s t:state 64 F)rv lower(G:state 64 F->Prop):
let L:=fun u=>G u /\Yce u in
mapped s ->L s ->(forall x y,Yl y=Yl x ->G x ->G y) ->
(forall x,G x ->exists hp,Yo x hp /\w2n hp<=w2n Yy) ->
(forall x y hp,reached driver s Yz x ->evaluate(Yz,x)=(None,y) ->Yo x hp ->
(forall k,List.In k Yie ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall a,w2n a+8<=w2n hp ->memory y a=memory x a) ->G x ->G y) ->
(forall a b,reached driver s Ybv a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybv,a)=(None,b) ->
lower<=clock b ->L a ->G b /\(Ya b(strlit "go")(n2w 0) \/L b)) ->
(forall a b(op:word 8),reached driver s Yz a ->eval a Yan=Some(ValWord(w2w op)) ->
~Yer a op ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->L a ->L b) ->
evaluate(driver,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->G t.
Proof.
intros L M Start Gf Heap Transfer Finish Other Run Limit.
assert(Lf:forall x y:state 64 F,Yl y=Yl x ->L x ->L y).
{ intros x y E(R & ev & rec & Fr & Low & Gap & Stack);split;[exact(Gf x y E R)|exists ev,rec;split;[exact Fr|split;[exact Low|split;[exact Gap|change(Ya0(Yl y)ev rec);now rewrite E]]]]. }
apply(YfRX L G s t rv lower Lf Gf Start(proj1 Start));[|exact Run|exact Limit].
intros x y j At Iter Work Time Before.
destruct(Ya5x driver s x y(YN _ _(proj1 M)_ _ At)At Iter)as[(mid & fin & Site & _ & Done & Frame & End & ->)|(pc & out & Site & Body & ->)].
- destruct(Finish _ _ Site Done End Time(Lf _ _ Frame Before))as(R & [Stop|Next]);split;try solve[eapply(Gf fin);[reflexivity|exact R]].
+ intro On;destruct(YeF _ On)as(w & Guard & Pos & _).
pose proof(YcI x fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yap eval]in Guard;rewrite Go in Guard;injection Guard as <-;contradiction Pos;reflexivity.
+ intros _;eapply(Lf fin);[reflexivity|exact Next].
- set(a:=Ybj(Ya2 x)pc)in *.
pose proof(Lf x a eq_refl Before)as La;destruct(YQv a out Body)as(op & Fetch).
assert(Next:L out).
{ destruct(classic(Yer a op))as[Test|No];[|exact(Other a out op Site Fetch No Body Time La)].
destruct La as(Ga & ev & rec & Fr & Low & Gap & St). destruct(Heap a Ga)as(hp & H & Max).
assert(Lift:Ya0 out ev rec /\(forall k,List.In k Yie ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) /\forall p,w2n p+8<=w2n hp ->memory out p=memory a p).
{ exact(YEK a out ev rec hp op Test Fetch(path_mapped _ _ _ _ M Site)Fr Low Gap St H Max Body). }
destruct Lift as(S & K & W);split;[exact(Transfer a out hp Site Body H K W Ga)|exists ev,rec;auto]. }
split;[eapply(Gf out);[reflexivity|exact(proj1 Next)]|intros _;eapply(Lf out);[reflexivity|exact Next]].
Qed.
End QcO.

Module Q4M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf Qaa QiH Qbj Qa1 Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qab Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import Parameters.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Section RegisteredFinish.
Context {F:Type}(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(@Ybr F s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition Yas4(s t:state 64 F):=reg s ->reg t /\forall a,watch a ->memory t a=memory s a.
Lemma YdTx(s t:state 64 F):mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->
evaluate(YoH,s)=(None,t) ->Yas4 s t.
Proof.
intros M Owned Room Run Reg;pose proof(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keys:forall k,keeps_key k(fun _=>false)YoH=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Q;refine(Yao k(fun _=>false)_(YoH,s)(proj1 M)Q _ _ Run).
apply forallb_forall;intros item _;reflexivity. }
pose proof(YMG _ _ Run)as Mem;split;[|intros;now rewrite Mem].
pose proof(proj1 Reg)as(hp & os & fs & warm & Ptr & Al & Max & _).
assert(Heap:table_heap_frame s t hp hp).
{ constructor;[exact Ptr|unfold Yo;rewrite Keys by reflexivity;exact Ptr|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;reflexivity|apply Keys;reflexivity|exact Dom|exact Byte|intros;now rewrite Mem]. }
apply(YgJ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Heap);apply Keys;reflexivity.
Qed.
Definition YiKX(s:state 64 F)lower:=
(forall ep,evaluate(Qep.epilogue_call,s)=(None,ep) ->
eval s(Ya7(strlit "ev")160)<>Some(ValWord(n2w 0)) ->
~(exists w,eval s(Ya7(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w)) ->
lower<=clock ep ->Yas4 s ep) /\
(forall en res z,reached Ybv s Qcz.finish_body en ->Yaf res ->
evaluate(Qcz.finish_body,en)=(res,z) ->lower<=clock z ->Yas4 en z) /\
(forall h last exn,reached Ybv s Ywz h ->FLOOKUP(locals h)(strlit "err2")=Some exn ->
evaluate(Ywz,h)=(None,last) ->lower<=clock last ->Yas4 h last).
Theorem YkDz(s t:state 64 F)lower:
mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Ya s(strlit "done")(n2w 1) ->
evaluate(Ybv,s)=(None,t) ->lower<=clock t ->YiKX s lower ->Yas4 s t.
Proof.
intros M Owned Room Done Exec Cut(Rollback & Finish & Catch)Init.
set(G:=fun u:state 64 F=>reg u /\forall a,watch a ->memory u a=memory s a).
assert(L:G s)by(split;[exact Init|reflexivity]).
assert(Transfer:forall x y,Yl y=Yl x ->G x ->G y).
{ intros x y E(R & W);split;[exact(YfV x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E R)|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(Pass:forall x y,Yas4 x y ->G x ->G y).
{ intros x y Step(R & W);destruct(Step R)as(End & Move);split;[exact End|intros a A;exact(eq_trans(Move a A)(W a A))]. }
assert(Time:forall p x r z,reached Ybv s p x ->evaluate(p,x)=(r,z) ->lower<=clock z).
{ intros p x r z Site E;pose proof(YaN _ _ _ _ Site)as H;rewrite Exec,E in H;cbn[snd]in H;lia. }
change(G t);pose proof Exec as Run;pose proof(proj1 M)as C.
assert(On:eval s Yy9=Some(ValWord(n2w 1)))by(cbn[Yy9 Ybv YU Yh guestFn_run_frames body eval];rewrite Done;reflexivity).
assert(At:reached Ybv s YG5 s).
{ apply(reached_child _ _ _ _ _ _(reached_root _ _));change(child_run(If Yy9 YG5 panLang.Skip)s YG5 s);
exact(branch_run _ _ _ _ _ On). }
change(evaluate(If Yy9 YG5 panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite On in Run;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run.
rewrite choose_child_shape in Run,At.
destruct(Ya3 _ _ _ _ Run)as(x & Skip & Rest);rewrite evaluate_eqn in Skip;injection Skip as <-.
destruct(Ya3 _ _ _ _ Rest)as(ep & Epi & Choice).
assert(E:G ep).
{ destruct(classic(eval s(Ya7(strlit "ev")160)=Some(ValWord(n2w 0))))as[Clean|Dirty].
- exact(Transfer s ep(YbcC s ep C Clean Epi)L).
- destruct(classic(exists w,eval s(Ya7(strlit "cur_cont")24)=Some(ValWord w) /\FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord w)))as[(w & Snap & Count)|Changes].
+ exact(Transfer s ep(Ya6g s ep w C Snap Count Epi)L).
+ apply(Pass s ep);[apply(Rollback ep Epi Dirty Changes);pose proof(evaluate_clock _ _ _ _ Choice);lia|exact L]. }
assert(Path:reached Ybv s YXe ep).
{ eapply reached_child;[eapply reached_child;[exact At|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_right_run;exact Epi]. }
unfold YXe in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval ep Yky)as[[[w]| |]|]eqn:Kind;try discriminate Choice.
pose proof(branch_run Yky YoH YfB ep w Kind)as B.
destruct(negb _)eqn:Side.
- exact(Pass ep t(YdTx ep t(path_mapped _ _ _ _ M Path)Owned Room Choice)E).
- pose proof(reached_child _ _ _ _ _ _ Path B)as Arm.
destruct(YaR0 _ _ _ _ _ _ _ _ Arm Choice)as(v & u & [= <-] & Invoke & Body & ->).
destruct(YjOQ _ _ _ _(YN _ _ C _ _ Invoke)Invoke Body)as(en & Here & Entry & [(rv & z & Ret & Exit)|(exn & z & Throw & h & last & Caught & H & Err & Hand & End)]).
+ apply(Transfer z(YcP ep u(strlit "err2"))Exit).
exact(Pass en z(Finish en(Some(panSem.Return rv))z Here Logic.I Ret(Time _ _ _ _ Here Ret))(Transfer ep en Entry E)).
+ apply(Transfer last(YcP ep u(strlit "err2"))End).
apply(Pass h last(Catch h last exn Caught Err Hand(Time _ _ _ _ Caught Hand)));apply(Transfer z h H).
exact(Pass en z(Finish en(Some(Exception(strlit "EvmErr")exn))z Here eq_refl Throw(Time _ _ _ _ Here Throw))(Transfer ep en Entry E)).
Qed.
End RegisteredFinish.
End Q4M.

Module QbSF.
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
Import Qaz Qb7 Qck QeC QY Qan.
Open Scope N_scope.

Import alignment.
Import Qem QbX QeU QhA Qcb QbW Qar Qbx Qa9 QlC QhW Qbn QaT Qd2 QjG Qeb Qb5 Qmu QjS Qaq QeB Qad.
Import QaG Qv9 QaA.
Import QaO Qjo QzM QkQ QLj Qa4 QU Qaa QQ QN QT Qaf QJ QaI QY QaL QbI.
Import QbM QiI QdJ Qbf QaR QaD Qge Qc4 Qbb Qbm Qcq QcV QlH QdU.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaA QY QT QU Qck QZ QaD Qge QdL QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.

Open Scope N_scope.

Import Qbf Qa9 Qbb Qbm Qcq QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QhX.
Import QakC QdL QOr QanY QiI QdJ QcV.
Import QdU.
Theorem YbEl {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm:
mapped s ->YlH s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
YFq s bs tx msg fence first hp old fresh warm owns ->
(forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a) ->
Yo t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->memaddrs t=memaddrs s ->be t=be s ->
(forall parts records zones,YcF s hp dir parts records zones ->
Yvr dir records zones floor ->forall b len,Yea s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a) ->
(forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->Yay s hp ix ->w2n arr+128<=w2n(Yv ix) ->
forall b len,YV ix b len ->forall a,YA b len a ->memory t a=memory s a) ->
YlH t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M(h & parts & records & zones & os & fs & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Registered & IndexAway)
(Ptr & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds)Cold Stop Grow Accounts Key Dom Byte Pieces Ix.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
assert(Full:forall r,List.In r(old++fresh) ->Ybb s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
assert(EqB:os=old).
{ apply(Yg8 s hp hp bs _ _ _ B Block);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl I))))|apply Full;apply in_or_app;auto]. }
assert(EqT:fs=fresh).
{ apply(Yg8 s hp hp tx _ _ _ T Tx);intros r I;[exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I))))|apply Full;apply in_or_app;auto]. }
subst os fs.
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a S C;apply Cold;right;right;right;exists r,b,len;auto. }
pose proof(YoN s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts(Pieces _ _ _ Dir Floor))as Dt.
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split;[exact Dt|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;now left]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Cold;right;now left]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split;[exact(Yki s t hp top _ _ Group Grow Dom Byte(fun r b len a I=>RowWords r I b len a))|split].
* intros r I Case;refine(Yanz s t hp top r _ Grow Dom Byte(fun b len a S=>RowWords r I b len a S)).
apply(Strong r I);destruct Case as[Old|(i & Off & Slot)];[now left|right;exists i;split;[exact Off|]].
unfold Yj in *;rewrite <-Slot;symmetry;apply Cold;right;left.
unfold YA;assert(i+8<=72)by(cbn in Off;lia).
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
* split;[exact Sep|split;[now rewrite Key|split;[exact Width|split;[exact Start|split]]]].
-- exact(Yanz s t hp top index Ready Grow Dom Byte(fun b len a S=>Ix index Name Ready Start b len S a)).
-- exact(conj Apart(conj Scratch(conj Safe(conj Floor(conj(N.le_trans _ _ _ Bound Grow)(conj Regions(conj Registered IndexAway))))))).
Qed.
Theorem YfFh {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm:
mapped s ->YlH s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
YFq s bs tx msg fence first hp old fresh warm owns ->
(forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a) ->
Yo t top ->w2n hp<=w2n top ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->memaddrs t=memaddrs s ->be t=be s ->
(forall parts records zones,YcF s hp dir parts records zones ->
forall b len,Yea s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a) ->
(forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->Yay s hp ix ->
forall b len,YV ix b len ->forall a,YA b len a ->memory t a=memory s a) ->
YlH t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Cat L Keep Stop Grow Accounts Key Dom Byte Pieces Ix.
exact(YbEl s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp top old fresh warm
M Cat L Keep Stop Grow Accounts Key Dom Byte(fun ps rs zs D _=>Pieces ps rs zs D) (fun ix N R _=>Ix ix N R)).
Qed.
Theorem Yh5Q {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp old fresh warm:
mapped s ->YlH s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->
YFq s bs tx msg fence first hp old fresh warm owns ->
(forall a,YhQ bs tx msg(old++fresh)a ->memory t a=memory s a) ->
(forall key,FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall parts records zones,YcF s hp dir parts records zones ->
forall b len,Yea s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a) ->
(forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->Yay s hp ix ->
forall b len,YV ix b len ->forall a,YA b len a ->memory t a=memory s a) ->
YlH t bs pl rows n bo arr tx log buf cell dir floor packet bytes.
Proof.
intros M Catalog Layout Cold Keys Dom Byte Pieces Ix.
refine(YfFh s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Catalog Layout Cold _(N.le_refl _) (Keys _) (Keys _)Dom Byte Pieces Ix).
unfold Yo;rewrite Keys;exact(proj1 Layout).
Qed.
End QbSF.

Module Qbb4.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QbSF QcU QOr QakC QaG Qbf QaR Qc4 Qeb QdJ Qad Qbx Qar Qh5 QbM Qae QQ QdL QaL Qaq Qa9 Qbm Qbn Qbb QaT QaA QY Qap Qck QN.
Open Scope N_scope.

Section Footprint.
Context {F:Type}(s:state 64 F)(bs tx msg fence first dir hp:word 64)(owns:word 64->N->Prop).
Local Abbreviation bound os fs warm:=
(List.Forall2(YaP s bs)(block_rows++[YaC])os /\
List.Forall2(YaP s tx)tx_rows fs /\List.Forall2(YaP s msg)message_access_rows warm).
Definition YbNU(a:word 64):=
(exists os fs warm,bound os fs warm /\w2n bs+80<=w2n hp /\w2n tx+72<=w2n hp /\w2n msg+176<=w2n hp /\YcS s hp owns((os++fs)++warm) /\
YhQ bs tx msg((os++fs)++warm)a) \/
(exists parts records zones b len,YcF s hp dir parts records zones /\
Yea s hp dir parts records zones b len /\YA b len a) \/
(exists ix b len,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) /\
Yay s hp ix /\YV ix b len /\YA b len a).

Lemma YkEi a:YbNU a ->w2n a+8<=w2n hp.
Proof.
intros[(os & fs & ws & _ & B & T & H & Group & Cell)|[(ps & rs & zs & b & len & D & P & C)|(ix & b & len & Name & R & S & C)]].
- destruct Cell as[C|[C|[C|(r & b & len & In & S & C)]]];unfold YA in C;try lia.
destruct(proj1 Group r In)as((Low & _ & Str & Ready) & _).
pose proof(Ycu _ _ _ _ _ _ Ready Low Str b len S);lia.
- pose proof(YmL _ _ _ _ _ _ D b len P);unfold YA in C;lia.
- pose proof(Yc1 s hp ix b len R S);unfold YA in C;lia.
Qed.

Theorem YdQ6(t:state 64 F)pl rows n bo arr log buf ws floor packet bytes top:
mapped s ->Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
(forall key,List.In key[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YbNU a ->memory t a=memory s a) ->
Ybr t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes.
Proof.
intros M(Group & Catalog)Ptr Stop Al Grow Keys Dom Byte Keep.
pose proof Group as(h & os & fs & warm & L).
assert(H:Yo s h)by exact(proj1 L).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as <-.
change(YFq s bs tx msg fence first hp os fs warm owns)in L.
pose proof L as(H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds).
assert(W:forall os fs warm,bound os fs warm ->YcS s hp owns((os++fs)++warm) ->forall a,YhQ bs tx msg((os++fs)++warm)a ->memory t a=memory s a).
{ intros os0 fs0 warm0 Bound G a C;apply Keep;left;exists os0,fs0,warm0;split;[exact Bound|];repeat(split;[lia|]);exact(conj G C). }
split.
- destruct(YyX s bs tx msg fence first hp owns Group H)as(os' & fs' & w' & B & T & A & Gr' & Recover).
exact(Recover t top Stop Al Grow(Keys _(or_introl eq_refl)) (Keys _(or_intror(or_introl eq_refl)))Dom Byte(W _ _ _(conj B(conj T A))Gr')).
- refine(YfFh s t bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes hp top os fs warm
M Catalog L _ Stop(proj1 Grow) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yae false)ltac:(cbn;tauto))Dom Byte _ _).
+ intros a[B|[T|[Msg|(r & b & len & In & S & C)]]];apply(W _ _ _(conj Block(conj Tx Warm))Gr);unfold YhQ;try tauto.
right;right;right;exists r,b,len;repeat split;try assumption;try apply C;apply in_or_app;auto.
+ intros ps rs zs D b len P a C;apply Keep;right;left;exists ps,rs,zs,b,len;auto.
+ intros ix Name Ready b len S a C;apply Keep;right;right;exists ix,b,len;auto.
Qed.
End Footprint.
End Qbb4.

Module QpP.
Import Qcq Qbb.
Import alignment.
Import Qbn QbI Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qaq Qbm Qcq QaG QaA Qbf Qf8 Qaz Qbc QjW.
Lemma Ykg bs pl rows n bo arr tx log builder msg_fence first:
YR bs pl rows n bo arr tx log builder msg_fence first(n2w 88)(w2n bs+80-88).
Proof. left;left;do 5 right;auto. Qed.
Lemma Yat9 {F}(s:state 64 F)hp r(bs:word 64)base len:
Ybb s hp r ->YV r base len ->
YS(n2w 88)(w2n bs+80-88)base len ->w2n bs<=w2n base.
Proof.
intros(Base & Width & Wide & Rep)Seg Sep.
destruct(Ycu s hp _ _ _ _ Rep Base Wide base len Seg)as(Low & Pos & _).
unfold YS in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;lia.
Qed.
Lemma YkXm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:

Yak s bs pl rows n bo arr tx log builder msg fence first ->

globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->(forall addr,w2n bs<=w2n addr ->memory t addr=memory s addr) ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(hp & old & fresh & warm & Ptr & Al & Limit & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & Warm & Gr & Unique & Bounds)Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold Yo;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* split;[|exact(conj Unique Bounds)].
apply(Yki s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready & Away).
specialize(Away _ _ b len(Ykg bs pl rows n bo arr tx log builder fence first)Seg).
pose proof(Yat9 s hp r bs b len Ready Seg Away);apply W;lia.
Qed.
End QpP.

Module Qa6N.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QbSF Qbb4 QcU QpP QOr QcV QdL QakC Qa4 QaL QlC QdU Qc4 QhX QiI QQ Qae Qre Qic QaR Qbb Qad Qbn Qac Qap Qa9.
Import QdJ Qbx Qbf QbM QaG Qaq.
Open Scope N_scope.
Theorem Yc45 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes lo:
mapped s ->Ybr s bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes ->
owns(n2w 88)(w2n bs+80-88) ->lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,lo<=w2n a ->w2n a+8<=w2n Yy ->memory t a=memory s a) ->
Ybr t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes.
Proof.
intros M(G & Cat)Prefix Low Floor Arr Keys Dom Byte Words.
destruct G as(hp & old & fresh & warm & L).
change(YFq s bs tx msg fence first hp old fresh warm owns)in L.
pose proof L as(H & Al & Max & BL & TL & MF & Fst & Limit & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Stop:Yo t hp)by(unfold Yo;rewrite Keys by(now left);exact H).
assert(RowWords:forall items,YcS s hp owns items ->
forall a,YhQ bs tx msg items a ->memory t a=memory s a).
{ intros items Group a[C|[C|[C|(r & b & len & R & Seg & C)]]];unfold YA in C;try solve[apply Words;lia].
destruct(proj1 Group r R)as(Ready & Apart).
pose proof(Yat9 s hp r bs b len Ready Seg(Apart _ _ b len Prefix Seg)).
destruct Ready as(Base & _ & Str & Live).
pose proof(Ycu s hp _ _ _ _ Live Base Str b len Seg).
apply Words;lia. }
split.
- assert(G:YZ s bs tx msg fence first owns)by(exists hp,old,fresh,warm;exact L).
destruct(YyX s bs tx msg fence first hp owns G H)as(os & fs & ws & _ & _ & _ & Group & Recover).
exact(Recover t hp Stop Al(conj(N.le_refl _)Max) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte(RowWords _ Group)).
- refine(YbEl s t bs pl rows n bo arr tx log buf cell dir floor msg fence first owns packet bytes hp hp old fresh warm
M Cat L _ Stop(N.le_refl _) (Keys(strlit "bal_accounts")ltac:(cbn;tauto)) (Keys(Yae false)ltac:(cbn;tauto))Dom Byte _ _).
+ intros a[C|[C|[C|(r & b & len & In & S & C)]]];apply(RowWords _ Gr);[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now left|auto].
+ intros ps rs zs D Floors b len Piece a C.
pose proof(YmL _ _ _ _ _ _ D b len Piece);destruct D as(_ & _ & _ & _ & _ & Lists).
pose proof(Yun s hp dir ps rs zs floor Lists Floors b len Piece).
apply Words;unfold YA in C;lia.
+ intros ix Name Ready Start b len Seg a C.
pose proof(Yc1 s hp ix b len Ready Seg).
apply Words;unfold YA in C;lia.
Qed.
End Qa6N.

Module QawM.
Import Base.
Import words.
Import string.
Import mlstring.
Import Qd6 Qer.
Open Scope N_scope.
Definition blob_effect f:=YcE f ||bool_decide(f=strlit "calculate_blob_gas_price").
Example Yedg:YvU blob_effect 3(n2w 74)=true.
Proof. vm_compute;reflexivity. Qed.
End QawM.

Module Qom.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QX9 Qkp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qpp QtS Qaab.
Fixpoint primitive_evm_error_free(allow:mlstring->bool)(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>primitive_evm_error_free allow a && primitive_evm_error_free allow b
|Dec _ _ _ q|While _ q=>primitive_evm_error_free allow q
|panLang.Call None f _|panLang.Call(Some(_,None))f _=>allow f
|panLang.Call _ _ _=>false
|DecCall _ _ f _ q=>allow f && primitive_evm_error_free allow q
|Raise tag _=>negb(bool_decide(tag=strlit "EvmErr"))
|panLang.Primitive _ _ _|panLang.Break|panLang.Continue|ShMemStore _ _ _|panLang.ExtCall _ _ _ _ _=>true
|_=>nonthrowing_loop_code p end.
Lemma YjP {F} allow: (forall f,allow f=true ->@Y7o F f) ->
forall p,primitive_evm_error_free allow p=true ->@YCz F p.
Proof.
intros Env p;induction p;intro B;cbn[primitive_evm_error_free]in B.
all:try solve[intros s t err C;exact(YbKD(_,s)B _ err t)].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;discriminate E].
all:try solve[intros s t err C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)in E;[destruct(pan_primop _ _)in E;[destruct(is_valid_value _ _ _)in E|]|];discriminate E].
all:try solve[apply YcH5;auto|apply Yebz;auto|apply Yfsf|apply Yfsd].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YebA;auto].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply YcH4;auto].
all:try solve[apply Yfse;intro E;subst;discriminate B].
all:try solve[apply Bool.andb_true_iff in B as[L R];apply Yeby;auto].
destruct o as[[dst[[tag[key h]]|]]|];[discriminate B|apply YcfY;auto|apply Yfsg;auto].
Qed.
Fixpoint primitive_evm_safe_callee(fuel:nat)(name:mlstring):bool:=
match fuel with O=>false|S k=>match FLOOKUP Yi name with
|Some(_, (p,_))=>primitive_evm_error_free(primitive_evm_safe_callee k)p|None=>false end end.
Lemma Yju {F} fuel name:primitive_evm_safe_callee fuel name=true ->@Y7o F name.
Proof.
revert name;induction fuel as[|k IH];intros name H;[discriminate H|].
cbn[primitive_evm_safe_callee]in H;intros args p ls rt L;unfold lookup_code in L.
destruct(FLOOKUP Yi name)as[[ps[b sh]]|]eqn:Fn;[|discriminate H];destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
exact(YjP _(fun f=>IH f)b H).
Qed.

Import QsU.
Example blob_cannot_raise_evm:primitive_evm_error_free(primitive_evm_safe_callee 11)Yrb=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhK3 {F}:@YCz F Yrb.
Proof. exact(YjP _(Yju 11)_ blob_cannot_raise_evm). Qed.
End Qom.

Module QiU.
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
Open Scope N_scope.
Import Parameters.
Import Qam QU QJ QT QN QaC QQ Qac QCW QTS Qwn Qdr Qbp QaK Qa1 Qgx QBO Qaa QdE Qca.
Local Opaque evaluate Yi.
Lemma YbVj {F} root(start s z:state 64 F)op ret:
op=244 \/op=250 -> code s=Yi ->Ya s(strlit "op")(n2w op) ->
reached root start dispatcher s -> evaluate(dispatcher,s)=(Some(panSem.Return ret),z) ->
exists en t value,reached root start(Yh(Yaz op))en /\
Yl en=Yl s /\evaluate(Yh(Yaz op),en)=(Some(panSem.Return value),t) /\Yl z=Yl t.
Proof.
intros Op C O At Run.
assert(Route:exists n,YfR(n2w op)dispatcher=Some(n,Some(handler_leaf(YW5 op)))).
{ destruct Op as[->| ->];eexists;reflexivity. }
destruct Route as(n & R).
pose proof(YEN _ _ _ _ _ _ _ R O At)as Leaf.
destruct(YkK _ _ _ R s O)as(_ & Same & _);rewrite Same in Run.
destruct(Yp5 _ _ _ _ _ _ Run)as(vs & p & ls & sh & val & t & [= <-] & L & Body & Post).
assert(Fn:FLOOKUP Yi(YW5 op)=Some([], (Yh(Yaz op),One))).
{ destruct Op as[->| ->];vm_compute;reflexivity. }
assert(Tick:clock s<>0).
{ pose proof(Y8V _ _ _ _ _ _ _ _ _ _ _ _ Run eq_refl L Body)as Normal.
intro Z;rewrite evaluate_eqn in Normal;cbn[evaluate_body extra.OPT_MMAP]in Normal;rewrite L,Z in Normal;discriminate Normal. }
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Entry:QJ.entry_call s(YW5 op)[](Yh(Yaz op))ls sh)by(exists[];auto).
exists(set_locals ls(dec_clock s)),t,val;split.
- eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)].
- split;[reflexivity|split;[exact Body|rewrite evaluate_eqn in Post;cbn[evaluate_body eval]in Post;injection Post as _ <-;reflexivity]].
Qed.

Lemma Yaw0 {F} kind f args(s t:state 64 F) :
evaluate(panLang.Call kind f args,s)=(None,t) ->clock s<>0.
Proof.
intros E Z. rewrite evaluate_eqn in E. cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]in E;[|discriminate E].
destruct(lookup_code(code s)f vs)as[[p[ls sh]]|]in E;[|discriminate E].
rewrite Z in E;discriminate E.
Qed.
Lemma Yis {F} root(start s t:state 64 F)op:
code s=Yi ->reached root start Yz s ->eval s Yan=Some(ValWord op) ->
evaluate(Yz,s)=(None,t) ->reached root start dispatcher(YaY s op).
Proof.
intros C At Fetch E.
assert(Fn:FLOOKUP Yi(strlit "op_dispatch")=Some([(strlit "op",One)],(dispatcher,One)))by(vm_compute;reflexivity).
assert(L:lookup_code(code s)(strlit "op_dispatch")[ValWord op]=Some(dispatcher,((FEMPTY |+ (strlit "op",ValWord op)),One))).
{ unfold lookup_code;rewrite C,Fn;match goal with |-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
assert(Tick:clock s<>0).
{ exact(Yaw0 _ _ _ s t E). }
assert(Enter:QJ.entry_call s(strlit "op_dispatch")[Yan]dispatcher(FEMPTY |+ (strlit "op",ValWord op))One).
{ exists[ValWord op];split;[cbn[extra.OPT_MMAP];rewrite Fetch;reflexivity|exact(conj L Tick)]. }
eapply reached_child;[exact At|apply(called_run _ _ _ _ _ _ _ Enter)].
Qed.
End QiU.

Module Qash.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QsU Qvn Qdq QiM Qdj Qih QQ QG QN QT Qaj Qau QJ Qad Qae.
Import Parameters.
Import QLs QBl QUY QeL Qer Qd6 Qni QawM Qi6 QdX Qcf Qa2 Qom QiU QY Qap QZ Qbq Qbv Qab Qaa Qac Qag Qak Qay Qam QU Qah ProtectedGlobal QaE QaK Qa1 Qaf QaV Qbp Qar Qca QaP Qbz Qci Qao.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher.
Definition Yedl {F}(initial:state 64 F)lo:=forall en t rv,
reached QG.entry_call initial Yrb en ->
evaluate(Yrb,en)=(Some(panSem.Return rv),t) ->
forall a,lo<=w2n a ->memory t a=memory en a.
Example blob_catalog_keys:forallb(fun k=>call_global_check k(preserves_key k 10)Yrb)
(YOW++[strlit "scratch_ptr";strlit "frame_mem_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YhKY {F}(initial s t:state 64 F)ev rec lo:
mapped initial ->reached QG.entry_call initial Yz s ->Yedl initial lo ->lo<=scratchStart ->
eval s Yan=Some(ValWord(n2w 74)) ->YG ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->Ya0 s ev rec ->evaluate(Yz,s)=(None,t) ->
Ya0 t ev rec /\(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Site Words Low Fetch Fr Rec Gap St Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(YcOG s t ev rec _ lo Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(Yis _ initial s t(n2w 74)(proj1 Ms)Site Fetch Call)as At.
set(P:=fun x=>YbVC s x ev rec lo).
intros z r Run Good.
refine(Ybo4 QG.entry_call initial P
(fun x y D _ _=>Ydl9 s x y ev rec lo D)blob_effect _ M 3(n2w 74)
(YaY s(n2w 74))z r Yedg eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args Check Here x p ls rt o u Visit(Sx & Kx & Wx)Enter Body Flow.
apply orb_true_iff in Check as[Basic|Price].
- destruct(YCm QG.entry_call initial x ev rec M Fr site f args Basic Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su & Ku & Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k I)(Kx k I))(fun a A B=>eq_trans(Wu a B)(Wx a A B)))).
- apply bool_decide_spec in Price;subst f.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(Yrb,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in *.
assert(Inside:reached QG.entry_call initial Yrb en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
destruct o as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(YhK3 en u ex(proj1 Mx)Body). }
pose proof(Words en u v Inside Body)as W.
assert(Key:forall k,List.In k(YOW++[strlit "scratch_ptr";strlit "frame_mem_ptr"]) ->
FLOOKUP(globals u)k=FLOOKUP(globals x)k).
{ intros k I;pose proof(proj1(forallb_forall _ _)blob_catalog_keys k I)as Checked.
exact(YbD k _(Ybw k 10)_ Checked en u _(proj1 Mx)Body). }
assert(Field:forall off,off<=232 ->Yj u ev off=Yj x ev off).
{ intros off H;apply W;destruct Fr as(R & Fit & _);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Sx as(Ex & Cx & Empty & base & h & cap & fp & sp & B & H & Cap & Rest).
split.
+ split;[unfold YD in *;rewrite Key by(cbn;tauto);exact Ex|split;[rewrite Key by(cbn;tauto);exact Cx|split]].
* destruct Empty as(w & E);exists w;rewrite Key by(cbn;tauto);exact E.
* exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Key by(cbn;tauto);auto.
+ split;[intros k I;rewrite Key by(apply in_or_app;auto);exact(Kx k I)|].
intros a A Bnd;exact(eq_trans(W a A)(Wx a A Bnd)).
Qed.
End Qash.

Module QbfY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Open Scope N_scope.

Theorem YdQ1 {F}(a out:state 64 F)hp
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped a ->Yo a hp ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall x,watch x ->w2n x+8<=w2n packet) ->memaddrs out=memaddrs a ->be out=be a ->
(forall k,List.In k Yie ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->
Yas4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a out.
Proof.
intros M H Owned Room Before Dom Byte Keys Words Reg.
pose proof(proj1 Reg)as(h & os & fs & warm & Ptr & Al & Max & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Fits).
pose proof(eq_trans(eq_sym H)Ptr)as Eq;injection Eq as <-.
assert(Frame:table_heap_frame a out hp hp).
{ constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|exact Words]. }
split.
- refine(YgJ a out _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hp M Reg Owned Room Frame _ _);apply Keys;cbn;tauto.
- intros x W;destruct(Fits _ _ Owned)as(_ & _ & Limit);pose proof(Before x W);apply Words;lia.
Qed.

Theorem YkCQ {F}(a out:state 64 F)hp
bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes
(owns:word 64->N->Prop)(watch:word 64->Prop):
mapped a ->Yo a hp ->owns packet bytes ->w2n msg+176<=w2n packet ->
(forall x,watch x ->w2n x+8<=w2n packet) ->evaluate(Yz,a)=(None,out) ->
(forall k,List.In k Yie ->FLOOKUP(globals out)k=FLOOKUP(globals a)k) ->
(forall p,w2n p+8<=w2n hp ->memory out p=memory a p) ->
Yas4 bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch a out.
Proof.
intros M H Owned Room Before Body Keys Words.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
eapply YdQ1;eassumption.
Qed.
End QbfY.

Module RegisteredStackPhrase.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Section RegisteredStackPhrase.
Context {F:Type}(origin:state 64 F)(ev rec bs pl rows n bo arr tx log buf ws dir:word 64)
(floor:N)(msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop)(watch:word 64->Prop).
Local Abbreviation reg s:=(Ybr s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes).
Definition YbNV(s:state 64 F):=reg s /\ Ya0 s ev rec /\
forall x,watch x ->memory s x=memory origin x.
Lemma registered_stack_frame s t:Yl t=Yl s ->
YbNV s ->YbNV t.
Proof.
intros Frame(R & St & W);split;[exact(YfV s t bs pl rows n bo arr tx log buf ws dir floor packet bytes msg fence first owns Frame R)|split].
- apply(YhF s t ev rec);[exact(f_equal(@Yx F)Frame)|exact St].
- intros x X;exact(eq_trans(f_equal(fun z=>memory z x)Frame)(W x X)).
Qed.
Theorem YkEu stmt s t o fuel:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->
owns packet bytes ->w2n msg+176<=w2n packet ->(forall a,watch a ->w2n a+8<=w2n packet) ->
YbNV s ->evaluate(stmt,s)=(o,t) ->YaU o ->YbNV t.
Proof.
intros Check M Fr Owned Room Before(R & St & W)Run Flow.
destruct(Ysx stmt s t ev rec fuel o Check M Fr St Run Flow)as(St1 & Keys & Low).
pose proof(proj1 R)as(hp & os & fs & warm & Ptr & Al & Max & _).
change(w2n hp<=scratchStart)in Max.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
destruct(YdQ1 s t hp bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns watch
M Ptr Owned Room Before Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I)))
(fun p B=>Low p(N.le_trans _ _ _ B Max))R)as(R1 & W1).
split;[exact R1|split;[exact St1|intros a A;exact(eq_trans(W1 a A)(W a A))]].
Qed.
End RegisteredStackPhrase.
End RegisteredStackPhrase.

Module Qaoq.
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
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.
Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Open Scope N_scope.
Import Qr3.

 
Definition YPF(lo:N)(prior:list table_instance):=forall p,YfM prior p ->lo<=w2n p.

Lemma Yb6u lo:YPF lo[].
Proof. intros p(src & I & _);destruct I. Qed.




Lemma YgDN lo prior fresh:
YPF lo prior ->lo<=w2n(Yv fresh) ->YPF lo(fresh::prior).
Proof.
intros Fl Lo p(src & I & A & B);destruct I as[<-|I];[rewrite <-A;exact Lo|exact(Fl p(ex_intro _ src(conj I(conj A B))))].
Qed.

 
End Qaoq.

Module QuV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ.

Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ Qi8 QxC QL3 Qj8.
Import QaWO QOZ QNE QMV QGG Qim QEF QapY QFW Qaq QrK QZ Qbo.
Local Opaque Yi guestAst evaluate.
 

Import Qv2 Qaoq.

 
Definition YqY {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:=
exists rn L,FLOOKUP(globals x)journal_key=Some(ValWord rn) /\w2n rn<=YbC /\
YM3 x tx floor log kbuf address prior(w2n rn) /\
YrX x log(w2n rn)(Yvx x tx address prior) /\
Yak x bs pl rows n bo arr tx log builder msg fence first /\Yte x tx log /\
YtL x bs pl rows n bo arr tx log builder msg fence first L /\
(forall p,YfM prior p ->exists q,List.In q L /\Yv q=p).

Lemma YU7 {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:
YqY x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof. intros(rn & L & R);exists rn,prior,L;exact R. Qed.

Lemma YdTr {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first:
Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first ->exists prior,YqY x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof. intros(rn & prior & L & R);exists prior,rn,L;exact R. Qed.

 
Definition YjE {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:=
exists prior,YqY x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior /\YPF lo prior.

Lemma YdvT {F}(x:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
YjE x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.
Proof. intros(prior & R & _);exact(YU7 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R). Qed.

Lemma YHZ {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:
Yl y=Yl x ->YqY x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->
YqY y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros Fr(rn & L & N & Cap & D & T & R & O & E & Cv).
exists rn,L;refine(conj _(conj Cap(conj _(conj _(conj _(conj _(conj _ Cv))))))).
- rewrite<-N;exact(f_equal(fun z=>FLOOKUP(globals z)journal_key)Fr).
- exact(YevB x y _ _ _ _ _ _ _ Fr D).
- change(YrX(Yl y)log(w2n rn)(Yvx(Yl y)tx address prior));rewrite Fr;exact T.
- exact(Ye3J x y _ _ _ _ _ _ _ _ _ _ _ _ R Fr).
- exact(Yeyv x y _ _ Fr O).
- exact(Yer5 x y _ _ _ _ _ _ _ _ _ _ _ _ L Fr E).
Qed.

Theorem Yb9z {F}(x y:state 64 F)hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:
YqY x bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->table_heap_frame x y hp stop ->
FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->
FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->
FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YqY y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros(rn & L & N & Cap & D & T & R & O & E & Cv)[H Pt Al Span Bs Ts Dom Byt Keep]Kj Kl Kc Before After.
pose proof R as(hq & old & fresh & warm & Hq & _ & _ & _ & TxF & FM & MF & FH & _).
pose proof(Yc7 x hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(Ydju x y bs pl rows n bo arr tx log builder msg fence first L hp stop R E H Pt Al Span Bs Ts Dom Byt Keep)as(Ry & Ey).
assert(Ny:FLOOKUP(globals y)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
pose proof(YgxZ x y bs pl rows n bo arr tx log builder msg fence first hp stop rn R O H Pt(proj1 Span)N Ny Cap Before After Dom Byt Keep)as Oy.
exists rn,L;refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(_ & _ & _ & _ & H0 & _ & _ & _ & Sd & _).
pose proof(Yc7 x hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro & _ & Rws & _).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+ apply(Ybaz x y tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
* intros k Ik;destruct Ik as[<-|[<-|[<-|[]]]];[exact Ts|exact Kl|exact Kc].
* intros b n0 a Rg Cw;apply Keep;unfold YA in Cw;destruct Rg as[(-> & ->)|[Seg|(r & Ir & Seg)]].
-- lia.
-- pose proof(Yil x hp outer b n0 Tro Seg);lia.
-- pose proof(Yil x hp r b n0(proj1(Rws r Ir))Seg);lia.
+ intros i I C0 C16.
rewrite(Yawo x y log tx hp i 0 ltac:(lia)After ltac:(lia)ltac:(lia)Keep)in C0.
rewrite(Yawo x y log tx hp i 16 ltac:(lia)After ltac:(lia)ltac:(lia)Keep)in C16.
destruct(Ptr i I C0 C16)as(ptr & P24 & Rp);exists ptr;split;[|exact Rp].
rewrite(Yawo x y log tx hp i 24 ltac:(lia)After ltac:(lia)ltac:(lia)Keep);exact P24.
+ exact(YdTk x y log tx hp stop _ outer Keys Cap After ltac:(lia)(proj1 Span)Keep).
+ intros r Ir;destruct(Inner r Ir)as(Lo & Rk);split;[exact Lo|exact(YdTk x y log tx hp stop _ r Rk Cap After ltac:(lia)(proj1 Span)Keep)].
- intros i I;destruct(T i I)as(tab & key & o & W0 & W8 & W24 & Kn).
exists tab,key,o;rewrite(Yawo x y log tx hp i 0 ltac:(lia)After ltac:(lia)ltac:(lia)Keep),(Yawo x y log tx hp i 8 ltac:(lia)After ltac:(lia)ltac:(lia)Keep),(Yawo x y log tx hp i 24 ltac:(lia)After ltac:(lia)ltac:(lia)Keep).
refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off & Io & Ma & Gc)|Kn];[left|right;exact Kn].
exists off;split;[exact Io|split;[rewrite Dom;exact Ma|]].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
unfold Yj in *;rewrite Keep;[exact Gc|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
Qed.

Lemma YXC {F}(x y:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
Yl y=Yl x ->YjE x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->YjE y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof. intros Fr(prior & R & Fl);exists prior;exact(conj(YHZ x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior Fr R)Fl). Qed.
End QuV.

Module QIp.
Import QaV.
Import Qbp Qrd QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Import RegisteredStackPhrase Qay QaH QzF QeO Q5c QdS QaK Qdu QtS.
Import Qah.
Import Ast.
Import QN QT.
Import QfF.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qv2 QMm Q6D QaD Qj8 QeL Qjg Qas QdO.
Section RollbackDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64).
Local Abbreviation P := (fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.




End RollbackDispatch.
End QIp.

Module QaKA.
Import QaV.
Import Qbp Qrd QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Import RegisteredStackPhrase Qay QaH QzF QeO Q5c QdS QaK Qdu QtS.
Import Qah.
Import Ast.
Import QN QT.
Import QfF.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qv2 QMm Q6D QaD Qj8 QeL Qjg Qas QdO.
Import asm.
Import panLang.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.

Import QJ Qao QU QyX Qae Qat Qa0 Qik Qdl QbD QjK Qd9 Qro QdP Qcw Qkp.

Import QbY QnW Qff Qee Qan.
Import Qqa QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj QbA Qap QkV Qax Qbt QGT QN Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ.

Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import Qx2 QF7.
Import QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import Qi8 QxC QL3 Qj8.
Import QN2 QMm QNN QOQ QQO Qbre QFG QCH QBQ QBf Qr3 Qep.
Import QaWO QOZ QNE QMV QGG Qim QEF QapY QFW Qaq QrK QZ Qbo.
Import Qv2.
Import QuV QIp Q6D Qaoq.

Theorem YaVw {F}(x y:state 64 F)hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
YjE x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->table_heap_frame x y hp stop ->
FLOOKUP(globals y)journal_key=FLOOKUP(globals x)journal_key ->
FLOOKUP(globals y)(strlit "journal")=FLOOKUP(globals x)(strlit "journal") ->
FLOOKUP(globals y)(strlit "journal_cap")=FLOOKUP(globals x)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
YjE y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros(prior & R & Fl)Hf Kj Kl Kc Bf Af;exists prior;
exact(conj(Yb9z x y hp stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior R Hf Kj Kl Kc Bf Af)Fl).
Qed.

Section FlooredDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64)(lo:N).
Local Abbreviation P := (fun x:state 64 F=>YjE x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Lemma YbG0(s t:state 64 F)stmt r:
P s ->evaluate(stmt,s)=(r,t) ->
(forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros Live Run Keys Journal Words.
pose proof Live as(prior & (rn & L & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Max & _) & _) & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
apply(YaVw s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo Live);
[|apply Journal;cbn;tauto|apply Journal;cbn;tauto|apply Journal;cbn;tauto|exact Before|exact After].
constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem Yet9(s t:state 64 F)(op:word 64)ev rec:
eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yaf r ->P z /\Ya0 z ev rec) ->
evaluate(Yz,s)=(None,t) ->P t.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=YaY s op)in *.
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(L & _).
exact(YXC z(set_locals(locals s)z)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L).
- destruct(Transfer z _ Run eq_refl)as(L & Ez & Cz & Bz & Sz).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(YsT entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys & Words).
apply(YXC u t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ End).
apply(YbG0 entry u Ymd _(YXC z entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl L)Body).
+ intros key In;apply Keys;apply in_or_app;now left.
+ intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao key allow _(Ymd,entry)(proj1 Mz)_ _ _ Body);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+ intros a E;apply Words;lia.
Qed.
End FlooredDispatch.

Theorem Yak2 {F}(e w:state 64 F)tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L:
mapped e ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n rn<=YbC ->
FLOOKUP(globals e)journal_key=Some(ValWord rn) ->YM3 e tx floor log kbuf address prior(w2n rn) ->
YrX e log(w2n rn)(Yvx e tx address prior) ->
YR bs pl rows n bo arr tx log builder fence first log YH ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yak e bs pl rows n bo arr tx log builder msg fence first ->Yte e tx log ->
YtL e bs pl rows n bo arr tx log builder msg fence first L ->
(forall p,YfM prior p ->exists q,List.In q L /\Yv q=p) ->
witer Qj8.journal_guard journal_body e w ->
YqY w bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior.
Proof.
intros M Tx Ord Low Cap N Seed Hist Regs Before After Re OH Ext Cover Wi.
destruct(YgUC e tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first M Tx Ord Low Cap N Seed Hist Regs Before After
(conj Re(conj OH(YeoB e bs pl rows n bo arr tx log builder msg fence first kbuf address prior L Ext Cover)))w Wi)
as((At & Dw & count & Le & Count & Keep & Dfull) & (Rw & Ow & Xw)).
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt tx);lia).
pose proof Dfull as(hp & outer & rws & Reg & _ & Id & Dir & _).
pose proof Dir as(_ & _ & _ & _ & H & _).
exists count,(List.filter(fun r=>bool_decide(Yas r=32))rws).
assert(Cc:w2n count<=YbC)by lia.
refine(conj Count(conj Cc(conj Dfull(conj _(conj Rw(conj Ow(conj(Xw hp outer rws H Id Reg Dir)_))))))).
- intros i I;destruct(Hist i ltac:(lia))as(tab & key & o & W0 & W8 & W24 & Kn).
destruct(Yxp log i ltac:(lia)Fit)as(Ps & Es).
assert(Jc:forall off,off+8<=32 ->Yj w(YgA log i)off=Yj e(YgA log i)off).
{ intros off O;unfold Yj;apply Keep;right;unfold YA;rewrite Yq by lia;lia. }
exists tab,key,o;rewrite!Jc by lia;refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off & Io & Ma & Gc)|Kn];[left|right;exact Kn].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
exists off;split;[exact Io|split;[rewrite Dw;exact Ma|]].
unfold Yj in *;rewrite Keep;[exact Gc|left;unfold YA;rewrite Yq by(pose proof(w2n_lt address);lia);lia].
- intros p Rp;apply Reg in Rp;destruct Rp as(src & Is & Ad & B32).
exists src;split;[apply filter_In;split;[exact Is|apply bool_decide_spec;exact B32]|exact Ad].
Qed.

 
Theorem Yere {F}(mid ep:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo:
mapped mid ->YjE mid bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ->
88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->
YR bs pl rows n bo arr tx log builder fence first log YH ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
evaluate(epilogue_call,mid)=(None,ep) ->YjE ep bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo.
Proof.
intros M Live Tx Ord Low Regs Before After Run.
destruct(Y7I mid ep(proj1 M)Run)as[Fr|(e & w & sw & Fe & _ & _ & W & _ & Fw)].
- exact(YXC mid ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Live).
- apply(YXC w ep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fw).
destruct Live as(prior & Rm & Fl);exists prior;split;[|exact Fl].
destruct(YHZ mid e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fe Rm)as(rn & L & N & Cap & D & T & R & O & E & Cv).
assert(Me:mapped e)by(split;[rewrite<-(proj1 M);exact(f_equal(@code 64 F)Fe)|rewrite<-(proj2 M);exact(f_equal(@memaddrs 64 F)Fe)]).
exact(Yak2 e w tx floor log kbuf address prior rn bs pl rows n bo arr builder msg fence first L
Me Tx Ord Low Cap N D T Regs Before After R O E Cv W).
Qed.
End QaKA.

Module Qamr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakz Qfv Qar Qa4 Qaq QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_set).

Import QYu QUb QaG.
Import Q8e QbT QxM.
Import Qbf Qe0 Qa4 Qh6 Qc9.
Lemma Ydmc {F}(s t:state 64 F)hp top tab segments records zones r q:
YcF s hp tab segments records zones ->Ytz segments records zones r ->
Ybb t top q ->Yv q=Yv r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->
Ytz(Yvu segments hp top)records zones q.
Proof.
intros Dir Sep(Base & W & Wide & Live)Addr Origin.
pose proof Dir as(P & Name & Floor & Bounds & I & [Lists Rows Cov Apart Pairs Limit]).
assert(Ext:forall b n,segments b n ->Yvu segments hp top b n)by(intros b n S;unfold Yvu;destruct(decide _);[left|];exact S).
assert(Old:forall p n,YV r p n ->Ywc(Yvu segments hp top)p n /\Yaoh records zones p n).
{ intros p n R;destruct(Sep p n R)as((b & len & S & L & H) & A);split;[exists b,len;auto|exact A]. }
intros b len Seg;destruct Origin as[->|Low];[exact(Old b len Seg)|].
pose proof(Ycu _ _ _ _ _ _ Live Base Wide b len Seg)as(Lb & Min & End).
assert(Header:b=Yv q /\ len=88 \/w2n hp<=w2n b).
{ destruct Live as(_ & _ & _ & _ & _ & pos & nx & live & slots & Lay & _).
destruct Lay as((F0 & N0 & O0) & K0 & K1 & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia]. }
destruct Header as[(-> & ->)|Fresh];[rewrite Addr;exact(Old _ _(or_introl(conj eq_refl eq_refl)))|].
split.
- exists hp,(w2n top-w2n hp);split;[unfold Yvu;destruct(decide _)as[Y|N];[right;auto|exfalso;lia]|lia].
- split.
+ intros ad A;destruct(Rows ad A)as(b' & n & S & L & U);specialize(Bounds b' n S);left;lia.
+ intros ad k p n A Z;pose proof(Limit ad k p n A Z);left;lia.
Qed.
End Qamr.

Module Qajd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qakz Qfv Qar Qa4 Qaq QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_set).

Import QYu QUb QaG.
Import Q8e QbT QxM.
Import Qamr QajE Qcd.
Theorem Ygi1 {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->Ya s(strlit "t")(Yv dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
(forall x,Yct key(Yas dst)x ->exists b n,Ymx owns rows b n /\YA b n x) ->
w2n key+Yas dst<=dimword 64 ->(forall q,List.In q rows ->Yv dst<>Yv q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
YcF s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->
YaM s hp dst ->YcS s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->Ytz segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=Yvu segments hp top in
Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
YcF t top directory more records zones /\YoA hp segments records zones more records zones /\
YaM t top(Ydt dst arrays) /\YcS t top owns(Ydt dst arrays::rows) /\
(forall r,List.In r(Ydt dst arrays::rows) ->Ytz more records zones r) /\
(forall b len a,Yea s hp directory segments records zones b len ->YA b len a ->memory t a=memory s a) /\
(forall b len a,Ymx owns rows b len ->YA b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Query Width ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=Yea s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:YcS s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready & Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered & AwayRecords & Lists).
exact(YA7 s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(YmL s hp directory segments records zones Dir b len Piece)]. }
assert(Q:forall x,Yct key(Yas dst)x ->exists b n,Ymx protected rows b n /\YA b n x).
{ intros x X;destruct(Query x X)as(b & n & [O|Peer] & W);exists b,n;split;[left;left;exact O|exact W|right;exact Peer|exact W]. }
destruct(Yb1y s t hp protected dst rows key value rv Strong WithDirectory ND Fit Q Width(proj1 Dir)Align Limit Ms T K V Run)as(top & arrays & Ptr & A & Span & Origin & NewStrong & Final & Keep).
set(more:=Yvu segments hp top).
assert(Shape:more=segments \/(more=YoK segments hp top /\w2n hp+24<=w2n top)).
{ unfold more,Yvu;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(YoN s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)
Shape).
+ exact(Yao _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+ intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+ split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> & _)];[exact R|left;exact R].
+ split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+ intros r[<-|In].
* exact(Ydmc s t hp top directory segments records zones dst(Ydt dst arrays)Dir
(Sep dst(or_introl eq_refl))(proj1 NewStrong)eq_refl Origin).
* intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p & size & Range & L & H) & Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> & _)];[exact Range|left;exact Range]|auto]|exact Outside].
+ split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
* exact(Keep b len a(or_introl(or_introl O))Cell).
* exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End Qajd.

Module QalF.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qar QaG Qk2 Qa4 QalO Qhy Qcb Qbf QbT Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Open Scope N_scope.
Import QDl Qcd Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2 Qli.
Import QajE.
Import finite_map.
Import panLang.
Import Qakz Qfv Qar Qa4 Qaq QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah QQ QG QN QT QJ Qaf QU Qad Qae Qab Qaa.
Import QYu QUb QaG.
Import Q8e QbT QxM.
Import Qamr QajE Qcd.
Import Qajd.

 
Theorem YdA8 {F}(s t:state 64 F)hp owns r rows key value ret:
YaM s hp r ->YcS s hp owns(r::rows) ->(forall q,List.In q rows ->Yv r<>Yv q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
Yoi(Yv r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(YcT(table_arrays_at r))(table_stride r)key(Yas r) ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
(Ydt r new=r \/w2n hp<=w2n(array_keys new)) /\YaM t stop(Ydt r new) /\YcS t stop owns(Ydt r new::rows) /\
forall b n a,Ymx owns rows b n ->YA b n a ->memory t a=memory s a.
Proof.
intros Row(Items & Pairs)Different Bounds Q H Ah Hi M T K V Run.
destruct(Items r(or_introl eq_refl))as(_ & Sep).
assert(Full:Yat(Ymx owns rows)r).
{ intros b n c k[O|(q & In & S)]C;[exact(Sep _ _ _ _ O C)|exact(Pairs r q(or_introl eq_refl)(or_intror In)(Different q In)_ _ _ _ S C)]. }
assert(Safe:forall b n,Ymx owns rows b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp).
{ intros b n[O|(q & In & Seg)];[exact(Bounds _ _ O)|].
destruct(Items q(or_intror In))as((B & W & Str & R) & _);exact(Ycu _ _ _ _ _ _ R B Str b n Seg). }
pose proof Row as((Base & Width & Wide & Rep) & Shape).
pose proof Rep as(_ & _ & _ & _ & _ & pos & nx & live & slots & Lay & _).
set(a0:=table_arrays_at r).
assert(Frame:forall b n x,Ymx owns rows b n ->YA b n x ->memory t x=memory s x).
{ intros b n x O C;destruct(Safe b n O)as(L & Sz & End).
exact(YjU s t hp r key value ret(proj1 Row)H Hi M T K V Run b n x L Sz End
(proj1(YeZ _ _)Full b n O)C). }
destruct(Yoy s t hp ret M H Ah Hi Run)as(_ & stop & P & Al & Span).
assert(Result:exists a, (Ydt r a=r \/w2n hp<=w2n(array_keys a)) /\
YaM t stop(Ydt r a) /\Yat(Ymx owns rows)(Ydt r a)).
{ destruct(Y8U s t hp r key value ret Row H Ah Hi Q M T K V Run)
as[Same|(ns & ord & top & Ptr & _ & Grown)].
- exists(table_arrays_at r);destruct r;split;[left;reflexivity|split;[exact(Yqf _ _ _ _ Same(proj1 Span))|exact Full]].
- unfold Yo in Ptr,P;rewrite P in Ptr;injection Ptr as <-.
exists(table_arrays_at(relocated_row r hp ns ord));split;[right;reflexivity|split;[exact Grown|]].
exact(YaMf t _ r hp stop ns ord Full(fun b n O=>proj2(proj2(Safe b n O)))Grown). }
destruct Result as(a & Origin & Strong & Apart).
set(fresh:=Ydt r a)in *.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exists stop,a;split;[exact P|split;[exact Al|split;[exact Span|split;[exact Origin|split;[exact Strong|split;[|exact Frame]]]]]].
split.
- intros q[<-|In].
+ split;[exact(proj1 Strong)|intros b n c k O C;exact(Apart b n c k(or_introl O)C)].
+ destruct(Items q(or_intror In))as((Bq & Wq & Sq & Rq) & Oq);split;[|exact Oq].
split;[exact Bq|split;[exact Wq|split;[exact Sq|]]].
apply(Ylh s t hp stop _ _ _(table_lanes q)_ Rq(proj1 Span)Wq eq_refl D B).
intros b n cell Seg Cell;apply(Frame b n cell);[right;exists q;auto|exact Cell].
- intros p q[<-|Ip][<-|Iq]Ne;[contradiction| | |].
+ intros b n c k Seg Cell;apply(Apart b n c k);[right;exists q;auto|exact Cell].
+ apply YCx;intros b n c k Seg Cell;apply(Apart b n c k);[right;exists p;auto|exact Cell].
+ exact(Pairs p q(or_intror Ip)(or_intror Iq)Ne).
Qed.

Local Abbreviation body:=(Yh guestFn_htab_set).
 
Theorem YeFD {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->Ya s(strlit "t")(Yv dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
Yoi(Yv dst)hp(array_keys(table_arrays_at dst))(array_nodes(table_arrays_at dst))(array_order(table_arrays_at dst))
(YcT(table_arrays_at dst))(table_stride dst)key(Yas dst) ->(forall q,List.In q rows ->Yv dst<>Yv q) ->
(forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
YcF s hp directory segments records zones ->aligned 3 hp ->w2n hp<=w2n Yy ->
YaM s hp dst ->YcS s hp owns(dst::rows) ->
(forall r,List.In r(dst::rows) ->Ytz segments records zones r) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top arrays,
let more:=Yvu segments hp top in
Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
(Ydt dst arrays=dst \/w2n hp<=w2n(array_keys arrays)) /\
YcF t top directory more records zones /\YoA hp segments records zones more records zones /\
YaM t top(Ydt dst arrays) /\YcS t top owns(Ydt dst arrays::rows) /\
(forall r,List.In r(Ydt dst arrays::rows) ->Ytz more records zones r) /\
(forall b len a,Yea s hp directory segments records zones b len ->YA b len a ->memory t a=memory s a) /\
(forall b len a,Ymx owns rows b len ->YA b len a ->memory t a=memory s a).
Proof.
intros Ms T K V Rq ND Bounds Dir Align Limit Strong G Sep Run.
set(extra:=Yea s hp directory segments records zones).
set(protected:=fun b len=>owns b len \/extra b len).
assert(WithDirectory:YcS s hp protected(dst::rows)).
{ split;[|exact(proj2 G)].
intros r In;destruct(proj1 G r In)as(Ready & Apart).
split;[exact Ready|intros b len p bytes[O|Piece]Region].
- exact(Apart b len p bytes O Region).
- destruct(Sep r In p bytes Region)as(Covered & AwayRecords & Lists).
exact(YA7 s hp directory segments records zones p bytes
(proj2(proj2(proj2(proj2(proj2 Dir)))))Covered AwayRecords Lists b len Piece). }
assert(Fit:forall b len,protected b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[Main|Piece];[exact(Bounds b len Main)|exact(YmL s hp directory segments records zones Dir b len Piece)]. }
destruct(YdA8 s t hp protected dst rows key value rv Strong WithDirectory ND Fit Rq(proj1 Dir)Align Limit Ms T K V Run)as(top & arrays & Ptr & A & Span & Origin & NewStrong & Final & Keep).
set(more:=Yvu segments hp top).
assert(Shape:more=segments \/(more=YoK segments hp top /\w2n hp+24<=w2n top)).
{ unfold more,Yvu;destruct(decide _);auto. }
exists top,arrays;fold more;split;[exact Ptr|split;[exact A|split;[exact Span|split;[exact Origin|split]]]].
- destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & Byte & _).
apply(YoN s t hp top directory segments more records zones Dir Ms D Byte Ptr(proj1 Span)
Shape).
+ exact(Yao _ _(proj1 accounts_key_preserved)(body,s)(proj1 Ms)eq_refl _ _ Run).
+ intros b len Piece addr Word;exact(Keep b len addr(or_introl(or_intror Piece))Word).
- split;[|split;[exact NewStrong|split;[|split]]].
+ split;[|split;[auto|intros b len R;left;exact R]].
intros b len R;destruct Shape as[->|(-> & _)];[exact R|left;exact R].
+ split;[|exact(proj2 Final)].
intros r In;destruct(proj1 Final r In)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl O)R)).
+ intros r[<-|In].
* exact(Ydmc s t hp top directory segments records zones dst(Ydt dst arrays)Dir
(Sep dst(or_introl eq_refl))(proj1 NewStrong)eq_refl Origin).
* intros b len Seg;destruct(Sep r(or_intror In)b len Seg)as((p & size & Range & L & H) & Outside).
split;[exists p,size;split;[destruct Shape as[->| (-> & _)];[exact Range|left;exact Range]|auto]|exact Outside].
+ split;[intros b len a Piece Cell;exact(Keep b len a(or_introl(or_intror Piece))Cell)|].
intros b len a[O|PeerRow]Cell.
* exact(Keep b len a(or_introl(or_introl O))Cell).
* exact(Keep b len a(or_intror PeerRow)Cell).
Qed.
End QalF.

Module QalQ.
Import Qa2 Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qfv Qar Qaq Qad QY QQ QU QT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Import QuG QaG QbW.
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qcd.
Import QFW QalF.
Import Qj8 QaD QrK QzM QnD Qjo QkQ Qac Qk2.
 
Definition Ybl2 {F}(x:state 64 F)log b len(extra:word 64->Prop):=
exists hp items count,Yo x hp /\aligned 3 hp /\w2n hp<=w2n Yy /\
FLOOKUP(globals x)journal_key=Some(ValWord count) /\
YcS x hp(fun c k=>(c=b /\k=len) \/ (c=log /\k=YH))items /\
List.NoDup(map Yv items) /\
(forall i tab,w2n i<w2n count ->Yj x(YgA log i)0=Word tab ->List.In tab(map Yv items)) /\
(forall t,extra t ->List.In t(map Yv items)).
Definition Ybtq {F}(x:state 64 F)log b len:=Ybl2 x log b len(fun _=>False).

Lemma YdxG {F}(x y:state 64 F)hp owns items:
memory y=memory x ->memaddrs y=memaddrs x ->be y=be x ->
YcS x hp owns items ->YcS y hp owns items.
Proof.
intros Mem Dom Byte(Rows & Pairs);split;[|exact Pairs].
intros r I;destruct(Rows r I)as((Base & Width & Wide & Rep) & Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ylh x y hp hp _ _ _(table_lanes r)_ Rep(N.le_refl _)Width eq_refl Dom Byte).
intros;now rewrite Mem.
Qed.

Lemma Ybr9 {F}(x y:state 64 F)log b len extra:
Yl y=Yl x ->Ybl2 x log b len extra ->Ybl2 y log b len extra.
Proof.
intros Same(h & items & count & P & A & L & N & Gr & ND & C & Covered).
assert(Mem:memory y=memory x)by exact(f_equal(@memory 64 F)Same).
exists h,items,count;unfold Yo;rewrite(f_equal(@globals 64 F)Same:globals y=globals x).
refine(conj P(conj A(conj L(conj N(conj _(conj ND _)))))).
- exact(YdxG x y h _ items Mem(f_equal(@memaddrs 64 F)Same)(f_equal(@be 64 F)Same)Gr).
- split;[unfold Yj;rewrite Mem;exact C|exact Covered].
Qed.

Lemma Yf39 {F}(s t:state 64 F)hp owns items tab key rv r:
mapped s ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YcS s hp owns items ->List.NoDup(map Yv items) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
List.In tab(map Yv items) ->Yv r=tab ->YaM s hp r ->YV5 hp r key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
(evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t) \/
(exists value,Ya s(strlit "value")value /\evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t))) ->
exists stop items',Yo t stop /\aligned 3 stop /\w2n stop<=w2n Yy /\
YcS t stop owns items' /\map Yv items'=map Yv items /\
(forall b n a,owns b n ->YA b n a ->memory t a=memory s a) /\
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key.
Proof.
intros M H Al Lim Gr ND Bounds I Addr Row J T K Run.
apply in_map_iff in I as(q & Eq & I).
assert(q=r)by(apply(Ya6 s hp hp q r(proj1(proj1 Gr q I))(proj1 Row));congruence).
subst q;apply in_split in I as(pre & post & ->);rewrite <-Addr in T.
destruct Run as[Del|(v & V & SetRun)].
- destruct(evaluate_invariants _ _ _ _ Del)as(D & _ & B & _).
pose proof(Yu7 s t r hp rv(proj1 Row)(proj1 M)T Del)as Writes.
destruct(Yb9T s t hp owns pre r post Gr ND D B Writes
(proj1(Yadt s t hp r rv(proj1 Row)(proj2 Row)(proj1 M)T Del)))as(G & W).
exists hp,(pre++r::post).
assert(Ptr:Yo t hp)by(unfold Yo;rewrite(delete_global_read s t(strlit "heap_ptr")rv ltac:(cbn;auto)(proj1 M)Del);exact H).
refine(conj Ptr(conj Al(conj Lim(conj G(conj eq_refl(conj W _)))))).
exact(YbD journal_key _(Ybw journal_key 10)(Yh guestFn_htab_del)
ltac:(vm_compute;reflexivity)s t _(proj1 M)Del).
- assert(Ne:forall q,List.In q(pre++post) ->Yv r<>Yv q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yv pre)(map Yv post)(Yv r)ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(Yz2 s hp owns _(r::pre++post)
(fun a=>proj2(middle_members pre post r a))Gr)as Group.
destruct(YdA8 s t hp owns r(pre++post)key v rv Row Group Ne Bounds(YbIP hp r key J)H Al Lim M T K V SetRun)
as(top & arrays & P & At & Span & Origin & Ready & Members & Keep).
exists top,(pre++Ydt r arrays::post).
refine(conj P(conj At(conj(proj2 Span)(conj _(conj _(conj _ _)))))).
+ exact(Yz2 t top owns _ _(fun a=>proj1(middle_members pre post(Ydt r arrays)a))Members).
+ rewrite !map_app;reflexivity.
+ intros b n a O A;exact(Keep b n a(or_introl O)A).
+ exact(YbD journal_key _(Ybw journal_key 10)(Yh guestFn_htab_set)
ltac:(vm_compute;reflexivity)s t _(proj1 M)SetRun).
Qed.

Import QZ.
Lemma YeCN {F}(w en fin:state 64 F)log b len extra tab count hp r key rv:
Ybl2 w log b len extra ->88<=w2n b ->24<=len ->w2n b+len<=w2n hp ->
88<=w2n log ->w2n log+YH<=w2n hp ->
FLOOKUP(globals w)journal_key=Some(ValWord count) ->w2n count<=YbC ->
w2n(count-n2w 1)%w<w2n count ->Yj w(YgA log(count-n2w 1)%w)0=Word tab ->
Yl en=Yl(set_global journal_key(ValWord(count-n2w 1)%w)(dec_clock w)) ->
mapped en ->Yo en hp ->Yv r=tab ->YaM en hp r ->YV5 hp r key ->
Ya en(strlit "t")tab ->Ya en(strlit "key")key ->
(evaluate(Yh guestFn_htab_del,en)=(Some(panSem.Return rv),fin) \/
(exists value,Ya en(strlit "value")value /\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin))) ->
Ybl2 fin log b len extra /\forall a,YA b len a ->memory fin a=memory w a.
Proof.
intros(h & items & c & P & Al & Lim & N & Gr & ND & C & Covered)Lo Size Fit Lg End Count Cap Lt Tab Frame M H Addr Row J T K Run.
rewrite Count in N;injection N as <-.
assert(Mem:memory en=memory w)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals en=globals w |+(journal_key,ValWord(count-n2w 1)%w))by exact(f_equal(@globals 64 F)Frame).
assert(E:Yo en h)by(unfold Yo;rewrite Gl,FLOOKUP_UPDATE;exact P).
unfold Yo in E,H;rewrite H in E;injection E as <-.
assert(Ge:=YdxG w en hp _ items Mem(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame)Gr).
destruct(Yf39 en fin hp _ items tab key rv r M H Al Lim Ge ND
ltac:(intros base bytes[[-> ->]|[-> ->]];[auto|split;[exact Lg|split;[vm_compute;discriminate|exact End]]])
(C _ _ Lt Tab)Addr Row J T K Run)as(top & items' & Ptr & A & Max & G & Eq & W & Name).
split.
- exists top,items',(count-n2w 1)%w.
refine(conj Ptr(conj A(conj Max(conj _(conj G(conj _ _)))))).
+ rewrite Name,Gl,FLOOKUP_UPDATE;reflexivity.
+ now rewrite Eq.
+ split;[|now rewrite Eq].
intros i dst I Slot;rewrite Eq;apply(C i dst ltac:(lia)).
destruct(Yxp log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(B & U).
unfold Yj in *;rewrite(W log YH _(or_intror(conj eq_refl eq_refl)))in Slot.
* now rewrite Mem in Slot.
* unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros a Q;rewrite(W b len a(or_introl(conj eq_refl eq_refl))Q);now rewrite Mem.
Qed.

Definition YHF {F}(x y:state 64 F)log:=
forall b len extra,88<=w2n b ->24<=len ->(forall hp,Yo x hp ->w2n b+len<=w2n hp) ->
Ybl2 x log b len extra ->Ybl2 y log b len extra /\forall a,YA b len a ->memory y a=memory x a.

Lemma pass_frame {F}(x y:state 64 F)log:Yl y=Yl x ->YHF x y log.
Proof.
intros E b len extra _ _ _ G;split;[exact(Ybr9 x y log b len extra E G)|].
intros a _;exact(f_equal(fun z:state 64 F=>memory z a)E).
Qed.

Lemma Yaba {F}(x y z:state 64 F)log:Yl z=Yl y ->YHF x y log ->YHF x z log.
Proof.
intros E P b len extra L N Fit G;destruct(P b len extra L N Fit G)as(Gr & W).
split;[exact(Ybr9 y z log b len extra E Gr)|].
intros a A;rewrite(f_equal(@memory 64 F)E:memory z=memory y);exact(W a A).
Qed.
End QalQ.

Module Qakg.
Import QaV.
Import Qbp Qrd QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Import RegisteredStackPhrase Qay QaH QzF QeO Q5c QdS QaK Qdu QtS.
Import Qah.
Import Ast.
Import QN QT.
Import QfF.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qv2 QMm Q6D QaD Qj8 QeL Qjg Qas QdO.
Import QIp Qh9 Qa2 Qbv Qdu Qek QY QU Qaf.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].

Import QBL.
Definition YQk(op:word 64):bool:=
match YfR op dispatcher with
|Some(_,Some p)=>forallb(fun key=>call_global_check key(preserves_key key 8)p)rollback_counter_keys
|_=>false
end.
Lemma YQp {F}(s t:state 64 F)op:
mapped s ->eval s Yan=Some(ValWord op) ->YQk op=true ->
evaluate(Yz,s)=(None,t) ->
forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Fetch Check Call key In.
unfold YQk in Check;destruct(YfR op dispatcher)as[[d[p|]]|]eqn:R in Check;try discriminate Check.
assert(Keep:forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->FLOOKUP(globals z)key=FLOOKUP(globals s)key).
{ intros z r Exec.
destruct(YkK _ _ _ R(YaY s op)eq_refl)as(_ & Same & _);rewrite Same in Exec.
exact(YbD key _(Ybw key 8)p(proj1(forallb_forall _ _)Check key In) (YaY s op)z r(proj1 M)Exec). }
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- exact(Keep z _ Run).
- pose proof(YP _(YaY s op)_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
change(FLOOKUP(globals(Yl t))key=FLOOKUP(globals s)key);rewrite End.
refine(eq_trans _(Keep z _ Run)).
exact(YbD key _(Ybw key 6)Ymd
ltac:(destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)entry u _(proj1 Mz)Body).
Qed.

Lemma YcMG b:144<=b<=159 \/b=53 \/b=86 \/b=87 \/b=231 \/b=232 ->YQk(n2w b)=true.
Proof.
intros[Range|[->|[->|[->|[->| ->]]]]];[|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity].
assert(In:List.In b[144;145;146;147;148;149;150;151;152;153;154;155;156;157;158;159])by(cbn;lia).
refine(proj1(forallb_forall(fun n=>YQk(n2w n))_)_ b In);vm_compute;reflexivity.
Qed.
End Qakg.

Module QayP.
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
Import alignment.
Import Ast.
Import Parameters.

Import Parameters SourceSemantics.
Import SourceSemantics.
Import Base.
Import list.
Import finite_map alist.
Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import HostMemory.
Import SourceSemantics Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi.
Import Qbc QbN Q5e QcE Qf2 QaY Q3T QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QrJ QfB QDS QrA QakP QTJ QTU.
Import QT4 QUC Qals Qar Qcd QlE QrC Q4D QF6 QXu Qjo QkQ.
Import QeE Qs5 Qe0 Qh6 Qa4 Qbd Qea Qmx QFL QgP Qja QaI.
Import Qc9 Qds QQ QQq Qti QwR QakA Q23 Qala QaiQ QbI Qco.
Import QfL Qe2 Qdk Qo0 QkA QfJ QBA QcD QakQ QajT QbT QJ.
Import Qaf QbJ QG Qac Qg0 QiA Qzl QYj Qim.
Import Qat Qfe QgM QUh QFe QWF QXE QakB QNM Qmy.
Import QhU QdK QaS Qoi Q6e Qay QaH QuL Qme Qfi.
Import Qb6 QmE Qgn QgV QaC QmG Qa7 Qap Qdl Qik Qk9 Qgk.
Import QkN Qid QlN QsR QuM Qd0 QnO QwW QHY QLC Qa0 Qex.
Import Q7t QajA QwH Qki Q2i QagC Q2w Qjd Qk3 Q0N Qak1.
Import QxH Qdx QnG Qfu Qah6 QZa Qvx Q1D QHa Q1g QiL Q27.
Import QIC Q2V Q4p Q4q Q5B QJ1 Q1h QlD QYM QYB.
Import Qaas Qmi QkU Qai8 Qah5 Q4T QHy Q8k Q3Z Qalq Qal5.
Import QamO QwX Q54 Qami QamP QamE Qanx Qal4 QamT QQp Qanz.
Import Qaih QanA Q6L Qr4 Q8Y Qany QanB QQF.
Import QMs QsO QmM QPv QOV QPI Qtc QPJ QxJ QJ0 Qf4.
Import QeQ QNv QPp QP0 Qra QPK QQz QaG QQo Qgr QaA.
Import Qa9 QNQ QQW QQb QAb Qahm QVm QabX QalM Qamk Qaml.
Import QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H QTH QAu QamU Qfp Qli.
Import Qaoc Qani Qaec QGK QKv Qad1 QabT QOt.
Import QUH QanX Qal6 Qanh QTo QTp QQ7 QTG QT1 QTT QnD.
Import QBo QUQ Qbf Q7F QamJ QaaM QaO Qag Qcv QaP QbL.
Import Qfw QdF Qc7 Qbl QcG QkH Qai QbG Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR Qlh Qh3 Qi5 Qda QiE QhT QlS.
Import Qlx QlU Qhg QjT Qls QlW QlX Qlw Qdp.
Import QmB Qnd Qud Qbs Qlm QtH Qq8 Qgt Q7T QnP Q5m.
Import Qapy QaqI QI7 QzT Qkr QiG Qqq QIJ QNn QSp QSB QO7.
Import Qde Qe4 QarI QaW QcN QPj QRU QRf QS5 QUT Qao6.
Import QOX QNq Qmo QfI Qfo Qei Qax QagD Qao Qch QDf QLZ.
Import QaZ QbB QarK Qasg Qab Qr1 QXW Qew QxM.
Import QbU Qbw ProtectedGlobal Qd3 Q94 Qam QcQ QadL Qag8 Q0O.
Import Qaad QafY Qo2 Qapl Q75 Qaqh QbD QpL QqR Qa8 Ql8.
Import Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ QBH QbF Qft.
Import Qkp QnN QnS Qac1 QiW QhO Qalt QdS Qakc Qagu QXM QXj.
Import Q3S QaQY QdR QaT.
Import QkP Qaw Qbb QhD QaQl QaRJ QeB QaRA Qeb Qaym.
Import QLU Qbm Qbx QwO QbM Qbn QjS Qk2 Qfv QaOB QaJK Q3n.
Import Qdr QapV Qazj QM0 QaHT Q21 QaDm Qvd Qbi QaQ1 QzP.
Import QaJI QaJJ QaII QaNS QKs Q9o QaC2 QasJ QKy QaHV QaDK Qsz.
Import QaCc Qjc QV0 QeS QmZ QhP QbP Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2.
Import QeK QdQ Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qnm Qlt Qjl Qoo Qog Qna QoO QoN QpC QoP QoV.
Import Qoe QoR QiQ Qpm Qoz QlP Qe5 Qa2 QoS Qn6 QiC Qm1.
Import QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy.
Import Qpt Qm2 Qan Qjr QbY Qjv Ql9 QcS Qaj Qau QbO QkR.
Import Qk0 QiB QaN QcA Qcu Qf9 QfE Qrv Qpw Qn3 Qp3 QMi.
Import QcI Qdg Qlb QpR QfC Qd8 QeZ QeM Qdv QxU QBB QCl.
Import QBU QlA Qct Qb0 Qg1 QRB Qiz QSS QiZ QJW Q51 QsL.
Import Qauh Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu QpH.
Import QaDd Qfb QaKt QfX QA2 QaPK QdV QfT QcT QpO Qpn QkX.
Import QlY Qtl Qf0 Qir Qcp Qx0 Qdy Qev Qd4.
Import QcF Q34 Q4Y QGp Q4r QjW Q0c Q5b Qaat Qjb QbW.
Import Qcb Qi4 Q9b QfV Qfh QgL Qgu Qby Qba Qbk Qfz Qfj.
Import QbH QaU Qc0 Qfa QfA Qdb QeA Qbz Qef QdD Qdo.
Import Qc8 Qfl Qez Qe8 QfH QfK Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe.
Import Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qg3 Qf5 QbR Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qaz Qfd Qe3.
Import Qb4 Qfy QaD QcV Qhy Qb5 QbX QfS Qcq Qii Qjx Qdw.
Import QfN QfW Qcs Qjk QgJ QcP QaKz Qamo QXN Qip QaNj.
Import QaRL QaO5 QaQs QaMP Qanc QaRM QanT QhQ QbK Qs1.
Import QabY QOY QYV QR4 Qafc Qaft QaeI QoG Qn4.
Import QMS Qr7 QNk QOP QFl Qa5 QsH QNH Qasd Qapk.
Import Qagc Qavq QLr QavH QatH Qav3 Qawh Qazh.
Import QawE QayI Qav1 QazC QbA QazY Qavi QatI Qaz1 Q80.
Import QazX QaBU QaCB QayK QWX QaAL QayJ QaAx QaDj QaK6 QaPM QaPN.
Import QaPO Qal3 QaCe QaEv Qaja QaPP QaIe QaO2 QaRK QaQm QgF QcL.
Import QjZ Qas7 Qiq QQh Ql7 QA4 QFT QagF Qaw1 Qqh Qazk.
Import QanY QajU QaUv QaWN QcX QaQ3 QaMS QaMJ QyO Qs8 QnT.
Import Qoj QJM QJD Qou QvJ QKk QKa Q7Q Qcz QaKc Qcn QaKw.
Import Qbg Qmd Q6N QatJ QtX QN9 QaAi Qaqr QaE0 QamW QaLf QaPR.
Import QaO9 QaOC QpJ QaPS Qafv QaYI QaPT QaC3.
Import QFq Qas QaPa.
Import QaZ0 Qox Qsw Qa1 QaK Qca Qbj.
Import QacD Qc1.
Import QF3 QhA QAn QqY Qy2 QuA Qdc QarJ QaiP Qa5m Qf1 Qrw.
Import Qth Qaq9 Q7m QbhP Qa2X QUa QXm QbfR QaLI Qaun.
Import Qaqo QiI QdJ Qc4 QmA QzI QgC Qpv QasK QeU QjO QVJ.
Import QSj Qbll QjG Qxe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Definition YaZ2 {F}(s:state 64 F)bs pl rows n bo arr tx log region buf segments records zones:=
forall hp old fresh,Yo s hp ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp(Yda(Ybp bs pl rows n log bo arr region tx)tx)(old++fresh) ->
exists r,FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv r)) /\Yas r=60 /\w2n arr+128<=w2n(Yv r) /\
Yay s hp r /\Yat(YLc bs tx(old++fresh))r /\Yat(fun b len=>b=buf /\len=64)r /\
Ytz segments records zones r.

Lemma Yk7I {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:
Yl t=Yl s ->
YaZ2 s bs pl rows n bo arr tx log builder buf segments records zones ->
YaZ2 t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros Frame Index.
change(YaZ2(Yl t)bs pl rows n bo arr tx log builder buf segments records zones).
rewrite Frame;exact Index.
Qed.
End QayP.

Module Qdpv.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QF3 Qbll Qcb QaLI QbM.

Import QhA QjO QmA.
Import Qbm7 QayP Qi4.


 
Theorem YhWp {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,Yo s hp ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yat external item) ->
YaZ2 s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaZ2 t bs pl rows n bo arr tx log builder buf next records zones /\
(exists hp top r,Yo s hp /\Yo t top /\
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv r)) /\
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) /\
Yay s hp r /\Yay t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal Index Ext Run.
destruct G as(hp & old & fresh & H & Al & Limit & BsFit & TxFit & Bs & Ts & B & Y & ND & Gr & Bounds).
destruct(Index hp old fresh H B Y Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & SeparatedRanges).
set(extra:=fun b len=>YV r b len \/external b len).
assert(Extra:forall h,Yo s h ->forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros h P b len[Segment|Other];[|exact(BoundsExternal h P b len Other)].
unfold Yo in P;rewrite H in P;injection P as <-.
destruct Ready as(L & _ & Wide & Content);exact(YgU s hp _ _ _ _ Content L Wide b len Segment). }
assert(Sep:forall h xs ys,Yo s h ->List.Forall2(YaP s bs)(block_rows++[YaC])xs ->
List.Forall2(YaP s tx)tx_rows ys ->YdC s h owns(xs++ys) ->
forall item,List.In item(xs++ys) ->Yat extra item).
{ intros h xs ys P B' Y' Gr' item In b len c k[Segment|Other]Field.
2:{ exact(ApartExternal h xs ys P B' Y' Gr' item In b len c k Other Field). }
destruct(Ypk s hp h bs tx _ _ old fresh xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-).
pose proof(Apart c k b len(or_intror(or_intror(ex_intro _ item(conj In Field))))Segment)as Separate'.
unfold YS in *;tauto. }
assert(Orig:YaV s bs pl rows n bo arr tx log builder)by(exists hp,old,fresh;tauto).
assert(QueryWithIndex:forall h xs ys,List.Forall2(YaP s bs)(block_rows++[YaC])xs ->
List.Forall2(YaP s tx)tx_rows ys ->YdC s h owns(xs++ys) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/extra b len \/
exists q,List.In q(xs++ys) /\Yv q<>tab /\YV q b len) /\YA b len a).
{ intros h xs ys X Z All a Q;destruct(Query h xs ys X Z All a Q)as(b & len & R & W).
exists b,len;split;[unfold extra;tauto|exact W]. }
destruct(YcRj s t bs pl rows n bo arr tx log builder in_block row tab key value ret extra
Orig Member Slot M T K V Fit QueryWithIndex Extra Sep Run)as(top & os & fs & P & Align & Hi & Bo & Tf & Full & Grow & Keep & _).
assert(SameName:FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true))
by(exact(Yao _ _(proj1 storage_allocation_keeps_index) (Yh guestFn_htab_set,s)(proj1 M)eq_refl _ _ Run)).
assert(ReadyAtExit:Yay t top r).
{ pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(Yfr s t hp top _ _ _(table_lanes r)_ Content(Grow hp H)W eq_refl Dom Endian).
intros b len x Seg Cell;exact(Keep b len x(or_intror(or_introl Seg))Cell). }
split;[|exists hp,top,r;exact(conj H(conj P(conj Name(conj SameName(conj Ready ReadyAtExit)))))].
intros h xs ys P' B' T' Gr';unfold Yo in P';rewrite P in P';injection P' as <-.
destruct(Ypk t top top bs tx _ _ os fs xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
exists r;split.
- now rewrite SameName.
- split;[exact Width|split;[exact Order|split]].
+ exact ReadyAtExit.
+ split;[|split;[exact Scratch|]].
* intros b len c k Own Seg;destruct Own as[Pfx|[Tx|(q & In & Sq)]].
-- exact(Apart b len c k(or_introl Pfx)Seg).
-- exact(Apart b len c k(or_intror(or_introl Tx))Seg).
-- destruct(proj2(proj1 Full q In)c k b len(or_intror(or_introl Seg))Sq);unfold YS;auto.
* intros b len Piece;destruct(SeparatedRanges b len Piece)as((p & size & Owned & L & U) & Away).
split;[exists p,size;auto|exact Away].
Qed.
End Qdpv.

Module Qdpw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Qaym Q3n ProtectedGlobal Qc7 Qa2X QLU QaL.
Import QF3 Qaqo QbM.
Import Qf8 Qaz QjW Qbc Q4A.
Import QhA Qac.
Import QbCI QayP Qi4.


 
Theorem Yk7J {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:
let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
YaV s bs pl rows n bo arr tx log builder ->
YaZ2 s bs pl rows n bo arr tx log builder keybuf segments records zones ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n buf)52 ->
YaZ2 t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf Low Hi Early Group Index Globals D Byte Around.
destruct Group as(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds).
destruct(Index hp old fresh H B T Gr)as(r & Name & Width & Order & Ready & Apart & Scratch & Catalog).
pose proof(Qf8.active_key_region bs pl rows n bo arr tx log builder)as Region.
intros h xs ys Ph B' T' Gr';unfold Yo in Ph;rewrite Globals,H in Ph;injection Ph as <-.
assert(Keep:forall x,active_record_cells bs tx(old++fresh)x ->memory t x=memory s x).
{ intros a[Bound|[Bound|(q & b & len & R & Seg & Cell)]];apply Around.
- unfold YA in Bound;lia.
- unfold YA in Bound;lia.
- pose proof(proj2(proj1 Gr q R)_ _ _ _ Region Seg);unfold YS,buf in *;unfold YA in Cell;lia. }
destruct(Ya0l s t bs tx hp hp _ old fresh xs ys ltac:(lia)TL(N.le_refl _)B T Gr D Byte Keep B' T' Gr')as(<- & <-).
exists r;split;[now rewrite Globals|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yfr s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl D Byte _).
intros b len x Seg Cell;apply Around;pose proof(Yc1 s hp r b len Ready Seg);unfold YA in Cell;right;lia.
Qed.
End Qdpw.

Module QcFb.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA.
Import QqY QayP Qi4 QAn.

Example witness_preserves_storage_index:forallb(Qah.entry_ok(Yae true)Yq1)(functions guestAst)=true /\keeps_key(Yae true)Yq1 after_block_read=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Lemma Yk7z {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:
YaV en bs pl rows n bo arr tx log builder ->Yo en hp ->
Yo last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
FLOOKUP(globals last)(Yae true)=FLOOKUP(globals en)(Yae true) ->
YaZ2 en bs pl rows n bo arr tx log builder buf segments records zones ->
YaZ2 last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros(h & old & fresh & Ptr & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds)Hp H Align Span G T Dom Byte Old Name Index.
unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr as <-.
set(owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx).
assert(Bo:List.Forall2(YaP last bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tf:List.Forall2(YaP last tx)tx_rows fresh).
{ apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Old;lia]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Full:YdC last next owns(old++fresh)).
{ apply(YwA en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros r b len a R Sg[L E];destruct(proj1 Gr r R)as(Ready & Apart).
destruct(Yc1 en hp r b len Ready Sg)as(Lo & End).
assert(ApartPrefix:YS(n2w 88)(w2n bs+80-88)b len).
{ apply Apart;[left;unfold Ybp;right;right;right;right;right;auto|exact Sg]. }
unfold YS in ApartPrefix;change(w2n(n2w 88:word 64))with 88 in ApartPrefix;destruct ApartPrefix;apply Old;try lia.
destruct Ready as(BaseR & _);unfold sourceBase in BaseR;lia. }
intros h xs ys P B' T' Gr';unfold Yo in P;rewrite H in P;injection P as <-.
destruct(Ypk last next next bs tx _ _ old fresh xs ys _ _ Bo Tf Full B' T' Gr')as(<- & <-).
destruct(Index hp old fresh Hp Block Tx Gr)as(r & Global & Width & Order & Ready & Apart & Scratch & Catalog).
exists r;split;[now rewrite Name|split;[exact Width|split;[exact Order|split;[|exact(conj Apart(conj Scratch Catalog))]]]].
pose proof Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yfr en last hp next _ _ _(table_lanes r)_ Content(proj1 Span)W eq_refl Dom Byte _).
intros b len x Seg[Cell End];pose proof(Yc1 en hp r b len Ready Seg).
pose proof(Apart(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as Away.
unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away;unfold sourceBase in L;apply Old;lia.
Qed.
End QcFb.

Module QbN0.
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
Import alignment.
Import Ast.
Import Parameters.

Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import SourceSemantics.
Import HostMemory.
Import list.
Import finite_map alist.
Import Parameters SourceSemantics.
Import Base.
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL.
Import QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad QJ Qaf Qbl.
Import QcG QkH QbJ Qg0 Qai QbG QG Qg7 QfO Qcg Qaa.
Import Qlf QlQ QlR QiA QfJ Qdk QcD Qc9 Qds Qlh Qh3.
Import Qi5 Qac Qda Qf4 QiE QaS QhT Qfu QlS QhU QdK Qlx.
Import QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2.
Import Qaq QfL QbT Qdp QY Qd0 QaI QmB Qea Qki QgP Qja.
Import QlD Qmi Qk3 Qjd QkU QiL Qh6 QXM QXj Qli QI7 Q3S.
Import QkA Qco QaQY QaO.
Import QdR QaT QbI QkP Qaw Qlm Qbb QaB QaX QhD QaQl.
Import QaRJ Qah Qgt QeB QaRA Qeb Qaym QLU Qbm Qa9 Qar.
Import Qbx Qa4 QwO QaG QbM Qbn QjS Qe0 Qk2 Qfv QaOB QaJK.
Import Qc2 QfZ Qav Qpi Qbc QbN Q5e QcE Qf2 QaY Q3T QmM.
Import Qd3 QrJ Q94 Qak Qkr Qqq QfB Qbs Q23 Qe4 Qam Q3n.
Import Qdr Qbw QapV Qazj QM0 Qab QaHT Qew Q21 QaDm Qvd.
Import Qax Qbi QaQ1 Qao Qch QzP QaJI QDf QaJJ QaII QaNS QKs.
Import Q9o QaC2 Qcd QasJ Qs5 QKy QaM QaHV QaDK Qmy Qsz QaCc.
Import Qjc Qoi QeE QV0 Qbf ProtectedGlobal QeS QmZ QhP QbP Qhp.
Import Qll Qio Qjs Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI.
Import Qay Qb3 Qh2 QeK QdQ Qhj Ql6 Qkk QnR Qmg Qfx.
Import Qdz Qm0 Qap QoA Qo1 QfI Qa0 QcJ Qnm Qlt Qjl.
Import Qa7 Qfe Qoo Qog Qna QoO QoN QpC QoP QoV Qoe.
Import QoR QiQ Qpm Qoz QlP Qe5 Qa2 QoS Qn6 QiC Qm1 QnI.
Import Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy Qpt.
Import Qm2 Qan Qjr QbY Qjv Ql9 QcS Qaj Qau QbO QkR Qk0.
Import QiB QaN QcA Qcu Qf9 QfE Qrv Qbt QbU Qpw Qn3 Qp3.
Import Qa8 QMi QcI Qdg Qlb QpR QfC Qd8 QeZ QeM Qdv Qde.
Import QxU QBB QCl QBU QlA Qct Qb0 Qg1 QRB Qiz QaH QiG.
Import QIJ QnG QNn QSp QSB QwR QQq QrA QDS Qti QO7 QRU.
Import QRf QPj QS5 Qr1 QSS QiZ QJW Q51 QsL Qauh.
Import Q75 Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu QpH.
Import QaDd Qfb QaKt QfX QA2 QaPK Qfo Qei QagD QLZ QaZ QbB.
Import QtH Qag8 Q0O Qaad QUh QafY Qgn QFe Qo2 Q66 Qapl QmG.
Import QabT QWF Qaqh QbD QdV Qzl QfT QcT QpO Qpn QkX.
Import Qtc QlY Qtl Qf0 Qir Qcp Qx0 Qdy Qev.
Import Qd4 QcF Q34 Q4Y QGp Qfp Q4r QjW Q0c Q5b Qaat Qjb.
Import QbW Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).

 
Import Qi4.
Definition Yast {F}(ref:table_instance)(h0 buf:word 64)(owns:word 64->N->Prop)(s:state 64 F):=
exists hp ix,Yo s hp /\aligned 3 hp /\w2n h0<=w2n hp<=w2n Yy /\
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) /\Yas ix=60 /\Yay s hp ix /\Yat(YtV owns buf)ix /\Yv ix=Yv ref /\(ix=ref \/w2n h0<=w2n(array_keys(table_arrays_at ix))).
Lemma Yc1M {F} ref h0 buf owns(s t:state 64 F):
Yl t=Yl s ->Yast ref h0 buf owns s ->Yast ref h0 buf owns t.
Proof.
intros E(hp & ix & H & A & Rg & G & W & R & Sep & Addr & Orig).
exists hp,ix;split;[change(Yo(Yl t)hp);now rewrite E|split;[exact A|split;[exact Rg|]]].
split;[change(FLOOKUP(globals(Yl t))(Yae true)=Some(ValWord(Yv ix)));now rewrite E|split;[exact W|split;[change(Yay(Yl t)hp ix);now rewrite E|auto]]].
Qed.
Section Alloc.
Context {F:Type}(initial:state 64 F)(root:prog 64)(start:state 64 F)(h0 buf:word 64)(owns:word 64->N->Prop).
Hypothesis M:mapped initial.
Hypothesis Base:base_addr initial=n2w sourceBase.
Hypothesis Root:reached QG.entry_call initial root start.
Hypothesis Owned:forall b len,owns b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h0.
Hypothesis Away:forall b len,owns b len ->YS b len buf 64.
Hypothesis BufLow:88<=w2n buf.
Hypothesis BufHigh:w2n buf+64<=w2n h0.
Hypothesis BufAl:aligned 3 buf.
Hypothesis Low:sourceBase<=w2n h0.
Context(ref:table_instance).
Lemma YcvI:forall s t rv,reached root start(Yhh true)s ->Ya s(strlit "kb")buf ->
Yast ref h0 buf owns s ->evaluate(Yhh true,s)=(Some(panSem.Return rv),t) ->
Yast ref h0 buf owns t /\Yb0 owns s t.
Proof.
intros s t rv At K Live Run.
pose proof(Yn _ _ _ _ _ _ Root At)as RootA.
pose proof(path_mapped _ _ _ _ M RootA)as Ms;pose proof(proj1 Ms)as C.
destruct Live as(hp & r & H & A & (Lo & Max) & Name & Width & Ready & Apart & Addr & Prior).
destruct(Ydk3 true s t rv C Run)as(en & z & ret & Site & SetRun & End).
destruct(Ycg8 true s en C Site)as(tab & key & val & Table & T & Kk & V).
rewrite(proj2(Yam _ _(proj1 storage_allocation_keeps_index)_ _ _ _ C(proj2 storage_allocation_keeps_index)Site)),Name in Table;injection Table as <-.
pose proof(YdkY true s en buf C K Site)as Arg.
destruct(Yo8 YaLs(Yhh true)s en setter(w2n hp)
setter_floor_checked C ltac:(vm_compute;reflexivity)(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Site eq_refl)as(h & Ptr & Grow & Limit).
assert(SB:sourceBase<=w2n hp)by lia.
destruct(YhcL initial s en M Base RootA(ex_intro _ hp(conj H(conj SB(conj Max A))))Site)
as(h' & P & _ & _ & Al).
rewrite Ptr in P;injection P as <-.
assert(Live:Yay en h r).
{ destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yfr s en hp h _ _ _(table_lanes r)_ Content Grow W eq_refl(YbN _ _ _ _ Site)(reached_byte_order _ _ _ _ Site)_).
intros b len a Seg Cell;destruct(YgU s hp _ _ _ _ Content L Wide b len Seg)as(_ & _ & B).
pose proof(Apart buf 64 b len(or_intror(conj eq_refl eq_refl))Seg)as Ap2.
apply(Yboj true s en hp buf Ms H Max K ltac:(pose proof(w2n_lt h0);lia)Site a);unfold YA in Cell;unfold YS in Ap2;lia. }
assert(Bounds:forall b len,YtV owns buf b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n h).
{ intros b len[O|(-> & ->)];[specialize(Owned b len O)|];lia. }
destruct(YdSV en z h r buf val ret owns(path_mapped _ _ _ _ Ms Site)Ptr Al Limit ltac:(lia)Live Apart
Bounds BufAl ltac:(pose proof(w2n_lt h0);lia)T Arg V SetRun)
as(top & arrays & Hp & Ag & Span & New & Away2 & Rel & Words).
assert(Glob:FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true)).
{ exact(Yao _ _(proj1 storage_allocation_keeps_index)(Yhh true,s)C(proj2 storage_allocation_keeps_index)_ _ Run). }
split.
- exists top,(Ydt r arrays);split;[change(Yo(Yl t)top);rewrite End;exact Hp|split;[exact Ag|split;[lia|]]].
split;[rewrite Glob;exact Name|split;[exact Width|split;[|split;[exact Away2|split;[exact Addr|destruct Rel as[Eq|GrowA];[now rewrite Eq|right;cbn;lia]]]]]].
change(Yay(Yl t)top(Ydt r arrays));rewrite End;exact New.
- intros b len x O Cell;change(memory(Yl t)x=memory s x);rewrite End.
change(memory z x=memory s x);rewrite(Words b len x(or_introl O)Cell).
pose proof(Away b len O)as Ap2;specialize(Owned b len O).
apply(Yboj true s en hp buf Ms H Max K ltac:(pose proof(w2n_lt h0);lia)Site x);unfold YA in Cell;unfold YS in Ap2;lia.
Qed.

End Alloc.
End QbN0.

Module Qbwm.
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
Import alignment.
Import Ast.
Import Parameters.

Import words alignment.
Import panSem.
Import alist.
Import panProps.
Import SourceSemantics.
Import HostMemory.
Import list.
Import finite_map alist.
Import Parameters SourceSemantics.
Import Base.
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL.
Import QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad QJ Qaf Qbl.
Import QcG QkH QbJ Qg0 Qai QbG QG Qg7 QfO Qcg Qaa.
Import Qlf QlQ QlR QiA QfJ Qdk QcD Qc9 Qds Qlh Qh3.
Import Qi5 Qac Qda Qf4 QiE QaS QhT Qfu QlS QhU QdK Qlx.
Import QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2.
Import Qaq QfL QbT Qdp QY Qd0 QaI QmB Qea Qki QgP Qja.
Import QlD Qmi Qk3 Qjd QkU QiL Qh6 QXM QXj Qli QI7 Q3S.
Import QkA Qco QaQY QaO.
Import QdR QaT QbI QkP Qaw Qlm Qbb QaB QaX QhD QaQl.
Import QaRJ Qah Qgt QeB QaRA Qeb Qaym QLU Qbm Qa9 Qar.
Import Qbx Qa4 QwO QaG QbM Qbn QjS Qe0 Qk2 Qfv QaOB QaJK.
Import Qc2 QfZ Qav Qpi Qbc QbN Q5e QcE Qf2 QaY Q3T QmM.
Import Qd3 QrJ Q94 Qak Qkr Qqq QfB Qbs Q23 Qe4 Qam Q3n.
Import Qdr Qbw QapV Qazj QM0 Qab QaHT Qew Q21 QaDm Qvd.
Import Qax Qbi QaQ1 Qao Qch QzP QaJI QDf QaJJ QaII QaNS QKs.
Import Q9o QaC2 Qcd QasJ Qs5 QKy QaM QaHV QaDK Qmy Qsz QaCc.
Import Qjc Qoi QeE QV0 Qbf ProtectedGlobal QeS QmZ QhP QbP Qhp.
Import Qll Qio Qjs Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI.
Import Qay Qb3 Qh2 QeK QdQ Qhj Ql6 Qkk QnR Qmg Qfx.
Import Qdz Qm0 Qap QoA Qo1 QfI Qa0 QcJ Qnm Qlt Qjl.
Import Qa7 Qfe Qoo Qog Qna QoO QoN QpC QoP QoV Qoe.
Import QoR QiQ Qpm Qoz QlP Qe5 Qa2 QoS Qn6 QiC Qm1 QnI.
Import Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm Qqn Qqy Qpt.
Import Qm2 Qan Qjr QbY Qjv Ql9 QcS Qaj Qau QbO QkR Qk0.
Import QiB QaN QcA Qcu Qf9 QfE Qrv Qbt QbU Qpw Qn3 Qp3.
Import Qa8 QMi QcI Qdg Qlb QpR QfC Qd8 QeZ QeM Qdv Qde.
Import QxU QBB QCl QBU QlA Qct Qb0 Qg1 QRB Qiz QaH QiG.
Import QIJ QnG QNn QSp QSB QwR QQq QrA QDS Qti QO7 QRU.
Import QRf QPj QS5 Qr1 QSS QiZ QJW Q51 QsL Qauh.
Import Q75 Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu QpH.
Import QaDd Qfb QaKt QfX QA2 QaPK Qfo Qei QagD QLZ QaZ QbB.
Import QtH Qag8 Q0O Qaad QUh QafY Qgn QFe Qo2 Q66 Qapl QmG.
Import QabT QWF Qaqh QbD QdV Qzl QfT QcT QpO Qpn QkX.
Import Qtc QlY Qtl Qf0 Qir Qcp Qx0 Qdy Qev.
Import Qd4 QcF Q34 Q4Y QGp Qfp Q4r QjW Q0c Q5b Qaat Qjb.
Import QbW Qcb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation setter:=(Yh guestFn_htab_set).

Import Qi4.
Import QbN0.
Import Qbf Qa4 Qc9 Qad.

 
Definition Yf86(ai si:table_instance):=Yat(YV ai)si /\Yat(YV si)ai.




Lemma Yb71 {F}(s:state 64 F)hp r:Yay s hp r ->forall c k,YV r c k ->w2n c+k<=w2n hp.
Proof. intros(B & _ & Wide & C)c k S;destruct(YgU s hp _ _ _ _ C B Wide c k S)as(_ & _ & Hi);exact Hi. Qed.

 
Lemma YkxB {F}(s:state 64 F)hp r:
Yay s hp r ->forall c k,YV r c k ->
(c=Yv r /\k=88) \/w2n(array_keys(table_arrays_at r))<=w2n c.
Proof.
intros(_ & _ & _ & C);destruct C as(_ & _ & _ & _ & _ & Shape).
assert(Lay:exists pos cap',YdP s(Yv r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))pos(Yas r)(table_stride r)cap' /\cap'=YcT(table_arrays_at r)).
{ destruct Shape as[(Lay & _ & _)|(pos & next & ((Lay & _) & _) & _)];[exists(n2w 0)|exists pos];eexists;split;[exact Lay|reflexivity|exact Lay|reflexivity]. }
destruct Lay as(pos & cap' & ((Hd & NE & OE) & K88 & KN & _) & ->).
intros c k S;destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;auto|right;lia|right;lia|right;lia].
Qed.

 



Import Qco Qds QBA QfJ QaI.

Lemma Ybk9 {F}(s:state 64 F)tab off v v':Yaj s tab off v ->Yaj s tab off v' ->v=v'.
Proof. intros(_ & A)(_ & B);rewrite A in B;injection B as ->;reflexivity. Qed.

Lemma Yg8C(x y:N):x<dimword 64 ->y<dimword 64 ->(n2w x:word 64)=n2w y ->x=y.
Proof. intros Hx Hy E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by assumption;exact E. Qed.

 
Lemma YgxV {F}(s:state 64 F)stop tab size stride segs hp r:
YyJ s stop tab size stride segs ->Yay s hp r ->Yv r=tab ->
forall c k,YV r c k ->w2n tab<=w2n c /\w2n c+k<=w2n stop.
Proof.
intros(ks & ns & ord & half & L & Hd & _ & _ & _ & _ & _ & End & _)(B & W & Wide & C)Addr.
destruct C as(_ & _ & _ & _ & EndR & Shape).
assert(LH:exists pos next,YdP s(Yv r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))pos(Yas r)(table_stride r)(YcT(table_arrays_at r)) /\
Ydj s(Yv r)(n2w 0)next(YcT(table_arrays_at r))(table_stride r)).
{ destruct Shape as[(Lay & Hr & _)|(pos & next & ((Lay & Hr) & _) & _)];[exists(n2w 0),(n2w 1)|exists pos,next];exact(conj Lay Hr). }
destruct LH as(pos & next & Lr & Hr).
rewrite Addr in Lr,Hr.
pose proof L as((H88 & NO & OL) & K88 & KN & _ & _ & _ & S8 & S32 & S40 & _ & S48).
pose proof Lr as((H88' & NO' & OL') & K88' & KN' & _ & _ & _ & S8' & S32' & S40' & _ & S48').
pose proof(Ybk9 s tab 32 _ _ S32 S32')as Ek.
pose proof(Ybk9 s tab 40 _ _ S40 S40')as En.
pose proof(Ybk9 s tab 48 _ _ S48 S48')as Eo.
destruct(Hd 80(n2w(2*half))(or_intror(or_intror(or_introl eq_refl))))as(_ & C80).
destruct(Hr 80(n2w(YcT(table_arrays_at r)))(or_intror(or_intror(or_introl eq_refl))))as(_ & C80').
rewrite C80 in C80';injection C80' as Ec0.
pose proof(w2n_lt Yy);pose proof(w2n_lt stop).
assert(Ec:2*half=YcT(table_arrays_at r)).
{ change((2*half)mod dimword 64=YcT(table_arrays_at r)mod dimword 64)in Ec0.
rewrite !N.mod_small in Ec0 by lia;exact Ec0. }
pose proof(Ybk9 s tab 8 _ _ S8 S8')as Es0.
pose proof(w2n_lt ns);pose proof(w2n_lt(array_nodes(table_arrays_at r))).
assert(Sb1:stride<=w2n ns)by nia.
assert(Sb2:table_stride r<=w2n(array_nodes(table_arrays_at r)))by nia.
assert(Es:stride=table_stride r)by(apply Yg8C;[lia|lia|exact Es0]).
intros c k S;destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];rewrite ?Addr,<-?Ek,<-?En,<-?Eo,<-?Ec,<-?Es;lia.
Qed.

Import QeB QbM.
Example Ydz6:Yae false=strlit "bal_idx_accts" /\Yae true=strlit "bal_idx_stor".
Proof. vm_compute;split;reflexivity. Qed.

 
Theorem Yja7 {F}(s:state 64 F)lo buf ai si ha hs:
initialized_builder_tables s lo buf Yvp ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ai)) ->Yay s ha ai ->
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv si)) ->Yay s hs si ->
Yf86 ai si.
Proof.
intros Init Ga Ra Gs Rs.
destruct Ydz6 as(Na & Ns);rewrite Na in Ga;rewrite Ns in Gs.
cbn[initialized_builder_tables Yvp builder_name builder_size builder_stride]in Init.
destruct Init as(stop1 & _ & _ & _ & stop2 & G2 & _ & E2 & stop3 & G3 & _ & E3 & _).
rewrite G2 in Ga;injection Ga as Aa.
rewrite G3 in Gs;injection Gs as As.
pose proof(YgxV s stop2 _ _ _ _ ha ai E2 Ra(eq_sym Aa))as SpA.
pose proof(YgxV s stop3 _ _ _ _ hs si E3 Rs(eq_sym As))as SpS.
split.
- intros b n c k Sb Sc;destruct(SpA b n Sb)as(_ & HiA);destruct(SpS c k Sc)as(LoS & _);unfold YS;lia.
- intros b n c k Sb Sc;destruct(SpS b n Sb)as(LoS & _);destruct(SpA c k Sc)as(_ & HiA);unfold YS;lia.
Qed.
End Qbwm.

Module QbN1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Parameters.
Import Qaym QLU QarJ QdF QaiP Qa5m QaL QbO QfC Qah Qdw QfE Qao QcA Qcm Qcu Qaw QG QaN Qan Qf1 Qcg Qrw Qth Qax Qba Qd8 Qaq9 Q7m Qag.
Import QbhP Qvd QbM QKs Qa2X QUa QwO QaG QaDm Qazj.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QjS QXm Qlf QcG.
Import QbfR QaII Qbf Qk2 Qbg Qbl Qaq Qah.
Import QaLI QaJI QaJJ QaJK Qeb QiB QMi Qh3.
Import Qaun QF3 Qaqo.
Import QiI QdJ Qc4 QmA QzI QgC Qpv QasK QeU QjO QVJ.
Import QSj.
Import QhA QayP Qi4.
Import Qbwm QanY QbW Qcb QeB QbM.

 
Definition builder_indices_apart {F}(s:state 64 F):=
forall ai si ha hs,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ai)) ->Yay s ha ai ->
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv si)) ->Yay s hs si ->Yf86 ai si.

Lemma Yja4 {F}(s:state 64 F)lo buf:
initialized_builder_tables s lo buf Yvp ->builder_indices_apart s.
Proof. intros Init ai si ha hs;exact(Yja7 s lo buf ai si ha hs Init). Qed.






 



 



 
End QbN1.

Module QaE2.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import QF3 Qbll Qcb QaLI QbM.

Import QhA QjO QmA.


Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Qaym Q3n ProtectedGlobal Qc7 Qa2X QLU QaL.
Import QF3 Qaqo QbM.
Import QhA Qac.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QRt.
Open Scope N_scope.
Import alignment.
Import QgJ QcV.
Import Qaym Q3n ProtectedGlobal Qc7 Qa2X QLU QaL.
Import QF3 Qaqo QbM.
Import Qf8 Qaz QjW Qbc Q4A.
Import QhA Qac.

Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qf8 Qaz.
Import alignment.
Import QjG Qc4 QgC QjO QeU Qcb Qbpb.
Import QhA QWZ Qbm7.


Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 QbM QjS.



Import QayP Qi4 QhA QbCI Qbm7 QbNK QqY Qdpv Qdpw QcFb QAn.

Import QbN1 Qbwm QanY QbW Qcb Qbx QWZ Q3n Qbc.

 
Definition Y87 {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:=
Yp3 s bs pl rows n bo arr tx log builder buf segments records zones /\
YaZ2 s bs pl rows n bo arr tx log builder buf segments records zones /\
builder_indices_apart s.

 
Lemma YgBc {F}(s:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:
YaV s bs pl rows n bo arr tx log builder ->
Y87 s bs pl rows n bo arr tx log builder buf segments records zones ->
exists hp ai si,Yo s hp /\
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ai)) /\Yay s hp ai /\
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv si)) /\Yay s hp si /\
(forall b len,YV ai b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hp) /\
(forall b len,YV si b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hp) /\
Yat(fun b len=>b=buf /\len=64)ai /\Yat(fun b len=>b=buf /\len=64)si /\
w2n arr+128<=w2n(Yv ai) /\w2n arr+128<=w2n(Yv si).
Proof.
intros(hp & old & fresh & H & A & Max & BL & TL & _ & _ & B & T & _ & Gr & Bounds)(Ia & Is & _).
destruct(Ia hp old fresh H B T Gr)as(ai & Na & Wa & Oa & Ra & Pa & Ka & _).
destruct(Is hp old fresh H B T Gr)as(si & Ns & Ws & Os & Rs & Ps & Ks & _).
assert(Span:forall r,Yay s hp r ->Yat(YLc bs tx(old++fresh))r ->
forall b len,YV r b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hp).
{ intros r R P b len Seg;pose proof(Yc1 s hp r b len R Seg)as(L & E).
pose proof R as(Lo & _).
pose proof(P(n2w 88)(w2n bs+80-88)b len(or_introl(conj eq_refl eq_refl))Seg)as X;unfold YS in X.
change(w2n(n2w 88:word 64))with 88 in X;unfold sourceBase in Lo;lia. }
exists hp,ai,si;split;[exact H|split;[exact Na|split;[exact Ra|split;[exact Ns|split;[exact Rs|]]]]].
split;[exact(Span ai Ra Pa)|split;[exact(Span si Rs Ps)|exact(conj Ka(conj Ks(conj Oa Os)))]].
Qed.

 
Lemma YcfE {F}(s t:state 64 F)ai si ha hs ha' hs':
builder_indices_apart s ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ai)) ->Yay s ha ai ->
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv si)) ->Yay s hs si ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) ->
Yay t ha' ai ->Yay t hs' si ->builder_indices_apart t.
Proof.
intros Ap Ga Ra Gs Rs Ka Ks Ra' Rs' ai' si' ha2 hs2 Ga' Ra2 Gs' Rs2.
rewrite Ka,Ga in Ga';rewrite Ks,Gs in Gs';unfold ValWord in Ga',Gs'.
assert(Ea:Yv ai'=Yv ai)by congruence.
assert(Es:Yv si'=Yv si)by congruence.
rewrite(Ya6 t ha2 ha' ai' ai(YaO _ _ _ Ra2)(YaO _ _ _ Ra')Ea).
rewrite(Ya6 t hs2 hs' si' si(YaO _ _ _ Rs2)(YaO _ _ _ Rs')Es).
exact(Ap ai si ha hs Ga Ra Gs Rs).
Qed.

Lemma YhCE {F}(s t:state 64 F):Yl t=Yl s ->builder_indices_apart s ->builder_indices_apart t.
Proof.
intros E Ap ai si ha hs Ga Ra Gs Rs.
change(FLOOKUP(globals(Yl t))(Yae false)=Some(ValWord(Yv ai)))in Ga.
change(FLOOKUP(globals(Yl t))(Yae true)=Some(ValWord(Yv si)))in Gs.
change(Yay(Yl t)ha ai)in Ra;change(Yay(Yl t)hs si)in Rs.
rewrite E in Ga,Gs,Ra,Rs;exact(Ap ai si ha hs Ga Ra Gs Rs).
Qed.

 
Lemma Ycrw {F}(s t:state 64 F)hp r:
Yay s hp r ->memaddrs t=memaddrs s ->be t=be s ->
(forall b len a,YV r b len ->YA b len a ->memory t a=memory s a) ->Yay t hp r.
Proof. intros R D B K;exact(Yanz s t hp hp r R(N.le_refl _)D B K). Qed.
Lemma YdWn {F}(s t:state 64 F)bs pl rows n bo arr tx log builder buf segments records zones:
Yl t=Yl s ->
Y87 s bs pl rows n bo arr tx log builder buf segments records zones ->
Y87 t bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros E(Ia & Is & Ap);split;[exact(Yalj s t bs pl rows n bo arr tx log builder buf segments records zones E Ia)|].
split;[exact(Yk7I s t bs pl rows n bo arr tx log builder buf segments records zones E Is)|exact(YhCE s t E Ap)].
Qed.
Theorem Ye6n {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments records zones:
let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
YaV s bs pl rows n bo arr tx log builder ->
Y87 s bs pl rows n bo arr tx log builder keybuf segments records zones ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n buf)52 ->
Y87 t bs pl rows n bo arr tx log builder keybuf segments records zones.
Proof.
intros buf0 Low Hi Early Group(Ia & Is & Ap)Globals D Byte Around.
split;[exact(YbPH s t bs pl rows n bo arr tx log builder keybuf segments records zones Low Hi Early Group Ia Globals D Byte Around)|].
split;[exact(Yk7J s t bs pl rows n bo arr tx log builder keybuf segments records zones Low Hi Early Group Is Globals D Byte Around)|].
destruct(YgBc s bs pl rows n bo arr tx log builder keybuf segments records zones Group(conj Ia(conj Is Ap)))
as(hp & ai & si & H & Ga & Ra & Gs & Rs & Sa & Ss & _ & _ & Oa & Os).
assert(K:forall r,w2n arr+128<=w2n(Yv r) ->Yay s hp r ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r O R b len a Seg Cell;apply Around;pose proof(Yc1 s hp r b len R Seg);unfold YA in Cell;right;unfold buf0 in *;lia. }
exact(YcfE s t ai si hp hp hp hp Ap Ga Ra Gs Rs ltac:(now rewrite Globals)ltac:(now rewrite Globals)
(Ycrw s t hp ai Ra D Byte(K ai Oa Ra))(Ycrw s t hp si Rs D Byte(K si Os Rs))).
Qed.
Lemma Yg4z {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next buf segments records zones:
YaV en bs pl rows n bo arr tx log builder ->Yo en hp ->
Yo last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x) ->
FLOOKUP(globals last)(Yae false)=FLOOKUP(globals en)(Yae false) ->
FLOOKUP(globals last)(Yae true)=FLOOKUP(globals en)(Yae true) ->
Y87 en bs pl rows n bo arr tx log builder buf segments records zones ->
Y87 last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros G H0 H1 A R Bs Ts D B Mem Ka Ks(Ia & Is & Ap).
split;[exact(Yc8Z en last bs pl rows n bo arr tx log builder hp next buf segments records zones G H0 H1 A R Bs Ts D B Mem Ka Ia)|].
split;[exact(Yk7z en last bs pl rows n bo arr tx log builder hp next buf segments records zones G H0 H1 A R Bs Ts D B Mem Ks Is)|].
destruct(YgBc en bs pl rows n bo arr tx log builder buf segments records zones G(conj Ia(conj Is Ap)))
as(h & ai & si & H & Ga & Ra & Gs & Rs & Sa & Ss & _).
unfold Yo in H,H0;rewrite H0 in H;injection H as <-.
assert(K:forall r,(forall b len,YV r b len ->w2n bs+80<=w2n b /\w2n b+len<=w2n hp) ->
forall b len a,YV r b len ->YA b len a ->memory last a=memory en a).
{ intros r S b len a Seg Cell;apply Mem;destruct(S b len Seg);unfold YA in Cell;lia. }
exact(YcfE en last ai si hp hp hp hp Ap Ga Ra Gs Rs Ka Ks
(Ycrw en last hp ai Ra D B(K ai Sa))(Ycrw en last hp si Rs D B(K si Ss))).
Qed.


Theorem YfAy {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,Yo s hp ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yat external item) ->
Y87 s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Y87 t bs pl rows n bo arr tx log builder buf next records zones /\
(exists hp top r,Yo s hp /\Yo t top /\
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv r)) /\
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) /\
Yay s hp r /\Yay t top r) /\
(exists hp top r,Yo s hp /\Yo t top /\
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv r)) /\
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) /\
Yay s hp r /\Yay t top r).
Proof.
intros owns G Member Slot M T K V Fit Query BoundsExternal ApartExternal(Ia & Is & Ap)Ext Run.
destruct(Ydl7 s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Ia Ext Run)
as(A & (h1 & t1 & ai & H1 & T1 & Ga & Ka & Ra & Ra')).
destruct(YhWp s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
segments next records zones external G Member Slot M T K V Fit Query BoundsExternal ApartExternal Is Ext Run)
as(S & (h2 & t2 & si & H2 & T2 & Gs & Ks & Rs & Rs')).
split;[split;[exact A|split;[exact S|exact(YcfE s t ai si h1 h2 t1 t2 Ap Ga Ra Gs Rs Ka Ks Ra' Rs')]]|].
split;[exists h1,t1,ai;tauto|exists h2,t2,si;tauto].
Qed.
Theorem YhWq {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones(external:word 64->N->Prop):
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall hp old fresh,Yo s hp ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yat external item) ->
Y87 s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Y87 t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros;eapply proj1;eapply(@YfAy F);try eassumption.
Qed.
Theorem YhWr {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret buf segments next records zones:
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall hp old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s hp owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
Y87 s bs pl rows n bo arr tx log builder buf segments records zones ->
(forall b len,segments b len ->next b len) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Y87 t bs pl rows n bo arr tx log builder buf next records zones.
Proof.
intros owns G Member Slot M T K V Fit Query Index Ext Run.
eapply(YhWq s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf segments next records zones
(fun _ _=>False)G Member Slot M T K V Fit);[|intros;contradiction|intros ? ? ? ? ? ? ? ? ? ? ? ? Bad;contradiction|exact Index|exact Ext|exact Run].
intros hp old fresh B Y Gr a Q;destruct(Query hp old fresh B Y Gr a Q)as(b & len & R & W).
exists b,len;split;[tauto|exact W].
Qed.
End QaE2.

Module QaFg.
Import Base Classical.
Import words.
Import finite_map.
Import panSem.
Import Qjj QdJ Qc4 Qar Qaq Qa4 QbM QbW Qcb.

Open Scope N_scope.

Import QlH.

 
Definition YcKS {F}(s:state 64 F)hp directory segments records zones ceiling:=
Y2S s hp directory segments records zones ceiling /\
(forall item,FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv item)) ->
Yay s hp item ->forall b len,YV item b len ->w2n b+len<=ceiling).

Lemma YhWS {F}(s:state 64 F)hp directory segments records zones ceiling:
YcF s hp directory segments records zones ->w2n hp<=ceiling ->
YcKS s hp directory segments records zones ceiling.
Proof.
intros Dir Bound;split;[exact(Yafo s hp directory segments records zones ceiling Dir Bound)|].
intros item _(Floor & Width & Stride & Contents)b len Piece.
pose proof(YgU _ _ _ _ _ _ Contents Floor Stride b len Piece)as(_ & _ & End);lia.
Qed.

Lemma YchH {F}(s t:state 64 F)hp top directory segments more records zones ceiling index sindex:
YcF s hp directory segments records zones ->
YcKS s hp directory segments records zones ceiling ->
(forall b len,Yea s hp directory segments records zones b len ->
forall a,YA b len a ->memory t a=memory s a) ->
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv index)) ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
Yay s hp index ->Yay t top index ->
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv sindex)) ->
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) ->
Yay s hp sindex ->Yay t top sindex ->
YcKS t top directory more records zones ceiling.
Proof.
intros Dir(Reads & SReads)Keep Global Same Old New SGlobal SSame SOld SNew;split.
- exact(Yacm s t hp top directory segments more records zones ceiling index Dir Reads Keep Global Same Old New).
- intros item Name Ready b len Piece.
assert(At:Yv item=Yv sindex).
{ rewrite SSame,SGlobal in Name;now injection Name. }
pose proof(Ya6 t top top item sindex
(YaO t top item Ready)(YaO t top sindex SNew)At)as ->.
exact(SReads sindex SGlobal SOld b len Piece).
Qed.
End QaFg.

Module QaFR.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qf8 Qaz.
Import alignment.
Import QjG Qc4 QgC QjO QeU Qcb Qbpb.
Import QhA QWZ Qbm7.
Import QbNK QayP QaE2 QaFg.

 

Theorem YhWn {F}(s t:state 64 F)bs pl rows n bo arr tx log builder keybuf segments next records zones:
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
Y87 s bs pl rows n bo arr tx log builder keybuf segments records zones ->
(forall b len,segments b len ->next b len) ->
let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdR 40 "k",s)=(None,t) ->
Y87 t bs pl rows n bo arr tx log builder keybuf next records zones.
Proof.
intros M G Index Ext addr FitKey Addr Run.
pose proof G as(hp & old & fresh & _ & _ & _ & BsFit & TxFit & Bs & Ts & Block & Tx & _ & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 40 "k" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,Yct addr(record_key_size row)a ->exists b len,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len /\YA b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YA;rewrite(Ynn addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
assert(Ie:Y87 en bs pl rows n bo arr tx log builder keybuf segments records zones)
by(exact(YdWn s en bs pl rows n bo arr tx log builder keybuf segments records zones Entry Index)).
refine(YdWn fin t bs pl rows n bo arr tx log builder keybuf next records zones Exit _).
refine(YhWr en fin bs pl rows n bo arr tx log builder false row(Yv item)addr(n2w 1)rv keybuf segments next records zones
Ge Member Se Me T K V ltac:(change(w2n addr+52<=dimword 64);lia)_ Ie Ext Body).
intros h xs ys B Y Group a Q;destruct(Covered a Q)as(b & len & R & C);exists b,len;auto.
Qed.
End QaFR.

Module QaF9.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import alignment.
Import QF3 Qcb QbM QjS.
Import QhA QAn.
Import QcFb QqY QayP QaE2 QaFg QaFR.

 

Theorem YfAz input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaD=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
YaV en bs pl rows n bo arr tx log builder ->Y87 en bs pl rows n bo arr tx log builder buf segments records zones ->w2n YF<=w2n bs ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Y87 last bs pl rows n bo arr tx log builder buf segments records zones.
Proof.
intros D start At Nib Nlo U P G Index Floor Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yad _ _ _ D)as Base;pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof G as(hp & old & fresh & Hp & Al & Hi & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).

assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YjH en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yhk after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next & H & Span).
assert(Range:Yf4 en).
{ exists hp;split;[exact Hp|unfold YsP;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YF)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yvw QG.entry_call start 0(proj1 M)Base(YuT start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other & Ptr & _ & _ & Align).
unfold Yo in H;rewrite H in Ptr;injection Ptr as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Gl:Y0y en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK & Check);exact(Yao _ _ OK(_,en)C Check _ _ Run). }
apply(Yg4z en last bs pl rows n bo arr tx log builder hp next buf segments records zones G Hp H Align Span);try assumption.
- apply Gl;unfold Yv2;cbn[List.map List.In];tauto.
- apply Gl;unfold Yv2;cbn[List.map List.In];tauto.
- exact(Yao _ _(proj1 witness_preserves_index)(after_block_read,en)C(proj2 witness_preserves_index)_ _ Run).
- exact(Yao _ _(proj1 witness_preserves_storage_index)(after_block_read,en)C(proj2 witness_preserves_storage_index)_ _ Run).
Qed.
End QaF9.

Module QaGa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Import QRt.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import QbT QfS Qii QdV QCp.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QIu Qrx QlY QLU.
Import SourceSemantics.
Import QYa Qnn QUa QYh Qip Qcp QfN QfW Qai Qan Qcs Qaj QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qau QYF QYi Qvd QKs Qcp.
Import QXm QTb QWb QV9 QWJ QiO QhV Qew QdF QbJ Qcg QiW QCp Qai Qah Qth Qag Qba.
Import QTc QC4 QhO.
Import QJS Q0z QF3 Qas QT3 Qei Q0p QAO QzP QZ2 QKU Q0q.
Import alignment.

Import Qtn QZA Q0A QSj Q0B QNs QbW Qcb QWZ Qaz QjG Qc4 QeU QgC Qd2 QdU QhA Qac.

Import Qem QayP QaE2 QaFg QaFR QaF9.

 

Definition YSO {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
YcF s hp directory segments records zones /\
Yla s hp bs pl rows n bo arr tx log builder segments records zones /\
Y87 s bs pl rows n bo arr tx log builder buf segments records zones /\
Yvr directory records zones floor /\floor<=w2n hp /\
YPY segments records zones bs tx buf cell.

Lemma Yde1 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
Yl t=Yl s ->YSO s bs pl rows n bo arr tx log buf cell directory floor ->
YSO t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros Frame(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
exists hp,segments,records,zones;split.
- exact(Yty s t hp directory segments records zones Frame Dir).
- split.
+ change(Yla(Yl t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
rewrite Frame;exact Snap.
+ split;[|exact(conj Floor(conj Bound Regions))].
exact(YdWn s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Frame Ix).
Qed.
End QaGa.

Module Qava.
Import Base Classical.
Import words.
Import panSem.
Import QlH Qem QeU QdU Qc4 QhA Qas Qad Qac QjG QWZ.

Open Scope N_scope.

Import Qsw QayP QaE2 QaFg QaFR QaF9 QaGa.

 

Definition Ynj {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
YcF s hp directory segments records zones /\
Yla s hp bs pl rows n bo arr tx log builder segments records zones /\
Y87 s bs pl rows n bo arr tx log builder buf segments records zones /\
Yvr directory records zones floor /\floor<=w2n hp /\
YPY segments records zones bs tx buf cell /\
YcKS s hp directory segments records zones ceiling.

Lemma Yfjc {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
Ynj s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
YSO s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & _).
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound Regions))))).
Qed.
Lemma Yfjd {F}(s:state 64 F)hp bs pl rows n bo arr tx log buf cell directory floor ceiling:
YSO s bs pl rows n bo arr tx log buf cell directory floor ->
Yo s hp ->w2n hp<=ceiling ->
Ynj s bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros(h & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions)Hp End.
pose proof(proj1 Dir)as H;unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
exists hp,segments,records,zones.
exact(conj Dir(conj Snap(conj Ix(conj Floor(conj Bound(conj Regions
(YhWS s hp directory segments records zones ceiling Dir End))))))).
Qed.
Lemma YaeP {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor ceiling:
Yl t=Yl s ->
Ynj s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
Ynj t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros Same(hp & segments & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads).
exists hp,segments,records,zones;split.
- exact(Yty s t hp directory segments records zones Same Dir).
- split.
+ change(Yla(Yl t)hp bs pl rows n bo arr tx log(BuilderKeyBuffer buf)segments records zones).
now rewrite Same.
+ split.
* exact(YdWn s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)buf segments records zones Same Ix).
* split;[exact Floor|split;[exact Bound|split;[exact Regions|]]].
change(YcKS(Yl t)hp directory segments records zones ceiling).
now rewrite Same.
Qed.
End Qava.

Module QaHr.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qas.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import QuA.
Import Qbll QiI QdJ QjG Qc4 QgC Qpv Qxe QxM Qew Qah QzI QmA.
Import QjO QVJ QeU.
Import Qbpb Qem Qbm7 QhA QlH Qsw Qd2 QdU Qcb Qaz.

Import QBv QayP QaE2 QaFg QaFR QaF9 QaGa Qava.

 

Theorem Yfjf {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool)row tab key value ret(external:word 64->N->Prop)ceiling:
let builder:=BuilderKeyBuffer buf in
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->
Ynj s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,Yo s h ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yat external item) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Ynj t bs pl rows n bo arr tx log buf cell directory floor ceiling /\
(forall b len a,external b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder owns Group(hp & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions & Reads)
Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsFit & TxFit & _).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as <-.
destruct Snap as(os & fs & B & Y & Gr & Sep).
destruct(Ydmb s t hp directory parts records zones bs pl rows n bo arr tx log builder in_block row tab key value ret external Dir Group Member Slot
M T K V Fit Query(ExtBounds hp(proj1 Dir))ExtApart
ltac:(intros xs ys B' Y' Gr';destruct(Ypk s hp hp bs tx _ _ os fs xs ys _ _ B Y Gr B' Y' Gr')as(<- & <-);exact Sep)Run)
as(top & more & Grow & Progress & Final & Tables & Retains & Keep & DirKeep).
destruct(YfAy s t bs pl rows n bo arr tx log builder in_block row tab key value ret buf
parts more records zones external Group Member Slot M T K V Fit Query ExtBounds ExtApart Index(proj1 Progress)Run)
as(Index' & (h & dest & index & OldHp & NewHp & Name & Same & Old & New) & (h2 & dest2 & sindex & OldHp2 & NewHp2 & SName & SSame & SOld & SNew)).
unfold Yo in OldHp,NewHp;rewrite(proj1 Dir)in OldHp;injection OldHp as <-.
rewrite(proj1 Final)in NewHp;injection NewHp as <-.
unfold Yo in OldHp2,NewHp2;rewrite(proj1 Dir)in OldHp2;injection OldHp2 as <-.
rewrite(proj1 Final)in NewHp2;injection NewHp2 as <-.
split;[|exact Keep].
exists top,more,records,zones;split;[exact Final|split;[exact Tables|split;[exact Index'|]]].
split;[exact(YauQ hp directory parts records zones more records zones floor Floor Bound Progress)|split;[lia|split]].
- exact(Ya1o hp parts records zones more records zones bs tx buf cell Progress
ltac:(lia)TxFit ltac:(lia)ltac:(lia)ltac:(lia)Regions).
- apply(YchH s t hp top directory parts more records zones ceiling index sindex
Dir Reads(fun b len D a C=>DirKeep b len a D C)Name Same Old New SName SSame SOld SNew).
Qed.
Theorem YlNs {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool)row tab key value ret(external:word 64->N->Prop):
let builder:=BuilderKeyBuffer buf in
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->
YSO s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/external b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
(forall hp,Yo s hp ->forall b len,external b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp) ->
(forall h old fresh,Yo s h ->List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall item,List.In item(old++fresh) ->Yat external item) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YSO t bs pl rows n bo arr tx log buf cell directory floor /\
(forall b len a,external b len ->YA b len a ->memory t a=memory s a).
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query ExtBounds ExtApart Run.
pose proof Group as(h & old & fresh & Ptr & _).
pose proof(Yfjd s h bs pl rows n bo arr tx log buf cell directory floor
(w2n h)Catalog Ptr(N.le_refl _))as Before.
destruct(Yfjf s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret external(w2n h)Group Before Cell Buf Code Member Slot M T K V Fit
Query ExtBounds ExtApart Run)as(Updated & Keep).
exact(conj(Yfjc t bs pl rows n bo arr tx log buf cell directory floor _ Updated)Keep).
Qed.
Theorem YlNt {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(in_block:bool)row tab key value ret:
let builder:=BuilderKeyBuffer buf in
let owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx in
YaV s bs pl rows n bo arr tx log builder ->
YSO s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
List.In row(if in_block then block_rows++[YaC]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall h old fresh,List.Forall2(YaP s bs)(block_rows++[YaC])old ->List.Forall2(YaP s tx)tx_rows fresh ->YdC s h owns(old++fresh) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/exists q,List.In q(old++fresh) /\Yv q<>tab /\YV q b len) /\YA b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YSO t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder owns Group Catalog Cell Buf Code Member Slot M T K V Fit Query Run.
assert(ExtQuery:forall h os fs,List.Forall2(YaP s bs)(block_rows++[YaC])os ->
List.Forall2(YaP s tx)tx_rows fs ->YdC s h owns(os++fs) ->
forall a,Yct key(record_key_size row)a ->exists b len,(owns b len \/False \/
exists q,List.In q(os++fs) /\Yv q<>tab /\YV q b len) /\YA b len a).
{ intros h os fs X Y All a Q;destruct(Query h os fs X Y All a Q)as(b & len & R & W).
exists b,len;split;[tauto|exact W]. }
exact(proj1(YlNs s t bs pl rows n bo arr tx log buf cell directory floor
in_block row tab key value ret(fun _ _=>False)Group Catalog Cell Buf Code Member Slot M T K V Fit ExtQuery
ltac:(intros;contradiction)ltac:(intros h os fs H X Y Gr i I b l c k FalsePiece;contradiction)Run)).
Qed.
End QaHr.

Module QchS.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QfS Qcq.
Import QuA.
Import Qii.
Import QchC QbX Qa9 QaT.
Open Scope N_scope.
 
Lemma Yfgg {F}(s:state 64 F)bs pl rows n bo arr tx log builder w j a b:
YaV s bs pl rows n bo arr tx log builder ->
List.In w[8;40] ->List.In j[16;32;48;64;24;56] ->Yj s tx w=Word a ->Yj s tx j=Word b ->a<>b.
Proof.
intros(hp & old & fresh & _ & _ & _ & _ & _ & _ & _ & _ & Tx & Unique & _)Iw Ij Ga Gb Eq;subst b.
rewrite map_app in Unique;apply List.NoDup_app_remove_l in Unique.
unfold tx_rows in Tx.
inversion Tx as[|? y1 ? ys1 R1 T1];subst;clear Tx.
inversion T1 as[|? y2 ? ys2 R2 T2];subst;clear T1.
inversion T2 as[|? y3 ? ys3 R3 T3];subst;clear T2.
inversion T3 as[|? y4 ? ys4 R4 T4];subst;clear T3.
inversion T4 as[|? y5 ? ys5 R5 T5];subst;clear T4.
inversion T5 as[|? y6 ? ys6 R6 T6];subst;clear T5.
inversion T6 as[|? y7 ? ys7 R7 T7];subst;clear T6.
inversion T7 as[|? y8 ? ys8 R8 T8];subst;clear T7.
inversion T8;subst;clear T8.
destruct R1 as((_ & G1) & _);destruct R2 as((_ & G2) & _);destruct R3 as((_ & G3) & _);destruct R4 as((_ & G4) & _);
destruct R5 as((_ & G5) & _);destruct R6 as((_ & G6) & _);destruct R7 as((_ & G7) & _);destruct R8 as((_ & G8) & _).
cbn[record_offset]in G1,G2,G3,G4,G5,G6,G7,G8.
cbn[map]in Unique.
repeat match goal with H:List.NoDup(_::_)|-_ =>apply List.NoDup_cons_iff in H as[? H]end.
cbn[List.In]in Iw,Ij.
destruct Iw as[<-|[<-|[]]];destruct Ij as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
match goal with Ha:Yj s tx ?w=Word a,Hb:Yj s tx ?j=Word a |- _ =>
repeat match goal with G:Yj s tx w=Word(Yv ?y) |- _ =>rewrite G in Ha;injection Ha as Ha;clear G end;
repeat match goal with G:Yj s tx j=Word(Yv ?y) |- _ =>rewrite G in Hb;injection Hb as Hb;clear G end end;
subst a;cbn[List.In]in *;intuition congruence.
Qed.
End QchS.

Module QaNT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qem QBv Qx8 QdV QbX Qii QaT Qbb QaO Qbn Qas Qaz Qa9 Qac Qav QQ QG QN QT QJ Qaf QY Qar Qbm Qb5 QaI QU QbT Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QC5 QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr.

 

Import QchC QchS Qaq QbX Qa9.
 
Definition journal_header {F}(s:state 64 F)(tx a:word 64):=
exists j tab,List.In j[16;32;48;64;24;56] /\Yj s tx j=Word tab /\YA tab 88 a.
Definition YcEu {F}(bs tx:word 64)(x y:state 64 F):=
forall a,(88<=w2n a /\w2n a+8<=w2n bs) \/YA tx 72 a \/journal_header x tx a ->memory y a=memory x a.
Lemma YcY1 {A}(l1 l2:list A)x:List.NoDup(l1++l2) ->List.In x l1 ->List.In x l2 ->False.
Proof.
induction l1 as[|y ys IH];intros Nd I1 I2;[destruct I1|].
cbn in Nd;apply List.NoDup_cons_iff in Nd as(Ny & Nd).
destruct I1 as[<-|I1];[apply Ny;apply List.in_or_app;right;exact I2|exact(IH Nd I1 I2)].
Qed.
Lemma journal_row j:List.In j[16;32;48;64;24;56] ->exists r,List.In r tx_rows /\record_offset r=j.
Proof.
intros[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];
[exists(Build_record_table 16 20 24 32)|exists(Build_record_table 32 20 24 8)|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)|
exists(Build_record_table 24 52 56 32)|exists(Build_record_table 56 20 24 8)];
(split;[unfold tx_rows;cbn[List.In];tauto|reflexivity]).
Qed.
Lemma YhMc {F}(s:state 64 F)bs pl rows n bo arr tx log builder j a b:
YaV s bs pl rows n bo arr tx log builder ->
List.In j[16;32;48;64;24;56] ->Yj s bs 72=Word a ->Yj s tx j=Word b ->a<>b.
Proof.
intros(hp & old & fresh & _ & _ & _ & _ & _ & _ & _ & Bl & Tx & Unique & _)Ij Ga Gb Eq;subst b.
destruct(Ybg s bs _ old YaC Bl ltac:(apply List.in_or_app;right;left;reflexivity))as(xs & q & ys & Eq1 & ((_ & Gq) & _)).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(Ybg s tx tx_rows fresh r Tx Ir)as(xs' & q' & ys' & Eq2 & ((_ & Gq') & _)).
change(Yj s bs 72=Word(Yv q))in Gq.
change(Yj s tx(record_offset r)=Word(Yv q'))in Gq';rewrite Or in Gq'.
rewrite Ga in Gq;rewrite Gb in Gq';injection Gq as Hq;injection Gq' as Hq'.
rewrite map_app in Unique;apply(YcY1 _ _ a Unique).
- rewrite Hq,Eq1;apply in_map;apply List.in_elt.
- rewrite Hq',Eq2;apply in_map;apply List.in_elt.
Qed.
Theorem YhWM {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool)addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
YSO s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
evaluate(Y44 block,s)=(None,t) ->
YaV t bs pl rows n bo arr tx log builder /\
YSO t bs pl rows n bo arr tx log buf cell directory floor /\
(forall b len a,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
set(row:=if block then YaC else Build_record_table 8 20 24 32).
set(base:=if block then bs else tx).
set(kind:=if block then BlockRead else TransactionRead).
set(specs:=if block then block_rows++[YaC]else tx_rows).
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & Bs & Ts & Bl & Tr & _).
assert(Width:record_key_size row=20)by(destruct block;reflexivity).
assert(Member:List.In row specs)by(destruct block;[apply in_or_app;right;left;reflexivity|left;reflexivity]).
assert(Selected:exists r,Yaj s base(record_offset row)(Yv r)).
{ destruct block;cbn[base specs]in *.
- destruct(Ybg s bs _ _ row Bl Member)as(xs & r & ys & _ & S & _);exists r;exact S.
- destruct(Ybg s tx _ _ row Tr Member)as(xs & r & ys & _ & S & _);exists r;exact S. }
destruct Selected as(r & Slot).
assert(Dest:eval s(YC5 kind)=Some(ValWord(Yv r))).
{ destruct block;cbn[kind base row]in *.
- exact(YAZ s "bs" bs 72(Yv r)Bs Slot).
- exact(YAZ s "ts" tx 8(Yv r)Ts Slot). }
change(evaluate(YC3 kind(Var Local(strlit "addr"))(Const(n2w 1)),s)=(None,t))in Run.
destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & v & last & Args & Look & Eval & _ & ->).
change(extra.OPT_MMAP(eval s)[YC5 kind;Var Local(strlit "addr");Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Dest,Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup kind)in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
assert(Eq:writer_body kind=Yh guestFn_htab_set)by(destruct block;reflexivity);rewrite Eq in Eval.
lazymatch type of Eval with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Same:Yl en=Yl s)by(reflexivity).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)by(exact Group).
pose proof(Yde1 s en bs pl rows n bo arr tx log buf cell directory floor Same Catalog)as Ce.
assert(De:Yj en base(record_offset row)=Word(Yv r))by(exact(proj2 Slot)).
assert(Fit:w2n addr+record_key_size row<=dimword 64)by(rewrite Width;pose proof(w2n_lt bs);lia).
set(owns:=Yda(Ybp bs pl rows n log bo arr builder tx)tx).
assert(Query:forall a,Yct addr(record_key_size row)a ->exists b len,owns b len /\YA b len a).
{ intros a In;rewrite Width in In.
refine(Yxd bs pl rows n log bo arr builder tx addr 20 ltac:(unfold sourceBase in Lo;lia)
Near ltac:(pose proof(w2n_lt hp);lia)a In). }
assert(Tab:Ya en(strlit "t")(Yv r))by(destruct block;reflexivity).
assert(K:Ya en(strlit "key")addr)by(destruct block;reflexivity).
assert(V:Ya en(strlit "value")(n2w 1))by(destruct block;reflexivity).
destruct(YdgF en last bs pl rows n bo arr tx log builder block row _ addr(n2w 1)v Ge Member De M Tab K V Fit Query Eval)as(Tables & Peer & Keep).
split;[exact Tables|split].
- apply(Yde1 last(set_locals(locals s)last)bs pl rows n bo arr tx log buf cell directory floor eq_refl).
refine(YlNt en last bs pl rows n bo arr tx log buf cell directory floor block row _ addr(n2w 1)v
Ge Ce Cell Buf Key Member De M Tab K V Fit _ Eval).
intros h xs ys B T G a Inside;destruct(Query a Inside)as(b & len & R & W);exists b,len;exact(conj(or_introl R)W).
- split;[exact Keep|].
intros a(j & tab & Ij & Gj & Cj).
destruct(journal_row j Ij)as(r' & Ir & Or).
apply(Peer r' tab a Ir);[rewrite Or;exact Gj| |exact Cj].
intro SameTab;subst tab.
destruct block;cbn[row base]in De.
+ exact(YhMc s bs pl rows n bo arr tx log builder j _ _ Group Ij De Gj eq_refl).
+ exact(Yfgg s bs pl rows n bo arr tx log builder 8 j _ _ Group ltac:(left;reflexivity)Ij De Gj eq_refl).
Qed.
Theorem YhV0 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor
(block:bool)addr:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
YSO s bs pl rows n bo arr tx log buf cell directory floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
evaluate(Y44 block,s)=(None,t) ->
YaV t bs pl rows n bo arr tx log builder /\
YSO t bs pl rows n bo arr tx log buf cell directory floor /\
YcEu bs tx s t.
Proof.
intros builder M Group Catalog Cell Buf Key Lo Near Addr Run.
destruct(YhWM s t bs pl rows n bo arr tx log buf cell directory floor block addr
M Group Catalog Cell Buf Key Lo Near Addr Run)as(Tables & Final & Keep & Hd).
split;[exact Tables|split;[exact Final|]].
intros a[(Low & Early)|[In|H]];[| |exact(Hd a H)].
- apply(Keep(n2w 88)(w2n bs+80-88)a).
+ left;unfold Ybp;right;right;right;right;right;split;reflexivity.
+ unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
- exact(Keep tx 72 a(or_intror(conj eq_refl eq_refl))In).
Qed.
End QaNT.

Module QbN2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qem QBv Qx8 QdV QbX Qii QaT Qbb QaO Qbn Qas Qaz Qa9 Qac Qav QQ QG QN QT QJ Qaf QY Qar Qbm Qb5 QaI QU QbT Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QC5 QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr.

 

Import QaNT Qa4 Qar Qad Qh6.
 
Lemma YcU9 {F}(s:state 64 F)bs pl rows n bo arr tx log builder j tab:
YaV s bs pl rows n bo arr tx log builder ->List.In j[16;32;48;64;24;56] ->Yj s tx j=Word tab ->
exists hp,Yo s hp /\88<=w2n tab /\w2n tab+88<=w2n hp /\
forall b len,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len ->YS b len tab 88.
Proof.
intros G Ij Gj.
pose proof G as(hp & old & fresh & H & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(Ybg s tx tx_rows fresh r Tx Ir)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(Yj s tx(record_offset r)=Word(Yv q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
assert(Iq:List.In q(old++fresh))by(apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q Iq)as((Base & Width & Str & Rep) & Apart).
assert(Seg:YV q(Yv q)88)by(left;split;reflexivity).
destruct(YgU s hp _ _ _ _ Rep Base Str _ _ Seg)as(Lo & _ & Hi).
exists hp;rewrite Tq;refine(conj H(conj Lo(conj Hi _))).
intros b len O;exact(Apart b len _ _ O Seg).
Qed.
End QbN2.

Module Qbph.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qem QBv Qx8 QdV QbX Qii QaT Qbb QaO Qbn Qas Qaz Qa9 Qac Qav QQ QG QN QT QJ Qaf QY Qar Qbm Qb5 QaI QU QbT Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QC5 QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr.

 

Import QaNT QbN2 Qa4 Qar Qad Qh6 QcP QaA Qap QZ QH5 Qae Qa9 QaT.
Import Parameters.
 
Lemma YaHF {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns a:
(forall b len,YR bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->journal_header s tx a ->
w2n a+8<=scratchStart /\(forall off,off+8<=176 ->a<>(msg+n2w off)%w).
Proof.
intros Cover(hp & old & fresh & warm & H & _ & Lim & _ & TF & FM & MF & FH & _ & Ts & _ & Tx & _ & Group & _ & Bounds)(j & tb & Ij & Gj & Ca).
destruct(journal_row j Ij)as(r & Ir & Or).
destruct(Ybg s tx tx_rows fresh r Tx Ir)as(xs & q & ys & Eq & ((_ & Gq) & _)).
change(Yj s tx(record_offset r)=Word(Yv q))in Gq;rewrite Or,Gj in Gq;injection Gq as Tq.
assert(Iq:List.In q((old++fresh)++warm))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
destruct(proj1 Group q Iq)as((Base & Width & Str & Rep) & Apart).
assert(Seg:YV q(Yv q)88)by(left;split;reflexivity).
destruct(YgU s hp _ _ _ _ Rep Base Str _ _ Seg)as(Lo & _ & Hi).
assert(Mreg:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
pose proof(Apart _ _ _ _ Mreg Seg)as Sep;unfold YS in Sep.
pose proof Yb2C;rewrite<-Tq in *;destruct Ca as[C1 C2].
split;[lia|].
intros off Off Eq';apply(f_equal w2n)in Eq';rewrite Yq in Eq' by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma YbHO {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns a child:
(forall b len,YR bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
YaR s bs tx msg fence first owns ->journal_header s tx a ->YG child ->
forall off,off<=280 ->a<>(child+n2w off)%w.
Proof.
intros Cover O Ha(Lo & Hi & _)off Off Eq.
destruct(YaHF s bs pl rows n bo arr tx log builder msg fence first owns a Cover O Ha)as(Sc & _).
apply(f_equal w2n)in Eq;change scratchEnd with 2965299200 in Hi.
rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qbph.

Module QaKB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qem QbX Qas QqY QiI QdJ QasK QgC QgJ Qbm Qb5 Qbn Qbx Qar Qaq Qa4 QdU Qc4 QbM QhA QQ QG QN QT QJ Qaf Qab Qaa Qad Qae Qd4 QU QlH Qsw.
Open Scope N_scope.

Import QrB QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr.

 

Theorem Yba6 {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor ceiling:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
Ynj s bs pl rows n bo arr tx log buf cell directory floor ceiling ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;Yae true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YaV t bs pl rows n bo arr tx log builder /\
Ynj t bs pl rows n bo arr tx log buf cell directory floor ceiling.
Proof.
intros builder M Group(h & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions & Reads)
OldHp NewHp Align Span Dom Byte Words Names.
pose proof(proj1 Dir)as H;unfold Yo in H,OldHp;rewrite OldHp in H;injection H as <-.
pose proof Group as(h & old & fresh & Ptr & _ & _ & BsEnd & TxEnd & _ & _ & _ & _ & _ & Gr & Range).
unfold Yo in Ptr;rewrite OldHp in Ptr;injection Ptr as <-.
assert(Region:Yda(Ybp bs pl rows n log bo arr builder tx)tx bs 80)
by(left;left;auto).
pose proof(proj1(Range bs 80 Region))as BsLow.
assert(TxLow:88<=w2n tx).
{ exact(proj1(Range tx 72 ltac:(right;auto))). }
assert(HighWords:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)
by(intros a L R;apply Words;lia).
assert(B:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs"))
by(apply Names;left;reflexivity).
assert(T:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))
by(apply Names;right;left;reflexivity).
assert(DirectoryKeep:forall b len,Yea s hp directory parts records zones b len ->
forall a,YA b len a ->memory t a=memory s a).
{ intros b len Part a(Lo & End).
destruct(YmL s hp directory parts records zones Dir b len Part)as(Begin & _ & Max).
apply Words;lia. }
assert(IndexName:FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false))
by(apply Names;right;right;right;left;reflexivity).
assert(IndexNameS:FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true))
by(apply Names;right;right;right;right;left;reflexivity).
split.
- exact(Yab5 s t bs pl rows n bo arr tx log builder hp top Group OldHp NewHp Align Span B T Dom Byte HighWords).
- exists top,parts,records,zones;split.
+ refine(YoN s t hp top directory parts parts records zones Dir M Dom Byte NewHp
(proj1 Span)(or_introl eq_refl)_ _).
* apply Names;right;right;left;reflexivity.
* exact DirectoryKeep.
+ split.
* refine(proj1(YaF6 s t hp top bs pl rows n bo arr tx log builder parts records zones parts records zones
Snap(Y0Z _ _ _ _) (proj1 Span)ltac:(pose proof(w2n_lt hp);lia)ltac:(pose proof(w2n_lt hp);lia)Dom Byte _ _ _)).
-- split;[exact Dom|intros a(L & R);apply Words;lia].
-- split;[exact Dom|intros a(L & R);apply Words;lia].
-- intros xs ys X Y All r b len a Mem Seg(Lo & End).
destruct(proj1(proj1 All r Mem))as(Base & Width & Wide & Live).
destruct(YgU _ _ _ _ _ _ Live Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia.
* split.
-- exact(Yg4z s t bs pl rows n bo arr tx log builder hp top buf parts records zones
Group OldHp NewHp Align Span B T Dom Byte HighWords IndexName IndexNameS Ix).
-- split;[exact Floor|split;[lia|split;[exact Regions|]]].
destruct Snap as(os & fs & Block & Tx & Full & _).
destruct(proj1 Ix hp os fs OldHp Block Tx Full)as(index & Global & _ & _ & Ready & _).
destruct(proj1(proj2 Ix)hp os fs OldHp Block Tx Full)as(sindex & SGlobal & _ & _ & SReady & _).
refine(YchH s t hp top directory parts parts records zones ceiling index sindex
Dir Reads DirectoryKeep Global IndexName Ready _ SGlobal IndexNameS SReady _).
{ pose proof Ready as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Content
(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg(Lo & End).
destruct(YgU _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia. }
{ pose proof SReady as(Base & Width & Wide & Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes sindex)_ Content
(proj1 Span)Width eq_refl Dom Byte).
intros b len a Seg(Lo & End).
destruct(YgU _ _ _ _ _ _ Content Base Wide b len Seg)as(Begin & _ & Max).
apply Words;lia. }
Qed.
Theorem Yhwh {F}(s t:state 64 F)hp top bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
YSO s bs pl rows n bo arr tx log buf cell directory floor ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;Yae true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
YaV t bs pl rows n bo arr tx log builder /\
YSO t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M Group Catalog OldHp NewHp Align Span Dom Byte Words Names.
pose proof(Yfjd s hp bs pl rows n bo arr tx log buf cell directory floor
(w2n hp)Catalog OldHp(N.le_refl _))as Before.
destruct(Yba6 s t hp top bs pl rows n bo arr tx log buf cell directory floor
(w2n hp)M Group Before OldHp NewHp Align Span Dom Byte Words Names)as(Updated & Bound).
exact(conj Updated(Yfjc t bs pl rows n bo arr tx log buf cell directory floor _ Bound)).
Qed.
Import QCd Qbs QfE QcA Qao Qdw QoD QbXe QBX Qac Qan Qah Qbo.
Example empty_storage_global:
forallb(fun k=>forallb(Qah.entry_ok k empty_account_family)(functions guestAst) &&
keeps_key k empty_account_family YfY)[Yae true]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YkPX {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
let builder:=BuilderKeyBuffer buf in
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YfY s ->
YaV s bs pl rows n bo arr tx log builder ->
YSO s bs pl rows n bo arr tx log buf cell directory floor ->
w2n YF<=w2n bs ->evaluate(YfY,s)=(None,t) ->
YaV t bs pl rows n bo arr tx log builder /\
YSO t bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros builder M B At Group Catalog Front Run.
pose proof Group as(hp & old & fresh & Ptr & A & Limit & BsEnd & TxEnd & _).
destruct(returning_empty_account_heap_frame start s t hp M B At Ptr A Limit ltac:(lia)Run)
as(top & [Old New Align Span _ _ Domain Byte Keep] & Names).
assert(NamesS:forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false;Yae true] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;assert(In2:List.In k([strlit "bs";strlit "ts";strlit "bal_accounts";Yae false]++[Yae true]))by exact In.
destruct(List.in_app_or _ _ k In2)as[I|[<-|[]]];[exact(Names k I)|].
pose proof empty_storage_global as Keys;cbn[forallb]in Keys;rewrite Bool.andb_true_r in Keys;apply andb_true_iff in Keys as(OK & Key).
exact(Yao _ _ OK(YfY,s)(proj1(path_mapped _ _ _ _ M At))Key _ _ Run). }
exact(Yhwh s t hp top bs pl rows n bo arr tx log buf cell directory floor
(path_mapped _ _ _ _ M At)Group Catalog Old New Align Span Domain Byte(fun a _ H=>Keep a H)NamesS).
Qed.
End QaKB.

Module QaMi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QC5 Qem Qrc QqY QdU QdJ Qc4 Qas QbX QhA QeU Qaz Qx8 QdV QBj Qip Qcp QaW Qac Qbs Qgh Qa0 QsQ QbR Qaj Qan Qcs QAn Qnn Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Import QAp QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB.

 

Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
YaV s bs pl rows count bo arr tx log builder /\
YSO s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):Yl t=Yl s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame(Group & Catalog);split.
- change(YaV(Yl t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(Yde1 s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame := active_catalog_at_frame_pair.




End ActiveAccountLookup.
End QaMi.

Module QaNU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAp QrB QoD Qe4 QBX Qau QbN QC5 Qem Qrc QqY Qbo QdU QdJ Qc4 Qas QbX QhA QeU Qaz Qx8 QdV QBj Qcp QaW Qac Qbs Qgh QsQ QbR Qaj Qan Qcs QAn Qnn Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QE9 QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi.

 

Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
YaV s bs pl rows count bo arr tx log builder /\
YSO s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).


End ActiveAccountLookup.
End QaNU.

Module QaPU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QE9 QC0 Qtn Qd2 QgC Qb4 Qba Qbk Qby Qah Qrw QqA Qym Qkb QaU QAp QrB QoD Qe4 QBX Qau QC5 Qem Qrc QqY QdU QdJ Qc4 Qas QbX QhA QeU Qaz Qx8 QdV QBj Qcp QaW Qac Qbs Qgh QsQ QbR Qaj Qan Qcs QAn Qnn Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import Qm8 QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi QaNU.

 

Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
YaV s bs pl rows count bo arr tx log builder /\
YSO s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation Yrq := (Yh guestFn_get_code).




End ExternalCode.
End QaPU.

Module Qa5p.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qaym QLU Qbm QbI QaT Qa9 Qar Qbx Qa4 QZ Qaq QwO QaO.
Open Scope N_scope.
Import Parameters.
Import Qas.
Import Qeb QeB QaG QbM Qbn QjS Qe0 Qk2 Qdk.
Import Qbwg.
Theorem Ya5e {F}(s:state 64 F)lo buf hp:
sourceBase<=w2n lo ->w2n buf+64<=w2n hp ->initialized_builder_tables s lo buf Yvp ->
exists account storage(cut:word 64),
FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv account)) /\
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv storage)) /\
Yas account=28 /\Yas storage=60 /\Yay s hp account /\Yay s hp storage /\
(forall b n,YV account b n ->w2n lo<=w2n b /\w2n b+n<=w2n cut) /\
(forall b n,YV storage b n ->w2n cut<=w2n b /\w2n b+n<=w2n buf).
Proof.
intros Low Fit(acct & _ & A & _ & stor & NameA & B & Ea & stop & NameS & C & Es & End).
change(w2n stop<=w2n buf)in End.
destruct(YaNF s acct stor(Build_record_table 0 28 32 32)ltac:(lia)
ltac:(split;[change(YkQ 28);unfold YkQ;tauto|split;[vm_compute;discriminate|reflexivity]])Ea)
as(ra & AddrA & SizeA & _ & ReadyA).
destruct(YaNF s stor stop(Build_record_table 0 60 64 32)ltac:(lia)
ltac:(split;[change(YkQ 60);unfold YkQ;tauto|split;[vm_compute;discriminate|reflexivity]])Es)
as(rs & AddrS & SizeS & _ & ReadyS).
assert(Lift:forall r h,Yay s h r ->w2n h<=w2n hp ->Yay s hp r).
{ intros r h(Base & Width & Wide & Content)Below;split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yfr s s h hp _ _ _(table_lanes r)_ Content Below Width eq_refl eq_refl eq_refl _);reflexivity. }
exists ra,rs,stor;split;[rewrite AddrA;exact NameA|split;[rewrite AddrS;exact NameS|]].
split;[exact SizeA|split;[exact SizeS|split;[apply(Lift _ _ ReadyA);lia|split;[apply(Lift _ _ ReadyS);lia|]]]].
split;intros b n Seg.
- destruct(Yc1 s stor ra b n ReadyA Seg)as(L & H);rewrite AddrA in L;lia.
- destruct(Yc1 s stop rs b n ReadyS Seg)as(L & H);rewrite AddrS in L;lia.
Qed.
End Qa5p.

Module Qcsm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qas.
Import Qy2 Qfv Qar Qbx Qa4 Qaq QaI Qad QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdc QoG.
Open Scope N_scope.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Import alignment.
Import QgJ QcV.
Import Parameters.
Import Qaym QLU QarJ QdF QaiP Qa5m QaL QbO QfC Qah Qdw QfE Qao QcA Qcm Qcu Qaw QG QaN Qan Qf1 Qcg Qrw Qth Qax Qba Qd8 Qaq9 Q7m Qag.
Import QbhP Qvd QbM QKs Qa2X QUa QwO QaG QaDm Qazj.
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QjS QXm Qlf QcG.
Import QbfR QaII Qbf Qk2 Qbg Qbl Qaq Qah.
Import QaLI QaJI QaJJ QaJK Qeb QiB QMi Qh3.
Import Qaun QF3 Qaqo.
Import QiI QdJ Qc4 QmA QzI QgC Qpv QasK QeU QjO QVJ.
Import QSj.
Import QhA QayP Qi4.
Import Qbwm QanY QbW Qcb QbM.


Import QbN1 Qbn QeB Qa5p Qas QhW.

 
Theorem Yjd6 {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:
sourceBase<=w2n bs ->w2n bs+80<=w2n builder ->w2n buf+64<=w2n hp ->
initialized_builder_tables s builder buf Yvp ->
YdC s hp(Ybp bs pl rows n log bo arr(BuilderArena builder)hp)members ->
exists r,FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv r)) /\
Yas r=60 /\w2n builder<=w2n(Yv r) /\Yay s hp r /\Yat(YLc bs hp members)r /\
Yat(fun b len=>b=buf /\len=64)r.
Proof.
intros Low Before Fit Tables Group.
destruct(Ya5e s builder buf hp ltac:(unfold sourceBase in *;lia)Fit Tables)
as(ac & st & cut & Na & Ns & Wa & Ws & Ra & Rs & Sa & Ss).
assert(Order:w2n cut<=w2n buf).
{ pose proof Rs as(_ & _ & _ & C).
destruct(YgU s hp _ _ _ _ C(proj1 Rs)(proj1(proj2(proj2 Rs)))(Yv st)88)as(_ & _ & _).
- left;split;reflexivity.
- destruct(Ss(Yv st)88 ltac:(left;split;reflexivity));lia. }
assert(Floor:forall b len,YV st b len ->w2n builder<=w2n b /\w2n b+len<=w2n buf).
{ intros b len Seg;destruct(Ss b len Seg);destruct(Sa(Yv ac)88 ltac:(left;split;reflexivity));lia. }
assert(Slab:Ybp bs pl rows n log bo arr(BuilderArena builder)hp builder(w2n hp-w2n builder))
by(unfold Ybp;cbn[Ypo YoM];tauto).
exists st;split;[exact Ns|split;[exact Ws|split;[destruct(Floor(Yv st)88 ltac:(left;split;reflexivity));lia|split;[exact Rs|split]]]].
- intros b len c k Own Seg;destruct(Floor c k Seg)as(L & H).
destruct Own as[(-> & ->)|[(-> & ->)|(peer & In & PeerSeg)]].
+ left;change(w2n(n2w 88:word 64))with 88;unfold sourceBase in Low;lia.
+ right;lia.
+ destruct(proj1 Group peer In)as(_ & Away).
pose proof(Away _ _ _ _ Slab PeerSeg);unfold YS in *;lia.
- intros b len c k(-> & ->)Seg;right;specialize(Floor c k Seg);lia.
Qed.

 
Definition YcT3 {F}(s:state 64 F)bs(arr:word 64):=
exists hp buf r,Yo s hp /\FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv r)) /\Yas r=60 /\w2n arr+128<=w2n(Yv r) /\
Yay s hp r /\Yat(fun b len=>b=buf /\len=64)r /\
forall items,List.Forall2(YaP s bs)(block_rows++[YaC])items ->(forall q,List.In q items ->Yay s hp q) ->
Yat(YLc bs hp items)r.

Theorem YgFT {F}(s:state 64 F)bs pl rows n bo arr:
sourceBase<=w2n bs ->w2n bs+80<=w2n arr ->
YEJ s bs pl rows n bo arr ->YcT3 s bs arr /\builder_indices_apart s.
Proof.
intros Low Before(hp & log & builder & buf & items & H & J & Buf & Tables & Start & Fit & Bl & Gr & ND & Bounds).
destruct(Yjd6 s bs pl rows n log bo arr builder hp buf items Low ltac:(lia)Fit Tables Gr)
as(r & Index & Width & Order & Ready & Apart & Scratch).
split;[|exact(Yja4 s builder buf Tables)].
exists hp,buf,r;split;[exact H|split;[exact Buf|split;[exact Index|split;[exact Width|split;[lia|split;[exact Ready|split;[exact Scratch|]]]]]]].
intros xs Bx Rx;rewrite <-(Yt9 s hp hp bs _ items xs Bl Bx(fun q In=>proj1(proj1 Gr q In))Rx);exact Apart.
Qed.

 



 
End Qcsm.

Module QcXE.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qas.
Import Qbn Qb5 QjX QdD Qa4 Qcq.
Import alignment.
Import QFq.
Import QI9 QbX.
Import Qeb QeB.
Import Qaq Qdc QhW Qcb QaLI QjS Qmu Qbg QbM.
Import QF3 Qcsm QbN1.

Example fresh_keeps_storage_global:
forallb(Qah.entry_ok(Yae true)YbHg)(functions guestAst)=true /\
keeps_key(Yae true)YbHg Qc1.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.

 
End QcXE.

Module QcXF.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qas.
Import Qbn Qb5 QjX QdD Qa4 Qcq.
Import alignment.
Import QFq.
Import QI9 QbX.
Import Qeb QeB.
Import Qaq Qdc QhW Qcb QaLI QjS Qmu Qbg QbM.
Import QF3 Qc4 QeU QhA QjO QasK Qd2 QdU QgC Qpv QmA QzI Qaw2.
Import Q1P Qbx Qa4 QayP QMv QlC Qcsm QcXE QbN1 Qbwm Qa5p Qem.

 
Definition YdjZ {F}(s:state 64 F)hp segments records zones:=
forall r,FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv r)) ->
Yay s hp r ->Ytz segments records zones r.

 
Definition Yhp5 {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:=
let builder:=BuilderKeyBuffer buf in
exists hp segments records zones,
(YcF s hp directory segments records zones /\
Yla s hp bs pl rows n bo arr tx log builder segments records zones /\
Yp3 s bs pl rows n bo arr tx log builder buf segments records zones /\
Yvr directory records zones floor /\floor<=w2n hp /\
YPY segments records zones bs tx buf cell) /\
YaZ2 s bs pl rows n bo arr tx log builder buf segments records zones.



Theorem YkeR {F}(s:state 64 F)bs pl rows n bo arr:
sourceBase<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n arr ->
YEJ s bs pl rows n bo arr ->
exists hp directory last buf,
let parts:=Y3d directory last hp in
YdjZ s hp parts(fun _=>False)(fun _ _ _ _=>False) /\
YcF s hp directory parts(fun _=>False)(fun _ _ _ _=>False) /\
Yvr directory(fun _=>False)(fun _ _ _ _=>False)(w2n arr+128) /\
w2n arr+128<=w2n hp /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
Y0K s hp bs parts(fun _=>False)(fun _ _ _ _=>False) /\
Ycr parts(fun _=>False)(fun _ _ _ _=>False)bs 80 /\
Ycr parts(fun _=>False)(fun _ _ _ _=>False)buf 64 /\
Ycr parts(fun _=>False)(fun _ _ _ _=>False)(YE bs)52 /\
forall cell,w2n YF<=w2n cell ->w2n cell+8<=w2n bs ->
Ycr parts(fun _=>False)(fun _ _ _ _=>False)cell 8.
Proof.
intros Low Before KeyEnd(hp & log & directory & buf & items & H & Journal & Buf & Built & Place & Fit & Rows & Group & Unique & Bounds).
destruct(YeAF s directory buf hp Built ltac:(lia))as(last & Name & Index & Gap & After & Empty).
set(parts:=Y3d directory last hp).
assert(Located:88<=w2n directory /\w2n arr+128<=w2n hp)by(unfold sourceBase in Low;lia).
assert(Protected:forall b len,parts b len ->Ycr parts(fun _=>False)(fun _ _ _ _=>False)b len).
{ intros b len Seg;split;[exists b,len;split;[exact Seg|lia]|split;intros;contradiction]. }
exists hp,directory,last,buf;fold parts.
split.
{ destruct(Ya5e s directory buf hp ltac:(unfold sourceBase in *;lia)Fit Built)
as(ac & st & cut & Na & Ns & Wa & Ws & Ra & Rs & Sa & Ss).
assert(LastAc:last=Yv ac).
{ destruct Ydz6 as(Nf & _);rewrite Nf,Index in Na;unfold ValWord in Na;congruence. }
assert(Cut:w2n last+88<=w2n cut)by(destruct(Sa(Yv ac)88 ltac:(left;split;reflexivity));rewrite LastAc;lia).
assert(StAddr:w2n cut<=w2n(Yv st))by(destruct(Ss(Yv st)88 ltac:(left;split;reflexivity));lia).
intros r Global Ready b len Segment;apply Protected.
assert(E0:Yv r=Yv st)by(rewrite Ns in Global;unfold ValWord in Global;congruence).
pose proof(Ytb s hp r Ready b len Segment)as Earlier.
pose proof(YgU _ _ _ _ _ _(proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready)))b len Segment)as(Front & Width & End).
rewrite E0 in Earlier;unfold parts,Y3d;repeat split;try lia;right;lia. }
split.
- split;[exact H|split;[exact Name|split;[exact(proj1 Located)|split]]].
+ intros b len(L & S & E & _);auto.
+ split;[left;exact Empty|constructor;intros;contradiction].
- split;[split;[exact Place|split;intros;contradiction]|].
split;[exact(proj2 Located)|split;[exact Buf|split]].
+ split.
* intros old B R;destruct(Yt9 s hp hp bs _ items old Rows B
(fun r In=>proj1(proj1 Group r In))R).
intros r Member b len Segment;apply Protected.
pose proof(proj1 Group r Member)as(Ready & Apart).
pose proof(YgU _ _ _ _ _ _(proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready)))b len Segment)as(Front & Width & End).
assert(S:Ybp bs pl rows n log bo arr directory hp directory(w2n hp-w2n directory)).
{ unfold Ybp;right;right;right;right;left;split;reflexivity. }
pose proof(Apart directory(w2n hp-w2n directory)b len S Segment)as A.
unfold parts,Y3d,YS in *;destruct A;repeat split;try lia.
* intros r Global Ready b len Segment;apply Protected.
assert(Addr:Yv r=last).
{ change(FLOOKUP(globals s)(strlit "bal_idx_accts")=Some(ValWord(Yv r)))in Global.
rewrite Index in Global;injection Global;auto. }
pose proof(Ytb s hp r Ready b len Segment)as Earlier.
pose proof(YgU _ _ _ _ _ _(proj2(proj2(proj2 Ready)))(proj1 Ready)(proj1(proj2(proj2 Ready)))b len Segment)as(Front & Width & End).
rewrite Addr in Earlier.
exact(conj Front(conj Width(conj End(or_intror Earlier)))).
+ split.
* apply Protected;unfold parts,Y3d,sourceBase in *;repeat split;lia.
* split.
-- apply Protected;unfold parts,Y3d;repeat split;lia.
-- split.
++ apply Protected;unfold parts,Y3d;unfold sourceBase in Low;repeat split;lia.
++ intros cell Floor Earlier;split;[|split;intros;contradiction].
exists(n2w 88:word 64),(w2n bs+80-88);change(w2n(n2w 88:word 64))with 88.
change(w2n YF)with 2701132496 in Floor.
unfold parts,Y3d,sourceBase in *;change(w2n(n2w 88:word 64))with 88;repeat split;lia.
Qed.

 
Theorem YiRU {F}(start s t:state 64 F)lower bs pl rows n bo arr hp0 directory parts records zones keybuf cell floor:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->YGz s bs pl rows n bo arr ->
YcF s hp0 directory parts records zones ->
Y0K s hp0 bs parts records zones ->
YcT3 s bs arr ->YdjZ s hp0 parts records zones ->
Yvr directory records zones floor ->floor<=w2n hp0 ->
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) ->
w2n cell+8<=w2n bs ->w2n(YE bs)+64<=w2n arr+128 ->
Ycr parts records zones bs 80 ->
Ycr parts records zones cell 8 ->
Ycr parts records zones keybuf 64 ->
Ycr parts records zones(YE bs)52 ->
exists tx log,Yo s tx /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\aligned 3 keybuf /\w2n arr+128<=w2n keybuf /\w2n keybuf+64<=w2n tx /\
YaV t bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
Yhp5 t bs pl rows n bo arr tx log keybuf cell directory floor.
Proof.
intros M Base At Prior Saved Cut Run B0 GlobalBs(hp & log & buf & old & r & H & J & Buf & Align & Arr & Fit & Bl & Gr & ND & Bounds & Index & Width & Order & Ready & Apart & Scratch)
Dir LayoutFloor Storage SView HeapFloor FloorBound BufName Near SkEnd BRegion CellRegion BufRegion CodeRegion.
unfold Yo in H;rewrite(proj1 Dir)in H;injection H as SameHeap;subst hp0;pose proof(proj1 Dir)as H.
rewrite Buf in BufName;injection BufName as <-.
destruct(YtK start s t lower M Base At Prior Saved Cut Run)as(tx & Ptr & T & Bg & Dom & Byte & Cells).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as <-.
destruct(YMe start s t M Base At Run)as(tx & stop & Lo & Next & T' & Q & Al & Span & Tables).
rewrite T in T';injection T' as <-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(YaJQ t hp stop tx_rows(Yaa hp(n2w 72))ltac:(lia)tx_row_compatible Tables)as(fresh & Slots & Layout).
pose proof(Ybn8 s t bs hp old ltac:(unfold sourceBase in B0;lia)BsFit Dom Cells Bl)as B.
pose proof(YbYM s t hp stop _ old fresh Gr(fun b len O=>proj2(proj2(Bounds b len O)))ltac:(lia)ltac:(lia)Dom Byte Cells Layout)as Group.

destruct(Yf1l start s t lower hp directory parts records zones M Base At Prior Saved Cut Run Dir)
as(last & _ & _ & _ & FinalDir).
pose proof(proj1 FinalDir)as Last;unfold Yo in Last,Q;rewrite Q in Last;injection Last as <-.
set(more:=YoK parts hp stop).
assert(Progress:YoA hp parts records zones more records zones).
{ split;[intros b len R;left;exact R|split;[auto|intros b len R;left;exact R]]. }
assert(After:forall b len,w2n hp<=w2n b ->w2n b+len<=w2n stop ->Ycr more records zones b len).
{ intros b len Min Max;pose proof Dir as(_ & _ & _ & Bound & _ & Cat).
split;[exists hp,(w2n stop-w2n hp);split;[right;auto|lia]|split].
- intros ad A;destruct(catalog_records _ _ _ _ _ Cat ad A)as(p & cap & P & L & R);specialize(Bound p cap P);left;lia.
- intros ad k p cap A R;pose proof(catalog_limit _ _ _ _ _ Cat ad k p cap A R);left;lia. }
assert(Active:YaV t bs pl rows n bo arr hp log(BuilderKeyBuffer buf)).
{exists stop,old,fresh;split;[exact Q|split;[exact Al|split;[lia|split;[exact BsFit|split;[lia|split;[now rewrite Bg|split;[exact T|split;[exact B|split;[exact Slots|]]]]]]]]].
split;[exact(Ydc0 s t hp stop _ old fresh Gr ND ltac:(lia)Layout)|split;[exact Group|]].
intros b len[O|(-> & ->)];[specialize(Bounds b len O)|];lia. }
exists hp,log;split;[exact H|split;[exact J|split;[exact Align|split;[exact Arr|split;[exact Fit|split;[exact Active|]]]]]].
destruct Storage as(hs & bufs & st & Hs & Bufs & SIndex & SWidth & SOrder & SReady & SScratch & SApartAll).
unfold Yo in Hs;rewrite H in Hs;injection Hs as <-.
rewrite Buf in Bufs;injection Bufs as <-.
pose proof(SApartAll old Bl(fun q In=>proj1(proj1 Gr q In)))as SApart.
exists stop,more,records,zones;split.
2:{ intros h xs ys Heap Bx Ty G;unfold Yo in Heap;rewrite Q in Heap;injection Heap as <-.
assert(X:old=xs)by(refine(Yt9 t stop stop bs _ old xs B Bx _ _);
intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_introl In))))]).
assert(Y:fresh=ys)by(refine(Yt9 t stop stop hp _ fresh ys Slots Ty _ _);
intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_intror In))))]).
subst xs ys;exists st;split.
+ rewrite(Yao _ _(proj1 fresh_keeps_storage_global) (_,s)(YN _ _(proj1 M)_ _ At)(proj2 fresh_keeps_storage_global)_ _ Run);exact SIndex.
+ split;[exact SWidth|split;[exact SOrder|split]].
* destruct SReady as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yfr s t hp stop _ _ _(table_lanes st)_ Content ltac:(lia)W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(YgU s hp _ _ _ _ Content L Wide b len Seg)as(Lb & _ & End).
unfold YA in Cell;apply Cells;lia.
* split.
2:{ exact(conj SScratch(YboO s hp st parts records zones more records zones SReady(SView st SIndex SReady)Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q & In & Sq)]].
-- exact(SApart b len c k(or_introl Pfx)Seg).
-- exact(SApart b len c k(or_intror(or_introl Tx))Seg).
-- apply in_app_or in In as[O|N];[exact(SApart b len c k(or_intror(or_intror(ex_intro _ q(conj O Sq))))Seg)|].
destruct(Y8k t stop fresh _ q Layout N)as(hq & Start & _ & Rq).
pose proof(Yc1 t hq q b len Rq Sq);pose proof(Yc1 s hp st c k SReady Seg);right;lia. }
split;[exact FinalDir|split].
- exists old,fresh;split;[exact B|split;[exact Slots|split;[exact Group|]]].
intros q In;apply in_app_or in In as[Earlier|New].
+ exact(YboO s hp q parts records zones more records zones(proj1(proj1 Gr q Earlier))
(proj1 LayoutFloor old Bl(fun r In=>proj1(proj1 Gr r In))q Earlier)Progress).
+ intros b len Seg.
destruct(Y8k t stop fresh _ q Layout New)as(hq & Start & _ & Rq).
pose proof(Ytb t hq q Rq b len Seg)as Low.
pose proof(Yc1 t stop q b len(proj1(proj1 Group q(in_or_app _ _ _(or_intror New))))Seg)as(_ & End).
apply After;lia.
- split.
2:{ split;[exact HeapFloor|split;[lia|]].
split;[exact(YVE hp parts records zones more records zones bs 80 BRegion BsFit Progress)|].
split;[apply After;lia|].
split;[exact(YVE hp parts records zones more records zones cell 8 CellRegion ltac:(lia)Progress)|].
split;[exact(YVE hp parts records zones more records zones buf 64 BufRegion Fit Progress)|].
exact(YVE hp parts records zones more records zones(YE bs)52 CodeRegion ltac:(lia)Progress). }
intros h xs ys Heap Bx Ty G;unfold Yo in Heap;rewrite Q in Heap;injection Heap as <-.
assert(X:old=xs)by(refine(Yt9 t stop stop bs _ old xs B Bx _ _);
intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_introl In))))]).
assert(Y:fresh=ys)by(refine(Yt9 t stop stop hp _ fresh ys Slots Ty _ _);
intros q In;first[exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror In))))|exact(proj1(proj1 G q(in_or_app _ _ _(or_intror In))))]).
subst xs ys;exists r;split.
+ rewrite(Yao _ _(proj1 fresh_keeps_index_global) (_,s)(YN _ _(proj1 M)_ _ At)(proj2 fresh_keeps_index_global)_ _ Run);exact Index.
+ split;[exact Width|split;[exact Order|split]].
* destruct Ready as(L & W & Wide & Content);split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Yfr s t hp stop _ _ _(table_lanes r)_ Content ltac:(lia)W eq_refl Dom Byte _).
intros b len a Seg Cell;destruct(YgU s hp _ _ _ _ Content L Wide b len Seg)as(Lb & _ & End).
unfold YA in Cell;apply Cells;lia.
* split.
2:{ exact(conj Scratch(YboO s hp r parts records zones more records zones Ready(proj2 LayoutFloor r Index Ready)Progress)). }
intros b len c k Own Seg.
destruct Own as[Pfx|[Tx|(q & In & Sq)]].
-- exact(Apart b len c k(or_introl Pfx)Seg).
-- exact(Apart b len c k(or_intror(or_introl Tx))Seg).
-- apply in_app_or in In as[O|N];[exact(Apart b len c k(or_intror(or_intror(ex_intro _ q(conj O Sq))))Seg)|].
destruct(Y8k t stop fresh _ q Layout N)as(hq & Start & _ & Rq).
pose proof(Yc1 t hq q b len Rq Sq);pose proof(Yc1 s hp r c k Ready Seg);right;lia.
Qed.
End QcXF.

Module QaDs.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qaq.
Import Qaz.
Import Qb7 QMv Qem Qc1 QbX Qas Qam QG QN QT QJ Qaf QQ Qab Qaa Qai QaW QbN Qad QaB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qc4 QbM QiI QdJ QdU QlC Qrg QhW Qck QM2 QGl Qmb QJ Qad QZ Qau QaN Qai Qac Qd4 QaJ Qan QQ QG QN QT Qaf Qab QcL Qae Qaw Qdc Qah Qby QdT QaS Qp5 QjW QLh.
Open Scope N_scope.

Import Qb7 Qc4.
Import Qd2 Qck QhW QdU QlC Qar QF3 QjX QcXE QbN1 Qbx Qn0 QayP QaE2 QaGa QcXF Qcsm.

 
Definition Y6h {F}(s:state 64 F)bo arr pl rows n bs cell:=
YazS s pl rows n bs /\(exists idx,YEB s bo arr idx) /\YGz s bs pl rows n bo arr /\
exists hp directory parts records zones keybuf floor,
YcF s hp directory parts records zones /\
Y0K s hp bs parts records zones /\
Yvr directory records zones floor /\w2n arr+128<=floor<=w2n hp /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf) /\
w2n(YE bs)+64<=w2n arr+128 /\
Ycr parts records zones bs 80 /\
Ycr parts records zones cell 8 /\
Ycr parts records zones keybuf 64 /\
Ycr parts records zones(YE bs)52 /\
YcT3 s bs arr /\YdjZ s hp parts records zones /\builder_indices_apart s.

Lemma YaC9 {F}(s:state 64 F)bo arr pl rows n bs cell:
Y6h s bo arr pl rows n bs cell ->YbO s bo arr pl rows n bs cell.
Proof.
intros(A & B & C & hp & directory & parts & records & zones & keybuf & floor & D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10 & _).
split;[exact A|split;[exact B|split;[exact C|]]].
exists hp,directory,parts,records,zones,keybuf,floor;tauto.
Qed.

Lemma Yk2K {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell directory floor:
Yhp5 s bs pl rows n bo arr tx log buf cell directory floor ->builder_indices_apart s ->
YSO s bs pl rows n bo arr tx log buf cell directory floor.
Proof.
intros(hp & segments & records & zones & (Dir & Snap & Ix & Floor & Bound & Regions) & St)Ap.
exists hp,segments,records,zones;exact(conj Dir(conj Snap(conj(conj Ix(conj St Ap))(conj Floor(conj Bound Regions))))).
Qed.

 
Lemma YiSe {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
YGz s bs pl rows n bo arr ->YcT3 s bs arr ->builder_indices_apart s ->builder_indices_apart t.
Proof.
intros M B At U P Cut Run(hp & log & buf & old & ai & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ga & _ & _ & Ra & _)
(hs & bufs & si & Hs & _ & Gs & _ & _ & Rs & _)Ap.
unfold Yo in H,Hs;rewrite H in Hs;injection Hs as <-.
destruct(YtK start s t lower M B At U P Cut Run)as(base & Hb & _ & (_ & Dom & Byte & Older)).
unfold Yo in Hb;rewrite H in Hb;injection Hb as <-.
pose proof(YN _ _(proj1 M)_ _ At)as Code.
assert(Kept:forall r,Yay s hp r ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r R b len a Seg Cell;pose proof(Yc1 s hp r b len R Seg)as(L & E);pose proof R as(Lo & _).
apply Older;unfold YA in Cell;unfold sourceBase in Lo;lia. }
exact(YcfE s t ai si hp hp hp hp Ap Ga Ra Gs Rs
(Yao _ _(proj1 fresh_keeps_index_global)(_,s)Code(proj2 fresh_keeps_index_global)_ _ Run)(Yao _ _(proj1 fresh_keeps_storage_global)(_,s)Code(proj2 fresh_keeps_storage_global)_ _ Run)
(Ycrw s t hp ai Ra Dom Byte(Kept ai Ra))(Ycrw s t hp si Rs Dom Byte(Kept si Rs))).
Qed.

Theorem YkRK {F}(start s t:state 64 F)system lower bo arr pl rows n bs cell rv:
mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->
YB QG.entry_call start lower ->lower<=clock t ->
reached QG.entry_call start(YRh system)s ->
evaluate(YRh system,s)=(Some(panSem.Return rv),t) ->
Y6h s bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->
exists mid tx log keybuf directory floor,
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
reached(YRh system)s(YdF system)mid /\
evaluate(Qc1.fresh_tx_call,s)=(None,mid) /\
evaluate(YdF system,mid)=(Some(panSem.Return rv),t) /\
lower<=clock mid /\
YbO mid bo arr pl rows n bs cell /\
w2n arr+128<=floor /\
w2n arr+128<=w2n keybuf /\aligned 3 keybuf /\w2n keybuf+64<=w2n tx /\
YaV mid bs pl rows n bo arr tx log(BuilderKeyBuffer keybuf) /\
YSO mid bs pl rows n bo arr tx log keybuf cell directory floor /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord keybuf).
Proof.
intros M B U P Cut At Run C CellOrder.
rewrite checked_transaction_fresh_prefix in At,Run|-*.
destruct(YaB Qc1.fresh_tx_call(YdF system)s t rv eq_refl Run)as(mid & Fresh & Rest).
assert(Site:reached QG.entry_call start Qc1.fresh_tx_call s)
by(eapply reached_child;[exact At|apply seq_left_run]).
assert(Clock:lower<=clock mid)by(pose proof(evaluate_clock _ _ _ _ Rest);lia).
assert(Before:lower<=clock s)by(pose proof(evaluate_clock _ _ _ _ Fresh);lia).
pose proof(YaBh start s mid lower bo arr pl rows n bs cell M B U P Clock Site Fresh(YaC9 s bo arr pl rows n bs cell C))as Kept.
destruct C as((Bs & _ & _ & Rlo & Rend & _)&_&Ix&hp & directory & parts & records & zones & keybuf & floor &
Dir & Views & Address & Bound & Buf & KeyEnd & Block & Cell & Buffer & Key & SIx & SView & Apart).
destruct(YiRU start s mid lower bs pl rows n bo arr hp directory parts records zones keybuf cell floor
M B Site U P Before Fresh ltac:(lia)Bs Ix Dir Views SIx SView Address(proj2 Bound)Buf CellOrder KeyEnd Block Cell Buffer Key)
as(tx & log & _ & JournalName & Align & KeyLow & KeyFit & Group & Active).
exists mid,tx,log,keybuf,directory,floor;split;[exact JournalName|];split;[eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]|].
exact(conj Fresh(conj Rest(conj Clock(conj Kept(conj(proj1 Bound)(conj KeyLow(conj Align(conj KeyFit(conj Group(conj(Yk2K _ _ _ _ _ _ _ _ _ _ _ _ _ Active(YiSe start s mid lower bs pl rows n bo arr M B Site U P Before Fresh Ix SIx Apart))Buf)))))))))).
Qed.
End QaDs.

Module QcFc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QC5 Qem Qrc QqY QdU QdJ Qc4 Qas QbX QhA QeU Qaz Qx8 QdV QBj Qip Qcp QaW Qac Qbs Qgh Qa0 QsQ QbR Qaj Qan Qcs QAn Qnn Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Import QAp QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB.

 

Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
YaV s bs pl rows count bo arr tx log builder /\
YSO s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):Yl t=Yl s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame(Group & Catalog);split.
- change(YaV(Yl t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(Yde1 s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame := active_catalog_at_frame_pair.
 




End ActiveAccountLookup.
End QcFc.

Module QcFd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAp QrB QoD Qe4 QBX Qau QbN QC5 Qem Qrc QqY Qbo QdU QdJ Qc4 Qas QbX QhA QeU Qaz Qx8 QdV QBj Qcp QaW Qac Qbs Qgh QsQ QbR Qaj Qan Qcs QAn Qnn Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Import QcFc.
Local Opaque evaluate Yi guestAst.

Import QE9 QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi.

 

Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
YaV s bs pl rows count bo arr tx log builder /\
YSO s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
 


End ActiveAccountLookup.
End QcFd.

Module QchT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QE9 QC0 Qtn Qd2 QgC Qb4 Qba Qbk Qby Qah Qrw QqA Qym Qkb QaU QAp QrB QoD Qe4 QBX Qau QC5 Qem Qrc QqY QdU QdJ Qc4 Qas QbX QhA QeU Qaz Qx8 QdV QBj Qcp QaW Qac Qbs Qgh QsQ QbR Qaj Qan Qcs QAn Qnn Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Import QcFd.
Local Opaque evaluate Yi guestAst.


Import Qm8 QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi QaNU.

 

Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
YaV s bs pl rows count bo arr tx log builder /\
YSO s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation Yrq := (Yh guestFn_get_code).
 




End ExternalCode.
End QchT.

Module QchU.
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
Import Qn0 Qm8 QAp Qb7 Qem QbX Qas Qaby QI8 Qir Qc1 QuF Qe4 Qbdb Qbdc Qa0 Qan QbR QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau QqA Qa6 Qba Qcp.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (Yh guestFn_ext_code_of).
Local Abbreviation YxX := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]YkT).

Import Qbep QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs.

 

Import QchT QsQ Qaq Qc1 QPq QfN QfW.
 
Theorem YhqL input ctxt s0 k out u fin lower bs pl rows n bo arr tx log builder res:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out after_block_read u ->
YaV u bs pl rows n bo arr tx log builder ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(after_block_read,u)=(Some(panSem.Return res),fin) ->lower<=clock fin ->
forall a,YA tx 72 a ->memory fin a=memory u a.
Proof.
intros D start Out WOut Tables Front U P Witness WTime a0 In.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof Tables as(hp & os & fs & Hp & _ & High & BsFit & TxFit & BsG & _).
destruct(YDr input ctxt s0 k out _ u D Out WOut)as(bs' & nib0 & Bs' & Nib0 & Nfit).
rewrite BsG in Bs';injection Bs' as <-.
pose proof(Yn _ _ _ _ _ _ Out WOut)as WRoot.
destruct In as[InL InH].
apply(YjH u fin a0 res(YN _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u fin hp nib0 a0 lower res D WRoot Hp High ltac:(lia)Nib0 ltac:(lia)ltac:(lia)U P Witness WTime).
Qed.
End QchU.

Module Qcsn.
Import Qas.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Open Scope N_scope.

Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Local Opaque guestAst Yi.
Import Qd4.
Import lemmas.
Import Qau QY QU Qat Qak QZ Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN Qag.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qhc Qha Qhb QfP QaB.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qaz Qfd.
Import Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk.
Import Qa4 Qfp Qhy QbT Qaq.
Import alignment.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qf8 Qaz.
Import alignment.
Import Q4A QchC QchS QaNT QdV QbT Qf8 Qaq.
 
Theorem YgmZ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
mapped s ->YaV s bs pl rows n bo arr tx log builder ->
let addr:=YE bs in w2n addr+64<=dimword 64 ->Ya s(strlit "k")addr ->evaluate(YdR 40 "k",s)=(None,t) ->
YaV t bs pl rows n bo arr tx log builder /\
(forall b len a,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len ->YA b len a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros M G addr FitKey Addr Run;pose proof G as(hp & old & fresh & H & Al & End & BsFit & TxFit & Bs & Ts & Block & Tx & Unique & Gr & Bounds).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t 40 "k" tx(Yv item)addr(proj1 M)Ts Slot Addr Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Ge:YaV en bs pl rows n bo arr tx log builder)
by(change(YaV(Yl en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(Se:Yj en tx(record_offset row)=Word(Yv item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Covered:forall a,Yct addr(record_key_size row)a ->exists b len,Yda(Ybp bs pl rows n log bo arr builder tx)tx b len /\YA b len a).
{ intros cell(j & J & ->);change(j<52)in J;exists addr,64;split;[apply active_key_region|].
unfold YA;rewrite(Ynn addr 52 j ltac:(lia)J).
assert(A:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in A;change(w2n addr mod 8=0)in A.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }
destruct(YdgF en fin bs pl rows n bo arr tx log builder false row(Yv item)addr(n2w 1)rv Ge Member Se Me T K V
ltac:(change(w2n addr+52<=dimword 64);lia)Covered Body)as(Done & Peer & Words).
split;[change(YaV(Yl t)bs pl rows n bo arr tx log builder);rewrite Exit;exact Done|].
split;[intros b len a O C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O C)|].
intros x(j & tab & Ij & Gj & Cx);change(memory(Yl t)x=memory(Yl s)x);rewrite Exit,<-Entry.
destruct(journal_row j Ij)as(r' & Ir & Or).
apply(Peer r' tab x Ir);[change(Yj(Yl en)tx(record_offset r')=Word tab);rewrite Entry,Or;exact Gj| |exact Cx].
intro SameTab;subst tab.
exact(Yfgg s bs pl rows n bo arr tx log builder 40 j _ _ G ltac:(right;left;reflexivity)Ij(proj2 Slot)Gj eq_refl).
Qed.
End Qcsn.

Module Qdpx.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU Qaq Qe2 QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qda QfJ Qf4 QfL Qhg QiA Qzl Qdk.
Import Qds QcD QfT QcT QaF QpO Qpn QkX Qc9 Qfu.
Import lemmas.
Import Qbs QaB Qfw Qat Qtc QkX.
Import panLang.
Import QlY Qe2 QbT Qah Qtl.
Import Parameters.
Import alignment.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QLH QjW Qbc.
Import Q5C QPd.
Import QBy Qth.
Import Q1r.
Import QgJ Q4A QbX Qaz.
Import QF3 QbGa QbNI QbNJ QA0.
Import Qpv QjG Qc4 QgC Qr1 QmA Qe4.
Import Q78 QaEy QeU.
Import QbCI QhA QbNK.
Import QSj Qb5 Qbn.
Import Qtn QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr.

 

Import QaNT QbN2 Qcsn Qf8 QZ.
 
Theorem YhWs {F}(s t:state 64 F)hp tab segments records zones bs pl rows n bo arr tx log builder keybuf rv:
let buf:=YE bs in mapped s ->YcF s hp tab segments records zones ->
YaV s bs pl rows n bo arr tx log builder ->
Y87 s bs pl rows n bo arr tx log builder keybuf segments records zones ->
Yla s hp bs pl rows n bo arr tx log builder segments records zones ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->w2n buf+64<=w2n arr+128 ->
Ywc segments buf 52 ->Yaoh records zones buf 52 ->
evaluate(getcode,s)=(Some(panSem.Return rv),t) ->
exists top more,w2n hp<=w2n top /\YoA hp segments records zones more records zones /\YcF t top tab more records zones /\
Yla t top bs pl rows n bo arr tx log builder more records zones /\YaV t bs pl rows n bo arr tx log builder /\
Y87 t bs pl rows n bo arr tx log builder keybuf more records zones /\YJ8 s t bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a) /\
(forall a,YA tx 72 a ->memory t a=memory s a) /\
(forall a,journal_header s tx a ->memory t a=memory s a).
Proof.
intros buf M Dir G Index Snapshot Sk Lo End Early Covered Away Run.
pose proof Dir as(P & _);pose proof G as(h & old & fresh & H & Al & High & BsFit & TxFit & Rest);unfold Yo in H;rewrite P in H;injection H as <-.
refine(YchG s t hp tab segments records zones buf rv
(fun x stop more=>Yla x stop bs pl rows n bo arr tx log builder more records zones /\
YaV x bs pl rows n bo arr tx log builder /\
Y87 x bs pl rows n bo arr tx log builder keybuf more records zones /\YJ8 s x bs pl rows n bo arr tx log builder /\
(forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory x a=memory s a) /\
(forall a,YA tx 72 a ->memory x a=memory s a) /\
(forall a,journal_header s tx a ->memory x a=memory s a))
M Dir Sk ltac:(pose proof(w2n_lt tx);lia)Covered Away(conj Snapshot(conj G(conj Index(conj(fun _ H=>H)(conj(fun _ _ _=>eq_refl)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))_ _ Run).
- intros x y stop more Grow Data Dom Byte(Snap & Gr & Ix & Retained & Earlier & TxKept & HdKept).
assert(Keep:YdA x y(w2n buf)52)
by(intros a _;rewrite(f_equal fst Data:memory y=memory x);reflexivity).
assert(Gl:globals y=globals x)by(exact(f_equal snd Data)).
destruct(Ya2R x y stop bs pl rows n bo arr tx log builder more records zones Snap Lo End ltac:(lia)Dom Byte Keep)
as(Tables & Retains).
split;[exact Tables|].
split.
+ exact(Y2C x y bs pl rows n bo arr tx log builder Gr Lo End Gl Dom Byte Keep).
+ split.
* exact(Ye6n x y bs pl rows n bo arr tx log builder keybuf more records zones Lo End Early Gr Ix Gl Dom Byte Keep).
* split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- split;[intros a L E;rewrite(f_equal fst Data:memory y=memory x);exact(Earlier a L E)|].
split;[intros a In;rewrite(f_equal fst Data:memory y=memory x);exact(TxKept a In)|].
intros a In;rewrite(f_equal fst Data:memory y=memory x);exact(HdKept a In).
- intros u mid At Key D Gl Dom Byte W Mark.
pose proof(path_mapped _ _ _ _ M At)as Me.
pose proof(Y2C s u bs pl rows n bo arr tx log builder G Lo End Gl Dom Byte W)as Gu.
pose proof(Ye6n s u bs pl rows n bo arr tx log builder keybuf segments records zones Lo End Early G Index Gl Dom Byte W)as Iu.
assert(Fit:w2n buf+64<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct(Ya2R s u hp bs pl rows n bo arr tx log builder segments records zones Snapshot Lo End TxFit Dom Byte W)
as(TablesU & Retained).
destruct(YchF u mid hp tab segments records zones bs pl rows n bo arr tx log builder Me D Gu
TablesU Fit Key Mark)
as(top & more & Grow & Progress & Final & Tables & Retains).
exists top,more;split;[exact Grow|split;[exact Progress|split;[exact Final|split;[exact Tables|split]]]].
+ exact(proj1(YaCl u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)).
+ split.
* exact(YhWn u mid bs pl rows n bo arr tx log builder keybuf segments more records zones Me Gu Iu(proj1 Progress)Fit Key Mark).
* split.
-- intros r Present;exact(Retains r(Retained r Present)).
-- split.
++ intros a L E.
destruct(YaCl u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_ & Words).
assert(Prefix:Yda(Ybp bs pl rows n log bo arr builder tx)tx
(n2w 88)(w2n bs+80-88))by(left;unfold Ybp;right;right;right;right;right;auto).
rewrite(Words _ _ a Prefix);[apply W;left;lia|].
unfold YA;change(w2n(n2w 88:word 64))with 88;lia.
++ split.
** intros a In.
destruct(YaCl u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_ & Words).
rewrite(Words tx 72 a(or_intror(conj eq_refl eq_refl))In).
apply W;right;destruct In;lia.
** intros a(j & tb & Ij & Gj & Ca).
destruct(YcU9 s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp1 & _ & Lo1 & Hi1 & Ap1).
pose proof(Ap1 _ _(active_key_region bs pl rows n bo arr tx log builder))as Sep.
destruct(YgmZ u mid bs pl rows n bo arr tx log builder Me Gu Fit Key Mark)as(_ & _ & Hd).
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
assert(Gju:Yj u tx j=Word tb).
{ unfold Yj in *;rewrite W;[exact Gj|right;rewrite Yq by(pose proof(w2n_lt hp);lia);lia]. }
rewrite(Hd a(ex_intro _ j(ex_intro _ tb(conj Ij(conj Gju Ca))))).
apply W;unfold buf in *;destruct Ca,Sep;[right|left];lia.
Qed.
End Qdpx.

Module Qdpy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QC5 Qem Qrc QqY QdU QdJ Qc4 Qas QbX QhA QeU Qaz Qx8 QdV QBj Qip Qcp QaW Qac Qbs Qgh Qa0 QsQ QbR Qaj Qan Qcs QAn Qnn Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.

Import QaNT QcFc.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opt:=(Yh guestFn_get_account_optional).

Import QAp QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB.

 

Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
YaV s bs pl rows count bo arr tx log builder /\
YSO s bs pl rows count bo arr tx log buf cell directory floor.
Lemma active_catalog_at_frame_pair {F}(s t:state 64 F):Yl t=Yl s ->active_catalog_pair s ->active_catalog_pair t.
Proof.
intros Frame(Group & Catalog);split.
- change(YaV(Yl t)bs pl rows count bo arr tx log builder);rewrite Frame;exact Group.
- exact(Yde1 s t bs pl rows count bo arr tx log buf cell directory floor Frame Catalog).
Qed.
Local Abbreviation AtFrame := active_catalog_at_frame_pair.
 
Theorem Yhwj {F}(s t:state 64 F)addr rv(observe:state 64 F->Prop):
(forall x y,YcEu bs tx x y ->observe x ->observe y) ->
mapped s ->active_catalog_pair s ->observe s ->sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
(forall en last v,reached opt s after_block_read en ->active_catalog_pair en ->observe en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->clock t<=clock last ->active_catalog_pair last /\observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->active_catalog_pair t /\observe t.
Proof.
intros Preserve M W Seen Lo Hi A Witness Run.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
assert(Marks:forall x y block,mapped x ->active_catalog_pair x ->observe x ->Ya x(strlit "addr")addr ->
evaluate(Y44 block,x)=(None,y) ->active_catalog_pair y /\observe y).
{ intros x y block Map(Tables & Catalog)SeenX Addr Mark.
destruct(YhV0 x y bs pl rows count bo arr tx log buf cell directory floor block addr
Map Tables Catalog CellFit BufFit KeyFit Lo Hi Addr Mark)as(New & Final & Keep).
exact(conj(conj New Final)(Preserve x y Keep SeenX)). }
destruct(YaB(YdR 8 "addr")_ s t rv eq_refl Run)as(u & Mark & Tail).
destruct(Marks s u false M W Seen A Mark)as(U & SeenU).
assert(Au:Ya u(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Mark);exact A).
assert(Here:reached opt s(Ymp opt)u)by(eapply reached_child;[constructor 1|apply seq_right_run;exact Mark]).
pose proof(YP _ _ _ _ Mark M)as Mu.
destruct(Yaw6 _ _ _ _ addr rv Here(proj1 Mu)Au Tail)as[Frame|(m & z & fin & v & Frame & Key & Again & Block & Rest & Final)].
- exact(conj(AtFrame u t Frame U)(Frames u t Frame SeenU)).
- assert(Mm:mapped m)by(change(mapped(Yl m));rewrite Frame;exact Mu).
destruct(Marks m z false Mm(AtFrame u m Frame U)(Frames u m Frame SeenU)Key Again)as(Zt & SeenZ).
assert(Az:Ya z(strlit "addr")addr)by(unfold Ya;rewrite(Yhv _ _ _ _ Again);exact Key).
pose proof(YP _ _ _ _ Again Mm)as Mz.
destruct(YoL _ _ _ _ addr v Block(proj1 Mz)Az Rest)
as[Same|(en & f & before & last & r & Site & Entry & Ae & Record & Exit & Ab & Visit & End & Last)].
+ pose proof(eq_trans Final Same)as Result.
exact(conj(AtFrame z t Result Zt)(Frames z t Result SeenZ)).
+ assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Mz).
destruct(YaB(Y44 true)_ en f r eq_refl Record)as(u' & Mark' & Returned).
destruct(Marks en u' true Me(AtFrame z en Entry Zt)(Frames z en Entry SeenZ)Ae Mark')as(Ut & SeenU').
pose proof(eq_trans Exit(Yjk _ _ _ _ Returned))as Before.
pose proof(YaN _ _ _ _ Visit)as Time;rewrite Run,End in Time.
destruct(Witness before last v Visit(AtFrame u' before Before Ut)(Frames u' before Before SeenU')End Time)as(Done & SeenLast).
pose proof(eq_trans Final Last)as Result.
exact(conj(AtFrame last t Result Done)(Frames last t Result SeenLast)).
Qed.
Theorem YjXv input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out opt s ->
active_catalog_pair s ->w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall x y,YcEu bs tx x y ->observe x ->observe y) ->
observe s ->
(forall en last v,reached opt s after_block_read en ->active_catalog_pair en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t /\observe t.
Proof.
intros D start Out Site St CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
apply(Yhwj s t addr rv observe Preserve
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))St Seen Lo Hi A);[|exact Run].
intros en last v Here(Group & Catalog)SeenEn End Ct.
pose proof(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))as Visit.
destruct(YDr input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Here))as(owner & nib & B & Nib & Above).
pose proof Group as(h & old & fresh & H & Al & Size & _ & _ & Bs & _);rewrite Bs in B;injection B as <-.
assert(Ct':lower<=clock last)by(lia).
split;[|exact(Witness en last v Here(conj Group Catalog)Ct' End SeenEn)].
split.
- exact(Yazp input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front End Ct').
- destruct Catalog as(h0 & parts & records & zones & Dir & Snap & Index & Floor & Bound & Regions).
assert(Geo:forall b len,Yea en h0 directory parts records zones b len ->w2n nib+64<=w2n b /\w2n YF<=w2n b).
{ intros b len Piece.
pose proof(Yun en h0 directory parts records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len Piece);lia. }
destruct(YaMO input ctxt s0 k en last lower h0 directory parts records zones bs pl rows count bo arr tx log builder
nib v D Visit Nib Above U P Group Front Dir Snap Geo End Ct')as(top & Grow & Final & Snapshot & _).
exists top,parts,records,zones;split;[exact Final|split;[exact Snapshot|split;[|exact(conj Floor(conj(ltac:(lia):floor<=w2n top)Regions))]]].
exact(YfAz input ctxt s0 k en last lower bs pl rows count bo arr tx log builder
nib v buf parts records zones D Visit Nib Above U P Group Index Front End Ct').
Qed.
End ActiveAccountLookup.
End Qdpy.

Module Qdpz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAp QrB QoD Qe4 QBX Qau QbN QC5 Qem Qrc QqY Qbo QdU QdJ Qc4 Qas QbX QhA QeU Qaz Qx8 QdV QBj Qcp QaW Qac Qbs Qgh QsQ QbR Qaj Qan Qcs QAn Qnn Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Import QcFc.
Import QaNT QbN2 Qdpy QcFd Qad.
Local Opaque evaluate Yi guestAst.

Import QE9 QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi.

 

Section ActiveAccountLookup.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
YaV s bs pl rows count bo arr tx log builder /\
YSO s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
 
Theorem YjXm input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_account)s ->
active_catalog_pair s ->w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall x y,YcEu bs tx x y ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(Yh guestFn_get_account)s after_block_read en ->active_catalog_pair en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t /\observe t.
Proof.
intros D start Out Site W CatalogFloor Front Lo Hi A U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
rewrite Yvf in Run,Site,Witness.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)as(vs & pc & ls & rt & v & z & fin & Args & L & Here & Get & Next & Rest & Exit & Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in A;rewrite A in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
pose proof(Yn _ _ _ _ _ _ Site Here)as FullHere.
pose proof(Yn _ _ _ _ _ _ Site Next)as FullNext.
assert(TimeZ:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock fin<=clock z)in Le;lia. }
destruct(YjXv bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyFit
input ctxt s0 k out en z addr lower v observe D Out FullHere(AtFrame s en eq_refl W)CatalogFloor Front Lo Hi eq_refl U P
Preserve(Frames s en eq_refl Seen) (fun u last r At=>Witness u last r(Yn _ _ _ _ _ _ Here At))Get TimeZ)as(Z & SeenZ).
pose proof(AtFrame z b eq_refl Z)as B.
pose proof(Frames z b eq_refl SeenZ)as SeenB.
destruct(YaB(If YpQ YfY Skip)_ b fin rv eq_refl Rest)as(mid & Test & End).
pose proof(eq_trans Exit(Yjk _ _ _ _ End))as Result.
destruct(YpI _ _ _ _ Test)as[(flag & G & Nonzero & Call)| ->];[|exact(conj(AtFrame b t Result B)(Frames b t Result SeenB))].
assert(E:reached Yaq out YfY b).
{ eapply reached_child;[eapply reached_child;[exact FullNext|apply seq_left_run]|].
pose proof(branch_run _ YfY Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof(Yn _ _ _ _ _ _ Out E)as Root.
pose proof(Yad _ _ _ D)as Base.
split.
- apply(AtFrame mid t Result).
exact(YkPX start b mid bs pl rows count bo arr tx log buf cell directory floor M Base Root
(proj1 B)(proj2 B)Front Call).
- apply(Frames mid t Result).
pose proof(proj1 B)as(hp & os & fs & Ptr & Align & High & BsFit & TxFit & _).
destruct(returning_empty_account_heap_frame start b mid hp M Base Root Ptr Align High ltac:(lia)Call)as(top & Fr & _).
destruct Fr as[Hp Stop Al Span Block Tx Domain Byte Keep].
apply(Preserve b mid);[|exact SeenB].
intros a[(Low & Early)|[(Lo2 & Hi2)|(j & tb & Ij & Gj & Ca)]];[exact(Keep a ltac:(lia))|exact(Keep a ltac:(lia))|].
destruct(YcU9 b bs pl rows count bo arr tx log builder j tb(proj1 B)Ij Gj)as(hp' & Hp' & _ & Hi' & _).
unfold Qad.Yo in Ptr,Hp';rewrite Ptr in Hp';injection Hp' as <-.
apply Keep;destruct Ca;lia.
Qed.
End ActiveAccountLookup.
End Qdpz.

Module QcXG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QE9 QC0 Qtn Qd2 QgC Qb4 Qba Qbk Qby Qah Qrw QqA Qym Qkb QaU QAp QrB QoD Qe4 QBX Qau QC5 Qem Qrc QqY QdU QdJ Qc4 Qas QbX QhA QeU Qaz Qx8 QdV QBj Qcp QaW Qac Qbs Qgh QsQ QbR Qaj Qan Qcs QAn Qnn Qai QaB QN QT Qaf QJ QU QQ QG Qab Qaa.
Open Scope N_scope.
Import QcFd.
Import QaNT Qdpx Qdpz QchT.
Local Opaque evaluate Yi guestAst.


Import Qm8 QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi QaNU.

 

Section ExternalCode.
Context(bs pl rows count bo arr tx log buf cell directory:word64)(floor:N).
Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyEarly:w2n(YE bs)+64<=w2n arr+128.
Hypothesis ArrEnd:w2n arr+128<=w2n tx.
Local Abbreviation builder := (BuilderKeyBuffer buf).
Local Definition active_catalog_pair {F}(s:state 64 F):=
YaV s bs pl rows count bo arr tx log builder /\
YSO s bs pl rows count bo arr tx log buf cell directory floor.
Local Abbreviation AtFrame := (active_catalog_at_frame_pair bs pl rows count bo arr tx log buf cell directory floor).
Local Abbreviation Yrq := (Yh guestFn_get_code).
 
Theorem YjXt input ctxt s0 k out s t rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out Yrq s ->
active_catalog_pair s ->evaluate(Yrq,s)=(Some(panSem.Return rv),t) ->active_catalog_pair t /\
YcEu bs tx s t.
Proof.
intros D start Out Site(Group & Catalog)Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
destruct(YoV input ctxt s0 k out _ s D Out Site)as(owner & Bs & Sk).
pose proof Group as(h & old & fresh & Ptr & A & Max & BsEnd & TxEnd & B & _).
rewrite B in Bs;injection Bs as <-.
pose proof(YuZ input ctxt s0 k out _ s _ _ D Out Site B Sk)as KeyLow.
destruct Catalog as(hp & parts & records & zones & Dir & Snap & Ix & Floor & Bound & Regions).
pose proof Regions as(_ & _ & _ & _ & Code).
destruct(YhWs s t hp directory parts records zones bs pl rows count bo arr tx log builder buf rv
Ms Dir Group Ix Snap Sk ltac:(lia)ltac:(lia)KeyEarly(proj1 Code)(proj2 Code)Run)
as(top & more & Grow & Growth & Final & New & Group' & Index' & _ & _ & TxK & HdK).
split.
2:{ intros a[(Low & Early)|[In|H]];[|exact(TxK a In)|exact(HdK a H)];exact(YbBP s t bs pl rows count bo arr tx log builder rv a Ms Group
Sk ltac:(lia)ltac:(lia)Run Low Early). }
split;[exact Group'|].
exists top,more,records,zones;split;[exact Final|split;[exact New|split;[exact Index'|split;[exact Floor|split;[lia|]]]]].
assert(Protect:forall b n,Ycr parts records zones b n ->Ycr more records zones b n).
{ intros b n((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
unfold YPY in *;destruct Regions as(A1 & A2 & A3 & A4 & A5).
exact(conj(Protect _ _ A1)(conj(Protect _ _ A2)(conj(Protect _ _ A3)(conj(Protect _ _ A4)(Protect _ _ A5))))).
Qed.
Theorem YgwI input ctxt s0 k out s t addr lower rv(observe:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_ext_code_of)s ->
active_catalog_pair s ->w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
(forall x y,YcEu bs tx x y ->observe x ->observe y) ->
observe s ->
(forall en last v,reached(Yh guestFn_ext_code_of)s after_block_read en ->active_catalog_pair en ->lower<=clock last ->
evaluate(after_block_read,en)=(Some(panSem.Return v),last) ->observe en ->observe last) ->
evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->active_catalog_pair t /\observe t.
Proof.
intros D start Out Site C Bound Front Lo Near Addr U P Preserve Seen Witness Run Time.
assert(Frames:forall x y,Yl y=Yl x ->observe x ->observe y).
{ intros x y Same;apply Preserve;intros a _;exact(f_equal(fun z=>memory z a)Same). }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
pose proof(path_mapped _ _ _ _ Mo Site)as Ms.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)
as(vs & pc & ls & rt & a & mid & last & Args & Look & Account & Get & Next & Rest & Exit & Cl).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?st)=_=>set(account_entry:=st)in * end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(TimeMid:lower<=clock mid).
{ pose proof(evaluate_clock _ _ _ _ Rest)as Le;change(clock last<=clock mid)in Le;lia. }
destruct(YjXm bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit ltac:(lia)
input ctxt s0 k out account_entry mid addr lower a observe D Out(Yn _ _ _ _ _ _ Site Account)
(AtFrame s account_entry eq_refl C)Bound Front Lo Near eq_refl U P Preserve(Frames s account_entry eq_refl Seen)
(fun en last v At=>Witness en last v(Yn _ _ _ _ _ _ Account At))Get TimeMid)as(Mid & SeenMid).
destruct(YeE _ _ _ _ _ _ _ _ _ _ Next Rest)
as(args & body & ls' & sh & v & post & last' & A & L & CodeSite & CodeRun & After & Ret & Exit' & _).
assert(Def:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yrq,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
unfold lookup_code in L;rewrite(proj1 Mb),Def in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of CodeRun with evaluate(_,?st)=_=>set(code_entry:=st)in * end.
destruct(YjXt input ctxt s0 k out code_entry post v D Out
(Yn _ _ _ _ _ _ Site CodeSite) (AtFrame mid code_entry eq_refl Mid)CodeRun)as(Done & Words).
pose proof(Preserve code_entry post Words(Frames mid code_entry eq_refl SeenMid))as SeenPost.
pose proof(eq_trans Exit(eq_trans Exit'(Yjk _ _ _ _ Ret)))as Final.
exact(conj(AtFrame post t Final Done)(Frames post t Final SeenPost)).
Qed.
End ExternalCode.
End QcXG.

Module Qbpi.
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
Import Qn0 Qm8 QAp Qb7 Qem QbX Qas Qaby QI8 Qir Qc1 QuF Qe4 Qbdb Qbdc Qa0 Qan QbR QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau QqA Qa6 Qba Qcp.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (Yh guestFn_ext_code_of).
Local Abbreviation YxX := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]YkT).

Import Qbep QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs.

 

Import QchT QsQ Qaq Qc1 QPq QfN QfW.
Import QchU QcXG QaNT QbN2 QZ Qad Qbn Qb5 QY.
 
Lemma YcSA {F}(s:state 64 F)bs pl rows n bo arr tx log builder a:
YaV s bs pl rows n bo arr tx log builder ->journal_header s tx a ->
exists hp,Yo s hp /\w2n bs+80<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros G(j & tb & Ij & Gj & Ca).
destruct(YcU9 s bs pl rows n bo arr tx log builder j tb G Ij Gj)as(hp & H & Lo & Hi & Ap).
assert(Pre:Yda(Ybp bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88))
by(left;unfold Ybp;right;right;right;right;right;split;reflexivity).
pose proof(Ap _ _ Pre)as Sep;unfold YS in Sep;change(w2n(n2w 88:word 64))with 88 in Sep.
exists hp;destruct Ca;split;[exact H|lia].
Qed.
Theorem YfjE input ctxt s0 k out u fin lower bs pl rows n bo arr tx log builder res:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out after_block_read u ->
YaV u bs pl rows n bo arr tx log builder ->w2n YF<=w2n bs ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(after_block_read,u)=(Some(panSem.Return res),fin) ->lower<=clock fin ->
forall a,journal_header u tx a ->memory fin a=memory u a.
Proof.
intros D start Out WOut Tables Front U P Witness WTime a0 Ha.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YcSA u bs pl rows n bo arr tx log builder a0 Tables Ha)as(hp & Hp & Lo & Hi).
pose proof Tables as(hp' & os & fs & Hp' & _ & High & _ & _ & BsG & _).
unfold Yo in Hp,Hp';rewrite Hp in Hp';injection Hp' as <-.
destruct(YDr input ctxt s0 k out _ u D Out WOut)as(bs' & nib0 & Bs' & Nib0 & Nfit).
rewrite BsG in Bs';injection Bs' as <-.
pose proof(Yn _ _ _ _ _ _ Out WOut)as WRoot.
apply(YjH u fin a0 res(YN _ _(proj1 M)_ _ WRoot));[|exact Witness].
exact(initialized_witness_word input ctxt s0 k u fin hp nib0 a0 lower res D WRoot Hp High Hi Nib0 ltac:(lia)ltac:(lia)U P Witness WTime).
Qed.
Lemma Yanc {F}(x s:state 64 F)tx a:
w2n tx+72<dimword 64 ->(forall b,YA tx 72 b ->memory x b=memory s b) ->journal_header s tx a ->journal_header x tx a.
Proof.
intros Fit K(j & tb & Ij & Gj & Ca);exists j,tb;split;[exact Ij|split;[|exact Ca]].
assert(Ij':j<=64)by(cbn[List.In]in Ij;lia).
unfold Yj in *;rewrite K;[exact Gj|unfold YA;rewrite Yq by lia;lia].
Qed.
Theorem YiGF input ctxt s0 k out s t addr lower rv bs pl rows count bo arr tx log buf cell directory floor:
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out ext_body s ->
YaV s bs pl rows count bo arr tx log(BuilderKeyBuffer buf) ->
YSO s bs pl rows count bo arr tx log buf cell directory floor ->
w2n bs<=floor ->w2n YF<=w2n bs ->
sourceBase<=w2n addr ->w2n addr+20<=w2n bs ->Ya s(strlit "addr")addr ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(ext_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
(YaV t bs pl rows count bo arr tx log(BuilderKeyBuffer buf) /\
YSO t bs pl rows count bo arr tx log buf cell directory floor) /\
forall a,YA tx 72 a \/journal_header s tx a ->memory t a=memory s a.
Proof.
intros CellFit BufFit KeyEarly ArrEnd D start Out Site Tables Catalog Floor Front Lo Hi Addr U P Run Time.
pose proof Tables as(hs & os & fs & Hs & _ & HighS & _ & TxS & _).
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hs);lia).
refine(YgwI bs pl rows count bo arr tx log buf cell directory floor CellFit BufFit KeyEarly ArrEnd
input ctxt s0 k out s t addr lower rv(fun x=>forall a,YA tx 72 a \/journal_header s tx a ->memory x a=memory s a)D Out Site(conj Tables Catalog)
Floor Front Lo Hi Addr U P _(fun _ _=>eq_refl)_ Run Time).
- intros x y Keep Seen a[In|Ha].
+ exact(eq_trans(Keep a(or_intror(or_introl In)))(Seen a(or_introl In))).
+ exact(eq_trans(Keep a(or_intror(or_intror(Yanc x s tx a Fit(fun b B=>Seen b(or_introl B))Ha))))(Seen a(or_intror Ha))).
- intros en last v Here(TablesEn & _)WTime Witness Seen a[In|Ha].
+ rewrite <-(Seen a(or_introl In));exact(YhqL input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out
(Yn _ _ _ _ _ _ Site Here)TablesEn Front U P Witness WTime a In).
+ rewrite <-(Seen a(or_intror Ha));exact(YfjE input ctxt s0 k out en last lower bs pl rows count bo arr tx log(BuilderKeyBuffer buf)v D Out
(Yn _ _ _ _ _ _ Site Here)TablesEn Front U P Witness WTime a(Yanc en s tx a Fit(fun b B=>Seen b(or_introl B))Ha)).
Qed.
End Qbpi.

Module Qa20.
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
Import Qn0 Qm8 QAp Qb7 Qem QbX Qas Qaby QI8 Qir Qc1 QuF Qe4 Qbdb Qbdc Qa0 Qan QbR QG QN QT QJ Qaf QQ Qab Qaa QaB Qai QU Qaz Qac Qaj Qau QqA Qa6 Qba Qcp.
Import Qrk.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body := (Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation ext_body := (Yh guestFn_ext_code_of).
Local Abbreviation YxX := (DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "target")]YkT).

Import Qbep QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr QaKB QaMi QaNU QaPU QaDs.

 

Import QchT QsQ Qc1 QPq QfN QfW.
Import Qbpi QaNT Qaq Qac.
 
Definition YIW {F}(x y:state 64 F)(tx:word 64):=
forall a,YA tx 72 a \/ journal_header x tx a ->memory y a=memory x a.
Lemma YIX {F}(x y z:state 64 F)tx:
w2n tx+72<dimword 64 ->YIW x y tx ->YIW y z tx ->YIW x z tx.
Proof.
intros Fit K1 K2 a H;rewrite K2;[apply K1;exact H|].
destruct H as[In|Ha];[left;exact In|right;exact(Yanc y x tx a Fit(fun b B=>K1 b(or_introl B))Ha)].
Qed.
Lemma Ycdb {F}(x y:state 64 F)tx:Yl y=Yl x ->YIW x y tx.
Proof. intros E a _;change(memory(Yl y)a=memory x a);now rewrite E. Qed.
Lemma Yfgj {F}(x y:state 64 F)tx:memory y=memory x ->YIW x y tx.
Proof. intros E a _;now rewrite E. Qed.
Lemma YlEs {F}(x:state 64 F)tx:YIW x x tx.
Proof. intros a _;reflexivity. Qed.
End Qa20.

Module Qa8k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import Qge QnS.
Import QNd QNV QG4 Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH.
Import QOQ QBf QCH QBQ Qi8 QxC QL3 Qj8.
Import QNA Qbeq QOZ Qv2 QLt QGG Qim QEF QapY QFW Qaq QrK QZ Qbo QdL Qbf.
Import QafN Qb2H QbCO Qblp QmD QcX.
Local Opaque Yi guestAst evaluate.
 
Definition Yax8 {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm:=
FLOOKUP(globals s)journal_key=Some(ValWord rn) /\w2n rn<=YbC /\
YM3 s tx floor log kbuf address prior(w2n rn) /\
YrX s log(w2n rn)(Yvx s tx address prior) /\
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm /\Yte s tx log /\
YtL s bs pl rows n bo arr tx log builder msg fence first L /\
(forall p,YfM prior p ->exists q,List.In q L /\Yv q=p).




 
Definition Yhq1(bs tx log fence first:word 64)(G:list table_instance)(b:word 64)(len:N):=
(b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/(b=log /\len=YH) \/exists q,List.In q G /\YV q b len.
 




 
Theorem YkWV {F}(en fin:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp old fresh warm inners stop:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
let items:=(old++fresh)++warm in
Yf5 en bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YcS en hp owns(inners++items) ->(forall q m,List.In q inners ->List.In m items ->Yv q<>Yv m) ->
Yo fin stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals fin)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs fin=memaddrs en ->be fin=be en ->
(forall b len x,((b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/
exists q,List.In q(inners++items) /\YV q b len) ->YA b len x ->memory fin x=memory en x) ->
Yf5 fin bs pl rows n bo arr tx log builder msg fence first stop old fresh warm /\
YtL fin bs pl rows n bo arr tx log builder msg fence first inners.
Proof.
intros owns items Layen Gen Ne Pst Alt Span Gbs Gts Dfin Bfin Keep.
pose proof Layen as(_ & _ & _ & _ & _ & FM & MF & _ & _ & _ & Bl & Tl & Wl & _ & ND & Bnd).
assert(Gall:YcS fin stop owns(inners++items)).
{ apply(Yki en fin hp stop owns(inners++items)Gen(proj1 Span)Dfin Bfin).
intros q b n0 x I Seg Cell;exact(Keep b n0 x(or_intror(or_intror(or_intror(ex_intro _ q(conj I Seg)))))Cell). }
assert(Rec:forall x,YA bs 80 x \/YA tx 72 x \/YA msg 176 x ->memory fin x=memory en x).
{ intros x[Cx|[Cx|Cx]].
- exact(Keep bs 80 x(or_introl(conj eq_refl eq_refl))Cx).
- exact(Keep tx 72 x(or_intror(or_introl(conj eq_refl eq_refl)))Cx).
- apply(Keep fence(w2n first-w2n fence)x(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))));unfold YA in *;lia. }
pose proof Layen as(H & _ & _ & BsTx & TxF & FM2 & MF2 & FH & _).
assert(Bo:List.Forall2(YaP fin bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings en fin bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;left;exact V]|exact Bl].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(To:List.Forall2(YaP fin tx)tx_rows fresh).
{ apply(transfer_table_bindings en fin tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;left;exact V]|exact Tl].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Wo:List.Forall2(YaP fin msg)message_access_rows warm).
{ apply(transfer_table_bindings en fin msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dfin|intros x V;apply Rec;right;right;exact V]|exact Wl].
intros row[<-|[<-|[]]];vm_compute;discriminate. }
assert(Layf:Yf5 fin bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ apply(YdDd en fin bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm _ _ _ Layen Pst Alt Span Gbs Gts Bo To Wo).
- apply(Ywe fin stop owns(inners++items));[|exact Gall].
intros x I;apply in_or_app;right;exact I.
- exact ND. }
split;[exact Layf|].
intros hq o2 f2 w2 Lay2.
pose proof Lay2 as(Hq & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo2 & To2 & Wo2 & Gr2 & _).
pose proof(Yc7 fin stop hq Pst Hq)as Eq;subst hq.
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybb fin stop x).
{ intros x I;exact(proj1(proj1 Gall x(in_or_app _ _ _(or_intror I)))). }
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybb fin stop x)by(intros x I;exact(proj1(proj1 Gr2 x I))).
assert(Eo:o2=old)by(apply(Yxw fin bs _ stop stop o2 _ Bo2 Bo);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact I).
assert(Ef:f2=fresh)by(apply(Yxw fin tx _ stop stop f2 _ To2 To);intros x I;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact I).
assert(Ew:w2=warm)by(apply(Yxw fin msg _ stop stop w2 _ Wo2 Wo);intros x I;[apply RdB|apply RdA];apply in_or_app;right;exact I).
subst o2 f2 w2.
split;[exact Gall|exact Ne].
Qed.
Section AFootW.
Context {F:Type}(s t:state 64 F)(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first hp stop:word 64)(prior L:list table_instance).
Hypothesis H:Yo s hp.
Hypothesis Pt:Yo t stop.
Hypothesis Al:aligned 3 stop.
Hypothesis Span:w2n hp<=w2n stop<=w2n Yy.
Hypothesis Dom:memaddrs t=memaddrs s.
Hypothesis Byt:be t=be s.
Hypothesis Keep:forall a,YA bs 80 a \/YA tx 72 a \/YA msg 176 a \/YA log YH a ->memory t a=memory s a.
Hypothesis KeepO:forall off r b len a,List.In off[16;48;64] ->Yj s tx off=Word(Yv r) ->YaM s hp r ->
YV r b len ->YA b len a ->memory t a=memory s a.
Hypothesis KeepD:forall outer rws r b len a,(forall ptr,YfM rws ptr <->YfM prior ptr) ->
Yv outer=address ->Ym1 s tx hp log kbuf outer rws ->(r=outer \/List.In r rws) ->
YV r b len ->YA b len a ->memory t a=memory s a.
Lemma jcell_afootW(i:word 64)off:w2n i<YbC ->w2n log+YH<=dimword 64 ->off+8<=32 ->
Yj t(YgA log i)off=Yj s(YgA log i)off.
Proof.
intros I Fit O;destruct(Yxp log i I Fit)as(Ps & Es);unfold Yj;apply Keep;right;right;right.
unfold YA;rewrite Yq by lia;lia.
Qed.
Lemma txcell_afootW off:w2n tx+72<dimword 64 ->off+8<=72 ->Yj t tx off=Yj s tx off.
Proof. intros Fit O;unfold Yj;apply Keep;right;left;unfold YA;rewrite Yq by lia;lia. Qed.
Lemma rjk_afootW c r:Ykv s log c hp r ->c<=YbC ->w2n log+YH<=dimword 64 ->
Ykv t log c stop r.
Proof.
intros K Cap Fit i I C0;rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia))in C0.
destruct(K i I C0)as(key & K8 & st & A1 & A2 & B1 & B2 & Sep).
exists key;split;[rewrite(jcell_afootW i 8 ltac:(lia)Fit ltac:(lia));exact K8|].
exists st;refine(conj A1(conj A2(conj B1(conj _ Sep))));lia.
Qed.
 
Theorem YkTt rn o2 f2 w2:
FLOOKUP(globals s)journal_key=Some(ValWord rn) ->w2n rn<=YbC ->
YM3 s tx floor log kbuf address prior(w2n rn) ->
YrX s log(w2n rn)(Yvx s tx address prior) ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yte s tx log ->
(forall p,YfM prior p ->exists q,List.In q L /\Yv q=p) ->
Yf5 t bs pl rows n bo arr tx log builder msg fence first stop o2 f2 w2 ->
YtL t bs pl rows n bo arr tx log builder msg fence first L ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
Yax8 t bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L stop o2 f2 w2.
Proof.
intros N Cap D T R O Cv Ry Ey Kj Kl Kc Gbs Gts Before After.
pose proof R as(hq & old & fresh & warm & Hq & _ & _ & _ & TxF & FM & MF & FH & _).
pose proof(Yc7 s hp hq H Hq)as Eh;subst hq.
assert(TxHp:w2n tx+72<=w2n hp)by lia.
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(TxFit:w2n tx+72<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Ny:FLOOKUP(globals t)journal_key=Some(ValWord rn))by(rewrite Kj;exact N).
assert(Oy:Yte t tx log).
{ apply(YaCN s t tx log hp rn stop rn H N(N.le_refl _)O Pt(proj1 Span)Ny Dom Byt).
- intros off r0 Io Gc T0 b len x Seg Cell;exact(KeepO off r0 b len x Io Gc T0 Seg Cell).
- intros o0 Oo;exact(txcell_afootW o0 TxFit Oo).
- intros i o0 I Oo;apply jcell_afootW;[lia|exact Fit|destruct Oo as[-> | ->];lia]. }
refine(conj Ny(conj Cap(conj _(conj _(conj Ry(conj Oy(conj Ey Cv))))))).
- destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(_ & _ & _ & _ & H0 & _ & _ & _ & Sd & _).
pose proof(Yc7 s hp h0 H H0)as E0;subst h0.
destruct Sd as(Tro & _ & Rws & _).
exists stop,outer,rws;split;[exact Reg|split;[destruct Span;lia|split;[exact Id|split;[|split;[|split]]]]].
+ apply(Ybaz s t tx hp stop log kbuf outer rws Dir TxHp Pt Al Span);[|exact Dom|exact Byt|].
* intros k Ik;destruct Ik as[<-|[<-|[<-|[]]]];[exact Gts|exact Kl|exact Kc].
* intros b n0 a Rg Cw;destruct Rg as[(-> & ->)|[Seg|(r & Ir & Seg)]].
-- apply Keep;right;left;exact Cw.
-- exact(KeepD outer rws outer b n0 a Reg Id Dir(or_introl eq_refl)Seg Cw).
-- exact(KeepD outer rws r b n0 a Reg Id Dir(or_intror Ir)Seg Cw).
+ intros i I C0 C16.
rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia))in C0;rewrite(jcell_afootW i 16 ltac:(lia)Fit ltac:(lia))in C16.
destruct(Ptr i I C0 C16)as(ptr & P24 & Rp);exists ptr;split;[|exact Rp].
rewrite(jcell_afootW i 24 ltac:(lia)Fit ltac:(lia));exact P24.
+ exact(rjk_afootW _ outer Keys Cap Fit).
+ intros r Ir;destruct(Inner r Ir)as(Lo & Rk);split;[exact Lo|exact(rjk_afootW _ r Rk Cap Fit)].
- intros i I;destruct(T i I)as(tab & key & o & W0 & W8 & W24 & Kn).
exists tab,key,o;rewrite(jcell_afootW i 0 ltac:(lia)Fit ltac:(lia)),(jcell_afootW i 8 ltac:(lia)Fit ltac:(lia)),(jcell_afootW i 24 ltac:(lia)Fit ltac:(lia)).
refine(conj W0(conj W8(conj W24 _))).
destruct Kn as[(off & Io & Ma & Gc)|Kn];[left|right;exact Kn].
exists off;split;[exact Io|split;[rewrite Dom;exact Ma|]].
assert(Off:off<=64)by(destruct Io as[<-|[<-|[<-|[]]]];lia).
rewrite(txcell_afootW off TxFit ltac:(lia));exact Gc.
Qed.
End AFootW.
End Qa8k.

Module QcFe.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qa8k QOD QzN QBf QdL QaG Qck Qbn Qb5 QbC QaA Qar Qj8 QaD QCH QsJ QcD QY Qak.
Import ListNotations.
Open Scope N_scope.

Theorem YkTl {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first hp old fresh warm:
Yf5 s bs pl rows count bo arr tx log builder msg fence first hp old fresh warm ->
FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) ->
YM3 s tx floor log kbuf address[]0 ->
(forall off,List.In off[16;48;64] ->exists tab,Yj s tx off=Word tab /\Yd5 s tab) ->
Yax8 s bs pl rows count bo arr tx floor log kbuf address builder msg fence first(n2w 0) [] []hp old fresh warm.
Proof.
intros Lay Count Directory Empty.
assert(Own:YR bs pl rows count bo arr tx log builder fence first log YH).
{ unfold YR,Yag,Yda,Ybp,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity. }
assert(History:=YjZ5 s bs pl rows count bo arr tx log builder msg fence first(ex_intro _ hp(ex_intro _ old(ex_intro _ fresh(ex_intro _ warm Lay))))Own Count Empty).
unfold Yax8;change(w2n(n2w 0:word 64))with 0.
refine(conj Count(conj(N.le_0_l _)(conj Directory(conj(Ygeq _ _ _)(conj Lay(conj History _)))))).
split.
- intros h os fs ws L;split;[|intros r m Bad;contradiction].
destruct L as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Group & _);exact Group.
- intros p(q & Bad & _);contradiction.
Qed.
End QcFe.

Module QcFf.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qa8k QOD QzN QBf QdL QaG Qck Qbn Qb5 QbC QaA Qar Qj8 QaD QCH QsJ QcD QY Qak.
Import ListNotations.
Open Scope N_scope.

Import string.
Import mlstring.
Import Parameters.
Import QcFe QaMR QaO Qbm QaT Qbb QaI Qa4 QaL Qcd Qa9 QEF Qr3 Qu7 Qx2 Qae.

Theorem YkTm {F}(s:state 64 F)bs pl rows count bo arr tx floor log kbuf address builder msg fence first:
YcR s bs pl rows count bo arr tx log builder msg fence first ->
sourceBase<=w2n bs ->w2n floor<=w2n first ->w2n log+YH<=w2n address ->
FLOOKUP(globals s)journal_key=Some(ValWord(n2w 0)) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Yj s tx 32=Word address ->Yaj s address 24(n2w 0) ->
(forall off,List.In off[16;48;64] ->exists tab,Yj s tx off=Word tab /\Yd5 s tab) ->
exists hp old fresh warm,Yax8 s bs pl rows count bo arr tx floor log kbuf address builder msg fence first(n2w 0) [] []hp old fresh warm.
Proof.
intros Active Base Floor Address Count Journal Cap Addr Zero Owners.
destruct Active as(hp & old & fresh & warm & Ptr & Al & Lim & Bs & Tx & Fence & Msg & Bound & BsName & Ts & Bl & Tr & Wa & Group & ND & Bounds).
destruct(Ybg s tx _ _(Build_record_table 32 20 24 8)Tr ltac:(cbn[tx_rows List.In];tauto))as(xs & outer & ys & Eq & Slot & Width & Stride).
assert(I:List.In outer((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
change(Yaj s tx 32(Yv outer))in Slot.
assert(address=Yv outer)by(rewrite(proj2 Slot)in Addr;now injection Addr);subst address.
destruct(YbqZ s hp outer(proj1(proj1 Group outer I))Zero)as(Row & Empty & Terminal).
assert(Dir:Ym1 s tx hp log kbuf outer[]).
{ refine(conj Ts(conj Slot(conj _(conj Al(conj Ptr(conj Lim(conj Journal(conj Cap(conj _ Terminal)))))))));[lia|].
refine(conj Row(conj Address(conj _ _)));[intros r[]|intros r q[]]. }
exists hp,old,fresh,warm;refine(YkTl s bs pl rows count bo arr tx floor log kbuf(Yv outer)builder msg fence first hp old fresh warm _ Count _ Owners).
- exact(conj Ptr(conj Al(conj Lim(conj Bs(conj Tx(conj Fence(conj Msg(conj Bound(conj BsName(conj Ts(conj Bl(conj Tr(conj Wa(conj(Y2c s hp _ _ Group)(conj ND Bounds))))))))))))))).
- exists hp,outer,[];refine(conj(fun _=>iff_refl _)(conj _(conj eq_refl(conj Dir(conj _(conj _ _))))));[lia|intros i Lt;lia|apply YgVh|intros r[]].
Qed.
End QcFf.

Module QaaO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qem QBv Qx8 QdV QbX Qii QaT Qbb QaO Qbn Qas Qaz Qa9 Qac Qav QQ QG QN QT QJ Qaf QY Qar Qbm Qb5 QaI QU QbT Qaq.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QC5 QayP QaE2 QaFg QaFR QaF9 QaGa Qava QaHr.

 

Import QaNT QbN2 Qa4 Qar Qad Qh6 QcP QaA Qap QZ QH5 Qae Qa9 QaT.
Import Parameters.
 
Import Qbph Qa20 QaNT Qbpi QbN2 Q7u QcFf Qa8k Qv2 QcD QaI QaD QsJ QZ Qaq QaA.
Definition YbtM {F}(x:state 64 F)(log:word 64):=
FLOOKUP(globals x)journal_key=Some(ValWord(n2w 0)) /\FLOOKUP(globals x)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals x)(strlit "journal_cap")=Some(ValWord(n2w YbC)).
 
Definition YFl {F}(x:state 64 F)(tx log address:word 64):=
YbtM x log /\w2n tx+72<=w2n address /\w2n log+YH<=w2n tx /\w2n address+88<=scratchStart /\
Yj x tx 32=Word address /\Yaj x address 24(n2w 0) /\
forall off,List.In off[16;48;64] ->exists tab,Yj x tx off=Word tab /\Yd5 x tab /\w2n tab+88<=scratchStart.
Lemma YdVP {F}(m after x:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns address:
(forall b len,YR bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
YaR after bs tx msg fence first owns ->YaV after bs pl rows n bo arr tx log builder ->
YLk after tx log address ->YIW m after tx ->YIW m x tx ->
memaddrs x=memaddrs after ->YbtM x log ->
YFl x tx log address.
Proof.
intros Cover Own G(AF & LF & _ & _ & _ & Slot & (Dm & Leaf) & Roots)Ka Kx Dom LJ.
assert(Fit:w2n tx+72<dimword 64)by(pose proof(w2n_lt address);lia).
assert(K:forall a,YA tx 72 a \/journal_header after tx a ->memory x a=memory after a).
{ intros a H.
assert(H':YA tx 72 a \/journal_header m tx a)
by(destruct H as[In|Ha];[left;exact In|right;exact(Yanc m after tx a Fit(fun b B=>eq_sym(Ka b(or_introl B)))Ha)]).
rewrite(Kx a H'),(Ka a H');reflexivity. }
assert(Hdr:forall j tab off,List.In j[16;32;48;64;24;56] ->Yj after tx j=Word tab ->off+8<=88 ->
w2n tab+88<=scratchStart /\Yj x tab off=Yj after tab off).
{ intros j tab off Ij Gj Off.
destruct(YcU9 after bs pl rows n bo arr tx log builder j tab G Ij Gj)as(hp & _ & Lo & Hi & _).
assert(Lim:w2n tab+88<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(C:forall o,o+8<=88 ->YA tab 88(tab+n2w o)%w)by(intros o O;unfold YA;rewrite Yq by lia;lia).
split.
- destruct(YaHF after bs pl rows n bo arr tx log builder msg fence first owns(tab+n2w 80)%w Cover Own
(ex_intro _ j(ex_intro _ tab(conj Ij(conj Gj(C 80 ltac:(lia)))))))as(S & _).
rewrite Yq in S by lia;lia.
- unfold Yj;apply K;right;exists j,tab;exact(conj Ij(conj Gj(C off Off))). }
assert(TxC:forall off,off<=64 ->Yj x tx off=Yj after tx off).
{ intros off O;unfold Yj;apply K;left;unfold YA;rewrite Yq by lia;lia. }
destruct(Hdr 32 address 24 ltac:(cbn;tauto)Slot ltac:(lia))as(AS & A24).
refine(conj LJ(conj AF(conj LF(conj AS(conj _(conj _ _)))))).
- rewrite TxC by lia;exact Slot.
- split;[rewrite Dom;exact Dm|rewrite A24;exact Leaf].
- intros off Io;destruct(Roots off ltac:(cbn in Io|-*;tauto))as(p & Gp & Rp).
assert(Ij:List.In off[16;32;48;64;24;56])by(cbn in Io|-*;tauto).
destruct(Hdr off p 56 Ij Gp ltac:(lia))as(PS & P56).
exists p;split;[rewrite TxC by(cbn in Io;lia);exact Gp|split;[unfold Yd5 in *;rewrite P56;exact Rp|exact PS]].
Qed.
Lemma Ye5B {F}(x y:state 64 F)tx log address:
YFl x tx log address ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
memaddrs y=memaddrs x ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->
YFl y tx log address.
Proof.
intros((Z & J & C) & AF & LF & AS & Slot & (Dm & Leaf) & Roots)Ks Dom Low.
assert(Lim:w2n address+88<dimword 64)by(change scratchStart with 2952790016 in AS;change(dimword 64)with 18446744073709551616;lia).
assert(TxC:forall off,off<=64 ->Yj y tx off=Yj x tx off).
{ intros off O;unfold Yj;apply Low;rewrite Yq by lia;change scratchStart with 2952790016 in AS|-*;lia. }
refine(conj _(conj AF(conj LF(conj AS(conj _(conj _ _)))))).
- unfold YbtM;rewrite(Ks journal_key),(Ks(strlit "journal")),(Ks(strlit "journal_cap"))by(cbn;tauto);exact(conj Z(conj J C)).
- rewrite TxC by lia;exact Slot.
- split;[rewrite Dom;exact Dm|unfold Yj in *;rewrite Low;[exact Leaf|rewrite Yq by lia;lia]].
- intros off Io;destruct(Roots off Io)as(p & Gp & Rp & PS);exists p.
assert(PL:w2n p+88<dimword 64)by(change scratchStart with 2952790016 in PS;change(dimword 64)with 18446744073709551616;lia).
split;[rewrite TxC by(cbn in Io;lia);exact Gp|split;[unfold Yd5,Yj in *;rewrite Low;[exact Rp|rewrite Yq by lia;lia]|exact PS]].
Qed.
End QaaO.

Module QaS5.
Import QaV.
Import Qbp Qrd QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Import RegisteredStackPhrase Qay QaH QzF QeO Q5c QdS QaK Qdu QtS.
Import Qah.
Import Ast.
Import QN QT.
Import QfF.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qv2 QMm Q6D QaD Qj8 QeL Qjg Qas QdO.
Import QIp Qh9 Qa2 Qbv Qdu Qek QY QU Qaf.
Definition rollback_counter_keys:=[journal_key;strlit "journal";strlit "journal_cap"].
Example stack_helpers_keep_rollback_counters:
forallb(fun k=>forallb(preserves_key k 7)Y01)rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgtR {F}(s t:state 64 F)op fuel r:
mapped s ->Ya s(strlit "op")op ->YvU YcE fuel op=true ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->
forall key,List.In key rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros M Arg Check Run Flow key In.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)key=FLOOKUP(globals s)key).
refine(Ybo4 dispatcher s P _ YcE _ M fuel op s t r Check Arg(reached_root _ _)eq_refl Run Flow).
- intros x y Eq _ _ H;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact H.
- intros site f args Checked Here x p ls rt o z At P0(vs & _ & L & _)Call End;pose proof(YN _ _(proj1 M)_ _ At)as C;rewrite C in L.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Keys.
pose proof((proj1(forallb_forall _ _))Keys f(YAd f Checked))as K.
exact(eq_trans(Ybw key 7 f K vs p ls rt L(set_locals ls(dec_clock x))z o C Call)P0).
Qed.
End QaS5.

Module QbCW.
Import QaV.
Import Qbp Qrd QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcO QcU Q4M QaK Qa1 Qap QQ Qcf Qni Q9q Q9r QLs Qsg Q9x Qae Qad Qbo Qaa Qao QaA QY Qac.
Import Qa6N Qash QG QJ Qab QaR Qic QaG QbM.
Open Scope N_scope.
Import QbfY QBl Qer QeL Qd6 QZ Qbr Qag.
Import RegisteredStackPhrase Qay QaH QzF QeO Q5c QdS QaK Qdu QtS.
Import Qah.
Import Ast.
Import QN QT.
Import QfF.
Local Opaque evaluate Yi dispatcher guestAst.
Import Qv2 QMm Q6D QaD Qj8 QeL Qjg Qas QdO.
Import QIp Qh9 Qa2 Qbv Qdu Qek QY QU Qaf.
Import QaS5 Qbrd QXb ProtectedGlobal.
Example push_rollback_keys_checked:
forallb(fun k=>preserves_key k 8(strlit "op_push"))rollback_counter_keys=true.
Proof. vm_compute;reflexivity. Qed.
End QbCW.

Module QbGl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL QnU Qap.
Import QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac QjF QaA.
Import QcP Qbo QQ Qah ProtectedGlobal Qad Qae Qaa QdO Qkt QeO QbF.
Import QfF Qay QaH Qak QeN QiY QaV Qjt QjE QdS.
Import QgR Qer QeL Qam Qbv Qao Qbg Qa6 Qab Qhw QeT Qaf.
Import Qd6 Qjg Qbr Qag Qi6 QjP QdX Qh9 Qbe Qmw QpI PlacedSites.
Import QsM Qqc Qrl Qgb QoK Qdd Qa7 QcZ Qbq QsI RunInvCont Qrj.
Import QeV Qnv SiteEm Qrz QrD QrH QsP QhS QgM.
Import QqO QrS Ql1 Qqo QrL Qrf Qiq QjC Qj5 QlF Qdc QrM.
Import QnV HandlerFam3 Qrt CoreSites2 Qrb QrI Ql5 Qpy Qnx QkV CoreSites3.
Import QpD QhF Qbc Qh1 QrQ Qaw Qat QbL Qrr Qcw Qbz Qa3.
Import QrP Qob QmJ QqL QhY Qp4 QhI Qql Qd9 Qmt Qnf Qj0.
Import Qr8 Qrn Qff Qee Qa0 Qr0 Qla QaX QaB QdP Qq9 Qln.
Import Qw6 Qw9 QmX QCY QzX QbJ QDI Qdg Qct QbO QG QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf Qdy QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM Qan.
Import QaU Qaj QaN Qch Qba Qs1 Qbi Qqj Qss QbK QbY Qda.
Import Qh3 QdF Qo2 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG Qai QpR Qjb QfO Qde Qfj QCl QlA QbG.
Import QBU Qfo Qfk QbB QhG QaG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE QpY Qav Qse Qw3 QBn QhV QCi.
Import QCV QFi QbD QdQ Qdr QgZ QcE Qrm QnN QaP QcW Qoe.
Import Qks Qgg Qb1 Qmn Qeq Qce Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh QcK Qt1.
Import QyN QAF QCP QEs QkK QEN LowCells QER QES QEt QEx QiP.
Import QbA QDY QE8 QD1 Qi9 QzB QFu Qau Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB Qbn QbX Qb5 Qas Qaz Qht Qbs Qe4 Qkb QaW Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qby Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qbm Qaq Qii QaT.
Import Qbb QaO Qa9 QAY QuB QBv Qar QaI QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz QbH Qc0 Qfa QfA QaZ Qa8 QcS.
Import Qef QbI QdR QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import QaD Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QcA Qdw QfN QfW Qjk QgJ Qlj Qdj QtX QbN QF5 Qm8.
Import QFA QuF.
Import Qij.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QAN QHS QIm QHT QID.
Import Qmv QIN Qso QHR QIk QIw.
Import Qmh QHE QHD QIj QiX Qi8 QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp QaC Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg QaJ Qfx Qdz Qm0 QaF QoA Qo1.
Import QaY Qd3 QcJ Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 Qou QxI QnT.
Import Qjm Qwj Qwu Qf9 Qbj Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QvP QGY QkI QGQ QHn QIx QjK QiH QH2 QIL.
Import Qkc Qcl Qeh QcR QhL QfD Qc2 QcQ QmU Qbh Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qs8 Qei Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM Qnp QHp QGS QoM QIF Qpj.
Import QiM QhZ Qwm QtR QnW.
Import QJc Qny.
Import Parameters SourceSemantics.
Import option.
Import QH3 Qr5 QHh Qcr QGq QGd QFD QEL Qx7 QFS QrR QnH.
Import Qbl QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq Qpj Qba QiM Qny QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qc9 Qds Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8 Qgt.
Import QyO Qsj QBI QBV QBW QB4 QBC QBu QJi.
Import QpA Quq QcM.
Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 Qkp QIO LinRel QCj QzU QB1 QC1 LinDom.
Import QDe QED QIG.
Import QJG Qzo Qwc QGt Qnp.
Import ZArith.
Import QvK Qhn Qua QDm QDn QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.

Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import Qro QyI QJA QJJ QH5 QJT QDo QJU Qtd QJK.
Import Qr5 Qh7 QmX Qj0 Qcw Qa3 QdP QkK.
Import Qc9 QnO Qra Qk9 QlN Qds Qad QaI QkN Qfi Qea Qd0 QY.
Import QdF Qo2 Qa2 Qax Qbw Qdc.
Import Classical.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).

 
Import QCL QlZ.
Import QN QQ Qa3 QJ Qao QU QaG QrK Qge QyX QaD Qae Qat Qee Qbc Qa0 Qik Qdl QbD Qbe Qag QCQ Qie Qi8 QjK Qd9 Qro QdP Qcw QxD QZ Qkp.
Import alignment.

Import QdL QbY QnW Qff QaL Qee Qan.
Import Qqa QeN QhY Qmt Qla Qav Qak QhF Qbc Qbe.
Import QCL QJL Qbb QzQ.
Import QAK QFB QEK Qy3 Qpg Qcj QbA QaA Qap QkV Qax Qbt QGT QxC QN FirstDirectRows Qgr QaT QaO Qas Qa6 Qby QaD.
Open Scope N_scope.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ Qu7.
Import QCQ Qac.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt QaG.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3 Qj8.
Import Qv2 QQm Q69 Qh8 Qbv QaV Qbr.
Local Opaque Yi guestAst evaluate.
Section ChildArm.
Context {F:Type}(bs pl rows n bo arr tx floor log kbuf address:word 64)(builder:Qas.builder_region)(msg fence first:word 64).
Let P:=fun x:state 64 F=>Yrm x bs pl rows n bo arr tx floor log kbuf address builder msg fence first.


 


End ChildArm.
End QbGl.
