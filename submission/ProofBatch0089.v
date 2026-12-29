From Candidate Require Import ProofBatch0066 ProofBatch0030 ProofBatch0042 ProofBatch0043 ProofBatch0037 ProofBatch0009 ProofBatch0023 ProofBatch0018 ProofBatch0028 ProofBatch0000 ProofBatch0001 ProofBatch0035 ProofBatch0015 ProofBatch0014 ProofBatch0024 ProofBatch0044 ProofBatch0046 ProofBatch0005 ProofBatch0036 ProofBatch0006 ProofBatch0082 ProofBatch0027 ProofBatch0083 ProofBatch0088 ProofBatch0045 ProofBatch0081 ProofBatch0056 ProofBatch0054 ProofBatch0084 ProofBatch0080 ProofBatch0055 ProofBatch0062 ProofBatch0047 ProofBatch0016 ProofBatch0064 ProofBatch0086 ProofBatch0026 ProofBatch0004 ProofBatch0069 ProofBatch0074 ProofBatch0053 ProofBatch0071 ProofBatch0057 ProofBatch0013 ProofBatch0060 ProofBatch0058 ProofBatch0059 ProofBatch0063 ProofBatch0073 ProofBatch0038 ProofBatch0012 ProofBatch0067 ProofBatch0022 ProofBatch0051 ProofBatch0077 ProofBatch0087 ProofBatch0075 ProofBatch0076 ProofBatch0049 ProofBatch0034 ProofBatch0039 ProofBatch0029 ProofBatch0050 ProofBatch0040 ProofBatch0052 ProofBatch0041 ProofBatch0072 ProofBatch0007 ProofBatch0019 ProofBatch0003 ProofBatch0011 ProofBatch0010 ProofBatch0033 ProofBatch0068 ProofBatch0025 ProofBatch0031 ProofBatch0070 ProofBatch0061 ProofBatch0008 ProofBatch0017 ProofBatch0032 ProofBatch0065 ProofBatch0020 ProofBatch0078 ProofBatch0079 ProofBatch0085.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.

Module QaaS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QkD QaoX Qko Qj7 QdH Qns QJh QpM Qy7 QfU QAV Qqv QHN QsF QWv QMC QrW QMk Qb1 Qap Qeq QY QbU Qce Qah QQ Qaj Qau Qam Qab Qaa QG QJ Qaf Qao QN QT.

Open Scope N_scope.







Local Example Ybqk:
FLOOKUP Yi(strlit "set_delegation")=Some([],(Ycy,One)).
Proof. vm_compute;reflexivity. Qed.









Import QaMH QiN Qas6 Qdd QaOZ QVl Qaw Qbw QaV.
End QaaS.

Module Q2O.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QY QT Qeq Qap Qak Qo6 Qai QdW Qsu Qfg Qaf QJ Qac Qcl QrV QN QG QkD QXt QkO Q9X.

Open Scope N_scope.

Import QaaS QW2 Q5T QcY Qns QdH Qb1 Qj7 Qko QiN Qeo QZc QfU QQ Qaj Qab Qao Qxx.

Import QlK QkT Qqp.
Import QkG Qdd.




Definition Yhjj {F}(en:state 64 F):=forall a,scratchStart<=w2n a ->YdS(w2n a)(globals en) ->Yw2 en a.
End Q2O.

Module Qph.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QOm QT QBZ QU Qan Qaj Q6Q Q9W Qnl QaD QQ QbZ Qa6 QeV Qab Qai Qd7 Q4K Qaf Qao QJ Qbv Qaa QN QdY QG Qaz Qby Qam Q1m.

Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).
Local Abbreviation get := (strlit "get_account").
Local Abbreviation account := (Yh guestFn_get_account).

Import Qn5 Q97 QY Qap Qbq QaE QdW QB0 QkG Qdu Qc5 Qdd QC6 Qcp Qag.
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Import Qac QO6 Q3B Qbg.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->YD en ev ->YG ev ->Yj en ev 112=panSem.Word msg ->
reached prologue en site caller ->YJ site(strlit "move_ether")args ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w /\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs & Args & _).
pose proof(YbMy en caller site args msg(proj1 M)At Here
(YUX en ev msg E(Yca en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(Ybwn en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(YaO9 caller _ _ from(Ybc _ _ _ _ Msg)A)
|exact(YaO9 caller _ _ to(Ybc _ _ _ _ Msg)B)].
Qed.






Import Qfg Q2O QYb QcY QrV Qeo Qxx QkO.
End Qph.

Module QbJS.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbcb QJn Qs2 Qba Qbk QaU QG Qaf QJ QQ QT QN Qao Qaz Qau Qaj QaG Qae QdY Qa6 Qht QaqP QaQ9 Qch QJz Qab Qaa.
Open Scope N_scope.
Local Opaque evaluate.

Import QJn Qs2 Qb4 Qzu Qba Qbk Qez QaU Qc8 Qah QG Qaf QJ QQ QT QN Qaz Qby QeH Qau Qaj QaG Qae QdW Qph QdY Qnl Qht Qa6 QcF.
Import QbOq Qbnk QP5 Qbdd Qbey Qam QrW QaWR Qbzq QaR QaD QaT QaO Qbnb QaI QY Qiw QaA Qbn.
Definition YkDf {F}(en:state 64 F):=exists bs pl rows n bo arr tx log builder msg fence first,
Ybu en bs pl rows n bo arr tx log builder msg fence first /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log).
End QbJS.

Module QbXN.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbzq Qbey QbSS QamL Qaog QrW QaWR Qc5 Ql1 SiteEm Qa3 Qcr QJ Qao Qaf QG QQ QT QN Qab QlZ QdP.
Open Scope N_scope.
Local Opaque evaluate.

Import Qbt3 Qb9U Qbdd Qbnb Qch Qax Qam Qiw Qaa.

Import QbOq QbJS QasU Qak Qbh5 QlG QdP QlZ QaG QaA QaR QJn.
Definition Yclg(p:prog 64):=match p with
|panLang.Call _ f xs|DecCall _ _ f xs _=>match xs with
|panLang.Load One(Op asm.Add[Var Global g;Const off])::_=>
bool_decide(f=strlit "htab_set") &&bool_decide(g=strlit "ts") &&(w2n off=?24)
|_=>false end
|_=>false end.
Example destruction_mark_scope:
forallb(fun p=>negb(Yclg p))(subs Ycy)=true /\
forallb(fun g=>bool_decide(g=strlit "destroy_storage") ||
forallb(fun p=>negb(Yclg p))(subs(bodyof g)))YNw=true.
Proof. vm_compute;split;reflexivity. Qed.
End QbXN.

Module QdrF.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbcb Qs2 Qb4 Qba Qbk Qez QaU Qc8 Qah QG Qaf QJ QQ QT QN Qaa Qao Qaz Qby QcI Qdg Qa02 Qa03 QaD QeH Qau Qaj QaG Qae.
Open Scope N_scope.
Local Opaque evaluate.

Import QrW QJn.
Example delegation_requires_initialized_tables:
Ye0 Yd6 ProofBatch0086.Qs2.YZE
ProofBatch0086.Qs2.YaiN Ycy=false.
Proof. vm_compute;reflexivity. Qed.

Theorem Yips input ctxt s0 k en p u bs tx:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->reached Ycy en p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals u)(strlit "ts")=Some(ValWord tx) ->
w2n bs+80<=w2n tx ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)) /\w2n(YE bs)+64<=w2n tx.
Proof.
intros D start Root Local Bs Ts Pos;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _ C Good delegation_requires_initialized_tables Root)as(q & st & Q & At & Path).
pose proof(Yc9 Yd6 _ _ _ _ C At Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Path Local)as Full.
destruct(YCZ input ctxt s0 k st p u bs tx D At Full Bs Ts Pos)as(log & Lo & Hi & _).
destruct(initialized_block_key_address input ctxt s0 k st D At)as(base & BG & Key).
pose proof(YN _ _ C _ _ At)as Cs.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full)),BG in Bs;injection Bs as <-.
rewrite(proj2(Yam _ _ Keeps _ _ _ _ Cs Stable Full));split;[exact Key|lia].
Qed.
End QdrF.

Module QbOt.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaM Qtr QdP Qd9 Qbd Qab QWI Qag Qbe QJ Qaf QN QT Qa3 Qcr Qnf QLH Qdl Qam QdV Qr1 Qaa QQ Qbc Qad QaC Qat QbI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst arithmetic_reader arithmetic_read_only.

Import QlG Qb9Z Qar QoG Qbh5 Qao Q1r QaR Qk2 Qad QlZ QaG QaT Qbm Qx0 QbR Qmy QZ Qaq Qak QY QaI Qab QaO QU Qae QbX Qbo Qa9 QTq Qas QbC.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem YfE1 {F}(s u:state 64 F)q args buf bs tx msg fence first owns bytes b ls rt:
mapped s ->YZ s bs tx msg fence first owns ->owns buf bytes ->52<=bytes ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n buf+52<=w2n tx ->
lreach getcode s q u ->YJ q(strlit "htab_set")args ->
QJ.entry_call u(strlit "htab_set")args b ls rt ->exists hp r,YKf(set_locals ls(dec_clock u))hp r.
Proof.
intros M Tables O Len Sk Gap At Here Enter.
destruct(YeiB s u q args buf M Sk ltac:(pose proof(w2n_lt tx);lia)At Here)as(-> & K & G & D & B & Write).
destruct Here as(_ & <-).
destruct Tables as(hp & os & fs & ws & H & Al & Cap & _ & Room & _ & _ & _ & _ & Ts & _ & Tx & _ & Rows & _).
set(spec:=Build_record_table 40 52 56 8).
assert(I:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybg s tx _ _ spec Tx I)as(pre & target & post & Where & (Slot & _)).
assert(T:List.In target((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Where;apply List.in_or_app;right;now left).
destruct(proj1 Rows target T)as((Base & Width & Wide & Live) & Away).
assert(SlotU:Yaj u tx 40(Yv target)).
{ destruct Slot as(Dom & Cell);split;[now rewrite D|]. unfold Yj;rewrite Write;[exact Cell|right;rewrite Yq by(pose proof(w2n_lt fence);lia);lia]. }
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mu.
destruct(Ydi u _ _ b ls rt _ _ _ 0%nat(strlit "t")(YaJS(strlit "ts")40)
(proj1 Mu)Enter YbfU eq_refl eq_refl)as(tab & _ & Rd & Tab).
rewrite(YaJT u(strlit "ts")tx 40 _ ltac:(rewrite G;exact Ts)SlotU)in Rd;injection Rd as <-.
exists hp,target;split;[exact Mu|split;[exact Tab|split;[change(Yo u hp);unfold Yo;now rewrite G|split;[exact Cap|]]]].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Ylh s _ hp hp _ _ _(table_lanes target)_ Live(N.le_refl _)Width eq_refl);[exact D|exact B|].
intros c n a Seg Cell;apply Write;specialize(Away buf bytes c n O Seg);unfold YA in Cell;unfold YS in Away;lia.
Qed.
End QbOt.

Module QbOu.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbcb Qs2 Qb4 Qba Qbk Qez QaU Qc8 Qah QG Qaf QJ QQ QT QN Qaa Qao Qaz Qby QcI Qdg Qa02 Qa03 QaD QeH Qau Qaj QaG Qae.
Open Scope N_scope.
Local Opaque evaluate.

Import QrW QJn.
Import QdrF QcYw QbOt Qab QlZ Qak QaR QaWR Qa3.
Definition YcLD {F}(en:state 64 F):=forall u,reached Ycy en(Yh guestFn_get_code)u ->
exists bs tx msg fence first owns bytes,YZ u bs tx msg fence first owns /\
owns(YE bs)bytes /\52<=bytes.

Theorem YkCV input ctxt s0 k en site s key value b ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy en ->YcLD en ->reached Ycy en site s ->
YJ site(strlit "htab_set")[Ya7(strlit "ts")40;key;value] ->
QJ.entry_call s(strlit "htab_set")[Ya7(strlit "ts")40;key;value]b ls rt ->
exists hp row,YKf(set_locals ls(dec_clock s))hp row.
Proof.
intros D start Root Rows At Here Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Mark:YbWl site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(Yiow YbWl en s site(proj1 delegated_code_check)(proj2 delegated_code_check)(proj1 Me)At Mark)
as(u & Prior & Path).
destruct(Rows u Prior)as(bs & tx & msg & fence & first & owns & len & Tables & O & Fit).
pose proof Tables as(hp & os & fs & ws & _ & _ & _ & Pos & _ & _ & _ & _ & Bs & Ts & _).
destruct(Yips input ctxt s0 k en _ u bs tx D Root Prior Bs Ts Pos)as(Sk & End).
exact(YfE1 u s site _(YE bs)bs tx msg fence first owns len b ls rt(path_mapped _ _ _ _ Me Prior)
Tables O Fit Sk ltac:(lia)Path Here Enter).
Qed.
End QbOu.

Module Qbzt.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbGz Qao1 QbGy Qaur Qat7 Qbcc Qaty QaoD QbXN Qak QbJS QbOq QJn Qbwt QasU Qbnk Qbt3 QamL Qaog QrW QaWR QJ Qao Qaf QG QaR QaD QQ QT QN Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import QbOu.
Definition YcP1 {F}(en:state 64 F)(needs_row:exp 64->Prop):=
forall site s x key value b ls rt,reached Ycy en site s ->
YJ site(strlit "htab_set")[x;key;value] ->
Ya4p site=false ->YaD6 site=false ->YaDy site=false ->
QJ.entry_call s(strlit "htab_set")[x;key;value]b ls rt ->YaP0 site=false ->x<>Ya7(strlit "ts")24 ->x<>Ya7(strlit "ev")168 ->needs_row x ->YdWM s(set_locals ls(dec_clock s))x.

Definition YhFs {F}(en:state 64 F):=
(forall u,reached Ycy en(YJU false)u ->
exists bs tx msg fence first owns log,YZ u bs tx msg fence first owns /\
owns log YH /\FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)) /\
(forall writer,reached Ycy en(Yh guestFn_destroy_storage)writer ->YkDf writer) /\
YaSF en /\Yj9w en /\
(YcP1 en(fun _=>True) \/
YcLD en /\YcP1 en(fun x=>x<>Ya7(strlit "ts")40)).

Import SourceSemantics Parameters.
Import QiM Qau Qaj Qs1 QvL Qaw.
End Qbzt.

Module Qb3e.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbGz Qao1 QbGy Qaur Qat7 Qbcc Qaty QaoD QbXN Qak QbJS QbOq QJn Qbwt QasU Qbnk Qbt3 QamL Qaog QrW QaWR QJ Qao Qaf QG QaR QaD QQ QT QN Qaa Qab.
Open Scope N_scope.
Local Opaque evaluate.

Import QbOu.
Import Qbly Qbzt Qb28 QsS Qad Qao Qa3 Qcr QlG QdP.

Definition Yd7C {F}(en:state 64 F):=forall g u,In g Yauq ->reached Ycy en(bodyof g)u ->
exists bs tx msg fence first owns,YZ u bs tx msg fence first owns.

Theorem Yhuq {F}(en:state 64 F):
code en=Yi ->Yd7C en ->YcP1 en(fun x=>x<>Ya7(strlit "ts")40).
Proof.
intros C Rows site s x key val b ls rt V Here Fw S R Enter Pair NotStorage NotWarm NotCode.
destruct(YgSi en s site _ C V Here Fw S R)as(y & k & v & [= <- <- <-] & Cases).
assert(Handles:x=Ya7(strlit "bs")72 \/x=Ya7(strlit "ts")8).
{ destruct Cases as[->|[->|[A|[A|[A|[A|A]]]]]];try tauto;
destruct site;try contradiction;destruct Here as[-> ->];discriminate Pair. }
assert(Mark:account_mark site=true)by(destruct Handles as[->| ->];destruct site;try contradiction;destruct Here as[-> ->];reflexivity).
destruct(YhuN en s site C V Mark)as(g & Member & At).
destruct(Rows g s Member At)as(bs & tx & msg & fence & first & owns & Tables).
pose proof Tables as(hp & os & fs & ws & H & A & Cap & _).
assert(T:YZ(set_locals ls(dec_clock s))bs tx msg fence first owns).
{ apply(YEO s(set_locals ls(dec_clock s))bs tx msg fence first hp hp owns Tables H H A ltac:(lia));reflexivity. }
destruct Handles as[->| ->];exists bs,tx,msg,fence,first,owns;split;[exact T|discriminate|exact T|discriminate].
Qed.
End Qb3e.

Module Qb3f.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbk QamL Q6t Qbly QaDz QrW QX5 QaU Qax Qaf QJ QN QT Qcr Qa3.

Import QbC2 Qao1 Qay6.
Definition warm_body_mark(p:prog 64):=match p with Seq a _=>Yfh4 a|_=>false end.
Example warm_gate_checks:
forallb(cut_entry Y9N warm_body_mark Ya7l)(functions guestAst)=true /\
Ye0 Y9N warm_body_mark Ya7l Ycy=true /\
Ye0 Y9N warm_body_mark Ya7l(Yh guestFn_warm_address)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yipt {F}(en e:state 64 F):
code en=Yi ->reached Ycy en(Yh guestFn_warm_address)e ->
exists gate,lreach Ycy en Yjc gate /\reached Yjc gate(Yh guestFn_warm_address)e.
Proof.
intros C At;destruct warm_gate_checks as(Closed & Init & Bad).
destruct(Yft _ _ _ Closed _ _ _ _ C Init Bad At)as(q & gate & On & Pre & Post).
destruct reader_gate_checks as(_ & _ & _ & _ & Lex & Unique).
pose proof(Yb3t Y9N en gate q Lex C Pre On)as Path.
assert(InQ:In q(filter Y9N(subs Ycy)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact On]).
rewrite Unique in InQ;destruct InQ as[<-|[]];exists gate;auto.
Qed.
End Qb3f.

Module QajK.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbC2 QbOp QbC3 Qacp QKu Qb3e QbOu Q6t QrW Qbly QaDz QbXL QaA Qf8 Qas QaR QG Qaf QJ Qa3 Qcr QT QN QU QdP Qaz Qao.
Open Scope N_scope.

Import Qc5 Qae QaQ QY Qb3f Qao1 Qkj QbW Qbnk Qaqq QaA Qar Qk2 QbC Qa9 QaI Qbm Qiu Qaq Qad Qbx Qzv QDi Qes QaG QaE QaO Qao Qaa QQ QcV.

Lemma YchK {F}(e:state 64 F)bs tx msg fence first owns child:
YZ e bs tx msg fence first owns ->Yc8 e child msg ->
exists hp row,Yo e hp /\w2n hp<=w2n Yy /\YD e child /\Yj e child 168=Word(Yv row) /\
Ybb e hp row /\Yat owns row.
Proof.
intros Cat(tab & Ev & Slot & Cell).
pose proof Cat as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Warm & _).
destruct(Ybg _ _ _ _ _ Warm ltac:(left;reflexivity))as(pre & item & post & Eq & ((Dom & Field) & _)).
change(Yj e msg 152=Word(Yv item))in Field;rewrite Cell in Field;injection Field as Id.
assert(Member:YbO3 e bs tx msg tab).
{ exists msg,message_access_rows,(Build_record_table 152 20 24 4);split;[right;right;auto|split;[now left|exact(conj Dom Cell)]]. }
destruct(YchJ e bs tx msg fence first owns tab Cat Member)as(hp & row & H & Max & <- & Ready & Apart).
exists hp,row;auto 8.
Qed.
End QajK.

Module QOx.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi Qcd QbI QaV Qm7 QVI Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QNi QXX Qmy Qcd Qar Qaq QlG QaB QgM QY QU QZ QmD.
Import Qim Qjc QeE.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import words.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak Qdo Qc8.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW Qap.
Import Qagi QbW Qcj QdN Qkl.
Import QanF QEc Qjh.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import list.
Import alist.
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
Import QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 QkV Qax Qbt QGT QN Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ.
Import QCQ Qac.
Import Qb5 Qbn.
Import QaR QbW.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO.

Import QNz QJ7 QHP.
Import QGG QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNh QzN.
Import Qv2 QafN QNA Qar Qad QdL Qu7 Qx2 Qqa Qj8 QaD.

Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Qbf Qbm QaI QbC QaA QY QZ.
Import Qjh QeE Qcd Qim Qcj QbA Qap.
Import ffi.
Import QbL QcJ Qdr Qkg QwL Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan Qcw QdQ QcI Qdg Qct QaN Qdf QbY QaM Qat Q0o Qd8 QaC QvB Qn0 QaY QbN QbI QfL Qa8 Qc7 QcG Qam QiK Qq3 Qaod QD6 Qi3 Qaeo.
Import Qiu Qav Qh6 QcD Qand Qjh.
Import Q8f QagW QUd Qaov QdL QeE.
Import QEc QxQ.
Import Qas.
Import Qy2 Qbx QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX Qdc QoG.
Import QhA QeU QjS QbM.
Import Q6U QFv Qem.

Import QWm Qes Q6V QqU.
Import Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Import Qakz Qfv QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah Qaf Qab.
Import QYu QUb.
Import Q8e QxM.
Import Qamr.
Import Qar Qk2 Qa4 QalO Qhy Qbf Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.

Import QuG QaR QaG QaA QAh QYP Qcb QbC.
Import QAH Q2L QbT Qdp.
Import QON QmF.
Import QanI QalF Qcd Qli QnD.
Import Qan2 Qakl.
Import QIq Qix Qjj.
Import Q2C QadR QXX QbW.
Import Qm9 QXp.
Import pan_commonProps.
Import Qaz Qb7 QeC Qan.
Import QbX Qas QeU QhA QlC QhW QjG Qeb Qb5 Qmu QjS QeB.
Import Qv9.
Import Qjo QzM QkQ QLj Qaa Qaf.
Import QbM QiI QdJ QlH QdU.
Import QT Qck QaD Qge QQ Qab QfY Qac Qie QN.

Import Qjj.
Import QAh QMW QgC Qxe.
Import Qk2.
Import QbC.



Import QmF.
Import QakE Q8q QacD Qes QyA Qc4 QaO QbI QaT Qa9 Qbm Qad QaL Qaq QaI Qd0 QY QU Qae Qx1 QmA QAQ.
Import Q4N QqU Qem QjO Qd2 Qbn QDZ QdL.
Import QOr QdR.
Import Qak QZ Qbx.
Import Qfn QaiC.
Import Qagx QaoE Qalv Q3N QXd Qajs Qzv QadC QDi Qao Qa3 QLQ Qtl QaV Qa2 QpO QkX Qiz Qbw QbT Qaoe QG Qah ProtectedGlobal Qbt Qam Qh3 Qiu QYV QcD QJ Qa4 Qat Qaio.
Import QTr QIq.
Import Qcq Qbb QbW Qbf QPS.

Import QcV Qar.
Import Qe0 QaG QcP.
Import QaiX Qaei Q8f Q2C QaR QaA QKu Qcd Qix Qm9 Qcb.
Import Qacp QajK Qkj.
Open Scope N_scope.

Lemma Yl8 {F}(s:state 64 F)(a b:word 64):Yo s a ->Yo s b ->a=b.
Proof. unfold Yo;intros A B;rewrite A in B;injection B as E;exact E. Qed.





 
End QOx.

Module Qaus.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi Qcd QbI QaV Qm7 QVI Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QNi QXX Qmy Qcd Qar Qaq QlG QaB QgM QY QU QZ QmD.
Import Qim Qjc QeE.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import words.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak Qdo Qc8.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW Qap.
Import Qagi QbW Qcj QdN Qkl.
Import QanF QEc Qjh.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import list.
Import alist.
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
Import QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 QkV Qax Qbt QGT QN Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ.
Import QCQ Qac.
Import Qb5 Qbn.
Import QaR QbW.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO.

Import QNz QJ7 QHP.
Import QGG QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNh QzN.
Import Qv2 QafN QNA Qar Qad QdL Qu7 Qx2 Qqa Qj8 QaD.

Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Qbf Qbm QaI QbC QaA QY QZ.
Import Qjh QeE Qcd Qim Qcj QbA Qap.
Import ffi.
Import QbL QcJ Qdr Qkg QwL Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan Qcw QdQ QcI Qdg Qct QaN Qdf QbY QaM Qat Q0o Qd8 QaC QvB Qn0 QaY QbN QbI QfL Qa8 Qc7 QcG Qam QiK Qq3 Qaod QD6 Qi3 Qaeo.
Import Qiu Qav Qh6 QcD Qand Qjh.
Import Q8f QagW QUd Qaov QdL QeE.
Import QEc QxQ.
Import Qas.
Import Qy2 Qbx QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX Qdc QoG.
Import QhA QeU QjS QbM.
Import Q6U QFv Qem.

Import QWm Qes Q6V QqU.
Import Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Import Qakz Qfv QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah Qaf Qab.
Import QYu QUb.
Import Q8e QxM.
Import Qamr.
Import Qar Qk2 Qa4 QalO Qhy Qbf Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.

Import QuG QaR QaG QaA QAh QYP Qcb QbC.
Import QAH Q2L QbT Qdp.
Import QON QmF.
Import QanI QalF Qcd Qli QnD.
Import Qan2 Qakl.
Import QIq Qix Qjj.
Import Q2C QadR QXX QbW.
Import Qm9 QXp.
Import pan_commonProps.
Import Qaz Qb7 QeC Qan.
Import QbX Qas QeU QhA QlC QhW Qeb Qb5 Qmu QjS QeB.
Import Qv9.
Import Qjo QzM QkQ QLj Qaf.
Import QbM QiI QlH QdU.
Import QaA Qck QaD Qge Qab QfY Qie.

Import Qjj.
Import QAh QMW.
Import Qk2.
Import QbC.



Import QmF.
Import QakE Q8q QacD Qes QyA QaG QaR QaT Qa9 Qbm Qe0 Qd0 QAQ.
Import Q4N QqU Qem QjO Qd2 Qbn QDZ QdL.
Import QOr QdR.
Import Qbx.
Import Qix.
Import Qagx QaoE Qalv Q3N QXd Qajs Qzv QadC QDi Qao Qa3 QLQ Qtl QaV Qa2 QpO QkX Qiz Qbw QbT Qaoe QG ProtectedGlobal Qbt Qam Qh3 Qiu QYV QcD Qa4.
Import Qaei QTr.
Import Qcq Qbb QbW QPS.

Import QcV Qar.
Import QN QT QU QaX QaJ Qkr Qa7 QiG.
Import Qqq QIJ Qat QQ Qad Qae Qbc QnG Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QJ Qbs Qac.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QS5.

Import QacZ Qs5.
Import QkA QUT Qaa.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA.
Import QaiO Q2K.

Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.
Import QjG Qav7.
Import Qaxp Qaw2 Qdl Qag.
Import Quo Qc4 QgC Qxe.
Import Qasx QIq Qfn QaiC.
Import QaiX QdJ Qaio Qcb Qbf.
Open Scope N_scope.

 
Definition band_region(X:word 64->N->Prop)(lo:N)(hp:word 64)(b:word 64)(n:N):Prop:=
lo<=w2n b /\w2n b+n<=w2n hp /\(X b n \/(n=8 /\exists p k,X p k /\YA p k b)).

Lemma YbCC X lo hp b n:band_region X lo hp b n ->24<=n ->X b n.
Proof. intros(_ & _ & [Xb|(-> & _)])W;[exact Xb|lia]. Qed.

 
Lemma Ykue {F}(t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X lo hp:
Ywj t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(band_region X lo hp) ->
Ywj t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX).
split;[exact Tables|exists h0,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;apply(YbCC X lo hp b len(DirCover b len P)).
exact(proj1(proj2(YmL t h0 dir parts records zones Dir b len P))).
Qed.

 
Lemma YicU {F}(t:state 64 F)bs tx msg owns X lo hp:
Yje t bs tx msg owns(band_region X lo hp) ->Yje t bs tx msg owns X.
Proof.
intros C h old fresh warm H B T W G a At.
destruct(C h old fresh warm H B T W G a At)as(b & len & (_ & _ & [Xb|(-> & p & k & Xp & Cp)]) & Cb).
- exists b,len;exact(conj Xb Cb).
- assert(E:a=b)by(apply w2n_11;unfold YA in Cb;lia).
subst a;exists p,k;exact(conj Xp Cp).
Qed.

 
Lemma Yi8B {F}(t:state 64 F)top X lo hp:
Y3R t top(band_region X lo hp) ->Y3R t top X.
Proof.
intros C ix N R b len S;apply(YbCC X lo hp b len(C ix N R b len S)).
destruct(YaO t top ix R)as(Bi & Wi & Si & Ri).
exact(proj1(proj2(Ycu t top _ _ _ _ Ri Bi Si b len S))).
Qed.
End Qaus.

Module QNj.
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
Import QaHt Q78 Qpv Qt4 Q18 QIu.
Import QTq QaEy Qf8 Qbn Qb5 QbT QbX Qas QZ QdV.
Import alignment.
Import Qmy Qk2 QhU Qe2 QrJ Q78.
Import SourceSemantics Parameters.
Import QaI Qae Qds Qah QxM.
Import Qaz4 QarM QaBl QaEb QaAQ Qix QyA QnS QpL QnP Qd2.
Import QaKC.
Import QbA Qazk QbM Qew Qdp.
Lemma Ytj {F}(s:state 64 F)hp r b n:
Ybb s hp r ->YV r b n ->w2n(Yv r)<=w2n b.
Proof.
intros(_ & _ & _ & _ & _ & _ & _ & _ & pos & z & live & slots & Lay & _)Seg.
destruct Lay as((Head & NodeEnd & OrdEnd) & Key & KeyEnd & _).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Theorem Yh5h {F}(s t:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet stop msg fence first hp ix rv:
let owns:=Yag(YR bs pl rows count bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord(YE bs)) ->
registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Yo s hp ->FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->Yay s hp ix ->
(forall b n,YV ix b n ->w2n dir<=w2n b /\ w2n b+n<=w2n buf) ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->
w2n buf<=w2n(Y8(memory s)tx 40) ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->
exists top,Yo t top /\aligned 3 top /\w2n hp<=w2n top<=w2n Yy /\
FLOOKUP(globals t)(Yae true)=Some(ValWord(Yv ix)) /\ Yay t top ix /\
forall b n a,YV ix b n ->YA b n a ->memory t a=memory s a.
Proof.
intros owns M Sk(Runtime & h & parts & records & zones & old & fresh & index & H & Dir & B & T & G & Rest)P Named Ready Span Early Dbuf Btx ReadFloor Run.
unfold Yo in H,P;rewrite P in H;injection H as <-.
destruct Runtime as(h & os & fs & ws & Ptr & A & L & BT & TF & _ & _ & _ & _ & Ts & _).
unfold Yo in Ptr;rewrite P in Ptr;injection Ptr as <-.
set(spec:=Build_record_table 40 52 56 8).
destruct(Ybg s tx _ _ spec T ltac:(unfold spec;cbn;tauto))as(xs & q & ys & Eq & Slot & W & Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row & Apart).
assert(Safe:forall p size,YV q p size ->YS(YE bs)52 p size).
{ intros p size S;pose proof(Apart _ 64 p size ltac:(apply Qf8.active_key_region)S);unfold YS in *;lia. }
destruct(YaM6 s t hp tx _ q rv M P A L Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot Row Safe Run)as((top & Hp & Al & Grow) & _ & Keep).
assert(Addr:Y8(memory s)tx 40=Yv q).
{ unfold Y8;pose proof(proj2 Slot)as V;change(memory s(tx+n2w 40)%w=Word(Yv q))in V;now rewrite V. }
rewrite Addr in ReadFloor.
assert(Words:forall b n a,YV ix b n ->YA b n a ->memory t a=memory s a).
{ intros b n a S C;destruct Ready as(Base & Width & Wide & Live).
destruct(YgU _ _ _ _ _ _ Live Base Wide b n S)as(Lo & Size & End).
destruct(Span b n S)as(Left & Right);apply(Keep b n a Lo Size End);[right;lia| |exact C].
intros c k Src;pose proof(Ytj s hp q c k Row Src);left;lia. }
exists top;split;[exact Hp|split;[exact Al|split;[exact Grow|split;[|split;[|exact Words]]]]].
- rewrite(Yao _ _(proj1 storage_index_global_closed)(body,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named.
- destruct Ready as(Base & Width & Wide & Live);split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(Yfr s t hp top _ _ _(table_lanes ix)_ Live(proj1 Grow)Width eq_refl(proj1(evaluate_invariants _ _ _ _ Run))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Words).
Qed.
End QNj.

Module QauH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi Qcd QbI QaV Qm7 QVI Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QNi QXX Qmy Qcd Qar Qaq QlG QaB QgM QY QU QZ QmD.
Import Qim Qjc QeE.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import words.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak Qdo Qc8.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW Qap.
Import Qagi QbW Qcj QdN Qkl.
Import QanF QEc Qjh.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import list.
Import alist.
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
Import QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 QkV Qax Qbt QGT QN Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ.
Import QCQ Qac.
Import Qb5 Qbn.
Import QaR QbW.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO.

Import QNz QJ7 QHP.
Import QGG QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNh QzN.
Import Qv2 QafN QNA Qar Qad QdL Qu7 Qx2 Qqa Qj8 QaD.

Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Qbf Qbm QaI QbC QaA QY QZ.
Import Qjh QeE Qcd Qim Qcj QbA Qap.
Import ffi.
Import QbL QcJ Qdr Qkg QwL Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan Qcw QdQ QcI Qdg Qct QaN Qdf QbY QaM Qat Q0o Qd8 QaC QvB Qn0 QaY QbN QbI QfL Qa8 Qc7 QcG Qam QiK Qq3 Qaod QD6 Qi3 Qaeo.
Import Qiu Qav Qh6 QcD Qand Qjh.
Import Q8f QagW QUd Qaov QdL QeE.
Import QEc QxQ.
Import Qas.
Import Qy2 Qbx QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX Qdc QoG.
Import QhA QeU QjS QbM.
Import Q6U QFv Qem.

Import QWm Qes Q6V QqU.
Import Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Import Qakz Qfv QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah Qaf Qab.
Import QYu QUb.
Import Q8e QxM.
Import Qamr.
Import Qar Qk2 Qa4 QalO Qhy Qbf Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.

Import QuG QaR QaG QaA QAh QYP Qcb QbC.
Import QAH Q2L QbT Qdp.
Import QON QmF.
Import QanI QalF Qcd Qli QnD.
Import Qan2 Qakl.
Import QIq Qix Qjj.
Import Q2C QadR QXX QbW.
Import Qm9 QXp.
Import pan_commonProps.
Import Qaz Qb7 QeC Qan.
Import QbX Qas QeU QhA QlC QhW Qeb Qb5 Qmu QjS QeB.
Import Qv9.
Import Qjo QzM QkQ QLj Qaf.
Import QbM QiI QlH.
Import QaA Qck QaD Qge Qab QfY Qie.

Import Qjj.
Import QAh QMW.
Import Qk2.
Import QbC.



Import QmF.
Import QakE Q8q QacD Qes QyA QaG QaR QaT Qa9 Qbm Qe0 Qd0 QAQ.
Import Q4N QqU Qem QjO Qd2 Qbn QDZ QdL.
Import QOr QdR.
Import Qbx.
Import Qix.
Import Qagx QaoE Qalv Q3N QXd Qajs Qzv QadC QDi Qao Qa3 QLQ Qtl QaV Qa2 QpO QkX Qiz Qbw QbT Qaoe QG ProtectedGlobal Qbt Qam Qh3 Qiu QYV QcD Qa4.
Import Qaei QTr.
Import Qcq Qbb QPS.

Import QcV Qar.
Import QN QT QU QaX QaJ Qkr Qa7 QiG.
Import Qqq QIJ Qat QQ Qad Qae Qbc QnG Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QJ Qbs Qac.
Import Qg7 QaO QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QS5.

Import QacZ Qs5.
Import QkA QUT Qaa.
Import Qx1 QPj QO7 Qaq.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA.
Import QaiO Q2K.

Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.
Import QjG Qav7.
Import Qaxp Qaw2 Qdl Qag.
Import Quo Qc4 QgC Qxe.
Import Qasx QIq Qfn QaiC.
Import QdJ Qaio Qcb Qbf.
Import Qaus QaiX QOx QdU QNj QbW.
Open Scope N_scope.

 
Theorem YgRc {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(hp top:word 64)(owns X:word 64->N->Prop)(lo:N):
mapped s ->Ywj s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
YbA s msg ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
Yje s bs tx msg owns X ->Y3R s hp X ->
(forall old fresh warm,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->List.Forall2(YaP s msg)message_access_rows warm ->
YcS s hp owns((old++fresh)++warm) ->
forall a,YhQ bs tx msg((old++fresh)++warm)a ->lo<=w2n a /\w2n a+8<=w2n hp) ->
lo<=floor ->
lo<=w2n arr+128 ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Ywj t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X /\YbA t msg /\
Yje t bs tx msg owns X /\Y3R t top X.
Proof.
intros M RC Ix H Ht Al Span Cov IxCov LkB DirB IxB Names D B Band.
assert(IxL:forall ix,FLOOKUP(globals s)(Yae false)=Some(ValWord(Yv ix)) ->
Yay s hp ix ->forall b len,YV ix b len ->lo<=w2n b).
{ pose proof RC as(_ & h0 & parts & records & zones & old & fresh & index & H0 & _ & _ & _ & _ & _ & _ & Name & _ & Start & Ready & _).
pose proof(Yl8 s h0 hp H0 H)as E;subst h0.
intros ix Nm R b len S.
rewrite Name in Nm;injection Nm as Ea.
pose proof(Ya6 s hp hp index ix(YaO s hp index Ready)(YaO s hp ix R)Ea)as Ei;subst ix.
pose proof(Ytj s hp index b len(YaO s hp index Ready)S);lia. }
set(Y:=band_region X lo hp).
assert(RCY:Ywj s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y).
{ destruct RC as(Tables & h0 & parts & records & zones & old & fresh & index & H0 & Dir & Bl & Tl & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & (Heat0 & DirCover) & IX).
pose proof(Yl8 s h0 hp H0 H)as E;subst h0.
split;[exact Tables|exists hp,parts,records,zones,old,fresh,index].
do 17(split;[assumption|]);split;[split;[exact Heat0|]|exact IX].
intros b len P;split;[pose proof(Yun s hp dir parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len P);lia|split;[|left;exact(DirCover b len P)]].
exact(proj2(proj2(YmL s hp dir parts records zones Dir b len P))). }
assert(CovY:Yje s bs tx msg owns Y).
{ intros h old fresh warm Hh Bl Tl Wl G a At.
pose proof(Yl8 s h hp Hh H)as E;subst h.
destruct(Cov hp old fresh warm Hh Bl Tl Wl G a At)as(b & len & Xb & Cb).
destruct(LkB old fresh warm Bl Tl Wl G a At)as(La & Ha).
exists a,8;split;[split;[exact La|split;[exact Ha|right;split;[reflexivity|exists b,len;exact(conj Xb Cb)]]]|].
unfold YA;lia. }
assert(IxY:Y3R s hp Y).
{ intros ix Nm R b len S;split;[exact(IxL ix Nm R b len S)|split;[|left;exact(IxCov ix Nm R b len S)]].
destruct(YaO s hp ix R)as(Bi & Wi & Si & Ri).
exact(proj2(proj2(Ycu s hp _ _ _ _ Ri Bi Si b len S))). }
assert(KeepY:forall b len a,Y b len ->YA b len a ->memory t a=memory s a).
{ intros b len a(Lb & Hb & _)Ca;unfold YA in Ca;apply Band;lia. }
destruct(Yb8E s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp top owns Y
M RCY Ix H Ht Al Span CovY IxY Names D B KeepY)as(RCt & Ixt & Covt & IxCt).
split;[exact(Ykue t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X lo hp RCt)|split;[exact Ixt|split]].
- exact(YicU t bs tx msg owns X lo hp Covt).
- exact(Yi8B t top X lo hp IxCt).
Qed.
End QauH.

Module Q62.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi Qcd QbI QaV Qm7 QVI Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QNi QXX Qmy Qcd Qar Qaq QlG QaB QgM QY QU QZ QmD.
Import Qim Qjc QeE.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import words.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak Qdo Qc8.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW Qap.
Import Qagi QbW Qcj QdN Qkl.
Import QanF QEc Qjh.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import list.
Import alist.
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
Import QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 QkV Qax Qbt QGT QN Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ.
Import QCQ Qac.
Import Qb5 Qbn.
Import QaR QbW.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO.

Import QNz QJ7 QHP.
Import QGG QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNh QzN.
Import Qv2 QafN QNA Qar Qad QdL Qu7 Qx2 Qqa Qj8 QaD.

Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Qbf Qbm QaI QbC QaA QY QZ.
Import Qjh QeE Qcd Qim Qcj QbA Qap.
Import ffi.
Import QbL QcJ Qdr Qkg QwL Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan Qcw QdQ QcI Qdg Qct QaN Qdf QbY QaM Qat Q0o Qd8 QaC QvB Qn0 QaY QbN QbI QfL Qa8 Qc7 QcG Qam QiK Qq3 Qaod QD6 Qi3 Qaeo.
Import Qiu Qav Qh6 QcD Qand Qjh.
Import Q8f QagW QUd Qaov QdL QeE.
Import QEc QxQ.
Import Qas.
Import Qy2 Qbx QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX Qdc QoG.
Import QhA QeU QjS QbM.
Import Q6U QFv Qem.

Import QWm Qes Q6V QqU.
Import Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Import Qakz Qfv QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah Qaf Qab.
Import QYu QUb.
Import Q8e QxM.
Import Qamr.
Import Qar Qk2 Qa4 QalO Qhy Qbf Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.

Import QuG QaR QaG QaA QAh QYP Qcb QbC.
Import QAH Q2L QbT Qdp.
Import QON QmF.
Import QanI QalF Qcd Qli QnD.
Import Qan2 Qakl.
Import QIq Qix Qjj.
Import Q2C QadR QXX QbW.
Import Qm9 QXp.
Import pan_commonProps.
Import Qb7 QeC Qan.
Import QbX Qas QeU QhA QlC QhW Qeb Qb5 Qmu QjS QeB.
Import Qv9.
Import Qjo QzM QkQ QLj Qaf.
Import QbM QiI QlH.
Import Qck QaD Qge Qab QfY Qie.

Import Qjj.
Import QAh QMW.
Import Qk2.
Import QbC.



Import QmF.
Import QakE Q8q QacD Qes QyA Qe0 Qd0 QAQ.
Import Q4N QqU Qem QjO Qd2 Qbn QDZ.
Import QOr QdR.
Import Qbx.
Import Qix.
Import Qagx QaoE Qalv Q3N QXd Qajs Qzv QadC QDi Qao Qa3 QLQ Qtl QaV Qa2 QpO QkX Qiz Qbw QbT Qaoe QG ProtectedGlobal Qbt Qam Qh3 Qiu QYV QcD.
Import Qaei QTr.
Import QbW QPS.


Import QN QT QU QaX QaJ Qkr Qa7 QiG.
Import Qqq QIJ Qat QQ QnG Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QJ Qbs Qac.
Import Qg7 QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QS5.

Import QacZ Qs5.
Import QkA QUT Qaa.
Import Qx1 QPj QO7.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA.
Import QaiO Q2K.

Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.
Import QjG Qav7.
Import Qaxp Qaw2 Qdl Qag.
Import Quo Qc4 QgC Qxe.
Import Qasx QIq Qfn QaiC.
Import QdJ Qaio Qcb.
Import Qaus QaiX QdU.
Import Qf8 Qaz Qbc QjW.
Import QaA Qbb Qcq Qa9 Qaq Qar QaG QaO Qad Qa4 QcV Qbm QaT Qae.
Import QauH QpP QdL Qbf QOx QaR.
Open Scope N_scope.

 
Lemma YWc {F}(s:state 64 F)(bs tx msg fence first hp:word 64)owns old fresh warm:
YZ s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Yo s hp ->
YcS s hp owns((old++fresh)++warm) ->
forall a,YhQ bs tx msg((old++fresh)++warm)a ->w2n bs<=w2n a /\w2n a+8<=w2n hp.
Proof.
intros RT Pre H G a At.
pose proof RT as(h & os & fs & ws & Ptr & _ & Lim & L1 & L2 & L3 & L4 & L5 & _).
pose proof(Yl8 s h hp Ptr H)as E;subst h.
unfold YhQ in At;destruct At as[C|[C|[C|(r & b & len & I & Seg & C)]]];unfold YA in C;try lia.
destruct(proj1 G r I)as(R & Ap).
pose proof(Yat9 s hp r bs b len R Seg(Ap _ _ b len Pre Seg))as Lb.
destruct R as(Bi & Wi & Si & Ri).
destruct(Ycu s hp _ _ _ _ Ri Bi Si b len Seg)as(_ & _ & Hb).
lia.
Qed.
End Q62.

Module QakV.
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
Import Qpp QtS Qaab.
Import QsU.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi Qcd QbI QaV Qm7 QVI Qax QN QT.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QNi QXX Qmy Qcd Qar Qaq QlG QaB QgM QY QU QZ QmD.
Import Qim Qjc QeE.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak Qdo Qc8.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW Qap.
Import Qagi QbW Qcj QdN Qkl.
Import QanF QEc Qjh.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import list.
Import alist.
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

Import Qao QyX Qa0 Qik Qdl QbD QjK Qd9 Qro QdP Qkp.

Import QnW Qff Qee.
Import QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL.
Import QFB QEK Qy3 QkV Qbt QGT Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qgr.
Import QLV QG5 QLn Qa3 QFG QIv QIc QIT QGZ.
Import QCQ.


Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QaB QBY.
Import QLk.
Import QxW QFy QwO.
Import QLJ QEF.
Import QMV.
Import Qjc.
Import QEb.
Import QJB QFW.


Import QLb QMO.

Import QNz QJ7 QHP.
Import QGG QF7.
Import QMm QNU.
Import QNc.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR Qsj.
Import QOD QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNh QzN.
Import Qv2 QafN QNA Qu7 Qx2 Qqa Qj8 QaD.

Import QcP.

Import Qbo.

Import Qim Qcj QbA Qap.
Import QbL QcJ Qdr Qkg QwL Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan Qcw QdQ QcI Qdg Qct QaN Qdf QbY QaM Qat Q0o Qd8 QaC QvB Qn0 QaY QbN QbI QfL Qa8 Qc7 QcG Qam QiK Qq3 Qaod QD6 Qi3 Qaeo.
Import Qiu Qav Qh6 QcD Qand Qjh.
Import Q8f QagW QUd Qaov QdL QeE.
Import QEc QxQ.
Import Qas.
Import Qy2 Qbx QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX Qdc QoG.
Import QhA QeU QjS QbM.
Import Q6U QFv Qem.

Import QWm Qes Q6V QqU.
Import Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Import Qakz Qfv QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah Qaf Qab.
Import QYu QUb.
Import Q8e QxM.
Import Qamr.
Import Qar Qk2 Qa4 QalO Qhy Qbf Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.

Import QuG QaR QaG QaA QAh QYP Qcb QbC.
Import QAH Q2L QbT Qdp.
Import QON QmF.
Import QanI QalF Qcd Qli QnD.
Import Qan2 Qakl.
Import QIq Qix Qjj.
Import Q2C QadR QXX QbW.
Import Qm9 QXp.
Import pan_commonProps.
Import Qaz Qb7 QeC Qan.
Import Qem QbX Qas QeU QhA Qcb QbW Qar Qbx QlC QhW Qd2 QjG Qeb Qb5 Qmu QjS QeB.
Import Qv9.
Import QaO Qjo QzM QkQ QLj Qaa Qaf QaI QaL QbI.
Import QbM QiI QdJ Qc4 QlH QdU.
Import QaA QY QT QU Qck QZ QaD Qge QQ Qab Qbn QfY Qac QJ Qie QaG QN Qaq Qad Qae.
Import Qbf Qa9 Qbb Qbm Qcq QcV QaT Qa4 QaR.
Import QmF QjO Qjj.
Import QAh QMW QgC Qxe.
Import Qes QqU QOr QdL Qk2.
Import QbC.
Import QDZ.

Import QIq Qix.
Import Qom QtS Qpp QaV.
Open Scope N_scope.

Example warm_cannot_raise_evm:primitive_evm_error_free(primitive_evm_safe_callee 11)(Yh guestFn_warm_address)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlJs {F}:@YCz F(Yh guestFn_warm_address).
Proof. exact(YjP _(Yju 11)_ warm_cannot_raise_evm). Qed.
 
Lemma YbaP {F}(s t:state 64 F)o:code s=Yi ->
evaluate(Yh guestFn_warm_address,s)=(o,t) ->Yaf o ->exists ret,o=Some(panSem.Return ret).
Proof.
intros C E Fin;destruct o as[res|];cbn in Fin;[|contradiction].
destruct res;cbn in Fin;try contradiction.
all:lazymatch goal with
|E:evaluate(_,_)=(Some(panSem.Return ?w),_)|-_=>exists w;reflexivity
|E:evaluate(_,_)=(Some(Exception ?g ?x),_)|-_=>subst g;destruct(YlJs s t x C E)
end.
Qed.
End QakV.

Module QaBm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi Qcd QbI QaV Qm7 QVI Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QNi QXX Qmy Qcd Qar Qaq QlG QaB QgM QY QU QZ QmD.
Import Qim Qjc QeE.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import words.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak Qdo Qc8.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW Qap.
Import Qagi QbW Qcj QdN Qkl.
Import QanF QEc Qjh.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import list.
Import alist.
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
Import QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 QkV Qax Qbt QGT QN Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ.
Import QCQ Qac.
Import Qb5 Qbn.
Import QaR QbW.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO.

Import QNz QJ7 QHP.
Import QGG QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNh QzN.
Import Qv2 QafN QNA Qar Qad QdL Qu7 Qx2 Qqa Qj8 QaD.

Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Qbf Qbm QaI QbC QaA QY QZ.
Import Qjh QeE Qcd Qim Qcj QbA Qap.
Import ffi.
Import QbL QcJ Qdr Qkg QwL Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan Qcw QdQ QcI Qdg Qct QaN Qdf QbY QaM Qat Q0o Qd8 QaC QvB Qn0 QaY QbN QbI QfL Qa8 Qc7 QcG Qam QiK Qq3 Qaod QD6 Qi3 Qaeo.
Import Qiu Qav Qh6 QcD Qand Qjh.
Import Q8f QagW QUd Qaov QdL QeE.
Import QEc QxQ.
Import Qas.
Import Qy2 Qbx QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX Qdc QoG.
Import QhA QeU QjS QbM.
Import Q6U QFv Qem.

Import QWm Qes Q6V QqU.
Import Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Import Qakz Qfv QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah Qaf Qab.
Import QYu QUb.
Import Q8e QxM.
Import Qamr.
Import Qar Qk2 Qa4 QalO Qhy Qbf Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.

Import QuG QaR QaG QaA QAh QYP Qcb QbC.
Import QAH Q2L QbT Qdp.
Import QON QmF.
Import QanI QalF Qcd Qli QnD.
Import Qan2 Qakl.
Import QIq Qix Qjj.
Import Q2C QadR QXX QbW.
Import Qm9 QXp.
Import pan_commonProps.
Import Qaz Qb7 QeC Qan.
Import Qas QeU QhA QlC QhW QjG Qeb Qmu QjS QeB.
Import Qv9.
Import Qjo QzM QkQ QLj Qaa Qaf.
Import QbM QiI QdJ QlH QdU.
Import Qck QaD Qge Qab QfY Qac Qie.

Import Qjj.
Import QAh QMW QgC Qxe.
Import Qk2.
Import QbC.



Import QmF.
Import QakE Q8q QacD Qes QyA Qc4 QaO QbI QaT Qa9 Qad QaL QaI Qd0 Qae Qx1 QmA QAQ.
Import Q4N QqU Qem QjO Qd2 QDZ QdL.
Import QOr QdR.
Import Qbx.
Import Qfn QaiC.
Import Qagx QaoE Qalv Q3N QXd Qajs Qzv QadC QDi Qa3 QLQ Qtl Qa2 QpO QkX Qiz Qbw Qaoe QG Qah ProtectedGlobal Qbt Qam Qh3 Qiu QYV QcD QJ Qaio.
Import QTr QIq.
Import Qbb QbW Qbf QPS.

Import QcV Qar.
Import Qe0 QcP.
Import QaiX Q8f QaR QKu Qcd Qix Qm9 Qcb.

Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QhP Qaw QhD QhI QaP Qf2.
Import Qu8 QvO.
Import QakV Q2C QUd QZ Qacp QajK Qkj QaV.
Import QM5 QaA.
Import Qa4 Qfp Qhy QbT.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm Qcs Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QgW Qap.
Import QOx Qaei QaG Qcj Qjh QbA.
Open Scope N_scope.

Lemma YhnV {F}(s:state 64 F)(msg:word 64)wl:
List.Forall2(YaP s msg)QaA.message_access_rows wl ->
exists w1,List.In w1 wl /\Yj s msg 152=Word(Yv w1) /\Yas w1=20.
Proof.
intros W;unfold QaA.message_access_rows in W;inversion W as[|x y l l' R1 W'];subst.
exists y;split;[left;reflexivity|split;[exact(proj2(proj1 R1))|exact(proj1(proj2 R1))]].
Qed.

 
Lemma YlKK {F}(s t:state 64 F)(child:word 64)ret:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists tab,Yj s child 168=Word tab.
Proof.
intros M Ev Run.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaB _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(Ydi s(strlit "htab_set")_ b ls rt _ _ _ 0%nat(strlit "t")
(panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 168)]))(proj1 M)En Tset eq_refl eq_refl)as(tab & _ & Etab & _).
exists tab;exact(YbJr s _ child 168 tab Ev Etab).
Qed.

 
Lemma Yhn7 {F}(s t:state 64 F)(child:word 64)ret bs pl rows n bo arr tx log builder msg fence first:
mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->
evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->
YtO s bs pl rows n bo arr tx log builder msg fence first child ->
exists r,Yj s msg 152=Word(Yv r) /\Yj s child 168=Word(Yv r) /\Yas r<=24 /\
forall hp,Yo s hp ->YaM s hp r.
Proof.
intros M Ev Run(RM & (L168 & _) & W152 & _).
destruct(YlKK s t child ret M Ev Run)as(tab & Wt).
destruct W152 as(h1 & r & G152 & Tr1).
assert(Et:tab=Yv r).
{ unfold Y8 in L168;unfold Yj in Wt,G152;rewrite Wt,G152 in L168;exact L168. }
subst tab.
destruct RM as(h0 & old & fresh & warm & H0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wl & G & _ & _).
destruct(YhnV s msg warm Wl)as(w1 & Iw & Ew1 & Bw).
assert(Iw':List.In w1((old++fresh)++warm))by(apply in_or_app;right;exact Iw).
assert(Aw:Yv w1=Yv r)by(rewrite G152 in Ew1;injection Ew1 as Ea;exact(eq_sym Ea)).
pose proof(Ya6 s h0 h1 w1 r(proj1(proj1 G w1 Iw'))(proj1 Tr1)Aw)as Ew;subst w1.
exists r;split;[exact G152|split;[exact Wt|split]].
- rewrite Bw;lia.
- intros hp H;pose proof(Yl8 s hp h0 H H0)as E;subst hp.
exact(conj(proj1(proj1 G r Iw'))(proj2 Tr1)).
Qed.
End QaBm.

Module QaCI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi Qcd QbI QaV Qm7 QVI Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QNi QXX Qmy Qcd Qar Qaq QlG QaB QgM QY QU QZ QmD.
Import Qim Qjc QeE.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import words.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak Qdo Qc8.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW Qap.
Import Qagi QbW Qcj QdN Qkl.
Import QanF QEc Qjh.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import list.
Import alist.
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
Import QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 QkV Qax Qbt QGT QN Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ.
Import QCQ Qac.
Import Qb5 Qbn.
Import QaR QbW.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO.

Import QNz QJ7 QHP.
Import QGG QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNh QzN.
Import Qv2 QafN QNA Qar Qad QdL Qu7 Qx2 Qqa Qj8 QaD.

Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Qbf Qbm QaI QbC QaA QY QZ.
Import Qjh QeE Qcd Qim Qcj QbA Qap.
Import ffi.
Import QbL QcJ Qdr Qkg QwL Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan Qcw QdQ QcI Qdg Qct QaN Qdf QbY QaM Qat Q0o Qd8 QaC QvB Qn0 QaY QbN QbI QfL Qa8 Qc7 QcG Qam QiK Qq3 Qaod QD6 Qi3 Qaeo.
Import Qiu Qav Qh6 QcD Qand Qjh.
Import Q8f QagW QUd Qaov QdL QeE.
Import QEc QxQ.
Import Qas.
Import Qy2 Qbx QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX Qdc QoG.
Import QhA QeU QjS QbM.
Import Q6U QFv Qem.

Import QWm Qes Q6V QqU.
Import Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Import Qakz Qfv QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah Qaf Qab.
Import QYu QUb.
Import Q8e QxM.
Import Qamr.
Import Qar Qk2 Qa4 QalO Qhy Qbf Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.

Import QuG QaR QaG QaA QAh QYP Qcb QbC.
Import QAH Q2L QbT Qdp.
Import QON QmF.
Import QanI QalF Qcd Qli QnD.
Import Qan2 Qakl.
Import QIq Qix Qjj.
Import Q2C QadR QXX QbW.
Import Qm9 QXp.
Import pan_commonProps.
Import Qaz Qb7 QeC Qan.
Import Qas QeU QhA QlC QhW QjG Qeb Qmu QjS QeB.
Import Qv9.
Import Qjo QzM QkQ QLj Qaa Qaf.
Import QbM QiI QdJ QlH QdU.
Import Qck QaD Qge Qab QfY Qac Qie.

Import Qjj.
Import QAh QMW QgC Qxe.
Import Qk2.
Import QbC.



Import QmF.
Import QakE Q8q QacD Qes QyA Qc4 QaO QbI QaT Qa9 Qad QaL QaI Qd0 Qae Qx1 QmA QAQ.
Import Q4N QqU Qem QjO Qd2 QDZ QdL.
Import QOr QdR.
Import Qbx.
Import Qfn QaiC.
Import Qagx QaoE Qalv Q3N QXd Qajs Qzv QadC QDi Qa3 QLQ Qtl Qa2 QpO QkX Qiz Qbw Qaoe QG Qah ProtectedGlobal Qbt Qam Qh3 Qiu QYV QcD QJ Qaio.
Import QTr QIq.
Import Qbb QbW Qbf QPS.

Import QcV Qar.
Import Qe0 QcP.
Import QaiX Q8f QaR QKu Qcd Qix Qm9 Qcb.

Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QhP Qaw QhD QhI QaP Qf2.
Import Qu8 QvO.
Import Q2C QUd QZ Qacp QajK Qkj QaV.
Import QM5 QaA.
Import Qa4 Qfp Qhy QbT.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm Qcs Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QgW Qap.
Import QOx Qaei QaG Qcj Qjh QbA.
Import QaBm QakV.
Open Scope N_scope.

 
Lemma YlJ6 {F}(s t:state 64 F)ret:
mapped s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->exists key,Ya s(strlit "addr")key.
Proof.
intros M Run.
destruct warm_address_facts as(Bd & Tset).
rewrite Bd in Run.
pose proof(fun Hf=>YaB _ _ s t ret Hf Run)as RS;destruct(RS eq_refl)as(u & Call & Rt).
destruct(call_none _ _ s u Call)as(b & ls & rt & v & z & En & Body & Eu).
destruct(Ydi s(strlit "htab_set")_ b ls rt _ _ _ 1%nat(strlit "key")(Var Local(strlit "addr"))(proj1 M)En Tset eq_refl eq_refl)
as(kw & _ & Ek & _).
exists kw;cbn[eval lookup_kvar]in Ek;unfold Ya;exact Ek.
Qed.

 
End QaCI.

Module QarP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe Qad Qae QlZ QdP QG Qaa Qaf QJ Qao Qa3 Qafy Qd9 QU Qax Qbi Qcr QCz QDK QX5 QQ QN QT Qab Qau Qaj.
Import extra.
Import Qav Qaog Qauq Qzv Q6t.
Import Qcw QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.
Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qd1 Qis Qag Qac Qbr Qbg QbL.
Import Qbw Qat7 QpM Qqv QAV Qah Qce Qdk QZ QbV QXc Qqw.
Import Qaur QEc Qcd QNi QY QcV.
Import Q6G QasV QagN QasM Qao1.
Import Qdq QaED QaEd QatX QaDw QaDx QaDy QaDP QaDQ QaV QLN Qan Qjr Qf1 Qlb Qpq Qdg QfC QaS Qwt QYx.
Import Qamc.
Import words.
Import lemmas.
Import asm.
Import Parameters.
Import QG QJ Qax Qbi Qaf QN QT Qae Qat Qav QU Qab Qdw Qfk Qam QbL QAm Qa0 Qbz QaAz.
Import alignment.
Import QalC QaZ QauX.
Import Qayo QRv QDa QbB Qch QaU Qx7 QcN.
Import QDu QaBg Qaxq.
Import QaBC QDx.
Import QaCG QaC5 Qla.
Import QaC6 QaDr.
Import QaDq QaCF.
Import QaEE QaEF QaDN QEa QDJ QaD9 Qdq QiM QdF QaC4 QAm Qwt QlG Qom Qj6 QtS.
Import QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ Qcr QU QY.
Import QCz QDK QgM Qd9 Ql6 Qzo QQ QjK Qap QDo Qah9 Qay4 Qadn QaP QaJ QbO Qhn QdP Qat.
Import QcG Qcw Qdg Qd8 Qct QcI QaS Q93 Qax Qbi QYx.
Import Qjv Qpq QG QcS Qan Qaj Qjr QbY Qlb Qf1.
Import Qd1 Qis Qqw Qag QaV Qbr Qad6 QaCH QaAS QatX Qyg Qbw.
Import Qat8 QaEd QaDw QaDx.
Open Scope N_scope.

 
Theorem YdQw {F}(start en:state 64 F)cell ws:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YkB en ->
YaG(w2n cell+8)(globals en) ->w2n YF<=w2n cell ->w2n ws+640<=w2n cell ->
(forall p z,reached YkB en p z ->FLOOKUP(globals z)Yg3=Some(ValWord ws)) ->
forall out t,evaluate(YkB,en)=(out,t) ->YaU out ->memory t cell=memory en cell.
Proof.
intros M Base Full Floor Low WsLe Keep out t Run Good.
pose proof(YN _ _(proj1 M)_ _ Full)as C.
eapply(YgPI start en cell M Base Full Floor Low).
- intros q f args pre body loc ret rr fin Pending Lex Call Entry Eval Flow.
destruct(classic(f=strlit "rlp_encode_list_header"))as[->|Other].
+ exact(YgPB en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
+ destruct(classic(f=strlit "rlp_encode_bytes"))as[->|OtherBytes].
* exact(YgPw en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
* destruct(classic(f=strlit "rlp_encode_word"))as[->|OtherWord].
-- exact(YgPG en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
-- destruct(classic(f=strlit "rlp_put_u256"))as[->|OtherScalar].
++ exact(YgPL en _ _ _ _ _ _ _ _ _ C Floor Lex Call Entry Eval Flow).
++ assert(Id:f=strlit "secp256k1_recover").
{ unfold YdQB in Pending;repeat rewrite Bool.orb_true_iff in Pending;repeat rewrite bool_decide_spec in Pending;tauto. }
subst f;exact(YgPy start en pre fin q args body loc ret rr cell ws M Full Floor WsLe Keep Lex Call Entry Eval Flow).
- exact Run.
- exact Good.
Qed.
End QarP.

Module Qat9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaG QaA Qcj QbA Qaq QaR Qar QaT QaO QY Qa4 Qbf Qb5 Qbn QbC.
Open Scope N_scope.
Theorem Yjud {F}(s:state 64 F)bs tx msg fence first owns child:
YZ s bs tx msg fence first owns ->owns(n2w 88)(w2n bs+80-88) ->Ybf s child msg ->
forall off,off=168 \/ off=176 ->w2n bs+80<=w2n(Y8(memory s)child off).
Proof.
intros(h & old & fresh & warm & H & Al & Limit & Bs & Tx & Fence & Msg & Top & Bg & Tg & Block & Tr & Warm & Group & Unique & Bounds)Low(Ac & St).
inversion Warm as[|? ? ? ? Ba Tail];subst;inversion Tail as[|? ? ? ? Bb End];subst;inversion End;subst.
destruct Ba as((_ & Sa) & _),Bb as((_ & Sb) & _).
cbn[record_offset]in Sa,Sb.
lazymatch type of Group with YcS _ _ _ ?all=>assert(Bound:forall r,List.In r all ->w2n bs+80<=w2n(Yv r))end.
{ intros r Mem;destruct(proj1 Group r Mem)as((Base & _) & Apart).
specialize(Apart _ _ _ _ Low(or_introl(conj eq_refl eq_refl))).
unfold YS in Apart;change(w2n(n2w 88:word 64))with 88 in Apart;assert(88<=sourceBase)by(vm_compute;discriminate);lia. }
intros off[->| ->];[rewrite Ac|rewrite St];unfold Y8;unfold Yj in Sa,Sb;[rewrite Sa|rewrite Sb];cbn[theWord];
apply Bound;apply in_or_app;right;cbn;auto.
Qed.
Corollary Ye30 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first child:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Ybf s child msg ->
forall off,off=168 \/ off=176 ->w2n bs+80<=w2n(Y8(memory s)child off).
Proof.
intros Tables Links;apply(Yjud s bs tx msg fence first(YR bs pl rows n bo arr tx log builder fence first)child Tables);[|exact Links].
left;left;right;right;right;right;right;split;reflexivity.
Qed.
End Qat9.

Module Q8g.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QV7 Qbg QZ QaE Qac Qaa Qae QND QaV Q6n QpM QhN Qbe Qag Qcv QdH Qns Qd1 Qbv QN5 Qbr Qb1 Qap Qeq QaF QaJ Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.
Import Q7n QMe Qm9 Qes Qfn QaR QhK QfG Qaq QfU Qy7 Qqv QRT QarL Qc5 Qd7 Qadw Qiu QbM QhJ Qa2 Qad Qbx Qa9 QHM QHN.
Import QsF QazH.
Import Qaz3 Qaeq QaxU.
Import Qbc Qh5 QbC.
Import Base.
Import words.
Import Qhj QaP.
Import QaM Qab QaiF.
Import Qmb Qao Qah ProtectedGlobal Qbt Qbu Qbe Qcv QG Qae Qat Qwe Qdw QU QjN Qac QQ Qaj Qaf.
Import QN QT Qam Qa2 Qfk QaBx Qbs QaB Qad QZ Qaa QJ QbL.
Import alignment.
Import QFo QYx.
Open Scope N_scope.

Example recovery_names_checked:
forallb(fun key=>call_global_check key(preserves_key key 8)YkB)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YaQV {F}(e t:state 64 F)o:
code e=Yi ->evaluate(YkB,e)=(o,t) ->
forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals e)key.
Proof.
intros C Run key I.
pose proof(proj1(forallb_forall _ _)recovery_names_checked key I)as Check;cbv beta in Check.
exact(YbD key _(Ybw key 8)YkB Check e t o C Run).
Qed.

Import Qcq Qbb.
Import Qbn QbI Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qau QU Qat Qak Qdo Qc8.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5.
Import QCt Qa9 QbX.

Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Qbf Qbm QaI QbC QaA QY QZ.
Import Qjh QeE Qcd Qim Qcj QbA Qap.
Import panSem.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi Qcd QbI QaV Qm7 QVI Qax QN QT.
Import extra.
Import QN QT Qae QQ Qag Qac QJ QNi QXX Qmy Qar QlG QaB QgM QY QU QmD.
Import Qim QeE.
Import Qbn.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW Qap.
Import Qagi QbW Qcj QdN Qkl.
Import QanF QEc Qjh.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import list.
Import alist.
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
Import QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj QbA Qap QkV Qax Qbt QGT QN Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ.
Import QCQ Qac.
Import QaA QbC Qb5 Qbn.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.

Import QNz QJ7 QHP.
Import QGG QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNh QzN QaG.
Import Qv2 QafN QNA Qaq Qar Qad QdL Qbf Qu7 Qx2 Qqa Qj8 QaD.
Import ffi.
Import QbL QcJ Qdr Qkg QwL Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan Qcw QdQ QcI Qdg Qct QaN Qdf QbY QaM Qat Q0o Qd8 QaC QvB Qn0 QaY QbN QbI QfL Qa8 Qc7 QcG Qam QiK Qq3 Qaod QD6 Qi3 Qaeo.
Import Qiu Qav Qh6 QcD Qand Qjh.
Import Q8f QagW QUd Qaov QdL QeE.
Import QEc QxQ.
Import Qas.
Import Qy2 Qbx QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX Qdc QoG.
Import QhA QeU QjS QbM.
Import Q6U QFv Qem.

Import QWm Qes Q6V QqU.
Import Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Import Qakz Qfv QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah Qaf Qab.
Import QYu QUb.
Import Q8e QxM.
Import Qamr.
Import Qar Qk2 Qa4 QalO Qhy Qbf Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.

Import QuG QaR QaG QaA QAh QYP Qcb QbC.
Import QAH Q2L QbT Qdp.
Import QON QmF.
Import QanI QalF Qcd Qli QnD.
Import Qan2 Qakl.
Import QIq Qix Qjj.
Import Q2C QadR QXX QbW.
Import Qm9 QXp.
Import pan_commonProps.
Import Qb7 QeC Qan.
Import QbX Qas QeU QhA QlC QhW Qeb Qb5 Qmu QjS QeB.
Import Qv9.
Import Qjo QzM QkQ QLj Qaf.
Import QbM QiI QlH.
Import Qck QaD Qge Qab QfY Qie.

Import Qjj.
Import QAh QMW.
Import Qk2.
Import QbC.



Import QmF.
Import QakE Q8q QacD Qes QyA Qd0 QAQ.
Import Q4N QqU Qem QjO Qd2 Qbn QDZ.
Import QdR.
Import Qbx.
Import Qix.
Import Qagx QaoE Qalv Q3N QXd Qajs Qzv QadC QDi Qao Qa3 QLQ Qtl QaV Qa2 QpO QkX Qiz Qbw QbT Qaoe QG ProtectedGlobal Qbt Qam Qh3 Qiu QYV QcD.
Import Qaei QTr.
Import QPS.


Import QN QT QU QaX QaJ Qkr Qa7 QiG.
Import Qqq QIJ Qat QQ QnG Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QJ Qbs Qac.
Import Qg7 QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QS5.

Import QacZ Qs5.
Import QkA QUT Qaa.
Import Qx1 QPj QO7.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA.
Import QaiO Q2K.

Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.
Import QjG Qav7.
Import Qaxp Qaw2 Qdl Qag.
Import Quo Qc4 QgC Qxe.
Import Qasx QIq Qfn QaiC.
Import QdJ Qaio Qcb.
Import Qaus QaiX QdU.
Import Qf8 Qaz Qbc QjW.
Import QaA Qbb Qcq Qa9 Qaq Qar QaG Qad Qa4 QcV Qbm QaT Qae.
Import QauH QdL Qbf QaR.
Import QbW QaO Qe0.
Import QUd Q62 QOr QpP Qjh Qcd QOx.

 
Lemma Ya81 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(hp stop:word 64):
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
Yak t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros RM H Ht A Sp Gb Gt D B Band.
change(YZ s bs tx msg fence first(YR bs pl rows n bo arr tx log builder fence first))in RM.
change(YZ t bs tx msg fence first(YR bs pl rows n bo arr tx log builder fence first)).
destruct(YyX s bs tx msg fence first hp _ RM H)as(old & fresh & warm & Bl & Tl & Wl & G & Fr).
apply(Fr t stop Ht A Sp Gb Gt D B).
intros a C;destruct(YWc s bs tx msg fence first hp _ old fresh warm RM
(Ykg bs pl rows n bo arr tx log builder fence first)H G a C)as(Lo & Hi).
exact(Band a Lo Hi).
Qed.

 
Lemma YcFi {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp:
Yak s bs pl rows n bo arr tx log builder msg fence first ->Yo s hp ->
YbW s msg 152 ->YbW s msg 160 ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YbW t msg 152 /\YbW t msg 160.
Proof.
intros(h & old & fresh & warm & H & Ah & Hi & BsFit & TxFit & Floor & Top & First & Bs & Ts & Block & Tx & W & G & Unique & Bounds)Ptr L1 L2 Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as <-.
pose proof(w2n_lt hp)as HL.
inversion W as[|? a ? tl RA Rest];subst;inversion Rest as[|? b ? e RB End];subst;inversion End;subst.
destruct RA as((Da & Sa) & Wa & Ta),RB as((Db & Sb) & Wb & Tb).
change(Yj s msg 152=Word(Yv a))in Sa;change(Yj s msg 160=Word(Yv b))in Sb.
assert(Ia:List.In a((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Ib:List.In b((old++fresh)++[a;b]))by(apply in_or_app;right;cbn;tauto).
assert(Move:forall r,List.In r((old++fresh)++[a;b]) ->forall off,Yj s msg off=Word(Yv r) ->(off=152 \/off=160) ->
YbW s msg off ->YbW t msg off).
{ intros r I off Sr Off Lr.
destruct(proj1 G r I)as(Ready & Ap).
pose proof(conj Ready(YalK s msg off hp r Lr Sr Ready))as T.
exists hp,r;split.
- unfold Yj in *;rewrite Keep;[exact Sr| |];rewrite Yq by(destruct Off as[-> | ->];lia);destruct Off as[-> | ->];lia.
- apply(Yed s t hp r T Dom Byte).
intros b0 len cell Seg(C1 & C2);pose proof(Yil s hp r b0 len T Seg)as Hb.
pose proof(Yat9 s hp r bs b0 len Ready Seg
(Ap _ _ b0 len(Ykg bs pl rows n bo arr tx log builder fence first)Seg))as Lb.
apply Keep;lia. }
exact(conj(Move a Ia 152 Sa(or_introl eq_refl)L1)(Move b Ib 160 Sb(or_intror eq_refl)L2)).
Qed.
End Q8g.

Module QaiH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi Qcd QbI QaV Qm7 QVI Qax QN QT.
Import extra.
Import panLang.
Import panSem panProps.
Import lemmas.
Import QN QT Qad Qae QQ Qag Qac QJ QNi QXX Qmy Qcd Qar Qaq QlG QaB QgM QY QU QZ QmD.
Import Qim Qjc QeE.
Import Qcq Qbb.
Import alignment.
Import QbI Qaz.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import words.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Parameters.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak Qdo Qc8.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW Qap.
Import Qagi QbW Qcj QdN Qkl.
Import QanF QEc Qjh.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import list.
Import alist.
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
Import QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 QkV Qax Qbt QGT QN Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ.
Import QCQ Qac.
Import Qb5 Qbn.
Import QaR QbW.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO.

Import QNz QJ7 QHP.
Import QGG QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNh QzN.
Import Qv2 QafN QNA Qar Qad QdL Qu7 Qx2 Qqa Qj8 QaD.

Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Qbf Qbm QaI QbC QaA QY QZ.
Import Qjh QeE Qcd Qim Qcj QbA Qap.
Import ffi.
Import QbL QcJ Qdr Qkg QwL Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan Qcw QdQ QcI Qdg Qct QaN Qdf QbY QaM Qat Q0o Qd8 QaC QvB Qn0 QaY QbN QbI QfL Qa8 Qc7 QcG Qam QiK Qq3 Qaod QD6 Qi3 Qaeo.
Import Qiu Qav Qh6 QcD Qand Qjh.
Import Q8f QagW QUd Qaov QdL QeE.
Import QEc QxQ.
Import Qas.
Import Qy2 Qbx QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX Qdc QoG.
Import QhA QeU QjS QbM.
Import Q6U QFv Qem.

Import QWm Qes Q6V QqU.
Import Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Import Qakz Qfv QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah Qaf Qab.
Import QYu QUb.
Import Q8e QxM.
Import Qamr.
Import Qar Qk2 Qa4 QalO Qhy Qbf Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.

Import QuG QaR QaG QaA QAh QYP Qcb QbC.
Import QAH Q2L QbT Qdp.
Import QON QmF.
Import QanI QalF Qcd Qli QnD.
Import Qan2 Qakl.
Import QIq Qix Qjj.
Import Q2C QadR QXX QbW.
Import Qm9 QXp.
Import pan_commonProps.
Import Qb7 QeC.
Import QbX Qas QeU QhA QlC QhW Qeb Qb5 Qmu QjS QeB.
Import Qv9.
Import Qjo QzM QkQ QLj Qaf.
Import QbM QiI QlH.
Import Qck QaD Qge Qab QfY Qie.

Import Qjj.
Import QAh QMW.
Import Qk2.
Import QbC.



Import QmF.
Import QakE Q8q QacD Qes QyA Qe0 Qd0 QAQ.
Import Q4N QqU Qem QjO Qd2 Qbn QDZ.
Import QOr QdR.

Import Qix.
Import Qagx QaoE Qalv Q3N QXd Qajs QadC QDi Qao Qa3 QLQ QaV Qa2 Qiz Qbw Qaoe ProtectedGlobal Qbt Qam Qh3 Qiu QYV.
Import Qaei QTr.
Import QbW QPS.


Import QaX QaJ Qkr Qa7 QiG.
Import Qqq QIJ QnG Qav QaC.
Import QNn.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS Qak.
Import Qti.
Import Qg7 QfZ.
Import QRU Qde.
Import QRf QS5.

Import QacZ Qs5.
Import QUT Qaa.
Import Qx1 QPj QO7.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA.
Import QaiO Q2K.

Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew.
Import Qang Qak7 QamV Qr1 QajD.
Import QjG Qav7.
Import Qaxp Qaw2 Qdl Qag.
Import Quo Qc4 QgC Qxe.
Import Qasx QIq Qfn QaiC.
Import QdJ Qaio Qcb.
Import Qaus QaiX QdU.
Import Qf8 Qaz Qbc.
Import QaA Qbb Qcq Qa9 QaG Qbm.
Import QpP QdL Qbf QOx QaR.
Import QN QT QJ QG QQ QdV QbI QeQ Qad Qae Qac QU QZ QY.
Import Qda QfJ Qf4 Qhg QiA Qzl Qdk.
Import QfT QcT QaF QpO Qpn Qfu.
Import Qbs QaB Qfw Qat Qtc QkX.
Import Qah Qtl.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp QbT Qfp.
Import Q4r.
Import Q0c Q5b.
Import Qaat Qh6 QkA.
Import Qds QcD Qe2 Qc9 QaI.
Import Qa4.
Import Qhy.
Import QjW QaO Qco.
Import Qar.
Import Q62 QauH QKu QcV Qbx Qzv.
Open Scope N_scope.

 
Theorem YfrY {F}(s t:state 64 F)(written second bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N)
(packet stop msg fence first:word 64)(owns:word 64->N->Prop)(hp top:word 64)(lo:N):
YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns s(fun _ _=>False) ->
YbA s msg ->mapped s ->Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
(forall old fresh warm,List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->List.Forall2(YaP s msg)message_access_rows warm ->
YcS s hp owns((old++fresh)++warm) ->
forall a,YhQ bs tx msg((old++fresh)++warm)a ->lo<=w2n a /\w2n a+8<=w2n hp) ->
lo<=floor ->lo<=w2n arr+128 ->lo<=w2n written ->w2n written<=w2n second ->
(forall k,List.In k[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YkI written second bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first owns t(fun _ _=>False) /\
YbA t msg.
Proof.
intros(h & a0 & b0 & X & H0 & A0 & Cap0 & Gr & Bound & Prefix & Cover & Dir & Index)Ix M H Ht Al Span LkB Fl Ar Lw Ord Names D B Band.
pose proof(Yl8 s h hp H0 H)as E;subst h.
destruct(YgRc s t bs pl rows n bo arr tx log buf ws dir floor packet stop msg fence first hp top owns X lo
M Dir Ix H Ht Al Span Cover Index LkB Fl Ar Names D B Band)as(RCt & Ixt & Covt & IxCt).
split;[|exact Ixt].
exists top,a0,b0,X;split;[exact Ht|split;[exact Al|split;[exact(proj2 Span)|split]]].
- apply(YwA s t hp top _ _ Gr(proj1 Span)D B).
intros r b len c I Seg C.
destruct(Yc1 s hp r b len(proj1(proj1 Gr r I))Seg)as(Lb & Hb).
assert(Ra:w2n written<=w2n(Yv r))by(destruct I as[<-|[<-|[]]];cbn;lia).
unfold YA in C;apply Band;lia.
- split;[intros p k O;destruct(Bound p k O)as(L & Sz & En);split;[exact L|split;[exact Sz|lia]]|].
exact(conj Prefix(conj Covt(conj RCt IxCt))).
Qed.
End QaiH.

Module QaGc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbR Qah Qax QaU Qct Qba Qbk QQ Qaf QJ Qaa QG Qby QcG Qez Qad.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qamc QahX QSP QKu Qacp QaAT Qzv QDi Q6t Qiu QagN QrW QJn Qf8 QaR QaD QeH Qaz Qch Qb4 Qs2 Qa3 Qa6 QaA Qaq Qar Qas.
Import QaEe QdP.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qav Qam Qa0 Qag QQ.
Import Qaa QbH Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY QU Qat Qak QZ Qan Qc8.
Import QcF Qw0 QiM Qdq Qdo Qbk QaU Qez QbB QaB.
Import QcM QaK.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Qzv QEc QcV Qar Qbx Qa4 Qaq Qiu QU QaB Qae Qad QDi QY QQ QJ QNi Qcd QbI QaV Qm7 QVI Qax QN QT.
Import extra.
Import QN QT Qae QQ QJ QNi QXX Qmy QlG QgM QY QU QmD.
Import Qim QeE.
Import Qcq Qbb.
Import QbI.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC QbX.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW Qap.
Import Qagi QbW Qcj QdN Qkl.
Import QanF QEc Qjh.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import list.
Import alist.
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
Import QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 QkV Qax Qbt QGT QN Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qab QGZ.
Import QCQ Qac.
Import Qb5 Qbn.
Import QaR QbW.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO.

Import QNz QJ7 QHP.
Import QGG QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNh QzN.
Import Qv2 QafN QNA Qar Qad QdL Qu7 Qx2 Qqa Qj8 QaD.

Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Qbf Qbm QaI QbC QaA QY QZ.
Import Qjh QeE Qcd Qim Qcj QbA Qap.
Import ffi.
Import QbL QcJ Qdr Qkg QwL Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan Qcw QdQ QcI Qdg Qct QaN Qdf QbY QaM Qat Q0o Qd8 QaC QvB Qn0 QaY QbN QbI QfL Qa8 Qc7 QcG Qam QiK Qq3 Qaod QD6 Qi3 Qaeo.
Import Qiu Qav Qh6 QcD Qand Qjh.
Import Q8f QagW QUd Qaov QdL QeE.
Import QEc QxQ.
Import Qas.
Import Qy2 Qbx QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX Qdc QoG.
Import QhA QeU QjS QbM.
Import Q6U QFv Qem.

Import QWm Qes Q6V QqU.
Import Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Import Qakz Qfv QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah Qaf Qab.
Import QYu QUb.
Import Q8e QxM.
Import Qamr.
Import Qar Qk2 Qa4 QalO Qhy Qbf Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.

Import QuG QaR QaG QaA QAh QYP Qcb QbC.
Import QAH Q2L QbT Qdp.
Import QON QmF.
Import QanI QalF Qcd Qli QnD.
Import Qan2 Qakl.
Import QIq Qix Qjj.
Import Q2C QadR QXX QbW.
Import Qm9 QXp.
Import pan_commonProps.
Import Qaz Qb7 QeC Qan.
Import Qas QeU QhA QlC QhW QjG Qeb Qmu QjS QeB.
Import Qv9.
Import Qjo QzM QkQ QLj Qaa Qaf.
Import QbM QiI QdJ QlH QdU.
Import Qck QaD Qge Qab QfY Qac Qie.

Import Qjj.
Import QAh QMW QgC Qxe.
Import Qk2.
Import QbC.



Import QmF.
Import QakE Q8q QacD Qes QyA Qc4 QaO QbI QaT Qa9 Qad QaL QaI Qd0 Qae Qx1 QmA QAQ.
Import Q4N QqU Qem QjO Qd2 QDZ QdL.
Import QOr QdR.
Import Qbx.
Import Qfn QaiC.
Import Qagx QaoE Qalv Q3N QXd Qajs Qzv QadC QDi Qa3 QLQ Qtl Qa2 QpO QkX Qiz Qbw Qaoe QG Qah ProtectedGlobal Qbt Qam Qh3 Qiu QYV QcD QJ Qaio.
Import QTr QIq.
Import Qbb QbW Qbf QPS.

Import QcV Qar.
Import Qe0 QcP.
Import QaiX Q8f QaR QKu Qcd Qix Qm9 Qcb.

Import QT QN QU QkY QpN QQ QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qat Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QY QhP Qaw QhD QhI QaP Qf2.
Import Qu8 QvO.
Import Q2C QUd QZ Qacp QajK Qkj QaV.
Import QM5 QaA.
Import Qa4 Qfp Qhy QbT.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcm Qcs Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QgW Qap.
Import QOx Qaei QaG Qcj Qjh QbA.
Import QaBm QakV.

Import Qnf.
Import QLQ Qtr Qavy.
Import Qagk QaC QaY QTF Qol Qro QbT.
Import QbG Qaxu QEY QaAm.
Import Qc5.
Import Qhj.
Import QaM QaiF.
Import Qmb ProtectedGlobal Qbt Qbu Qwe QjN.
Import Qa2 QaBx Qbs QaB.
Import QaCI QaBm Qay6 QTr QPS.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe QlZ QX5 Qau.
Import Qaog Qauq Qzv Q6t.
Import QaoD QasU Qiu Qbx Qh6.
Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qac Qbg.
Import Qat7 QpM Qqv QAV Qah Qce Qdk QbV QXc.
Import Qaur QEc Qcd QNi QcV.
Import Q6G QasV QagN QasM Qao1.
Import QaED QaDy QaDP QaDQ QfC.
Import Qamc.
Import Qav Qdw Qfk QbL Qa0 Qbz QaAz.
Import QalC QaZ QauX.
Import Qayo QRv QDa QbB Qch QaU Qx7 QcN.
Import QDu QaBg Qaxq.
Import QaBC QDx.
Import QaCG QaC5 Qla.
Import QaC6 QaDr.
Import QaDq QaCF.
Import QaEE QaEF QaDN QEa QDJ QaD9 QiM QdF QaC4 QAm Qwt QlG Qom Qj6 QtS.
Import QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ QU.
Import QCz QDK QgM Qd9 Ql6 Qzo QQ QjK Qap QDo Qah9 Qay4 Qadn QaP QaJ QbO Qhn QdP Qat.
Import QcG Qcw Qdg Qd8 Qct QcI QaS Q93 Qax Qbi QYx.
Import Qjv Qpq QG QcS Qan Qaj Qjr QbY Qlb Qf1.
Import Qd1 Qis Qqw Qag QaV Qbr Qad6 QaCH QaAS QatX Qyg Qbw.
Import Qat8 QaEd QaDw QaDx.
Import QaG QaA Qaq QaR Qar QaT QaO QY Qa4 Qb5 Qbn QbC.
Import QarP Qat9 Qcj QbA QcM QcF Qc8 Qdq Qbk Qs2 QXd Qcr Qbf QOx.
Local Opaque Ye0.
Open Scope N_scope.

Example deleg_after_initialization:
Ye0 Yd6 ProofBatch0086.Qs2.YZE ProofBatch0086.Qs2.YaiN Ycy=false.
Proof. Local Transparent Ye0. vm_compute;reflexivity. Qed.

 
Theorem Yem7 input ctxt s0 k(callD:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ycy callD ->
exists st(bs ws:word 64),reached QG.entry_call start Yec st /\reached Yec st Ycy callD /\
w2n ws+640<=w2n bs /\w2n YF<=w2n bs /\
forall p u,reached Yec st p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)Yg3=Some(ValWord ws).
Proof.
intros D start Root;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _ C Good deleg_after_initialization Root)as(q & st & Q & Visit & From).
pose proof(Yc9 Yd6 _ _ _ _ C Visit Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(Yb1f input ctxt s0 k st D Visit)as(bs & ws & B & W & Room).
destruct(YaBQ input ctxt s0 k st D Visit)as(hp & _ & _ & (bs' & tab & B' & _ & Sp & _)).
rewrite B in B';injection B' as <-.
pose proof(YN _ _ C _ _ Visit)as Cs.
exists st,bs,ws;split;[exact Visit|split;[exact From|split;[exact Room|split;[exact Sp|]]]].
intros p u R;split.
- rewrite(proj2(Yam _ _(proj1 Qc8.block_pointer_after_init)_ st _ u Cs(proj2 Qc8.block_pointer_after_init)R));exact B.
- rewrite(proj2(Yam _ _ workspace_table_checked Yec st _ u Cs eq_refl R));exact W.
Qed.

 
Theorem YhVo {F}(start st s z:state 64 F)(bs ws:word 64)body1 ls1 rt1 rv
bsR pl rows n bo arr tx log builder msg fence first child:
mapped start ->base_addr start=n2w sourceBase ->
w2n ws+640<=w2n bs ->w2n YF<=w2n bs ->
(forall p u,reached Yec st p u ->
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)Yg3=Some(ValWord ws)) ->
reached Yec st Ymj s ->reached QG.entry_call start Ymj s ->
YtO s bsR pl rows n bo arr tx log builder msg fence first child ->
QJ.entry_call s(strlit "recover_authority")[Ytu]body1 ls1 rt1 ->
evaluate(body1,set_locals ls1(dec_clock s))=(Some(panSem.Return rv),z) ->
forall hp r0,Yo s hp ->YaM s hp r0 ->Yj s msg 152=Word(Yv r0) ->YPU s z(Yv r0).
Proof.
intros M Base Room Sp Keys Rs Rstart PL Enr Er hp r0 H Tr S0 c Cc.
pose proof(YN _ _(proj1 M)_ _ Rstart)as Cs.
pose proof(entry_body _ _ _ _ _ _ Cs Enr)as Id;change(body1=YkB)in Id;subst body1.
assert(Rec:YJ Ymj(strlit "recover_authority")[Ytu])by(split;reflexivity).
pose proof(YbQ _ _ _ _ _ _ _ _ _ Rstart Rec Enr)as Re1.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Rs Rec Enr)as Re1st.
destruct PL as(RM & Links & _).
pose proof RM as(h0 & _ & _ & _ & H0 & _ & Lim & _ & _ & _ & _ & _ & Gbs & _).
assert(Eb:bsR=bs).
{ pose proof(proj1(Keys _ _ Rs))as Kb;rewrite Gbs in Kb;injection Kb as E;exact E. }
subst bsR.
pose proof(Ye30 s bs pl rows n bo arr tx log builder msg fence first child RM Links 168(or_introl eq_refl))as Above.
assert(La:Y8(memory s)child 168=Yv r0).
{ rewrite(proj1 Links);unfold Y8;unfold Yj in S0;rewrite S0;reflexivity. }
rewrite La in Above.
pose proof(Yl8 s hp h0 H H0)as E0;subst h0.
destruct(proj1 Tr)as(Bi & Wi & Si & Ri).
destruct(Ycu s hp _ _ _ _ Ri Bi Si(Yv r0)88(or_introl(conj eq_refl eq_refl)))as(H88 & _ & Hh).
destruct Cc as(Lo & Hi).
change(memory z c=memory(set_locals ls1(dec_clock s))c).
assert(Cl:w2n c+8<=w2n hp)by lia.
assert(Cs1:w2n YF<=w2n c)by lia.
assert(Cw:w2n ws+640<=w2n c)by lia.
exact(YdQw start(set_locals ls1(dec_clock s))c ws M Base Re1
(ex_intro _ hp(conj H(conj Cl Lim)))Cs1 Cw
(fun p u R=>proj2(Keys p u(Yn _ _ _ _ _ _ Re1st R)))_ z Er I).
Qed.
End QaGc.

Module QaNV.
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
Import Qao QhG Qba Qqj Qss QtD QhV Qcs QZ Qdv Qbc QaL Qg0.
Import QBK QMN QAc QjH QiO Qah ProtectedGlobal QeM Qam.
Import Qaq7 QaMj Qamc Qayy Qm7 QVI Qav Qei QanT Qfo QaV.
Import QaJP QatX Qat8 Qa0 Qan Qjr QaiG QSP QYx Qa3 QrW Q6t.
Import QT QN QJ Qaf QG QQ Qaa QbB QaU Qch Qax Qbt Qxk QvL Qrv Qat Qad Qae QU Qct QbG Qbk QbJ.
Import QA8 QcG QcI Qdg Qd8.
Import alignment.
Import Qao QtD Qtg QCi Qa0 Qw3 Qee Qff QbY Qan QZ QhG QaL Qg0.
Import QBp Qawk QjH Qjr Qah Qdv.
Import Ql7 QFT QCv QaxO Qaq7 QaDk.
Import QaHZ QaJP.
Import Qxk.
Import words alignment.
Import SourceSemantics Parameters.
Import QV7 Qbg QZ QaE Qac Qaa Qae QND QaV Q6n QpM QhN Qbe Qag Qcv QdH Qns Qd1 Qbv QN5 Qbr Qb1 Qap Qeq QaF QaJ Qak QY QU Qce Qah QJ Qao Qaf Qab QQ Qbw QG QN QT QbU Qc7 QcZ Qam.
Import Q7n QMe Qm9 Qes Qfn QaR QhK QfG Qaq QfU Qy7 Qqv QRT QarL Qc5 Qd7 Qadw Qiu QbM QhJ Qa2 Qad Qbx Qa9 QHM QHN.
Import QsF QazH.
Import Qaz3 Qaeq QaxU.
Import Qbc Qh5 QbC.
Import Base.
Import Qhj QaP.
Import Qab QaiF.
Import Qmb Qbu Qbe Qcv Qat Qwe Qdw QjN Qac Qaj.
Import Qa2 Qfk QaBx Qbs QaB QbL.
Import QFo QYx.
Import Qcq Qbb.
Import Qbn QbI Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qah Qct QeM QeZ QcG Qde QbJ Qbt Qdv QU QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qbk Qfz QbB QbG Qfj Qav Qam Qa0 Qag Qak QQ.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ QG Qa8 Qad Qae Qao QbO.
Import SourceSemantics.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QZ Qbi QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import lemmas.
Import Qau QU Qat Qak Qdo Qc8.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5.
Import QCt Qa9 QbX.

Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Qbf Qbm QaI QbC QaA QY QZ.
Import Qjh QeE Qcd Qim Qcj QbA Qap.
Import panSem.
Import Qzv QcV Qbx Qa4 Qiu QDi QbI QaV Qm7 QVI Qax.
Import QN QT Qae QQ Qag Qac QJ QNi QXX Qmy Qar QlG QaB QgM QY QU QmD.
Import Qim QeE.
Import Qbn.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW Qap.
Import Qagi QbW Qcj QdN Qkl.
Import QanF QEc Qjh.
Import asm.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
Import list.
Import alist.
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
Import QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj QbA Qap QkV Qax Qbt QGT QN Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ.
Import QCQ Qac.
Import QaA QbC Qb5 Qbn.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.

Import QNz QJ7 QHP.
Import QGG QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNh QzN QaG.
Import Qv2 QafN QNA Qaq Qar Qad QdL Qbf Qu7 Qx2 Qqa Qj8 QaD.
Import ffi.
Import QbL QcJ Qdr Qkg QwL Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan Qcw QdQ QcI Qdg Qct QaN Qdf QbY QaM Qat Q0o Qd8 QaC QvB Qn0 QaY QbN QbI QfL Qa8 Qc7 QcG Qam QiK Qq3 Qaod QD6 Qi3 Qaeo.
Import Qiu Qav Qh6 QcD Qand Qjh.
Import Q8f QagW QUd Qaov QdL QeE.
Import QEc QxQ.
Import Qas.
Import Qy2 Qbx QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX Qdc QoG.
Import QhA QeU QjS QbM.
Import Q6U QFv Qem.

Import QWm Qes Q6V QqU.
Import Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Import Qakz Qfv QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah Qaf Qab.
Import QYu QUb.
Import Q8e QxM.
Import Qamr.
Import Qar Qk2 Qa4 QalO Qhy Qbf Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.

Import QuG QaR QaG QaA QAh QYP Qcb QbC.
Import QAH Q2L QbT Qdp.
Import QON QmF.
Import QanI QalF Qcd Qli QnD.
Import Qan2 Qakl.
Import QIq Qix Qjj.
Import Q2C QadR QXX QbW.
Import Qm9 QXp.
Import pan_commonProps.
Import Qb7 QeC Qan.
Import QbX Qas QeU QhA QlC QhW Qeb Qb5 Qmu QjS QeB.
Import Qv9.
Import Qjo QzM QkQ QLj Qaf.
Import QbM QiI QlH.
Import Qck QaD Qge Qab QfY Qie.

Import Qjj.
Import QAh QMW.
Import Qk2.
Import QbC.



Import QmF.
Import QakE Q8q QacD Qes QyA Qd0 QAQ.
Import Q4N QqU Qem QjO Qd2 Qbn QDZ.
Import QdR.
Import Qbx.
Import Qix.
Import Qagx QaoE Qalv Q3N QXd Qajs Qzv QadC QDi Qao Qa3 QLQ Qtl QaV Qa2 QpO QkX Qiz Qbw QbT Qaoe QG ProtectedGlobal Qbt Qam Qh3 Qiu QYV QcD.
Import Qaei QTr.
Import QPS.


Import QN QT QU QaX QaJ Qkr Qa7 QiG.
Import Qqq QIJ Qat QQ QnG Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QJ Qbs Qac.
Import Qg7 QbI Qco QaI QfZ QZ.
Import QRU Qde.
Import QRf QS5.

Import QacZ Qs5.
Import QkA QUT Qaa.
Import Qx1 QPj QO7.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA.
Import QaiO Q2K.

Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew Qah.
Import Qang Qak7 QamV Qr1 QajD.
Import QjG Qav7.
Import Qaxp Qaw2 Qdl Qag.
Import Quo Qc4 QgC Qxe.
Import Qasx QIq Qfn QaiC.
Import QdJ Qaio Qcb.
Import Qaus QaiX QdU.
Import Qf8 Qaz Qbc QjW.
Import QaA Qbb Qcq Qa9 Qaq Qar QaG Qad Qa4 QcV Qbm QaT Qae.
Import QauH QdL Qbf QaR.
Import QbW QaO Qe0.
Import QUd Q62 QOr QpP Qjh Qcd QOx.
Import QaMk Q8g QFo QaHZ.
Open Scope N_scope.

Example witness_names_checked:
forallb(fun key=>call_global_check key(preserves_key key 14)Yu9)dispatch_names=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YlP2 {F}(e t:state 64 F)o:
code e=Yi ->evaluate(Yu9,e)=(o,t) ->
forall key,List.In key dispatch_names ->FLOOKUP(globals t)key=FLOOKUP(globals e)key.
Proof.
intros C Run key I.
pose proof(proj1(forallb_forall _ _)witness_names_checked key I)as Check;cbv beta in Check.
exact(YbD key _(Ybw key 14)Yu9 Check e t o C Run).
Qed.
End QaNV.

Module QaNW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.

Import QiB.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import Qah QcA.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qan Qjr QcS QbY.
Import Qty QfU Qvl QbB QaU Qat.
Import Qpq Qtg QhG.
Import Qxk Q3z Qw3 Qee Qff QaL Qa0 Qj6 Qpp QtS QaV.
Import list.
Import extra.
Import Qaiz QA8 Qi9 Qbt Qam QY QN5 Qbv.
Import panSem panProps.
Import QT QN QJ Qaf Qao QhG Qba Qqj Qax Qch Qss QtD QhV Qcs QG Qaa QQ Qdv Qbt QU Qbc QaL Qg0.
Import Qae QBn QbK QvL Qai QbG Qww Qs1 QfO Qtg.
Import QiN QBt QO2 Qbv QN5 Qi9 QaQ Qaj Qaz0 QfU Qaw QZ Qad Qau.
Import SourceSemantics.
Import Qxf QO2 QN5 Qbv Qah Qcl QY QaV Qqv QacV Qj6 Qab.
Import Qcp QaI8 QcL QfO.
Import QT QN Qaf QG QQ Qaa QbB QaU Qch Qax Qbt QvL Qrv Qat Qad QU Qct QbG Qbk QbJ.
Import QA8 QcG QcI Qdg Qd8.
Import Qayy QaxO QBt QBn QbK Qei QaL Q0y Qxi Qa8 QanT.
Import QaHZ Qaw Qs1 QajP Qww QCb Qao Qae Qxk Qci Qtg.
Import QJ.
Import words alignment.
Import SourceSemantics Parameters.
Import Q7n QuT Qns Qyc QpM QND Qc5 Qce QIZ QNo QsJ Qb1 Qbq Qov Qm9 Qes Qfn QAE QhX QcU Qic QaR QHV Qagy QhK Qas QgA QfG Qfc QdE Qkj QW8 QFx QhJ Qaq5 QeG Qcl QdH QaQ Qft Qbg Qbl Qcx Qa2.
Import QyY Qaeq Qar6 QFs.
Import QDL.
Import Qard QarN QfT QwC Q9P QdZ Qht QCM QQP QaE Qawr Qast QP6 QFo Qqv Qy7 QHM QHN.
Import Qaeh QWB Qawc Qain QavR QavS QatY Qal7 QN5 Qbv QKV Qan1 QarO Qars QKA QsF Qama.
Import QLQ Q3u QSP QrW Qjn Qbr QcZ.
Import QN6 Qagl Q5V.
Import QAV Qbw.
Import QKu.


Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import Qaf QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qdv Qdg QcI ProtectedGlobal Qby Qcg.
Import Qba Qfz QbG Qfj Qa0.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 QbO.
Import Qaj QcS Qef Qbb QdR QaO Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau Qat Qak Qdo Qc8.
Import QcF Qfl QaU Qbk Qez QbB Qe8 QfH QdB QfK Qbi Qab Qam QcN.
Import QgE QfQ Qgy QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qgm Qan.
Import Qg2 Qg4.
Import QaN QgX Qg5.
Import Qhc Qha Qhb QfP.
Import Qhe Qg8 QcM QgN Qdq Qav.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 QbH QeY Qaw Qah.
Import Qhh Qb0 Qey.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej.
Import Qaz Qfd.
Import Qe3 Qb4 QeB Qeb Qfy QaD.
Import QaT Qdk.
Import QFq.
Import QCt.

Import QcP.
Import Qk2.
Import Qbo.
Import QaI QbC.

Import QM5.
Import Qfp Qhy QbT.
Import Qb5 Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qjx QfE Qao Qcu QcA Qdw Qcs Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QLe QEH QfN QfW QabI QiN QfU.

Import Qzv QcV Qbx Qa4 Qiu QDi QbI QaV Qm7 QVI.
Import QN QT Qae QQ Qag Qac QJ QNi QXX Qmy Qar QlG QaB QgM QY QU QmD.
Import Qim QeE.
Import Qbn.
Import Qe0.
Import QbA QnD Qcd QAu Qa9 QaA QaG Qad QZ Q9h.
Import QacW Qjc QV0 QyG Qbf Qaq.
Import QgW Qap.
Import Qagi QbW Qcj QdN Qkl.
Import QanF QEc Qjh.
Import Qh7 QDh Qlb QiB Qax Qf1 Qcm QaS QGj Qbt QbU.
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
Import finite_map alist.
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
Import QeN QhY Qmt Qla Qak QhF Qbe.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj QbA Qap QkV Qax Qbt QGT QN Qa6 Qby.
Import QHK QA6 QD8 QIX QDy QzQ Qav QgW Qsz QrC Qbc QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd Qcr QlZ QZ Qas Qgr.
Import QLV QG5 QLn Qa3 QaC QFG Qdf QIv QIc QIT Qim Qab QGZ.
Import QCQ Qac.
Import QaA QbC Qb5 Qbn.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba Qah QzJ QLc QuG QQ QaB QBY.
Import QLk.
Import QxW QFy QwO Ql2.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.

Import QNz QJ7 QHP.
Import QGG QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK Qag.
Import QNl QkQ QnD Qjo QaL.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QJl QqH.
Import QOQ QBf QCH QBQ QOZ Qi8 QxC QL3.
Import QNh QzN QaG.
Import Qv2 QafN QNA Qaq Qar Qad QdL Qbf Qu7 Qx2 Qqa Qj8 QaD.
Import ffi.
Import QbL QcJ Qdr Qkg QwL Qb7 Qbd Qco Qax Qaik QahG Qafg Q7G QX5 Qan Qcw QdQ QcI Qdg Qct QaN Qdf QbY QaM Qat Q0o Qd8 QaC QvB Qn0 QaY QbN QbI QfL Qa8 Qc7 QcG Qam QiK Qq3 Qaod QD6 Qi3 Qaeo.
Import Qiu Qav Qh6 QcD Qand Qjh.
Import Q8f QagW QUd Qaov QdL QeE.
Import QEc QxQ.
Import Qas.
Import Qy2 Qbx QZ Qb5 Qbn QaT Qa9 Qcq Qbm QaO Qbb QuA QbX Qdc QoG.
Import QhA QeU QjS QbM.
Import Q6U QFv Qem.

Import QWm Qes Q6V QqU.
Import Qd2 Q6f QMW Qfn Qagv QakT QhX.
Import Qanl QanG QanH.
Import Qakz Qfv QiI QdJ QjO Qc4 Qpv QVJ QgC QmA QzI QCf Qah Qaf Qab.
Import QYu QUb.
Import Q8e QxM.
Import Qamr.
Import Qar Qk2 Qa4 QalO Qhy Qbf Qfp Qaq Qad QJ QY Qae QaI Qaa Qac QQ QG QN QT QU QaL.
Import QDl Qoi Qmy QF6 QFN QI7 Qe2 Qdk Qe0 Ql2.
Import QajE.
Import Qajd.

Import QuG QaR QaG QaA QAh QYP Qcb QbC.
Import QAH Q2L QbT Qdp.
Import QON QmF.
Import QanI QalF Qcd Qli QnD.
Import Qan2 Qakl.
Import QIq Qix Qjj.
Import Q2C QadR QXX QbW.
Import Qm9 QXp.
Import pan_commonProps.
Import Qb7 QeC.
Import QbX Qas QeU QhA QlC QhW Qeb Qb5 Qmu QjS QeB.
Import Qv9.
Import Qjo QzM QkQ QLj.
Import QiI QlH.
Import Qck QaD Qge QfY Qie.

Import Qjj.
Import QAh QMW.
Import Qk2.




Import QmF.
Import QakE Q8q QacD QyA Qd0 QAQ.
Import Q4N QqU Qem QjO Qd2 Qbn QDZ.
Import QdR.


Import Qagx QaoE Qalv Q3N QXd Qajs QadC QLQ Qiz Qaoe Qh3 QYV.
Import QTr.
Import QPS.


Import QcP.
Import Qaei Q8f Q2C Qix.
Import Qacp QajK Qkj.
Import Qcj QbA.
Import QV7 QaE QND Q6n QdH Qns Qbv QN5 Qb1 Qeq Qc7 QcZ.
Import Q7n QMe Qm9 Qes QhK QfG QfU Qy7 QRT QarL Qc5 Qd7 Qadw QbM QhJ QHM QHN.
Import QsF QazH.
Import Qaz3 Qaeq QaxU.
Import Qh5 QbC.
Import Qhj.
Import QaM QaiF.
Import Qmb ProtectedGlobal Qbt Qbu Qwe QjN.
Import Qa2 QaBx.
Import QFo.
Import QaX Qkr Qa7 QiG.
Import Qqq QIJ QnG QaC.
Import QNn.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS Qak.
Import Qti.
Import Qg7 QfZ.
Import QRU Qde.
Import QRf QS5.

Import QacZ Qs5.
Import QUT.
Import Qx1 QPj QO7.
Import QzI QXW.
Import Qnd Q2m Q9d.
Import QmA.
Import QaiO Q2K.

Import Qagt Q7m.
Import Qak8 QagK Qak9.
Import Qane QamI Qal8 Qanf.
Import QanC QanU QanV QanW QxM Qew.
Import Qang Qak7 QamV Qr1 QajD.
Import QjG Qav7.
Import Qaxp Qaw2 Qdl.
Import Quo Qc4 QgC Qxe.
Import Qasx QIq Qfn QaiC.
Import QdJ Qaio Qcb.
Import Qaus QaiX QdU.
Import Qf8 Qaz Qbc.
Import QaA Qbb Qcq Qa9 QaG Qbm.
Import QdL Qbf QaR.
Import QbW Qe0.
Import QUd QOr QpP Qjh QOx.
Import QdV QeQ.
Import Qda QfJ Qf4 Qhg QiA Qzl.
Import QfT QcT QaF QpO Qpn Qfu.
Import Qbs QaB Qfw Qtc QkX.
Import Qtl.
Import Qf0 Qir Qcp Qx0 Qdy QaT.
Import Qev.
Import Qd4 QlY QfL Qli.
Import QcF.
Import Q34 Q4Y QGp QbT Qfp.
Import Q4r.
Import Q0c Q5b.
Import Qaat QkA.
Import Qds QcD Qe2 Qc9 QaI.

Import Qhy.
Import QjW QaO Qco.

Import Q62 QauH QKu.
Import QahX Qao0 QSP QaiG Qap1 QrW QbI QamL Q3u QDi Qbe QlZ QX5 Qau.
Import Qaog Qauq Qzv Q6t.
Import QaoD QasU Qiu Qbx Qar Qaq Qh6 Qa4.
Import Qavx Qaty QalT Q5V Qamv Qcv QhN Qac Qbg.
Import Qat7 QpM Qqv QAV Qah Qce Qdk QbV QXc.
Import Qaur QEc Qcd QNi QcV.
Import Q6G QasV QagN QasM Qao1.
Import QaED QaDy QaDP QaDQ QfC.
Import Qamc.
Import Qav Qdw Qfk QbL Qa0 Qbz QaAz.
Import QalC QaZ QauX.
Import Qayo QRv QDa QbB Qch QaU Qx7 QcN.
Import QDu QaBg Qaxq.
Import QaBC QDx.
Import QaCG QaC5 Qla.
Import QaC6 QaDr.
Import QaDq QaCF.
Import QaEE QaEF QaDN QEa QDJ QaD9 Qdq QiM QdF QaC4 QAm Qwt QlG Qom Qj6 QtS.
Import QLN QN QT QJ Qaf Qao Qaa Qae QbU Qab Qtd Qafy Qagq Qa3 Qso Qam Qayt QXa Qazn Qad QZ Qcr QU QY.
Import QCz QDK QgM Qd9 Ql6 Qzo QQ QjK Qap QDo Qah9 Qay4 Qadn QaP QaJ QbO Qhn QdP Qat.
Import QcG Qcw Qdg Qd8 Qct QcI QaS Q93 Qax Qbi QYx.
Import Qjv Qpq QG QcS Qan Qaj Qjr QbY Qlb Qf1.
Import Qd1 Qis Qqw Qag QaV Qbr Qad6 QaCH QaAS QatX Qyg Qbw.
Import Qat8 QaEd QaDw QaDx.

Import QaFh Qwt QaE3 QaDv QaDu QMr QaCm QaEc QaCl QaEC Qavw Qays.
Import QcV QNi QgM Qcd QbI.
Import Qmy QhU QmD Qag Qk2 Qe0.
Import QarM Qbm Qa9 QaI Qaqq Qpp QtS.
Import QcA QiB QaN Qdw Qbi Qf9 Qis.
Import QqG Qcu QbO QfC Qf1 QaS.
Import QbR Qba Qby QcG.
Import QahX QKu QaAT Qzv QDi QagN QJn Qf8 QaD QeH Qau Qaj Qaz Qb4 Qa6 Qas.
Import QaEe.
Import Qw0 QiM Qdo Qez QaB.
Import QaK.
Import QkY QpN QG0 QD7 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV QbP.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qfb Qak QaF.
Import QaJ Qa7.
Import QiG.
Import QoZ.

Import Qhz.
Import QhP Qaw QhD QhI QaP Qf2.
Import Qu8 QvO.
Import Q2C QUd Qap Qacp QajK Qkj.
Import Qaei Qjh.
Import QakV.
Import Qnf Q93 Qcw Qd9 QdP.
Import QLQ QaM Qtr Qavy Qqw.
Import Qagk QaC QaY Qiu QTF Qol Qro Qab Qac QaiF QbT.
Import Qaxu QEY QaAm.
Import Qc5 QlG.
Import QaCI QaBm Qay6 QEc QTr QPS.
Import QaG QaA Qaq QaR Qar QaT QaO QY Qa4 Qb5 Qbn QbC.
Import Qat9 QcM QcF Qc8 Qdq Qs2 QXd Qbf.
Import QaiH Q62 QarP Qad6 Q6G QQN Qbx Qcr QOx Qcj QbA Qix.
Import QBK QMN QAc ProtectedGlobal QeM Qam.
Import QaMj Qamc Qm7 QVI Qav Qei QanT Qfo QaV.
Import QatX Qat8 QcI Qdg QaiG QSP QYx Qa3 QrW Q6t.
Import QT QN QJ Qaf QG QQ Qaa QbB QaU Qch Qax Qbt QvL Qrv Qat Qad Qae QU Qct QbG QbJ.
Import Qao QtD Qtg QCi Qa0 Qw3 Qee Qff QbY Qan QZ QhG QaL Qg0.
Import QBp Qawk QjH Qjr Qah Qdv.
Import Ql7 QFT QCv QaxO Qaq7 QaDk.


Import Q8g QFo.
Import Qwb QvF Qpr QpX QpR Qfa Qbk Qmv.
Import QiO QhV.
Import Qjk QaGc QPq.
Import QaMk QaNV Qayy QaHZ QaJP Qxk Qcs.
Import QaI9 QaLi QfO Qs1.
Open Scope N_scope.

 



Import QaJP Qxk QaHZ.
 
Lemma YfjG {F}(start en:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yu9 en ->
forall v,reached(Yh guestFn_ws_get_account_optional)en YI0 v ->
YbY v Yc3 Yc2 YF.
Proof.
intros M B Re v P;exact(proj2(YcH2 start v Qxk.YI0 M B eq_refl(Yn _ _ _ _ _ _ Re P))).
Qed.
End QaNW.

Module QaTb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QvL Qiq Qbe Qayy QaQ8 QaYJ QaSw QT Qah Qax Qa21 QQH QxC Qan QcI Qdg Qs1 Qij Qjk Qss QQ Qab Qai QcL Qf9 Qh7 Qaf QfO Qao QJ QaW Qag QNg Qaa QN Qa3 QG QJW Qaw Qae QaNq QaNW QBn.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters.

Import SourceSemantics.

Local Definition leaf_site:=YZD(strlit "ws_account_leaf").
Local Example leaf_excluded:
forallb(YaE leaf_site YlE)(functions guestAst)=true /\
forallb(YaE leaf_site Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Example nibble_same:
forallb(Qah.entry_ok YNf YaOj)(functions guestAst)=true /\
Qah.keeps_key YNf YaOj Yu9=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YlRE input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys Yu9 s ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yy ->
Yll sp(globals s) ->lower<=clock t ->
evaluate(Yu9,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base BsBound Ptr Time Run a High Cap.
pose proof(Yn _ _ _ _ _ _ Sys Path)as Root.
pose proof(YN _ _(proj1 M)_ _ Root)as C.
assert(Arena:Y7 s).
{ pose proof(evaluate_clock _ _ _ _ Run)as Clock.
refine(YkX leaf_site start s Yu9 lower(proj1 leaf_excluded)(proj2 leaf_excluded)
eq_refl eq_refl _ _ _ M B U P eq_refl Root ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct(Arena)as(hp & fp & top & (H & _) & _ & L & _).
destruct(Yac9 input ctxt s0 k sys Yu9 s D Sys Path)as(bs & nib & G & N & Below).
assert(Nib:forall p u,reached Yu9 s p u ->FLOOKUP(globals u)YNf=Some(ValWord nib)).
{ intros p u A;rewrite(proj2(Yam _ _(proj1 nibble_same)_ _ _ _ C(proj2 nibble_same)A));exact N. }
assert(Fl:YjF(Ykk 0)s)by(exists hp;split;[exact H|split;[lia|exact L]]).
assert(Sponge:w2n YF<=scratchStart)by(apply N.leb_le;vm_compute;reflexivity).
assert(Top:w2n Yy<=w2n a)by exact High.
assert(Fit:w2n bs<=w2n Yy).
{ destruct(YF9 input ctxt s0 k sys D Sys)as(b0 & Bg & All).
destruct(All _ _ Path)as(G' & _);rewrite G in G';injection G' as <-.
rewrite Base in Bg;injection Bg as <-;exact BsBound. }
refine(YfjC s t a nib _ 0 C ltac:(lia)ltac:(lia)Top Nib Fl
(YfjG start s M B Root)_ Run Logic.I).
refine(witness_decoder_high start s a sp M B(YZB input ctxt s0 k D)Root Ptr Cap High _).
intros u At.
pose proof(YwH _ _ _ _ At)as Ex;rewrite Run in Ex;cbn[snd]in Ex.
refine(YkX YGl start u Yvd lower decoder_call_writers decoder_call_setup
eq_refl eq_refl _ _ _ M B U P eq_refl(Yn _ _ _ _ _ _ Root At)ltac:(lia)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.

Theorem Ylnm input ctxt s0 k sys s t sp lower v base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ws_storage_root_of)s ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yy ->
Yll sp(globals s) ->lower<=clock t ->
evaluate(Yh guestFn_ws_storage_root_of,s)=(Some(panSem.Return v),t) ->
forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory t a=memory s a.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run a High Cap.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys Path))as C.
cbn[Yh guestFn_ws_storage_root_of body]in Run.
destruct(YvS _ s s t _ _ _ _ _ v(lr0 _ _)Run)
as(b & ls & rt & val & z & last & En & Body & L & Post & ->).
assert(Fn:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(Yu9,One)))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Fn)as ->.
assert(Visit:reached main sys Yu9(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact Path|exact(bound_run _ _ _ _ _ _ _ _ _ En)]. }
assert(T:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Post)as E;change(clock last<=clock z)in E;exact(N.le_trans _ _ _ Time E). }
lazymatch type of Post with evaluate(?q,?y)=_ =>
pose proof(Yf6 _(YbP 8)q ltac:(vm_compute;reflexivity)
y last _(YcV _ _ _ _ C L)Post)as Data;
change(memory last a=memory s a);rewrite(f_equal fst Data:memory last=memory y)
end.
exact(YlRE input ctxt s0 k sys _ z sp lower val base D M B Sys Visit U P Base Limit Ptr T Body a High Cap).
Qed.

Definition Ydbl {F}(x:state 64 F)sp lower floor:=
forall site y args b ls rt z v,
lreach YIa x site y ->YJ site(strlit "ws_storage_trie")args ->
QJ.entry_call y(strlit "ws_storage_trie")args b ls rt ->
Yll sp(globals y) ->lower<=clock z ->
evaluate(b,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->
Yuy y z floor.

Theorem YaE2 input ctxt s0 k sys x t sp lower v base floor:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start main sys ->reached main sys YIa x ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord base) ->w2n base<=w2n Yy ->
Yll sp(globals x) ->lower<=clock t ->
evaluate(YIa,x)=(Some(panSem.Return v),t) ->
scratchStart<=floor ->w2n sp<=floor ->
Ydbl x sp lower floor ->Yfkk x floor.
Proof.
intros D start main M B Sys Path U P Base Limit Ptr Time Run High Bound Trie site y f args b ls rt z val At Here Cases En Body.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Path))as Mx.
pose proof(YcbP x y YIa sp site Mx Ptr(proj1(proj2 storage_cursor_checks))At)as K.
pose proof(reached_child _ _ _ _ _ _(Yac _ _ _ _ At)(Qh7.call_child _ _ _ _ _ _ _ Here En))as Call.
pose proof(YaN _ _ _ _ Call)as T;rewrite Run,Body in T;cbn[snd]in T.
destruct Cases as[->| ->];[|exact(Trie site y args b ls rt z val At Here En K(N.le_trans _ _ _ Time T)Body)].
assert(Fn:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(YcV _ _ _ _(proj1 Mx)At)En Fn)as ->.
intros a A;exact(Ylnm input ctxt s0 k sys _ z sp lower val base D M B Sys
(Yn _ _ _ _ _ _ Path Call)U P Base Limit K(N.le_trans _ _ _ Time T)Body a
(N.le_trans _ _ _ High A)(N.le_trans _ _ _ Bound A)).
Qed.
End QaTb.

Module QaKE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qiq QaYJ QcsG QT Qax Qij QQ Qab Qai QcL Qf9 Qh7 QJ Qaa QN Qa3 QG Qanc QbaX Qad Qaw QcX QNg QaTb.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import Ast.
Import Parameters SourceSemantics.
Import panProps.

Definition Ylet {F}(h:state 64 F)(rec:word 64)lower:=
forall x z v sp,reached(Yh guestFn_op_sload)h YIa x ->
Yll sp(globals x) ->w2n sp<=w2n rec ->
evaluate(YIa,x)=(Some(panSem.Return v),z) ->lower<=clock z ->
Ydbl x sp lower(w2n rec).

Example trie_entry_excluded:
forallb(YaE Yafi YlE)(functions guestAst)=true /\
forallb(YaE Yafi Yjl)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.

Definition YbVd {F}(h:state 64 F)lower:=
forall en z v,reached(Yh guestFn_op_sload)h Yvb en ->
evaluate(Yvb,en)=(Some(panSem.Return v),z) ->lower<=clock z ->
exists hp ws item,Yo en hp /\sourceBase<=w2n ws /\YbR en hp ws item.

Theorem YaEi {F}(start h:state 64 F)rec lower:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_op_sload)h ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
YbVd h lower ->Ylet h rec lower.
Proof.
intros M Base H U P Cache x t r sp At Ptr Bound Run Time site y args b ls rt z v L Here En K T Body.
pose proof(Yn _ _ _ _ _ _ At(Yac _ _ _ _ L))as Site.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ H Site))as My.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 My)En cache_decl)as ->.
pose proof(reached_child _ _ _ _ _ _ Site(Qh7.call_child _ _ _ _ _ _ _ Here En))as Call.
set(e:=set_locals ls(dec_clock y))in *.
pose proof(Yn _ _ _ _ _ _ H Call)as Path.
destruct(Cache e z v Call Body T)as(hp & ws & item & Heap & Low & Ready).
assert(A:Y7 e).
{ refine(YkX Yafi start e Yvb lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)
eq_refl eq_refl _ _ _ M Base U P _ Path _).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ T(evaluate_clock _ _ _ _ Body)). }
destruct A as(h0 & fp & sp0 & Pt & O).
assert(E:Yo e h0)by exact(proj1 Pt).
unfold Yo in E,Heap;rewrite Heap in E;injection E as <-.
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp))in K.
rewrite(proj2(proj2 Pt))in K;injection K as ->.
intros a High;exact(Yfbo e z hp fp sp ws item v(path_mapped _ _ _ _ M Path)
Pt O Low Ready Body a(N.le_trans _ _ _ Bound High)).
Qed.
End QaKE.

Module Qbzu.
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
Import Parameters SourceSemantics.

Import Parameters.
Import panSem.
Import alist.
Import panProps.
Import list.
Import SourceSemantics.
Import Base.
Import words alignment.
Import HostMemory.
Import finite_map alist.
Import SourceSemantics Parameters.
Import QT QN QJ Qaf QG QQ Qaa QbB QaU Qch Qax Qbt.
Import Qxk QvL Qrv Qat Qad Qae QU Qct QbG Qbk QbJ.
Import QA8 Qcp QcG QyS QcI Qdg Qd8 QeS QmZ QaX QhP QbL.
Import QdK QbP Qhp QaC Qll Qio Qjs Qmf Qil QmH QhB.
Import QmY Qlp Qkn QkC QeI Qay Qb3 Qh2 Qav QeK QdQ.
Import Qhj Ql6 QaP QbN Qkk QnR Qmg QaJ Qfx Qdz Qm0 Qak.
Import QaF Qap Qbc QoA Qo1 QfI QaY Qa0 Qd3 QcJ Qnm.
Import Qlt Qag Qjl Qa7 QZ Qfe Qoo Qog Qna QoO QoN.
Import QpC QoP QoV Qoe QoR QiQ Qpm Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw Qp9.
Import QnY Qp6 Qqm Qqn Qqy Qpt Qm2 Qbi Qan Qjr QbY.
Import Qjv Ql9 QcS Qaj Qau QbO QkR Qk0 QiB Qao QaN QcA.
Import Qcu QfE Qf9 QbU Qbw Qah Qpw Qn3 Qp3 QvB QMi QiE.
Import QfC QzE Qq3 Qpq Qty QfU Qvl Qtg QhG Q3z Qw3 Qee.
Import Qff QaL Qj6 Qpp QtS QaV Qaiz Qi9 Qam QY QN5 Qbv.
Import Qba Qqj Qss QtD QhV Qcs Qdv Qg0 QBn QbK QBt Qai.
Import Qww Qs1 QfO QiN QO2 QaQ Qaz0 Qxf.
Import Qcl Qqv QacV Qab QcL QdV QbI QaO Qco QeQ Qac QaI.
Import Qaq Qe2 Qda QfJ Qf4 QfL Qhg Qc9 QiA Qzl Qdk Qds.
Import QcD QfT QcT QpO Qpn QkX Qfu Qbs QaB Qfw Qtc.
Import QlY QbT Qtl Qf0 QaZ Qir Qx0 Qdy QaT QhN Qcv.
Import Qbe Qev Qd1 Qjb QiM QauB QqC Qbb QbD QaD2 QaIf.
Import Qy7 Qby Qavj QTv Qez Qt4 Qlj QN9 Qcn QcX Qmd.
Import Qcm QaS Qfl Qdj QaAf QAY QakR Qbn Q9b QaA QaW QfV.
Import Qfh QgL Qgu QeM QeZ Qde Qcg Qfz Qfj QbH Qc0 Qfa.
Import QfA Qdb QeA Qbz Qa8 Qef QdR QdD Qd4 Qdo Qc8.
Import QcF Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 QbR Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qaz Qfd Qe3.
Import Qa9 Qar Qb4 QeB Qeb Qfy QaD Qbx QcV Qa4 Qfp Qhy.
Import Qb5 Qfv Qbm QbX QfS Qcq Qii Qjx Qdw QfN QfW Qjk.
Import QgJ QcP Qbf QaG Q9o QeE Qcd Qjc QaDK QaKz Qamo QasJ.
Import QXN Qip QaC2 Qsz QaNj QaRL QaO5 QaQs QaMP Qanc QaRM.
Import QanT Qei QdF Qh3 Qmy QhQ Qlf QgV Qc7 Qbd.
Import Qbl QkH Qg7 QlQ QlR Qlh Qi5 QhT QlS QhU.
Import Qlx QlU QjT Qls QlW QlX Qlw Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6.
Import QXM QXj Qli QI7 Q3S QkA.
Import QaQY QkP Qlm QhD QaQl QaRJ Qgt QaRA.
Import Qaym QLU QwO QbM QjS Qe0 Qk2 QaOB QaJK Qc2 QfZ Qpi.
Import Q5e QcE Qf2 Q3T QmM QrJ Q94 Qkr Qqq QfB Q23 Qe4.
Import Q3n Qdr QapV Qazj QM0 QaHT Qew Q21 QaDm Qvd QaQ1.
Import QzP QaJI QDf QaJJ QaII QaNS QKs Qs5 QKy QaHV QaCc Qoi.
Import QV0 Qlb QpR QxU QBB QCl QBU QlA Qg1 QRB Qiz QaH.
Import QiG QIJ QnG QNn QSp QSB QwR QQq QrA QDS Qti QO7.
Import QRU QRf QPj QS5 Qr1 QSS QiZ QJW Q51 QsL.
Import Qauh Q75 Q1f QauV Q8D QawX QaaY QalL QaD0 Q48 Q0L Quu.
Import QpH QaDd Qfb QaKt QfX QA2 QaPK Qfo QagD QLZ QtH Qag8.
Import Q0O Qaad QUh QafY Qgn QFe Qo2 Q66 Qapl QmG QabT.
Import QWF Qaqh Q34 Q4Y QGp Q4r QjW Q0c Q5b Qaat.
Import QbW Qcb Qi4 QuL Qme Qfi Qb6 QmE Qdl Qik Qk9 Qgk.
Import QkN Qid QlN QsR QuM QnO QwW QMs QHY QsO QPv.
Import QOV QPI QPJ QxJ QJ0 Qr4 QNv QPp Qvx QP0 Qra QPK.
Import QQz QkQ QHy QQo Qgr QNQ QHa QIC QQW QQF QQp.
Import QQb QwH QAb Qjo QFL QTo QTp QAu QQ7 QTG QT1 QTT.
Import QnD QBo QUQ QTH QUH QabY QOY QVn QYV QR4.
Import Qafc Qaft QaeI QoG Qn4 Qex QMS Qr7.
Import QNk QOP QFl Qa5 QsH QNH Qasd Qapk Qagc Qavq QLr.
Import QavH QatH Qav3 Qawh Qazh QawE QayI.
Import Qav1 QazC QbA QazY Qavi QatI Qaz1 Q80 QazX QaBU QaCB.
Import QayK QWX QaAL QayJ QaAx QaDj QaK6 Q8k Q3Z QaPM QaPN QaPO.
Import QVm Qal3 QaCe QaEv Qaja QaPP QaIe QaO2 QaRK QaQm QgF QjZ.
Import Qjm Qas7 Qiq QQh Ql7 QA4 QFT QagF Qaw1 Qqh Qazk QajU.
Import QaUv QaWN QaQ3 QaMS QaMJ QyO Qs8 QnT Qoj QJM QJD.
Import Qou QvJ QKk QKa Q7Q Qcz QaKc QaKw Qbg Q6N QatJ QtX.
Import QaAi QbaX QaU5 QbaI Qcr2 QSN Qb2C.
Import QPi QakP QTJ QTU QT4 QUC Qals QlE QrC Q4D QF6 QXu.
Import Qmx QakA Qala QaiQ Qo0 QBA QakQ QajT QYj.
Import Qim QgM QXE QakB QNM Q6e QLC Q7t.
Import QajA Q2i QagC Q2w Q0N Qak1 QxH Qdx Qah6 QZa Q1D.
Import Q1g Q27 Q2V Q4p Q4q Q5B QJ1 Q1h QYM QYB.
Import Qaas Qai8 Qah5 Q4T Qalq Qal5 QamO QwX Q54 Qami QamP.
Import QamE Qanx Qal4 QamT Qanz Qaih QanA Q6L Q8Y.
Import Qany QanB Qahm QabX QalM Qamk Qaml QahP Qaii.
Import Qam8 Qam9 QalN Qabc QvE QDq.
Import QMh QX4 Q2H QamU Qaoc Qani Qaec QGK QKv Qad1.
Import QOt QanX Qal6 Qanh Q7F QamJ QaaM Qnd Qud.
Import Qq8 Q7T QnP Q5m Qapy QaqI QzT QarI QUT Qao6 QOX.
Import QNq Qmo QarK Qasg QXW QxM QcQ QadL QpL.
Import QqR Ql8 QZx QZJ Qe7 QBH QbF Qft Qkp QnN QnS Qac1.
Import QiW QhO Qalt QdS Qakc Qagu QanY Qaqr QaE0 QamW QaLf.
Import QaPR QaO9 QaOC QpJ QaPS Qafv QaYI QaPT.
Import QaC3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YhSK:=Eval vm_compute in grow_preparation 18
(List.map strlit["ws_storage_root_of";"memeq";"htab_get";"decode_witness_to_mpt";"htab_set";"heap_mark";"alloc";
"keccak256";"trie_lookup";"heap_release";"rlp_decode_fully";"u256_from_be"]).
Definition YaTB f:=existsb(fun k=>bool_decide(f=k))YhSK.
Example cache_free_checked:
forallb(YaE Yafi YaTB)(functions guestAst)=true /\Yafi Yvb=true.
Proof. vm_compute;split;reflexivity. Qed.

 
Lemma YaCA {F}p(s u:state 64 F):
code s=Yi ->excludes_site Yafi YaTB p=true ->reached p s Yvb u ->False.
Proof.
intros C X R;pose proof(YaT Yafi YaTB(proj1 cache_free_checked)p s Yvb u C X R)as Bad.
rewrite(proj2 cache_free_checked)in Bad;discriminate Bad.
Qed.

Lemma Ye8J {F}(s t:state 64 F)g e:evaluate(If g(panLang.Return e)Skip,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body]in E;destruct(eval s e)in E;[destruct(_<=?_)in E|];discriminate E|rewrite(evaluate_eqn Skip)in E;now injection E].
Qed.

Local Lemma entries_return_clock {F} root(s:state 64 F)p u:
reached root s p u ->clock(snd(evaluate(root,s)))<=clock(snd(evaluate(p,u))).
Proof. intro Path;induction Path;[reflexivity|eapply N.le_trans;[exact IHPath|eapply YDd;eassumption]]. Qed.

Local Lemma storage_get_binding:Yck=
DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))).
Proof. reflexivity. Qed.

 
Theorem YdaX input ctxt s0 k sys before cache h lower ws item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yck before ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yba start ws ->
Yo before h ->w2n h<=w2n Yy ->YbR before h ws item ->
lower<=clock(snd(evaluate(Yck,before))) ->
reached Yck before Yvb cache ->
exists h',Yo cache h' /\YbR cache h' ws item.
Proof.
intros D start Sys Pre U P Work H Hi WC Time Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Pre))as Mb.
pose proof(proj1 Mb)as Cb.
rewrite storage_get_binding in Path,Time.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
pose proof Edge as Edge0;inversion Edge;subst.
2:{ exfalso;destruct(Ya5 _ _ _ _ Tail)as[(Bad & _)|(q & e & No & _)];[discriminate Bad|inversion No]. }
match goal with Enter:QJ.entry_call before _ _ _ _ _|-_=>pose proof Enter as(vs & _ & Lookup & _)end.
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some
([(strlit "addr",One);(strlit "key",One)],(Yxk,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Cb,Decl in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- _ _|discriminate Lookup].
pose proof(reached_child _ _ _ _ _ _(reached_root _ _)Edge0)as R1.
lazymatch type of Tail with reached _ ?en _ _=>set(en1:=en)in * end.
assert(C1:code en1=Yi)by exact Cb.
unfold Yxk in Tail,R1;cbn[Yh guestFn_ws_get_storage body]in Tail,R1.
 
destruct(Ya5 _ _ _ _ Tail)as[(Bad & _)|(p1 & u1 & E1 & T1)];[discriminate Bad|].
pose proof E1 as E1c;inversion E1;subst.
all:try solve[exfalso;refine(YaCA _ _ _ _ _ T1);
first[exact C1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:YaTB f=true)by(vm_compute;reflexivity);
exact(Yeh _ _(proj1 cache_free_checked)_ _ _ _ _ _ C1 Enter A)end]].
match goal with
| Enter:QJ.entry_call en1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter1;rename Run into RootRun;set(e0:=x)in *;set(z0:=y)in *
end.
pose proof Enter1 as(vs1 & _ & Look1 & _).
assert(RootDecl:FLOOKUP Yi(strlit "ws_storage_root_of")=Some([(strlit "addr",One)],(Yh guestFn_ws_storage_root_of,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look1;rewrite C1,RootDecl in Look1;destruct(_ && _)%bool in Look1;[injection Look1 as Eb _ _|discriminate Look1].
rewrite <-Eb in RootRun;change(evaluate(Yh guestFn_ws_storage_root_of,e0)=(Some(panSem.Return val),z0))in RootRun.
assert(R2:reached(DecCall(strlit "r")(Comb[One;One;One;One])(strlit "ws_get_storage")[Var Local(strlit "addr");Var Local(strlit "key")](panLang.Return(Var Local(strlit "r"))))
before(Yh guestFn_ws_storage_root_of)e0).
{ rewrite <-Eb in Enter1;refine(Yn _ _ _ _ _ _ R1(reached_child _ _ _ _ _ _(reached_root _ _)_));eapply bound_run;exact Enter1. }
assert(Clock:lower<=clock z0).
{ pose proof(entries_return_clock _ _ _ _ R2)as Cl;rewrite RootRun in Cl;cbn[snd]in Cl;lia. }
rewrite <-storage_get_binding in R2.
destruct(Ye1J input ctxt s0 k sys e0 z0 lower h h ws item _ D Sys(Yn _ _ _ _ _ _ Pre R2)U P
H(conj(N.le_refl _)Hi)Work(Yv3 before e0 h ws item eq_refl WC)RootRun Clock)as(stop & Hz & Bz & Wz & _).
lazymatch type of T1 with reached _ ?x _ _=>set(u1:=x)in * end.
assert(Me0:mapped e0)by exact(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Pre R2))).
assert(Cu1:code u1=Yi)by exact(proj1(YP _ _ _ _ RootRun Me0)).
 
destruct(Ya5 _ _ _ _ T1)as[(Bad & _)|(p2 & v2 & E2 & T2)];[discriminate Bad|].
inversion E2;subst.
all:try solve[exfalso;refine(YaCA _ _ _ _ _ T2);
first[exact Cu1|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:YaTB f=true)by(vm_compute;reflexivity);
exact(Yeh _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu1 Enter A)end]].
match goal with
| Enter:QJ.entry_call u1 _ _ ?b _ _,Run:evaluate(?b,?x)=(Some(panSem.Return _),?y)|-_=>
rename Enter into Enter2;rename Run into EqRun;set(e1:=x)in *;set(z2:=y)in *
end.
pose proof Enter2 as(vs2 & _ & Look2 & _).
assert(EqDecl:exists ps sh,FLOOKUP Yi(strlit "memeq")=Some(ps,(Yh guestFn_memeq,sh)))by(eexists;eexists;vm_compute;reflexivity).
destruct EqDecl as(ps & sh & EqD).
unfold lookup_code in Look2;rewrite Cu1,EqD in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as Eb2 _ _|discriminate Look2].
rewrite <-Eb2 in EqRun.
assert(EqFr:Yl z2=Yl e1)by exact(YZc e1 z2 _ Cu1 EqRun).
lazymatch type of T2 with reached _ ?x _ _=>set(u2:=x)in * end.
assert(Cu2:code u2=Yi).
{ change(code(Yl u2)=Yi);change(code(Yl z2)=Yi);rewrite EqFr;exact Cu1. }
 
destruct(Ya5 _ _ _ _ T2)as[(Bad & _)|(p3 & v3 & E3 & T3)];[discriminate Bad|].
inversion E3;subst.
all:try solve[exfalso;refine(YaCA _ _ _ _ _ T3);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)]].
match goal with Skip:evaluate(If _ _ _,u2)=(None,?w)|-_=>pose proof(Ye8J _ _ _ _ Skip)as Same;subst w end.
 
destruct(Ya5 _ _ _ _ T3)as[(Bad & _)|(p4 & v4 & E4 & T4)];[discriminate Bad|].
inversion E4;subst.
all:try solve[exfalso;refine(YaCA _ _ _ _ _ T4);
first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)|match goal with Enter:QJ.entry_call _ ?f _ _ _ _|-_=>
let A:=fresh in assert(A:YaTB f=true)by(vm_compute;reflexivity);
exact(Yeh _ _(proj1 cache_free_checked)_ _ _ _ _ _ Cu2 Enter A)end]].
match goal with Enter:QJ.entry_call u2 _ _ ?b _ _|-_=>rename Enter into Enter4 end.
pose proof Enter4 as(vs4 & _ & Look4 & _).
unfold lookup_code in Look4;rewrite Cu2,cache_decl in Look4;destruct(_ && _)%bool in Look4;[injection Look4 as <- _ _|discriminate Look4].
assert(Fr:forall x,Yl x=Yl u2 ->Yl x=Yl z0).
{ intros x Ex;rewrite Ex;change(Yl z2=Yl z0);rewrite EqFr;reflexivity. }
destruct(Ya5 _ _ _ _ T4)as[(_ & <-)|(p5 & v5 & E5 & T5)].
- lazymatch goal with|-exists _,Yo ?c _ /\_=>
assert(F0:Yl c=Yl z0)by(apply Fr;reflexivity);
exists stop;split;[change(Yo(Yl c)stop);rewrite F0;exact Hz|exact(Yv3 z0 c stop ws item F0 Wz)]end.
- exfalso;unfold Yvb in E5;cbn[Yh guestFn_ws_storage_trie body]in E5.
inversion E5;subst;refine(YaCA _ _ _ _ _ T5);first[exact Cu2|(match goal with R:evaluate(_,?e)=(_,?z)|-code _=Yi=>change(code z=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ R))))))));exact Cu2 end)|(lazymatch goal with|-excludes_site _ _ _=true=>vm_compute;reflexivity end)].
Qed.

 
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
End Qbzu.

Module QcsQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qao Qam Qax QXN Qanc QbaX.

Definition Yefk(p:prog 64):=
Yafi p ||
match p with
| panLang.Call _ f _ | DecCall _ _ f _ _ =>
bool_decide(f=strlit "ws_get_storage") && negb(bool_decide(p=Yck))
| _=>false end.
Definition YdJZ f:=negb(bool_decide(f=strlit "ws_storage_trie")).
Definition Ycgp:=excludes_site Yefk YdJZ.
Definition Yehs(d:funname*(list(varname*shape)*(prog 64*shape))):=
bool_decide(fst d=strlit "ws_get_storage")||YaE Yefk YdJZ d.
Example checked_reader_table:forallb Yehs(functions guestAst)=true.
Proof. vm_compute;match goal with |-context[?d(?a = ?b)]=>destruct(d(a=b));[reflexivity|congruence]end. Qed.

Lemma Yh0f fs f ps b sh:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->forallb Yehs fs=true ->
f<>strlit "ws_get_storage" ->YdJZ f=true ->Ycgp b=true.
Proof.
intros L T N A;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold Yehs,YaE in T;cbn[fst snd]in T;rewrite A in T;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.

Lemma YgNO {F} p(s:state 64 F)f args b ls rt:
code s=Yi ->QJ.entry_call s f args b ls rt ->YJ p f args ->
negb(Yefk p)=true ->YdJZ f=true ->Ycgp b=true \/p=Yck.
Proof.
intros C(vs & _ & L & _)Here Good A.
destruct(decide(f=strlit "ws_get_storage"))as[->|N].
- right;apply Bool.negb_true_iff in Good;apply Bool.orb_false_iff in Good as[_ Test].
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];
change(bool_decide(strlit "ws_get_storage"=strlit "ws_get_storage"))with true in Test;
rewrite Bool.andb_true_l in Test;apply Bool.negb_false_iff in Test;now apply bool_decide_spec in Test.
- left;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
exact(Yh0f _ _ _ _ _ D checked_reader_table N A).
Qed.

Lemma YlC1 {F} p(s:state 64 F)q u:code s=Yi ->
child_run p s q u ->Ycgp p=true ->Ycgp q=true \/p=Yck.
Proof.
intros C Step;destruct Step;unfold Ycgp;cbn[excludes_site];intros Q;
try solve[left;exact Q];apply andb_true_iff in Q as[Good Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;left. clear Good;destruct(negb _);tauto.
- apply(YgNO(panLang.Call kind f args)_ _ _ _ _ _ C H(conj eq_refl eq_refl)Good).
destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply(YgNO(DecCall key sh f args q)_ _ _ _ _ _ C H(conj eq_refl eq_refl)Good);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.

Theorem Ye8N {F}(h en:state 64 F):
code h=Yi ->reached(Yh guestFn_op_sload)h Yvb en ->
exists before,reached(Yh guestFn_op_sload)h Yck before /\
reached Yck before Yvb en.
Proof.
intros C R;assert(All:forall p u,reached(Yh guestFn_op_sload)h p u ->
Ycgp p=true \/exists before,reached(Yh guestFn_op_sload)h Yck before /\
reached Yck before p u).
{ intros p u Site;induction Site;[left;vm_compute;reflexivity|].
destruct IHSite as[Safe|(v & At & Within)].
- destruct(YlC1 _ _ _ _(YN _ _ C _ _ Site)H Safe)as[S| ->];[left;exact S|].
right;eexists;split;[exact Site|eapply reached_child;[apply reached_root|exact H]].
- right;exists v;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R)as[Bad|Ok];[discriminate Bad|exact Ok].
Qed.

Import SourceSemantics Parameters.
Import QaKE Qbzu Qcn QQ QG Qai Qab Qad Qae QcX Qan QaW Qaa.

Definition YdXU {F}(start h:state 64 F):=
forall before,reached(Yh guestFn_op_sload)h Yck before ->
exists hp ws item,Yo before hp /\w2n hp<=w2n Yy /\
Yba start ws /\YbR before hp ws item.

Theorem YldS input ctxt s0 k sys h lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->
reached main sys(Yh guestFn_op_sload)h ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
YdXU start h -> YbVd h lower.
Proof.
intros D start main M Sys At Time U P Before en z v Cache Run End.
destruct(Ye8N h en(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys At))Cache)
as(x & Mark & Tail).
destruct(Before x Mark)as(hp & ws & item & Heap & Limit & Work & Ready).
pose proof(Yn _ _ _ _ _ _ At Mark)as Site.
destruct(YdaX input ctxt s0 k sys x en hp lower ws item D Sys Site U P Work Heap Limit Ready
(N.le_trans _ _ _ Time(YaN _ _ _ _ Site))Tail)as(next & H & R).
exists next,ws,item;split;[exact H|split;[|exact R]].
exact(N.le_trans sourceBase(w2n YF)_ ltac:(vm_compute;discriminate)(proj1 Work)).
Qed.
End QcsQ.

Module QaRQ.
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
Import QbV Qao QN QT QJ Qaf Qax Q42 Qjb Qa3 QaE.
Import QPx Q7K Q0R Qaa.
Import QxC Qafy QXN QahW Qcr Qij QcH QcsQ QYI Qcn Qby Qaz Qa6 QQ QcX.

Definition world_mark:=YZD(strlit "ws_get_storage").
Definition read_helpers:=Eval vm_compute in grow_preparation 20(source_callees Yfg).
Definition read_member:=Ydv read_helpers.
Definition YjWL:=Eval vm_compute in grow_preparation 20
(List.filter(fun f=>negb(bool_decide(f=strlit "get_storage")))(callees(Yh guestFn_op_sload))).
Definition Ygwi:=Ydv YjWL.
Example storage_scope_checks:
forallb(YaE world_mark read_member)(functions guestAst)=true /\
forallb(YaE(fun _=>false)read_member)(functions guestAst)=true /\
excludes_site(fun _=>false)read_member Yfg=true /\
forallb(YaE world_mark Ygwi)(functions guestAst)=true /\
forallb(fun f=>bool_decide(f=strlit "get_storage")||Ygwi f)(callees(Yh guestFn_op_sload))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem Yles {F}(h y:state 64 F):
code h=Yi ->reached(Yh guestFn_op_sload)h Yck y ->
exists site x args ls rt,lreach(Yh guestFn_op_sload)h site x /\
YJ site(strlit "get_storage")args /\
QJ.entry_call x(strlit "get_storage")args Yfg ls rt /\
lreach Yfg(set_locals ls(dec_clock x))Yck y.
Proof.
intros C At.
destruct storage_scope_checks as(M & G & B & Outside & All).
destruct(YajC _ _ _ _ At)as[L|(site & x & f & args & b & ls & rt & L & Here & En & Rest)].
{ exfalso;refine(YnX _ _ _ _(strlit "ws_get_storage") [Var Local(strlit "addr");Var Local(strlit "key")]_ L(conj eq_refl eq_refl));vm_compute;reflexivity. }
pose proof(YcV _ _ _ _ C L)as Cx.
pose proof(YI6 _ _ _ _(Qcr.lreach_sub _ _ _ _ L)Here)as In.
pose proof(proj1(forallb_forall _ _)All f In)as Cases.
apply orb_true_iff in Cases as[Get|Other].
- apply bool_decide_spec in Get;subst f.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yfg,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ Cx En Fn)as ->.
exists site,x,args,ls,rt;split;[exact L|split;[exact Here|split;[exact En|]]].
exact(YOv _ _ _(set_locals ls(dec_clock x))_ _ M G B Cx Rest eq_refl).
- pose proof(Yeh _ _ Outside _ _ _ _ _ _ Cx En Other)as Check.
pose proof(YaT _ _ Outside _(set_locals ls(dec_clock x))_ _ Cx Check Rest)as Bad.
discriminate Bad.
Qed.

Import QaKE Qai Qab QG.
Import SourceSemantics Parameters.

Definition Ya9M {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
forall site x args ls rt,
lreach(Yh guestFn_op_sload)h site x ->
YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args Yfg ls rt ->
FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) /\
exists ws item,Yba start ws /\Yamg ws item bs /\
Ybb9 ws item(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first.

Theorem Ye8O {F}(start h:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped h ->Yah bs tx ->
Ya9M start h bs pl rows n bo arr tx log builder msg fence first ->
YdXU start h.
Proof.
intros M Order Get y At.
destruct(Yles h y(proj1 M)At)as(site & x & args & ls & rt & L & Call & En & Inside).
destruct(Get site x args ls rt L Call En)as(Sk & ws & item & Work & Key & Layout).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ L))as Mx.
destruct(Ybow(set_locals ls(dec_clock x))y ws item bs pl rows n bo arr tx log builder msg fence first
Yck[Var Local(strlit "addr");Var Local(strlit "key")]Mx Key Layout Sk Order Inside(conj eq_refl eq_refl))
as(hp & Heap & _ & Limit & _ & Cache).
exists hp,ws,item;exact(conj Heap(conj Limit(conj Work Cache))).
Qed.

Theorem YaMH input ctxt s0 k sys h lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
mapped start ->reached QG.entry_call start main sys ->
reached main sys(Yh guestFn_op_sload)h ->
lower<=clock(snd(evaluate(main,sys))) ->
YC QG.entry_call start lower ->
YB QG.entry_call start lower ->
Yah bs tx ->Ya9M start h bs pl rows n bo arr tx log builder msg fence first ->
YbVd h lower.
Proof.
intros D start main M Sys At Time U P Order Get.
exact(YldS input ctxt s0 k sys h lower D M Sys At Time U P
(Ye8O start h bs pl rows n bo arr tx log builder msg fence first
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys At))Order Get)).
Qed.
End QaRQ.

Module Q8h.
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
Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Ast HostMemory.
Import asm.
Import Parameters SourceSemantics.
Import extra.
Import QdV QOm QaB Qcp Qas QT QU Qan Qaj QRr Qg6 Qlj QQ QbZ Q8H Qsk Qn5 QKg Qv3 Q0P QOR QTy Qab Qai Qip QJ Qcn QfY Qac Qaa Qbf QaG QaR QKO QG QaO Qad Qbo Qvr.
Open Scope N_scope.



 
Section AccountWatch.
Variable base : word 64.
Theorem YhTa {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>YZ u bs tx msg fence first owns in
mapped start ->reached root start block_lookup_tail s ->
RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
YeJ s bs key ->Ya s(strlit "addr")key ->
YFA root start(fun u=>RM u /\RO u /\frozen owns base s0 u) ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YoL _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(conj(Ycd s t _ _ _ _ _ _ _ _ _ _ _ _ Frame Tables)(conj(YgR s t _ _ _ _ _ _ Frame TablesO)(frozen_frame owns base s0 s t Frame Fz))).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Ycd s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
pose proof(YgR s mark _ _ _ _ _ _ Entry TablesO)as TmO.
pose proof(frozen_frame owns base s0 s mark Entry Fz)as Fm.
assert(Tz:RM marked /\RO marked).
{ destruct(YhW s mark bs key Entry Phase)as[(Linked & Lo & Hi)|Heap].
- split;[exact(proj1(Y5F mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Linked Lo Hi Mm Key Write))|].
exact(proj1(Yc0D mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Linked Lo Hi Mm Key Write)).
- split;[exact(Yanh mark marked bs pl rows n bo arr tx log builder msg fence first
key value Tm Heap Mm Key Write)|].
exact(Yc0C mark marked bs pl rows n bo arr tx log builder msg fence first owns
key value TmO BsR TxR MsgR Heap Mm Key Write). }
pose proof(frozen_owned owns base s0 mark marked(YbhX mark marked bs tx msg fence first owns value TmO Mm Write)Fm)as Fz2.
destruct Tz as(Tz & TzO).
pose proof(Ycd marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
pose proof(YgR marked before _ _ _ _ _ _ Next TzO)as TbO.
destruct(Witness before done_ ret AtWitness(conj Tb(conj TbO(frozen_frame owns base s0 marked before Next Fz2)))Read)as(Wd & WdO & WdF).
exact(conj(Ycd done_ t _ _ _ _ _ _ _ _ _ _ _ _ Exit Wd)(conj(YgR done_ t _ _ _ _ _ _ Exit WdO)(frozen_frame owns base s0 done_ t Exit WdF))).
Qed.

Local Definition optional_tail_t:=Ymp(Yh guestFn_get_account_optional).
Theorem Ycho {F} root(start s t s0:state 64 F)key ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):
let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>YZ u bs tx msg fence first owns in
mapped start ->reached root start(Yh guestFn_get_account_optional)s ->
RM s ->RO s ->frozen owns base s0 s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
YFA root start(fun u=>RM u /\RO u /\frozen owns base s0 u) ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s0 t.
Proof.
intros RM RO Map Visit Tables TablesO Fz BsR TxR MsgR Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaB(YdR 8 "addr")optional_tail_t s t ret eq_refl Run)as(u & Mark & Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key
Tables Phase Ms Addr Mark)as(Ru & PhaseU).
destruct(YbhW true s u bs pl rows n bo arr tx log builder msg fence first owns key
TablesO BsR TxR MsgR Phase Ms Addr Mark)as(RuO & _).
pose proof(frozen_owned owns base s0 s u(YaCP s u bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key TablesO(or_introl eq_refl)Ms Addr Mark)Fz)as Fu.
pose proof(YX0 s u bs pl rows n bo arr tx log builder msg fence first key
Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail_t u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YCw s u key Addr Mark)as Au.
destruct(Yxt _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(conj(Ycd u t _ _ _ _ _ _ _ _ _ _ _ _ Same Ru)(conj(YgR u t _ _ _ _ _ _ Same RuO)(frozen_frame owns base s0 u t Same Fu))).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Ycd u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
pose proof(YgR u mark _ _ _ _ _ _ Entry RuO)as RmO.
pose proof(frozen_frame owns base s0 u mark Entry Fu)as Fm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark & _).
destruct(YbhW false mark marked bs pl rows n bo arr tx log builder msg fence first owns key
RmO BsR TxR MsgR(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(RmarkO & _).
pose proof(frozen_owned owns base s0 mark marked(YaCP mark marked bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key RmO(or_introl eq_refl)Mm AddrM MarkM)Fm)as Fmk.
pose proof(YX0 mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(YhW u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
destruct(YhTa root start marked last s0 key value bs pl rows n bo arr tx log
builder msg fence first owns Map AtBlock Rmark RmarkO Fmk BsR TxR MsgR BlockZ
(YCw mark marked key AddrM MarkM)Witness Read)as(Lm & Lo & Lf).
exact(conj(Ycd last t _ _ _ _ _ _ _ _ _ _ _ _ Exit Lm)(conj(YgR last t _ _ _ _ _ _ Exit Lo)(frozen_frame owns base s0 last t Exit Lf))).
Qed.

Lemma YaTD {F}(u:state 64 F)bs tx msg fence first owns hp a:
YZ u bs tx msg fence first owns ->Yo u hp ->tracked owns base a ->w2n a+8<=w2n hp.
Proof.
intros(h & old & fresh & warm & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds)Hp(_ & b & len & O & C1 & C2).
unfold Yo in H,Hp;rewrite Hp in H;injection H as ->.
destruct(Bounds b len O)as(_ & _ & E);lia.
Qed.

 
Lemma Yefw input ctxt initial k sys s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)(s0:state 64 HostMemory.HostMemory):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)s ->
Yba start base ->owns base 40 ->
w2n YF<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->
YFA(Yh guestFn_get_account)s
(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first /\YZ u bs tx msg fence first owns /\frozen owns base s0 u).
Proof.
intros D start Root U P Run Low Sys At Work Below Sponge P88 en last v AtW(Rm & Ro & Fz)Read.
destruct(Yde9 input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl & Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(Qaa.Yn _ _ _ _ _ _ Root AtW)as Visit.
destruct Work as(Front & _ & _ & nib & Nib & Before).
pose proof(eq_trans(YjS input ctxt initial k sys after_block_read en D Sys
(Qaa.Yn _ _ _ _ _ _ At AtW))Nib)as NibNow.

pose proof Rm as(hp & old & fresh & warm & H & Al & Hi & BsTx & TxF & Fence & Msg & First & Bs & _).
pose proof Ro as(h & os & fs & ws & Hh & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in Hh,H;rewrite H in Hh;injection Hh as <-.
pose proof(Bounds base 40 Below)as Fit.
pose proof(Ya4 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YwJ input ctxt initial k en last lower base hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Front NibNow Before Read)
as(next & Hn & Aln & Span & BG & TG & Dom & Be & Keep).
intros a T;rewrite(Keep a(proj1 T)(YaTD en bs tx msg fence first owns hp a Ro H T));exact(Fz a T).
Qed.

 


End AccountWatch.
End Q8h.

Module QlV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QYI QcH QjB QY QT Qah QU Qax QQ Qgr QOR QaR QN Qaq Qar Qmd QaO Qsz Qad Qa4 Qcd Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import extra.
Import ListNotations.

Import alignment.



Definition Yma ws item bs pl rows n bo arr tx log builder fence first b len :=
YR bs pl rows n bo arr tx log builder fence first b len \/ YnD ws item b len.

Lemma YDR {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YZ s bs tx msg fence first
(Yma ws item bs pl rows n bo arr tx log builder fence first).
Proof.
intros((h & Ptr & _ & _ & Low & C) & _ & _ & hp & old & fresh & warm &
(H & Al & Lim & BT & TF & FM & MF & FH & Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds) & Sep).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
exists hp,old,fresh,warm.
refine(conj H(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts
(conj Bl(conj Tx(conj W(conj(conj _ Pairs)(conj ND _))))))))))))))).
- intros q I;destruct(Items q I)as(R & A);split;[exact R|].
intros b len c k[Old|New]Seg;[exact(A _ _ _ _ Old Seg)|exact(Sep q I _ _ _ _ New Seg)].
- intros b len[Old|New];[exact(Bounds b len Old)|exact(Ykw s hp ws item Low C b len New)].
Qed.

Lemma YNO {F}(s:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:
YaA s ws item ->Yamg ws item bs ->
(forall b len,YnD ws item b len ->YS b len kb 32) ->
YZ s bs tx msg fence first
(Yma ws item bs pl rows n bo arr tx log builder fence first) ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros L A K(hp & old & fresh & warm & H & Al & Lim & BT & TF & FM & MF & FH &
Bs & Ts & Bl & Tx & W & (Items & Pairs) & ND & Bounds).
refine(conj L(conj A(conj K _)));exists hp,old,fresh,warm;split.
- refine(conj H(conj Al(conj Lim(conj BT(conj TF(conj FM(conj MF(conj FH(conj Bs(conj Ts
(conj Bl(conj Tx(conj W(conj(conj _ Pairs)(conj ND _))))))))))))))).
+ intros q I;destruct(Items q I)as(R & Apart);split;[exact R|].
intros b len c k Old Seg;exact(Apart _ _ _ _(or_introl Old)Seg).
+ intros b len Old;exact(Bounds b len(or_introl Old)).
- intros q I b len c k New Seg;exact(proj2(Items q I)_ _ _ _(or_intror New)Seg).
Qed.

Local Example setter_ws:keeps_key(strlit "ws")Ynx(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YbDt {F}(s t:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret:
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yv r) ->
YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YIV(Yv r)(array_order(table_arrays_at r))(YcT(table_arrays_at r))key hp(Yas r) ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Member Field Row H Al Lim Sup M T K V Run.
pose proof(YDR s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=Yma ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YaCO s t bs pl rows n bo arr tx log builder msg fence first O o row r hp key value ret
Tables BsR TxR MsgR Member Field Row H Al Lim Sup M T K V Run)
as(stop & target & Ptr & (Grow & Cap) & _ & _ & _ & Post & Keep).
destruct P as((h & Old & _ & _ & Low & C) & A & Gap & _).
refine(YNO t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold Yo in Old,H;rewrite H in Old;injection Old as <-.
destruct Post as(h' & _ & _ & _ & Hp & Align & _).
unfold Yo in Hp,Ptr;rewrite Ptr in Hp;injection Hp as <-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(Yh4 s t hp stop ws item C Grow _ D B _).
- exact(Yao _ _(proj1 decoder_keeps_ws) (_,s)(proj1 M)setter_ws _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.
End QlV.

Module QaCJ.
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
Import Qi7 Q8h Qig QlV QcH QjB Qas QT Qah QU Qan QTN Qaj QQ Qsk Qn5 Qv3 Q0P QOR Qab Qai QlC Qaf QJ Qcn QfY Qaa Qbf QaG QaR QN QG Qad Qbo Qvr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Lemma tracked_account(base:word 64)input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in
let RO:=fun u=>YZ u bs tx msg fence first owns in
reached QG.entry_call start root scope ->
reached root scope(Yh guestFn_get_account)s ->
RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n YF<=w2n bs ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
YFA root scope(fun u=>RM u /\RO u /\frozen owns base s u) ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t /\RO t /\frozen owns base s t.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Kp Kb Ka Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YKR input ctxt initial k root scope s t ret(fun u=>RM u /\RO u /\frozen owns base s u)D Root Visit(conj Tables(conj TablesO(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(A & B & C);exact(conj(Ycd u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(YgR u v bs tx msg fence first owns E B)(frozen_frame owns base s u v E C))).
- intros u(Live & _);destruct Live as(hp & old & fresh & warm & Ptr & Align & Hi & BsFit & TxFit & Fence & Msg & First & _).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A & B & C)Fr;split;[exact(YHi u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(YsX u v bs tx msg fence first owns hp next B Fr)|]].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(YaTD base u bs tx msg fence first owns hp a B(table_heap_before _ _ _ _ Fr)T));exact(C a T).
- intros en last v At Fr Ad(A & B & C)Opt.
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(YhW s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(Ycho base root scope en last s key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.

Theorem YaOf input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let start:=set_clock k initial in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
Yba start ws ->w2n YF<=w2n bs ->
forall key,account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Kp Kb Ka Prefix.
pose proof(Qaa.Yn _ _ _ _ _ _ Sys At)as Visit.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YDR s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=Yma ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp & H & Al & Lim & Low & C) & Gap & Buf & h & old & fresh & warm & Layout & _).
assert(RM:Yak s bs pl rows n bo arr tx log builder msg fence first)
by(exists h,old,fresh,warm;exact Layout).
destruct(tracked_account ws input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O
D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Kp Kb Ka
(Yefw ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s
D Visit U P Run Time Sys At Work WsR Sponge P88)Run)
as((stop & _ & _ & _ & Ptr & A & Cap & _) & Post & Keep).
refine(YNO t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(Yarg s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)
as(next & N & Grow & _).
unfold Yo in Ptr;rewrite Ptr in N;injection N as <-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
refine(Yh4 s t hp stop ws item C Grow _ Dom B _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_account,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L & _);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_ & _ & _ & Bound & Ready).
pose proof(Ytb s hp item Ready b len Seg);lia.
Qed.
End QaCJ.

Module Q3j.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qh9 Qd6 QcH QjB Qas QeL Qa2 Qap Qbr QdL QQ Qbp Qer Qab Qcf QJ Qag QN Qaq Qar QdO QBl Qad Qae.
Open Scope N_scope.
Local Opaque evaluate.


Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y01=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yli4 {F} stmt(s t:state 64 F)fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->
evaluate(stmt,s)=(r,t) ->YaU r ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws").
Proof.
intros Static M Run Flow.
set(P:=fun x:state 64 F=>FLOOKUP(globals x)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B K;unfold P;rewrite(f_equal snd Eq:globals y=globals x);exact K. }
refine(YtX stmt s P Transport _(Yoq stmt s P Transport YcE _ M fuel)M stmt Static s r t(reached_root _ _)eq_refl Run Flow).
intros site f args Check Here x p ls rt o z Visit Kx Enter Body Good.
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
destruct Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
exact(eq_trans(Ybw _ 7 f((proj1(forallb_forall _ _))stack_ws f(YAd f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Kx).
Qed.

Section Cache.
Context {F:Type} (ws:word 64)(item:table_instance)(kb bs pl rows n bo arr tx log:word 64)(builder:builder_region)(msg fence first:word 64).
Local Abbreviation C:=(fun x:state 64 F=>YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first).

Lemma Yxj(s t:state 64 F):
(forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->C s ->C t.
Proof.
intros Keys Ws D B Keep((h & H & A & Cap & Low & R) & KeyAway & BufAway & hp & old & fresh & warm & Layout & Sep).
assert(Ptr:forall p,Yo s p ->Yo t p)by(intros p P;unfold Yo;rewrite Keys;[exact P|cbn;tauto]).
split.
- exists h;refine(conj(Ptr h H)(conj A(conj Cap(conj Low _)))).
refine(Yh4 s t h h ws item R(N.le_refl _)Ws D B _).
intros c len q Seg Fit;apply Keep.
pose proof(Ykw s h ws item Low R c len Seg)as(_ & _ & End).
change(w2n Yy)with scratchStart in Cap;unfold YA in Fit;lia.
- split;[exact KeyAway|split;[exact BufAway|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P & Al & Max & _).
refine(Yqk s t bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout(Ptr hp P)Al(conj(N.le_refl _)Max)_ _ D B _).
+ apply Keys;cbn;tauto.
+ apply Keys;cbn;tauto.
+ intros q Cell;apply Keep.
exact(N.le_trans _ _ _(Ysq s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Layout q Cell)Max).
Qed.

Lemma YaMI stmt(s t:state 64 F)ev rec fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->
Ya0 s ev rec ->evaluate(stmt,s)=(r,t) ->YaU r ->C s ->C t.
Proof.
intros Check M Fr St Run Flow.
destruct(Ysx stmt s t ev rec fuel r Check M Fr St Run Flow)as(_ & Keys & Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(Yxj s t _(Yli4 stmt s t fuel r Check M Run Flow)D B Keep).
intros k I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
Qed.
End Cache.
End Q3j.

Module QJf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qi7 QaAl QaCJ Q3j QjB QY QT Qke Qan Qaj Qm4 Qhk QaV Qp1 QdN Qeg QyH QQ Qa6 QbS Qgf Qab Qai QJ QaW Qcn Qac Qaa QN QkW Qank QG Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.


Lemma YcD {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:
Yl y=Yl x ->
YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YbB y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Eq Live.
refine(Yxj ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ _ _ _ Live).
- intros k _;rewrite(f_equal(@globals 64 _)Eq:globals y=globals x);reflexivity.
- rewrite(f_equal(@globals 64 _)Eq:globals y=globals x);reflexivity.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- intros a _;rewrite(f_equal(@memory 64 _)Eq:memory y=memory x);reflexivity.
Qed.

Theorem Yk55 input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let body:=Yh guestFn_op_selfbalance in
reached QG.entry_call start main sys ->reached main sys body h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
lower<=clock(snd(evaluate(main,sys))) ->w2n YF<=w2n bs ->Yah bs tx ->
nested_frames root stack((ev,rec)::tail) ->
w2n cm+40<=scratchStart ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
(w2n target+20<=w2n bs \/(w2n Yy<=w2n target /\w2n target+20<=dimword 64) \/
forall en,reached body h(Yh guestFn_get_account)en ->YdQ en bs tx target) ->
Yba start ws ->
let P:=fun s=>YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first /\ rj_inv h ev rec tail l bs tx msg fence first s /\
Yee s bs pl rows n bo arr tx log builder msg fence first /\
YcZ s bs pl rows n bo arr tx log builder msg fence first ev a b in
P h ->evaluate(body,h)=(r,t) ->Yaf r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Work P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
destruct(YaJ _ _ _ N)as((Fr & Gap & _) & _).
refine(YbPA body h h t ev cm target r P(reached_root _ _)
(path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_ & J & _);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Cc & J & Ix & L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(YcD x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
exact(conj(Yi0 x y h root stack ev rec tail l bs tx msg fence first N F J)
(conj(proj2(Yjw x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix)))
(proj2(Yix x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Cc & J & Ix & L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(YaMI ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr St Call Flow Cc)|].
exact(conj(YsC x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow)
(conj(proj2(Yqa stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow))
(proj2(YrN stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Cc & J & Ix & L)Get.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(YaN _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(YeK en ev rec(proj1(proj1 J)))as(sp & Sp & Low & Cap).
assert(Mode:YdQ en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(YaIo en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(YfL en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp & Kb).
split;[exact(YaOf input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first
D Sys Visit U V Get(N.le_trans _ _ _ Time T)Work Floor target Kp Kb Key Cc)|].
split.
+ exact(YMf input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D
(Yn _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap).
+ exact(Yaiy input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D
Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
End QJf.

Module QaGY.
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
Import QCE Qas QT Qah QU QeO QzF QfF Qp7 QaK Qap QaD QaV Qj8 QQ QbS Qbp QaH Qcf QJ Qac Qag Qni QiU QN Qar QEZ QdO Qay Qad.
Import QbM.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Definition YRQ {F}(x y:state 64 F):Prop:=
Yl y=Yl x \/
(mapped x /\memaddrs y=memaddrs x /\be y=be x /\
(forall k,List.In k Yie ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) /\
FLOOKUP(globals y)(Yae true)=FLOOKUP(globals x)(Yae true)).
Section RowsDispatch.
Context {F:Type}(bs pl rows n bo arr tx:word 64)(floor:word 64)(log kbuf address:word 64)
(builder:builder_region)(msg fence first:word 64)(lo:N)(items:list table_instance).
Local Abbreviation P := (fun x:state 64 F=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YH<=w2n tx.
Lemma YaZC(s t:state 64 F)stmt r:
P s ->evaluate(stmt,s)=(r,t) ->
(forall k,List.In k Ylu ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->P t.
Proof.
intros Live Run Keys Journal Words.
pose proof Live as(prior & (rn & _ & _ & _ & _ & (hp & old & fresh & warm & H & Al & Max & _) & _) & _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
refine(Yv0 s t hp hp bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Live _ Journal Before After).
constructor;[exact H|unfold Yo;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros a End;apply Words;exact(N.le_trans _ _ _ End Max).
Qed.
Theorem Yc7r(Q:state 64 F->Prop)
(Keep:forall x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y)
(s t:state 64 F)(op:word 64)ev rec:
eval s Yan=Some(ValWord op) ->mapped s ->YG ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yaf r ->P z /\Q z /\Ya0 z ev rec) ->
evaluate(Yz,s)=(None,t) ->P t /\Q t /\Ya0 t ev rec.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=YaY s op)in *.
destruct(YaQ YI Yz s)as(k & W).
destruct(YgY s t op k(proj1 M)Fetch Call W)as(z & j & J & [(rv & Run & -> & _)|(exn & h & Run & Handler & H & _)]).
- destruct(Transfer z _ Run Logic.I)as(L & Qz & St).
split;[|exact(conj(Keep z(set_locals(locals s)z) (or_introl eq_refl) (fun _ _=>eq_refl)Qz)(YhF z(set_locals(locals s)z)ev rec eq_refl St))].
exact(YcK z(set_locals(locals s)z)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl L).
- destruct(Transfer z _ Run eq_refl)as(L & Qz & Ez & Cz & Bz & Sz).
pose proof(YP _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in * end.
destruct(Yg9 caught t exn(proj1 Mz)eq_refl Handler)as(err & ls & u & v & _ & Arg & Body & End).
set(entry:=set_locals ls(dec_clock caught))in *.
destruct(YsT entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Keys & Words).
split.
2:{ split.
- refine(Keep z t _ _ Qz).
+ right;destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
refine(conj Mz(conj(eq_trans(f_equal(@memaddrs 64 _)End)D)(conj(eq_trans(f_equal(@be 64 _)End)B)_))).
rewrite(f_equal(@globals 64 _)End:globals t=globals u);split;[exact Keys|].
set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao(Yae true)allow _(Ymd,entry)(proj1 Mz)_ _ _ Body);vm_compute;reflexivity.
+ intros a LowA;rewrite(f_equal(@memory 64 _)End:memory t=memory u);apply Words;lia.
- exact(YhF u t ev rec(f_equal(@Yx _)End)
(YUx entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)). }
apply(YcK u t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After End).
apply(YaZC entry u Ymd _(YcK z entry bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl L)Body).
+ intros key In;apply Keys;apply in_or_app;now left.
+ intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") || bool_decide(f=strlit "frame_halt")).
refine(Yao key allow _(Ymd,entry)(proj1 Mz)_ _ _ Body);
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
+ intros a E;apply Words;lia.
Qed.
End RowsDispatch.

Lemma Y6d {F} (Q:state 64 F->Prop)
(Keep:forall x y,YRQ x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y)main(start a out:state 64 F)ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:
List.In op Yz4 ->reached main start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
YG ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
let P:=fun z:state 64 F=>Ybs z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
(forall h y r,reached main start(Yh(Ytm op))h ->
Yl h=Yl a ->evaluate(Yh(Ytm op),h)=(r,y) ->Yaf r ->
P y /\Q y /\Ya0 y ev rec) ->
evaluate(Yz,a)=(None,out) ->P out /\Q out /\Ya0 out ev rec.
Proof.
intros Byte Site Fetch M Fe Gap Low Before After P Body Call.
apply(Yc7r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Q Keep a out _ ev rec Fetch M Fe Low Gap);[|exact Call].
set(en_d:=YaY a(n2w op)).
pose proof(Yis main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y,Yl y=Yl x ->P x /\Q x /\Ya0 x ev rec ->P y /\Q y /\Ya0 y ev rec).
{ intros x y SF(I & Qx & St);split;[exact(YcK x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After SF I)|].
split;[refine(Keep x y(or_introl SF)_ Qx);intros;rewrite(f_equal(@memory 64 _)SF:memory y=memory x);reflexivity|].
exact(YhF x y ev rec(f_equal(@Yx _)SF)St). }
intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w op)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YyM main start en_d z op _ _ ret(YEX op Byte)(YEW op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & val & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YyL main start en_d z op _ _ exn(YEX op Byte)(YEW op Byte)(proj1 M)Hop Dispatch Run)
as(h & y & Visit & Eq & Eval & Fin).
exact(Pcl y z Fin(Body h y _ Visit Eq Eval eq_refl)).
Qed.

Lemma Yc9G {F} main(start a out:state 64 F)root stack ev rec tail op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items:
List.In op Yz4 ->reached main start Yz a ->
eval a Yan=Some(ValWord(n2w op)) ->mapped a ->
nested_frames root stack((ev,rec)::tail) ->scratchStart<=w2n rec ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
let P:=fun z:state 64 F=>Ybs z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in
(forall h y r,reached main start(Yh(Ytm op))h ->
Yl h=Yl a ->evaluate(Yh(Ytm op),h)=(r,y) ->Yaf r ->
P y /\Ya0 y ev rec) ->
evaluate(Yz,a)=(None,out) ->P out.
Proof.
intros Byte Site Fetch M N Low Before After.
destruct(YaJ _ _ _ N)as((Fe & Gap & _) & _).
intros P Body Call.
refine(proj1(Y6d(fun _=>True) (fun _ _ _ _ I=>I)main start a out ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items
Byte Site Fetch M Fe Gap Low Before After _ Call)).
intros h y r Hit Eq Run Good;destruct(Body h y r Hit Eq Run Good)as(R & St);exact(conj R(conj Logic.I St)).
Qed.
End QaGY.

Module Qb3g.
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

Import Parameters.
Import alignment.

Import QY QT QU QcD QcVs Q0N QcqW QTT QaqM QcqV QnD QVn QQ QTH QUQ Qra QarG QS6 Qe0 QaG QN Qfu Qar Qad Qa4 Qcd Qae.
Import Qaf3 Qapo QrC.
Open Scope N_scope.
Local Opaque evaluate Yi.

 
Lemma Ygs4 {F}(s:state 64 F)tab nodes next live slots:
Yj s tab 72=Word(n2w 0) ->YuG s tab nodes next live slots ->slots=[].
Proof.
intros Zero((_ & Cell) & _ & Valid & _).
destruct slots as[|a rest];[reflexivity|].
change(Yj s tab 72=Word a)in Cell;rewrite Zero in Cell;injection Cell as <-.
inversion Valid as[|? ? ((Lo & _) & _)_];change(0<0)in Lo;lia.
Qed.

Lemma YdwV {F}(s:state 64 F)hp r:
Ybb s hp r ->Yj s(Yv r)72=Word(n2w 0) ->
Yay s hp r.
Proof.
intros(Base & W & Wide & Min & Ak & An & Ao & End & pos & next & live & slots &
Lay & Head & Pool & Bal & Bound & Idx & Shape)Zero.
rewrite(Ygs4 _ _ _ _ _ _ Zero Pool)in Head,Bal.
refine(conj Base(conj W(conj Wide(conj Min(conj Ak(conj An(conj Ao(conj End _)))))))).
destruct Shape as[(-> & Empty & _)|(Pos & root & tag & Route)].
- change(w2n next=1)in Bal.
assert(E:next=n2w 1)by(rewrite <-(n2w_w2n next);now rewrite Bal).
subst next;left;auto.
- right;exists pos,next;split.
+ split;[exact(conj Lay Head)|exists root,live,tag;auto].
+ split;[exact Bound|].
unfold YsZ in Bal;rewrite(proj2(N.eqb_neq(w2n pos)0)ltac:(lia))in Bal.
change(w2n next=2*w2n pos+0)in Bal;lia.
Qed.

Lemma Yf1z {F}(s:state 64 F)hp r:
Yay s hp r ->YCd s r ->
Yd5 s(Yv r) \/YbgH s r.
Proof.
intros(_ & _ & _ & C)[E|(pos & next & live & tag & slots & root & Pos & Row)];[now left|right].
pose proof Row as(_ & _ & Pool & _).
rewrite(Ygs4 _ _ _ _ _ _(YcDj _ _ _ _ _ _ C)Pool)in Row.
exists pos,next,live,tag,root;auto.
Qed.




 
Theorem YkKK {F}(s t:state 64 F)hp r key value ret:
Yay s hp r ->YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YHW hp r key ->mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yj t(Yv r)72=Word(n2w 0).
Proof.
intros Fresh(Ready & Linked)Hp Al Lim Query M T K V Run.
destruct(Yf1z s hp r Fresh Linked)as[Empty|Front].
- destruct(YdwP s t r hp value ret(proj2(proj2(proj2 Fresh)))Empty M T V Run)
as(_ & _ & _ & Pool & _).
exact(proj2(proj1 Pool)).
- destruct(YgHL s t hp r key value ret Ready Front Hp Al Lim Query M T K V Run)
as[(_ & pos & next & live & tag & root & _ & _ & _ & Pool & _)|
(nodes & order & stop & _ & _ & _ & pos & next & live & tag & root & _ & _ & _ & Pool & _)];
exact(proj2(proj1 Pool)).
Qed.

Theorem Yi33 {F}(s t:state 64 F)hp r key value ret:
let a:=table_arrays_at r in let tab:=Yv r in let size:=Yas r in
Yay s hp r ->YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
w2n Yy<=w2n key -> w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yj t tab 72=Word(n2w 0).
Proof.
intros a tab size Fresh(Ready & Shape)Heap Al Lim High KeyFit M T K V Run.
pose proof Ready as(_ & _ & _ & _ & _ & _ & _ & End0 & pos0 & z & ls & free & Lay0 & _).
assert(Q:Ybrv tab hp(array_keys a)(array_nodes a)(array_order a)(YcT a)(Qar.table_stride r)key size).
{ split;[right;auto|apply(YcYo tab(array_keys a) (array_nodes a) (array_order a) (YcT a) (Qar.table_stride r)key size);[right;auto|exact(proj1 Lay0)|exact(proj1(proj2(proj2 Lay0))) ] ]. }
assert(Sep:YHk tab(array_order a)(YcT a)key size)by(left;unfold YanC;exact(N.le_trans _ _ _ End0(N.le_trans _ _ _ Lim High))).
destruct(Yf1z s hp r Fresh Shape)as[Empty|(pos & frontier & live & tag & root & Pos & Row)].
{ destruct(YdwP s t r hp value ret(proj2(proj2(proj2 Fresh)))Empty M T V Run)
as(_ & _ & _ & Pool & _).
exact(proj2(proj1 Pool)). }
set(cap:=YcT a).
destruct(classical_dec(w2n frontier=cap))as[AtCap|Spare].
- destruct Ready as(Base & Width & Wide & Min & Ak & An & Ao & End & Rep).
pose proof(YbJm s r pos frontier live tag root Row)as Rdy.
pose proof Row as(Lay & Head & Pool & Bal & Nx & Bound & Journal & Part & Prefix).
pose proof Lay as((Lo & NR & OR) & KLo & _).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold YsZ in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,YcT,a;lia).
destruct(YfWQ s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qar.table_stride r)(table_lanes r)cap frontier value key ret Rdy(proj1 Nx)AtCap Room Heap Lim KBase Ak An Ao Al End eq_refl Cap Q M T V K Width Run)
as[Same|(ns & ord & New & _)].
+ exact(proj2(proj2(proj1 Same)72 _(or_introl eq_refl))).
+ exact(proj2(proj2(proj1 New)72 _(or_introl eq_refl))).
- pose proof Row as(Lay & Head & Pool & Bal & Nx & Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Y9K frontier[]cap).
{ intros _;unfold YsZ in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal;unfold cap,YcT in *;lia. }
destruct Ready as(Base & Width & Step & Min & Ak & An & Ao & End & Rep).
destruct(Ycwz s t r pos frontier live tag[]root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p & d & New)].
+ exact(proj2(proj1(proj1(proj2(proj2 Old))))).
+ exact(proj2(proj1(proj1(proj2(proj2 New))))).
Qed.
End Qb3g.

Module QaUw.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qc4 QbT Qb3g Qa9x QjO QgC QY QT QU QdJ Q8e QQ Q6f Qdp QbW QaG Qaq Qar Qad Qa4 Qcd Qae.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_htab_set).

Definition mark_key {F}(s:state 64 F)(dst key:word 64):=
exists hp r,Yo s hp /\Yv r=dst /\YaM s hp r /\YWv hp r key.
Lemma YjCx {F}(s:state 64 F)dst key hp r:
mark_key s dst key ->Yo s hp ->Yv r=dst ->Ybb s hp r ->
YaM s hp r /\YWv hp r key.
Proof.
intros(h & q & H & A & R & K)P E I.
assert(q=r)by(apply(Ya6 s h hp q r(proj1 R)I);congruence).
unfold Yo in H,P;rewrite P in H;injection H as <-;now subst q.
Qed.
Lemma Ygne {F}(s t:state 64 F)hp r key value ret:
Yay s hp r ->YaM s hp r ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
YWv hp r key ->mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
Yj t(Yv r)72=Word(n2w 0).
Proof.
intros Fresh Row H Al Lim[(Hi & Fit)|Q]M T K V Run.
- exact(Yi33 s t hp r key(Word value)ret Fresh Row H Al Lim Hi Fit M T K V Run).
- exact(YkKK s t hp r key(Word value)ret Fresh Row H Al Lim Q M T K V Run).
Qed.

 
Definition YcXB {F}(s:state 64 F)hp owns r key:Prop:=
(YaM s hp r /\YWv hp r key) \/
(Yay s hp r /\Yb5(Yas r)owns key).

Definition YaLm {F}(s:state 64 F)owns dst key:Prop:=
forall hp r,Yo s hp ->Yv r=dst ->Ybb s hp r ->
YcXB s hp owns r key.

Lemma YaaE {F}(s:state 64 F)owns dst key:
mark_key s dst key ->YaLm s owns dst key.
Proof. intros Mk h r H T R;left;exact(YjCx s dst key h r Mk H T R). Qed.

Lemma Yhpt {F}(s:state 64 F)hp(small large:word 64->N->Prop)r key:
(forall b n,small b n ->large b n) ->YcXB s hp small r key ->YcXB s hp large r key.
Proof.
intros Inc[L|(Strong & Fit & Q)];[now left|right;split;[exact Strong|split;[exact Fit|]]].
intros x W;destruct(Q x W)as(b & n & O & C);exists b,n;auto.
Qed.

Theorem Ygm6 {F}(s t:state 64 F)hp owns r rows key value ret:
YcXB s hp owns r key ->YcS s hp owns(r::rows) ->(forall q,List.In q rows ->Yv r<>Yv q) ->
(forall b n,owns b n ->88<=w2n b /\24<=n /\w2n b+n<=w2n hp) ->
Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
(Ydt r new=r \/w2n hp<=w2n(array_keys new)) /\YcS t stop owns(Ydt r new::rows) /\
forall b n a,Ymx owns rows b n ->YA b n a ->memory t a=memory s a.
Proof.
intros[ (R & J) | (R & Fit & Owned) ]G Ne Bounds H A Max M T K V Run.
- destruct(YdPk s t hp owns r rows key value ret R G Ne Bounds J H A Max M T K V Run)
as(stop & new & P & Al & Span & Origin & _ & Gr & Keep).
exists stop,new;exact(conj P(conj Al(conj Span(conj Origin(conj Gr Keep))))).
- assert(Q:forall x,Yct key(Yas r)x ->exists b n,Ymx owns rows b n /\YA b n x).
{ intros x W;destruct(Owned x W)as(b & n & O & C);exists b,n;exact(conj(or_introl O)C). }
destruct(YcUu s t hp owns r rows key value ret R G Ne Bounds Q Fit H A Max M T K V Run)
as(stop & new & P & Al & Span & Origin & _ & Gr & Keep).
exists stop,new;exact(conj P(conj Al(conj Span(conj Origin(conj Gr Keep))))).
Qed.

Theorem Ygm4 {F}(s t:state 64 F)hp owns dst rows key value directory segments records zones rv:
mapped s ->Ya s(strlit "t")(Yv dst) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
YcXB s hp owns dst key ->(forall q,List.In q rows ->Yv dst<>Yv q) ->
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
intros M T K V[(R & J)|(_ & Fit & Owned)]Ne Bounds Dir Al Limit Strong G Sep Run.
- destruct(YeWt s t hp owns dst rows key value directory segments records zones rv M T K V J Ne Bounds Dir Al Limit R G Sep Run)
as(top & arrays & P & A & Span & _ & Final & Growth & New & Gr & Away & Words & Keep).
exists top,arrays;split;[exact P|split;[exact A|split;[exact Span|split;[exact Final|split;[exact Growth|]]]]].
split;[|exact(conj Gr(conj Away(conj Words Keep)))].
exact(YdwV t top _(proj1 New)(Ygne s t hp dst key value rv Strong R(proj1 Dir)Al Limit J M T K V Run)).
- refine(Ya6s s t hp owns dst rows key value directory segments records zones rv M T K V _ Fit Ne Bounds Dir Al Limit Strong G Sep Run).
intros x W;destruct(Owned x W)as(b & n & O & C);exists b,n;exact(conj(or_introl O)C).
Qed.
End QaUw.

Module Qa5t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import Qbb QY QT Qa9 Qar QaO Qbm QaT.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Local Abbreviation setter := (Yh guestFn_htab_set).

 
Definition YagF {F}(s:state 64 F)bs tx dst:Prop:=
Yj s bs 72=Word dst \/
exists spec,List.In spec tx_rows /\List.In(record_offset spec)[8;24;40;56] /\
Yj s tx(record_offset spec)=Word dst.

Lemma Ye9B {F}(s:state 64 F)bs tx dst old fresh:
List.Forall2(YaP s bs)(block_rows++[YaC])old ->
List.Forall2(YaP s tx)tx_rows fresh ->YagF s bs tx dst ->
exists front item post,old++fresh=front++item::post /\Yv item=dst /\
(List.In item old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv item)) /\
forall a,exists old' fresh',old'++fresh'=front++Ydt item a::post /\
(forall t:state 64 F,
List.Forall2(YaP t bs)(block_rows++[YaC])old ->
List.Forall2(YaP t tx)tx_rows fresh ->
List.Forall2(YaP t bs)(block_rows++[YaC])old' /\
List.Forall2(YaP t tx)tx_rows fresh') /\
(forall r,List.In r old' ->r=Ydt item a \/List.In r old).
Proof.
intros Block Tx[D|(spec & Tin & Mut & D)].
- assert(I:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;now left).
destruct(Ybg s bs _ _ _ Block I)as(pre & item & rest & E & ((_ & Slot) & _)).
change(Yj s bs 72=Word(Yv item))in Slot.
exists pre,item,(rest++fresh);split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|split]].
+ left;rewrite E;apply in_elt.
+ intro a;exists(pre++Ydt item a::rest),fresh;split;[rewrite <-app_assoc;reflexivity|split].
* intros t B T;split;[apply YSN;now rewrite <-E|exact T].
* intros r J;apply in_app_or in J as[J|[<-|J]];[right;rewrite E;apply in_or_app;now left|now left|].
right;rewrite E;apply in_or_app;right;now right.
- destruct(Ybg s tx _ _ spec Tx Tin)as(pre & item & rest & E & ((_ & Slot) & _)).
exists(old++pre),item,rest;split;[rewrite E,<-app_assoc;reflexivity|split;[congruence|split]].
+ right;exists(record_offset spec);auto.
+ intro a;exists old,(pre++Ydt item a::rest);split;[rewrite <-app_assoc;reflexivity|split].
* intros t B T;split;[exact B|apply YSN;now rewrite <-E].
* auto.
Qed.
End Qa5t.

Module Qbh6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qb3g Qa9x Qbb QON Qcq QY QT QU QQ QuG Qa9 QbW QmF QaG QaR Qaq Qar Qfv QaO Qad Qbm QaT Qcd Qae.
Import Qa5t.
Import QaUw.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Local Abbreviation setter := (Yh guestFn_htab_set).
Theorem YaIs {F}(s t:state 64 F)bs tx msg fence first dst key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->YZ s bs tx msg fence first owns ->
YagF s bs tx dst ->YaLm s owns dst key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YZ t bs tx msg fence first owns /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
forall h ws,List.Forall2(YaP s msg)message_access_rows ws ->(forall r,List.In r ws ->Ybb s h r) ->
forall r,List.In r ws ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a.
Proof.
intros BsOwn TxOwn FenceOwn M(hp & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Supported ArgD Key Val Run.
destruct(Ye9B s bs tx dst old fresh Block Tx Slot)as(front & target & post & Rows & Di & _ & Replace).
set(tail:=post++warm).
assert(Eq:(old++fresh)++warm=front++target::tail)by(unfold tail;rewrite Rows,<-app_assoc;reflexivity).
rewrite Eq in Gr,ND.
pose proof(proj1(proj1 Gr target ltac:(apply in_elt)))as Rt.
pose proof(Supported hp target Ptr ltac:(congruence)Rt)as Rq.
assert(Ne:forall q,List.In q(front++tail) ->Yv target<>Yv q).
{ intros q I E;rewrite map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yv front)(map Yv tail)(Yv target)ND);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(Yz2 s hp owns _(target::front++tail)
(fun r=>proj2(middle_members front tail target r))Gr)as Group.
destruct(Ygm6 s t hp owns target(front++tail)key value ret Rq Group Ne Bounds Ptr A Max M ltac:(congruence)Key Val Run)
as(top & arrays & P & Al & Span & Origin & Members & Keep).
pose proof(Yz2 t top owns _ _(fun r=>proj1(middle_members front tail(Ydt target arrays)r))Members)as Final.
assert(W:forall b len a,owns b len ->YA b len a ->memory t a=memory s a)
by(intros b len a O Cell;exact(Keep b len a(or_introl O)Cell)).
split.
2:{ split;[exact W|intros h ws Bind Live r InR b len a Region Cell].
assert(Inside:forall q,List.In q warm ->List.In q(front++tail)).
{ intros q I;unfold tail;apply in_or_app;right;apply in_or_app;auto. }
assert(Same:ws=warm).
{ apply(Yg8 s h hp msg _ _ _ Bind Warm Live).
intros q I;exact(proj1(proj1 Gr q(proj2(middle_members front tail target q)(or_intror(Inside q I))))). }
subst ws;exact(Keep b len a(or_intror(ex_intro _ r(conj(Inside r InR)Region)))Cell). }
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(YA5 s t ret M Run)as Gl.
destruct(Replace arrays)as(os & fs & New & Bind & _).
exists top,os,fs,warm.
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
assert(B:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(TxB:List.Forall2(YaP t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
destruct(Bind t B TxB)as[OldB FstB];split;[exact OldB|split;[exact FstB|]]. split.
* apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YA;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
* assert(After:(os++fs)++warm=front++Ydt target arrays::tail)by(unfold tail;rewrite New,<-app_assoc;reflexivity).
rewrite After;split;[exact Final|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.
End Qbh6.

Module QcYE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA Qb3g Qa9x QaUw Qbh6 QaJM Qbb QON QbM Qas QjO Qd2 QlH QVJ Qcq QY QT Qa2 QU QbC QZ Qb5 QQ QuG Qa9 Qbn QbW QmF QaG Qaq Qar Qfv QaO Qad Qa4 Qbm QaT Qcb.
Import Qa5t.
Open Scope N_scope.
Import alignment.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).

Local Abbreviation setter := (Yh guestFn_htab_set).
Theorem YjCH {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst key value ret(owns:word 64->N->Prop):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->YB7 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
YagF s bs tx dst ->YaLm s owns dst key ->
Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YB7 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base BaseCover M(Runtime & Cat & Prot & hs & st & Hs & Nx & Rst & Upper)Slot Supported Dst Key Value Run.
assert(Reg:forall b len,regular b len ->owns b len)by(intros;apply BaseCover;left;now left).
assert(BsO:owns bs 80)by(apply Reg;left;left;auto).
assert(TxO:owns tx 72)by(apply Reg;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply BaseCover;left;right;auto).
destruct(YaIs s t bs tx msg fence first dst key value ret owns BsO TxO FenceO M Runtime Slot Supported Dst Key Value Run)as(FinalRuntime & Protected & WarmRead).
split;[split;[exact FinalRuntime|]|exact Protected].
destruct Runtime as(h & os & fs & warm & Ptr & Al & Limit & BsFit & TxFit & MF & Fst & Top & Bs & Ts & Bl & Tr & Warm & Gr & ND & Bounds).
destruct Cat as(hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & SX & IndexName & IndexWidth & IndexOrder & IndexReady & IndexApart & IndexBuf & IndexCatalog & Floor & Bound & Regions & Reads).
assert(hs=hp)by(unfold Yo in Hs,H;rewrite H in Hs;now injection Hs);subst hs.
destruct(Prot hp old fresh st H Block Tx(fun q J=>proj1(proj1 Group q J))Nx Rst)as(SOrder & SApart & SBuf).
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
assert(OS:old=os).
{ apply(Yg8 s hp hp bs _ _ _ Block Bl);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_introl I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
assert(FS:fresh=fs).
{ apply(Yg8 s hp hp tx _ _ _ Tx Tr);intros q I;[apply(proj1(proj1 Group q(in_or_app _ _ _(or_intror I))))|apply(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I))))))]. }
subst os fs.
rewrite map_app in ND;pose proof(NoDup_app_remove_r _ _ ND)as Unique.
set(extended:=fun b len=>owns b len \/YV index b len \/YV st b len).
assert(WithIndex:YcS s hp extended(old++fresh)).
{ split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Rdy & Apart);split;[exact Rdy|intros b len p bytes[O|[Ix|Ix]]Part].
- exact(proj2(proj1 Gr r(in_or_app _ _ _(or_introl I)))b len p bytes O Part).
- pose proof(IndexApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YS in *;tauto.
- pose proof(SApart p bytes b len ltac:(right;right;exists r;exact(conj I Part))Ix);unfold YS in *;tauto. }
assert(ExtBounds:forall b len,extended b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp).
{ intros b len[O|[Part|Part]];[exact(Bounds b len O)| |].
- destruct IndexReady as(L & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live L Wide b len Part).
- destruct Rst as(L & W & Wide & Live);exact(YgU _ _ _ _ _ _ Live L Wide b len Part). }
destruct(Ye9B s bs tx dst old fresh Block Tx Slot)as(front & item & post & ListEq & Di & WhichItem & Replace).
set(peers:=front++post).
assert(Item:List.In item(old++fresh))by(rewrite ListEq;apply in_elt).
pose proof(proj1(proj1 Group item Item))as RR.
pose proof(Yhpt s hp owns extended item key(fun b len Own=>or_introl Own)(Supported hp item H ltac:(congruence)RR))as JK.
pose proof Unique as Unique0;rewrite map_app in Unique0;apply NoDup_app_remove_l in Unique0.
rewrite ListEq in WithIndex,Unique,SX.
assert(Ne:forall q,List.In q peers ->Yv item<>Yv q).
{ intros q I E;rewrite map_app in Unique;cbn[map]in Unique;apply(List.NoDup_remove_2(map Yv front)(map Yv post)(Yv item)Unique);rewrite <-map_app,E;apply in_map;exact I. }
pose proof(fun r=>proj2(middle_members front post item r))as Incl.
destruct(Ygm4 s t hp extended item peers key value directory parts records zones ret M ltac:(congruence)Key Value JK Ne ExtBounds Dir Al Limit(Strong item Item WhichItem)
(Yz2 s hp extended _ _ Incl WithIndex)(fun r I=>SX r(Incl r I))Run)
as(top & arrays & P & Align & Span & FinalDir & Growth & New & GrNew & SepNew & ReadCells & Keep).
set(more:=Yvu parts hp top)in *.
set(new:=Ydt item arrays)in *.
destruct(Replace arrays)as(oldNew & freshNew & NewList & Bind & FromOld).
fold new in NewList,FromOld.
assert(InclNew:forall r,List.In r(oldNew++freshNew) ->List.In r(new::peers))by(intros r I;rewrite NewList in I;exact(proj1(middle_members _ _ _ _)I)).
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
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_introl Seg)))Cell). }
assert(St:Yay t top st).
{ destruct Rst as(L & Wd & Wide & Live);split;[exact L|split;[exact Wd|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)Wd eq_refl Dom Byte).
intros b len a Seg Cell;exact(Keep b len a(or_introl(or_intror(or_intror Seg)))Cell). }
assert(Nt:FLOOKUP(globals t)(Yae true)=Some(ValWord(Yv st))).
{ rewrite(YbD(Yae true)_(Ybw _ 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Bot:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r In;apply in_app_or in In as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(Bft:List.Forall2(YaP t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
destruct(Bind t Bot Bft)as[BoN TxN].
split.
2:{ split;[|exists top,st;exact(conj P(conj Nt(conj St Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya6 t hp' top ix st(YaO t hp' ix I')(YaO t top st St));rewrite Nt in G';now injection G').
subst ix.
assert(old'=oldNew)by(apply(Yg8 t hp' top bs _ _ _ B' BoN);intros q I;[apply R';apply in_or_app;now left|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_introl I))))]).
assert(fresh'=freshNew)by(apply(Yg8 t hp' top tx _ _ _ T' TxN);intros q I;[apply R';apply in_or_app;now right|apply(proj1(proj1 WideGroup q(in_or_app _ _ _(or_intror I))))]).
subst old' fresh';split;[exact SOrder|split;[|exact SBuf]].
intros b len p bytes[Prefix|[TxPart|(r & I & R)]]Part.
- exact(SApart b len p bytes(or_introl Prefix)Part).
- exact(SApart b len p bytes(or_intror(or_introl TxPart))Part).
- pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_intror Part))R);unfold YS in *;tauto. }
exists top,more,records,zones,oldNew,freshNew,index.
split;[exact P|split;[exact FinalDir|split;[exact BoN|split;[exact TxN|]]]].
split.
* split;[|exact(proj2 WideGroup)];intros r I;destruct(proj1 WideGroup r I)as(Ready & Apart).
exact(conj Ready(fun b len p bytes O R=>Apart b len p bytes(or_introl(Reg b len O))R)).
* split.
-- intros r I Which;destruct(InclNew r I)as[<-|PeerR].
{ exact New. }
assert(OldPeer:List.In r(old++fresh))by(rewrite ListEq;apply Incl;now right).
assert(Orig:List.In r old \/exists i,List.In i[8;24;40;56] /\Yj s tx i=Word(Yv r)).
{ destruct Which as[OldR|(i & Off & SlotAfter)].
- destruct(FromOld r OldR)as[->|OldIn];[exfalso;exact(Ne new PeerR eq_refl)|now left].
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
** pose proof(proj2(proj1 WideGroup r I)p bytes b len(or_intror(or_introl Part))R);unfold YS in *;tauto.
++ split;[exact IndexBuf|split;[exact(YXd s t hp top directory parts records zones index index Dir IndexCatalog Ix eq_refl(or_introl eq_refl))|split;[exact Floor|split;[lia|split]]]].
** assert(Ext:forall b len,Ycr parts records zones b len ->Ycr more records zones b len).
{ intros b len((p & size & Cover & L & R) & Separated);split;[exists p,size;split;[exact(proj1 Growth p size Cover)|lia]|exact Separated]. }
destruct Regions as(B & T & C & K & S0).
exact(conj(Ext _ _ B)(conj(Ext _ _ T)(conj(Ext _ _ C)(conj(Ext _ _ K)(Ext _ _ S0))))).
** refine(Yacm s t hp top directory parts more records zones(w2n fence)index Dir Reads _ IndexName(YA5 s t ret M Run(Yae false)ltac:(cbn;tauto))IndexReady Ix).
intros b len Piece a C;exact(ReadCells b len a Piece C).
Qed.
End QcYE.

Module QaV5.
Import Qbb7 QaMV Qa5r Qan.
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
Import QdV QaA Qtj Qa9x QcYE QaUw Qbh6 Qpa Qas QY QT QU QbC QZ Qb5 QaI QQ QlT Qn5 Qbn Qac QN Qaq Qar QwS QaO QfG Qad Qeu QaT Qcd.
Import Qa5t QlY Qsk.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Yft5 {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
YagF s bs tx tab ->
YaLm s(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Pair & (Warm0 & Fields) & Old)Slot Target T K V Run.
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
set(reg:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
destruct(YjCH s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop tab key value ret owns
(fun b len O=>O)M Pair Slot Target T K V Run)as(After & Words).
pose proof(proj1 Pair)as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
pose proof(w2n_lt hp)as Hdim.
split;[exact After|].
split.
+ split.
* apply(YqU s t msg ltac:(lia));[|exact Warm0].
intros x A;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YA in *;lia].
* apply(Yhg s t tx Fields).
intros q J;pose proof(Yazd q J);unfold Yj;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YA;rewrite Yq by lia;lia.
+ intros x E.
assert(C:forall b len,Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as P.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Ybeb head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b & len & Rg & Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
Qed.


Theorem YbUm {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->
YagF s bs tx tab ->
mark_key s tab key ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M Before Slot Mark.
exact(Yft5 head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first tab key value ret M Before Slot(YaaE s _ tab key Mark)).
Qed.

Lemma Yhk3 {F}phase(s:state 64 F)tx key hp:
Yo s hp ->aligned 3 hp ->account_key_phase phase s tx key ->
exists tab,Yaj s tx 8 tab /\mark_key s tab key.
Proof.
intros Hp Al[((h & r & H & Slot & R & W) & Hi & Fit)|(h & r & H & Slot & R & W & Q)];
exists(Yv r);split;[exact Slot| |exact Slot|];exists h,r;refine(conj H(conj eq_refl(conj R _))).
- left;rewrite W;auto.
- unfold Yo in Hp,H;rewrite Hp in H;injection H as <-.
exact(Ya7R phase s hp r key R Al Q).
Qed.

Theorem YftB {F}phase(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first name key:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->account_key_phase phase s tx key ->Ya s(strlit name)key ->
evaluate(YdR 8 name,s)=(None,t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & _ & Ts & _).
destruct(Yhk3 phase s tx key hp H A Ready)as(tab & Slot & Target).
destruct(YkP s t 8 name tx tab key(proj1 M)Ts Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 8=Word tab)by(change(Yj(Yl en)tx 8=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & R & Row & Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj R(conj(YhL s en h r Entry Row)Q)). }
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(YbUm head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key(n2w 1)ret Me Pre(or_intror(ex_intro _(Build_record_table 8 20 24 32)(conj(or_introl eq_refl)(conj(or_introl eq_refl)SlotE))))TargetE T Key V Body).
Qed.

Lemma Ybn9 {F}(s:state 64 F)bs key hp:
Yo s hp ->aligned 3 hp ->YeJ s bs key ->
exists tab,Yaj s bs 72 tab /\mark_key s tab key.
Proof.
intros Hp Al[((h & r & H & Slot & R & W) & Hi & Fit)|(h & r & H & Slot & R & W & Q)];
exists(Yv r);split;[exact Slot| |exact Slot|];exists h,r;refine(conj H(conj eq_refl(conj R _))).
- left;rewrite W;auto.
- unfold Yo in Hp,H;rewrite Hp in H;injection H as <-.
exact(Ya7R true s hp r key R Al Q).
Qed.

Theorem YftG {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key result:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->G t.
Proof.
intros G M Before Ready K Run.
pose proof(proj1(proj1 Before))as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & Bs & _).
destruct(Ybn9 s bs key hp H A Ready)as(tab & Slot & Target).
destruct(Yoj s t bs tab result(proj1 M)Bs Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & R & Row & Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj R(conj(YhL s en h r Entry Row)Q)). }
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(YbUm head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key(n2w 1)ret Me Pre(or_introl SlotE)TargetE T Key V Body).
Qed.
End QaV5.

Module QdrG.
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
Import QdV Qtj Qa9x QaUw Qbh6 Qpa QaV5 QY QU QrT QQ Qac QN Qar QaO Qad Qcd.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YhHL {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->YfC s tx key ->Ya s(strlit "k")key ->
evaluate(YdR 40 "k",s)=(None,t) ->G t.
Proof.
intros G M Before(h & item & P & Slot & Tr & Width & Bound)K Run.
pose proof(proj1(proj1 Before))as(hp & os & fs & ws & H & A & _ & _ & _ & _ & _ & _ & _ & Ts & _).
assert(h=hp)by(unfold Yo in H,P;rewrite H in P;now injection P);subst h.
set(tab:=Yv item)in *.
assert(Target:mark_key s tab key).
{ exists hp,item;split;[exact H|split;[reflexivity|split;[exact Tr|]]].
apply(Ya7R true s hp item key Tr A).
left;rewrite Width;fold tab;lia. }
destruct(YkP s t 40 "k" tx tab key(proj1 M)Ts Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 40=Word tab)by(change(Yj(Yl en)tx 40=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & Ptr & R & Row & Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj R(conj(YhL s en h r Entry Row)Q)). }
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Entry Before)as Pre.
apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop fin t Exit).
exact(YbUm head en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
tab key(n2w 1)ret Me Pre(or_intror(ex_intro _(Build_record_table 40 52 56 8)(conj(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))(conj(or_intror(or_intror(or_introl eq_refl)))SlotE))))TargetE T Key V Body).
Qed.
End QdrG.

Module Qbzv.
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
Import QdV QaA Qbpm QaV2 Qas QY QT QU Qqa QZ QQ Qn5 QfY Qac QaG QN Qaq QaO Qad Qvr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Section Effects.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variable builder:Qas.builder_region.
Variables msg fence first:word 64.
Local Abbreviation RM:=(fun x:state 64 F=>Yak x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation owns:=(YR bs pl rows n bo arr tx log builder fence first).

Definition Yaov(s t:state 64 F):Prop:=
RM t /\memaddrs t=memaddrs s /\be t=be s /\
(forall off,List.In off[16;32;48;64] ->Yj t tx off=Yj s tx off) /\
forall hp,Yo s hp ->YagJ s t tx hp.

Lemma YbwF(s u t:state 64 F):Yaov s u ->Yaov u t ->Yaov s t.
Proof.
intros(R & D & B & Slots & P)(T & Dt & Bt & St & Q).
refine(conj T(conj(eq_trans Dt D)(conj(eq_trans Bt B)(conj(fun i I=>eq_trans(St i I)(Slots i I))_)))).
pose proof R as(h & _ & _ & _ & H & _).
intros hp Ptr;exact(YjKS s u t bs pl rows n bo arr tx log builder msg fence first hp h(P hp Ptr)D B Slots R H(Q h H)).
Qed.

Lemma YaQw(s t:state 64 F):RM s ->Yl t=Yl s ->Yaov s t.
Proof.
intros R E.
refine(conj(Ycd s t _ _ _ _ _ _ _ _ _ _ _ _ E R)
(conj(f_equal(@memaddrs 64 F)E)(conj(f_equal(@be 64 F)E)(conj _ _)))).
- intros i _;exact(f_equal(fun x=>Yj x tx i)E).
- intros hp _ off r _ _ _ b len a _ _;exact(f_equal(fun x=>memory x a)E).
Qed.

Lemma Yc3g(s t:state 64 F):RM s ->RM t ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,YA tx 72 a ->memory t a=memory s a) ->
(forall hp,Yo s hp ->YagJ s t tx hp) ->Yaov s t.
Proof.
intros(h & _ & _ & _ & _ & _ & _ & _ & F0 & F1 & F2 & F3 & _)R D B Keep Step.
refine(conj R(conj D(conj B(conj _ Step)))).
pose proof(w2n_lt h);intros i I;unfold Yj;apply Keep;unfold YA.
destruct I as[<-|[<-|[<-|[<-|[]]]]];rewrite Yq by lia;lia.
Qed.

Lemma YcwZ(s t:state 64 F)hp:RM s ->RM t ->Yo s hp ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yaov s t.
Proof.
intros R T H D B Keep.
apply(Yc3g s t R T D B).
- destruct R as(q & _ & _ & _ & P & _ & _ & A & C & E & G & J & _).
pose proof(Yc7 s hp q H P)as Eq;subst q.
intros a L;unfold YA in L;apply Keep;lia.
- intros q P;pose proof(Yc7 s hp q H P)as Eq;subst q.
exact(YjKT s t bs pl rows n bo arr tx log builder msg fence first hp R H Keep).
Qed.

Lemma Ycw0 phase(s t:state 64 F)key:
RM s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(YdR 8 "addr",s)=(None,t) ->
Yaov s t /\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Phase M A Run.
destruct(account_mark_step phase s t bs pl rows n bo arr tx log builder msg fence first key R Phase M A Run)as(T & K).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
split;[apply(Yc3g s t R T D B)|exact K].
- intro addr;exact(YaCP s t bs tx msg fence first owns(Build_record_table 8 20 24 32)"addr" key R
(or_introl eq_refl)M A Run tx 72 addr(or_introl(or_intror(conj eq_refl eq_refl)))).
- intros hp;exact(YcEr s t bs tx msg fence first owns hp(Build_record_table 8 20 24 32)"addr" key R
(or_introl eq_refl)M A Run(or_introl eq_refl)).
Qed.

Lemma YeUT(s t:state 64 F)ret:
RM s ->RM t ->mapped s ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Yaov s t.
Proof.
intros R T M Run.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
apply(Yc3g s t R T D B).
- intro addr;exact(YbhX s t bs tx msg fence first owns ret R M Run tx 72 addr
(or_introl(or_intror(conj eq_refl eq_refl)))).
- intros hp;exact(YdjQ s t bs tx msg fence first owns hp ret R M Run).
Qed.
End Effects.
End Qbzv.

Module QaAn.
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
Import QdV QaB Qtj Qbzv Qpa QaV5 Qcp Qas QT QU QQ Qsk Qn5 QKg Q0P Qab Qip QJ Qac QaG QaR QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Section Account.
Context {F:Type}.
Variables bs pl rows n bo arr tx log:word 64.
Variables buf cell dir msg fence first:word 64.
Variable floor:N.
Variables packet stop:word 64.
Variable head:state 64 F.
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Move:=Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let RM:=fun x:state 64 F=>Yak x bs pl rows n bo arr tx log builder msg fence first.
Lemma Yjx(s:state 64 F):G s ->RM s.
Proof.
intros A;exact(Ypw s bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 A))).
Qed.

Variables(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Hypothesis Witness:forall en t v,reached root start after_block_read en ->G en ->
evaluate(after_block_read,en)=(Some(panSem.Return v),t) ->G t.

Lemma YhV2(s t:state 64 F)key ret:
reached root start block_lookup_tail s ->G s ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Visit Tables Phase Addr Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YoL _ _ s t key ret Visit(proj1 Ms)Addr Run)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & Key & Write & Next & _ & AtWitness & Read & Exit)].
- exact(Move s t Frame Tables).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Ms).
pose proof(Move s mark Entry Tables)as Start.
pose proof(YftG head mark marked bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first key value
Mm Start(YhW s mark bs key Entry Phase)Key Write)as W.
exact(Move done_ t Exit(Witness before done_ ret AtWitness(Move marked before Next W)Read)).
Qed.

Lemma YfAD(s t:state 64 F)key ret:
reached root start(Yh guestFn_get_account_optional)s ->G s ->
account_key_phase true s tx key ->YeJ s bs key ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Visit State Phase Block Addr Run.
pose proof(Yjx s State)as Tables.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
set(tail:=Ymp(Yh guestFn_get_account_optional)).
destruct(YaB(YdR 8 "addr")tail s t ret eq_refl Run)as(u & Mark & Tail).
destruct(Ycw0 bs pl rows n bo arr tx log builder msg fence first true s u key Tables Phase Ms Addr Mark)as(A & PhaseU).
pose proof(YftB true head s u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
"addr" key Ms State Phase Addr Mark)as Gu.
pose proof(proj1 A)as Ru.
pose proof(YX0 s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YCw s u key Addr Mark)as Au.
destruct(Yxt _ _ u t key ret AtTail(proj1 Mu)Au Tail)
as[Same|(mark & marked & last & value & AddrM & Entry & MarkM & AtBlock & Read & Exit)].
- exact(Move u t Same Gu).
- assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Mu).
pose proof(Move u mark Entry Gu)as B.
pose proof(Yjx mark B)as Rm.
pose proof(YftB false head mark marked bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
"addr" key Mm B(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))AddrM MarkM)as C.
pose proof(YX0 mark marked bs pl rows n bo arr tx log builder msg fence first key
Rm(YhW u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
pose proof(YhV2 marked last key value AtBlock C BlockZ
(YCw mark marked key AddrM MarkM)Read)as D.
exact(Move last t Exit D).
Qed.
End Account.
End QaAn.

Module QaLP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QdV Qf8 Qbe QaB QdrG Qbpl QPb QaAn Qtj Qpa QY QT QU Qbd Qdl QZ Qbg QLH QrT QQ QtA QcQ QlT Qbc Qat Qab QbD Qag Q1r QWI QN Qaz Qeu Qam Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.

Section Getter.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let kb:=YE bs.

Lemma YV6(s t:state 64 F):
mapped s ->G s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n kb)52 ->G t.
Proof.
intros M Before PL Lo Hi L O BA Low Glo D B W.
pose proof Before as(Pair & (Warm & Fields) & Early).
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)as RM.
pose proof RM as(hp & os & fs & ws & H & A & Max & BT & TF & FM & MF & FH & _).
split.
- refine(YbUj s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ kb 52
M Pair RM Low ltac:(lia)L ltac:(lia)ltac:(right;lia)_ Glo D B W).
exists kb,64;split;[left;apply active_key_region|lia].
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+ split.
* apply(YqU s t msg ltac:(lia));[intros a[Start Limit];apply W;lia|exact Warm].
* apply(Yhg s t tx Fields);intros spec I;pose proof(YBv spec I).
unfold Yj;apply W;rewrite Yq by lia;lia.
+ intros a E;rewrite <-(Early a E);apply W.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
Qed.

Lemma YL4(s t:state 64 F):mapped s ->Yk5 s t ->G s ->G t.
Proof.
intros M(Eq & D & B & W).
apply(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s t M D B);
[intros;now rewrite Eq|now rewrite Eq|exact W].
Qed.

Theorem YftI(s t:state 64 F)ret:
G s ->YfC s tx kb ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n kb ->w2n kb+64<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord kb) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros Prefix Cache PL Lo Hi After O BA Low M Buf Run.
pose proof(proj1(proj1 Prefix))as(hp & _ & _ & _ & Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _).
assert(Floor:w2n kb+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(YL4 s t M _ Prefix).
exact(conj(f_equal snd Data)(conj D(conj B(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Pre:G en).
{ refine(YL4 s en M _ Prefix).
exact(conj Ge(conj De(conj Be(fun c _=>f_equal(fun m=>m c)(f_equal fst Before))))). }
assert(Ce:YfC en tx kb)by(apply(Yxr s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord kb))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord kb));rewrite Ge;exact Buf).
pose proof(YPT entry z kb(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=kb)by(now injection Id).
destruct(Yjn entry z kb(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz & Around).
pose proof(YV6 entry z Me(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en entry eq_refl Pre)PL Lo Hi After O BA Low Gz
(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfC entry tx kb)by(exact(Yxr en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YaCc entry z tx kb Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")kb)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfC u tx kb)by(exact(Yxr z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YhHL head u mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first kb Mu
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z u eq_refl Ck)Cu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(YL4 mid t Mm _ Imid).
exact(conj(f_equal snd All)(conj D(conj B(fun c _=>f_equal(fun m=>m c)(f_equal fst All))))).
Qed.
End Getter.
End QaLP.

Module QdrH.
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
Theorem Yjk3 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor ceiling hp top:
mapped s ->YEc s bs pl rows n bo arr tx log buf cell dir floor ceiling ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->w2n tx+72<=w2n hp ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n arr+128 ->w2n log+YH<=floor ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
FLOOKUP(globals t)(Yae false)=FLOOKUP(globals s)(Yae false) ->
memaddrs t=memaddrs s ->be t=be s ->YwP s t hp log ->
YEc t bs pl rows n bo arr tx log buf cell dir floor ceiling.
Proof.
intros M(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads)
Ptr Stop Grow TxEnd Before After IdxLo FloorLo Accounts K Dom Byte Write.
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as <-.
set(reg:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx)in *.
assert(Own:reg log YH)by(left;right;right;right;left;right;split;reflexivity).
assert(RowWords:forall r,List.In r(old++fresh) ->forall b len a,YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r I b len a Seg[L U];destruct(proj1 Group r I)as((Base & W & Wide & Live) & Far).
destruct(Ycu s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
specialize(Far log YH b len Own Seg);unfold YS in Far;apply Write;lia. }
assert(Parts:forall b len,Yea s hp dir parts records zones b len ->forall a,YA b len a ->memory t a=memory s a).
{ intros b len Piece a[L U];pose proof Dir as(_ & _ & _ & _ & _ & Cat).
pose proof(Yun s hp dir parts records zones floor Cat Floor b len Piece).
destruct(YmL s hp dir parts records zones Dir b len Piece)as(_ & _ & End);apply Write;lia. }
assert(Ix:Yay t top index).
{ destruct Ready as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes index)_ Live Grow W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Yc1 s hp index b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
exists top,parts,records,zones,old,fresh,index;split;[exact Stop|split].
- exact(YoN s t hp top dir parts parts records zones Dir M Dom Byte Stop Grow(or_introl eq_refl)Accounts Parts).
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
exact(Yacm s t hp top dir parts parts records zones ceiling index Dir Reads Parts Name K Ready Ix).
Qed.
End QdrH.

Module QbSY.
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
Import Qbx QaJM Qbb QbM Qcq QaD Qge QdrH QQ QbW Q81 Qbf QaG Qaq Qar QwS Qad Qa4 Qbm QaT Qcb Qae.
Open Scope N_scope.

Import alignment.
Theorem YbUi {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top:
mapped s ->YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns s ->
Yo s hp ->Yo t top ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n arr+128 ->w2n log+YH<=floor ->owns log YH ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->
(forall flag,FLOOKUP(globals t)(Yae flag)=FLOOKUP(globals s)(Yae flag)) ->
memaddrs t=memaddrs s ->be t=be s ->YwP s t hp log ->
YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns t.
Proof.
intros M(Rt & Cat & P & h & st & H & Nx & Rst & Upper)Ptr Stop Al Span Before After IdxLo FloorLo Own BG TG Accounts Names Dom Byte Write.
split;[exact(YU5 s t bs tx msg fence first hp top owns log Rt Ptr Stop Al Span Before After Own BG TG Dom Byte Write)|].
destruct Rt as(h0 & old & fresh & warm & H0 & _ & _ & _ & TxFit & FM & MF & FH & _ & _ & B & T & _ & Gr & _).
pose proof(eq_trans(eq_sym Ptr)H0)as E0;injection E0 as <-.
pose proof(eq_trans(eq_sym Ptr)H)as E;injection E as <-.
split;[exact(Yjk3 s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top M Cat Ptr Stop
(proj1 Span)ltac:(lia)Before After IdxLo FloorLo Accounts(Names false)Dom Byte Write)|].
assert(Ready:forall r,List.In r(old++fresh) ->Ybb s hp r).
{ intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))). }
pose proof(proj1(P hp old fresh st Ptr B T Ready Nx Rst))as IxLow.
assert(RstV:Yay t top st).
{ destruct Rst as(Base & W & Wide & Live);split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes st)_ Live(proj1 Span)W eq_refl Dom Byte).
intros b len a Seg[L U];destruct(Yc1 s hp st b len(conj Base(conj W(conj Wide Live)))Seg);apply Write;lia. }
split;[|exists top,st;rewrite Names;exact(conj Stop(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya6 t hp' top ix st(YaO t hp' ix I')(YaO t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
pose proof(Yki s t hp top owns _ Gr(proj1 Span)Dom Byte)as Frame.
assert(Rv:forall r,List.In r(old++fresh) ->Ybb t top r).
{ assert(Keep:forall r b len a,List.In r((old++fresh)++warm) ->YV r b len ->YA b len a ->memory t a=memory s a).
{ intros r b len a I Seg[L U];destruct(proj1 Gr r I)as((Base & W & Wide & Live) & Far).
destruct(Ycu s hp _ _ _ _ Live Base Wide b len Seg)as(_ & _ & End).
specialize(Far log YH b len Own Seg);unfold YS in Far;apply Write;lia. }
intros r I;exact(proj1(proj1(Frame Keep)r(in_or_app _ _ _(or_introl I)))). }
assert(old'=old).
{ apply(Yr0 t hp' top bs _ old' old B');[|intros r I;apply R';apply in_or_app;now left|intros r I;apply Rv;apply in_or_app;now left].
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(fresh'=fresh).
{ apply(Yr0 t hp' top tx _ fresh' fresh T');[|intros r I;apply R';apply in_or_app;now right|intros r I;apply Rv;apply in_or_app;now right].
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a[L U];apply Write;lia]|exact T].
intros spec I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
subst old' fresh';exact(P hp old fresh st Ptr B T Ready Nx Rst).
Qed.
End QbSY.

Module QdrI.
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
Import QaA QaJM Qbb QbM Qas QY QT Qa2 QU QcFs QmM QbC Qb5 QnD QQ Qgr QcFr Qa9 Qbn QbW QME Qbls Qjo Qk2 Qe0 QaG QzM QN Qaq Qar QwS QaO Qad Qa4 Qbm QaT Qcd Qcb.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YhHO {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first spec tab ret:
let G:=YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor
(Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in
mapped s ->G s ->
List.In spec tx_rows ->~List.In(record_offset spec)[8;24;40;56] ->Yj s tx(record_offset spec)=Word tab ->
(exists h row,Yo s h /\Yv row=tab /\YaM s h row) ->
Ya s(strlit "t")tab ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros G M(Tables & Cat & Prot & hs & st & Hs & Nx & Rst & Upper)Spec Mut Slot(hq & row & Hq & Erow & Trunc)Arg Run.
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
set(reg:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx).
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(Links:ret=ValWord(n2w 1) ->forall hp r,Yo s hp ->YaP s tx spec r ->Ybb s hp r ->YCd s r).
{ intros _ hp r _((_ & At) & _)Ready;rewrite Slot in At.
assert(r=row)by(apply(Ya6 s hp hq r row Ready(proj1 Trunc));congruence).
subst r;exact(proj2 Trunc). }
destruct(YbxN s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first transaction_fields spec tab ret owns Cover Tables Spec Slot M Arg Run Links)as(After & Words & _).

destruct Tables as(hp & os & fs & ws & Hp & Align & Lim & BsEnd & TxEnd & Fence & Msg & Top & Bs & Ts & Bl & Tr & Warm & Gr & Unique & Bounds).
destruct Cat as(h & parts & records & zones & old & fresh & index & H & Dir & B & T & Group & Strong & Sep & Name & Width & Start & Ready & Apart & Scratch & Safe & Floor & Bound & Regions & Reads).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
assert(OS:os=old).
{ apply(YuV s hp hp bs _ os old Bl B);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
assert(FS:fs=fresh).
{ apply(YuV s hp hp tx _ fs fresh Tr T);intros q I.
- exact(proj1(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))). }
subst os fs;rewrite map_app in Unique;apply NoDup_app_remove_r in Unique.
destruct(Ybg s tx _ _ spec T Spec)as(pre & r & post & Eq & Bind).
assert(R:List.In r fresh)by(rewrite Eq;apply in_or_app;right;now left).
pose proof(in_or_app old fresh r(or_intror R))as I.
pose proof(proj1(proj1 Group r I))as Live.
pose proof Bind as((_ & At) & _);rewrite Slot in At;injection At as Addr.
assert(ArgR:Ya s(strlit "t")(Yv r))by(congruence).
destruct(Yens s t hp dir parts records zones r index bs tx(old++fresh)(w2n fence)ret M Dir Reads(Sep r I)I Name Ready Apart Live ArgR Run)
as(DirT & IxT & NameT & ReadsT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Fit:w2n tx+72<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(New:YWK t hp(Yv r)(Yas r)(table_stride r)(table_arrays_at r)).
{ destruct(classical_dec(ret=ValWord(n2w 1)))as[Ok|Miss].
- exact(proj1(Yadt s t hp r ret Live(Links Ok hp r Hp Bind Live)(proj1 M)ArgR Run)).
- pose proof(Ya07 s t ret(proj1 M)Run Miss)as E.
destruct Live as(L & W & Wide & Content);apply(Ylh s t hp hp _ _ _(table_lanes r)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros;now rewrite(f_equal(@memory 64 F)E:memory t=memory s). }
assert(GroupT:YcS t hp reg(old++fresh)).
{ assert(E:old++fresh=(old++pre)++r::post)by(rewrite Eq,<-app_assoc;reflexivity).
rewrite E in Unique,Group|-*.
exact(proj1(Yb9T s t hp reg(old++pre)r post Group Unique Dom Byte(Yu7 s t r hp ret Live(proj1 M)ArgR Run)New)). }

pose proof(w2n_lt hp)as Hdim.
assert(Bot:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(Y1W s t bs _ old 80 Dom ltac:(lia)YcgC);[intros;apply(Words bs 80);[apply Cover;left;left;left;auto|assumption]|exact B]. }
assert(Bft:List.Forall2(YaP t tx)tx_rows fresh).
{ apply(Y1W s t tx _ fresh 72 Dom ltac:(lia)Yazd);[intros;apply(Words tx 72);[apply Cover;left;right;auto|assumption]|exact T]. }
assert(hs=hp)by(unfold Yo in Hs;rewrite Hp in Hs;now injection Hs);subst hs.
pose proof(Prot hp old fresh st Hp B T(fun q J=>proj1(proj1 Group q J))Nx Rst)as(_ & Protect & _).
assert(RstV:Yay t hp st).
{ destruct Rst as(L & W & Wide & Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp hp _ _ _(table_lanes st)_ Content(N.le_refl _)W eq_refl Dom Byte).
intros b len x Seg Within;apply(Yu7 s t r hp ret Live(proj1 M)ArgR Run).
intros(c & k & Hit & Cont).
pose proof(Protect c k b len(or_intror(or_intror(ex_intro _ r(conj I Hit))))Seg).
unfold YS,YA in *;lia. }
assert(Nt:FLOOKUP(globals t)(Yae true)=Some(ValWord(Yv st))).
{ rewrite(YbD(Yae true)_(Ybw _ 10)(Yh guestFn_htab_del)
ltac:(vm_compute;reflexivity)s t _(proj1 M)Run);exact Nx. }
assert(Storage:YjJ t bs tx buf arr).
{ intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya6 t hp' hp ix st(YaO t hp' ix I')(YaO t hp st RstV));rewrite Nt in G';now injection G').
subst ix.
assert(Rv:forall r,List.In r(old++fresh) ->Ybb t hp r)by(intros qq II;exact(proj1(proj1 GroupT qq II))).

assert(Eo:old'=old).
{ refine(eq_sym(Yr0 t hp hp' bs _ old old' Bot B' _ _));[intros qq II;apply Rv;apply in_or_app;now left|intros qq II;apply R';apply in_or_app;now left]. }
assert(Ef:fresh'=fresh).
{ refine(eq_sym(Yr0 t hp hp' tx _ fresh fresh' Bft T' _ _));[intros qq II;apply Rv;apply in_or_app;now right|intros qq II;apply R';apply in_or_app;now right]. }
subst old' fresh'.
exact(Prot hp old fresh st Hp B T(fun r I=>proj1(proj1 Group r I))Nx Rst). }

split;[exact After|split;[|split;[exact Storage|exists hp,st;exact(conj(proj1 DirT)(conj Nt(conj RstV Upper)))]]].
exists hp,parts,records,zones,old,fresh,index.
refine(conj(proj1 DirT)(conj DirT(conj Bot(conj Bft(conj GroupT(conj _ _)))))).
+ exact(YeKB s t hp tx old fresh reg r spec ret Group Unique T R Spec Bind Mut Strong(or_intror(conj eq_refl eq_refl))Fit(proj1 M)ArgR Run).
+ exact(conj Sep(conj NameT(conj Width(conj Start(conj IxT(conj Apart(conj Scratch(conj Safe(conj Floor(conj Bound(conj Regions ReadsT))))))))))).
Qed.
End QdrI.

Module QdrJ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbSY QaJM Qas QY QbC QJ7 Qqa QZ QaD Qge Qj8 QQ Qbn Qim QazE QN Qaq Qar Qad QeE Qcd Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YhjH {F}(s en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp top nj rn tab:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let G:=YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns in
mapped s ->G s ->Yo s hp ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n arr+128 ->w2n log+YH<=floor ->
Yte s tx log ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->Yj s tx 64=Word tab ->
globals en=(globals s |+(strlit "heap_ptr",ValWord top))|+(strlit "journal_n",ValWord nj) ->
memaddrs en=memaddrs s ->be en=be s ->YPn s en hp top log ->
G en /\Yo en top /\Yj en tx 64=Word tab /\exists r,Yv r=tab /\YaM en top r.
Proof.
intros owns G M P H Al Span Before After IdxLo FloorLo O N Slot Ge De Be Jf.
pose proof(proj1 P)as(h & _ & _ & _ & Ptr & _ & _ & _ & TxEnd & FM & MF & FH & _).
pose proof(Yc7 s hp h H Ptr)as Eq;subst h.
assert(Own:owns log YH)by(left;left;left;unfold Ybp;right;right;right;left;right;split;reflexivity).
assert(Hen:Yo en top).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->k<>strlit "journal_n" ->FLOOKUP(globals en)k=FLOOKUP(globals s)k).
{ intros k A B;rewrite Ge,!FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
split.
- refine(YbUi s en bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp top
M P H Hen Al Span Before After IdxLo FloorLo Own _ _ _ _ De Be(fun a Bound=>Jf a(or_introl Bound))).
+ apply Keys;discriminate.
+ apply Keys;discriminate.
+ apply Keys;discriminate.
+ intros[];apply Keys;discriminate.
- split;[exact Hen|split].
+ unfold Yj;rewrite Jf;[exact Slot|left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia|rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
+ destruct(O hp rn H N 64 ltac:(cbn;tauto))as(r & Sr & Tr & Far & _).
rewrite Slot in Sr;injection Sr as A;exists r;split;[symmetry;exact A|].
apply(YVi en hp top r);[|exact(proj1 Span)].
apply(Yed s en hp r Tr De Be).
intros b len a Seg C.
pose proof(Yil s hp r b len Tr Seg).
pose proof(Far log YH b len(conj eq_refl eq_refl)Seg).
apply Jf;unfold YA,YS in *;lia.
Qed.
End QdrJ.

Module QcsR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QaA QaJM QcXP QTB Qas QY QT QU QbC QZ Qb5 QQ Qbn QbW Qac0 QaR Qaq Qar Qaz QaO Qad Qcd.
Open Scope N_scope.
Import alignment.

Local Abbreviation setter := (Yh guestFn_htab_set).
Lemma Yddd {F}(s:state 64 F)bs tx msg fence first owns tab hp r:
YZ s bs tx msg fence first owns ->owns(YE bs)64 ->
Yj s tx 64=Word tab ->Yo s hp ->Yv r=tab ->YaM s hp r ->
undo_key s tab(YE bs).
Proof.
intros(h & old & fresh & warm & Ptr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Gr & _ & Bounds)
Buf Slot H E Tr.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
destruct(YCD _ _ _ 7%nat(Build_record_table 64 52 56 8)Tx eq_refl)as(q & AtQ & (_ & Val) & Width & _).
change(Yj s tx 64=Word(Yv q))in Val;rewrite Slot in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(Eq:r=q)by(eapply(Ya6 s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Gr q Iq))|congruence]).
subst q;change(Yas r=52)in Width.
exists hp,r;refine(conj H(conj E(conj Tr _))).
pose proof(proj2(proj2(Bounds _ _ Buf)))as End.
set(k:=YE bs)in *.
assert(Al:aligned 3 k)by(unfold k;apply aligned_align).
assert(Adr:w2n(k+n2w 64)%w=w2n k+64)by(rewrite Yq by(pose proof(w2n_lt hp);lia);reflexivity).
exists(k+n2w 64)%w;split;[exact Al|split].
- apply aligned_iff in Al;apply aligned_iff;change(w2n k mod 8=0)in Al.
change(w2n(k+n2w 64)%w mod 8=0);rewrite Adr,N.add_mod by discriminate;rewrite Al;reflexivity.
- split;[lia|split;[lia|]].
intros b len Seg;rewrite Adr;exact(proj2(proj1 Gr r Iq)k 64 b len Buf Seg).
Qed.
Theorem YhIH {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop dst value ret hp r(owns:word 64->N->Prop):
let regular:=Yda(Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx in
let base:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
(forall b len,base b len ->owns b len) ->
mapped s ->YB7 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns s ->
Yo s hp ->Yv r=dst ->YaM s hp r ->Yj s tx 64=Word dst ->
Ya s(strlit "t")dst ->Ya s(strlit "key")(YE bs) ->Ya s(strlit "value")value ->evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YB7 bs pl rows n bo arr tx log buf cell directory msg fence first floor owns t /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros regular base Cover M Pair Hp Addr Tr Slot T K V Run.
assert(Buf:owns(YE bs)64).
{ apply Cover;left;left;left;unfold Ybp;right;right;right;left;left;left;split;reflexivity. }
exact(YlFo s t bs pl rows n bo arr tx log buf cell directory floor msg fence first packet stop
(Build_record_table 64 52 56 8)dst(YE bs)value ret owns Cover M Pair
ltac:(cbn;auto 10)ltac:(cbn;intuition discriminate)
(Yddd s bs tx msg fence first owns dst hp r(proj1 Pair)Buf Slot Hp Addr Tr)Slot T K V Run).
Qed.
End QcsR.

Module QdrK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QbSY QaJM QdrI QdrJ QcsR Qas QY QT QU QbC Qp7 QaD QQ Qab Qbn QJ QaJQ Qie QN QG Qaz QaO Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YlCg {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop
rowfloor kbuf address lo L tab ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let G:=YB7 bs pl rows n bo arr tx log buf cell dir msg fence first floor owns in
mapped start ->G s ->Ybs s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n arr+128 ->w2n log+YH<=floor ->
Yj s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->
((exists value,Ya s(strlit "value")value /\reached QG.entry_call start(Yh guestFn_jset)s /\
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/
(reached QG.entry_call start(Yh guestFn_jdel)s /\
evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->G t.
Proof.
intros owns G Ms Pair(prior & (rn & N & _ & D & _ & R & O & _) & _)Before After IdxLo FloorLo Slot T K Cases.
pose proof R as(hp & old & fresh & warm & H & Al & Lim & _).
pose proof D as(_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _).
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value & V & At & Run)|(At & Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YCk QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
destruct(YhjH s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _ rn tab
M Pair H Aln Span Before After IdxLo FloorLo O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
destruct(YhIH en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop tab value rv next r owns
(fun _ _ W=>W)(path_mapped _ _ _ _ Ms AtE)Pen Hen A Tr Se Te Ke Ve Ev)as(Pfin & _).
exact(YaFA fin t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Ft Pfin).
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YaDN QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)
as[Same|(en & fin & rv & next & AtE & Ev & Ft & Te & Ke & Aln & Span & Ge & De & Be & Jf)].
+ injection Same as Mem Glob.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Own:owns log YH)by(left;left;left;unfold Ybp;right;right;right;left;right;split;reflexivity).
refine(YbUi s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp hp
M Pair H _ Al(conj(N.le_refl _)Lim)Before After IdxLo FloorLo Own _ _ _ _ Dom Byte _).
* unfold Yo;rewrite Glob;exact H.
* now rewrite Glob.
* now rewrite Glob.
* now rewrite Glob.
* intros;now rewrite Glob.
* intros a _ _;now rewrite Mem.
+ destruct(YhjH s en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop hp next _ rn tab
M Pair H Aln Span Before After IdxLo FloorLo O N Slot Ge De Be Jf)as(Pen & Hen & Se & r & A & Tr).
apply(YaFA fin t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Ft).
exact(YhHO en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
(Build_record_table 64 52 56 8)tab rv(path_mapped _ _ _ _ Ms AtE)Pen ltac:(cbn;auto 10)ltac:(cbn;intuition discriminate)
Se(ex_intro _ next(ex_intro _ r(conj Hen(conj A Tr))))Te Ev).
Qed.
End QdrK.

Module Qb90.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaA QT QU QbC Qck Qb5 QaD QdL QQ Qab Qbn QJ Qie Qmy Qbf QaG QN Qaq Qar Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem Ygex {F} root(start s t:state 64 F)(r:table_instance)key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L:
let owns:=YR bs pl rows n bo arr tx log builder fence first in
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
YcS s hp owns(L++(old++fresh)++warm) ->List.In r(L++(old++fresh)++warm) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
mapped start ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
reached root start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
forall b len x,owns b len ->YA b len x ->
~(w2n log<=w2n x<w2n log+YH) ->memory t x=memory s x.
Proof.
intros owns Lay Gr Ir Before After Ms J Cap T K V At Run b len x Reg Cell Away.
pose proof(path_mapped _ _ _ _ Ms At)as M.
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n log+YH<=dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YCk root start s t hp log(Yv r)key value ret M H Lim Fit J Cap T K V At Run)
as(en & fin & rv & next & nj & AtE & Ev & Ft & _ & Te & Ke & Ve & Aln & Span & _ & Ge & De & Be & Jf).
set(G:=L++(old++fresh)++warm)in *.
assert(Ol:owns log YH)by(unfold owns,YR,Yag,Yda,Ybp,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c k,YV q c k ->88<=w2n c /\24<=k /\w2n c+k<=w2n hp).
{ intros q I c k Sg;destruct(proj1(proj1 Gr q I))as(Bq & Wq & Wide & Rep);exact(Ycu s hp _ _ _ _ Rep Bq Wide c k Sg). }
assert(SegKeep:forall q c k y,List.In q G ->YV q c k ->YA c k y ->memory en y=memory s y).
{ intros q c k y I Sg Cy;destruct(Rq q I c k Sg)as(L1 & L2 & L3).
pose proof(proj2(proj1 Gr q I)log YH c k Ol Sg)as Sp.
apply Jf;unfold YA,YS in *;lia. }
assert(Gen:YcS en next owns G).
{ apply(Yki s en hp next owns G Gr(proj1 Span)De Be).
intros q c k y I Sg Cy;exact(SegKeep q c k y I Sg Cy). }
assert(Hen:Yo en next).
{ unfold Yo;rewrite Ge,!FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|];destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]. }
pose proof(Bnd b len Reg)as Bds.
pose proof(proj1(YeZ _ _)(proj2(proj1 Gr r Ir))b len Reg)as Out.
assert(Mfin:memory fin x=memory en x).
{ destruct Bds as(L1 & L2 & L3).
exact(YjU en fin next r key value rv(proj1(proj1 Gen r Ir))Hen(proj2 Span)(path_mapped _ _ _ _ Ms AtE)Te Ke Ve Ev b len x L1 L2 ltac:(lia)Out Cell). }
assert(Men:memory en x=memory s x).
{ apply Jf;unfold YA in Cell;lia. }
rewrite(f_equal(@memory 64 F)Ft:memory t=memory fin),Mfin;exact Men.
Qed.
End Qb90.

Module QdrL.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import QY Qak QU QN QT QJ QrK QyX QapY Qr3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QQ QaqN QXu Qcd QlE Qmx Qli QcD Qae QZ QaL QaiB Qab Qad Qim Qac Qoi Qbx Qa9.
Import Qbf QaIl QGG Qx2 Qah Qu7 Qk2 Ql2 QV0 QkQ QeH Qba QF6 QeE.
Import QaO7 QFW QEF QaD Qj8 QaLe.
Import QIc QaS3 QaAh QG5 QaY ProtectedGlobal Qik.
Import QIv Qdf Qaf QaB.
Import QHP QGZ QaDo Qaq Qaa.

Import QIT QCH.
Import QF7.

Import QaO QaI.

Import QFG Qbl.

Import QaF6.

Import QaXO Qa6M.

Import Qa0Y Qa2Y Qa9t Qa8j QaZZ.


Import QBf QBQ Qaqq QaR QaT Qa4.
Import Qber Qa6L QaHq Qbb2.
Import Parameters.
Import Qbde QH4 QD5 QBY Qu7 Qx2 QbfW QaG Qbs Qgt Qah.
Import Qbdf Qay2.
Import QbhU.
Import QaAO QbtW Qbrf Qbrg Qbrh Qbri QaLd QbtX.
Import Qth QeH.
Import QsS QbGg Qbpf QCw QaDn QaLc.
Import QaS QacC QR6 QHF QaWM Qcm QG.
Import Qge QGG QazG Qie QGZ.
Import QbSx QaIJ Qcr7 Qcr8 QRu QwO.
Import QaJQ Qjo Qag.
Import QchJ QcF8 QaO8 Qbnb Qbdd.
Import QbD.
Import list.

Import Qbwu Qv2 QzN QOQ QbW QaR QaG QKl QcEV QBf QNM Qcd QaWM QaIJ QapY Qr3 QBQ QaA Qaq QdL.
 
Lemma YkXz {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp buf outer members L:
Ym1 s tx hp log buf outer members ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YtL s bs pl rows n bo arr tx log builder msg fence first L ->
(forall r,List.In r members ->exists q,List.In q L /\Yv q=Yv r) ->
exists owns,YZ s bs tx msg fence first owns /\owns tx 72 /\
(YR bs pl rows n bo arr tx log builder fence first log YH ->owns log YH) /\
forall r,List.In r members ->forall b len,YV r b len ->owns b len.
Proof.
intros D(h & old & fresh & warm & Layout)Ext Cover.
pose proof D as(_ & _ & _ & _ & Hp & _ & _ & _ & (_ & _ & Members & _) & _).
pose proof Layout as(H & Al & Max & BsEnd & TxEnd & Before & Bound & FirstEnd & Bs & Ts & Bl & Tr & W & Group & Nodup & Bounds).
destruct(Ext h old fresh warm Layout)as(G & Ne).
set(owns:=fun b len=>YR bs pl rows n bo arr tx log builder fence first b len \/
exists r,List.In r members /\YV r b len).
exists owns;split.
- exists h,old,fresh,warm;refine(conj H(conj Al(conj Max(conj BsEnd(conj TxEnd(conj Before(conj Bound(conj FirstEnd(conj Bs(conj Ts(conj Bl(conj Tr(conj W(conj _(conj Nodup _))))))))))))))).
+ split;[|exact(proj2 Group)];intros item I;split;[exact(proj1(proj1 Group item I))|].
intros b len c k[O|(r & Ir & Seg)]Piece;[exact(proj2(proj1 Group item I)b len c k O Piece)|].
destruct(Cover r Ir)as(q & Iq & Adr).
assert(Iq':List.In q(L++(old++fresh)++warm))by(apply in_or_app;now left).
pose proof(Members r Ir)as((Ready & _) & _).
assert(Eq:r=q)by(apply(Ya6 s hp h);[exact Ready|exact(proj1(proj1 G q Iq'))|symmetry;exact Adr]).
subst r;exact(proj2 G item q(in_or_app _ _ _(or_intror I))Iq' (fun E=>Ne q item Iq I(eq_sym E))b len c k Seg Piece).
+ intros b len[B|(r & Ir & Seg)];[exact(Bounds b len B)|].
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
exact(YAV s hp r b len(proj1(Members r Ir))Seg).
- split;[left;left;right;auto|split;[now left|]].
intros r I b len B;right;exists r;auto.
Qed.

 
Import Qa8k.
Lemma YkTi {F}(s t:state 64 F)
bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm(alternative:Prop):
Yax8 s bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm ->
YR bs pl rows n bo arr tx log builder fence first log YH ->
(forall hp outer members owns,
YZ s bs tx msg fence first owns -> owns tx 72 -> owns log YH ->
(forall r,List.In r members ->forall b len,YV r b len ->owns b len) ->
Ym1 s tx hp log buf outer members ->Ybx7 s tx hp log outer members rn ->
(exists top c,w2n hp<=w2n top /\(c=rn \/w2n c=w2n rn+1) /\
Ym1 t tx top log buf outer members /\ Ybx7 t tx top log outer members c) \/ alternative) ->
(exists c,(c=rn \/w2n c=w2n rn+1) /\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=YbC /\
YM3 t tx floor log buf address prior(w2n c) /\
YrX t log(w2n c)(Yvx t tx address prior)) \/ alternative.
Proof.
intros(N & Cap & Dir & Targets & Layout & Hist & Ext & RegL)Log Update.
destruct(YfPW s tx floor log buf address prior(w2n rn)Dir)
as(hp & outer & members & Reg & Grow & Id & Ds & Ptr & Keys & Inner & Width).
assert(Tables:Yak s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
destruct(YkXz s bs pl rows n bo arr tx log builder msg fence first hp buf outer members L Ds Tables Ext)
as(owns & Group & RegionTx & RegionLog & Coverage).
{ intros r I;apply RegL;apply(proj1(Reg _));exists r;auto. }
assert(History:Ybx7 s tx hp log outer members rn).
{ refine(conj N(conj Cap(conj _(conj Ptr(conj Keys Inner))))).
intros i I;destruct(Targets i I)as(tab & key & prev & W0 & W8 & W24 & K).
exists tab,key,prev;refine(conj W0(conj W8(conj W24 _))).
unfold Yvx in *;rewrite Id;destruct K as[Off|[A|R]];
[now left|right;now left|right;right;exact(proj2(Reg _)R)]. }
destruct(Update hp outer members owns Group RegionTx(RegionLog Log)Coverage Ds History)
as[(top & c & After & C & Dt & Past)|Other];[left|now right].
destruct Past as(Nt & Ct & T & P & K & I).
exists c;split;[exact C|split;[exact Nt|split;[exact Ct|split]]].
- exists top,outer,members;refine(conj Reg(conj _(conj Id(conj Dt(conj P(conj K I))))));lia.
- intros i Below;destruct(T i Below)as(tab & key & prev & W0 & W8 & W24 & Kn).
exists tab,key,prev;refine(conj W0(conj W8(conj W24 _))).
unfold Yvx in *;rewrite <-Id;destruct Kn as[Off|[A|R]];
[now left|right;now left|right;right;exact(proj1(Reg _)R)].
Qed.




Import QJ7.
End QdrL.

Module QbJT.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QU QY Qax Qch QaU Qdy QJ Qaf Qac QbJ Qdc QhG Qao.
Import Qg0 QaL QiA QbI Qco QfL Q2m.

Open Scope N_scope.
Local Opaque evaluate.

 


Definition Yenl(p:prog 64):bool:=match p with
|Dec k _ _(Dec s _ _(DecCall l _ f _(Seq _ _)))=>
bool_decide(k=strlit "klen" /\s=strlit "stride" /\l=strlit "leaf" /\f=strlit "htab_find_leaf")
|_=>false end.
Definition YipG f:=bool_decide(f=strlit "htab_del").
Definition Yery(p:prog 64):bool:=match p with
|Call(Some(None,None))f[Var Local a;Var Local b]=>bool_decide(f=strlit "htab_del" /\a=strlit "t" /\b=strlit "slot")
|_=>false end.
Definition YhsA p:=Qdy.invokes_name(strlit "htab_del")p && negb(Yery p).
Definition incorporation_functions:=Eval vm_compute in call_closure 5000[](Qdc.callees Ybk).
Definition Yf8P f:=existsb(fun g=>bool_decide(g=f))incorporation_functions.
Example incorporation_delete_checked:
forallb(YqF Yenl YipG)(functions guestAst)=true /\
forallb(YaE(YhI Yenl(fun _=>false))(fun _=>true))(functions guestAst)=true /\
forallb(YaE YhsA Yf8P)(functions guestAst)=true /\
excludes_site YhsA Yf8P Ybk=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Local Opaque Yi.




 
End QbJT.

Module Qbzw.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QJ Qaf QT QN Qax Qch QPx Qjb QaE Qa3 Qao QbV Qh3 QbJT QxC Q42.

Definition journal_body(del:bool):=Yh(if del then guestFn_jdel else guestFn_jset).
Definition update_body(del:bool):=Yh(if del then guestFn_htab_del else guestFn_htab_set).
Definition Ya1a(del:bool):=if del then strlit "htab_del" else strlit "htab_set".
Definition YddU(del:bool):=if del then Yenl else YF5.
Definition journal_helpers:=Eval vm_compute in grow_preparation 16
(source_callees(journal_body true)++source_callees(journal_body false)).
Definition YeCR:=Ydv journal_helpers.
Local Lemma Yjlh del writer:
let mark:=YZD(Ya1a writer)in
forallb(YaE mark YeCR)(functions guestAst)=true /\
forallb(YaE(fun _=>false)YeCR)(functions guestAst)=true /\
excludes_site(fun _=>false)YeCR(journal_body del)=true.
Proof. destruct del,writer;vm_compute;repeat split;reflexivity. Qed.

Theorem YcVg {F} del writer(s en:state 64 F):
code s=Yi ->reached(journal_body del)s(update_body writer)en ->
del=writer /\ exists site caller args ls rt,
lreach(journal_body del)s site caller /\YJ site(Ya1a writer)args /\
QJ.entry_call caller(Ya1a writer)args(update_body writer)ls rt /\en=set_locals ls(dec_clock caller).
Proof.
intros C At.
assert(Origins:forallb(YqF(YddU writer)(fun f=>bool_decide(f=Ya1a writer)))(functions guestAst)=true /\
forallb(YaE(YhI(YddU writer)(fun _=>false))(fun _=>true))(functions guestAst)=true).
{ destruct writer;[exact(conj(proj1 incorporation_delete_checked)(proj1(proj2 incorporation_delete_checked)))|exact setter_incoming_checked]. }
destruct(Ygb(YddU writer)(fun _=>false)(fun f=>bool_decide(f=Ya1a writer))
(proj1 Origins)(proj2 Origins)(journal_body del)s en(update_body writer)C
ltac:(destruct writer,del;reflexivity)ltac:(destruct writer,del;reflexivity)At ltac:(destruct writer;reflexivity))
as(site & caller & Path & _ & [No|(f & args & ls & rt & Name & Call & Enter & Eq)]);[discriminate No|].
apply bool_decide_spec in Name;subst f.
destruct(Yjlh del writer)as(Marks & Calls & Root).
assert(M:YZD(Ya1a writer)site=true).
{ destruct site;cbn[YJ]in Call;try contradiction;destruct Call as[-> _];apply bool_decide_spec;reflexivity. }
pose proof(YOv _ _ _ _ _ _ Marks Calls Root C Path M)as L.
split;[|exists site,caller,args,ls,rt;auto].
destruct del,writer;try reflexivity;exfalso;refine(YnX _ _ _ _ _ _ _ L Call);vm_compute;reflexivity.
Qed.
End Qbzw.

Module QcYF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbzw QxC QGT QJ7 QJ Qaf QT QN Qcd QeE Qa4 Qaq QNM Qar QaG QaO8 QaT Qac0 QaYG Qaqq Qgr QbW Qj8 Qge QaL Qa9 QaI Qtd Qh3 QNI Qbl QdL Qak QZ Qae QbJu QaHq QyX QrK Qa3 Qad QaD Qao QQ QY QU QGG QeH Q42.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YjZ9 {F} del(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp rn off tab:
mapped s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yte s tx log ->Yo s hp ->FLOOKUP(globals s)journal_key=Some(ValWord rn) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbC)) ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
List.In off[16;48;64] ->Yaj s tx off tab ->Ya s(strlit "t")tab ->
w2n log+YH<=w2n tab ->YzD(Qbzw.journal_body del)s log.
Proof.
intros M R Hist H N J Cap Before After Ix Slot T Floor.
destruct(Hist hp rn H N off Ix)as(r & Cell & Tr & Apart & _).
rewrite(proj2 Slot)in Cell;injection Cell as Adr.
assert(Layout:forall writer en,reached(Qbzw.journal_body del)s(update_body writer)en ->
if writer then YdBV en log else YdB2 en log).
{ intros writer en At.
destruct(YcVg del writer s en(proj1 M)At)as(<- & site & y & args & ls & rt & L & Call & Enter & ->).
assert(Prefix:Yak y bs pl rows n bo arr tx log builder msg fence first /\
Ya y(strlit "t")tab /\YwP s y hp log /\mapped y).
{ destruct del;[eapply YeCx|eapply Ygey];eassumption. }
destruct Prefix as(Ry & Ty & Frame & My).
destruct(targ(Qbzw.journal_body del)s site y(Ya1a del)args
ltac:(destruct del;[exact(proj2 journal_targs)|exact(proj1 journal_targs)])L Call)as(rest & ->).
pose proof(YbHY y(Ya1a del)(strlit "t")rest _ ls rt ltac:(destruct del;cbn;tauto)(proj1 My)Enter)as Tc.
assert(Te:Ya(set_locals ls(dec_clock y))(strlit "t")(Yv r)).
{ unfold Ya in *;rewrite Tc,<-Adr;exact Ty. }
destruct Ry as(top & old & fresh & warm & Lay).
pose proof Lay as(Hp & _ & Max & _ & BoundTx & BoundFence & BoundMsg & BoundFirst & _ & _ & _ & TxRows & _ & Gr & _).
destruct(Ydc2 off Ix)as(i & spec & AtSpec & Off & _).
destruct(YCD _ _ _ i spec TxRows AtSpec)as(q & AtQ & SlotQ & _).
assert(Same:Yj y tx off=Yj s tx off).
{ rewrite <-Off;exact(YdKg s y bs pl rows n bo arr tx log builder msg fence first hp transaction_fields spec R H Before After
(List.nth_error_In _ _ AtSpec)Frame). }
destruct SlotQ as(_ & CQ);rewrite Off,Same,(proj2 Slot)in CQ;injection CQ as AQ.
assert(TrY:YaM y hp r).
{ eapply(Yed s y hp r Tr(YbN _ _ _ _(Yac _ _ _ _ L))
(QNI.reached_byte_order _ _ _ _(Yac _ _ _ _ L))).
intros b len a Seg W;pose proof(YAV s hp r b len Tr Seg)as(_ & _ & End).
pose proof(Apart log YH b len(conj eq_refl eq_refl)Seg)as Gap.
unfold YS in Gap;unfold YA in W;apply Frame;lia. }
assert(Member:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
pose proof(proj1(proj1 Gr q Member))as Ready.
assert(Eq:r=q)by(apply(Ya6 y hp top r q(proj1 TrY)Ready);congruence).
subst q.
assert(TrE:YaM(set_locals ls(dec_clock y))top r)by(exact(Yhs y(set_locals ls(dec_clock y))top r eq_refl eq_refl eq_refl(conj Ready(proj2 TrY)))).
destruct del.
- exists top,r;split;[exact TrE|split;[exact Te|congruence]].
- destruct Enter as(vs & _ & Lookup & _);rewrite(proj1 My)in Lookup.
destruct(YYK vs ls rt Lookup)as(_ & key & value & _ & _ & K & V).
exists top,r,key,value;split;[exact TrE|split;[exact Hp|split;[exact Max|split;[exact Te|]]]].
split;[exact K|split;[exact V|split;[congruence|lia]]]. }
split;[exact(Layout false)|exact(Layout true)].
Qed.
End QcYF.

Module QcGd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QdrL QcYF Qbzw Qa8k Qv2 QJ7 QzN QaG QaA QaR QdL Qu7 Qbwu QJ QQ QG QN QT QaO8 QchJ QcF8 Qj8 QBQ Qad QaI Qr3 QIc QaD Qac QU QY Qar Qab QCH QBf QaHq Qa4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Ye2D {F} (del:bool) (start s t:state 64 F)
bs pl rows n bo arr tx floor log buf address builder msg fence first ret rn prior L h old fresh warm off tab:
let body:=if del then Yh guestFn_jdel else Yh guestFn_jset in
mapped start ->reached QG.entry_call start body s ->
Yax8 s bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
List.In off[16;48;64] ->Yaj s tx off tab ->Ya s(strlit "t")tab ->w2n log+YH<=w2n tab ->
evaluate(body,s)=(Some(panSem.Return ret),t) ->
exists c,(c=rn \/w2n c=w2n rn+1) /\FLOOKUP(globals t)journal_key=Some(ValWord c) /\w2n c<=YbC /\
YM3 t tx floor log buf address prior(w2n c) /\
YrX t log(w2n c)(Yvx t tx address prior).
Proof.
intros body M At Live Before End Ix Slot T Floor Run.
assert(Region:YR bs pl rows n bo arr tx log builder fence first log YH)
by(left;left;right;right;right;left;right;auto).
match goal with |- ?Goal => enough(Choice:Goal \/False)by tauto end.
refine(YkTi s t bs pl rows n bo arr tx floor log buf address builder msg fence first rn prior L h old fresh warm False Live Region _).
intros hp outer members owns Group Tx Log Coverage D History.
pose proof(YlAY s bs tx hp log buf outer members msg fence first owns off tab Group Tx Log Coverage D T Ix Slot)as Target.
assert(Good:Yvx s tx(Yv outer)members tab hp)by(left;exists off;auto).
pose proof D as(_ & _ & _ & _ & Hp & _ & J & Cap & _).
pose proof Live as(N & _ & _ & _ & Layout & OH & _).
assert(Tables:Yak s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(YjZ9 del s bs pl rows n bo arr tx log builder msg fence first hp rn off tab
Ms Tables OH Hp N J Cap Before End Ix Slot T Floor)as Updates.
destruct(YaYE del start s(proj1 M)At)as(tab0 & key & _ & K & V).
pose proof Group as(top & _ & _ & _ & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bounds).
unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
destruct(Bounds tx 72 Tx)as(Low & _ & Bound);destruct(Bounds log YH Log)as(LogLow & _).
left;destruct del.
- exact(YiH3 s t tx hp log buf outer members rn tab key ret Ms Bound Low LogLow End D History T K Good Target Updates Run).
- destruct(V eq_refl)as(value & Value).
destruct(YiH4 s t tx hp log buf outer members rn tab key value ret Ms Bound Low LogLow End D History T K Value Good Target Updates Run)
as(stop & c & Grow & Inc & Dir & Last).
exists stop,c;exact(conj Grow(conj(or_intror Inc)(conj Dir Last))).
Qed.
End QcGd.

Module QcYG.
Import Qb90 QaA.
Import Qaq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY QJ QQ Qad Qae Qab QG QaG Qaq QaI QaD Qa4 QeE Qcd Qim QbW Qli QJ7 QEb QLt QNd QNV QNi QazE QbSy Qv2 QagW QcGd Qa8k QaO8 Qblp QaaM Qgr QaO Qqa FirstDirectRows Qj8 Qak QGT Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbf QOB Qck Qbn QaA QbC Qb5 QkQ QnD Qjo QGG QazE Qge Qac0 Qah QbCO Qik Qag QBf Qj8 Qcd.
Import QZ Qp7 Qaoq.
Theorem Ygx1 {F}(start s t:state 64 F)off tab key ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let P:=fun x:state 64 F=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
reached QG.entry_call start(Yh guestFn_jdel)s ->evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
List.In off[16;48;64] ->Yaj s tx off tab ->P s ->
w2n log+YH<=w2n tab ->
P t /\(forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a).
Proof.
intros P Ms Tx Low Before After At Run T K Ioff Slot Live Floor.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior & (rn & N & Cap & D & Tg & R & O & E & Cv) & Pfloor).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
destruct(E hp old fresh warm Lay)as(Gr & Ne).
assert(W:Yax8 s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)
by(exact(conj N(conj Cap(conj D(conj Tg(conj Lay(conj O(conj E Cv)))))))).
destruct(Ye2D true start s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first ret rn prior L hp old fresh warm off tab
Ms At W Before After Ioff Slot T Floor Run)as(c & _ & Nt & Capt & Dt & Tgt).
destruct D as(h0 & outerMap & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(Ts & _ & _ & _ & H0 & _ & Jl & Jc & _).
pose proof(Yc7 s hp h0 H H0)as ->.

assert(Fit1:w2n rn+1<dimword 64)by(change YbC with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(O hp rn H N off Ioff)as(r & Sr & Trw & Apl & _).
assert(Ar:Yv r=tab)by(destruct Slot as(_ & Sl);rewrite Sr in Sl;injection Sl as E0;exact E0).
pose proof(Y1D s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Trw)as Ir.
set(owns:=YR bs pl rows n bo arr tx log builder fence first)in *.
set(G:=L++(old++fresh)++warm)in *.
assert(IoG:List.In r G)by(apply in_or_app;right;exact Ir).
set(Region:=fun b len=>(b=bs /\len=80) \/(b=tx /\len=72) \/(b=fence /\len=w2n first-w2n fence) \/
exists q,List.In q G /\Yv q<>Yv r /\YV q b len).
assert(Ol:owns log YH)by(unfold owns,YR,Yag,Yda,Ybp,journal_output_regions;left;left;right;right;right;left;right;split;reflexivity).
assert(Otx:owns tx 72)by(unfold owns,YR,Yag,Yda,Ybp;left;right;split;reflexivity).
assert(Rq:forall q,List.In q G ->forall c0 k,YV q c0 k ->88<=w2n c0 /\24<=k /\w2n c0+k<=w2n hp).
{ intros q I c0 k Sg;destruct(proj1(proj1 Gr q I))as(Bq & Wq & Wide & Rep);exact(Ycu s hp _ _ _ _ Rep Bq Wide c0 k Sg). }
assert(Below:forall b len x,Region b len ->YA b len x ->w2n x+8<=w2n hp /\~(w2n log<=w2n x<w2n log+YH)).
{ intros b len x Rg Cx;destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & _ & Sg)]]].
- destruct(Bnd bs 80 ltac:(unfold owns,YR,Yag,Yda,Ybp;left;left;left;split;reflexivity))as(_ & _ & B3).
unfold YA in Cx;split;lia.
- destruct(Bnd tx 72 Otx)as(_ & _ & B3);unfold YA in Cx;split;lia.
- destruct(Bnd fence(w2n first-w2n fence)ltac:(unfold owns,YR,Yag,Yda,Ybp;right;split;reflexivity))as(_ & _ & B3).
unfold YA in Cx;split;lia.
- destruct(Rq q I b len Sg)as(_ & _ & B3).
pose proof(proj2(proj1 Gr q I)log YH b len Ol Sg)as Sp.
unfold YA,YS in *;split;lia. }
assert(OutO:forall b len x,Region b len ->YA b len x ->~YCM r x).
{ intros b len x Rg Cx(b' & n' & Sg & C').
destruct Rg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(q & I & Nq & Sq)]]].
- pose proof(proj2(proj1 Gr r IoG)bs 80 b' n' ltac:(unfold owns,YR,Yag,Yda,Ybp;left;left;left;split;reflexivity)Sg)as Sp.
unfold YA,YS in *;lia.
- pose proof(proj2(proj1 Gr r IoG)tx 72 b' n' Otx Sg)as Sp;unfold YA,YS in *;lia.
- pose proof(proj2(proj1 Gr r IoG)fence(w2n first-w2n fence)b' n' ltac:(unfold owns,YR,Yag,Yda,Ybp;right;split;reflexivity)Sg)as Sp.
unfold YA,YS in *;lia.
- pose proof(proj2 Gr r q IoG I(fun E0=>Nq(eq_sym E0))b len b' n' Sq Sg)as Sp;unfold YA,YS in *;lia. }
set(Q:=fun u:state 64 F=>Yte u tx log /\(forall b len x,Region b len \/(owns b len /\~(w2n log<=w2n x<w2n log+YH)) ->YA b len x ->memory u x=memory s x) /\
exists stop,Yo u stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\YaM u stop r).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb(Ox & Kx & stop & Px & Ax & Sx & Trx);split;[exact(YcS3 x y tx log Mm Gg Dd Bb Ox)|split].
- intros b len a Rg Ca;rewrite Mm;exact(Kx b len a Rg Ca).
- exists stop;split;[unfold Yo;rewrite Gg;exact Px|split;[exact Ax|split;[exact Sx|exact(Yhs x y stop r Mm Dd Bb Trx)]]]. }
assert(Qs:Q s)by(split;[exact O|split;[intros b len x _ _;reflexivity|exists hp;exact(conj H(conj Al(conj(conj(N.le_refl _)Lim)Trw)))]]).
destruct(YeCw Q QG.entry_call start s t bs pl rows n bo arr tx log builder msg fence first hp rn tab key ret Ms R O H Al Jl Jc N Fit1 T K At Run Before After QEq Qs)
as(Ot & Kt & stop & Pt & At' & Span & Trt).
{ intros en u v Ncap OldEn DEn BEn(top0 & H0e & A0e & S0e)Ren OHen Cen Men Tn Kn Run2 Cu.
assert(Tre:YaM en top0 r).
{ apply(YVi en hp top0 r);[|exact(proj1 S0e)].
apply(Yed s en hp r Trw DEn BEn).
intros b len cell Sg C;pose proof(Yil s hp r b len Trw Sg)as Bl.
apply OldEn;[unfold YA in C;lia|].
pose proof(Apl log YH b len(conj eq_refl eq_refl)Sg)as Sp;unfold YS,YA in *;lia. }
assert(Tn':Ya en(strlit "t")(Yv r))by(rewrite Ar;exact Tn).
assert(TxTop:w2n tx+72<=w2n top0)by lia.
assert(LogTop:w2n log+YH<=w2n top0)by lia.
assert(Cc:w2n(rn+n2w 1)%w<=YbC).
{ rewrite w2n_add_small by exact Fit1;lia. }
assert(TxCell:forall j,j+8<=72 ->Yj en tx j=Yj s tx j).
{ intros j Lo;unfold Yj.
assert(Wa:w2n(tx+n2w j)%w=w2n tx+j)by(apply w2n_add_small;pose proof(w2n_lt hp);lia).
apply OldEn;rewrite Wa;lia. }
assert(SlotEn:Yj en tx off=Word tab).
{ rewrite TxCell;[exact(proj2 Slot)|cbn[List.In]in Ioff;destruct Ioff as[<-|[<-|[<-|[]]]];lia]. }
split;[|split].
- exact(proj2(YjZ4 en u bs pl rows n bo arr tx log builder msg fence first(rn+n2w 1)%w v off
Ren OHen After Cc Cen Ioff ltac:(rewrite SlotEn;exact Tn)Men Run2 Cu)).
- pose proof(Yu7 en u r top0 v(proj1 Tre)(proj1 Men)Tn' Run2)as Wd.
intros b len x[Rg|(Owned & Away)]Cx.
+ rewrite(Wd x(OutO b len x Rg Cx)).
destruct(Below b len x Rg Cx)as(B1 & B2);exact(OldEn x B1 B2).
+ rewrite(Wd x).
* apply OldEn;[pose proof(Bnd b len Owned);unfold YA in Cx;lia|exact Away].
* intros(b' & n' & Sg & C').
pose proof(proj2(proj1 Gr r IoG)b len b' n' Owned Sg)as Sp.
unfold YA,YS in *;lia.
- destruct(Yadt en u top0 r v(proj1 Tre)(proj2 Tre)(proj1 Men)Tn' Run2)as(Ct & Lt).
exists top0;split;[unfold Yo in *;rewrite(delete_global_read en u(strlit "heap_ptr")v ltac:(cbn;tauto)(proj1 Men)Run2);exact H0e|].
split;[exact A0e|split;[exact S0e|]].
destruct(proj1 Tre)as(Bq & Wq & Wide & _);split;[exact(conj Bq(conj Wq(conj Wide Ct)))|exact Lt]. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byt & _).
assert(Gbs:FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs")).
{ pose proof jdel_bs_keeps as Ck;apply andb_true_iff in Ck as[Closed Checked].
exact(Qah.Yao _ _ Closed(_,s)(proj1 M)Checked _ _ Run). }
assert(Gts:FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts"))by(destruct Dt as(_ & _ & _ & _ & _ & _ & (Ts2 & _) & _);rewrite Ts,Ts2;reflexivity).
destruct(Yc7u s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r r stop Lay Gr Ne Ir Pt At' Span Gbs Gts Dom Byt(fun b len a Reg=>Kt b len a(or_introl Reg))
eq_refl eq_refl eq_refl(proj1 Trt)(fun X A _=>A))as(Rt & Et).
split.
2:{ intros b len a Owned Cell Away;exact(Kt b len a(or_intror(conj Owned Away))Cell). }
exists prior;split;[exists c|exact Pfloor]. exact(conj Nt(conj Capt(conj Dt(conj Tgt(conj Rt(conj Ot(conj Et Cv))))))).
Qed.
End QcYG.

Module QcsS.
Import Qb90 QaA.
Import Qaq.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QY QJ QQ Qad Qae Qab QG QaG Qaq QaI QaD Qa4 QeE Qcd Qim QbW Qli QJ7 QEb QLt QNd QNV QNi QazE QbSy Qv2 QagW QcGd Qa8k QaO8 Qblp QaaM Qgr QaO Qqa FirstDirectRows Qj8 Qak QGT Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QZ Qp7 Qaoq.
Theorem YeOt {F}(start s t:state 64 F)off tab key value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let P:=fun x:state 64 F=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->88<=w2n tx ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
List.In off[16;48;64] ->Yaj s tx off tab ->P s ->
w2n log+YH<=w2n tab ->
(forall hp r,Yo s hp ->Yv r=tab ->YaM s hp r ->
Yoi tab hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(YcT(table_arrays_at r))(table_stride r)key(Yas r)) ->P t /\(forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a).
Proof.
intros P Ms Tx Low Before After At Run T K V Ioff Slot Live Floor RQ.
pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct Live as(prior & (rn & N & Cap & D & Tg & R & O & E & Cv) & Pfloor).
pose proof R as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & Al & Lim & BsTx & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
destruct(E hp old fresh warm Lay)as(Gr & Ne).
assert(W:Yax8 s bs pl rows n bo arr tx floor log kbuf address builder msg fence first rn prior L hp old fresh warm)
by(exact(conj N(conj Cap(conj D(conj Tg(conj Lay(conj O(conj E Cv)))))))).
destruct(Ye2D false start s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first ret rn prior L hp old fresh warm off tab
Ms At W Before After Ioff Slot T Floor Run)as(c & _ & Nt & Capt & Dt & Tgt).
destruct D as(h0 & outer & rws & Reg & Grow & Id & Dir & Ptr & Keys & Inner).
pose proof Dir as(Ts & _ & _ & _ & H0 & _ & Jl & Jc & _).
pose proof(Yc7 s hp h0 H H0)as ->.

assert(Fit1:w2n rn+1<dimword 64)by(change YbC with 524288 in Cap;change(dimword 64)with 18446744073709551616;lia).
assert(TxHp:w2n tx+72<=w2n hp)by lia.
destruct(O hp rn H N off Ioff)as(r & Sr & Trw & Apl & _).
assert(Ar:Yv r=tab)by(destruct Slot as(_ & Sl);rewrite Sr in Sl;injection Sl as E0;exact E0).
pose proof(Y1D s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Lay Ioff Sr Trw)as Ir.
pose proof(RQ hp r H Ar Trw)as Query;rewrite <-Ar in Query.
destruct(YeC0 QG.entry_call start s t hp log rn tab ret M H Lim ltac:(lia)Jl Jc N T Al At Run)
as(_ & _ & _ & _ & _ & _ & Room & _).
set(Q:=fun u:state 64 F=>(Yak u bs pl rows n bo arr tx log builder msg fence first /\Yte u tx log) /\
exists stop r',Yo u stop /\aligned 3 stop /\w2n hp<=w2n stop<=w2n Yy /\
Yv r'=Yv r /\Yas r'=Yas r /\table_stride r'=table_stride r /\YaM u stop r' /\
(forall X,Yat X r ->(forall b n0,X b n0 ->w2n b+n0<=w2n hp) ->Yat X r')).
assert(QEq:forall x y:state 64 F,memory y=memory x ->globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mm Gg Dd Bb((Rx & Ox) & stop & r1 & Px & Ax & Sx & E1 & E2 & E3 & Tx1 & Apx).
split;[split;[exact(Yhy x y _ _ _ _ _ _ _ _ _ _ _ _ Rx Mm Gg Dd Bb)|exact(YcS3 x y tx log Mm Gg Dd Bb Ox)]|].
exists stop,r1;refine(conj _(conj Ax(conj Sx(conj E1(conj E2(conj E3(conj(Yhs x y stop r1 Mm Dd Bb Tx1)Apx))))))).
unfold Yo;rewrite Gg;exact Px. }
destruct(Ygew Q QG.entry_call start s t bs pl rows n bo arr tx log builder msg fence first hp rn tab key value ret Ms R O H Al Jl Jc N Fit1 T K V At Run Before After QEq)
as((Rt & Ot) & stop & r' & Pt & At' & Span & Ea & Eb & Es & Rd0 & ApT).
{ intros en u v OldEn DEn BEn(top0 & H0e & A0e & S0e)Ren OHen Cen Men Tn Kn Vn Run2 Cu.

assert(Tre:YaM en top0 r).
{ apply(YVi en hp top0 r);[|exact(proj1 S0e)].
apply(Yed s en hp r Trw DEn BEn).
intros b len cell Sg C;pose proof(Yil s hp r b len Trw Sg)as Bl.
apply OldEn;[unfold YA in C;lia|].
pose proof(Apl log YH b len(conj eq_refl eq_refl)Sg)as Sp;unfold YS,YA in *;lia. }
assert(Tn':Ya en(strlit "t")(Yv r))by(rewrite Ar;exact Tn).
assert(QueryEn:Yoi(Yv r)top0(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))
(YcT(table_arrays_at r))(table_stride r)key(Yas r))by(eapply YdSi;[exact Query|exact(proj1 S0e)]).
assert(SlotEn:Yj en tx off=Word(Yv r)).
{ destruct(Ydc2 off Ioff)as(i & spec & S & Off & _).
pose proof(YdKg s en bs pl rows n bo arr tx log builder msg fence first hp transaction_fields spec R H Before After
(List.nth_error_In _ _ S)OldEn)as Keep.
change(Yj en tx(record_offset spec)=Yj s tx(record_offset spec))in Keep;rewrite Off in Keep;now rewrite Keep. }
split.
{ assert(Capacity:w2n(rn+n2w 1)%w<=YbC)by(rewrite w2n_add_small by exact Fit1;lia).
apply(Yj0c en u bs pl rows n bo arr tx log builder msg fence first(rn+n2w 1)%w v off key value Ren OHen Before After Low Capacity Cen Ioff).
- intros h2 q H2 AtQ Tq;rewrite SlotEn in AtQ;injection AtQ as AQ.
pose proof(Yc7 en top0 h2 H0e H2)as SameHeap;subst h2.
assert(Eq:r=q)by(eapply(Ya6 en top0 top0);[exact(proj1 Tre)|exact(proj1 Tq)|exact AQ]).
now subst q.
- rewrite SlotEn;exact Tn'.
- exact Kn.
- exact Vn.
- exact Men.
- exact Run2.
- exact Cu. }
destruct(Ygx4 en u r top0 key value v Tre H0e A0e(proj2 S0e)QueryEn Men Tn' Kn Vn Run2)
as(stop & r1 & P1 & A1 & S1 & E1 & E2 & E3 & T1 & Ap1).
assert(Sp1:w2n hp<=w2n stop<=w2n Yy)by(split;[exact(N.le_trans _ _ _(proj1 S0e)(proj1 S1))|exact(proj2 S1)]).
exists stop,r1;refine(conj P1(conj A1(conj Sp1(conj E1(conj E2(conj E3(conj T1 _))))))).
intros X AX BX;apply Ap1;[exact AX|intros b n0 Xb;eapply N.le_trans;[exact(BX b n0 Xb)|exact(proj1 S0e)]]. }
pose proof(proj1 Rd0)as Rd.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byt & _).
pose proof Rt as(h2 & o2 & f2 & w2 & Lay2).
pose proof Lay2 as(_ & _ & _ & _ & _ & _ & _ & _ & Gb2 & Gt2 & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Gb1 & Gt1 & _).
assert(Tr:Ya s(strlit "t")(Yv r))by(rewrite Ar;exact T).
assert(IrG:List.In r(L++(old++fresh)++warm))by(apply in_or_app;right;exact Ir).
pose proof(Ygeu QG.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L Lay Gr IrG Before After Ms Jl Jc Tr K V At Run)as Kt.
destruct(Yc7u s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L r r' stop Lay Gr Ne Ir Pt At' Span
ltac:(rewrite Gb2,Gb1;reflexivity)ltac:(rewrite Gt2,Gt1;reflexivity)Dom Byt
Kt
Ea Eb Es Rd ApT)as(_ & Et).
split.
2:{ exact(Ygex QG.entry_call start s t r key value ret bs pl rows n bo arr tx log builder msg fence first hp old fresh warm L
Lay Gr IrG Before After Ms Jl Jc Tr K V At Run). }
exists prior;split;[exists c|exact Pfloor]. exact(conj Nt(conj Capt(conj Dt(conj Tgt(conj Rt(conj Ot(conj Et Cv))))))).
Qed.
End QcsS.

Module QcYH.
Import Qb90 QaA.
Import Qaq.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QcsS Qv2 Qqa Qbwp QN QT QJ QQ QG QY QU Qad Qaz QaD QdL Qak Qar QaI Qac0 QaT QaO Qa9 QbW QaG Qcd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qp7.
Theorem YhjK {F}(start s t:state 64 F)tab value ret
bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let P:=fun x=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YH<=w2n tx ->
reached QG.entry_call start(Yh guestFn_jset)s ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) ->Ya s(strlit "value")value ->
Yaj s tx 64 tab ->w2n log+YH<=w2n tab ->P s ->P t /\(forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory s a).
Proof.
intros P M Before Low After At Run T K V Slot Floor Live.
refine(YeOt start s t 64 tab(YE bs)value ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M ltac:(lia)Low Before After At Run T K V ltac:(cbn;tauto)Slot Live Floor _).
intros hp r Hp Adr Tr.
destruct Live as(_ & (_ & _ & _ & _ & _ & (top & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
pose proof(Yc7 s hp top Hp H)as Eq;subst top.
destruct(YCD _ _ _ 7%nat(Build_record_table 64 52 56 8)Tx eq_refl)as(q & AtQ & (_ & Val) & Width & _).
change(Yj s tx 64=Word(Yv q))in Val;rewrite(proj2 Slot)in Val;injection Val as A.
assert(Iq:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;eapply List.nth_error_In;exact AtQ).
assert(E:r=q)by(eapply(Ya6 s hp hp);[exact(proj1 Tr)|exact(proj1(proj1 Group q Iq))|congruence]).
subst q;rewrite <-Adr.
apply(Ye2H s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm r Lay Iq).
change(Yas r=52)in Width;lia.
Qed.
End QcYH.

Module QbC5.
Import Qb90 QaA.
Import Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QCE QY QT QU QGT Qt5 Qp7 Qij QaD QaI QQ QcYG Qh7 Qaf Qao Qbwu QJ Qac0 QN QG Qaz QaO QcYH Qav Qaeo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Lemma Ybl6 {F}(u:state 64 F)f arg rest b ls rt key:
code u=Yi ->f=strlit "jset" \/f=strlit "jdel" ->
Ya u(strlit "k")key ->
QJ.entry_call u f(arg::Var Local(strlit "k")::rest)b ls rt ->
Ya(set_locals ls(dec_clock u))(strlit "key")key.
Proof.
intros C Kind K(vs & A & L & _).
cbn[extra.OPT_MMAP]in A.
destruct(eval u arg)as[v|];[|discriminate].
unfold Ya in K;cbn[eval]in A;rewrite K in A.
destruct(extra.OPT_MMAP(eval u)rest)as[vr|];cbn in A;[|discriminate];injection A as <-.
unfold lookup_code in L;rewrite C in L.
assert(S:FLOOKUP Yi(strlit "jset")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_jset,One)))by(vm_compute;reflexivity).
assert(D:FLOOKUP Yi(strlit "jdel")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_jdel,One)))by(vm_compute;reflexivity).
destruct Kind as[->| ->];[rewrite S in L|rewrite D in L].
all: destruct(_&&_)%bool eqn:Sh in L;[injection L as _ <- _|discriminate L].
all: apply andb_true_iff in Sh as(_ & R);apply bool_decide_spec in R.
all: repeat match goal with H:list.LIST_REL _(_::_)_ |- _=>inversion H;clear H;subst end.
all: match goal with H:list.LIST_REL _[]_ |- _=>inversion H;clear H;subst end.
all: unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Definition Yaib:exp 64:=panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 64)]).

Theorem YhjW {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let args:=Yaib::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let P:=fun s=>Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->88<=w2n log ->w2n log+YH<=w2n tx ->
Ya u(strlit "k")(YE bs) ->
(forall tab,Yj u tx 64=Word tab ->w2n log+YH<=w2n tab) ->
P u ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->P t /\(forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->~(w2n log<=w2n a<w2n log+YH) ->memory t a=memory u a).
Proof.
intros args site P M At Kind Before Low After Key Floor Rows Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(YbI _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y0O _ _ _ _ _ Call))). }
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(YaB0 u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(Ybl6 u f Yaib rest b ls rt _ C Kind Key En)as K.
destruct(YCD _ _ _ 7%nat(Build_record_table 64 52 56 8)Tx eq_refl)as(q & _ & (Dom & _) & _).
set(en:=set_locals ls(dec_clock u))in *.
assert(SlotE:Yaj en tx 64 tab)by exact(conj Dom Slot).
pose proof(YcK u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
assert(Back:P z ->P(empty_locals(set_locals(locals u)z)))by exact(YcK z(empty_locals(set_locals(locals u)z))bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl).
assert(Post:P z /\(forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->~(w2n log<=w2n a<w2n log+YH) ->memory z a=memory en a));[|exact(conj(Back(proj1 Post))(proj2 Post))].
assert(Here:YJ site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qh7.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yawp)as ->.
destruct(YaYE false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
exact(YhjK start en z tab val v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M Before Low After Visit Body T K V SlotE(Floor tab Slot)Inp).
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yawn)as ->.
exact(Ygx1 start en z 64 tab(YE bs)v bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M ltac:(lia)Low Before After Visit Body T K ltac:(cbn;tauto)SlotE Inp(Floor tab Slot)).
Qed.
End QbC5.

Module QcGe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaA QaJM QCE QdrK QbC5 Qas QU QbC QGT Qt5 Qp7 Qij QaD QQ Qh7 Qaf Qao Qbwu QJ QN QG Qaz Qav Qaeo.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import ListNotations.



Import list.
Import alist.
Import ListNotations.

Theorem YhjS {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L cell dir lower packet stop:
let args:=Yaib::Var Local(strlit "k")::rest in
let site:=panLang.Call(Some(None,None))f args in
let builder:=BuilderKeyBuffer buf in
let owns:=Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop in
let G:=YB7 bs pl rows n bo arr tx log buf cell dir msg fence first lower owns in
mapped start ->reached QG.entry_call start site u ->
f=strlit "jset" \/f=strlit "jdel" ->
w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log+YH<=w2n arr+128 ->w2n log+YH<=lower ->
Ya u(strlit "k")(YE bs) ->
Ybs u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
G u ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->G t.
Proof.
intros args site builder owns G M At Kind Before After IdxLo FloorLo Key Rows Pair Run.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid & Call & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _ <-.
destruct(YbI _ _ u mid None Call Logic.I)as(vs & b & ls & rt & v & z & A & D & Body & _ & ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y0O _ _ _ _ _ Call))). }
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _) & _).
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ts & _ & Tx & _).
destruct(YaB0 u f tx 64 _ b ls rt C Kind Ts En)as(tab & T & Slot).
pose proof(Ybl6 u f Yaib rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(YcK u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
pose proof(YaFA u en bs pl rows n bo arr tx log buf cell dir msg fence first lower owns eq_refl Pair)as Pe.
apply(YaFA z(empty_locals(set_locals(locals u)z))bs pl rows n bo arr tx log buf cell dir msg fence first lower owns eq_refl).
refine(YlCg start en z bs pl rows n bo arr tx log buf cell dir lower msg fence first packet stop
floor kbuf address lo L tab v M Pe Inp Before After IdxLo FloorLo Slot T K _).
assert(Here:YJ site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qh7.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yawp)as ->.
destruct(YaYE false start en(proj1 M)Visit)as(_ & _ & _ & _ & Value).
destruct(Value eq_refl)as(val & V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yawn)as ->.
right;exact(conj Visit Body).
Qed.
End QcGe.

Module QaGd.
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
Import Qbpm QaV2 QbXz Qqa QNA Qp7 QaD Qbc QN Qaz Qad.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.



Theorem YDo {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L:
let buf:=YE bs in
w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YH<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
YdA s t(w2n buf)52 ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros buf Low High After G D B W Rows.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & A & Max & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
assert(Keep:forall a,Yazn s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a).
{ intros a I;pose proof(YgXX s bs pl rows n bo arr tx log builder msg fence first kbuf a RM Low High ltac:(lia)I)as Away.
apply W;fold buf in Away;lia. }
assert(Pt:Yo t hp)by(unfold Yo;now rewrite G).
destruct(YfiB s t bs pl rows n bo arr tx log kbuf builder msg fence first hp hp H Pt A
(conj(N.le_refl _)Max)D B Keep L ltac:(now rewrite G)ltac:(now rewrite G)RM Ext)as((top & old' & fresh' & warm' & New) & Et).
pose proof(Yc7 t hp top Pt(proj1 New))as E;subst top.
refine(YakP s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L
Rows Lay New(N.le_refl _)After D B _ _ _ Et _ _).
- intros;now rewrite G.
- intros a C;apply Keep;right;now left.
- intros a C;apply Keep;right;right;right;now left.
- intros off r I Slot Tr b len a Seg C.
pose proof(Yb33 s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
- intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End QaGd.

Module Qbww.
Import Qbpl QbSY QcGe QaJM Qas QbC Qbn.
Import QaA.
Import Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QbL Qbe QaB QCE QaGd Qa6V QaQ8 QbC5 QdP QY QT QU Qro Qdl Qqa Qp7 QZ QlZ QxD Qij QaD QQ Qa6 Qat Qab QDh Qh7 QJ Qac Qaa QN Qa3 QG Qaz Qby QDy Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Import extra.
Import ListNotations.


Import lemmas.


Import alignment.
Definition beacon_pair_step {F}bs pl rows n bo arr tx log builder msg fence first(s t:state 64 F):Prop:=
forall buf cell dir lower packet last,builder=BuilderKeyBuffer buf ->
w2n log+YH<=w2n arr+128 ->w2n log+YH<=lower ->
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet last in
let G:=YB7 bs pl rows n bo arr tx log buf cell dir msg fence first lower owns in
G s ->G t.

Theorem YbAo {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret:
let P:=fun s=>Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start Yzj e ->
Yah bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->
(forall tab,Yj e tx 64=Word tab ->w2n log+YH<=w2n tab) ->
sok(params(strlit "set_transient_storage"))e ->P e ->
evaluate(Yzj,e)=(Some(panSem.Return ret),t) ->P t /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first e t /\(forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->~(w2n log<=w2n a<w2n log+YH) ->
(w2n a+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a) ->memory t a=memory e a).
Proof.
intros P M0 At(Early & _)KeyGap After Sk Floor So Rows Run.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Low:88<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & R & _) & _).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv & Lv & Sv).
destruct(shape4 vv Sv)as(w1 & w2 & w3 & w4 & ->).
pose proof R as(h & _ & _ & _ & Hp & Al & Hi & _ & TxF & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by
(change scratchStart with 2952790016;rewrite YD0 in Hi;lia).
cbn[Yzj Yh guestFn_set_transient_storage body]in Run.
destruct(YvS Yzj e e t _ _ _ _ _ ret(lr0 _ _)Run)
as(b1 & ls1 & rt1 & v1 & z1 & t1 & En1 & Run1 & L1 & Post1 & ->).
pose proof(Qij.lookup_body e _ _ _ _ _ _ _ _ C En1 YatL)as ->.
destruct(Yjn(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk
ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1 & W1).
pose proof(YD8(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in *.
destruct(YvS _ _ _ _ _ _ _ _ _ _ L1 Post1)
as(b2 & ls2 & rt2 & v2 & z2 & t2 & En2 & Run2 & L2 & Post2 & ->).
pose proof(YcV _ _ _ _ C L1)as C1.
destruct En2 as(vs2 & _ & D2 & _);rewrite C1 in D2.
pose proof(YbP 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in *.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2 & _ & B2 & _).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YDo e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
assert(Pair2:beacon_pair_step bs pl rows n bo arr tx log builder msg fence first e x2).
{ intros buf cell dir lower packet last -> IdxLo FloorLo owns Inv Pair.
refine(YbUj e x2 bs pl rows n bo arr tx log buf cell dir msg fence first lower owns
(YE bs)52 M Pair R ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_intror Early)_
(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W).
exists(YE bs),64;split;[left;left;unfold Ybp;right;right;right;left;left;left;split;reflexivity|lia]. }
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
assert(Adr:w2n(tx+n2w 64)%w=w2n tx+64)by(rewrite Yq by(pose proof(w2n_lt fence);lia);reflexivity).
assert(F2:forall tab,Yj x2 tx 64=Word tab ->w2n log+YH<=w2n tab).
{ intros tab S;apply Floor;unfold Yj in *;rewrite W in S by(right;lia);exact S. }
set(Post:=fun u:state 64 F=>P u /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first e u /\(forall b len a,YR bs pl rows n bo arr tx log builder fence first b len ->
YA b len a ->~(w2n log<=w2n a<w2n log+YH) ->
(w2n a+8<=w2n(YE bs) \/ w2n(YE bs)+52<=w2n a) ->memory u a=memory e a)).

assert(Move:forall x y,Yl y=Yl x ->Post x ->Post y).
{ intros x y Eq(R0 & PairX & Cells);split;[exact(YcK x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After Eq R0)|].
split.
- intros buf cell dir lower packet last E IdxLo FloorLo owns Inv Pair.
exact(YaFA x y bs pl rows n bo arr tx log buf cell dir msg fence first lower owns Eq
(PairX buf cell dir lower packet last E IdxLo FloorLo Pair)).
- intros b len a Rg Cell Away Gap;rewrite(f_equal(@memory 64 _)Eq:memory y=memory x);exact(Cells b len a Rg Cell Away Gap). }
lazymatch goal with |- P ?st /\ _=>change(Post st)end.
eapply(Move t2);[reflexivity|].
destruct(YaLE _ _ _ _ _ _ _ L2 Post2)as[(Ly & Ey)|[(Ln & En)|(u & Bad)]].
- destruct(YhjW start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before Low After K2 F2 R2 Ey)as(Done & Cells).
split;[exact Done|split;[|intros b len a Rg Cell Away Gap;exact(eq_trans(Cells b len a Rg Cell Away)(W a Gap))]].
intros buf cell dir lower packet last E IdxLo FloorLo owns Inv Pair.
pose proof(Pair2 buf cell dir lower packet last E IdxLo FloorLo Pair)as I2;subst builder.
exact(YhjS start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L cell dir lower packet last
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After IdxLo FloorLo K2 R2 I2 Ey).
- pose proof(YcV _ _ _ _ C Ln)as C2.
destruct(YvS _ _ _ _ _ _ _ _ _ _ Ln En)
as(b4 & ls4 & rt4 & v4 & z4 & t4 & (vs4 & A4 & D4 & _) & Run4 & L4 & Post4 & ->).
rewrite C2 in D4.
destruct(YdY _ _ _ _ _ _ _ _ Yet D4)as(size & -> & N4 & ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as <-.
destruct(YdK(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0 & Pp & Room & Lim & -> & Mem & G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yo e p0)in Pp;unfold Yo in Hp,Pp;rewrite Hp in Pp;injection Pp as <-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in *.
destruct(YaB(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5 & E5 & Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(Y6N _ _ _ _ E5)as(Names & G5 & _ & Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Yni in D.
injection D as <-;injection E as <-;apply YaaM;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yaa h(n2w 32)));lia. }
set(stop:=Yaa h(n2w 32))in *.
assert(G:globals x5=globals x2 |+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' & _ & B4 & _).
destruct(evaluate_invariants _ _ _ _ E5)as(D5 & _ & B5 & _).
assert(R5:P x5).
{ refine(Yv0 x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+ unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+ unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold stop,Yaa;apply aligned_align.
+ lia.
+ apply RestG;discriminate.
+ apply RestG;discriminate.
+ exact(eq_trans D5 D4').
+ exact(eq_trans B5 B4).
+ exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
eapply(Move t4);[reflexivity|].
assert(F5:forall tab,Yj x5 tx 64=Word tab ->w2n log+YH<=w2n tab).
{ intros tab S;apply F2;unfold Yj in *;rewrite Keep in S by lia;exact S. }
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
destruct(YhjW start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before Low After K5 F5 R5 Rest)as(Done & Cells).
+ split;[exact Done|split].
{ intros buf cell dir lower packet last E IdxLo FloorLo owns Inv Pair.
pose proof(Pair2 buf cell dir lower packet last E IdxLo FloorLo Pair)as I2;subst builder.
assert(P2:Yo x2 h).
{ unfold Yo;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp. }
assert(P5:Yo x5 stop)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(M2:mapped x2)by exact(path_mapped _ _ _ _ M(Yac _ _ _ _ L2)).
assert(I5:Inv x5).
{ refine(YbUi x2 x5 bs pl rows n bo arr tx log buf cell dir msg fence first lower owns h stop
M2 I2 P2 P5 _ ltac:(lia)Before After IdxLo FloorLo _ _ _ _ _(eq_trans D5 D4') (eq_trans B5 B4) (fun a B _=>Keep a B)).
- unfold stop,Yaa;apply aligned_align.
- left;left;left;unfold Ybp;right;right;right;left;right;split;reflexivity.
- apply RestG;discriminate.
- apply RestG;discriminate.
- apply RestG;discriminate.
- intros[];apply RestG;discriminate. }
exact(YhjS start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L cell dir lower packet last
M0 ltac:(exact(Yn _ _ _ _ _ _ At(Yac _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After IdxLo FloorLo K5 R5 I5 Rest). }
intros b len a Rg Cell Away Gap.
rewrite(Cells b len a Rg Cell Away),<-(W a Gap);apply Keep.
pose proof(Bnd b len Rg);unfold YA in Cell;lia.
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End Qbww.

Module QaVh.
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
Import Qbe Qag Qcv Qd1 Qbv QCx Qbr QaV Qbg Qa6 Qao Qab Qaf.
Import Qis Qa3.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YJ site f args ->Yha root start P site f args.
Hypothesis mapped_start:mapped start.
Theorem YZa:YeM Ysa allow root=true ->
forall r t,P start ->evaluate(root,start)=(r,t) ->YaU r ->P t.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u /\mapped u /\memaddrs u=memaddrs start /\be u=be start /\Yx x=Yx u).
assert(Same:forall x y:state 64 F,Yx y=Yx x ->Lift x ->Lift y).
{ intros x y E(u & Pu & Mu & Du & Bu & Eq);exists u;split;[exact Pu|split;[exact Mu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u & Pu & Mu & Du & Bu & Eq);eapply transfer;[exact Mu|exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start /\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YP q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(Calls:forall site f args,allow f=true ->YJ site f args ->Yha root start Lift site f args).
{ intros site f args Write Here x b ls rt r t At L Enter E Flow.
pose proof(Yac _ _ _ _ At)as Reach.
pose proof(path_mapped _ _ _ _ mapped_start Reach)as Mx.
assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ Reach)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YP _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[exact Mt|].
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ Reach)|reflexivity]]. }
intros r t Init E Flow.
destruct(Run root start r t(reached_root _ _)E)as(D & B);apply(Get t D B).
eapply(ProofBatch0063.Qis.YbgE root start Lift Same(proj1 mapped_start)allow Calls root Check start r t).
- constructor.
- exists start;repeat split;try reflexivity;try exact Init;apply mapped_start.
- exact E.
- exact Flow.
Qed.
End effect_proof.

Import QbSY Qbww QaJM QbM Qbn QaD Qni Qac.
Lemma YbUl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
mapped s ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->
(forall k,List.In k Yie ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
FLOOKUP(globals t)(Yae true)=FLOOKUP(globals s)(Yae true) ->
(forall a,w2n a+8<=scratchStart ->memory t a=memory s a) ->
beacon_pair_step bs pl rows n bo arr tx log builder msg fence first s t.
Proof.
intros M Before After Dom Byte Keys Index Words buf cell dir floor packet stop -> IdxLo FloorLo owns G Pair.
pose proof(proj1 Pair)as(hp & _ & _ & _ & H & A & Max & _).
refine(YbUi s t bs pl rows n bo arr tx log buf cell dir msg fence first floor owns hp hp
M Pair H _ A(conj(N.le_refl _)Max)Before After IdxLo FloorLo _ _ _ _ _ Dom Byte _).
- unfold Yo;rewrite Keys by(cbn;tauto);exact H.
- left;left;left;unfold Ybp;right;right;right;left;right;split;reflexivity.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros[];[exact Index|apply Keys;cbn;tauto].
- intros a Bound _;apply Words;exact(N.le_trans _ _ _ Bound Max).
Qed.
Lemma Yap7 {F}(x y z:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
let P:=beacon_pair_step bs pl rows n bo arr tx log builder msg fence first(F:=F)in
P x y ->P y z ->P x z.
Proof.
intros P A B buf cell dir floor packet stop E I L owns G Pair.
exact(B buf cell dir floor packet stop E I L(A buf cell dir floor packet stop E I L Pair)).
Qed.
Lemma YbCK {F}(x y:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Yl y=Yl x ->
beacon_pair_step bs pl rows n bo arr tx log builder msg fence first x y.
Proof.
intros Frame buf cell dir floor packet stop E I L owns G Pair.
exact(YaFA x y bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Frame Pair).
Qed.
End QaVh.

Module QaUx.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QNy QaKb Ql7 QT Qtr QxC QeP QjK Qao Qac QN Qa3.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate Yi guestAst.

Definition YGd f:= List.existsb(fun n=>bool_decide(f=n))
(List.map strlit["stack_pop";"u256_to_be32";"is_warm_storage_key";"charge_gas";"warm_storage_key"]).
Definition YcCw:=YuD(strlit "v").
Definition YayN:=Eval vm_compute in match first_mark_before_call YcCw(strlit "get_storage")
(Yh guestFn_op_sload)with Some p=>p|None=>Skip end.
Local Example before_storage_checked:contextual_prefix_check(fun _=>false)YcCw YGd
(Yh guestFn_op_sload)=true.
Proof. vm_compute;reflexivity. Qed.

 
Theorem Ya9L {F}(h x:state 64 F)(P:state 64 F->Prop)site args:
code h=Yi ->P(Yl h) ->
YlA(Yh guestFn_op_sload)h P YGd ->
lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->
P(Yl x) /\site=YayN.
Proof.
intros C Init Calls At Here.
destruct(YBI YcCw(strlit "get_storage") (Yh guestFn_op_sload)
YayN h x site args eq_refl At Here)as(mid & Prefix & Rest).
pose proof(Yaj4 _ h P(fun _=>false)YcCw YGd _ _ _ _ C
ltac:(intros p Bad;discriminate)Calls Prefix before_storage_checked(lr0 _ _)Init)as Ready.
unfold YayN in Rest.
apply Yhi in Rest;destruct Rest as[[-> ->]|(b & ls & rt & v & u & _ & _ & _ & _ & Later)].
- split;[exact Ready|reflexivity].
- exfalso;refine(YnX _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity.
Qed.
End QaUx.

Module Qa9B.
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
Import QaA Qbpm QaV2 QEb Qqa QNA Qp7 QaD QdL Qbc Qbn QaG QN Qaq Qar Qad Qcd.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.



Theorem YkTn {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first kbuf a(buf:word 64):
Yak s bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n buf ->w2n buf+32<=w2n bs ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
Yazn s bs pl rows n bo arr tx log builder msg fence first kbuf a ->
w2n a+8<=w2n buf \/w2n buf+32<=w2n a.
Proof.
intros(hp & old & fresh & warm & Layout)Low BsBuf Log Tx Fp.
change(Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm)in Layout.
pose proof Layout as(H & _ & _ & _ & TxEnd & Fence & _ & _ & _ & _ & _ & _ & _ & Group & _).
assert(Buf:YR bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybp;right;right;right;right;right;split;reflexivity. }
destruct Fp as[B|[T|[M|[J|(r & b & len & Row & Seg & Cell)]]]];unfold YA in *;try lia.
assert(Away:YS(n2w 88) (w2n bs+80-88)b len);[|unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia].
destruct Row as[(h & os & fs & ws & L & Lay & Ext & I)|[(h & off & Ptr & O & Field & Trunc)|(h & outer & peers & Dir & InRow)]].
- destruct(Ext h os fs ws Lay)as(G & _);exact(proj2(proj1 G r I)_ _ b len Buf Seg).
- unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Y1D s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm off r Layout O Field Trunc)as I.
exact(proj2(proj1 Group r I)_ _ b len Buf Seg).
- destruct Dir as(_ & _ & _ & _ & _ & _ & _ & _ & (Outer & Bound & Rows & _) & _).
assert(Head:w2n log<=w2n(Yv r) /\YaM s h r).
{ destruct InRow as[->|I];[split;[lia|exact Outer]|destruct(Rows r I)as(R & _ & B & _);split;[lia|exact R]]. }
destruct Head as(B & ((_ & _ & _ & _ & _ & _ & _ & _ & pos & z & ls & free & Lay & _) & _)).
destruct Lay as((K & Nend & Oend) & Key & KeyEnd & _).
unfold YS;change(w2n(n2w 88:word 64))with 88;left;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Theorem Yaae {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L(buf:word 64):
88<=w2n buf ->w2n buf+32<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
YdA s t(w2n buf)32 ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros Low High Before After G D B W Rows.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof RM as(hp & old & fresh & warm & Lay).
pose proof Lay as(H & A & Max & _ & _ & _ & _ & _ & _ & _ & _ & Tx & _ & Group & _).
assert(Keep:forall a,Yazn s bs pl rows n bo arr tx log builder msg fence first kbuf a ->memory t a=memory s a).
{ intros a I;pose proof(YkTn s bs pl rows n bo arr tx log builder msg fence first kbuf a buf RM Low High Before ltac:(lia)I)as Away.
exact(W a Away). }
assert(Pt:Yo t hp)by(unfold Yo;now rewrite G).
destruct(YfiB s t bs pl rows n bo arr tx log kbuf builder msg fence first hp hp H Pt A
(conj(N.le_refl _)Max)D B Keep L ltac:(now rewrite G)ltac:(now rewrite G)RM Ext)as((top & old' & fresh' & warm' & New) & Et).
pose proof(Yc7 t hp top Pt(proj1 New))as E;subst top.
refine(YakP s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp hp old fresh warm old' fresh' warm' L
Rows Lay New(N.le_refl _)After D B _ _ _ Et _ _).
- intros;now rewrite G.
- intros a C;apply Keep;right;now left.
- intros a C;apply Keep;right;right;right;now left.
- intros off r I Slot Tr b len a Seg C.
pose proof(Yb33 s tx hp hp off r old fresh warm _ Tx Group I Slot Tr)as InR.
apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_intror InR)))).
- intros r I b len a Seg C;apply Keep;right;right;right;right;exists r,b,len;split;[|auto].
left;exists hp,old,fresh,warm,L;exact(conj Lay(conj Ext(in_or_app _ _ _(or_introl I)))).
Qed.
End Qa9B.

Module QcYI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QaA Qf8 Qbb QY QZ QaI QdL Qa6 Qsk QbW QaG QN Qaq Qar Qaz Qad Qbm QeE Qcd Qae.
Open Scope N_scope.


Local Opaque evaluate Yi.

Lemma Yg75 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr(kb:word 64):
Yak s bs pl rows n bo arr tx log builder msg fence first ->
88<=w2n kb ->w2n kb+128<=w2n bs ->Yah bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n Yy ->
(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
memory t a=memory s a) ->
YeJ s bs addr ->YeJ t bs addr.
Proof.
intros(h & old & fresh & warm & Layout)K88 Fit
(Lo & End)Gl Dom Byte W.
pose proof Layout as(H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Gr & ND & Bounds).
assert(Keep:forall hp q,Yo s hp ->Yaj s bs 72(Yv q) ->YaM s hp q ->
Yo t hp /\Yaj t bs 72(Yv q) /\YaM t hp q).
{ intros hp q Ptr Slot Row.
assert(Mem:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Gr actual Ia)as(Ready & Away).
assert(q=actual)by(apply(Ya6 s hp h q actual(proj1 Row)Ready);pose proof(proj2 Slot);change(Yj s bs 72=Word(Yv actual))in Cell;congruence).
subst q;split;[unfold Yo;now rewrite Gl|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite W;[exact(proj2 Slot)| | |]].
all:rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- apply(Yed s t hp actual Row Dom Byte).
intros b len a Seg Point.
pose proof(Ysq s bs pl rows n bo arr tx log builder msg fence first h old fresh warm Layout a
(or_intror(or_intror(or_intror(ex_intro _ actual(ex_intro _ b(ex_intro _ len(conj Ia(conj Seg Point)))))))))as Below.
assert(Early:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
pose proof(Away _ _ _ _ Early Seg)as Before.
specialize(Away _ _ b len(or_introl(active_key_region bs pl rows n bo arr tx log builder))Seg).
unfold YA,YS in *;change(w2n(n2w 88:word 64))with 88 in Before;apply W;lia. }
intros[((hp & q & P & S & Tr & Size) & Low & High)|(hp & q & P & S & Tr & Size & Pos)];
destruct(Keep hp q P S Tr)as(Pt & St & Tt).
- left;split;[exists hp,q;auto|auto].
- right;exists hp,q;auto 7.
Qed.
End QcYI.

Module Qbez.
Import QR6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QjB QaLP Qa9B Qbpl QPb QaAn Qtj QcYI QaGd Qas QY Qp7 QZ QaD QQ QtA Qa6 QlT Qbc Qsk QN Qaz Qeu Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.

Section Getter.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Lemma Ydt9(s t:state 64 F)(kb:word 64):
mapped s ->G s ->w2n pl+64<=w2n bs ->FLOOKUP(globals head)Yd2=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n pl ->w2n bs+80<=w2n log ->w2n log<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdA s t(w2n kb)32 ->G t.
Proof.
intros M Before PL KH Lo Hi BeforeLog L O BA Low Glo D B W.
pose proof Before as(Pair & (Warm & Fields) & Early).
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head s Before)as RM.
pose proof RM as(hp & os & fs & ws & H & A & Max & BT & TF & FM & MF & FH & _).
split.
- refine(YbUj s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ kb 32
M Pair RM Low ltac:(lia)L ltac:(lia)ltac:(left;lia)_ Glo D B W).
exists(n2w 88),(w2n bs+80-88);split;[left;left;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+ split.
* apply(YqU s t msg ltac:(lia));[intros a[Start Limit];apply W;lia|exact Warm].
* apply(Yhg s t tx Fields);intros spec I;pose proof(YBv spec I).
unfold Yj;apply W;rewrite Yq by lia;lia.
+ intros a E;rewrite <-(Early a E);apply W.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[_[_[_[[_ Key]_]]]]];try rewrite Yq by lia;try lia.
specialize(Key kb KH);lia.
Qed.


 
Lemma Yaeq(x y:state 64 F)prior kbuf address lo items(kb:word 64):
let builder:=BuilderKeyBuffer buf in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped x ->G x ->R x ->FLOOKUP(globals head)Yd2=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
((forall a,w2n a+8<=w2n Yy ->memory y a=memory x a) \/
YdA x y(w2n kb)32 \/YdA x y(w2n(YE bs))52) ->
G y /\R y /\
(forall addr,YeJ x bs addr ->YeJ y bs addr) /\
forall ws cache,YbB x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YbB y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder R M Gx Rx KH K88 Kpl Order PL Gap After O BA Low Gl D B Foot.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
assert(W:forall a,w2n a+8<=w2n Yy ->(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory y a=memory x a).
{ intros a A K S;destruct Foot as[H|[H|H]];[exact(H a A)|exact(H a K)|exact(H a S)]. }
assert(Base:G y /\R y).
{ destruct Foot as[H|[H|H]];split.
- exact(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M
(conj Gl(conj D(conj B H)))Gx).
- exact(Yx7 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After
(conj Gl(conj D(conj B H)))Rx).
- exact(Ydt9 x y kb M Gx PL KH K88 ltac:(lia)Before ltac:(lia)O BA Low Gl D B H).
- exact(Yaae x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items kb K88 ltac:(lia)
Before After Gl D B H Rx).
- exact(YV6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M Gx PL BL Gap ltac:(lia)O BA Low Gl D B H).
- exact(YDo x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After Gl D B H Rx). }
split;[exact(proj1 Base)|split;[exact(proj2 Base)|split]].
- intros addr;exact(Yg75 x y bs pl rows n bo arr tx log builder msg fence first addr kb
(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head x Gx)
K88 ltac:(lia)Order Gl D B W).
- intros ws cache C;exact(Yamh x y ws cache kb bs pl rows n bo arr tx log builder msg fence first C K88 ltac:(lia)Order Gl D B W).
Qed.
End Getter.
End Qbez.

Module QaCK.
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
Import QaA QaV2 QaNl Qbb QON QarE Qcq QY QT QU Qqa Qoi QQ QbW Qar2 Qmy QF6 Qayq Qbf QaG QaR QN Qaq Qar Ql2 QaO Qsz Qad Qa4 Qbm QaT Qcd.
Open Scope N_scope.

Local Abbreviation setter := (Yh guestFn_htab_set).

Local Opaque evaluate Yi guestAst.

 
Definition warm_binding {F}(s:state 64 F)msg r:Prop:=
Yj s msg 152=Word(Yv r) \/ Yj s msg 160=Word(Yv r).

Lemma Yden {F}(s:state 64 F)msg r:
warm_binding s msg r ->
exists spec,List.In spec message_access_rows /\Yj s msg(record_offset spec)=Word(Yv r).
Proof.
intros[A|K].
- exists(Build_record_table 152 20 24 4);split;[now left|exact A].
- exists(Build_record_table 160 52 56 4);split;[right;now left|exact K].
Qed.

 
Import Qli QDl.

Definition YbA1 r hp key :=
YIV(Yv r)(array_order(table_arrays_at r))(YcT(table_arrays_at r))key hp(Yas r) \/
Yoi(Yv r)hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))(YcT(table_arrays_at r))(table_stride r)key(Yas r).

Theorem YaSE {F}(s t:state 64 F)bs tx msg fence first r hp key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->YZ s bs tx msg fence first owns ->
warm_binding s msg r ->YaM s hp r ->Yo s hp ->
YbA1 r hp key ->
Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YZ t bs tx msg fence first owns /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
YagJ s t tx hp /\exists top,Yo t top /\w2n hp<=w2n top.
Proof.
intros BsOwn TxOwn FenceOwn M(h0 & old & fresh & warm & Ptr & A & Max & BL & TL & MF & Fst & Limit & Bs & Ts & Block & Tx & Warm & Gr & ND & Bounds)
Slot Row H Q ArgD Key Val Run.
pose proof(Yc7 s hp h0 H Ptr)as E;subst h0.
destruct(Yden s msg r Slot)as(spec & Member & AtSlot).
destruct(Ybg s msg _ _ spec Warm Member)as(pre & target & post & WarmEq & ((_ & Dptr) & _)).
rewrite AtSlot in Dptr;injection Dptr as Di.
set(front:=(old++fresh)++pre).
assert(Eq:(old++fresh)++warm=front++target::post)by(unfold front;rewrite WarmEq;repeat rewrite <-app_assoc;reflexivity).
assert(Iw:List.In target warm)by(rewrite WarmEq;apply in_elt).
assert(It:List.In target((old++fresh)++warm))by(apply in_or_app;now right).
assert(target=r)by exact(Ya6 s hp hp target r(proj1(proj1 Gr target It))(proj1 Row)(eq_sym Di)).
subst target.
pose proof(YjU s t hp r key value ret(proj1 Row)H Max M ArgD Key Val Run)as Keep.
assert(Mutable:YagJ s t tx hp).
{ intros off q I SlotQ Tr b len a Seg Cell.
destruct(YUJ off I)as(specQ & InSpec & Mut & E);subst off.
destruct(Ybg s tx tx_rows fresh specQ Tx InSpec)as(preR & row & postR & Parts & (Sq & _)).
assert(Iq:List.In row(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(Im:List.In row((old++fresh)++warm))by(apply in_or_app;now left).
assert(row=q)by(apply(Ya6 s hp hp row q(proj1(proj1 Gr row Im))(proj1 Tr));pose proof(proj2 Sq);congruence).
subst row.
assert(Ne:Yv r<>Yv q)by(intro Bad;exact(YadE(old++fresh)warm q r ND Iq Iw(eq_sym Bad))).
pose proof(proj2 Gr r q It Im Ne)as Peer.
destruct(proj1 Tr)as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End(proj1(YeZ _ _)Peer b len Seg)Cell). }
rewrite Eq in Gr,ND.
destruct(Yoy s t hp ret M H A Max Run)as(_ & top & P & Al & Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Next:exists arrays,YcS t top owns(front++Ydt r arrays::post) /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a).
{ assert(Cases:YaM t hp r \/exists nodes order stop,Yo t stop /\aligned 3 stop /\YaM t stop(relocated_row r hp nodes order)).
{ destruct Q as[Regular|Resident].
- exact(Yb7g s t hp r key(Word value)ret Row H A Max Regular M ArgD Key Val Run).
- exact(Y8U s t hp r key value ret Row H A Max Resident M ArgD Key Val Run). }
destruct Cases
as[Same|(ns & ord & stop & Ps & _ & Grown)].
- exists(table_arrays_at r);replace(Ydt r(table_arrays_at r))with r by(destruct r;reflexivity).
pose proof(Yqf _ _ _ _ Same(proj1 Span))as New.
exact(Ydkx s t hp top owns front r post Gr ND(proj1 Span)Bounds Dom Byte
(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj2(proj2(proj2(proj1 New))))).
- pose proof(Yc7 t top stop P Ps)as E;subst stop.
exists(table_arrays_at(relocated_row r hp ns ord)).
exact(YdRo s t hp top owns front r post ns ord Gr ND(proj1 Span)Bounds Dom Byte
(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound))) (proj1 Grown)). }
destruct Next as(arrays & Group & W).
split;[|split;[exact W|split;[exact Mutable|exists top;exact(conj P(proj1 Span))]]].
pose proof(YA5 s t ret M Run)as Gl.
exists top,old,fresh,(pre++Ydt r arrays::post).
split;[exact P|split;[exact Al|split;[lia|split;[exact BL|split;[exact TL|split;[exact MF|split;[exact Fst|split;[lia|]]]]]]]].
split;[rewrite Gl by(cbn;tauto);exact Bs|split;[rewrite Gl by(cbn;tauto);exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W bs 80 x);[exact BsOwn|exact C]]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x C;apply(W tx 72 x);[exact TxOwn|exact C]]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate).
+ split.
* apply(YSN t msg _ pre r post arrays);rewrite <-WarmEq.
apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L U];apply(W fence(w2n first-w2n fence)x);[exact FenceOwn|unfold YA;lia]]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*
replace((old++fresh)++(pre++Ydt r arrays::post))with(front++Ydt r arrays::post)by(unfold front;repeat rewrite <-app_assoc;reflexivity).
split;[exact Group|split;[rewrite map_app in ND|-*;exact ND|intros b len O;specialize(Bounds b len O);lia]].
Qed.

Theorem YbA3 {F}(s t:state 64 F)bs tx msg fence first r hp key value ret(owns:word 64->N->Prop):
owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->
mapped s ->YZ s bs tx msg fence first owns ->
warm_binding s msg r ->YaM s hp r ->Yo s hp ->
YIV(Yv r)(array_order(table_arrays_at r))(YcT(table_arrays_at r))key hp(Yas r) ->
Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(setter,s)=(Some(panSem.Return ret),t) ->
YZ t bs tx msg fence first owns /\
(forall b len a,owns b len ->YA b len a ->memory t a=memory s a) /\
YagJ s t tx hp /\exists top,Yo t top /\w2n hp<=w2n top.
Proof.
intros B T F0 M Tables Slot Row H Q ArgD Key Val Run.
exact(YaSE s t bs tx msg fence first r hp key value ret owns B T F0 M Tables Slot Row H
(or_introl Q)ArgD Key Val Run).
Qed.
End QaCK.

Module QcsT.
Import Qbb7 QaMV Qa5r Qan.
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
Import QaA Qbx Qbpl Qtj QaCK Qbb QbM Qas Qcq QY QT Qa2 QU QbC Qqa QZ QQ QlT QuG Qa9 Qbn QbW QbA Qmy Qayq Qbf QaG QN Qaq Qar QwS Qsz QfG Qad Qa4 Qeu Qbm QaT Qcd Qcb QF9.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem Ydji {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first r hp key value ret:
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->G s ->w2n bs+80<=w2n log ->w2n log<=floor ->w2n log<=w2n arr+128 ->w2n log<=w2n tx ->
warm_binding s msg r ->YaM s hp r ->Yo s hp ->
YIV(Yv r)(array_order(table_arrays_at r))(YcT(table_arrays_at r))key hp(Yas r) ->
Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> G t.
Proof.
intros G M(Pair & (Warm0 & Fields) & Old)BL DirLo IxLo TxLo Slot Tr Hs Q T K V Run.
set(owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in *.
assert(Cover:forall b len,YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros;now left).
assert(BsO:owns bs 80)by(apply Cover;left;left;left;auto).
assert(TxO:owns tx 72)by(apply Cover;left;right;auto).
assert(FenceO:owns fence(w2n first-w2n fence))by(apply Cover;right;auto).
destruct(YbA3 s t bs tx msg fence first r hp key value ret owns BsO TxO FenceO M(proj1 Pair)Slot Tr Hs Q T K V Run)
as(Post & Words & _ & top & Hst & Grow).
pose proof Pair as((h0 & old & fresh & warm & Ptr & A & Lim & BsTx & TxEnd & FM & MF & FH & Bs & Ts & L1 & L2 & L3 & GrL & ND & Bounds) & Cat & P & h & st & H & Nx & Rst & Upper).
assert(h0=hp)by exact(Yc7 s hp h0 Hs Ptr);subst h0.
pose proof(w2n_lt hp)as Hdim.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Names:forall flag,FLOOKUP(globals t)(Yae flag)=FLOOKUP(globals s)(Yae flag)).
{ intros flag;exact(YbD(Yae flag)_(Ybw _ 10)(Yh guestFn_htab_set)ltac:(destruct flag;vm_compute;reflexivity)s t _(proj1 M)Run). }
pose proof(YbD(strlit "bal_accounts")_(Ybw _ 10)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)s t _(proj1 M)Run)as Ac.
pose proof(YjU s t hp r key value ret(proj1 Tr)Hs Lim M T K V Run)as Keep.
assert(Ir:List.In r warm).
{ destruct(Yden s msg r Slot)as(spec & Member & AtSlot).
destruct(Ybg s msg _ _ spec L3 Member)as(pre & item & post & Eq & ((_ & Dptr) & _)).
rewrite AtSlot in Dptr;injection Dptr as Di.
assert(I:List.In item warm)by(rewrite Eq;apply in_elt).
assert(item=r)by exact(Ya6 s hp hp item r(proj1(proj1 GrL item(in_or_app _ _ _(or_intror I))))(proj1 Tr)(eq_sym Di)).
congruence. }
assert(Early:forall a,w2n log<=w2n a ->w2n a+8<=w2n fence ->memory t a=memory s a).
{ pose proof(YH9 s msg warm L3(proj1 Warm0)(proj2 Warm0)r Ir)as Low.
pose proof(Bounds bs 80 BsO).
intros a L U;apply(Keep bs(w2n fence-w2n bs)a);try lia;[|unfold YA;lia].
apply(proj1(YeZ(fun b len=>b=bs /\len=w2n fence-w2n bs)r));[|split;reflexivity].
intros b len c k0[-> ->]Seg;pose proof(YqX s hp r c k0(proj1 Tr)Seg);unfold YS;lia. }
assert(Ready:forall q,List.In q(old++fresh) ->Ybb s hp q)
by(intros q I;exact(proj1(proj1 GrL q(in_or_app _ _ _(or_introl I))))).
assert(Bt:List.Forall2(YaP t bs)(block_rows++[YaC])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(lia));[|exact(conj Dom(fun a=>Words bs 80 a BsO))|exact L1].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yif _ _ block_rows_checked _ I)|reflexivity]. }
assert(Tt:List.Forall2(YaP t tx)tx_rows fresh).
{ apply(transfer_table_bindings s t tx _ _ 72 ltac:(lia));[|exact(conj Dom(fun a=>Words tx 72 a TxO))|exact L2].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity || (vm_compute;discriminate). }
assert(Peers:forall q,List.In q(old++fresh) ->forall b len a,YV q b len ->YA b len a ->memory t a=memory s a).
{ intros q I b len a Seg C.
pose proof(YadE _ _ q r ND I Ir)as Ne.
pose proof(proj2 GrL r q(in_or_app _ _ _(or_intror Ir))(in_or_app _ _ _(or_introl I)) (not_eq_sym Ne))as Peer.
destruct(Ready q I)as(Base & _ & Str & Rep).
destruct(Ycu s hp _ _ _ _ Rep Base Str b len Seg)as(Low & Size & End).
exact(Keep b len a Low Size End(proj1(YeZ _ _)Peer b len Seg)C). }
split.
2:{ split.
+ split.
* apply(YqU s t msg ltac:(lia));[|exact Warm0].
intros x CellX;apply(Words fence(w2n first-w2n fence));[apply Cover;right;auto|unfold YA in *;lia].
* apply(Yhg s t tx Fields).
intros q J;pose proof(Yazd q J);unfold Yj;apply(Words tx 72);[apply Cover;left;right;auto|].
unfold YA;rewrite Yq by lia;lia.
+ intros x E.
assert(C:forall b len,Ybp bs pl rows n log bo arr(BuilderKeyBuffer buf)tx b len ->owns b len)
by(intros b len Reg;apply Cover;left;left;exact Reg).
pose proof(Bounds pl 64(C pl 64 ltac:(right;left;auto)))as Ppl.
pose proof(Bounds bo 72(C bo 72 ltac:(right;right;right;left;left;right;left;auto)))as Bo.
destruct(Ybeb head bs pl rows n log bo arr(BuilderKeyBuffer buf)tx x ltac:(lia)ltac:(lia)E)as(b & len & Rg & Within).
exact(eq_trans(Words b len x(C b len Rg)Within)(Old x E)).
}
split;[exact Post|split].
- exact(Ygfp s t bs pl rows n bo arr tx log buf cell dir floor(w2n fence)hp top old fresh M Cat Hs Hst Grow ltac:(lia)BsTx Ac(Names false)Dom Be DirLo IxLo TxLo Bt Early TxEnd L1 L2 Ready Peers).
- assert(h=hp)by(unfold Yo in H,Hs;rewrite Hs in H;now injection H);subst h.
pose proof(proj1(P hp old fresh st Hs L1 L2 Ready Nx Rst))as Start.
assert(RstV:Yay t top st).
{ destruct Rst as(L & W & Wide & Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yfr s t hp top _ _ _(table_lanes st)_ Live Grow W eq_refl Dom Be).
intros b len a Seg C;destruct(Yc1 s hp st b len(conj L(conj W(conj Wide Live)))Seg);specialize(Upper b len Seg);unfold YA in C;apply Early;lia. }
split;[|exists top,st;rewrite Names;exact(conj Hst(conj Nx(conj RstV Upper)))].
intros hp' old' fresh' ix H' B' T' R' G' I'.
assert(ix=st)by(apply(Ya6 t hp' top ix st(YaO t hp' ix I')(YaO t top st RstV));rewrite Names,Nx in G';now injection G').
subst ix.
assert(Rv:forall q,List.In q(old++fresh) ->Ybb t top q).
{ intros q I;exact(proj1(proj1(Yki s t hp top owns(old++fresh)
(Yz2 s hp owns _ _(fun x J=>in_or_app _ _ _(or_introl J))GrL)
Grow Dom Be(fun x b len a J=>Peers x J b len a))q I)). }
assert(old'=old)by(apply(Yr0 t hp' top bs _ old' old B' Bt);intros q I;[apply R'|apply Rv];apply in_or_app;now left).
assert(fresh'=fresh)by(apply(Yr0 t hp' top tx _ fresh' fresh T' Tt);intros q I;[apply R'|apply Rv];apply in_or_app;now right).
subst old' fresh';exact(P hp old fresh st Hs L1 L2 Ready Nx Rst).
Qed.
End QcsT.

Module Qbge.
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
Import QaA Qa6Q QaV2 QaCK QY QT Qa2 QU QqH Qqa Qp7 QaD Qj8 QQ QhJ Qayq QN Qaq Qar Qsz Qad Qa4 Qcd.
Open Scope N_scope.

Local Opaque evaluate Yi guestAst.

Lemma Yg4V {F}(s t:state 64 F)r:
panSem.code s=Yi ->evaluate(Yh guestFn_htab_set,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbD _ _(@Yms F key) (Yh guestFn_htab_set)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.


Lemma Ydeu {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret:
mapped s ->w2n log+YH<=w2n tx ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
warm_binding s msg r ->YaM s hp r ->Yo s hp ->
YbA1 r hp key ->
Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Slot Tr H Q T K V Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(Yasj s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YFn(YR bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

destruct(YaSE s t bs tx msg fence first r hp key value ret O BsR TxR MsgR M Tables Slot Tr H Q T K V Run)
as(Own & Keep & Mutable & stop & Ptr & Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YA b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(YaKg s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(Yc7 s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(Yc7 t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(YakP s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
- refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
+ exact(YaBp t stop _ O _(fun b len Own=>or_introl Own)Gr).
+ intros b len Own;exact(Bounds b len(or_introl Own)).
- intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(Yg4V s t _(proj1 M)Run);cbn;auto.
- intros a Cell;exact(Keep tx 72 a TxR Cell).
- intros a Cell;apply(Keep log YH a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
- intros q I b len a;exact(Inner q b len a I).
Qed.

Lemma Yd4K {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret:
mapped s ->w2n log+YH<=w2n tx ->
Ybs s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->
warm_binding s msg r ->YaM s hp r ->Yo s hp ->
YIV(Yv r)(array_order(table_arrays_at r))(YcT(table_arrays_at r))key hp(Yas r) ->
Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Ybs t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L.
Proof.
intros M After Rows Slot Tr H Q T K V Run.
exact(Ydeu s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L r hp key value ret
M After Rows Slot Tr H(or_introl Q)T K V Run).
Qed.
End Qbge.

Module QcYJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import Qbb QY QT QU QNr QaI QdL QQ Qsk QbW Qayq QaG QN Qar Qbm Qcrb Qcd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yhns {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm r key value ret:
Yf5 s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
List.In r warm ->YeJ s bs addr ->
mapped s ->Ya s(strlit "t")(Yv r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YeJ t bs addr.
Proof.
intros Lay I Key M T K V Run.
pose proof Lay as(H & _ & _ & _ & _ & _ & _ & _ & _ & _ & Block & _ & _ & Gr & ND & _).
assert(RM:Yak s bs pl rows n bo arr tx log builder msg fence first)by(exists hp,old,fresh,warm;exact Lay).
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;now right).
destruct(proj1 Gr r Ir)as(R & Apart).
assert(Peer:forall q,YaM s hp q ->Yaj s bs 72(Yv q) ->Yat(YV q)r).
{ intros q Row Slot.
assert(Mem:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;now left).
destruct(Ybg s bs _ old YaC Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(Io:List.In actual(old++fresh))by(apply in_or_app;left;rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;now left).
assert(q=actual)by(apply(Ya6 s hp hp q actual(proj1 Row)(proj1(proj1 Gr actual Ia)));pose proof(proj2 Slot);change(Yj s bs 72=Word(Yv actual))in Cell;congruence).
subst q;apply(proj2 Gr r actual Ir Ia);intro Eq;exact(YadE _ _ _ _ ND Io I(eq_sym Eq)). }
destruct Key as[(Idx & Lo & Hi)|Heap].
- left;split;[|auto].
exact(Yg4X s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret RM Idx H R Apart Peer M T K V Run).
- right;exact(Yg4Y s t bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret RM Heap H R Apart Peer M T K V Run).
Qed.
End QcYJ.

Module QbOv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QdV Qf8 Qbb QY QU QZ QNr QaI QQ Qa6 Qbc Qsk QfY Qac QbW QaG QN Qaq Qar Qaz QaO Qad Qbm QTw QaT QeE Qcd.
Open Scope N_scope.


Local Opaque evaluate Yi.

 
Lemma YbDe {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->
YdA s t(w2n(YE bs))52 ->
YeJ s bs addr ->YeJ t bs addr.
Proof.
intros(h & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Gr & ND & Bounds)
(Lo & End)Gl Dom Byte W.
assert(Keep:forall hp q,Yo s hp ->Yaj s bs 72(Yv q) ->YaM s hp q ->
Yo t hp /\Yaj t bs 72(Yv q) /\YaM t hp q).
{ intros hp q Ptr Slot Row.
assert(Mem:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ old YaC Block Mem)as(p & actual & z & Eo & ((_ & Cell) & _)).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Gr actual Ia)as(Ready & Away).
assert(q=actual)by(apply(Ya6 s hp h q actual(proj1 Row)Ready);pose proof(proj2 Slot);change(Yj s bs 72=Word(Yv actual))in Cell;congruence).
subst q;split;[unfold Yo;now rewrite Gl|split].
- split;[rewrite Dom;exact(proj1 Slot)|unfold Yj;rewrite W;[exact(proj2 Slot)|]].
left;rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
- apply(Yed s t hp actual Row Dom Byte).
intros b len a Seg[L U].
specialize(Away _ _ b len(or_introl(active_key_region bs pl rows n bo arr tx log builder))Seg).
unfold YS in Away;apply W;lia. }
intros[((hp & q & P & S & Tr & Size) & Low & High)|(hp & q & P & S & Tr & Size & Pos)];
destruct(Keep hp q P S Tr)as(Pt & St & Tt).
- left;split;[exists hp,q;auto|auto].
- right;exists hp,q;auto 7.
Qed.

Lemma YcD2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr key:
Yak s bs pl rows n bo arr tx log builder msg fence first ->
YeJ s bs addr ->mapped s ->Ya s(strlit "k")key ->
evaluate(YdR 24 "k",s)=(None,t) ->YeJ t bs addr.
Proof.
intros G C M Key Run.
set(row:=Build_record_table 24 52 56 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct C as[(Linked & Lo & Hi)|C].
- left;split;[|auto].
exact(Y4G s t bs pl rows n bo arr tx log builder msg fence first row "k" key G Linked Member M Key Run).
- right.
pose proof G as(hp & old & fresh & warm & H & Al & Lim & BsLo & TxLo & Fence & Msg & Hi & BG & TG & Block & Tx & Warm & Group & ND & Bounds).
destruct(Ybg s tx tx_rows fresh row Tx Member)as(pre & item & post & _ & (Slot & _)).
destruct(YkP s t(record_offset row) "k" tx(Yv item)key(proj1 M)TG Slot Key Run)
as(en & fin & rv & T & K & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yv item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
apply(YCK fin t _ _ Exit).
exact(Yhja en fin bs pl rows n bo arr tx log builder msg fence first addr row _ key(n2w 1)rv
(Ycd s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YCK s en _ _ Entry C)Member SlotE Me T K V Body).
Qed.
End QbOv.

Module Qamw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QdV QaA Qbe QaB QlV QcH QJf Q3j QjB QY QT QU Qbd Qdl Qbg QLH QrT QdL QQ QcQ Qa6 Qgr Qbc Qat Qab QbD Qac Qag Q1r QWI QN Qaq Qar Qaz QaO Qad Qam QaT Qcd Qae.
Open Scope N_scope.

Import extra.
Local Opaque evaluate Yi guestAst.


Lemma Ya2G {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first:
Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->
YbB s ws row kb bs pl rows n bo arr tx log builder msg fence first ->YbB t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Eq D B;refine(Yxj ws row kb bs pl rows n bo arr tx log builder msg fence first s t _ _ D B _).
- intros k _;now rewrite(f_equal snd Eq:globals t=globals s).
- now rewrite(f_equal snd Eq:globals t=globals s).
- intros q _;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Y0N {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first:
YbB x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
YdA x y(w2n(YE bs))52 ->
YbB y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros((h & H & A & Cap & Low & Ready) & Clear & Gap & hp & old & fresh & warm & Layout & Sep)
(Lo & Hi)G D B W.
split.
- exists h;split;[unfold Yo;rewrite G;exact H|].
split;[exact A|split;[exact Cap|split;[exact Low|]]].
refine(Yh4 x y h h ws item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a R C;specialize(Clear b len R);unfold YA,YS in *;apply W;lia.
- split;[exact Clear|split;[exact Gap|]].
exists hp,old,fresh,warm;split;[|exact Sep].
pose proof Layout as(P & Al & Lim & _ & TF & FM & _ & _ & _ & _ & _ & _ & _ & Gr & _).
assert(Py:Yo y hp)by(unfold Yo;rewrite G;exact P).
refine(Yqk x y bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout
Py Al(conj(N.le_refl _)Lim)ltac:(now rewrite G)ltac:(now rewrite G)D B _).
intros a[C|[C|[C|(r & b & len & I & S & C)]]];apply W;unfold YA in C;try lia.
assert(Key:YR bs pl rows n bo arr tx log builder fence first(YE bs)64)
by(left;left;right;right;right;left;left;left;split;reflexivity).
pose proof(proj2(proj1 Gr r I)_ _ _ _ Key S)as Away;unfold YS in Away;lia.
Qed.

Lemma YhSC {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first buf:
YbB s ws row kb bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->
mapped s ->Ya s(strlit "k")buf ->evaluate(YdR 40 "k",s)=(None,t) ->
YbB t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Prefix(hp & item & Ptr & Slot & Row & Size & Older)M K Run.
pose proof Prefix as(_ & _ & _ & h & old & fresh & warm & (H & Al & Limit & _ & _ & _ & _ & _ & _ & TG & _) & _).
unfold Yo in H;rewrite Ptr in H;injection H as <-.
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(YkP s t 40 "k" tx(Yv item)buf(proj1 M)TG Slot K Run)as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en tx 40=Word(Yv item))
by(change(Yj(Yl en)tx 40=Word(Yv item));rewrite Entry;exact(proj2 Slot)).
refine(YcD fin t ws row kb bs pl rows n bo arr tx log builder msg fence first Exit _).
refine(YbDt en fin ws row kb bs pl rows n bo arr tx log builder msg fence first transaction_fields(Build_record_table 40 52 56 8)item hp buf(n2w 1)ret
(YcD s en ws row kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)Member Field(YhL s en hp item Entry Row)Pe Al Limit _ Me T Key V Body).
left;left;rewrite Size;lia.
Qed.
Theorem Yf3h {F}(s t:state 64 F)ws row kb bs pl rows n bo arr tx log builder msg fence first ret:
let buf:=YE bs in
YbB s ws row kb bs pl rows n bo arr tx log builder msg fence first ->YfC s tx buf ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->
mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->
YbB t ws row kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf Prefix Cache Lo Floor M Buf Run.
pose proof Prefix as(_ & _ & _ & hp & _ & _ & _ & (Ptr & Al & Lim & BsFit & TxFit & Fence & Msg & First & _) & _).
destruct(YMB _(YbP 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)
as[Data|(en & last & At & Body & Before & Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
exact(Ya2G s t ws row kb bs pl rows n bo arr tx log builder msg fence first Data D B Prefix).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
pose proof(Ya2G s en ws row kb bs pl rows n bo arr tx log builder msg fence first Before De Be Prefix)as Pre.
assert(Ce:YfC en tx buf)by(apply(Yxr s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs & b & ls & rt & val & z & last' & A & L & Make & Tail & Close).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YPT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(Yjn entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz & Around).
pose proof(Y0N entry z ws row kb bs pl rows n bo arr tx log builder msg fence first(YcD en entry ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pre)
(conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Ck.
assert(Centry:YfC entry tx buf)by(exact(Yxr en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YaCc entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in * end.
destruct(YaB(YdR 40 "k")_ _ _ _ eq_refl Tail)as(mid & Write & Last).
assert(Mu:mapped u)by exact(YP _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YP _ _ _ _ Write Mu)as Mm;pose proof(YP _ _ _ _ Run M)as Mt.
pose proof(Ydf _(YbP 8)YIi(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:YfC u tx buf)by(exact(Yxr z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YhSC u mid ws row kb bs pl rows n bo arr tx log builder msg fence first buf(YcD z u ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Ck)Cu Mu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
exact(Ya2G mid t ws row kb bs pl rows n bo arr tx log builder msg fence first All D B Imid).
Qed.
End Qamw.

Module QbJU.
Import QxD.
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
Import QaLP QaAn Qtj Qpa QCE QaGd QcsT Qbge Qas QA6 QgW Qcj QY QT QzQ QsA Qdl FirstDirectRows Qt5 QAK Qp7 Qap QaD QD8 QQ Qa6 Qgr Qat QaC Qac QbA QaG QN Qar Qaz Qby QDy QaO Qsz Qa4 Qav.
Import QcYJ QbOv Q0P Qsk QjB QlV QJf Qamw.
Import Qmy Qaq QaA Qbn.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.

 
Lemma Ya95 {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a b prior kbuf address lo items v:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->YG ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->
YeH c fl ev a b ->Ybf c ev msg ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
G c ->R c ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->
(forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory c ptr) /\
G t /\R t /\
(forall addr,YeJ c bs addr ->YeJ t bs addr) /\
forall ws cache kb,YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YbB t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Fr Ev Sk Car Links Order PL Gap After O BA Low Gc Rc Run.
pose proof(proj1 M)as C.
pose proof Car as(_ & _ & _ & Wb0 & _).
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rx.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yh guestFn_warm_storage_key body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs1 & b1 & ls1 & rt1 & v1 & z1 & u1 & _ & L1 & Run1 & Tail & ->).
assert(Cc:code c=Yi)by exact C.
unfold lookup_code in L1;lazymatch type of L1 with context[code ?st]=>assert(Cst:code st=Yi)by exact C;rewrite Cst,YDB in L1 end;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
set(c1:=set_locals(FEMPTY |++ list.ZIP(map fst[(strlit "addr",One);(strlit "key",One)],vs1))(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ v1 C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
assert(C1:code z1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run1)C).
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
destruct(YaaA c1 z1 bs pl rows n bo arr tx log builder msg fence first ev fl a b Rc1(Yh5 c c1 fl ev a b eq_refl Car)Links Fr Order D1 B1 U1)as(Car1 & Lz1).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in Tail.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(m & Em & Er).
destruct(YbI _ _ x1 m None Em Logic.I)as(vs2 & p2 & ls2 & rt2 & v2 & u2 & A2 & Lk2 & Run2 & _ & ->).
assert(Cx1:code x1=Yi)by exact C1.
assert(Ev1:FLOOKUP(globals x1)(strlit "ev")=Some(ValWord ev))by(change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));rewrite G1;exact Ev).
assert(Kl:FLOOKUP(locals x1)(strlit "k")=Some(ValWord(YE bs)))by(unfold x1;lk;reflexivity).
destruct(Yav3 x1 ev(YE bs)vs2 p2 ls2 rt2 Cx1 Ev1 Kl A2 Lk2)as(tab & -> & Slot & T & K & V).
set(e:=set_locals ls2(dec_clock x1))in *.
pose proof Car1 as(_ & Pb1 & _).
assert(Tb:Yv b=tab)by(rewrite Pb1;unfold Y8;change(memory z1)with(memory x1);unfold Yj in Slot;rewrite Slot;reflexivity).
assert(Field:Yj e(owner_record warm_fields bs tx msg)(record_offset(Build_record_table 160 52 56 4))=Word(Yv b)).
{ unfold Yj in *;cbn[owner_record record_offset];rewrite Tb;exact(YabN x1 _ _ tab Slot(proj2 Lz1)). }
assert(Re:Yak e bs pl rows n bo arr tx log builder msg fence first)
by exact(Yhy z1 e _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl).
pose proof Re as(hp & old & fresh & warm & Layout).
pose proof Layout as(Hp & Al & Lim & _ & _ & _ & _ & _ & _ & _ & _ & _ & Wm & Gr & _ & Bounds).
destruct(YSu e hp fl ev msg old fresh warm a b _ Wm Gr(Yh5 z1 e fl ev a b eq_refl Car1)Lz1)as(Warm & _ & Tb2).
assert(Me:mapped e)by(split;[exact Cx1|change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]).
assert(Ge:G e).
{ apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 e eq_refl).
exact(YV6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
assert(Rentry:R e).
{ apply(YcK z1 e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDo c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(YcK c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)). }
change(Yj e msg 160=Word(Yv b))in Field.
pose proof Ge as(_ & (WarmOrder & _) & _).
pose proof(proj1(proj1 Ge))as(_ & _ & _ & _ & _ & _ & _ & _ & TF & FM & _).
assert(Q:YIV(Yv b)(array_order(table_arrays_at b))(YcT(table_arrays_at b))
(YE bs)hp(Yas b)).
{ destruct WarmOrder as(A & B).
unfold Y8 in B;unfold Yj in Field;rewrite Field in B.
change(w2n(Y8(memory e)msg 152)+88<=w2n(Yv b))in B.
left;left;rewrite Wb0;lia. }
rewrite <-Tb in T.
assert(Final:Yl(YcP c u1(strlit "k"))=Yl u2).
{ change(Yl u1=Yl u2).
rewrite evaluate_eqn in Er;cbn[evaluate_body eval]in Er;destruct(_<=?_)in Er;injection Er as _ <-;reflexivity. }
split.
{ intros ptr Lo Hi.
change(memory(Yl(YcP c u1(strlit "k")))ptr=memory c ptr);rewrite Final.
assert(Own:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88)).
{ left;left;unfold Ybp;do 5 right;auto. }
destruct(Bounds _ _ Own)as(Lb & Sz & Top).
assert(I:List.In b((old++fresh)++warm))by(apply in_or_app;right;rewrite Warm;right;now left).
destruct(proj1 Gr b I)as(Rd & Sep).
change(memory u2 ptr=memory c ptr).
rewrite(YjU e u2 hp b _ _ v2 Rd Hp Lim Me T K V Run2 _ _ ptr Lb Sz Top
(proj1(YeZ _ _)Sep _ _ Own)ltac:(unfold YA;change(w2n(n2w 88:word 64))with 88;lia)).
apply U1;left;lia. }
split.
- apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 _ Final).
exact(Ydji head e u2 bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first b hp _ _ v2 Me Ge
Before Low ltac:(lia)ltac:(lia) (or_intror Field)Tb2 Hp Q T K V Run2).
- split;[|split].
+ apply(YcK u2 _ bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Final).
exact(Yd4K e u2 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items b hp _ _ v2 Me After Rentry
(or_intror Field)Tb2 Hp Q T K V Run2).
+ intros addr Key.
pose proof(YbDe c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(YhW c c1 bs addr eq_refl Key))as Kz.
apply(YhW u2 _ bs addr Final).
exact(Yhns e u2 bs pl rows n bo arr tx log builder msg fence first addr hp old fresh warm b _ _ v2
Layout ltac:(rewrite Warm;right;now left) (YhW z1 e bs addr eq_refl Kz)Me T K V Run2).
+ intros ws cache kb Prefix.
pose proof(Y0N c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcD c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)Order G1 D1 B1 U1)as Cz.
apply(YcD u2 _ ws cache kb bs pl rows n bo arr tx log builder msg fence first Final).
exact(YbDt e u2 ws cache kb bs pl rows n bo arr tx log builder msg fence first warm_fields
(Build_record_table 160 52 56 4)b hp _ _ v2
(YcD z1 e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)
(or_intror(or_introl eq_refl))Field Tb2 Hp Al Lim Q Me T K V Run2).
Qed.
End QbJU.

Module QbGA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QJf QjB QPb Qtj QaAD Qpa QaUx Qbez QaA7 QCE Qaqw QbJU Qas QT Qa2 QsA Qt5 Qy3 Qp7 QZ Qap Qij QaD QeP QdN QQ Qa6 Qbc Qsk Q0P Qab QhY Qao QJ Qac QN Qa3 Qaz Qby Qae.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.


Import ListNotations.
Local Example warm_ev:call_global_check(strlit "ev")(preserves_key(strlit "ev")8)(Yh guestFn_warm_storage_key)=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YdXW {F}(head h x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
lreach(Yh guestFn_op_sload)h site x ->YJ site f args ->YGd f=true ->
QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) ->
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->
G x ->R x ->
FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev) /\G y /\R y /\
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory y ptr=memory x ptr) /\
(forall addr,YeJ x bs addr ->YeJ y bs addr) /\
forall ws cache,YbB x ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YbB y ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low At Here Allow En Run Ex Sx Gx Rx.
assert(KB:w2n kb+128<=w2n bs)by lia.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
set(c:=set_locals ls(dec_clock x))in *.
unfold YGd in Allow;apply existsb_exists in Allow as(q & I & E);apply bool_decide_spec in E;subst q.
destruct(classic(f=strlit "warm_storage_key"))as[->|Other].
{ pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yv5)as ->.
pose proof(YXX h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(YahP h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr
(proj2(proj2 Links))Kb K88 KB Sk Order Cold x site _ args At Here(or_introl eq_refl))as((_ & _ & _ & L) & _ & Ready).
destruct(Ready eq_refl)as(fl & a' & b' & Car & _).
destruct(Ya95 head c y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
ev fl a' b' prior kbuf address lo items v Mx Fr Ex Sx(Yh5 x c fl ev a' b' eq_refl Car)L
Order PL Gap After O BA Low(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run)
as(Warm & Gy & Ry & Key & Cache).
split.
- exact(eq_trans(YbD(strlit "ev")_(Ybw _ 8)_ warm_ev c y _ C Run)Ex).
- split;[exact Gy|split;[exact Ry|split;[intros ptr Lp Up;exact(Warm ptr ltac:(lia)Up)|split]]].
+ intros addr K;exact(Key addr(YhW x c bs addr eq_refl K)).
+ intros ws cache K;exact(Cache ws cache kb(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl K)). }
assert(Foot:globals y=globals x /\
((forall u,w2n u+8<=w2n Yy ->memory y u=memory x u) \/
YdA x y(w2n kb)32 \/YdA x y(w2n(YE bs))52)).
{ cbn[List.map List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];[ | | | |contradiction].
- destruct(YW9 x ev(strlit "stack_pop")args 1 _ ls rt _ y eq_refl Mx Fr Ex En Run Logic.I)as(A & _ & _ & W).
split;[exact A|left;exact W].
- pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Ywn guestFn_op_sload h x y site args body ls rt _ kb
(or_introl eq_refl)(proj1 M)Kb Fit At Here En Run Logic.I)as(A & W).
split;[exact A|right;now left].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YJT)as ->.
destruct(YKH c y v(YE bs)C Sx ltac:(pose proof(w2n_lt log);lia)Run)as(A & _ & _ & _ & W & _).
split;[exact A|right;right;exact W].
- pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Qy3.charge_lookup)as ->.
destruct(YI8 c y ev v Ex Run)as(A & W).
split;[exact A|left].
destruct Fr as(Start & Top & _);change scratchEnd with 2965299200 in Top;change scratchStart with(w2n Yy)in Start.
intros u H;apply W;intros ->;rewrite Yq in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Foot as(Gl & W);split;[now rewrite Gl|].
destruct(Yaeq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl D B W)as(Gy & Ry & Rest).
split;[exact Gy|split;[exact Ry|split;[|exact Rest]]].
intros ptr Lp Up.
destruct W as[Heap|[Key|Block]].
- pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
apply Heap;lia.
- apply Key;right;lia.
- apply Block;left;lia.
Qed.

Theorem YcBL {F}(head h x:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped h ->YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
G h ->R h ->YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->
G x /\R x /\YbB x ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
(forall addr,YeJ h bs addr ->YeJ x bs addr) /\site=YayN /\
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory x ptr=memory h ptr).
Proof.
intros builder G R M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low All Gh Rh Ch At Here.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(P:=fun u:state 64 F=>FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev) /\G u /\R u /\
(forall ptr,w2n pl<=w2n ptr ->w2n ptr+8<=w2n bs ->memory u ptr=memory h ptr) /\
YbB u ws cache kb bs pl rows n bo arr tx log builder msg fence first /\
forall addr,YeJ h bs addr ->YeJ u bs addr).
assert(Move:forall u z,Yl z=Yl u ->P u ->P z).
{ intros u z Eq(E & Gu & Ru & Sl & Cu & K).
split;[rewrite(f_equal(@globals 64 _)Eq:globals z=globals u);exact E|].
split;[exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u z Eq Gu)|].
split;[exact(YcK u z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Ru)|].
split;[rewrite(f_equal(@memory 64 _)Eq:memory z=memory u);exact Sl|].
split;[exact(YcD u z ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Cu)|].
intros addr A;exact(YhW u z bs addr Eq(K addr A)). }
assert(Initial:P h)by(exact(conj Ev(conj Gh(conj Rh(conj(fun _ _ _=>eq_refl)(conj Ch(fun addr A=>A))))))).
assert(Calls:YlA(Yh guestFn_op_sload)h P YGd).
{ intros q u f argv bdy ls rt Visit Call Allowed En z v Run Pre.
destruct(Move(Yl u)u eq_refl Pre)as(E & Gu & Ru & Sl & Cu & K).
destruct(YdXW head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b q f argv bdy ls rt v M Links Ev Fr Kb KeyHead K88 Kpl Sk Order PL Gap After O BA Low
Visit Call Allowed En Run E(All q u Visit)Gu Ru)as(Ez & Gz & Rz & Wz & Kz & Cz).
apply(Move z(Yl z)eq_refl);split;[exact Ez|split;[exact Gz|split;[exact Rz|split]]].
- intros ptr Lp Up;rewrite(Wz ptr Lp Up);exact(Sl ptr Lp Up).
- exact(conj(Cz ws cache Cu)(fun addr A=>Kz addr(K addr A))). }
destruct(Ya9L h x P site args(proj1 M)(Move h(Yl h)eq_refl Initial)Calls At Here)as(End & Shape).
destruct(Move(Yl x)x eq_refl End)as(_ & Gx & Rx & Sl & Cx & Kx).
exact(conj Gx(conj Rx(conj Cx(conj Kx(conj Shape Sl))))).
Qed.
End QbGA.

Module Qbwx.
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
Import QxD Q4u QaUx QahW QdP QY QT QU QxC Qy3 QZ Qap QkV QQ QjK Qao QJ Qi8 QN Qa3.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Lemma YbQi {F}(h x:state 64 F)ev cm target kb:
mapped h ->YG ev ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->
lreach(Yh guestFn_op_sload)h YayN x ->
Ya x(strlit "target")target.
Proof.
intros M Fr Ev Kb Fit Top Away Ptr Cell L.
pose proof(proj1 M)as C.
pose proof(YsU ev Fr)as(End & Lo).
change scratchEnd with 2965299200 in End.
assert(Small:scratchStart<dimword 64)by(vm_compute;reflexivity).
cbn[Yh guestFn_op_sload body]in L.
apply Yhi in L;destruct L as[[E0 _]|(b1 & ls1 & rt1 & v1 & z1 & En1 & Run1 & _ & _ & L)];[discriminate E0|].
destruct(Yasw h b1 ls1 rt1 v1 z1 ev C Ev En1 Run1)as(G1 & D1 & B1 & C1 & M1).
set(x1:=set_var(strlit "kv")v1(set_locals(locals h)z1))in L.
apply Yl1 in L;destruct L as[[E0 _]|(v2 & Ev2 & _ & L)];[discriminate E0|].
cbn[eval]in Ev2;change(FLOOKUP(globals z1)(strlit "evm_key_buf")=Some v2)in Ev2;rewrite G1,Kb in Ev2;injection Ev2 as <-.
set(x2:=set_var(strlit "key")(ValWord kb)x1)in L.
apply Yew in L;destruct L as[[E0 _]|[L|(x3 & E3 & L)]];[discriminate E0|destruct(call_leaf _ _ _ _ _ L)as(E0 & _);discriminate E0|].
destruct(YbaI x2 x3 _ _ kb(eq_trans C1 C)ltac:(unfold x2;lk;reflexivity)ltac:(lia)E3)as(G3 & D3 & B3 & C3 & L3 & M3).
assert(Mx:mapped x3).
{ split;[exact(eq_trans C3(eq_trans C1 C))|rewrite D3;change(memaddrs z1=ordinaryDomain);rewrite D1;exact(proj2 M)]. }
assert(Ex:FLOOKUP(globals x3)(strlit "ev")=Some(ValWord ev))by(rewrite G3;change(FLOOKUP(globals z1)(strlit "ev")=Some(ValWord ev));now rewrite G1).
assert(Off:forall i,i<=112 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Px:Yj x3 ev 112=Word cm).
{ unfold Yj;rewrite M3 by(right;rewrite Off by lia;lia);change(memory z1(ev+n2w 112)%w=Word cm).
rewrite M1;[exact Ptr|intros E;apply(f_equal w2n)in E;rewrite !Off in E by lia;lia]. }
assert(Cx:Yj x3 cm 32=Word target).
{ assert(A:w2n(cm+n2w 32)%w=w2n cm+32)by(rewrite Yq by lia;reflexivity).
unfold Yj;rewrite M3 by(rewrite A;lia);change(memory z1(cm+n2w 32)%w=Word target).
rewrite M1;[exact Cell|intros E;apply(f_equal w2n)in E;rewrite A,Off in E by lia;lia]. }
apply Yl1 in L;destruct L as[[E0 _]|(v4 & Val & _ & L)];[discriminate E0|].
assert(V:[v4]=[ValWord target]).
{ apply(YazK x3 ev cm target _ Mx Fr Ex Px Cx).
change(eval x3 YHw=Some v4)in Val;cbn[OPT_MMAP];now rewrite Val. }
injection V as ->.
unfold Ya;lazymatch type of L with lreach ?root _ _ _ =>
rewrite(YiQ(strlit "target")root _ _ _ ltac:(vm_compute;reflexivity)L)end.
lk;reflexivity.
Qed.

Lemma YaRR {F}(x:state 64 F)target args p ls rt:
code x=Yi ->Ya x(strlit "target")target ->
YJ YayN(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
p=Yfg /\Ya(set_locals ls(dec_clock x))(strlit "addr")target.
Proof.
intros C T[_ <-] (vs & A & L & _).
change(OPT_MMAP(eval x)[Var Local(strlit "target");Var Local(strlit "key")]=Some vs)in A.
unfold Ya in T;cbn[OPT_MMAP eval]in A;rewrite T in A.
destruct(FLOOKUP(locals x)(strlit "key"))as[key|]eqn:K;rewrite ?K in A;try discriminate A.
injection A as <-.
assert(Fn:FLOOKUP Yi(strlit "get_storage")=
Some([(strlit "addr",One);(strlit "key",One)],(Yfg,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
split;[reflexivity|unfold Ya;cbn[set_locals locals ZIP map fst];lk;reflexivity].
Qed.
End Qbwx.

Module Q8u.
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
Import QjB QaLN QKl QaD QaG Qaq Qar.
Open Scope N_scope.

 
Definition Ygj bs pl bo tx log msg(fence:word 64)L item:=
Yat(fun b len=>
(b=bs /\len=80) \/(b=tx /\len=72) \/(b=msg /\len=176) \/(b=log /\len=YH) \/
(b=log /\len=w2n fence-w2n log) \/(b=pl /\len=64) \/(b=bo /\len=72) \/
exists r,List.In r L /\YV r b len)item.

Lemma Y9i {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first L ws item kb:
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence L item ->
Yat(YaEx s bs pl rows n bo arr tx log builder msg fence first L)item.
Proof.
intros(_ & _ & _ & hp & old & fresh & warm & Lay & Sep)Gap b len c k I Seg.
destruct I as[[A|[A|[A|[A|(r & (hq & o2 & f2 & w2 & Lay2 & Ext & I) & Sg)]]]]|[A|[A|A]]];
try solve[apply(Gap b len c k);[tauto|exact Seg]].
apply in_app_or in I as[Inner|I].
{ apply(Gap b len c k);[do 7 right;exists r;auto|exact Seg]. }
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bl & Tl & Wl & Gr & _).
pose proof Lay2 as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bo & To & Wo & Gr2 & _).
assert(RdA:forall x,List.In x((old++fresh)++warm) ->Ybb s hp x)by(intros x J;exact(proj1(proj1 Gr x J))).
assert(RdB:forall x,List.In x((o2++f2)++w2) ->Ybb s hq x)by(intros x J;exact(proj1(proj1 Gr2 x J))).
assert(Eo:o2=old)by(apply(Yxw s bs _ hq hp o2 old Bo Bl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;left;exact J).
assert(Ef:f2=fresh)by(apply(Yxw s tx _ hq hp f2 fresh To Tl);intros x J;[apply RdB|apply RdA];apply in_or_app;left;apply in_or_app;right;exact J).
assert(Ew:w2=warm)by(apply(Yxw s msg _ hq hp w2 warm Wo Wl);intros x J;[apply RdB|apply RdA];apply in_or_app;right;exact J).
subst o2 f2 w2.
pose proof(Sep r I c k b len(or_intror Seg)Sg)as Away.
unfold YS in *;tauto.
Qed.
End Q8u.

Module Qbt4.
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
Import QaA Qa6Q QaUw Qbpm Qtj QaV2 Qbh6 QaV5 Qas QY QT Qa2 QU QlY QqH Qqa Qp7 QaD Qj8 QQ Qsk QhJ Qac Qayq QN Qaq Qar QHF QaxV Qad Qcd.
Import Qbn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Yhbq {F}(s t:state 64 F)r:
panSem.code s=Yi ->evaluate(Yh guestFn_record_pre_state_read,s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbD _ _(@Yms F key) (Yh guestFn_record_pre_state_read)
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.

Theorem YbzD {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L key result:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+YH<=w2n tx ->YeJ s bs key ->
G s ->R s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
(forall ptr,88<=w2n ptr ->w2n ptr+8<=w2n bs ->memory t ptr=memory s ptr) /\G t /\R t.
Proof.
intros builder G R M After Ready Before Rows K Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(Yasj s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YFn(YR bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).


pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & Bsg & _).
destruct(Ybn9 s bs key hp H A Ready)as(tab & Slot & Target).
destruct(Yoj s t bs tab result(proj1 M)Bsg Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & Rq & Row & Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj Rq(conj(YhL s en h r Entry Row)Q)). }
destruct(YaIs en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me
(Yui s en bs tx msg fence first O Entry Tables) (or_introl SlotE) (YaaE en O tab key TargetE)T Key V Body)as(Final & Protected & _).
pose proof(Yui fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->YA b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
split.
{ intros ptr Lp Up;apply(Keep(n2w 88)(w2n bs+80-88)ptr).
- left;left;left;unfold Ybp;do 5 right;auto.
- unfold YA;change(w2n(n2w 88:word 64))with 88;lia. }
split;[exact(YftG head s t bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first key result M Before Ready ltac:(unfold Ya;exact K)Run)|].
destruct(Y9X(Yh guestFn_record_pre_state_read)s t hp(Some(panSem.Return result))ltac:(vm_compute;reflexivity)M H A Lim Run Logic.I)as(stop & Ptr & _ & Grow & _).
pose proof(YdjQ s t bs tx msg fence first O hp result Tables M Run H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YA b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(YaKg s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(Yc7 s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(Yc7 t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(YakP s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+ refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
* exact(YaBp t stop _ O _(fun b len Own=>or_introl Own)Gr).
* intros b len Own;exact(Bounds b len(or_introl Own)).
+ intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(Yhbq s t _(proj1 M)Run);cbn;auto.
+ intros a Cell;exact(Keep tx 72 a TxR Cell).
+ intros a Cell;apply(Keep log YH a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+ intros q I b len a;exact(Inner q b len a I).
Qed.
End Qbt4.

Module QbeA.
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
Import QdV QaA Qf8 QbT Qa6Q QaUw Qa5t Qbpm Qtj QaV2 Qbh6 Qpa QaV5 Qas QY Qa2 QU QqH Qqa Qp7 QaD Qj8 QQ Qa6 QhJ Qac QbW Qayq QN Qaq Qar Qaz QHF QaO QaxV Qbm QaT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

 
Lemma YcbV {F}(head s:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop tab(owns:word 64->N->Prop):
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s ->
Yj s tx 24=Word tab ->owns(YE bs)64 ->Yah bs tx ->
YaLm s owns tab(YE bs).
Proof.
intros G D O(_ & Gap)h r P Eq Ready.
pose proof(proj1 G)as(_ & (hp & parts & records & zones & old & fresh & index & H & Dir & Block & Tx & Group & Strong & _) & _).
pose proof(Yc7 s hp h H P)as E;subst h.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
destruct(Ybg s tx _ _ spec Tx Member)as(pre & target & post & Parts & ((_ & Slot) & Size & _)).
change(Yj s tx 24=Word(Yv target))in Slot.
assert(I:List.In target(old++fresh))by(apply in_or_app;right;rewrite Parts;apply in_elt).
assert(target=r)by(apply(Ya6 s hp hp target r(proj1(proj1 Group target I))Ready);congruence).
subst target;right;split.
- apply(Strong r I);right;exists 24;split;[cbn;tauto|exact Slot].
- change(Yas r=52)in Size;rewrite Size.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(pose proof(w2n_lt tx);lia).
split;[exact Fit|intros a(j & Jj & ->)].
exists(YE bs),64;split;[exact O|].
unfold YA;rewrite(Ynn(YE bs)52 j Fit Jj).
assert(Al:aligned 3(YE bs))by(apply aligned_align);apply aligned_w2n in Al;change(w2n(YE bs)mod 8=0)in Al.
pose proof(N.div_mod(w2n(YE bs))8 ltac:(discriminate));lia.
Qed.

Lemma Yhb7 {F}(s t:state 64 F)r:
panSem.code s=Yi ->evaluate(YdR 24 "k",s)=(r,t) ->
forall key,List.In key[journal_key;strlit "journal";strlit "journal_cap"] ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C Run key K.
exact(YbD _ _(@Yms F key) (YdR 24 "k")
ltac:(destruct K as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)s t r C Run).
Qed.

Theorem YaEv {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp prior kbuf address lo L:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo L in
mapped s ->w2n log+YH<=w2n tx ->Yah bs tx ->
G s ->R s ->Ya s(strlit "k")(YE bs) ->evaluate(YdR 24 "k",s)=(None,t) ->
G t /\R t.
Proof.
intros builder G R M After Order Before Rows K Run.
pose proof Rows as(_ & (_ & _ & _ & _ & _ & RM & _ & Ext & _) & _).
pose proof(Yasj s bs pl rows n bo arr tx log builder msg fence first L RM Ext)as Tables.
set(O:=YFn(YR bs pl rows n bo arr tx log builder fence first)L).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).

set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & ws & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _).
destruct(Ybg s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(tab:=Yv item).
set(key:=YE bs).
destruct(YkP s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:YagF en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
split.
- apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp fin t Exit).
exact(Yft5 head en fin bs pl rows n bo arr tx log buf cell dir floor packet endp msg fence first
tab key(n2w 1)ret Me Pre Mark(YcbV head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab _ Pre SlotE(or_introl(or_introl Reg))Order)T Key V Body).
- assert(Q:YaLm en O tab key).
{ exact(YcbV head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab O Pre SlotE(or_introl(or_introl Reg))Order). }
destruct(YaIs en fin bs tx msg fence first tab key(n2w 1)ret O BsR TxR MsgR Me
(Yui s en bs tx msg fence first O Entry Tables)Mark Q T Key V Body)as(Final & Protected & _).
pose proof(Yui fin t bs tx msg fence first O Exit Final)as Own.
assert(Keep:forall b len a,O b len ->YA b len a ->memory t a=memory s a).
{ intros b len a U C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Protected b len a U C). }
destruct(Y9X(YdR 24 "k")s t hp None ltac:(vm_compute;reflexivity)M H A Lim Run Logic.I)as(stop & Ptr & _ & Grow & _).
pose proof(YcEr s t bs tx msg fence first O hp spec "k" key Tables Member M K Run
(or_intror(or_introl eq_refl))H)as Mutable.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & B & _).
assert(Inner:forall q b len a,List.In q L ->YV q b len ->YA b len a ->memory t a=memory s a).
{ intros q b len a I Seg Cell;apply(Keep b len a);[right;exists q;auto|exact Cell]. }
pose proof(YaKg s t bs pl rows n bo arr tx log builder msg fence first L hp stop RM Ext H Ptr Grow Dom B Inner Own)as Et.
destruct RM as(h & old & fresh & warm & Lay).
pose proof(Yc7 s hp h H(proj1 Lay))as E;subst h.
destruct Own as(top & old' & fresh' & warm' & Pt & Al & Hi & BT & TF & FM & MF & Fh & Bs & Ts & Bl & Tl & Wl & Gr & ND & Bounds).
pose proof(Yc7 t stop top Ptr Pt)as E;subst top.
pose proof Lay as(_ & _ & _ & _ & _ & _ & _ & _ & Bs0 & Ts0 & _).
refine(YakP s t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp stop old fresh warm old' fresh' warm' L
Rows Lay _ Grow After Dom B _ _ _ Et Mutable _).
+ refine(conj Pt(conj Al(conj Hi(conj BT(conj TF(conj FM(conj MF(conj Fh(conj Bs(conj Ts(conj Bl(conj Tl(conj Wl(conj _(conj ND _))))))))))))))).
* exact(YaBp t stop _ O _(fun b len Own=>or_introl Own)Gr).
* intros b len Own;exact(Bounds b len(or_introl Own)).
+ intros name I;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];try congruence;
apply(Yhb7 s t _(proj1 M)Run);cbn;auto.
+ intros a Cell;exact(Keep tx 72 a TxR Cell).
+ intros a Cell;apply(Keep log YH a);[left;left;left;right;right;right;left;right;split;reflexivity|exact Cell].
+ intros q I b len a;exact(Inner q b len a I).
Qed.
End QbeA.

Module QaWS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QdV Qf8 QlV QcH QJf QjB QaUw Qa5t Qtj Qbh6 Qpa QbeA QaV5 Qas QY QT Qah QU QlY Qax QQ Qa6 Qsk Qac QN Qar Ql2 Qmd Qaz QaO Qad Qbm QaT Qcd.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example setter_ws:keeps_key(strlit "ws")Ynx(Yh guestFn_htab_set)=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YcKp {F}(s t:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first tab key value ret:
YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
YagF s bs tx tab ->YaLm s(Yma ws item bs pl rows n bo arr tx log builder fence first)tab key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YbB t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros P Slot Q M T K V Run.
pose proof(YDR s ws item kb bs pl rows n bo arr tx log builder msg fence first P)as Tables.
set(O:=Yma ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(YaIs s t bs tx msg fence first tab key value ret O BsR TxR MsgR M Tables Slot Q T K V Run)as(Post & Keep & _).
pose proof Tables as(hp & _ & _ & _ & H & Al & Lim & _).
destruct(Yoy s t hp ret M H Al Lim Run)as(_ & stop & Ptr & _ & Grow & Cap).
destruct P as((h & Old & _ & _ & Low & C) & A & Gap & _).
refine(YNO t ws item kb bs pl rows n bo arr tx log builder msg fence first _ A Gap Post).
unfold Yo in Old,H;rewrite H in Old;injection Old as <-.
destruct Post as(h' & _ & _ & _ & Hp & Align & _).
unfold Yo in Hp,Ptr;rewrite Ptr in Hp;injection Hp as <-.
exists stop;refine(conj Ptr(conj Align(conj Cap(conj Low _)))).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
refine(Yh4 s t hp stop ws item C Grow _ D B _).
- exact(Yao _ _(proj1 decoder_keeps_ws) (_,s)(proj1 M)setter_ws _ _ Run).
- intros b len a Reg Cell;exact(Keep b len a(or_intror Reg)Cell).
Qed.

Lemma YaSl {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp ws cache kb:
let builder:=BuilderKeyBuffer buf in
Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s ->
YbB s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Yah bs tx ->mapped s ->Ya s(strlit "k")(YE bs) ->
evaluate(YdR 24 "k",s)=(None,t) ->
YbB t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros builder Before Prefix Order M K Run.
pose proof(proj1(proj1 Before))as Tables.
set(spec:=Build_record_table 24 52 56 32).
assert(Member:List.In spec tx_rows)by(unfold spec,tx_rows;cbn[List.In];tauto).
pose proof Tables as(hp & os & fs & warm & H & A & Lim & _ & _ & _ & _ & _ & _ & Tsg & _ & Tx & _).
destruct(Ybg s tx _ _ spec Tx Member)as(pre & item & post & Parts & (Slot & _)).
set(tab:=Yv item).
set(key:=YE bs).
destruct(YkP s t 24 "k" tx tab key(proj1 M)Tsg Slot K Run)
as(en & fin & ret & T & Key & V & Entry & Body & Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx 24=Word tab)by(change(Yj(Yl en)tx 24=Word tab);rewrite Entry;exact(proj2 Slot)).
pose proof(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp s en Entry Before)as Pre.
assert(Mark:YagF en bs tx tab)by(right;exists spec;split;[exact Member|split;[cbn;tauto|exact SlotE]]).
pose proof(active_key_region bs pl rows n bo arr tx log builder)as Reg.
apply(YcD fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
refine(YcKp en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret
(YcD s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)Mark _ Me T Key V Body).
refine(YcbV head en bs pl rows n bo arr tx log buf cell dir msg fence first floor packet endp tab _ Pre SlotE _ Order).
left;now left.
Qed.

Lemma YaMy {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb key result:
YbB s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YeJ s bs key ->mapped s ->Ya s(strlit "addr")key ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return result),t) ->
YbB t ws cache kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Prefix Ready M K Run.
pose proof(YDR s ws cache kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
pose proof Tables as(hp & os & fs & warm & H & A & Lim & _ & _ & _ & _ & _ & Bsg & _).
destruct(Ybn9 s bs key hp H A Ready)as(tab & Slot & Target).
destruct(Yoj s t bs tab result(proj1 M)Bsg Slot Run)
as(en & fin & ret & addr & Entry & Exit & Input & T & Key & V & Body).
unfold Ya in K,Input;rewrite K in Input;injection Input as <-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en bs 72=Word tab)by(change(Yj(Yl en)bs 72=Word tab);rewrite Entry;exact(proj2 Slot)).
assert(TargetE:mark_key en tab key).
{ destruct Target as(h & r & P & Rq & Row & Q);exists h,r;split.
- change(Yo(Yl en)h);now rewrite Entry.
- exact(conj Rq(conj(YhL s en h r Entry Row)Q)). }
apply(YcD fin t ws cache kb bs pl rows n bo arr tx log builder msg fence first Exit).
exact(YcKp en fin ws cache kb bs pl rows n bo arr tx log builder msg fence first tab key(n2w 1)ret
(YcD s en ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Prefix)
(or_introl SlotE) (YaaE en _ tab key TargetE)Me T Key V Body).
Qed.
End QaWS.

Module QaRR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import panLang.
Import QaDt QY QT Qa2 FirstDirectRows Qt5 QZ QbF Qap QFC QaE Qij QdN QQ Qa6 QhJ Qcf QJ QN Qaz Qby.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import list.
Import ListNotations.

Local Example warm_globals:
forallb(fun k=>call_global_check k(enabled(YEu k))(Yh guestFn_warm_storage_key))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.

Lemma Yalv {F}(x z:state 64 F)ev rec floor:
YG ev ->floor<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->
(forall addr,floor<=w2n addr ->memory z addr=memory x addr) ->
Ya0 x ev rec ->Ya0 z ev rec.
Proof.
intros(_ & Roof & _)Gap Gk Mem(V & C & B & Stack).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yj z ev i=Yj x ev i).
{ intros i Small;unfold Yj;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YD;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold Ybd in *;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
Qed.

Lemma Ya0p {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec a b args p ls rt v:
mapped x ->YG ev ->Ya0 x ev rec ->
YcZ x bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals x)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
QJ.entry_call x(strlit "warm_storage_key")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Ya0 z ev rec.
Proof.
intros M Fr Live(R & _ & Links)K Order En Body.
pose proof(proj1 M)as C.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En Yv5)as ->.
refine(Yalv x z ev rec scratchStart Fr(proj1 Fr)_ _ Live).
- intros k In;exact(YbD k _(@Yms F k)_(proj1(forallb_forall _ _)warm_globals k In)
(set_locals ls(dec_clock x))z _ C Body).
- pose proof(Yhy x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ R eq_refl eq_refl eq_refl eq_refl)as R'.
exact(YalL(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v
M R' (proj1 Live)Fr Links K Order Body).
Qed.
End QaRR.

Module QpV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN Qds QaY Qadf.

Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QjA Qf7 QnQ QbS Qaq QhU Qxo.
Import QK1 Qcc Qbh QqM QCq.
Import QBm QDE Qjz.
Import QFV QdS Qb8 Qcf QdX Qpf.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QcP Qbo Qah QbU.
Import QfF.
Import Qak QY.
Import QgR QeL Qam Qao Qbg Qa6 Qhw QeT Qaf.
Import QeO QbF QaK Qkt QaH Qay.
Import QjP Qh9.
Import QmC QlM.
Import QdN QO3 QQX.
Import Qeg.
Import QT2 QUi.
Import QUr QAj.
Import Qjp QjL Qq7 Qbh Qeq.

Import Qni QdO Qjg.
Import Qd6 QyW QVD QcW Qkw.
Import QUN QGC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QK1 Qjz QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad QBm QDE QdS Qcf QdX Qpf Qgb QjE QoK QaV.
Import QeN QiY QaE.
Import QhH Qel.
Import Q06 QjA.
Import QsS QSr QeX QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt Qk5 QCq.

Import Qab4 ProtectedGlobal Q1w Q8s QZq QxX Q19 Qac6.
Import QiZ Qet Qaw QOF QeJ Qt3 QMF QnQ Qf7.
Import QakF Qahi Qa2 QbV QBl QBF Qom Qae QbL Qat Qiu Qd9 Qbe Qbv QQ QabM Qaje Q95 Qxl Qav QgM QlG Qa3 Qbr Qag QHj Qjf Qgw Qia QpG Qfq Qxp QjM QBq Qkp.
Import QhS QZ QbQ Qer Qab Qaa QB3 Qon QRW QsG Qb8.
Import SourceSemantics.
Import Qaco QaK QiU Qsl QeO QhH QR8 Qgw Qel Qac QsS QeX QaH.
Import Qamt Qaot Qafx QWz Qj3 Qv6.
Import QbA Qp2.
Import QagM QaF QFK Qae0 Qa2 Qbq QcK QeL QoH Qaim Qqk Qqs QZq QHj.
Import Qbg Qjf.
Import QaB.
Import QxX Qet Qaw QbQ Qxl QjR QkZ Qnv Qh1 Qkb Qbe QeV Qj6 Qxp QjM QbV Qer Qbv QaJ Qbc QhF Qom QhS Qa3.
Import Q4k QCD QaM QoB.

Import Qajf QeX QacI Qk5.

Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import QAx Qqi.
Import MessageFields Qm4 Ql3 QdO QMG QlO QdX QaE Qcf.
Import Qaou Qeg QRJ Qjn QtS QeV QanE QjN Qbg.
Import QBE Qet.
Import Qp1 QHj Qfq Qafx QoH.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma Yawz {F}(s t o:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,(forall i,List.In i Yjf ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->
Ydo o s ev rec ->Ydo o t ev rec.
Proof.
intros Fe Gap Gl Keep(Sx & Os).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Ycz s ev rec Sx)as Rlo.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a).
{ intros a A;apply Keep;intros i I E;subst a.
assert(Ii:i<=216)by(cbn in I;intuition lia).
destruct A as[A|[A|(j & J & E)]];[rewrite Off in A by lia;lia|rewrite Off in A by lia;lia|].
apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in J;intuition lia);cbn in I,J;intuition lia. }
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
- apply(YcPO s t ev rec Fe Gap);[intros k _;rewrite Gl;reflexivity|intros i I;apply Kp;right;right;exists i;split;[cbn in *;intuition|reflexivity]|intros off O;apply Kp;left;rewrite Ro by lia;lia|exact Sx].
- intros a A;rewrite Kp;[exact(Os a A)|].
destruct A as([(off & L & ->)|Hi] & _);[left;rewrite Ro by lia;lia|right;left;exact Hi].
Qed.

Lemma Yagp {F}(s t o:state 64 F)ev rec a e:
YuS Yjf a e=true ->YG ev ->w2n rec+104<=w2n ev ->
Ydo o s ev rec ->evaluate(panLang.Store a e,s)=(None,t) ->Ydo o t ev rec.
Proof.
intros Safe Fe Gap Bs Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[dst]| |]|]eqn:A,(eval s e)as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(Yzq _ _ _ s ev dst v Safe(proj1(proj1(proj1 Bs)))A V)as(i & scalar & In & -> & ->).
exact(Yawz s t o ev rec Fe Gap(proj2(Ybi _ _ _ _ Run))
(fun addr Away=>proj2(proj2(YbE _ _ _ _ _ _ A V Run))addr(Away i In))Bs).
Qed.

Lemma Yb2A {F}(s t o:state 64 F)ev rec:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Ydo o s ev rec ->evaluate(Yo2,s)=(None,t) ->Ydo o t ev rec.
Proof.
intros M Fr Gap Bs Run;pose proof(proj1(proj1(proj1 Bs)))as Ev.
assert(Gl:globals t=globals s).
{ apply fmap_eq_flookup;intro k;exact(YbD k _(Ybw k 3)(Yo2)ltac:(vm_compute;reflexivity)s t None(proj1 M)Run). }
apply(Yawz s t o ev rec Fr Gap Gl);[|exact Bs].
rewrite evaluate_eqn in Run;cbn[Yo2 evaluate_body]in Run;destruct(eval s _)as[[[w]| |]|]eqn:Test;try discriminate Run.
destruct(negb _)in Run;[|rewrite evaluate_eqn in Run;injection Run as <-;reflexivity].
assert(Fn:FLOOKUP(panSem.code s)(strlit "credit_state_gas_refund")=Some([(strlit "amount",One)],(Yh guestFn_credit_state_gas_refund,One)))by(rewrite(proj1 M);vm_compute;reflexivity).
destruct(YT2 s t _ _(panLang.Const(n2w 183600))(n2w 183600)_ Fn eq_refl Run)as(out & z & Call & ->).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Dom:forall i,List.In i[64;72;192] ->memaddrs s(ev+n2w i)%w).
{ intros i I;apply(Yca s ev i M Fr);destruct I as[<-|[<-|[<-|[]]]];lia ||reflexivity. }
pose proof(YbjC entry z ev _ _ _(n2w 183600)out(proj1 M)Ev eq_refl Dom(Ybo entry ev 64)(Ybo entry ev 72)(Ybo entry ev 192)Call)as(_ & _ & _ & Other).
intros addr Away;apply Other;apply Away;cbn[Yjf List.In];auto 8.
Qed.

Lemma YeFj {F}(s t o:state 64 F)ev rec r:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Ydo o s ev rec ->evaluate(YHU,s)=(r,t) ->YaU r ->Ydo o t ev rec.
Proof.
intros M Fr Gap Qs Run Flow.
set(Q:=fun x=>Ydo o x ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _ B;exact(YqN o x y ev rec E B)).
assert(Calls:forall site f args,YcE f=true ->YJ site f args ->YcC YHU s Q site f args)
by(intros site f args Se Here;exact(YjI YHU s o ev rec site f args M Fr Gap Se Here)).
exact(YtX YHU s Q Transfer _(Yoq YHU s Q Transfer YcE Calls M 2)M YHU reject_push_effect s r t(reached_root _ _)Qs Run Flow).
Qed.

Lemma YjsK {F}(s t o:state 64 F)ev rec rv:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Ydo o s ev rec ->evaluate(YOy,s)=(Some(panSem.Return rv),t) ->Ydo o t ev rec.
Proof.
intros M Fr Gap Is Run;rewrite reject_refund_shape in Run.
destruct(YaB(Yt5 64 "gas")_ _ _ _ eq_refl Run)as(u & A & Rest).
destruct(YaB(Yt5 72 "reservoir")_ _ _ _ eq_refl Rest)as(v & B & End).
destruct(YaB Yo2 _ _ _ _ eq_refl End)as(w & Cond & Push).
pose proof(Yagp s u o ev rec(Yfl(strlit "ev")64)(Op Add[Ya7(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yagp u v o ev rec(Yfl(strlit "ev")72)(Op Add[Ya7(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YP _ _ _ _ B(YP _ _ _ _ A M))as Mv.
pose proof(Yb2A v w o ev rec Mv Fr Gap Iv Cond)as Iw.
exact(YeFj w t o ev rec _(YP _ _ _ _ Cond Mv)Fr Gap Iw Push Logic.I).
Qed.

 
Theorem YaJ3 {F}(s t:state 64 F)ev rec flag:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Yaw s ev rec ->
evaluate(Ybm,s)=(Some(panSem.Return flag),t) ->flag<>ValWord(n2w 1) ->
flag=ValWord(n2w 0) /\Ydo s t ev rec.
Proof.
intros M Fr Gap Sx Run Reject.
pose proof Sx as((Ev & Cur & (empty & Empty) & Placed) & _).
destruct(Yb8H s t ev empty flag(proj1 M)Ev Empty Run Reject)as(Zero & u & last & At & Branch & End & Gl & Mem).
split;[exact Zero|].
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:Ydo s u ev rec).
{ apply(Yawz s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjf List.In]in *;tauto. }
pose proof(YjsK u last s ev rec flag Mu Fr Gap Iu Branch)as Il.
apply(YqN s last t ev rec);[|exact Il].
unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity.
Qed.

Definition rjbL {F}(o:state 64 F)ev rec(x:state 64 F):=Ydo o x ev rec /\Yab x ev /\Y7 x.

Lemma rjbL_data {F}(o x y:state 64 F)ev rec:
Yx y=Yx x ->rjbL o ev rec x ->rjbL o ev rec y.
Proof.
intros E(Ix & Bf & Ba);split;[exact(YqN o x y ev rec E Ix)|split].
- exact(Yej x y ev E Bf).
- unfold Y7,YaL in *;rewrite(f_equal snd E:globals y=globals x);exact Ba.
Qed.

Lemma YdDN {F}(s t o:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->
Ydo o s ev rec ->Ydo o t ev rec.
Proof.
intros Fe Gap Gl Kp(Sx & Os).
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Ycz s ev rec Sx)as Rlo.
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yq;change(dimword 64)with 18446744073709551616;lia).
split.
- apply(YcPO s t ev rec Fe Gap);[intros k _;rewrite Gl;reflexivity|intros i I;apply Kp;right;right;exists i;split;[cbn in *;intuition|reflexivity]|intros off O;apply Kp;left;rewrite Ro by lia;lia|exact Sx].
- intros a A;rewrite Kp;[exact(Os a A)|].
destruct A as([(off & L & ->)|Hi] & _);[left;rewrite Ro by lia;lia|right;left;exact Hi].
Qed.

Lemma rjbL_write {F}(s t o:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->
rjbL o ev rec s ->rjbL o ev rec t.
Proof.
intros Fe Gap Gl Kp(Ix & Bf & Ba).
split;[exact(YdDN s t o ev rec Fe Gap Gl Kp Ix)|split].
- apply(Yio s t ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold Yj;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
- unfold Y7,YaL in *;rewrite Gl;exact Ba.
Qed.

Lemma YarP {F}(x z o:state 64 F)ev rec a e r:
YuS[72;184]a e=true ->YG ev ->w2n rec+104<=w2n ev ->
rjbL o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaU r ->rjbL o ev rec z.
Proof.
intros Sq Fe Gap Ix Run Flow.
pose proof Ix as((Sx & _) & _);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(rjbL_write x z o ev rec Fe Gap(proj2(Ybi _ _ _ _ Run)));[|exact Ix].
intros addr Aw;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j & J & E1)]];
[rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia
|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.

Lemma YEE {F}(start x z o:state 64 F)site ev rec args p ls rt r:
panSem.code start=Yi ->reached QG.entry_call start site x ->YJ site(strlit "extend_memory")args ->mapped x ->
YG ev ->w2n rec+104<=w2n ev ->rjbL o ev rec x ->
QJ.entry_call x(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
rjbL o ev rec z.
Proof.
intros Cs Root Here Mx Fe Gap((Sx & Ox) & Bf & Ba)Enter Body Fl.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(YcX,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs & _ & Found & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in *.
assert(Hit:reached QG.entry_call start YcX u).
{ eapply reached_child;[exact Root|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjP _(Yju 4)YcX ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body). }
destruct(Yrr start u Cs Hit)as(amount & Arg & Small).
destruct(YoQ u z ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz & Bz & Az & _ & Hz & _).
split;[split;[exact Sz|]|exact(conj Bz Az)].
intros a A;rewrite(Hz a);[exact(Ox a A)|..].
+ destruct A as([(off & L & ->)|Hi] & _);[rewrite Yq by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_ & Rf & _);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(Ycz x ev rec Sx);lia].
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+ intro E;destruct A as([(off & L & ->)|Hi] & _);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.

 
Theorem YbtW {F}(start e y o:state 64 F)f0 ev rec r:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(rjbL o ev rec)site f args) ->
rjbL o ev rec e ->evaluate(YdN(Yh f0),e)=(r,y) ->YaU r ->
rjbL o ev rec y.
Proof.
intros Kind Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yj7 YqI(effect_function Yx1 5)(YdN(Yh f0))=true)
by(destruct Kind as[-> | ->];[exact(proj1 launch_prefix_checked)|exact(proj2 launch_prefix_checked)]).
refine(Yzp _ e Q T _(Yoq _ _ Q T Yx1 _ M 5)M YqI _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold Yx1 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(YjI _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(YjI _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+ destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args Wr Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgN Yhe _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
exact(YEE start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(YarP x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.

Lemma YLp {F}(s t o:state 64 F)ev rec stmt fuel r:
Yd9(effect_function YcE fuel)stmt=true ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Ydo o s ev rec ->evaluate(stmt,s)=(r,t) ->YaU r ->Ydo o t ev rec.
Proof.
intros Check M Fr Gap Qs Run Flow.
set(Q:=fun x=>Ydo o x ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _ B;exact(YqN o x y ev rec E B)).
assert(Calls:forall site f args,YcE f=true ->YJ site f args ->YcC stmt s Q site f args)
by(intros site f args Se Here;exact(YjI stmt s o ev rec site f args M Fr Gap Se Here)).
exact(YtX stmt s Q Transfer _(Yoq stmt s Q Transfer YcE Calls M fuel)M stmt Check s r t(reached_root _ _)Qs Run Flow).
Qed.

 
Theorem Yjp7 {F}(start e t:state 64 F)f0 ev rec ret:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(rjbL e ev rec)site f args) ->
Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(Yh f0,e)=(Some(panSem.Return ret),t) ->
exists en mid flag,reached(Yh f0)e(Yh guestFn_generic_call)en /\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\YlW en /\
rjbL e ev rec en /\(flag=ValWord(n2w 1) ->Yl t=Yl mid) /\
(flag<>ValWord(n2w 1) ->Ydo e t ev rec /\Yab t ev).
Proof.
intros Kind Cs Root M Fe Gap Writers Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(Yj9(Yh f0))=fst(Yj9(YnY op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op & Op & Args).
assert(Cut:prefix_target Yhe[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(Yh f0)))QCD.after_started))
by(destruct Kind as[->| ->];reflexivity).
destruct(Yafs op _ e t ret Op Args Cut M Run)as(pre & en & mid & flag & post & fin & Pre & Data & Inner & Call & Qg & One & Fp & Mp & Tail & End).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
pose proof(YbtW start e pre e f0 ev rec None Kind Cs Root M Fe Gap Writers Ie Pre Logic.I)as Ipre.
assert(Ien:rjbL e ev rec en)by exact(rjbL_data e pre en ev rec(eq_sym Data)Ipre).
exists en,mid,flag;split;[exact Inner|split;[exact Call|split;[exact Qg|split;[exact Ien|split;[exact One|]]]]].
intro Rej.
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof Ien as((Sen & Oen) & Ben & _).
destruct(YaJ3 en mid ev rec flag Men Fe Gap Sen Call Rej)as(_ & Bm).
assert(Im:Ydo e mid ev rec)by(split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]).
assert(Ipost:Ydo e post ev rec).
{ apply(YqN e mid post ev rec);[|exact Im].
unfold Yx;rewrite(f_equal(@memory 64 F)Fp:memory post=memory mid),(f_equal(@globals 64 F)Fp:globals post=globals mid);reflexivity. }
pose proof(YLp post fin e ev rec QCD.after_started 1 _ started_tail_checked Mp Fe Gap Ipost Tail Logic.I)as Ifin.
destruct(Ya8c en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call Rej)as(_ & Bmid).
assert(Bpost:Yik post ev rec).
{ apply(YrU mid post ev rec);[|exact Bmid].
unfold Yx;rewrite(f_equal(@memory 64 F)Fp:memory post=memory mid),(f_equal(@globals 64 F)Fp:globals post=globals mid);reflexivity. }
pose proof(Yr8 QCD.after_started post fin ev rec 1 _ started_tail_checked Mp Fe Bpost Tail Logic.I)as Bfin.
assert(Et:Yx t=Yx fin)
by(unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory fin),(f_equal(@globals 64 F)End:globals t=globals fin);reflexivity).
split;[exact(YqN e fin t ev rec Et Ifin)|exact(proj2(YrU fin t ev rec Et Bfin))].
Qed.

Import Qajf QeX QacI Qk5.
Local Opaque Yi guestAst evaluate dispatcher.
Import QeV.
Local Example refund_quiet_l:evm_free Yeu Yo2=true.
Proof. vm_compute;reflexivity. Qed.
 

Lemma YjsL {F}(s t o:state 64 F)ev rec rv:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->
Ydo o s ev rec ->evaluate(YOy,s)=(Some(Exception evm_tag rv),t) ->Ydo o t ev rec.
Proof.
intros M Fr Gap Is Run;rewrite reject_refund_shape in Run.
destruct(YEM(Yt5 64 "gas")_ s t rv(proj1 M)eq_refl Run)as(u & A & Rest).
destruct(YEM(Yt5 72 "reservoir")_ u t rv(proj1(YP _ _ _ _ A M))eq_refl Rest)as(v & B & End).
destruct(YEM Yo2 _ v t rv(proj1(YP _ _ _ _ B(YP _ _ _ _ A M)))refund_quiet_l End)as(w & Cond & Push).
pose proof(Yagp s u o ev rec(Yfl(strlit "ev")64)(Op Add[Ya7(strlit "ev")64;Var Local(strlit "gas")])eq_refl Fr Gap Is A)as Iu.
pose proof(Yagp u v o ev rec(Yfl(strlit "ev")72)(Op Add[Ya7(strlit "ev")72;Var Local(strlit "reservoir")])eq_refl Fr Gap Iu B)as Iv.
pose proof(YP _ _ _ _ B(YP _ _ _ _ A M))as Mv.
pose proof(Yb2A v w o ev rec Mv Fr Gap Iv Cond)as Iw.
exact(YeFj w t o ev rec _(YP _ _ _ _ Cond Mv)Fr Gap Iw Push eq_refl).
Qed.

Lemma YeFm {F}(x y o:state 64 F)ev rec fp sp m:
YG ev ->w2n rec+104<=w2n ev ->Y7 x ->
FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n m ->w2n m<=w2n sp ->w2n sp<=w2n rec ->
globals y=globals x |+ (strlit "scratch_ptr",ValWord m) ->
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory y a=memory x a) ->
Ydo o x ev rec ->Ydo o y ev rec.
Proof.
intros Fr Gap Ga Fp Sp Lo Hi SpR G Keep(Sx & Ox).
pose proof Fr as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Ga as(hp & fp' & sp' & (Hpg & Fpg & Spg) & (HpLo & HpHi & FpLo & FS & SpHi & _)).
rewrite Fp in Fpg;injection Fpg as <-;rewrite Sp in Spg;injection Spg as <-.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(Ycz x ev rec Sx)as Rlo.
assert(Ro:forall i,i<64 ->w2n(rec+n2w i)%w=w2n rec+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hk:forall a,w2n sp<=w2n a ->memory y a=memory x a)by(intros a A;apply Keep;right;exact A).
assert(Kev:forall i,i<=232 ->memory y(ev+n2w i)%w=memory x(ev+n2w i)%w)by(intros i I;apply Hk;rewrite Off by lia;lia).
assert(Krec:forall i,i<64 ->memory y(rec+n2w i)%w=memory x(rec+n2w i)%w)by(intros i I;apply Hk;rewrite Ro by lia;lia).
assert(Gk:forall k,k<>strlit "scratch_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[contradiction Nk;exact(eq_sym Eq)|reflexivity]. }
assert(Sm:FLOOKUP(globals y)(strlit "scratch_ptr")=Some(ValWord m)).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity]. }
pose proof Sx as((E & Cur & Em & Plc) & Bk & Rc).
assert(Ev':YD y ev)by(unfold YD in *;rewrite Gk by discriminate;exact E).
assert(Cur':FLOOKUP(globals y)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gk by discriminate;exact Cur).
split.
{ split;[split;[exact Ev'|split;[exact Cur'|split;[unfold Ybd in *;rewrite Gk by discriminate;exact Em|]]]|split].
- destruct Plc as(b & h & c & fp2 & top & Bb & H & C & Size & Limit & Floor & Fit & Top & Fpp & Lo2 & Order & End).
rewrite Fp in Fpp;injection Fpp as <-.
exists b,h,c,fp,m;unfold Yj in *;rewrite !Kev by lia;rewrite(Gk(strlit "frame_mem_ptr"))by discriminate;rewrite Sm.
repeat split;try assumption;try reflexivity;lia.
- destruct Bk as(base & cap & top' & B8 & C232 & T & TR & Side).
exists base,cap,m;unfold Yj in *;rewrite !Kev by lia;repeat split;try assumption;lia.
- destruct Rc as(e' & r' & A & C & Fe & Lr & Gr & V).
unfold YD in A,E;rewrite E in A;injection A as <-;rewrite Cur in C;injection C as <-.
exists ev,rec;split;[exact Ev'|split;[exact Cur'|split;[exact Fe|split;[exact Lr|split;[exact Gr|]]]]].
destruct V as[V|V];[left;unfold Yj in *;rewrite Krec by lia;exact V|right;unfold Y8 in *;rewrite !Krec by lia;exact V]. }
intros a A;rewrite Hk;[exact(Ox a A)|].
destruct A as([(off & L & ->)|Hh] & _);[rewrite Ro by lia;lia|lia].
Qed.


Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri QaM Qbu Qci Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import QAx Qqi.
Import MessageFields Qm4 Ql3 QdO QMG QlO QdX QaE Qcf.
Import Qaou Qeg QRJ Qjn QtS QeV QanE QjN Qbg.
Import QoH QBE Qet.
Local Opaque Yi guestAst evaluate dispatcher.


Lemma YdDO {F}(s t o:state 64 F)ev rec err:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Y7 s ->child_arena s rec ->
Ydo o s ev rec ->
evaluate(snd Yw8,s)=(Some(Exception evm_tag err),t) ->Ydo o t ev rec.
Proof.
intros M Fr Gap Ga Ar Is Run.
assert(Tr:forall x y,Yx y=Yx x ->Ydo o x ev rec ->Ydo o y ev rec)
by(intros x y E;exact(YqN o x y ev rec E)).
destruct(YCt _ _ _ QAx.child_binding_cut _ _ _ _ _ _(reached_root _ s)Run)
as[Early|(v & last & Path & Here & Bind)].
{ exact(Tr s t(Yf6 _(@YaPm F)_ child_prefix_is_read_only s t _(proj1 M)Early)Is). }
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(w & Prefix & Data).
pose proof(Yf6 _(@YaPm F)_ child_prefix_is_read_only s w None(proj1 M)Prefix)as Keep0.
pose proof(path_mapped _ _ _ _ M Here)as Mv.
assert(MGv:Yx v=Yx s)by exact(eq_trans(eq_sym Data)Keep0).
assert(Iv:Ydo o v ev rec)by exact(Tr s v MGv Is).
assert(Cv:code v=Yi)by(rewrite(YlG _ _ _ _ Here);exact(proj1 M)).
unfold child_msg_site,Ybm in Bind,Here;rewrite YapU in Bind,Here.
assert(Avoid:@Y7o F(strlit "child_message")).
{ intros vs p ls rt Look x y ex Code Bad;destruct(YIp x vs p ls rt Look)as(-> & _).
exact(Yjh(Yh guestFn_child_message,x)Code ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Ya4j true _ _ _ _(strlit "cm")One(strlit "child_message")YaFH launch_tail err Cv Avoid Here Bind)
as(vs & b & ls & rt & val & mid & fin & Args & Look & R & Body & Launch & Tail & End).
rewrite Cv in Look;destruct(YIp(dec_clock v)vs b ls rt Look)as(-> & gas & bank & Typed).
destruct Ar as(fp & sp & Fp & Sp & Ofs).
assert(Gv:globals v=globals s)by exact(f_equal snd MGv).
assert(Fpv:FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Gv;exact Fp).
assert(Spv:FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Gv;exact Sp).
destruct(YOX(set_locals ls(dec_clock v))mid fp sp val Cv Spv Fpv ltac:(lia)Body)as(m & -> & Lo & Hi & Gm).
destruct(YUk(set_locals ls(dec_clock v))mid fp sp gas bank(ValWord m)Cv Spv Fpv ltac:(lia)Typed Body)as(region & Rlo & Rhi & Outside).
lazymatch type of Tail with evaluate(_,?u)=_=>set(site:=u)in * end.
assert(Cm:Ya site(strlit "cm")m)by(unfold site,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Cs:code site=Yi)by(rewrite(YlG _ _ _ _ Launch);exact(proj1 M)).
pose proof(YcVR site fin m err Cs Cm Tail)as Same.
assert(Isite:Ydo o site ev rec).
{ apply(YeFm v site o ev rec fp sp m Fr Gap);
[unfold Y7,YaL in *;rewrite Gv;exact Ga|exact Fpv|exact Spv|exact Lo|lia|lia|exact Gm| |exact Iv].
intros a A;apply Outside;unfold YwE;lia. }
pose proof(Tr site fin Same Isite)as Ifin.
pose proof(eq_trans Exit End)as SF.
apply(Tr fin t);[|exact Ifin].
unfold Yx;rewrite(f_equal(@memory 64 F)SF:memory t=memory fin),(f_equal(@globals 64 F)SF:globals t=globals fin);reflexivity.
Qed.

 
Lemma YbZP {F}(s t:state 64 F)ev rec err:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->Y7 s ->child_arena s rec ->
Yaw s ev rec ->
evaluate(Ybm,s)=(Some(Exception evm_tag err),t) ->Ydo s t ev rec.
Proof.
intros M Fr Gap Ga Ar Sx Run.
pose proof Sx as((Ev & Cur & (empty & Empty) & _) & _).
destruct(Ybz9 s t ev empty err(proj1 M)Ev Empty Run)as(u & last & branch & Cases & At & Branch & End & Gl & Mem).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Iu:Ydo s u ev rec).
{ apply(Yawz s u s ev rec Fr Gap Gl);[|exact(conj Sx(fun a _=>eq_refl))].
intros addr Away;apply Mem;intros i In;apply Away;cbn[Yjf List.In]in *;tauto. }
assert(Il:Ydo s last ev rec).
{ destruct Cases as[-> | ->].
- exact(YjsL u last s ev rec err Mu Fr Gap Iu Branch).
- apply(YdDO u last s ev rec err Mu Fr Gap);[| |exact Iu|exact Branch].
+ unfold Y7,YaL in *;rewrite Gl;exact Ga.
+ unfold child_arena in *;rewrite Gl;exact Ar. }
apply(YqN s last t ev rec);[|exact Il].
unfold Yx;rewrite(f_equal(@memory 64 F)End:memory t=memory last),(f_equal(@globals 64 F)End:globals t=globals last);reflexivity.
Qed.

Import QaTK Q4k.
Local Opaque Yi guestAst evaluate dispatcher.
 
Theorem YcqS {F}(start e t:state 64 F)f0 ev rec exn:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
panSem.code start=Yi ->reached QG.entry_call start(Yh f0)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,Ydv YhZ f=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(YdN(Yh f0))e(rjbL e ev rec)site f args) ->
Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(Yh f0,e)=(Some(Exception(strlit "EvmErr")exn),t) ->
Ydo e t ev rec /\Yik t ev rec.
Proof.
intros Kind Cs Root M Fe Gap Writers Sx Bf Ba Run.
assert(K:exists op,(op=244 \/op=250) /\fst(Yj9(Yh f0))=fst(Yj9(YnY op)))
by(destruct Kind as[->| ->];[exists 250|exists 244];auto).
destruct K as(op & Op & Args).
assert(Cut:prefix_target Yhe[] (Yh f0)=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Yj9(Yh f0)))QCD.after_started))
by(destruct Kind as[->| ->];reflexivity).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(Yacn op _ e t exn Op Args Cut M Run)as[Early|(pre & en & mid & Prefix & Data & Inner & _ & Throw & End)].
- destruct(YbtW start e t e f0 ev rec _ Kind Cs Root M Fe Gap Writers Ie Early eq_refl)as(Bw & Bt & _).
exact(conj Bw(conj(proj1(proj1 Bw))Bt)).
- pose proof(YbtW start e pre e f0 ev rec None Kind Cs Root M Fe Gap Writers Ie Prefix Logic.I)as Ipre.
pose proof(rjbL_data e pre en ev rec(eq_sym Data)Ipre)as Ien.
destruct Ien as((Sen & Oen) & Ben & Aen).
assert(Ca:child_arena en rec).
{ destruct Aen as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Le & _)).
destruct(proj1(proj2 Sen))as(base & cap & top & _ & _ & Top & TR & _).
rewrite Sp in Top;injection Top as <-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
pose proof(path_mapped _ _ _ _ M Inner)as Men.
pose proof(YbZP en mid ev rec exn Men Fe Gap Aen Ca Sen Throw)as(Sm & Om).
pose proof(Ycg5 en mid ev rec exn Men Fe(conj(proj1 Sen)Ben)Throw)as Bm.
assert(Et:Yx t=Yx mid)by exact(f_equal(@Yx F)End).
split.
+ apply(YqN e mid t ev rec Et);split;[exact Sm|intros a A;rewrite(Om a A);exact(Oen a A)].
+ exact(YrU mid t ev rec Et Bm).
Qed.
End QpV.

Module Qj9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN Qds QaY Qadf.

Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QjA Qf7 QnQ QbS Qaq QhU Qxo.
Import QK1 Qcc Qbh QqM QCq.
Import QBm QDE Qjz.
Import QFV QdS Qb8 Qcf QdX Qpf.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QcP Qbo Qah QbU.
Import QfF.
Import Qak QY.
Import QgR QeL Qam Qao Qbg Qa6 Qhw QeT Qaf.
Import QeO QbF QaK Qkt QaH Qay.
Import QjP Qh9.
Import QmC QlM.
Import QdN QO3 QQX.
Import Qeg.
Import QT2 QUi.
Import QUr QAj.
Import Qjp QjL Qq7 Qbh Qeq.

Import Qni QdO Qjg.
Import Qd6 QyW QVD QcW Qkw.
Import QUN QGC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QK1 Qjz QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad QBm QDE QdS Qcf QdX Qpf Qgb QjE QoK QaV.
Import QeN QiY QaE.
Import QhH Qel.
Import Q06 QjA.
Import QsS QSr QeX QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt Qk5 QCq.

Import Qab4 ProtectedGlobal Q1w Q8s QZq QxX Q19 Qac6.
Import QiZ Qet Qaw QOF QeJ Qt3 QMF QnQ Qf7.
Import QakF Qahi Qa2 QbV QBl QBF Qom Qae QbL Qat Qiu Qd9 Qbe Qbv QQ QabM Qaje Q95 Qxl Qav QgM QlG Qa3 Qbr Qag QHj Qjf Qgw Qia QpG Qfq Qxp QjM QBq Qkp.
Import QhS QZ QbQ Qer Qab Qaa QB3 Qon QRW QsG Qb8.
Import SourceSemantics.
Import Qaco QaK QiU Qsl QeO QhH QR8 Qgw Qel Qac QsS QeX QaH.
Import Qamt Qaot Qafx QWz Qj3 Qv6.
Import QbA Qp2.
Import QagM QaF QFK Qae0 Qa2 Qbq QcK QeL QoH Qaim Qqk Qqs QZq QHj.
Import Qbg Qjf.
Import QaB.
Import QxX Qet Qaw QbQ Qxl QjR QkZ Qnv Qh1 Qkb Qbe QeV Qj6 Qxp QjM QbV Qer Qbv QaJ Qbc QhF Qom QhS Qa3.
Import Q4k QCD QaM QoB.

Import Qajf.

Import Qpu Qgb Qak.
Import Qhz QcZ Qvf QzR.
Import Qmj Qid QaP.
Import Qqs Qfb Qv6.
Import Qbu Qcv QAe Qa8 Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qgn QnL.
Import QAx Qqi.

Import Qaou Qjn QanE.
Import QBE.
Import QHj.
Import QaTK.
Import Qxq Qxl QaM QbV.
Import QeV.
Import Qd9 Qafr Q3M Qaoy.

Import QHg QHm QGN QJx Qpl Qdw QIS QlM.
Import QHe QiG QhI QGC QaJ.
Import Qafd.
Import Qm4 Ql3.
Import QWz QFK Qqk Qae0 QiN.
Import QsY QCu QBP QAR.
Import Qbf QtZ QAM QBJ QdN QgW Qcj QBD Qar Qa4 Qe0 Qcd.
Import QakS QafM.
Import Qzh Qeg.
Import Qgf QalE QdO.
Import QacI Qamu QiP.
Import QO9.
Import QoB QRm.
Import Qaky.
Import QBm QCq Qov.

Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qm3 Qb1.
Import Qca.
Import QLO QAj.
Import QHv QJR.
Import Qk7 QcL Qai Qc6 QbE QG Qaf Qau Qa5 Qaj Qcy Qbj.
Import QcY Qji QzD.
Import QMG QWo QCC.

Import QLP Qn1 QmT QlF QjC Qax Qj5 QLN Qbr Qcl Qdc.
Import QaoB.
Import Qaos QML Qgg.

Import QmS.
Import QLr QuE Qmc Qdd Qap QY Qac.
Import QoL QiX QgB Qj4 Qq7 Qa2 QaL Qa7 QbF Qkc QAB Qeq Qbq Qi6 ProtectedGlobal QaF QU QcK.

Import QeG QBe QiU Qwn Qdr Qks QaX QZ.
Import QjL.
Import QPe.
Import Qav Quv.

Import Qri Ql4 Qa0 QvP QEy QxT MessageFields.

Import QbZ QaN QxF.
Import Q9s QxG Qko Qmh QqM Q07 Qj7.
Import Qakj QkG QdW QaV QN QT QJ Qah Qce Qaa Qab Qao Q61 Qr1.
Import Qsl QzG Qj3 Qkw.
Import Qakk QaE.

Import Qxo QTi QwF Qyr QTg QOA Qds QaI Qae.
Import Qk5 QajH Q06 QDE QdX QdS.
Import QFV QNL.
Import QMD QyP Qsg QHr Qr9.
Import QMF QajV Qahf QBL QeO QfF QhH Qel QaK Qay QaH.
Import Qaaw QFU Qvk Qcf Qpf.
Import QsG Qp2 QbA.
Import QpG.
Import Qbc QQ QK1 QaS Qad Qb8.
Import QR8 QDb Qku Qgw Qa1 Qdi Qjf Qfq Qcc Qia QyZ QcW.
Import Qkv QnQ Qf7 Qt3 Qjz QjA Qaq QOF.
Import QbS.
Import QajJ Q96 QamK QTj QeX QaoC.
Import Qqp QKo QkT QlO.
Import QjR QkZ Qbv QeJ QbQ Qaw.

Import Qxg Qbh.
Import QagX Qp1 Q4k QcE QaB QbK Qbl Qbg.
Import QRJ Qj6 Qpp QtS Qaab Qag Qbe QG2 Qln Qci QjN.
Import QQu QBF Qafx QpV QFp QagM Qn9 Qet QoH QaC QaY.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Theorem YegP {F}(start e y o:state 64 F)ev rec r:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydv YhZ f ||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(before_mark YbU(Yh guestFn_op_callcode))e(rjbL o ev rec)site f args) ->
rjbL o ev rec e ->evaluate(before_mark YbU(Yh guestFn_op_callcode),e)=(r,y) ->YaU r ->
rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yj7 YqI(effect_function cc_bnd 5)(before_mark YbU(Yh guestFn_op_callcode))=true)
by exact cc_prefix_checked.
refine(Yzp _ e Q T _(Yoq _ _ Q T cc_bnd _ M 5)M YqI _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold cc_bnd,Yx1 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(YjI _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(YjI _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+ destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgN YbU _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
exact(YEE start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+ apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Ga;subst f.
assert(Wg:(Ydv YhZ(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account"))=true)by(rewrite Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(YarP x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.

Definition qbb {F}(o:state 64 F)ev rec(x:state 64 F):=Ydo o x ev rec /\Yab x ev.

 
Lemma YgVj {F}(x z o:state 64 F)ev rec:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(None,z) ->
qbb o ev rec z.
Proof.
intros Mx Fe Gap((Sx & Ox) & Bx)Run.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(NR:Qav.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbI _ _ x z None Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y48 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G & Keep)end.
split.
- apply(Yawz x(set_locals(locals x)u)o ev rec Fe Gap G);[|exact(conj Sx Ox)].
intros a Away;apply Keep;intros i In;apply Away;cbn[Yjf List.In]in *;tauto.
- apply(Yio x(set_locals(locals x)u)ev);[change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals x)(strlit "frame_mem_ptr"));rewrite G;reflexivity| |exact Bx].
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
intros i I;unfold Yj;change(memory u(ev+n2w i)%w=memory x(ev+n2w i)%w);apply Keep;intros j J E.
apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(unfold Ymm in I;cbn in J,I;change(dimword 64)with 18446744073709551616;intuition lia).
unfold Ymm in I;cbn in J,I;intuition lia.
Qed.

 
Lemma YchM {F}(s t o:state 64 F)ev rec:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(Yyd,s)=(None,t) ->qbb o ev rec t.
Proof.
intros M Fe Gap(Bs & Bf)Run.
change Yyd with(Seq(match Yyd with Seq a _=>a|_=>panLang.Skip end)(match Yyd with Seq _ b=>b|_=>panLang.Skip end))in Run.
destruct(Ya3 _ _ _ _ Run)as(m1 & Push & Rest).
assert(Ck1:Yd9(effect_function YcE 1)(match Yyd with Seq a _=>a|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
pose proof(YLp s m1 o ev rec _ 1 None Ck1 M Fe Gap Bs Push Logic.I)as Bm1.
pose proof(Yr8 _ s m1 ev rec 1 None Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push Logic.I)as Wm1.
pose proof(YP _ _ _ _ Push M)as M1.
change(match Yyd with Seq _ b=>b|_=>panLang.Skip end)with(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))
(Seq(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])
(Seq(match Yyd with Seq _(Dec _ _ _(Seq _(Seq a _)))=>a|_=>panLang.Skip end)(match Yyd with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>b|_=>panLang.Skip end))))in Rest.
destruct(YdH _ _ _ _ _ _ Rest)as(v & u & V & Eu & ->).
set(d:=set_var(strlit "empty")v m1)in *.
destruct(Ya3 _ _ _ _ Eu)as(m2 & Rc & Stores).
assert(Qd:qbb o ev rec d)by exact(conj Bm1(proj2 Wm1)).
pose proof(YgVj d m2 o ev rec M1 Fe Gap Qd Rc)as Q2.
pose proof(YP _ _ _ _ Rc M1)as M2.
destruct(Ya3 _ _ _ _ Stores)as(m3 & St1 & St2).
assert(W1:YuS Yjf(match Yyd with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)
(match Yyd with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)=true)by(vm_compute;reflexivity).
assert(W2:YuS Yjf(match Yyd with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)
(match Yyd with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)=true)by(vm_compute;reflexivity).
change(match Yyd with Seq _(Dec _ _ _(Seq _(Seq a _)))=>a|_=>panLang.Skip end)with(panLang.Store
(match Yyd with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)
(match Yyd with Seq _(Dec _ _ _(Seq _(Seq a _)))=>match a with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end))in St1.
change(match Yyd with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>b|_=>panLang.Skip end)with(panLang.Store
(match Yyd with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store x _=>x|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end)
(match Yyd with Seq _(Dec _ _ _(Seq _(Seq _ b)))=>match b with panLang.Store _ y=>y|_=>panLang.Const(n2w 0)end|_=>panLang.Const(n2w 0)end))in St2.
destruct Q2 as(B2 & P2).
pose proof(Yagp m2 m3 o ev rec _ _ W1 Fe Gap B2 St1)as B3.
pose proof(YaMD m2 m3 ev rec _ _ W1 Fe(conj(proj1(proj1 B2))P2)St1)as P3.
pose proof(Yagp m3 _ o ev rec _ _ W2 Fe Gap B3 St2)as B4.
pose proof(YaMD m3 _ ev rec _ _ W2 Fe P3 St2)as P4.
assert(E:Yx(YcP m1 u(strlit "empty"))=Yx u)by reflexivity.
split;[exact(YqN o u _ ev rec E B4)|exact(proj2(YrU u _ ev rec E P4))].
Qed.


 
Lemma Ydmi {F}(s t o:state 64 F)ev rec ex:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(Yyd,s)=(Some(Exception evm_tag ex),t) ->
qbb o ev rec t.
Proof.
intros M Fe Gap(Bs & Bf)Run.
change Yyd with(Seq(match Yyd with Seq a _=>a|_=>panLang.Skip end)(match Yyd with Seq _ b=>b|_=>panLang.Skip end))in Run.
assert(Ck1:Yd9(effect_function YcE 1)(match Yyd with Seq a _=>a|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
destruct(seq_split _ _ _ _ _ Run)as[(m & Push & Rest)|(_ & Push)].
- exfalso.
assert(Ck:evm_error_free(evm_safe_callee 16)(match Yyd with Seq _ b=>b|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
exact(Yzt _(YmM 16)_ Ck m t ex(proj1(YP _ _ _ _ Push M))Rest).
- split;[exact(YLp s t o ev rec _ 1 _ Ck1 M Fe Gap Bs Push eq_refl)|].
exact(proj2(Yr8 _ s t ev rec 1 _ Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push eq_refl)).
Qed.

 
Theorem YfA9 {F}(start e t:state 64 F)ev rec ret:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydv YhZ f ||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(before_mark YbU(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) ->
Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(Yh guestFn_op_callcode,e)=(Some(panSem.Return ret),t) ->
(Ydo e t ev rec /\Yab t ev) \/
(exists en mid,reached(Yh guestFn_op_callcode)e(Yh guestFn_generic_call)en /\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid).
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct cc_cut as(Cut0 & Sh & FT).
destruct(YgP _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u & last & Path & Site & _ & Bind).
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
pose proof(YegP start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaB _ _ _ _ _ FT Bind)as(m & IfRun & TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite cc_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->Ydo e t ev rec /\Yab t ev).
{ intros(Bm & Pm).
pose proof(YLp m last e ev rec QCD.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Yr8 QCD.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yx t=Yx last)by exact(f_equal(@Yx F)Exit).
exact(conj(YqN e last t ev rec Et Bl)(proj2(YrU last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(YchM u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(YfBa _ _ _ _(proj1 Mu)SiteB IfRun)as(en & flag & mid & Inner & MGen & Call & SFm & Sm).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen & Oen) & Ben & _).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+ right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QCD.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|rewrite Exit,Lm;exact SFm]].
+ left.
destruct(YaJ3 en mid ev rec flag Men Fe Gap Sen Call F1)as(_ & Bm).
destruct(Ya8c en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_ & Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx F)SFm).
apply Tail;split.
* apply(YqN e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
* exact(proj2(YrU mid m ev rec Em Pm)).
Qed.

 
Theorem YegQ {F}(start e t:state 64 F)ev rec exn:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_callcode)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydv YhZ f ||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(before_mark YbU(Yh guestFn_op_callcode))e(rjbL e ev rec)site f args) ->
Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(Yh guestFn_op_callcode,e)=(Some(Exception(strlit "EvmErr")exn),t) ->
Ydo e t ev rec /\Yik t ev rec.
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct cc_cut as(Cut0 & Sh & FT).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(FromQ:forall x,Yl t=Yl x ->qbb e ev rec x ->Ydo e t ev rec /\Yik t ev rec).
{ intros x SF(Bx & Px);assert(Et:Yx t=Yx x)by exact(f_equal(@Yx F)SF).
exact(conj(YqN e x t ev rec Et Bx)(YrU x t ev rec Et(conj(proj1(proj1 Bx))Px))). }
destruct(YCt _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u & last & Path & Site & Bind)].
{ destruct(YegP start e t e ev rec _ Cs Root M Fe Gap Writers Ie Early eq_refl)as(Bt & Pt & _).
exact(conj Bt(conj(proj1(proj1 Bt))Pt)). }
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(YegP start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Ca:forall x,rjbL e ev rec x ->child_arena x rec).
{ intros x((Sx' & _) & _ & Ar).
destruct Ar as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Le' & _)).
destruct(proj1(proj2 Sx'))as(base & cap & top & _ & _ & Top & TR & _).
rewrite Sp in Top;injection Top as <-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & IfRun & TailRun)|(_ & IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite cc_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->Ydo e t ev rec /\Yik t ev rec).
{ intros(Bm & Pm);apply(FromQ last(f_equal(fun x=>x)Exit));split.
- exact(YLp m last e ev rec QCD.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun eq_refl).
- exact(proj2(Yr8 QCD.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun eq_refl)). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+ exact(Tail(YchM u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
+ destruct(YfBa _ _ _ _(proj1 Mu)SiteB IfRun)as(en & flag & mid & Inner & MGen & Call & SFm & Sm).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
* subst flag;assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
destruct(Y0r m last _ Hs TailRun)as(v & Bad);discriminate Bad.
* pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen & Oen) & Ben & _).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(YaJ3 en mid ev rec flag Men Fe Gap Sen Call F1)as(_ & Bm).
destruct(Ya8c en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_ & Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx F)SFm).
apply Tail;split.
{ apply(YqN e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]. }
{ exact(proj2(YrU mid m ev rec Em Pm)). }
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+ exact(FromQ last Exit(Ydmi u last e ev rec exn Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow)).
+ destruct(YbDP _ _ _ _ exn(proj1 Mu)SiteB IfThrow)as(en & mid & Inner & MGen & GT & SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen & Oen) & Ben & Aen).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(YbZP en mid ev rec exn Men Fe Gap Aen(Ca en Ien)Sen GT)as(Sm & Om).
pose proof(Ycg5 en mid ev rec exn Men Fe(conj(proj1 Sen)Ben)GT)as Bm.
assert(SFt:Yl t=Yl mid)by(rewrite Exit;exact SF).
apply(FromQ mid SFt);split.
* split;[exact Sm|intros a A;rewrite(Om a A);exact(Oen a A)].
* exact(proj2 Bm).
Qed.
End Qj9.

Module QatO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN Qds QaY Qadf.

Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QjA Qf7 QnQ QbS Qaq QhU Qxo.
Import QK1 Qcc Qbh QqM QCq.
Import QBm QDE Qjz.
Import QFV QdS Qb8 Qcf QdX Qpf.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QcP Qbo Qah QbU.
Import QfF.
Import Qak QY.
Import QgR QeL Qam Qao Qbg Qa6 Qhw QeT Qaf.
Import QeO QbF QaK Qkt QaH Qay.
Import QjP Qh9.
Import QmC QlM.
Import QdN QO3 QQX.
Import Qeg.
Import QT2 QUi.
Import QUr QAj.
Import Qjp QjL Qq7 Qbh Qeq.

Import Qni QdO Qjg.
Import Qd6 QyW QVD QcW Qkw.
Import QUN QGC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QK1 Qjz QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad QBm QDE QdS Qcf QdX Qpf Qgb QjE QoK QaV.
Import QeN QiY QaE.
Import QhH Qel.
Import Q06 QjA.
Import QsS QSr QeX QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt Qk5 QCq.

Import Qab4 ProtectedGlobal Q1w Q8s QZq QxX Q19 Qac6.
Import QiZ Qet Qaw QOF QeJ Qt3 QMF QnQ Qf7.
Import QakF Qahi Qa2 QbV QBl QBF Qom Qae QbL Qat Qiu Qd9 Qbe Qbv QQ QabM Qaje Q95 Qxl Qav QgM QlG Qa3 Qbr Qag QHj Qjf Qgw Qia QpG Qfq Qxp QjM QBq Qkp.
Import QhS QZ QbQ Qer Qab Qaa QB3 Qon QRW QsG Qb8.
Import SourceSemantics.
Import Qaco QaK QiU Qsl QeO QhH QR8 Qgw Qel Qac QsS QeX QaH.
Import Qamt Qaot Qafx QWz Qj3 Qv6.
Import QbA Qp2.
Import QagM QaF QFK Qae0 Qa2 Qbq QcK QeL QoH Qaim Qqk Qqs QZq QHj.
Import Qbg Qjf.
Import QaB.
Import QxX Qet Qaw QbQ Qxl QjR QkZ Qnv Qh1 Qkb Qbe QeV Qj6 Qxp QjM QbV Qer Qbv QaJ Qbc QhF Qom QhS Qa3.
Import Q4k QCD QaM QoB.

Import Qajf.

Import Qpu Qgb.
Import Qvf QzR.
Import Qmj Qid.
Import Qqs Qfb Qv6.
Import Qbu Qcv QAe Qa8 Qat QeK QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QnL.
Import QAx Qqi.

Import Qaou Qjn QanE.
Import QBE.
Import QHj.
Import QaTK.
Import Qxq Qxl QaM.
Import QeV.
Import Qd9 Qafr Q3M Qaoy.

Import QHg QHm QGN QJx Qpl QIS QlM.
Import QHe QiG QhI QGC QaJ.
Import Qafd.
Import Qm4 Ql3.
Import QWz QFK Qae0 QiN.
Import QsY QCu QBP QAR.
Import Qbf QtZ QAM QBJ QdN QgW Qcj QBD Qar Qa4 Qe0 Qcd.
Import QakS QafM.
Import Qzh Qeg.
Import Qgf QalE QdO.
Import QacI Qamu QiP.
Import QO9.
Import QoB QRm.
Import Qaky.
Import QBm QCq Qov.

Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qm3 Qb1.

Import QLO QAj.
Import QHv QJR.
Import Qk7 QcL Qai Qc6 QbE Qau Qa5 Qaj Qcy.
Import QcY Qji QzD.
Import QMG QWo.

Import QLP Qn1 QmT QlF QjC Qax Qj5 QLN Qcl Qdc.
Import QaoB.
Import Qaos.

Import QmS.
Import QLr QuE Qmc Qdd.
Import QoL QiX QgB Qj4 Qq7 QaL Qa7 QAB Qi6 QcK.

Import QeG QBe QiU Qwn Qdr Qks QaX QZ.

Import QPe.
Import Qav Quv.

Import Qri Ql4 Qa0 MessageFields.

Import QbZ QaN QxF.
Import Q9s QxG Qko Qmh QqM Q07 Qj7.
Import Qakj QkG QdW Qab Q61 Qr1.
Import Qsl QzG Qj3 Qkw.
Import Qakk QaE.

Import Qxo QTi QwF Qyr QTg QOA Qds QaI Qae.
Import Qk5 QajH Q06 QDE QdX QdS.
Import QFV QNL.
Import QMD QyP Qsg QHr Qr9.
Import QMF QajV Qahf QBL QeO QfF QhH Qel Qay QaH.
Import Qaaw QFU Qvk Qcf Qpf.
Import QsG Qp2 QbA.
Import QpG.
Import Qbc QK1 QaS Qad Qb8.
Import QR8 QDb Qku Qgw Qdi Qjf Qfq Qia QyZ.
Import Qkv QnQ Qf7 Qt3 Qjz QjA Qaq QOF.
Import QbS.
Import QajJ Q96 QamK QTj QeX QaoC.
Import Qqp QKo QkT QlO.
Import QjR QkZ Qbv QeJ QbQ Qaw.

Import Qxg.

Import QRJ Qj6 Qpp QtS Qaab Qbe QG2 Qln Qci QjN.
Import QBF Qafx QpV QagM Qn9 Qet QoH QaY.

Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QY.
Import QdQ QxT Qam.
Import QvP Qgg.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qac QaC.

Import QaV.
Import Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak.
Import QKb Qhz.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU ProtectedGlobal Q1C QBN QafL Q4S QBM Qag Qcc QBa.


Import QagX Qp1 Q4k QFp QQu QcE QaB QbK Qbl Qbg.
Import Qj9 QTs QLv Q3J.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma YdXY {F}(x z:state 64 F)ev body leaves r:
code x=Yi ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->YG ev ->
List.forallb(Ya2v(Ydv leaves)[64;72;192])leaves=true ->List.forallb(preserves_key(strlit "ev")4)leaves=true ->
bound_frame_writes(Ydv leaves)[64;72;192]body=true ->YoO body=true ->evaluate(body,x)=(r,z) ->
forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory z a=memory x a.
Proof.
intros C Ev Fe Calls Glob Slots CW Body.
pose proof Fe as(_ & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(YF7 x z ev body leaves r C Ev Calls Glob Slots CW Body)as Keep.
intros a A;apply Keep;intros i I E;subst a.
destruct A as[A|[A|(j & J & E)]];
[rewrite Off in A by(cbn in I;intuition lia);lia|rewrite Off in A by(cbn in I;intuition lia);cbn in I;intuition lia
|apply(f_equal(@w2n 64))in E;rewrite !Off in E by(cbn in I,J;intuition lia);cbn in I,J;intuition lia].
Qed.

 
Lemma Ybcs {F} root(start o:state 64 F)ev rec site args:
mapped start ->YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "charge_state_gas")args ->
YcC root start(rjbL o ev rec)site(strlit "charge_state_gas")args.
Proof.
intros M Fe Gap Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Look)as ->.
pose proof Ix as((Sx & _) & _).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(YdXY(set_locals ls(dec_clock x))z ev _ YabE r(proj1 Mx)Ev Fe
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body)as Kp.
exact(rjbL_write x z o ev rec Fe Gap(YaF8(set_locals ls(dec_clock x))z r(proj1 Mx)Body)Kp Ix).
Qed.

Definition qbbC {F}(o:state 64 F)ev rec(x:state 64 F):=Ydo o x ev rec /\Yab x ev.

 
Lemma Yau6 {F} root(start o:state 64 F)ev rec site args:
mapped start ->YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "credit_state_gas_refund")args ->
YcC root start(qbbC o ev rec)site(strlit "credit_state_gas_refund")args.
Proof.
intros M Fe Gap Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YamB Look)as ->.
destruct Ix as((Sx & Ox) & Bf).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(YdXY(set_locals ls(dec_clock x))z ev _[strlit "min"]r(proj1 Mx)Ev Fe
(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))(proj2(proj2 credit_writes_checked))credit_cw Body)as Kp.
pose proof(YbE8(set_locals ls(dec_clock x))z r(proj1 Mx)Body)as Gl.
split;[exact(YdDN x z o ev rec Fe Gap Gl Kp(conj Sx Ox))|].
apply(Yio x z ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold Yj;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
Qed.

 
Theorem YefE {F}(start e y o:state 64 F)ev rec r:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydv YhZ f ||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(before_mark YbU(Yh guestFn_op_call))e(rjbL o ev rec)site f args) ->
rjbL o ev rec e ->evaluate(before_mark YbU(Yh guestFn_op_call),e)=(r,y) ->YaU r ->
rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yj7 YqI(effect_function YRE 5)(before_mark YbU(Yh guestFn_op_call))=true)
by exact call_prefix_checked.
refine(Yzp _ e Q T _(Yoq _ _ Q T YRE _ M 5)M YqI _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold YRE,cc_bnd,Yx1 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga]|Ia]|Cg].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(YjI _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(YjI _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+ destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgN YbU _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
exact(YEE start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+ apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Ga;subst f.
assert(Wg:(Ydv YhZ(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account") ||bool_decide(strlit "get_account"=strlit "is_account_alive"))=true)by(rewrite !Bool.orb_true_iff;left;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Ia;subst f.
assert(Wa:(Ydv YhZ(strlit "is_account_alive") ||bool_decide(strlit "is_account_alive"=strlit "get_account") ||bool_decide(strlit "is_account_alive"=strlit "is_account_alive"))=true)by(rewrite !Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "is_account_alive")args Wa ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Cg;subst f.
exact(Ybcs _ e o ev rec site args M Fe Gap Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(YarP x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.

Definition Yamw:=match YAF with Seq a _=>a|_=>panLang.Skip end.
Definition Yekt:=match YAF with Seq _(Dec _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition cr_s1:=match Yekt with Seq a _=>a|_=>panLang.Skip end.
Definition cr_s2:=match Yekt with Seq _(Seq a _)=>a|_=>panLang.Skip end.
Definition cr_if:=match Yekt with Seq _(Seq _ c)=>c|_=>panLang.Skip end.
Definition st_a(p:panLang.prog 64):=match p with panLang.Store a _=>a|_=>panLang.Const(n2w 0)end.
Definition st_v(p:panLang.prog 64):=match p with panLang.Store _ v=>v|_=>panLang.Const(n2w 0)end.
Example cr_shape:
YAF=Seq Yamw(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))
(Seq(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])(Seq cr_s1(Seq cr_s2 cr_if)))) /\
cr_s1=panLang.Store(st_a cr_s1)(st_v cr_s1) /\cr_s2=panLang.Store(st_a cr_s2)(st_v cr_s2).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition Yel2 f:=bool_decide(f=strlit "credit_state_gas_refund").
Example cr_checks:
Yd9(effect_function YcE 1)Yamw=true /\Yd9(effect_function Yel2 5)cr_if=true /\
YuS Yjf(st_a cr_s1)(st_v cr_s1)=true /\YuS Yjf(st_a cr_s2)(st_v cr_s2)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Lemma Ychp {F}(s t o:state 64 F)ev rec:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(YAF,s)=(None,t) ->qbb o ev rec t.
Proof.
intros M Fe Gap(Bs & Bf)Run.
destruct cr_shape as(Sh & S1 & S2).
destruct cr_checks as(Ck1 & Ckf & W1 & W2).
rewrite Sh in Run.
destruct(Ya3 _ _ _ _ Run)as(m1 & Push & Rest).
pose proof(YLp s m1 o ev rec _ 1 None Ck1 M Fe Gap Bs Push Logic.I)as Bm1.
pose proof(Yr8 _ s m1 ev rec 1 None Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push Logic.I)as Wm1.
pose proof(YP _ _ _ _ Push M)as M1.
destruct(YdH _ _ _ _ _ _ Rest)as(v & u & V & Eu & ->).
set(d:=set_var(strlit "empty")v m1)in *.
destruct(Ya3 _ _ _ _ Eu)as(m2 & Rc & Stores).
pose proof(YgVj d m2 o ev rec M1 Fe Gap(conj Bm1(proj2 Wm1))Rc)as(B2 & P2).
pose proof(YP _ _ _ _ Rc M1)as M2.
destruct(Ya3 _ _ _ _ Stores)as(m3 & St1 & Rest2).
destruct(Ya3 _ _ _ _ Rest2)as(m4 & St2 & IfR).
rewrite S1 in St1;rewrite S2 in St2.
pose proof(YP _ _ _ _ St1 M2)as M3.
pose proof(YP _ _ _ _ St2 M3)as M4.
pose proof(Yagp m2 m3 o ev rec _ _ W1 Fe Gap B2 St1)as B3.
pose proof(YaMD m2 m3 ev rec _ _ W1 Fe(conj(proj1(proj1 B2))P2)St1)as P3.
pose proof(Yagp m3 m4 o ev rec _ _ W2 Fe Gap B3 St2)as B4.
pose proof(YaMD m3 m4 ev rec _ _ W2 Fe P3 St2)as P4.
set(Q:=qbbC o ev rec).
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _(Bx & Px);exact(conj(YqN o x y ev rec E Bx)(Yej x y ev E Px))).
assert(Calls:forall site f args,Yel2 f=true ->YJ site f args ->YcC cr_if m4 Q site f args)
by(intros site f args B Here;apply bool_decide_spec in B;subst f;exact(Yau6 cr_if m4 o ev rec site args M4 Fe Gap Here)).
pose proof(YtX cr_if m4 Q T _(Yoq cr_if m4 Q T Yel2 Calls M4 5)M4 cr_if Ckf m4 None u(reached_root _ _)(conj B4(proj2 P4))IfR Logic.I)as(B5 & P5).
assert(E:Yx(YcP m1 u(strlit "empty"))=Yx u)by reflexivity.
split;[exact(YqN o u _ ev rec E B5)|exact(Yej u _ ev E P5)].
Qed.

Lemma YdlC {F}(s t o:state 64 F)ev rec ex:
mapped s ->YG ev ->w2n rec+104<=w2n ev ->qbb o ev rec s ->evaluate(YAF,s)=(Some(Exception evm_tag ex),t) ->
qbb o ev rec t.
Proof.
intros M Fe Gap(Bs & Bf)Run.
change YAF with(Seq(match YAF with Seq a _=>a|_=>panLang.Skip end)(match YAF with Seq _ b=>b|_=>panLang.Skip end))in Run.
assert(Ck1:Yd9(effect_function YcE 1)(match YAF with Seq a _=>a|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
destruct(seq_split _ _ _ _ _ Run)as[(m & Push & Rest)|(_ & Push)].
- exfalso.
assert(Ck:evm_error_free(evm_safe_callee 16)(match YAF with Seq _ b=>b|_=>panLang.Skip end)=true)by(vm_compute;reflexivity).
exact(Yzt _(YmM 16)_ Ck m t ex(proj1(YP _ _ _ _ Push M))Rest).
- split;[exact(YLp s t o ev rec _ 1 _ Ck1 M Fe Gap Bs Push eq_refl)|].
exact(proj2(Yr8 _ s t ev rec 1 _ Ck1 M Fe(conj(proj1(proj1 Bs))Bf)Push eq_refl)).
Qed.

Theorem Yfze {F}(start e t:state 64 F)ev rec ret:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydv YhZ f ||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(before_mark YbU(Yh guestFn_op_call))e(rjbL e ev rec)site f args) ->
Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(Yh guestFn_op_call,e)=(Some(panSem.Return ret),t) ->
(Ydo e t ev rec /\Yab t ev) \/
(exists en mid,reached(Yh guestFn_op_call)e(Yh guestFn_generic_call)en /\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yl t=Yl mid).
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct call_cut as(Cut0 & Sh & FT).
destruct(YgP _ _ _ _ Cut0 _ _ _ _ _(reached_root _ e)Run)as(u & last & Path & Site & _ & Bind).
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
pose proof(YefE start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
destruct(YaB _ _ _ _ _ FT Bind)as(m & IfRun & TailRun).
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->Ydo e t ev rec /\Yab t ev).
{ intros(Bm & Pm).
pose proof(YLp m last e ev rec QCD.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun Logic.I)as Bl.
pose proof(Yr8 QCD.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun Logic.I)as Pl.
assert(Et:Yx t=Yx last)by exact(f_equal(@Yx F)Exit).
exact(conj(YqN e last t ev rec Et Bl)(proj2(YrU last t ev rec Et Pl))). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
- left;exact(Tail(Ychp u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
- destruct(Ydlz _ _ _ _(proj1 Mu)SiteB IfRun)as(en & flag & mid & Inner & MGen & Call & SFm & Sm).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen & Oen) & Ben & _).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
+ right;subst flag.
assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
pose proof(QCD.started_skip m last ret Hs TailRun)as Lm.
exists en,mid;split;[exact Inner|split;[exact Call|rewrite Exit,Lm;exact SFm]].
+ left.
destruct(YaJ3 en mid ev rec flag Men Fe Gap Sen Call F1)as(_ & Bm).
destruct(Ya8c en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_ & Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx F)SFm).
apply Tail;split.
* apply(YqN e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)].
* exact(proj2(YrU mid m ev rec Em Pm)).
Qed.

Theorem YefI {F}(start e t:state 64 F)ev rec exn:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_call)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydv YhZ f ||bool_decide(f=strlit "get_account") ||bool_decide(f=strlit "is_account_alive"))=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(before_mark YbU(Yh guestFn_op_call))e(rjbL e ev rec)site f args) ->
Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(Yh guestFn_op_call,e)=(Some(Exception(strlit "EvmErr")exn),t) ->
Ydo e t ev rec /\Yik t ev rec.
Proof.
intros Cs Root M Fe Gap Writers Sx Bf Ba Run.
destruct call_cut as(Cut0 & Sh & FT).
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
assert(FromQ:forall x,Yl t=Yl x ->qbb e ev rec x ->Ydo e t ev rec /\Yik t ev rec).
{ intros x SF(Bx & Px);assert(Et:Yx t=Yx x)by exact(f_equal(@Yx F)SF).
exact(conj(YqN e x t ev rec Et Bx)(YrU x t ev rec Et(conj(proj1(proj1 Bx))Px))). }
destruct(YCt _ _ _ Cut0 _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u & last & Path & Site & Bind)].
{ destruct(YefE start e t e ev rec _ Cs Root M Fe Gap Writers Ie Early eq_refl)as(Bt & Pt & _).
exact(conj Bt(conj(proj1(proj1 Bt))Pt)). }
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(YefE start e pre e ev rec None Cs Root M Fe Gap Writers Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite Sh in Bind,Site.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Ca:forall x,rjbL e ev rec x ->child_arena x rec).
{ intros x((Sx' & _) & _ & Ar).
destruct Ar as(hp & fp & sp & (_ & Fp & Sp) & (_ & _ & _ & Le' & _)).
destruct(proj1(proj2 Sx'))as(base & cap & top & _ & _ & Top & TR & _).
rewrite Sp in Top;injection Top as <-.
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(seq_split _ _ _ _ _ Bind)as[(m & IfRun & TailRun)|(_ & IfThrow)].
- pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteT.
pose proof(path_mapped _ _ _ _ M SiteT)as Mm.
rewrite call_tail_shape in TailRun.
assert(Tail:qbb e ev rec m ->Ydo e t ev rec /\Yik t ev rec).
{ intros(Bm & Pm);apply(FromQ last(f_equal(fun x=>x)Exit));split.
- exact(YLp m last e ev rec QCD.after_started 1 _ started_tail_checked Mm Fe Gap Bm TailRun eq_refl).
- exact(proj2(Yr8 QCD.after_started m last ev rec 1 _ started_tail_checked Mm Fe(conj(proj1(proj1 Bm))Pm)TailRun eq_refl)). }
rewrite evaluate_eqn in IfRun;cbn[evaluate_body]in IfRun.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate IfRun.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfRun,SiteB.
+ exact(Tail(Ychp u m e ev rec Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfRun)).
+ destruct(Ydlz _ _ _ _(proj1 Mu)SiteB IfRun)as(en & flag & mid & Inner & MGen & Call & SFm & Sm).
destruct(classic(flag=ValWord(n2w 1)))as[F1|F1].
* subst flag;assert(Hs:Ya m(strlit "started")(n2w 1))by(unfold Ya;exact Sm).
destruct(Y0r m last _ Hs TailRun)as(v & Bad);discriminate Bad.
* pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen & Oen) & Ben & _).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(YaJ3 en mid ev rec flag Men Fe Gap Sen Call F1)as(_ & Bm).
destruct(Ya8c en mid ev rec flag Men Fe(conj(proj1 Sen)Ben)Call F1)as(_ & Pm).
assert(Em:Yx m=Yx mid)by exact(f_equal(@Yx F)SFm).
apply Tail;split.
{ apply(YqN e mid m ev rec Em);split;[exact(proj1 Bm)|intros a A;rewrite(proj2 Bm a A);exact(Oen a A)]. }
{ exact(proj2(YrU mid m ev rec Em Pm)). }
- rewrite evaluate_eqn in IfThrow;cbn[evaluate_body]in IfThrow.
destruct(eval u YyF)as[[[w]| |]|]eqn:G;try discriminate IfThrow.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in IfThrow,SiteB.
+ exact(FromQ last Exit(YdlC u last e ev rec exn Mu Fe Gap(conj(proj1 Iu)(proj1(proj2 Iu)))IfThrow)).
+ destruct(YboE _ _ _ _ exn(proj1 Mu)SiteB IfThrow)as(en & mid & Inner & MGen & GT & SF).
pose proof(rjbL_data e u en ev rec MGen Iu)as Ien.
pose proof Ien as((Sen & Oen) & Ben & Aen).
pose proof(path_mapped _ _ _ _ M Inner)as Men.
destruct(YbZP en mid ev rec exn Men Fe Gap Aen(Ca en Ien)Sen GT)as(Sm & Om).
pose proof(Ycg5 en mid ev rec exn Men Fe(conj(proj1 Sen)Ben)GT)as Bm.
assert(SFt:Yl t=Yl mid)by(rewrite Exit;exact SF).
apply(FromQ mid SFt);split.
* split;[exact Sm|intros a A;rewrite(Om a A);exact(Oen a A)].
* exact(proj2 Bm).
Qed.
End QatO.

Module QAZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import lemmas.
Import QdQ Qdr QfX.
Import Qex QcE.
Import QMS Qr7 QiG.
Import QNk Qg1.


Import QOP.
Import QFl Qb3 Qa5 Qf2.
Import QsH QNH.


Import Q1E Q2y QiL.
Import QabU Qfi QkN QfZ Qdl Qik QaI QmG QaC QAb QlZ Q9A QgP Qea.
Import Qme Qk9 Qacg QlN Qadf.
Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds Qd0 QabS Q8E QKv QGK QvE QMh Qac5 QOt QmM QsO Qack.
Import QTg Qlm Q2n QcD Q2o QwH QjT QLZ QIe QwF QJm.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QhU Qxo.
Import Qcc.

Import QFV.
Import Qbw Qbp QdE Qit QaL Qiy Qek QaQ Qa1.
Import QjF QcP Qbo Qah QbU.
Import QfF.

Import QgR Qao Qa6 Qhw QeT.
Import Qkt.
Import QjP Qh9.
Import QmC QlM.
Import QdN QO3 QQX.

Import QT2 QUi.
Import QUr QAj.
Import Qjp QjL Qq7 Qeq.

Import Qni Qjg.
Import Qd6 QyW QVD QcW.
Import QUN QGC QN4 QHe.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY QzD.
Import QQ4 QK1 Qjz QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad QBm QDE QdS Qpf QjE QoK QaV.
Import QeN QiY.

Import Q06 QjA.
Import QSr QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt QCq.

Import Qab4 ProtectedGlobal Q1w Q8s Q19 Qac6.
Import QiZ QOF QeJ Qt3 QMF QnQ Qf7.
Import QakF Qahi QBl QBF Qae QbL Qiu QabM Qaje Q95 QgM QlG Qbr Qia QpG Qfq QBq Qkp.
Import QB3 Qon QRW QsG Qb8.
Import Qaco QaK QiU Qsl QeO QhH QR8 Qgw Qel Qac QsS.
Import Qamt Qaot Qafx QWz.
Import Qp2.
Import QagM QFK Qae0 Qa2 QeL Qaim Qqk QZq QHj.
Import Qjf.
Import QaB.
Import QxX QbQ QkZ Qnv Qh1 Qkb Qxp QjM Qer Qbv Qbc QhF Qom QhS Qa3.
Import Q4k QCD QoB.
Import Qajf QeX QacI Qk5.

Import Qay QaH QT QN Qpu Qgb Qak Qa0.
Import QU QQ QY Qhz QcZ Qap Qbh Qvf QzR.
Import Qmj Qid QaJ QaF Qa7 QaY QaP.
Import Qqs Ql4 QaX Qfb Qv6.
Import Qj3 Qri Qbu Qag Qcv QAe Qkw Qbq Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qaf Qab Qaa Qaw QbA QcK Qgn Qaj QZ QgB QiX QbF QnL QG QbK QJ.
Import QAx Qqi.
Import MessageFields Qm4 Ql3 QdO QMG QlO QdX QaE Qcf.
Import Qaou Qeg QRJ Qjn QanE Qbg.
Import QoH QBE Qet.
Import Qp1 Qxq Qxl QjR Qbe QaM Qci QbV.
Import Qn9 Qav Qj6 QeV Qpp QtS Qaab.
Import Qd9 Qln Qafr Q3M Qaoy QjN.
Import QG2.
Import asm.
Import QsY QCu QBP QAR.
Import Qbf QtZ QAM QBJ QdN QgW Qcj QBD Qar Qa4 Qe0 Qcd.
Import QakS QafM.
Import Qzh Qeg.
Import Qgf QalE QdO.
Import QacI Qamu QiP.
Import QO9.
Import QoB QRm.
Import Qaky.
Import QBm QCq Qov.

Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qm3 Qb1.

Import QLO QAj.
Import QHv QJR.
Import Qk7 QcL Qai Qc6 QbE Qau Qa5 Qaj Qcy.
Import QcY Qji QzD.
Import QMG QWo.

Import QLP Qn1 QmT QlF QjC Qax Qj5 QLN Qcl Qdc.
Import QaoB.
Import Qaos.

Import QmS.
Import QLr QuE Qmc Qdd.
Import QoL QiX QgB Qj4 Qq7 QaL QAB Qi6 QcK.

Import QeG QBe QiU Qwn Qdr Qks QaX QZ.

Import QPe.
Import Qav Quv.

Import Qri Ql4 Qa0 MessageFields.

Import QbZ QaN QxF.
Import Q9s QxG Qko Qmh QqM Q07 Qj7.
Import Qakj QkG QdW Qab Q61 Qr1.
Import Qsl QzG Qj3 Qkw.
Import Qakk QaE.

Import Qxo QTi QwF Qyr QTg QOA Qds QaI Qae.
Import Qk5 QajH Q06 QDE QdX QdS.
Import QFV QNL.
Import QMD QyP Qsg QHr Qr9.
Import QMF QajV Qahf QBL QeO QfF QhH Qel Qay QaH.
Import QHg QHm QGN QJx Qpl QIS Qa7 QlM.
Import Qaaw QFU Qvk Qcf Qpf.
Import QsG Qp2 QbA.
Import QpG.
Import Qbc QK1 QaS Qad Qb8.
Import QR8 QDb Qku Qgw Qdi Qjf Qfq Qia QyZ.
Import Qkv QnQ Qf7 Qt3 Qjz QjA Qaq QOF.
Import QbS.
Import QajJ Q96 QamK QTj QeX QaoC.
Import Qqp QKo QkT QlO.
Import QjR QkZ Qbv QeJ QbQ Qaw.

Import Qxg.

Import QRJ Qj6 Qpp QtS Qaab Qbe QG2 Qln Qci QjN.
Import QagX Qp1 Q4k QQu QTs QcE QaB Qbl Qbg.

Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QY.
Import QdQ QxT Qam.
Import QvP Qgg QbK.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qac QaC.

Import QaV.
Import Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak.
Import QKb Qhz.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU ProtectedGlobal Q1C QBN QafL Q4S QBM Qag Qcc QBa.

Import QFp Q3J.
Import Base.
Import Qv6 Qar1 QPh QajO QahO Qbu QT QaM Qay QaH QdG QQ Qdn Qb6 QqD QPo.
Import QN QkZ QJ Qa8 Qbl.
Import QFp QUu.
Import alignment.
Import SourceAllocation.
Import Parameters.
Import SourceSemantics.
Import QFp QQu QTs QLv QUu QahJ QBF.
Import Qke QafY.
Local Opaque Yi guestAst evaluate dispatcher.

 
Fixpoint lr2(p:prog 64):option(list(exp 64)):=
match p with
|panLang.Skip=>Some[]
|panLang.Return e=>Some[e]
|Seq a b|If _ a b=>match lr2 a,lr2 b with Some xs,Some ys=>Some(xs++ys)%list|_,_=>None end
|Dec _ _ _ p|DecCall _ _ _ _ p=>lr2 p
|panLang.Store _ _=>Some[]
|panLang.Call(Some(None,None))_ _=>Some[]
|_=>None end.

Theorem YjAB {F} p xs:lr2 p=Some xs ->
forall(root:prog 64)(start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists expr st,List.In expr xs /\ reached root start(panLang.Return expr)st /\eval st expr=Some ret.
Proof.
revert xs;induction p;intros xs Check;cbn[lr2]in Check;
repeat match type of Check with context[match ?x with Some _=>_ |None=>_ end]=>
match x with lr2 _=>fail 1 |_=>destruct x end end;
try discriminate Check;
intros root start st0 t ret At Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
all:try solve[repeat match type of Run with context[match ?x with _=>_ end]=>destruct x end;try discriminate Run;
repeat match type of Run with context[if ?c then _ else _]=>destruct c end;try discriminate Run;
try(injection Run as Run _;discriminate Run)].
all:lazymatch goal with At: reached _ _(Dec _ _ _ _)_ |- _ =>
destruct(eval st0 e)as[val|]eqn:E;[|discriminate Run];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run];
destruct(evaluate(p,_))as[o u]eqn:Body;injection Run as -> _;
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply dec_run;[eassumption|first[eassumption|symmetry;eassumption]]]|exact Body] |_=>idtac end.
all:lazymatch goal with At: reached _ _(DecCall _ _ _ _ _)_ |- _ =>
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run];
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run];
destruct(clock st0=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run;
destruct(evaluate(b,_))as[[r|]u]eqn:B;[destruct r|];try discriminate Run;
destruct(_ && _)%bool eqn:Sh;[|discriminate Run];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T;
destruct(evaluate(p,_))as[o z]eqn:Body;injection Run as -> _;
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply continuation_run;[exists vs;split;[exact A|split;[exact L|exact Cl]]|exact B|exact S|exact T]]|exact Body] |_=>idtac end.
all:try solve[
destruct(eval st0 e)as[val|]eqn:E;[|discriminate Run];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate Run];
destruct(evaluate(p,_))as[o u]eqn:Body;injection Run as -> _;
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply dec_run;[eassumption|first[eassumption|symmetry;eassumption]]]|exact Body]].
all:try solve[
destruct(lr2 p1)as[lefts|];[|discriminate Check];destruct(lr2 p2)as[rights|];[injection Check as <-|discriminate Check];
destruct(evaluate(p1,st0))as[[r|]u]eqn:First;
[injection Run as -> <-;destruct(IHp1 _ eq_refl _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))First)as(x & st & In & R & E);
exists x,st;split;[apply in_or_app;left;exact In|auto]
|destruct(IHp2 _ eq_refl _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ First))Run)as(x & st & In & R & E);
exists x,st;split;[apply in_or_app;right;exact In|auto]]].
all:try solve[
destruct(lr2 p1)as[lefts|];[|discriminate Check];destruct(lr2 p2)as[rights|];[injection Check as <-|discriminate Check];
destruct(eval st0 e)as[[[w]| | ]|]eqn:G;try discriminate Run;
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ p1 p2 _ _ G))as Branch;
destruct(negb _)eqn:Z in Run,Branch;
[destruct(IHp1 _ eq_refl _ _ _ _ _ Branch Run)as(x & st & In & R & E);exists x,st;split;[apply in_or_app;left;exact In|auto]
|destruct(IHp2 _ eq_refl _ _ _ _ _ Branch Run)as(x & st & In & R & E);exists x,st;split;[apply in_or_app;right;exact In|auto]]].
all:try solve[
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate Run];
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate Run];
destruct(clock st0=?0)eqn:Cl;[discriminate Run|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in Run;
destruct(evaluate(b,_))as[[r|]u]eqn:B;[destruct r|];try discriminate Run;
destruct(_ && _)%bool eqn:Sh;[|discriminate Run];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T;
destruct(evaluate(p,_))as[o z]eqn:Body;injection Run as -> _;
eapply IHp;[exact Check|eapply reached_child;[exact At|eapply continuation_run;[exists vs;auto|exact B|exact S|exact T]]|exact Body]].
all:try solve[
injection Check as <-;destruct(eval st0 e)eqn:E;[|discriminate Run];destruct(_<=?_)in Run;[injection Run as -> _|discriminate Run];
exists e,st0;split;[now left|auto]].
all:repeat match goal with q:(_*_)%type |- _ => destruct q end;
repeat match type of Check with context[match ?x with _=>_ end]=>destruct x end;try discriminate Check;
cbn in Run;repeat match type of Run with context[match ?x with _=>_ end]=>destruct x end;try discriminate Run;
repeat match type of Run with context[if ?c then _ else _]=>destruct c end;try discriminate Run.
Qed.

 
Example gc_rest2_returns:lr2 YcN=Some[panLang.Const(n2w 1)].
Proof. vm_compute;reflexivity. Qed.
Lemma YbHq {F}(u last:state 64 F)v:evaluate(YcN,u)=(Some(panSem.Return v),last) ->v=ValWord(n2w 1).
Proof.
intro Run;destruct(YjAB _ _ gc_rest2_returns YcN u u last v(reached_root _ _)Run)as(e & st & [<-|[]] & _ & Read).
cbn in Read;injection Read as <-;reflexivity.
Qed.

 
Definition YrQ(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "start_child") |_=>false end.


Definition Yabv:=match prefix_target YrQ[]YcN with Some(Seq(panLang.Call _ _ a)_)=>a |_=>[]end.
Definition Yhr:prog 64:=panLang.Call(Some(None,None))(strlit "start_child")Yabv.
Example sc_cut:prefix_target YrQ[]YcN=Some(Seq Yhr(panLang.Return(panLang.Const(n2w 1)))).
Proof. vm_compute;reflexivity. Qed.






 
End QAZ.

Module Qsb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN Qds QaY Qadf.

Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QjA Qf7 QnQ QbS Qaq QhU Qxo.
Import QK1 Qcc Qbh QqM QCq.
Import QBm QDE Qjz.
Import QFV QdS Qb8 Qcf QdX Qpf.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QcP Qbo Qah QbU.
Import QfF.
Import Qak QY.
Import QgR QeL Qam Qao Qbg Qa6 Qhw QeT Qaf.
Import QeO QbF QaK Qkt QaH Qay.
Import QjP Qh9.
Import QmC QlM.
Import QdN QO3 QQX.
Import Qeg.
Import QT2 QUi.
Import QUr QAj.
Import Qjp QjL Qq7 Qbh Qeq.

Import Qni QdO Qjg.
Import Qd6 QyW QVD QcW Qkw.
Import QUN QGC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QK1 Qjz QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad QBm QDE QdS Qcf QdX Qpf Qgb QjE QoK QaV.
Import QeN QiY QaE.
Import QhH Qel.
Import Q06 QjA.
Import QsS QSr QeX QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt Qk5 QCq.

Import Qab4 ProtectedGlobal Q1w Q8s QZq QxX Q19 Qac6.
Import QiZ Qet Qaw QOF QeJ Qt3 QMF QnQ Qf7.
Import QakF Qahi Qa2 QbV QBl QBF Qom Qae QbL Qat Qiu Qd9 Qbe Qbv QQ QabM Qaje Q95 Qxl Qav QgM QlG Qa3 Qbr Qag QHj Qjf Qgw Qia QpG Qfq Qxp QjM QBq Qkp.
Import QhS QZ QbQ Qer Qab Qaa QB3 Qon QRW QsG Qb8.
Import SourceSemantics.
Import Qaco QaK QiU Qsl QeO QhH QR8 Qgw Qel Qac QsS QeX QaH.
Import Qamt Qaot Qafx QWz Qj3 Qv6.
Import QbA Qp2.
Import QagM QaF QFK Qae0 Qa2 Qbq QcK QeL QoH Qaim Qqk Qqs QZq QHj.
Import Qbg Qjf.
Import QaB.
Import QxX Qet Qaw QbQ Qxl QjR QkZ Qnv Qh1 Qkb Qbe QeV Qj6 Qxp QjM QbV Qer Qbv QaJ Qbc QhF Qom QhS Qa3.
Import Q4k QCD QaM QoB.

Import Qajf.

Import Qpu Qgb.
Import Qvf QzR.
Import Qmj Qid.
Import Qqs Qfb Qv6.
Import Qbu Qcv QAe Qa8 Qat QeK QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QnL.
Import QAx Qqi.

Import Qaou Qjn QanE.
Import QBE.
Import QHj.
Import QaTK.
Import Qxq Qxl QaM.
Import QeV.
Import Qd9 Qafr Q3M Qaoy.

Import QHg QHm QGN QJx Qpl QIS QlM.
Import QHe QiG QhI QGC QaJ.
Import Qafd.
Import Qm4 Ql3.
Import QWz QFK Qae0 QiN.
Import QsY QCu QBP QAR.
Import Qbf QtZ QAM QBJ QdN QgW Qcj QBD Qar Qa4 Qe0 Qcd.
Import QakS QafM.
Import Qzh Qeg.
Import Qgf QalE QdO.
Import QacI Qamu QiP.
Import QO9.
Import QoB QRm.
Import Qaky.
Import QBm QCq Qov.

Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qm3 Qb1.

Import QLO QAj.
Import QHv QJR.
Import Qk7 QcL Qai Qc6 QbE Qau Qa5 Qaj Qcy.
Import QcY Qji QzD.
Import QMG QWo.

Import QLP Qn1 QmT QlF QjC Qax Qj5 QLN Qcl Qdc.
Import QaoB.
Import Qaos.

Import QmS.
Import QLr QuE Qmc Qdd.
Import QoL QiX QgB Qj4 Qq7 QaL Qa7 QAB Qi6 QcK.

Import QeG QBe QiU Qwn Qdr Qks QaX QZ.

Import QPe.
Import Qav Quv.

Import Qri Ql4 Qa0 MessageFields.

Import QbZ QaN QxF.
Import Q9s QxG Qko Qmh QqM Q07 Qj7.
Import Qakj QkG QdW Qab Q61 Qr1.
Import Qsl QzG Qj3 Qkw.
Import Qakk QaE.

Import Qxo QTi QwF Qyr QTg QOA Qds QaI Qae.
Import Qk5 QajH Q06 QDE QdX QdS.
Import QFV QNL.
Import QMD QyP Qsg QHr Qr9.
Import QMF QajV Qahf QBL QeO QfF QhH Qel Qay QaH.
Import Qaaw QFU Qvk Qpf.
Import QsG Qp2 QbA.
Import QpG.
Import Qbc QK1 QaS Qad Qb8.
Import QR8 QDb Qku Qgw Qdi Qjf Qfq Qia QyZ.
Import Qkv QnQ Qf7 Qt3 Qjz QjA Qaq QOF.
Import QbS.
Import QajJ Q96 QamK QTj QeX QaoC.
Import Qqp QKo QkT QlO.
Import QjR QkZ Qbv QeJ Qaw.

Import Qxg.

Import QRJ Qj6 Qpp QtS Qaab Qbe QG2 Qln Qci QjN.
Import QBF Qafx QpV QagM Qn9 QoH QaY.

Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QY.
Import QdQ QxT Qam.
Import QvP Qgg.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qac QaC.

Import QaV.
Import Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak.
Import QKb Qhz.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU ProtectedGlobal Q1C QBN QafL Q4S QBM Qag Qcc QBa.


Import QagX Qp1 Q4k QFp QQu QcE QaB QbK Qbl Qbg.
Import Qj9 QTs QLv Q3J.
Import Qet QbQ Qcf.
Import Base.
Import Qv6 Qar1 QPh QajO QahO Qbu QT QaM Qay QaH QdG QQ Qdn Qb6 QqD QPo.
Import QN QkZ QJ Qa8 Qbl.

Import QFp QTs QLv QUu QBF.
Import QafY.

Import QatO Qj9 QoH Qke QAZ QahJ QWA QQu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YoF {F}(o x y:state 64 F)ev rec:Yx y=Yx x ->qbb o ev rec x ->qbb o ev rec y.
Proof. intros E(B & P);exact(conj(YqN o x y ev rec E B)(Yej x y ev E P)). Qed.

Lemma YgC {F}(o x y:state 64 F)ev rec:Yl y=Yl x ->qbb o ev rec x ->qbb o ev rec y.
Proof. intro E;exact(YoF o x y ev rec(f_equal(@Yx F)E)). Qed.

 
Lemma YcwU {F}(s t o:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,(w2n a<w2n ev \/w2n ev+280<=w2n a \/exists j,List.In j[8;16;24;32;40;88;136;232] /\a=(ev+n2w j)%w) ->memory t a=memory s a) ->
qbb o ev rec s ->qbb o ev rec t.
Proof.
intros Fe Gap Gl Kp(Bx & Bf).
split;[exact(YdDN s t o ev rec Fe Gap Gl Kp Bx)|].
apply(Yio s t ev);[rewrite Gl;reflexivity| |exact Bf].
intros i I;unfold Yj;apply Kp;right;right;exists i;split;[destruct I as[->|[->| ->]];cbn;tauto|reflexivity].
Qed.

 
Lemma YhQt {F} root(start:state 64 F)ev rec site f args:
mapped start ->YG ev ->YcE f=true ->YJ site f args ->
YcC root start(fun x=>Yik x ev rec)site f args.
Proof.
intros M Fr Check Here x body ls rt o z Visit((Ex & Cur & Empty & Sx) & Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs & _ & L & _);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key YaOk ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f(YAd f Check))as K.
exact(Ybw key 7 f K vs body ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Global:YD z ev /\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\Ybd z).
{ split;[unfold YD;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w & Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:Yge z ev ->Yab z ev ->Yik z ev rec)by(intros St Buf;split;[unfold Ya0;tauto|exact Buf]).
unfold YcE in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+ apply Finish;[exact(YaK4 x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(Ybzc x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+ apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs & _ & Look & _);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
apply Finish;[exact(YatR(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Body Good)|exact(Ybv4(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good(Yej x _ ev eq_refl Gx))].
+ apply bool_decide_spec in Push;subst f;destruct(YB4 x args body ls rt(proj1 Mx)Enter)as(-> & Width).
apply Finish;[exact(Ya0r(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good)|].
exact(Ya7y(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good(Yej x _ ev eq_refl Gx)).
Qed.

Lemma YTY {F} root(start o:state 64 F)ev rec site f args:
mapped start ->YG ev ->w2n rec+104<=w2n ev ->YcE f=true ->YJ site f args ->
YcC root start(qbb o ev rec)site f args.
Proof.
intros M Fe Gap Se Here x p ls rt r z At(Bx & Px)Enter Body Fl.
pose proof(YjI root start o ev rec site f args M Fe Gap Se Here x p ls rt r z At Bx Enter Body Fl)as Bz.
pose proof(YhQt root start ev rec site f args M Fe Se Here x p ls rt r z At(conj(proj1(proj1 Bx))Px)Enter Body Fl)as Pz.
exact(conj Bz(proj2 Pz)).
Qed.

 
Lemma YaAb {F} root(start o:state 64 F)ev rec site args:
mapped start ->YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "charge_state_gas")args ->
YcC root start(qbb o ev rec)site(strlit "charge_state_gas")args.
Proof.
intros M Fe Gap Here x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Look)as ->.
pose proof Ix as((Sx & _) & _).
pose proof(proj1(proj1 Sx))as Ev.
pose proof(YdXY(set_locals ls(dec_clock x))z ev _ YabE r(proj1 Mx)Ev Fe
(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))(proj2(proj2 state_charge_writes_checked))charge_cw Body)as Kp.
exact(YcwU x z o ev rec Fe Gap(YaF8(set_locals ls(dec_clock x))z r(proj1 Mx)Body)Kp Ix).
Qed.

 
Lemma Ybj2 {F}(x z o:state 64 F)ev rec r:
mapped x ->YG ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaU r ->
qbb o ev rec z.
Proof.
intros Mx Fe Gap((Sx & Ox) & Bx)Run Flow.
pose proof(proj1 Sx)as(Ev & Cur & (empty & Empty) & _).
assert(Safe:@YCz F(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(Yzt _(YmM 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qav.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbI _ _ x z r Run NR)as(vs & p & ls & sh & out & u & Args & Look & Body & _ & ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y48 entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G & Keep)end.
split.
- apply(Yawz x(set_locals(locals x)u)o ev rec Fe Gap G);[|exact(conj Sx Ox)].
intros a Away;apply Keep;intros i In;apply Away;cbn[Yjf List.In]in *;tauto.
- apply(Yio x(set_locals(locals x)u)ev);[change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals x)(strlit "frame_mem_ptr"));rewrite G;reflexivity| |exact Bx].
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof.
intros i I;unfold Yj;change(memory u(ev+n2w i)%w=memory x(ev+n2w i)%w);apply Keep;intros j J E.
apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(unfold Ymm in I;cbn in J,I;change(dimword 64)with 18446744073709551616;intuition lia).
unfold Ymm in I;cbn in J,I;intuition lia.
Qed.

 
Lemma Ybly {F}(x z o:state 64 F)ev rec a e r:
YuS[64;72;184]a e=true ->YG ev ->w2n rec+104<=w2n ev ->
qbb o ev rec x ->evaluate(panLang.Store a e,x)=(r,z) ->YaU r ->qbb o ev rec z.
Proof.
intros Sq Fe Gap Ix Run Flow.
pose proof Ix as((Sx & _) & _);pose proof(proj1(proj1 Sx))as Ev.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x a)as[[[dst]| |]|]eqn:A,(eval x e)as[v|]eqn:V;
try(injection E as <- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as <- <-;cbn in Flow;contradiction).
injection E as <- _.
destruct(Yzq _ _ _ x ev dst v Sq Ev A V)as(i & wv & In & -> & ->).
apply(YcwU x z o ev rec Fe Gap(proj2(Ybi _ _ _ _ Run)));[|exact Ix].
intros addr Aw;apply(proj2(proj2(YbE _ _ _ _ _ _ A V Run)));intro E0;subst addr.
destruct Aw as[Aw|[Aw|(j & J & E1)]];
[rewrite Off in Aw by(cbn in In;intuition lia);lia|rewrite Off in Aw by(cbn in In;intuition lia);cbn in In;intuition lia
|apply(f_equal(@w2n 64))in E1;rewrite !Off in E1 by(cbn in In,J;intuition lia);cbn in In,J;intuition lia].
Qed.

 
Definition gcw {F}(o:state 64 F)ev rec(q:panLang.prog 64)(s:state 64 F):=forall site f args,gc_wr f=true ->YJ site f args ->
YcC q s(qbb o ev rec)site f args.

 
Lemma Ybff {F}(s t o:state 64 F)ev rec stmt r:
Yj7 YaVH(effect_function gc_bnd 5)stmt=true ->mapped s ->YG ev ->w2n rec+104<=w2n ev ->
gcw o ev rec stmt s ->qbb o ev rec s ->evaluate(stmt,s)=(r,t) ->YaU r ->qbb o ev rec t.
Proof.
intros Check M Fr Gap W Qs Run Flow.
set(Q:=qbb o ev rec).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y E _ _;exact(YoF o x y ev rec E)).
assert(Calls:forall site f args,gc_bnd f=true ->YJ site f args ->YcC stmt s Q site f args).
{ intros site f args B Here.
unfold gc_bnd in B;rewrite !Bool.orb_true_iff in B;destruct B as[[[[Se|Lt]|Cg]|Cr]|Wg].
- exact(YTY stmt s o ev rec site f args M Fr Gap Se Here).
- apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation stmt s Q(strlit "u256_lt")Al Transfer M site args Here).
- apply bool_decide_spec in Cg;subst f;exact(YaAb stmt s o ev rec site args M Fr Gap Here).
- apply bool_decide_spec in Cr;subst f;exact(Yau6 stmt s o ev rec site args M Fr Gap Here).
- exact(W site f args Wg Here). }
refine(Yzp stmt s Q Transfer _(Yoq stmt s Q Transfer gc_bnd Calls M 5)M YaVH _ stmt Check s r t(reached_root _ _)Qs Run Flow).
intros q Sp x r0 z At Ix Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
unfold YaVH,YchN in Sp;rewrite !Bool.orb_true_iff in Sp;destruct Sp as[[Rc|Sp]|Sp].
- apply Ya8C in Rc;subst q.
exact(Ybj2 x z o ev rec r0 Mx Fr Gap Ix Body Fl).
- destruct q;try discriminate Sp.
assert(R0:r0=None).
{ pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x e)as[[[dst]| |]|],(eval x e0);try(injection E as <- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _);try(injection E as <- <-;cbn in Fl;contradiction).
injection E as <- _;reflexivity. }
subst r0;destruct Ix as(Bx & Px).
split;[exact(Yagp x z o ev rec _ _ Sp Fr Gap Bx Body)|exact(proj2(YaMD x z ev rec _ _ Sp Fr(conj(proj1(proj1 Bx))Px)Body))].
- destruct q;try discriminate Sp.
exact(Ybly x z o ev rec _ _ r0 Sp Fr Gap Ix Body Fl).
Qed.

 
Lemma Yf20 {F}(en u last o:state 64 F)ev rec c a b ret:
Yj7 YaVH(effect_function gc_bnd 5)a=true ->mapped u ->YG ev ->w2n rec+104<=w2n ev ->
reached Yby en(Seq(If c a panLang.Skip)b)u ->(forall s,reached Yby en a s ->gcw o ev rec a s) ->qbb o ev rec u ->
evaluate(Seq(If c a panLang.Skip)b,u)=(Some(panSem.Return ret),last) ->
qbb o ev rec last \/
exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m /\evaluate(b,m)=(Some(panSem.Return ret),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m & IfRun & Rest)|(_ & IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(Ybff u m o ev rec a None Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(Ybff u last o ev rec a _ Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.

Lemma Yf21 {F}(en u last o:state 64 F)ev rec c a b ex:
Yj7 YaVH(effect_function gc_bnd 5)a=true ->mapped u ->YG ev ->w2n rec+104<=w2n ev ->
reached Yby en(Seq(If c a panLang.Skip)b)u ->(forall s,reached Yby en a s ->gcw o ev rec a s) ->qbb o ev rec u ->
evaluate(Seq(If c a panLang.Skip)b,u)=(Some(Exception(strlit "EvmErr")ex),last) ->
qbb o ev rec last \/
exists m,evaluate(If c a panLang.Skip,u)=(None,m) /\qbb o ev rec m /\evaluate(b,m)=(Some(Exception(strlit "EvmErr")ex),last).
Proof.
intros Ck Mu Fe Gap Site Wa Iu Run.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
destruct(seq_split _ _ _ _ _ Run)as[(m & IfRun & Rest)|(_ & IfRun)].
- right;exists m;split;[exact IfRun|split;[|exact Rest]].
pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(Ybff u m o ev rec a None Ck Mu Fe Gap(Wa u SiteB)Iu E Logic.I).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as <-;exact Iu.
- left;pose proof IfRun as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ G))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
+ exact(Ybff u last o ev rec a _ Ck Mu Fe Gap(Wa u SiteB)Iu E eq_refl).
+ rewrite evaluate_eqn in E;cbn[evaluate_body]in E;discriminate E.
Qed.

 
Definition Ybr6 {F}(o:state 64 F)ev rec(en:state 64 F):=
gcw o ev rec(before_mark gc_m1 Yby)en /\
(forall q s,reached Yby en q s ->gcw o ev rec q s) /\
(forall s,reached Yby en Ygs s ->gcw o ev rec(before_mark gc_m2 Ygs)s).

 
Theorem Ydxr {F}(en t o:state 64 F)ev rec ret:
mapped en ->YG ev ->w2n rec+104<=w2n ev ->Ybr6 o ev rec en ->
qbb o ev rec en ->evaluate(Yby,en)=(Some(panSem.Return ret),t) ->
qbb o ev rec t \/
exists u last,reached Yby en YcN u /\qbb o ev rec u /\
evaluate(YcN,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M Fe Gap(W1 & Wr & W2)Ien Run.
destruct gc_checked as(K1 & K2 & K3 & K4).
destruct gc_cut1 as(C1 & S1).
destruct(YgP _ _ _ _ C1 _ _ _ _ _(reached_root Yby en)Run)as(u & last & Path & Site & _ & Bind).
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Ybff en pre o ev rec _ None K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(YoF o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(Yf20 en u last o ev rec _ _ _ _ K2 Mu Fe Gap Site(fun s R=>Wr _ s R)Iu Bind)as[Il|(m & IfRun & Im & Rest)].
{ left;exact(YgC o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2 & S2).
destruct(YgP _ _ _ _ C2 _ _ _ _ _ SiteR Rest)as(u2 & last2 & Path2 & Site2 & _ & Bind2).
destruct(Yjy _ _ _ _ _ Path2 _ _ Bind2)as(z2 & Back2 & Exit2);rewrite Rest in Back2;injection Back2 as <-.
destruct(YfW _ _ _ _ _ Path2)as(pre2 & Exec2 & Data2).
pose proof(Ybff m pre2 o ev rec _ None K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(YoF o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:Yl t=Yl last2)by(rewrite Exit;exact Exit2).
destruct(Yf20 en u2 last2 o ev rec _ _ _ _ K4 Mu2 Fe Gap Site2(fun s R=>Wr _ s R)Iu2 Bind2)as[Il|(m2 & IfRun2 & Im2 & Rest2)].
{ left;exact(YgC o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.

 
Theorem Yf22 {F}(en t o:state 64 F)ev rec ex:
mapped en ->YG ev ->w2n rec+104<=w2n ev ->Ybr6 o ev rec en ->
qbb o ev rec en ->evaluate(Yby,en)=(Some(Exception(strlit "EvmErr")ex),t) ->
qbb o ev rec t \/
exists u last,reached Yby en YcN u /\qbb o ev rec u /\
evaluate(YcN,u)=(Some(Exception(strlit "EvmErr")ex),last) /\Yl t=Yl last.
Proof.
intros M Fe Gap(W1 & Wr & W2)Ien Run.
destruct gc_checked as(K1 & K2 & K3 & K4).
destruct gc_cut1 as(C1 & S1).
destruct(YCt _ _ _ C1 Yby en en t _ ex(reached_root Yby en)Run)as[Pre|(u & last & Path & Site & Bind)].
{ left;exact(Ybff en t o ev rec _ _ K1 M Fe Gap W1 Ien Pre eq_refl). }
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(Ybff en pre o ev rec _ None K1 M Fe Gap W1 Ien Exec Logic.I)as Ipre.
pose proof(YoF o pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite S1 in Bind,Site.
destruct(Yf21 en u last o ev rec _ _ _ _ K2 Mu Fe Gap Site(fun s R=>Wr _ s R)Iu Bind)as[Il|(m & IfRun & Im & Rest)].
{ left;exact(YgC o last t ev rec Exit Il). }
pose proof(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ IfRun))as SiteR.
pose proof(path_mapped _ _ _ _ M SiteR)as Mm.
destruct gc_cut2 as(C2 & S2).
destruct(YCt _ _ _ C2 Yby en m last _ ex SiteR Rest)as[Pre2|(u2 & last2 & Path2 & Site2 & Bind2)].
{ left;exact(YgC o last t ev rec Exit(Ybff m last o ev rec _ _ K3 Mm Fe Gap(W2 m SiteR)Im Pre2 eq_refl)). }
destruct(Yjy _ _ _ _ _ Path2 _ _ Bind2)as(z2 & Back2 & Exit2);rewrite Rest in Back2;injection Back2 as <-.
destruct(YfW _ _ _ _ _ Path2)as(pre2 & Exec2 & Data2).
pose proof(Ybff m pre2 o ev rec _ None K3 Mm Fe Gap(W2 m SiteR)Im Exec2 Logic.I)as Ipre2.
pose proof(YoF o pre2 u2 ev rec(eq_sym Data2)Ipre2)as Iu2.
pose proof(path_mapped _ _ _ _ M Site2)as Mu2.
rewrite S2 in Bind2,Site2.
assert(Ex:Yl t=Yl last2)by(rewrite Exit;exact Exit2).
destruct(Yf21 en u2 last2 o ev rec _ _ _ _ K4 Mu2 Fe Gap Site2(fun s R=>Wr _ s R)Iu2 Bind2)as[Il|(m2 & IfRun2 & Im2 & Rest2)].
{ left;exact(YgC o last2 t ev rec Ex Il). }
right;exists m2,last2;split;[exact(reached_child _ _ _ _ _ _ Site2(seq_right_run _ _ _ _ IfRun2))|split;[exact Im2|split;[exact Rest2|exact Ex]]].
Qed.

 
Theorem YekB {F}(start e y o:state 64 F)ev rec r:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydv YhZ f ||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(before_mark YiY(Yh guestFn_op_create))e(rjbL o ev rec)site f args) ->
(forall site f args,YbWU f=true ->YJ site f args ->
YcC(before_mark YiY(Yh guestFn_op_create))e(rjbL o ev rec)site f args) ->
rjbL o ev rec e ->evaluate(before_mark YiY(Yh guestFn_op_create),e)=(r,y) ->YaU r ->
rjbL o ev rec y.
Proof.
intros Cs Root M Fe Gap Writers Fresh Ie Run Flow.
set(Q:=rjbL o ev rec).
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z E _ _;exact(rjbL_data o x z ev rec E)).
assert(Check:Yj7 YqI(effect_function Ydo6 5)(before_mark YiY(Yh guestFn_op_create))=true)
by exact create_prefix_checked.
refine(Yzp _ e Q T _(Yoq _ _ Q T Ydo6 _ M 5)M YqI _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as((Sx & Ox) & Bf & Ba).
pose proof(proj1(proj1 Sx))as Ev.
unfold Ydo6 in B;rewrite !orb_true_iff in B;destruct B as[[B|Cr]|Cw].
3:exact(Fresh site f args Cw Here x p ls rt r0 z At Ix Enter Body Fl).
2:{ assert(Ar:arithmetic_reader 5 f=true)by(unfold Yacu in Cr;rewrite !orb_true_iff in Cr;destruct Cr as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity).
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl). }
unfold cc_bnd,Yx1 in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr]|Zr]|Lt]|Ga].
+ assert(Ar:arithmetic_reader 5 f=true).
{ unfold YGO in Rd;apply Ymf in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Q f Ar T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Chg;subst f.
pose proof(YjI _ e o ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "charge_gas")args(or_intror(or_introl eq_refl))Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs & _ & Found & _).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
* assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some(
[(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])],
(Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YS9(set_locals ls(dec_clock x))z ev(Y8(memory x)ev 32)rv(proj1 Mx)Ev(Ybo _ _ _)Body)as(Mf & Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B0 & _).
apply(T x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Ix].
* change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjh(p,set_locals ls(dec_clock x))(proj1 Mx)(Yrw x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+ apply bool_decide_spec in Pop;subst f.
pose proof(YjI _ e o ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl)as Bz0.
destruct(YuX _ e ev rec M Fe site(strlit "stack_pop")args(or_introl eq_refl)Here x p ls rt r0 z At(conj Sx(conj Bf Ba))Enter Body Fl)as(_ & Bz & Az).
exact(conj Bz0(conj Bz Az)).
+ apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs & _ & Found & _).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(YmM 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof Fe as(Pf & Rf & _);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Ywr(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl & Mem).
apply(rjbL_write x z o ev rec Fe Gap Gl);[|exact Ix].
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros a[A|[A|(j & J & ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia].
+ destruct(classic(f=strlit "extend_memory"))as[->|Ne];[|exact(Writers site f args ltac:(rewrite Wr;reflexivity)Ne Here x p ls rt r0 z At Ix Enter Body Fl)].
destruct(YgN YiY _ _ _ _ _ _ _ _ Root At Here)as(site' & Root' & Here').
exact(YEE start x z o site' ev rec args p ls rt r0 Cs Root' Here' Mx Fe Gap Ix Enter Body Fl).
+ apply bool_decide_spec in Zr;subst f.
assert(Az:arithmetic_reader 5(strlit "u256_is_zero")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_is_zero")Az T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Lt;subst f.
assert(Al:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
exact(reader_invocation _ e Q(strlit "u256_lt")Al T M site args Here x p ls rt r0 z At Ix Enter Body Fl).
+ apply bool_decide_spec in Ga;subst f.
assert(Wg:(Ydv YhZ(strlit "get_account") ||bool_decide(strlit "get_account"=strlit "get_account"))=true)by(rewrite Bool.orb_true_iff;right;apply bool_decide_spec;reflexivity).
exact(Writers site(strlit "get_account")args Wg ltac:(discriminate)Here x p ls rt r0 z At Ix Enter Body Fl).
- intros q Sp x r0 z At Ix Body Fl;destruct q;try discriminate Sp.
exact(YarP x z o ev rec _ _ r0 Sp Fe Gap Ix Body Fl).
Qed.

 
Theorem Yidm {F}(start e t:state 64 F)ev rec ret:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydv YhZ f ||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(before_mark YiY(Yh guestFn_op_create))e(rjbL e ev rec)site f args) ->
(forall site f args,YbWU f=true ->YJ site f args ->
YcC(before_mark YiY(Yh guestFn_op_create))e(rjbL e ev rec)site f args) ->
(forall en,reached(Yh guestFn_op_create)e Yby en ->Ybr6 e ev rec en) ->
Yaw e ev rec ->Yab e ev ->Y7 e ->
evaluate(Yh guestFn_op_create,e)=(Some(panSem.Return ret),t) ->
qbb e ev rec t \/
(exists u2 last2,reached(Yh guestFn_op_create)e YcN u2 /\qbb e ev rec u2 /\
evaluate(YcN,u2)=(Some(panSem.Return(ValWord(n2w 1))),last2) /\Yl t=Yl last2).
Proof.
intros Cs Root M Fe Gap Writers Fresh WG Sx Bf Ba Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YgP _ _ _ _ Yau3 _ _ _ _ _(reached_root _ e)Run)as(u & last & Path & Site & _ & Bind).
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(YekB start e pre e ev rec None Cs Root M Fe Gap Writers Fresh Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(dcall_ret _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z0 & v & w' & En & Body & Sh1 & Sh2 & TailRun & SFw).
pose proof(Ydo8 u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(YoF e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Ydxr en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2 & last2 & At2 & Iu2 & Rest & SF2)].
- left.
set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in *.
assert(Ip:qbb e ev rec post)by exact(YgC e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp & Pp).
pose proof(YLp post w' e ev rec QCD.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun Logic.I)as Bw.
pose proof(Yr8 QCD.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun Logic.I)as Pw.
exact(YgC e w' t ev rec SFt(conj Bw(proj2 Pw))).
- right.
pose proof(YbHq u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))
by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(QCD.started_skip _ _ ret Hs TailRun)as Lw.
exists u2,last2;split;[exact(Yn _ _ _ _ _ _ SiteG At2)|split;[exact Iu2|split;[exact Rest|rewrite SFt,Lw;exact SF2]]].
Qed.

 
Theorem YidA {F}(start e t:state 64 F)ev rec ex:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)e ->mapped e ->
YG ev ->w2n rec+104<=w2n ev ->
(forall site f args,(Ydv YhZ f ||bool_decide(f=strlit "get_account"))=true ->f<>strlit "extend_memory" ->YJ site f args ->
YcC(before_mark YiY(Yh guestFn_op_create))e(rjbL e ev rec)site f args) ->
(forall site f args,YbWU f=true ->YJ site f args ->
YcC(before_mark YiY(Yh guestFn_op_create))e(rjbL e ev rec)site f args) ->
(forall en,reached(Yh guestFn_op_create)e Yby en ->Ybr6 e ev rec en) ->
Yaw e ev rec ->Yab e ev ->Y7 e ->
(forall u2 last2 exn,reached(Yh guestFn_op_create)e YcN u2 ->qbb e ev rec u2 ->
evaluate(YcN,u2)=(Some(Exception(strlit "EvmErr")exn),last2) ->qbb e ev rec last2) ->
evaluate(Yh guestFn_op_create,e)=(Some(Exception(strlit "EvmErr")ex),t) ->
qbb e ev rec t.
Proof.
intros Cs Root M Fe Gap Writers Fresh WG Sx Bf Ba CX Run.
assert(Ie:rjbL e ev rec e)by(split;[exact(conj Sx(fun a _=>eq_refl))|exact(conj Bf Ba)]).
destruct(YCt _ _ _ Yau3 _ _ _ _ _ _(reached_root _ e)Run)as[Early|(u & last & Path & Site & Bind)].
{ destruct(YekB start e t e ev rec _ Cs Root M Fe Gap Writers Fresh Ie Early eq_refl)as(Bt & Pt & _);exact(conj Bt Pt). }
destruct(Yjy _ _ _ _ _ Path _ _ Bind)as(z & Back & Exit);rewrite Run in Back;injection Back as <-.
destruct(YfW _ _ _ _ _ Path)as(pre & Exec & Data).
pose proof(YekB start e pre e ev rec None Cs Root M Fe Gap Writers Fresh Ie Exec Logic.I)as Ipre.
pose proof(rjbL_data e pre u ev rec(eq_sym Data)Ipre)as Iu.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
destruct(Ya3w _ _ _ _ _ _ _ _ _ Bind)as(b & ls & rt & z0 & En & Cases).
pose proof(Ydo8 u b ls rt(proj1 Mu)En)as ->.
set(en:=set_locals ls(dec_clock u))in *.
pose proof(reached_child _ _ _ _ _ _ Site(bound_run _ _ _ _ _ u _ _ _ En))as SiteG.
pose proof(path_mapped _ _ _ _ M SiteG)as Men.
assert(Ien:qbb e ev rec en)by exact(YoF e u en ev rec eq_refl(conj(proj1 Iu)(proj1(proj2 Iu)))).
destruct Cases as[(Body & SFw)|(v & w' & Body & Sh1 & Sh2 & TailRun & SFw)].
- assert(SFt:Yl t=Yl z0)by(rewrite Exit;exact SFw).
destruct(Yf22 en z0 e ev rec ex Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2 & last2 & At2 & Iu2 & Rest & SF2)].
+ exact(YgC e z0 t ev rec SFt Iz).
+ assert(SF3:Yl t=Yl last2)by(rewrite SFt;exact SF2).
exact(YgC e last2 t ev rec SF3(CX u2 last2 ex(Yn _ _ _ _ _ _ SiteG At2)Iu2 Rest)).
- assert(SFt:Yl t=Yl w')by(rewrite Exit;exact SFw).
destruct(Ydxr en z0 e ev rec v Men Fe Gap(WG en SiteG)Ien Body)as[Iz|(u2 & last2 & At2 & Iu2 & Rest & SF2)].
+ set(post:=set_var(strlit "started")v(set_locals(locals u)z0))in *.
assert(Ip:qbb e ev rec post)by exact(YgC e z0 post ev rec(frame_set_var z0 _ v _)Iz).
assert(Mp:mapped post)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Site(continuation_run _ _ _ _ _ u _ _ _ _ _ En Body Sh1 Sh2))).
destruct Ip as(Bp & Pp).
pose proof(YLp post w' e ev rec QCD.after_started 1 _ started_tail_checked Mp Fe Gap Bp TailRun eq_refl)as Bw.
pose proof(Yr8 QCD.after_started post w' ev rec 1 _ started_tail_checked Mp Fe(conj(proj1(proj1 Bp))Pp)TailRun eq_refl)as Pw.
exact(YgC e w' t ev rec SFt(conj Bw(proj2 Pw))).
+ pose proof(YbHq u2 last2 v Rest)as ->.
assert(Hs:Ya(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)z0))(strlit "started")(n2w 1))
by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y0r _ _ _ Hs TailRun)as(v' & Bad);discriminate Bad.
Qed.
End Qsb.

Module QaiY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN QaY Qadf.
Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QjA Qf7 QnQ QbS Qaq QhU Qxo.
Import QK1 Qcc Qbh QqM QCq.
Import QBm QDE Qjz.
Import QFV QdS Qb8 Qcf QdX Qpf.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QcP QbU.
Import QfF.
Import Qak QY.
Import QgR QeL Qam Qao Qbg Qa6 Qhw QeT Qaf.
Import QeO QbF QaK Qkt QaH Qay.
Import QjP Qh9.
Import QmC.
Import QdN QO3 QQX.
Import Qeg.
Import QT2 QUi.
Import QUr QAj.
Import Qjp QjL Qq7 Qbh Qeq.

Import Qni QdO Qjg.
Import Qd6 QyW QVD QcW Qkw.
Import QUN QGC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import QoL.
Import Qi6 Qma.
Import Qahd QQY QzD.
Import QQ4 QK1 Qjz QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad QBm QDE QdS QdX Qgb QjE QoK QaV.
Import QeN QiY QaE.
Import QhH Qel.
Import Q06 QjA.

Import Qbo.




Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qvk Qpf.
Import Qp2 QbA.

Import Qa0 QgZ QXb QZL QZY.
Import Qah Qcf Qaaw QFU Qav6 QE6 Qx9 Qdi Qca.
Import QsS QSr QeX QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt Qk5 QCq.

Import Qab4 ProtectedGlobal Q1w Q8s QZq QxX Q19 Qac6.
Import QiZ Qet Qaw QOF QeJ Qt3 QMF QnQ Qf7.
Import QakF Qahi Qa2 QbV QBl QBF Qom Qae QbL Qat Qiu Qd9 Qbe Qbv QQ QabM Qaje Q95 Qxl Qav QgM QlG Qa3 Qbr Qag QHj Qjf Qgw Qia QpG Qfq Qxp QjM QBq Qkp.
Import QhS QZ QbQ Qer Qab Qaa QB3 Qon QRW QsG Qb8.
Import SourceSemantics.
Import Qaco QiU Qac QsS.
Import Qamt Qaot Qafx QWz.

Import QagM QFK Qae0 Qa2 QeL Qaim Qqk QZq QHj.

Import QaB.
Import QxX QbQ Qxl QjR QkZ Qnv Qh1 Qkb Qbe Qxp QjM QbV Qer Qbv QhF Qom QhS Qa3.
Import Q4k QCD QoB.
Import Qajf QacI.

Import QT QN Qpu Qgb Qak Qa0.
Import QU QY Qhz QcZ Qap Qvf QzR.
Import Qmj Qid QaJ QaY QaP.
Import Qn9 Qqs Ql4 QaX Qav Qfb Qv6.
Import Qj3 Qri QaM Qbu Qci Qag Qcv QAe Qkw Qa8 Qbl Qat QeK QcQ Qe7 QkI Qam.
Import Qsy.
Import QtN QAX QBi Qab QbA QcK Qgn QZ QgB QiX QbF QnL QJ.
Import QAx Qqi.
Import MessageFields Qm4 Ql3 QdO QMG QlO QaE.
Import Qaou Qeg QRJ Qjn QtS QeV QanE QjN Qbg.
Import QoH QBE Qet.
Import Qk5 QajH Q06 QDE QdX QdS.
Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qvk QbK QaF Qce Qm3 Qcf QAB Qb1 Qbq.
Import Qpf QFU Qca Qa7.
Import QLO QAj Qp2.
Import QsG Qkc Qeq QHv QJR.
Import Qk7 Qc6 Qaf Qau Qa5 Qcy Qbj.
Import QFV QNL.
Import QMD QyP Qsg Qj6 Qpp QHr Qr9.
Import QMF QajV Qahf QBL QeO QfF QhH Qel QaK Qay.
Import Qbc QK1 QaS Qad Qb8.
Import QR8 Qa1 Qdi Qjf Qfq QyZ QcW.
Import Qkv QnQ Qf7 Qt3 Qjz QjA Qaq QOF QbS QeJ.
Import Q96 QDb Qku Qgw Qaw Qcc Qbh Qia QpG QbE QcL Qai QG Qaa Qaj QQ QaH.
Import Qxg QeX Qsl.
Import SourceSemantics Parameters.
Import QsY QCu QBP QAR Qb1.
Import Qbf QtZ QAM QBJ QdN QgW QBD Qar Qa4 Qe0 Qcd.
Import QakS QafM.
Import Qzh Qeg.
Import Qgf QalE QdO.
Import QacI Qamu QiP.
Import Q9s QxG Qko Q07 Qj7.
Import Qakj QkG Qab.
Import Qsl QzG Qj3 Qkw.


Import Qatx QaaR.
Import QBO QdE.
Import Qay QaH.
Import Qcy.
Import Q2N Qdi Qpb Qcj QIK QTV.
Import QXP QKc.
Import Qzr Qia Qjf.
Import QhE Qyh QRg.
Import Qgw.
Import QL4 QI4 Qor.
Import Qadj QZS QuN QaR QmP QGu.
Import Q1l QQB.
Import Qahp QQQ Qaz.
Import QoI QSC QBw QcL.
Import QoT QEB QCr.
Import QjM QjI.
Import Qon.
Import QR0.
Import Qru.
Import Qatw Qrs QTW.
Import Qac6 Q19 Q1w Q8s Qa3.
Import QO9.
Import QoB QRm.
Import Qaky.
Import Qjz QqM QBm QCq QDE Qad Q61 QnQ Qov Qr1 QR8.

Import QDb QcY Qji QzD.
Import QMG Qmh QWo.
Import QhH.
Import QLP Qn1 QmT QlF QjC Qax Qj5 QLN Qcl Qdc QdW.
Import QaoB.
Import Qaos.

Import QmS QpG.
Import QLr QbA QuE Qmc Qdd Qpf.
Import QyZ QoL QiX QgB Qj4 Qq7 Qcf QaL Qa7 QAB Qi6 QcK.

Import QeG QBe QiU Qwn Qdr Qks QaX QZ.

Import QPe.
Import Quv.

Import Qri Ql4 Qa0 MessageFields.

Import QbZ QaN QxF QdX Qp2.
Import Qf7 Qku Qakk QOF Qb8 QaE.

Import QK1 Qxo QTi QwF Qyr QTg QOA Qds QaI QaS Qae.
Import QbS.
Import QajJ Q96 QamK QTj QeX QaoC.
Import Qqp QKo QkT QlO.
Import QkZ Qbv QeJ QbQ Qaw.

Import Qxg.
Import Qxl QjR QaM.
Import Qn9 Qav QeV.
Import Qd9 Qafr Q3M Qaoy.


Import QRJ Qj6 Qpp QtS Qaab Qbe QG2 Qln Qci QjN.
Import Qxq Qbu.
Import QagX Q4k QQu QcE QaB Qbl Qbg.

Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QY.
Import QdQ QxT Qam.
Import QvP Qgg QbK.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qac QaC.

Import QaV.
Import Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak.
Import QKb Qhz.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU ProtectedGlobal Q1C QBN QafL Q4S QBM Qag Qcc QBa.

Import QFp Q3J.
Import Qaof QTs QLv.
Import Qavc QWA QahJ QUu.
Import QabB Q7p Qke.
Import QxX Qfq Qt3 Qp1.
Local Opaque Yi guestAst evaluate dispatcher.

Import QFC Qjf Qet QbQ Qia QpG.
Open Scope N_scope.

 
Lemma YBb {F}(origin s t:state 64 F)ev rec:
YG ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
Ydo origin s ev rec ->Yab s ev ->Ydo origin t ev rec /\Yab t ev.
Proof.
intros Fr Gap Gk Mem(Sx & Ob)Buf.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[split|].
- exact(YIs s t ev rec Fr Gap Gk Mem Sx).
- intros a A;rewrite Mem;[exact(Ob a A)|].
destruct A as([(off & L & ->)|Hi] & _);[rewrite Yq by(pose proof(w2n_lt ev);change(dimword 64)with 18446744073709551616;lia);lia|lia].
- apply(Yio s t ev);[apply Gk;cbn;tauto| |exact Buf].
intros i I;unfold Ymm in I;unfold Yj;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QaiY.

Module QsK.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import alignment.

Import QcW.
Import Q1E Q2y QiL Qbd.
Import Qad QabU Qae Qfi QkN Q2o QfZ Qbc QaF QaJ Qak QU Qav Qap Qdl Qik QaI Qaq QY Qxo Qa7 QZ QmG QaX QaC QN QT QAb QlZ QQ Q9A QgP Qea.
Import Parameters SourceSemantics.
Import Qme Qk9 Qacg QlN Qds QaY Qadf.

Import Qabf QLC QabF Qaar QOA Q00 Q1v Qabh QsR QuM Qacj Qvx Qbd QJ1 Qds QQ Qd0 QabS Q8E QKv QGK QvE QMh Qac Qac5 QOt QmM QsO Qack.
Import QXo QTg Qlm QaS Q2n QcD Qxo Q2o QwH QjT QLZ Qab QIe QwF QJm.
Import SourceAllocation.
Import Qyr Q9C.
Import QTi Q9D.
Import Q3h QXo Q6O.
Import QjA Qf7 QnQ QbS Qaq QhU Qxo.
Import QK1 Qcc Qbh QqM QCq.
Import QBm QDE Qjz.
Import QFV QdS Qb8 Qcf QdX Qpf.
Import QT QN QU QbV Qa2 Qbw Qbp QdE Qit QaL Qap QZ QY QaE Qiy Qek QaQ QaK Qa1 QJ Qac.
Import Parameters.
Import QjF QcP Qbo Qah QbU.
Import QfF.
Import Qak QY.
Import QgR QeL Qam Qao Qbg Qa6 Qhw QeT Qaf.
Import QeO QbF QaK Qkt QaH Qay.
Import QjP Qh9.
Import QmC QlM.
Import QdN QO3 QQX.
Import Qeg.
Import QT2 QUi.
Import QUr QAj.
Import Qjp QjL Qq7 Qbh Qeq.

Import Qni QdO Qjg.
Import Qd6 QyW QVD QcW Qkw.
Import QUN QGC Qpu QN4 QHe QaF QaJ Qbq QcZ.
Import Qvk QoL.
Import Qi6 Qma.
Import Qahd QQY Qp2 QzD.
Import QQ4 QK1 Qjz QbS QqM Qaq Qjt QAC Q8F QGr QaS Qad QBm QDE QdS Qcf QdX Qpf Qgb QjE QoK QaV.
Import QeN QiY QaE.
Import QhH Qel.
Import Q06 QjA.
Import QsS QSr QeX QaR.
Import Qbb QaT QaA Qa9 QaG QdL Qbf.
Import QQt Qk5 QCq.

Import Qab4 ProtectedGlobal Q1w Q8s QZq QxX Q19 Qac6.
Import QiZ Qet Qaw QOF QeJ Qt3 QMF QnQ Qf7.
Import QakF Qahi Qa2 QbV QBl QBF Qom Qae QbL Qat Qiu Qd9 Qbe Qbv QQ QabM Qaje Q95 Qxl Qav QgM QlG Qa3 Qbr Qag QHj Qjf Qgw Qia QpG Qfq Qxp QjM QBq Qkp.
Import QhS QZ QbQ Qer Qab Qaa QB3 Qon QRW QsG Qb8.
Import SourceSemantics.
Import Qaco QaK QiU Qsl QeO QhH QR8 Qgw Qel Qac QsS QeX QaH.
Import Qamt Qaot Qafx QWz Qj3 Qv6.
Import QbA Qp2.
Import QagM QaF QFK Qae0 Qa2 Qbq QcK QeL QoH Qaim Qqk Qqs QZq QHj.
Import Qbg Qjf.
Import QaB.
Import QxX Qet Qaw QbQ Qxl QjR QkZ Qnv Qh1 Qkb Qbe QeV Qj6 Qxp QjM QbV Qer Qbv QaJ Qbc QhF Qom QhS Qa3.
Import Q4k QCD QaM QoB.

Import Qajf.

Import Qpu Qgb.
Import Qvf QzR.
Import Qmj Qid.
Import Qqs Qfb Qv6.
Import Qbu Qcv QAe Qa8 Qat QeK QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QnL.
Import QAx Qqi.

Import Qaou Qjn QanE.
Import QBE.
Import QHj.
Import QaTK.
Import Qxq Qxl QaM.
Import QeV.
Import Qd9 Qafr Q3M Qaoy.

Import QHg QHm QGN QJx Qpl QIS QlM.
Import QHe QiG QhI QGC QaJ.
Import Qafd.
Import Qm4 Ql3.
Import QWz QFK Qae0 QiN.
Import QsY QCu QBP QAR.
Import Qbf QtZ QAM QBJ QdN QgW Qcj QBD Qar Qa4 Qe0 Qcd.
Import QakS QafM.
Import Qzh Qeg.
Import Qgf QalE QdO.
Import QacI Qamu QiP.
Import QO9.
Import QoB QRm.
Import Qaky.
Import QBm QCq Qov.

Import QzF.
Import QE6 QmC.
Import Qx9 Qqe Qv8.
Import Qm3 Qb1.

Import QLO QAj.
Import QHv QJR.
Import Qk7 QcL Qai Qc6 QbE Qau Qa5 Qaj Qcy.
Import QcY Qji QzD.
Import QMG QWo.

Import QLP Qn1 QmT QlF QjC Qax Qj5 QLN Qcl Qdc.
Import QaoB.
Import Qaos.

Import QmS.
Import QLr QuE Qmc Qdd.
Import QoL QiX QgB Qj4 Qq7 QaL Qa7 QAB Qi6 QcK.

Import QeG QBe QiU Qwn Qdr Qks QaX QZ.

Import QPe.
Import Qav Quv.

Import Qri Ql4 Qa0 MessageFields.

Import QbZ QaN QxF.
Import Q9s QxG Qko Qmh QqM Q07 Qj7.
Import Qakj QkG QdW Qab Q61 Qr1.
Import Qsl QzG Qj3 Qkw.
Import Qakk QaE.

Import Qxo QTi QwF Qyr QTg QOA Qds QaI Qae.
Import Qk5 QajH Q06 QDE QdX QdS.
Import QFV QNL.
Import QMD QyP Qsg QHr Qr9.
Import QMF QajV Qahf QBL QeO QfF QhH Qel Qay QaH.
Import Qaaw QFU Qvk Qpf.
Import QsG Qp2 QbA.
Import QpG.
Import Qbc QK1 QaS Qad Qb8.
Import QR8 QDb Qku Qgw Qdi Qjf Qfq Qia QyZ.
Import Qkv QnQ Qf7 Qt3 Qjz QjA Qaq QOF.
Import QbS.
Import QajJ Q96 QamK QTj QeX QaoC.
Import Qqp QKo QkT QlO.
Import QjR QkZ Qbv QeJ Qaw.

Import Qxg.

Import QRJ Qj6 Qpp QtS Qaab Qbe QG2 Qln Qci QjN.
Import QBF Qafx QpV QagM Qn9 QoH QaY.

Import QN QT QJ Qaf QU.
Import Qs8.
Import QaP.
Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD QG.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa QY.
Import QdQ QxT Qam.
Import QvP Qgg.
Import QQ QEy QML QbF.
Import Qcz.
Import Qow QcW.
Import QCC Qky.
Import QQ2 Qjq.
Import Qeh Qbi Qaa Qbj Qq1.
Import Qep.
Import Qca QM0 Qox QiT Qh8 Qac QaC.

Import QaV.
Import Qah Qbw QpY QbU Qkc.
Import Q7B Qok Qa1 Qbp QaK.
Import QahA QCW.

Import Qbr.
Import QCx.
Import QalZ.
Import Qal0.
Import Qamh QTS.
Import Qgx QamN.
Import Qbh QiV.
Import QgS QbV QoZ QcZ QjL Qeq Qbq Qap QaF Qak.
Import QKb Qhz.
Import Q21 QyE QuS Qm5 QB2.
Import QJ8.
Import Qqk.
Import QTm Qce Qs9.
Import Qa2 QOU ProtectedGlobal Q1C QBN QafL Q4S QBM Qag Qcc QBa.


Import QagX Qp1 Q4k QFp QQu QcE QaB QbK Qbl Qbg.
Import Qj9 QTs QLv Q3J.
Import Qet QbQ Qcf.
Import Base.
Import Qv6 Qar1 QPh QajO QahO Qbu QaM Qay QaH QdG Qdn Qb6 QqD QPo.
Import QkZ Qa8 Qbl.

Import QFp QTs QLv QUu QBF.
Import QafY.

Import QatO Qj9 QoH Qke QAZ QahJ QWA QQu.
Import QN QT QJ QG QQ QdV QbI QaO Qco QeQ Qad Qae Qac QaI QU QZ QY.
Import Qda QfJ Qf4 Qhg QiA Qzl Qdk.
Import Qds QfT QcT QaF QpO Qpn Qc9 Qfu.
Import Qbs QaB Qfw Qat Qtc QkX.
Import QlY Qe2 QbT Qah Qtl.
Import Qf0 QaZ Qir Qcp Qx0 Qdy QaT.
Import Qev Qaq QfL.
Import Qbd Qam QWI QKr Qbe Qag Qaf Qab Qdl Qui QcQ QbD Qgh.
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
Import Qjc QbW Qmy Ql2 QPs QxW QeE Qa9.
Import Qg6 Qbb.
Import QKh.
Import Qawl.
Import Qas.
Import words alignment.
Import panSem.
Import QaA Qbb Qcq Qbn Qbf QaG Qaq Qar QaO Qad Qbm QaT Qae.
Import SourceSemantics Parameters.
Import QcA Qdw QawK QfE QKX QdY QfS Qjx QfN QfW.

Import QPq Qcp Qjk Qcs Qdc QiO Qmv QhV.
Import QVq.
Import Qcq.
Import Qbn.
Import QaW.
Import QfV.
Import Qai Qfh QgL Qgu.
Import QN QT QJ Qaf QaM Qd8 Qct QeM QeZ QcG Qde QbJ Qbt Qdv QaS Qdg QcI ProtectedGlobal Qby Qcg Qax.
Import Qba Qfz QbG Qfj Qa0 QQ.
Import Qaa Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qaj QcS Qef Qbb QbI QdR QaO QaI Qda QG QcT.
Import QdD Qev Qco.
Import Qd4.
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
Import Qe3 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import QFq Qb5 Qbm.
Import QCt QbC Qa9 QbX.
Import QaA.
Import QcP.
Import Qaq QaG Qe0 Qk2.
Import Qbo.
Import Ast HostMemory.
Import Qauo Qau Qan Qaj Qvz QbN Qe4 Qgh Qaa QdY QoD QG Qam.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.
Import Qag.
Import QFh QjR Qgx.
Import QzG QoB QkZ QaM Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import QBo QOY QPP QeE QcD QbC Qb1 QaE.
Import QarE QbW QR4 Qe0.
Import Qoi Qar2.
Import Qjc QFy QxW Qapa QrC Qaka Qfu.
Import Qsz.


Import Qat.

Import QaB QU QQ Qn5 Qab QJ Qac.
Import QlY.
Import Qfp Qhy QbT.
Import Qb5 Qbn Qfv QdV.
Import QbX QfS Qcq.
Import Qii.
Import Qgr Qbm.

Import Qas8.
Import Qavs QbA.

Import Qmy.
Import QM5.
Import Qjx QfE Qao Qcu QcA Qdw Qcm QfN QfW Qcs Qcp Qjk.
Import QgJ.
Import QDX Qrx Qip.
Import QUR QLe QzA Qa6 Qwx QBs Qb4 Qxw Qf8.
Import Qbs.
Import QPB QEH Q3A Q1N QfU.
Import QVo QiN Qap QgW Qcj Q4a Q4J QtZ QVu Q2z Q4b QsA.
Import Qaz QW9 Qwh QrT.
Import QKg.

Import QNr.
Import Q5d QeR Q4c Q5n.
Import Q5t Q5N QUA.
Import Qhk QacX Qach Ql2.
Import QAu.
Import QN QT QaR Qk2 QOC Qov Qa9 QaA QaT Qbb QlZ QZ QaI QY QaG Qar Qa4 QaO Qaq Qad Qae Qh6 Qim.
Import QaqM Qar4 Qapo QarG Qcd.
Import QN1 Qarm QKh QYO Q8H Qaf3 Qau8 QmP QavN Qawb.
Import QPs Qg6 QRr Qsk QTw QfY.
Import Qbf Qbo QOm Q0P QOR.
Import extra.
Import Qag Qcv QaP QaL QbL QaF QZ QgV Qfw QdF Qc7 QaJ.
Import Qbl QcG QkH QbJ Qg0 Qai QbG.
Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qda Qf4 QiE.
Import QhT QfJ Qfu.
Import QlS.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2 QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import Qak QdR QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import QB4 Qbu Qci QBC Qe7 QbY Qaw QbP.
Import QBu Qc8 Qef Qba Qan Qab Qdb.
Import Qdo Qats Qdq.
Import QavJ QpX QpR Qpo.
Import QvF.
Import Qwb QiO Qcs Qawi QhV.


Import QPq QKX.
Import Qawm QavO QTy Qv3 Q0P QOR Qsk QOm Qbf Qbo QRr QTw.

Import QLe QEH QfN QfW QabI QiN QfU Qaq.
Import QKO QaG Qg6 Qwh QrT QfY.
Import QKh QeR QarH QatV.
Import Qarb Qaqv Qaia Ql2.
Import QV8.
Import QN QT Qae Qad Qbd Qzq Qse Qfk Qam.
Import Qvc QCd Qc2 QbN QaB QaS.
Import Qah QGp Q3m Q16 QeY QdK.
Import Qth.
Import Qaf QG Qau QQ QaxN Qbv.
Import QJ QaM QaC Qat Qac QU.
Import Qatj Qawq QL2 Qgh QoD QMX QbZ.
Import option.

Import Qa2 ProtectedGlobal QdH QaQ Qag QaH.
Import Qww QaxP QNg.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QdQ Qhj Ql6.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qbi Qjv Ql9.


Import QfE Qf9 Qrv Qbt.
Import QbU.
Import QcA.
Import Qcu Qpw Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qad QvB QMi QiE QfC QzE Qq3.
Import Qpq Qan Qjr QcS.
Import QFQ QaS QbY Qlb QcI.
Import Qf1 Qef.
Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import QQt QMF QZq.
Import QsS QCq Qbo.
Import Qae QbL Qiu QBF.
Import Qd9.
Import QRW QhS Qxp Qkp.

Import Qa0 QXb QZL QZY.
Import Qah Qaaw QFU Qav6 QE6 Qx9.
Import QbE Qai QG.
Import QeX Qsl.
Import QagX Q4k QajJ QTj QbZ QaN Qxg.
Import Qox QiT.
Import Qatx QFp QQu QaaR.
Import Qam QTS Qwn Qbp Qgx QBO Qaa QdE.
Import QjR QkZ QbV QxF Qcc QaK Qay QaH.
Import Qcy.
Import Q2N QiV QcW Qdi Qpb Qcj QIK QTV.
Import Qku QXP QKc QnQ.
Import Qzr QDb QeJ.
Import Qyh QRg.
Import QyZ Q96 Qakk.
Import Qor Qbj.
Import Qadj QZS QaR QmP.
Import Q1l QQB.
Import Qahp QQQ Qaz.
Import QSC QBw QcL.
Import QoT QCr.
Import QjM QjI.
Import Qon.
Import QR0.
Import Qru.
Import Qatw Qrs QTW.
Import Qac6 Q19 Q1w Q8s Qa3 Qac.
Import Qxq Qbu.
Import Qaof QTs QLv.
Import Qavc QWA QahJ QUu.
Import QabB Q7p Qke.
Import QxX Qfq Qt3 Qp1.
Import QhJ QTI Qcm QFC.

Import QuB QahS.
Import Qvn Q4t Qau Qaj Qdq QiM QpA.
Import QaiV Qbe QOh QaY Ql4 Qrq Qail QahU.
Import QJR Qer QeL QaiD.
Import Q2A.
Import QGu QiU.
Import QuN QahV Que QCW.
Import Qbv.
Import QI4 Q6P.
Import QAC Qgb Qbw ProtectedGlobal.
Import QahI QUt QiY Qj6.
Import Qak QgZ Qad2 QwK Qa1 Qca Qek Qdr.
Import QPL Qat QB3 QPC Qrd.
Import QaC.
Import Qwe.
Import QabE QEi QeN.
Import Qagw Qaf2 QMz Q7J QHj Qd1.
Import QL4 QaiE Qaet Qaf5 QaiW Qajr Qk5 QhE QsG QBl Qni QLs Qsg QzF.
Import QoI QBq QajI QEB Qxl.
Import QN QT QU Qdt Q35 QZ QY Qap QQ QJw QmJ QbQ QdX QbA QgS Qaw Qcf QbF QaX Qa7 QhY QaF QaE.
Import Qjf Qgw Qia QpG Qp2 Qb8 Qpf Qeq.
Import Qet Qbc Qbh.
Import QaiN QZ1 Q2B Q3q QJ Qaf Qab QcK QaJ Qbq Qhz QcZ.
Import QOG Qaki.
Import Qaeg Qom QO6.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qkq Qkx Qi1 Qq1 QYD Q5s Q6p Qq4 Q30 Q22 QnM QqN Q2W Qqt.
Import Q7l QkF QtE QeP Qb2.
Import Qab1.

Import Q6W.
Import QG QY Qfc QdE Qre Qcl QaQ Qaf Qaa QiH Qbj Qcy Qay QaH Qa5 Qb1 Qm3 QEw Qac QaB Qav Qam.
Import QmC QaK Qer Qab Qox Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QGO Qoq QGs Qqe Qup Qr9 Qcf.
Import Qkl.
Import Qch QaU QcR QbG QbE.
Import QsD.
Import Qax QaZ Qdy QOI Qcz Qeh QrO QbH.
Import Qjy QO5 QgW QyG.
Import Qep Qdu Qca.
Import Qld QC3 Qei Qfo QdF QoX Qah Qce.
Import Qsd QAU Qjq Qbl Qbg.
Import QmV QdC QcB Qqj Qai.


Import Qaam.
Import QQB Qab2 Qaj Qau QcM.
Import Qacm Qnz.
Import QacG QacH.
Import Qad5 QadA QadQ QhS QNx Qacn Qaw Qkw.
Import Qaee QjI.
Import Qaes Qaef Qom QaV Qbv Qao.
Import QZS Q8K Qakh.
Import Qbe QlM Qjg Qh9 QjP QdX Qa2 Qi6 ProtectedGlobal QbF.
Import QT QN QJ Qap QZ QU Qeg QhF Qpl QbQ QdN QaE QQ.
Import QiU Q5c Qab3 QafP Q7I Qxl QBE QoH Qet.
Import QamZ Qla Qhw QeT QaoY QapG QgM QaY Que Qak Qbq QcZ QcK Qhz QTS QgZ Qrd QB3 QHr QCW QZ1 Q2B QLI QbA Qga.
Import Qd9 Qa3 Qjb.
Import QoT QnG Qdl Qapr QaoZ QPx.
Import Qxp QRW QBq Qkp QhY QaiU.
Import QuN QGu QL4 Qt3 QMF QnQ Qf7 QK1 QDE QjA Qjz QeX QeJ Qfq QbS.
Import Qbm QaG QaA Qbf Qf8 Qaz Qbc QjW.
Import QpP.
Import QaiT Qaq Qcq QaR QoI Q1l.
Import QjM.
Import list.
Import Qasy Qpl QauY QauZ Qau0 QR0.
Import QhH Qel QTx Qb8 Qbv.
Import Qzr QcO QeX QaR QeJ QbS Qfq.
Import QBm Qjz QqM QDE.
Import Qt3 QMF QnQ Qf7 QK1.
Import QkY QpN QG0 QD7 QaY Qa0 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut Qb3 QqD QpK Qdn Qay QaH Qb6.
Import QaX Qfb.

Import QiG.
Import QoZ.

Import Qhz.
Import QhP Qaw QhD QhI QaP Qf2.

Import QcW QXi Qkw QO4 QEU.
Import QgB.
Import QaC.
Import Q0x Qmc QSA.

Import Q2M QaS.
Import QT QN QU QY QZI Qat QRS QOX Q2k QaF QaJ Qmo Qak QQ Qa7 Qap QZ.
Import QNq Q3c Q1i QbF QbP Qb1 QXC QXk Qdd ProtectedGlobal Qa2 Qac.
Import QIe QJm QwF.
Import QXZ Qyr.
Import ffi.
Import QBa QvX.
Import QwK.
Import QH6 Qun Qek QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import QHd QGL QgS.
Import Qjp.
Import Qcc QHG.
Import QJ5 QAA.
Import Qq1.



Import QrV QcR QDt Qok.

Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s.
Import QXZ Q3i QZf.
Import Q3C Q1j QKd QfB.
Import QaiR QXO QxN.
Import QbP Qhp.
Import Qavb Q3h Qxo QlZ.

Import Qqq QIY.
Import QM6.
Import Qaf4 QaiS.

Import Q1k.
Import Qge Qie.


Import QmF QdL.
Import Qatv QQd Qyr QTi.
Import Qow.
Import QCq QBm.

Import QmP Qov.


Import Qmh Qr1.
Import Qaer QfF QwQ QlK.
Import QsS Qbo.
Import Qarc QatN.
Import Q6O.
Import QME.
Import QuL Qfi Qb6 QmE.
Import QgV QfZ QmG Qik Qbc.
Import Qk9 Qgk Qme Qds QkN.

Import QlN QsR.
Import Qea.
Import QuM.
Import QnO QwW.
Import Qc9.
Import QMs.
Import QHY QsO Qdl.

Import QwX QanN QkX.
Import Qd0 Q1v QOA.
Import Q2n Q00 QaoI QaL.
Import QTN QwF.
Import QPv QOV QPI Qtc QPJ QxJ QJ0.
Import Qf4 Qr4 QNv.
Import QgP QPp Qvx.
Import QP0 QPK.
Import QQz QkQ QHy QQo.
Import QNQ QHa QIC Qki QQW QQF QQp Qra QQb QwH QAb QFL Qja.
Import QTo QTp QAu QQ7.
Import QTG QeQ.
Import QT1 QTT.
Import Qfu.
Import Qoi QUQ QTH QUH Qli.
Import QabY QfJ QVn.
Import QYV.
Import Qafc.
Import Qaft QaeI.
Import QhU QdK.
Import QabB Q7p.
Import Qauj QauR Qauk QRT QasH.
Import Q2A QauE.
Import QsG Qgw QV7.
Import QaxX QawN Q4t QpA QavI Qj6.

Import Qadj Qaw3.
Import QZS QhE Qk5 Q6P Qel QTx QCW.
Import QuN Qnz QbS QGu.
Import QsU Qvn QiM Qdj Qih.
Import QLs QBl QUY QeL Qer Qd6 Qni QawM Qi6 Qom.
Import Qash.
Import QL4 QMF QnQ QK1 QDE QjA.
Import QSr Qh5 QX0 Qayp.
Import Qata.
Import QPf.


Import Qmn.
Import QND.
Import Q2J Qvm QatK QawI Q6n QdC QcB.
Import QatU Qft.
Import QiZ QLw QSA Qj7 Qko QaxR Qeq.
Import QVl QU4 Qj5.

Import QjD QoE Qce Qcl Qeh.
Import Qp2 QKR.
Import QM3 QlO QMG Qpf QcL Qu9 Qdd Qc6 QhJ QhG QhL QdX QQ8.
Import Qm3 QhH QaV Qs9 QKw.
Import QmS Qv5 Qd1 Qbr.
Import QkD Qn1 QLP QaxY Q61 Qf7 QqM Q9s QOF Qjz QAf Qmc Qeo QaoX.
Import QkG QdW QR8.
Import Qt3 QeJ Qb8 QcY.
Import Qji Qk7 QDb.
Import QTj QeX Qxg.
Import QYX.
Import QEH QM5 QaW QfV Qfh QgL Qgu.
Import Qd8 Qct QeM QeZ QcG Qde QbJ Qbt.
Import Qdv QaS Qdg QcI Qby Qcg Qba Qbk Qfz.
Import QbB Qfj Qam Qa0 Qag QbH.
Import QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8.
Import QbO Qab QcS Qef QdR Qda.
Import Qbi QcT QdD Qev Qco Qd4 Qdo Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy.
Import Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6.
Import Qgc QeF Qfr Qg2 Qg4 QaN QgX Qg5 Qcm Qhc Qha.
Import Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz.
Import Qgq Qgs Qci Qd5 Qhh Qb0 Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qck Qhi.
Import Qdm Qdh Qej Qfd Qe3 Qb4 QeB Qeb.
Import Qfy Qbx QcV Qdk Qa4 Qfp Qhy QbT Qb5.
Import Qbn Qfv QdV QbX QfS Qcq Qii Qjx QfE Qcu QcA.
Import QfN QfW Qcs Qcp Qjk QgJ QDX Qrx Qip QUR QLe.
Import QzA Qa6 QKg Qwx QBs Qxw Qf8 QcP QPB Q3A.
Import Q1N QfU QVo QiN Q4a Q4J QtZ QVu Q2z.
Import Q4b QsA QW9 QUA Qwh.
Import QTw QRr Q5d Q4c Q5n Q5t Q5N.
Import Qpu Qgb Qhz QcZ Qbh Qvf QzR Qmj.
Import Qid QaY Qn9 Qqs Ql4.
Import Qv6 Qj3 QnL Qri Qcv QAe Qkw Qbl QeK QcQ Qe7 QkI.
Import Qsy QtN QAX QBi QcK Qgn QgB QiX QbF QbK.
Import QAx Qqi QsY QCu QBP QAR Qa2 QoL.
Import Qj4 Qbg QAM QBJ QiP QBD QD4.
Import Qzh QEV Qgg QFn QeG Qma QFg Qwg.
Import QzG Qlo QFh QjR.

Import QXl Qar3.
Import QAg Qas9 Qasu QasS Q8p.


Import Q71 Qaaf.

Import Qpd Qbv.
Import QbU Qafe QacB QCe Q8T Qbw.
Import QCS Qahc Qbe QkZ.
Import Qagg.

Import QGP QEI.
Import QgR Q1s Qbd.
Import Q4j QajR.
Import QWx QK6 Q7D.
Import QauD.
Import Qiw Qaul Qatt.

Import QavP QCX.

Import QV8.
Import QaQ QaH Qay Qca QaK Qa1.
Import Qqe Qa5 Qbj Qaw4 Qkl.
Import Qaw6.
Import QaaR QawP Qaf.
Import Qaxr Qaxs QTa Qy8 Qgx.
Import QaxZ Qax0 Qaw5 QoB.
Import Qayu Qayv.
Import Qax1 QH1 QaoL QauG.
Import Qayw.
Import Qjh QwI Qau Qcj QjL.
Import Qku Qayx.
Import QawQ.

Import Qay5.
Import QazI Qox Qcy QiT.
Import QazJ.

Import QEZ Qatl Qatb.
Import QT QU QaX Qat QhI Qav QbD QdQ Qdr QcE Qbp.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import QL6 Qkr.
Import QEU Qt1.
Import QQ.

Import Qdw.
Import QqB Qjm QVC.
Import QeO.
Import Qbb QY Qjc QKh Qg6 Qa9 Qac QbI Qad Qbm QaT.
Import Qap0 QOm Qvr QbL Qe4.
Import Qamn Qcf.
Import QgZ Qrd QB3.

Import Qaj QG QiU QUS Qdu QayQ Qbq.
Import Qa7 Qan Qai QbG Qaw.
Import Qav5.
Import Qank Qm4 Q4u Qp1 Qke.
Import QbE QBE QoH QQl.
Import QHo Q1F.
Import Q1O Qae.
Import QUB.
Import QiD Q5c Qeg QiH QGO QGs QdN.
Import Qayr QNK Qsr Qgf QayM Qoq Qup.
Import Qpb.
Import Qfq QyH.
Import QxQ Ql2 QOR QkW.
Import QPP QeE Qar Qaq QaE.
Import Qbs QaB Qgh QhY QaI Qak.
Import Qaxo QE7.
Import Q9n Qaw0 QasR.
Import Q7S.
Import QNr QN1 QfY.
Import Qaz Qhk QKZ QZy QrT QeR QayL.
Import QaoA.
Import Qnr.
Import QPs Q0n.
Import QFC Qjf Qet QbQ Qia QpG.

Import QuA.
Import QaA QbC.
Import QmM Qk2 QzM Qjo QaG Qbf Qe0 QbV Qgr Qq3 ProtectedGlobal Qah.
Import QR4 QBo QOY QcD QnD Qcd.
Import QbW QgW QaEY QbA.
Import QaO8 QaR Qu7 QBQ Qr3 Qac0 QaO.
Import Qld QCH QBf QFG QaAh.
Import QF7 QaIJ Qj8 QaD QaF6 QaDo Qx2.
Import Qax QdH.
Import QVI Qpp QtS.
Import QJ QaM Qbu QN Qao.
Import QkO QLG Qb1.
Import QZo QaUo.
Import Qd7 Qaa Qap.
Import QfO.
Import Qsb Qaxt QIX QaiY Qi7 QnA Qm7 Qkb QbZ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YUD {F}(x z:state 64 F)r:panSem.code x=Yi ->evaluate(Yh guestFn_htab_set,x)=(r,z) ->
forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k.
Proof.
intros C Run k I;cbn[frame_keys map List.In]in I.
repeat destruct I as[<-|I];
try match goal with|- FLOOKUP _ ?k=_=>exact(YbD k _(Ybw k 7)(Yh guestFn_htab_set)ltac:(vm_compute;reflexivity)x z r C Run)end.
all:contradiction.
Qed.

 
Theorem Yhni {F}(s t o:state 64 F)ev rec r hp addr ret:
YG ev ->w2n rec+104<=w2n ev ->w2n Yy<=w2n rec ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yv r) ->
YaM s hp r ->Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "addr")addr ->
qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->qbb o ev rec t.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs & Ps)Run.
set(tab:=Yv r)in *.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Yca s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Y8(memory s)ev 168))by apply Ybo.
assert(Tab:Y8(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaB warm_mark _ s t ret eq_refl Run)as(mid & Write & End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _ <-;reflexivity. }
destruct(YcW s mid None _ _ Write)as(pc & l0 & rt & rv & fin & (vals & Read & L & _) & SetCall & Inner & _).
change(extra.OPT_MMAP(eval s)[Yf3 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeC s ev 168(Y8(memory s)ev 168)Ev D(Ybo s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as <-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in * end.
assert(Men:mapped en)by exact M.
pose proof(YcfI en fin hp r addr(n2w 1)rv(Yhs s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
pose proof(YUD en fin _(proj1 Men)SetCall)as G.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
destruct(YBb o s fin ev rec Fr Gap G(fun a A=>High a ltac:(lia))Bs Ps)as(Bf & Pf).
exact(YgC o fin t ev rec FrT(conj Bf Pf)).
Qed.


 
Theorem YbZQ input ctxt s0 k(en z o:state 64 HostMemory.HostMemory)ev rec ret sp lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_get_account)en ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
evaluate(Yh guestFn_get_account,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YG ev ->w2n rec+104<=w2n ev ->
Yak en bs pl rows n bo arr tx log builder msg fence first ->
forall key,account_key_phase true en tx key ->Ya en(strlit "addr")key ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n sp<=w2n rec ->
qbb o ev rec en ->qbb o ev rec z.
Proof.
intros D start At U P Run Low Fe Gap RM key Kp Ka Sp SpLo SpRec(Bs & Ps).
assert(C0:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M0:mapped start)by(split;[exact C0|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Men.
assert(High:forall a,w2n rec<=w2n a ->memory z a=memory en a)
by(intros a A;exact(Y1a input ctxt s0 k en z ret a sp lower bs pl rows n bo arr tx log builder msg fence first D At RM key Kp Ka Sp ltac:(lia)ltac:(lia)U P Run Low)).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+ exact(Ysn en z _(proj1 Men)Run _(or_introl eq_refl)).
+ exact(Ysn en z _(proj1 Men)Run _(or_intror(or_introl eq_refl))).
+ exact(Ysn en z _(proj1 Men)Run _(or_intror(or_intror(or_introl eq_refl)))).
+ exact(Ysn en z _(proj1 Men)Run _(or_intror(or_intror(or_intror eq_refl)))).
+ pose proof(YJO en z sp ret Men Sp Run)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
exact(YBb o en z ev rec Fe Gap Gk High Bs Ps).
Qed.

Lemma Y0x {F}(s t:state 64 F)ex:
panSem.code s=Yi ->evaluate(Yh guestFn_warm_address,s)=(Some(Exception(strlit "EvmErr")ex),t) ->False.
Proof.
intros C Run.
assert(Ck:evm_error_free(evm_safe_callee 16)(Yh guestFn_warm_address)=true)by(vm_compute;reflexivity).
exact(Yzt _(YmM 16)_ Ck s t ex C Run).
Qed.

 
Definition YabY {F}(rec:word 64)(x:state 64 F):=exists ev r hp addr,
FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\Yj x ev 168=Word(Yv r) /\
YaM x hp r /\Yo x hp /\w2n hp<=w2n Yy /\Ya x(strlit "addr")addr /\w2n Yy<=w2n rec.

 
Lemma YhnF {F} root(start o:state 64 F)ev rec site args:
mapped start ->YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "warm_address")args ->
(forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->YabY rec(set_locals ls(dec_clock x))) ->
YcC root start(qbb o ev rec)site(strlit "warm_address")args.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Seeds x _ ls rt At Enter)as(ev' & r0 & hp & addr & Ev' & S168 & Row & Hp & Lim & Addr & HL).
pose proof Ix as((Sx & _) & _).
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 Sx)).
rewrite Ev in Ev';injection Ev' as <-.
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(YoF o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(Yhni(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y0x(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.


 




 
Definition ga_rt(en:state 64 HostMemory.HostMemory):=exists bs pl rows n bo arr tx log builder msg fence first key,
Yak en bs pl rows n bo arr tx log builder msg fence first /\account_key_phase true en tx key /\Ya en(strlit "addr")key.

 
Lemma YiVH input ctxt s0 k lower root(start' o:state 64 HostMemory.HostMemory)ev rec site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
mapped start' ->YG ev ->w2n rec+104<=w2n ev ->YJ site(strlit "get_account")args ->
(forall x p ls rt r z,reached root start' site x ->QJ.entry_call x(strlit "get_account")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
reached QG.entry_call start(Yh guestFn_get_account)(set_locals ls(dec_clock x)) /\lower<=clock z /\
ga_rt(set_locals ls(dec_clock x))) ->
YcC root start'(qbb o ev rec)site(strlit "get_account")args.
Proof.
intros D start U P M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs & _ & Look & _).
assert(Lg:=Look);rewrite(proj1 Mx)in Lg.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as Bp;subst p.
destruct(Seeds x _ ls rt r z At Enter Body)as(Re & Low & (bs & pl & rows & n & bo & arr & tx & log & builder & msg & fence & first & key & RM & Kp & Ka)).
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(YoF o x _ ev rec eq_refl Ix).
destruct(YeK _ ev rec(proj1(proj1 Ien)))as(sp & Spen & SpLo & SpRec).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YbZQ input ctxt s0 k(set_locals ls(dec_clock x))z o ev rec rv sp lower bs pl rows n bo arr tx log builder msg fence first
D Re U P Body Low Fe Gap RM key Kp Ka Spen SpLo SpRec Ien).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:Yos(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yhw(strlit "get_account")Dn _ _ _ _ Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.


 
Lemma YMU {F}(x:state 64 F)site f args p ls rt:
YJ site f args ->QJ.entry_call x f args p ls rt ->child_run site x p(set_locals ls(dec_clock x)).
Proof.
intros Here Enter.
destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];
first[eapply(called_run _ _ _ _ _ ls rt)|eapply(bound_run _ _ _ _ _ _ _ ls rt)];exact Enter.
Qed.

 
Lemma YrB {F}(a u e x z:state 64 F)mark body site f args p ls rt r lower:
reached Yz a body e ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->
reached(before_mark mark body)e site x ->YJ site f args ->QJ.entry_call x f args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
lower<=clock z /\reached Yz a p(set_locals ls(dec_clock x)).
Proof.
intros Rd DRun Low At Here Enter Body.
destruct(YgN mark _ _ _ _ _ _ _ _ Rd At Here)as(site' & R' & H').
assert(Rp:reached Yz a p(set_locals ls(dec_clock x)))
by exact(reached_child _ _ _ _ _ _ R'(YMU x site' f args p ls rt H' Enter)).
pose proof(Ya4 _ _ _ _ _ _ _ _ Rp DRun Body)as Ck.
split;[lia|exact Rp].
Qed.
End QsK.

Module QcGf.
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
Import QaLP Qtj Qpa QCE QaGd QbeA QahW QaQ8 Qas QT QU Qbd Qdl Qt5 Qp7 Qij QaD QQ Qa6 Qac QN Qa3 Qaz Qby QDy Qav.
Import QbOv Q0P Qsk FirstDirectRows QzQ QaAn.
Import QaWS QjB QJf Qamw.
Import QaRR QaDt Qap Qcf QsK Qab Qaeo Qae QJ Qao.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem storage_read_prefix {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YeJ c bs addr ->G c ->R c ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->
exists mid last,lreach Yfg c YAo mid /\
evaluate(YAo,mid)=(Some(panSem.Return v),last) /\Yl t=Yl last /\
(forall ev rec,YG ev ->Ya0 c ev rec ->Ya0 mid ev rec) /\
Ya mid(strlit "addr")addr /\YeJ mid bs addr /\YbB mid ws cache kb bs pl rows n bo arr tx log builder msg fence first /\G mid /\R mid.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run.
pose proof(proj1 M)as C.
pose proof(proj1 Order)as BL.
assert(Before:w2n bs+80<=w2n log)by lia.
cbn[Yfg Yh guestFn_get_storage body]in Run.
destruct(YvS Yfg c c t _ _ _ _ _ v(lr0 _ _)Run)
as(b & ls & rt & val & z1 & last & En & Run1 & L & Tail & ->).
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YDB)as ->.
set(c1:=set_locals ls(dec_clock c))in *.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YD8 c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(Yjn c1 z1 _ _ C Sk1 Fit Run1)as(G1 & U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1 & _ & B1 & _).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in *.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid & Mark & End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- intros ev rec Fr Stack.
pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof Rc0 as(hp & _ & _ & _ & _ & _ & Lim & _ & TF & FM & MF & FH & _).
assert(Bound:w2n(YE bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;destruct Order;lia).
pose proof(lrs _ _ _ _ _ _ L(l_seql _ _ _))as Site.
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Site))as Mx.
destruct(YbI _ _ x1 mid None Mark Logic.I)as(vs & b2 & ls2 & rt2 & rv & y & A & D & E & _ & ->).
lazymatch type of Mark with evaluate(panLang.Call _ _ ?xs,_)=_ =>
assert(Enter:QJ.entry_call x1(strlit "htab_set")xs b2 ls2 rt2)end.
{ exists vs;exact(conj A(conj D(Y0O _ _ _ _ _ Mark))). }
pose proof(YbZR c x1 _ _ _ b2 ls2 rt2 bs pl rows n bo arr tx log builder msg fence first _ _
M Rc0 Sk Order(N.le_refl _) (N.le_refl _)Site(conj eq_refl eq_refl)(or_introl eq_refl)Enter)as Ready.
refine(Yalv c(set_locals(locals x1)y)ev rec scratchStart Fr(proj1 Fr)_ _ Stack).
+ intros key I.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)Enter Qt5.YaHK)as ->.
exact(eq_trans(YUD(set_locals ls2(dec_clock x1))y _(proj1 Mx)E key I)
(f_equal(fun gs=>FLOOKUP gs key)G1)).
+ intros a High;exact(eq_trans(YcAP x1 y _ b2 ls2 rt2 rv _ _ Mx Enter Ready E a High)
(U1 a(or_intror(N.le_trans _ _ _ Bound High)))).
- split.
+ destruct(YbI _ _ x1 mid None Mark Logic.I)as(vs & p2 & ls2 & rt2 & v2 & u2 & _ & _ & _ & _ & ->).
change(Ya x1(strlit "addr")addr);apply Yav;[discriminate|exact Addr].
+ split.
{ pose proof(Yjx bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc)as Rc0.
pose proof(Yhy c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YGJ c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YbDe c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1
(YhW c c1 bs addr eq_refl Key))as Kz.
exact(YcD2 x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)
(Yhy z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)
(YhW z1 x1 bs addr eq_refl Kz) (YP _ _ _ _ Run1 M) (YaS _ _ _)Mark). }
assert(Mx:mapped x1)by exact(YP _ _ _ _ Run1 M).
assert(Gx:G x1).
{ apply(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z1 x1 eq_refl).
exact(YV6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c1 z1 M
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop c c1 eq_refl Gc)
PL BL Gap ltac:(lia)O BA Low G1 D1 B1 U1). }
split.
* pose proof(Y0N c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first
(YcD c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
exact(YaSl head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ws cache kb Gx
(YcD z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz)Order Mx(YaS _ _ _)Mark).
* refine(YaEv head x1 mid bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items
Mx After Order Gx _(YaS _ _ _)Mark).
apply(YcK z1 x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl).
exact(YDo c1 z1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items BL Gap After G1 D1 B1 U1
(YcK c c1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rc)).
Qed.
End QcGf.

Module Qa4i.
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
Import QaB QahW QT QU Qbd QaM Qat QXN QJ Qac Qbs QN Qfe Qam.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Local Abbreviation hit := (If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load(Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip:prog 64).
Local Abbreviation lookup := (Call(Some(Some(Local,strlit "v"),None))(strlit "stor_lookup")
[panLang.Load One(Op Add[Var Global(strlit "bs");Const(n2w 32)]);Var Local(strlit "addr");Var Local(strlit "key")]:prog 64).
Local Abbreviation miss := (Seq record_call Yck).

Lemma Ye8I {F} root(start s t:state 64 F)tail val:
reached root start(Seq hit tail)s ->evaluate(Seq hit tail,s)=(Some(panSem.Return val),t) ->
Yl t=Yl s \/ (reached root start tail s /\evaluate(tail,s)=(Some(panSem.Return val),t)).
Proof.
intros P Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval s(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval s _)as[x|]in Tail;try discriminate Tail;destruct(_ <=? 32)in Tail;try discriminate Tail;injection Tail as _ <-;now left.
- right;split;[eapply reached_child;[exact P|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]|exact Tail].
Qed.

Theorem Yaey {F} root(start s t:state 64 F)addr val:
reached root start YAo s ->code s=Yi ->Ya s(strlit "addr")addr ->
evaluate(YAo,s)=(Some(panSem.Return val),t) ->
Yl t=Yl s \/exists en fin before last rv,
reached root start(Yh guestFn_record_pre_state_read)en /\Yl en=Yl s /\Ya en(strlit "addr")addr /\
evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl before=Yl fin /\Ya before(strlit "addr")addr /\
reached root start Yck before /\evaluate(Yck,before)=(Some(panSem.Return val),last) /\Yl t=Yl last.
Proof.
intros At C Key Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & p & ls & rt & v & mid & last & A & L & Get & Tail & ->).
destruct(YAU _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & ReachEntry & Get1 & Post & Tail1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
assert(D:FLOOKUP Yi(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(Yh guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(YbQX st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in * end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
destruct(Ye8I root start after last(Seq lookup(Seq hit miss))val Post Tail)as[Same|(Visit0 & More)].
{ left;exact(eq_trans Same Frame). }
destruct(YaB lookup _ _ _ _ eq_refl More)as(step & Call & Next).
assert(Visit1:reached root start(Seq hit miss)step)by(eapply reached_child;[exact Visit0|apply seq_right_run;exact Call]).
assert(C0:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
assert(Data:Yl step=Yl s /\Ya step(strlit "addr")addr).
{ destruct(YqM _ _ _ _ _ Call)as(vv & pc & ll & sh & v2 & u & _ & Lk & R & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C0 D Lk)as ->.
split;[exact(eq_trans(YbQX(set_locals ll(dec_clock after))u v2 C0 R)Frame)|apply Yav;[discriminate|exact K]]. }
destruct Data as(Frame2 & K2).
destruct(Ye8I root start step last miss val Visit1 Next)as[Same|(SeqVisit & Miss)].
{ left;exact(eq_trans Same Frame2). }
assert(Ca:code step=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Call);exact C0).
destruct(YaB record_call _ _ _ _ eq_refl Miss)as(before & Mark & End).
assert(Visit:reached root start Yck before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(YcW step before None _ _ Mark)as(pc & l & sh & rv & fin & (vs' & Args & Lookup & Tick) & Body & Exit & Loc).
assert(Enter:QJ.entry_call step(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K2 in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame2|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold Ya;rewrite Loc;exact K2|auto]]]]].
Qed.
End Qa4i.

Module QdrM.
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
Import Qtj Qpa QCE Qbt4 QahW QcGf Qa4i Qas QT QU Qp7 QaD QQ Qa6 Qsk Qab QXN QfO QJ Qac QN Qa3 Qaz Qby.
Import Q0P.
Import QaWS QjB QJf Qamw.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Theorem Ylnc {F}(head c t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws cache kb:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped c ->Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YbB c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
YeJ c bs addr ->
(forall before last,reached Yfg c Yck before ->Ya before(strlit "addr")addr ->
YbB before ws cache kb bs pl rows n bo arr tx log builder msg fence first ->G before ->R before ->evaluate(Yck,before)=(Some(panSem.Return v),last) ->
clock t<=clock last ->G last /\R last) ->
G c ->R c ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->G t /\R t.
Proof.
intros builder G R M Addr Sk Order PL Gap After O BA Low Cache Key Witness Gc Rc Run.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Move:forall x y,Yl y=Yl x ->G x /\R x ->G y /\R y).
{ intros x y Eq(Gx & Rx);split.
- exact(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YcK x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Eq Rx). }
destruct(storage_read_prefix head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws cache kb
M Addr Sk Order PL Gap After O BA Low Cache Key Gc Rc Run)as(mid & last & L & End & Close & _ & A & Km & Cm & Gm & Rm).
apply(Move last t Close).
pose proof(Yac _ _ _ _ L)as Visit.
destruct(Yaey Yfg c mid last addr v Visit(proj1(path_mapped _ _ _ _ M Visit))A End)
as[Frame|(mark & marked & before & done_ & value & AtMark & Entry & K & Write & Next & Ab & AtWitness & Read & Exit)].
- exact(Move mid last Frame(conj Gm Rm)).
- destruct(Move mid mark Entry(conj Gm Rm))as(Gk & Rk).
pose proof(YbzD head mark marked bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr value
(path_mapped _ _ _ _ M AtMark)After(YhW mid mark bs addr Entry Km)Gk Rk K Write)as(Slab & W).
destruct(Move marked before Next W)as(Gb & Rb).
apply(Move done_ last Exit).
pose proof(YaMy mark marked bs pl rows n bo arr tx log builder msg fence first ws cache kb addr value
(YcD mid mark ws cache kb bs pl rows n bo arr tx log builder msg fence first Entry Cm)
(YhW mid mark bs addr Entry Km) (path_mapped _ _ _ _ M AtMark)K Write)as Ck.
apply(Witness before done_ AtWitness Ab(YcD marked before ws cache kb bs pl rows n bo arr tx log builder msg fence first Next Ck)Gb Rb Read).
assert(Bound:clock(snd(evaluate(Yfg,c)))<=clock(snd(evaluate(Yck,before)))).
{ clear -AtWitness;induction AtWitness;[reflexivity|].
eapply N.le_trans;[exact IHAtWitness|exact(YDd _ _ _ _ H)]. }
rewrite Run,Read in Bound;exact Bound.
Qed.
End QdrM.

Module Qb3h.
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
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Theorem YgRg {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw ret:
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
mapped s ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->
Ya s(strlit "addr")addr ->Yj s tx 32=Word aw ->YhJ s aw addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns /\
forall b len a,owns b len ->YA b len a ->memory t a=memory s a.
Proof.
intros owns M Inv Addr Aw Indexed Run.
pose proof(proj1 Inv)as(h & os & fs & ws & _ & _ & _ & _ & _ & _ & _ & _ & Bs & _ & Block & _).
assert(Member:List.In YaC(block_rows++[YaC]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybg s bs _ _ YaC Block Member)as(xs & q & ys & Eq & (Slot & _) ).
destruct(Yoj s t bs(Yv q)ret(proj1 M)Bs Slot Run)as(en & fin & rv & key & Entry & Exit & Input & T & K & V & Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as <-.
pose proof(Yq8 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Inv)as Ie.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(D:Yj en bs(record_offset YaC)=Word(Yv q))by(change(Yj(Yl en)bs 72=Word(Yv q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yj en tx 32=Word aw)by(change(Yj(Yl en)tx 32=Word aw);now rewrite Entry).
assert(I:YhJ en aw addr)by(change(YhJ(Yl en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 32 20 24 8).
assert(InSpec:List.In spec tx_rows)by(right;right;right;left;reflexivity).
pose proof(Ycyt en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaC spec _ aw addr(n2w 1)rv Me Ie Member InSpec eq_refl D S I T K V Body)as Done.
destruct(YYu en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as(Runtime & Cat).
destruct(Ydkp en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop YaC spec _ aw addr(n2w 1)rv Me Runtime Cat Member InSpec eq_refl D S I T K V Body)as(_ & Words).
split;[exact(Yq8 fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit Done)|].
intros b len a O Cell;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O Cell).
Qed.
End Qb3h.

Module Qbh7.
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
Import QapZ QUI QlY Qrx QAH QiW Qac QaO QU.
Import Qb3h QXN.
Import Qvv QbJA QbJz Qfn Q9f.
Theorem Yf2m {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer rv(wanted:word 64->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in
let post:=fun u v=>(tables v /\YbA v msg) /\Ymn u v tx wanted in
mapped s ->tables s ->YbA s msg ->Ya s(strlit "addr")addr ->Yj s tx 32=Word outer ->YhJ s outer addr ->
(forall a,wanted a ->exists b n,owns b n /\YA b n a) ->
(forall u v,reached(Yh guestFn_get_pre_tx_storage)s Yck u ->Ya u(strlit "addr")addr ->
tables u ->YbA u msg ->evaluate(Yck,u)=(Some(panSem.Return rv),v) ->post u v) ->
evaluate(Yh guestFn_get_pre_tx_storage,s)=(Some(panSem.Return rv),t) ->post s t.
Proof.
intros owns tables post M I Sep A Slot Row Wc Suffix Run.
assert(Frame:forall u v,Yl v=Yl u ->tables u ->tables v).
{ intros u v E;apply Yq8;exact E. }
destruct(YbQW _ s s t addr rv(reached_root _ _) (proj1 M)A Run)
as[E|(en & fin & before & last & v & Site & Entry & Key & Mark & Back & Local & Reach & Tail & Exit)].
- exact(conj(conj(Frame s t E I)(Ynm s t msg E Sep))(YF3 s t tx wanted E)).
- assert(Me:mapped en)by(change(mapped(Yl en));now rewrite Entry).
pose proof(Frame s en Entry I)as Ie.
assert(Se:Yj en tx 32=Word outer)by(change(Yj(Yl en)tx 32=Word outer);now rewrite Entry).
assert(Re:YhJ en outer addr)by(change(YhJ(Yl en)outer addr);now rewrite Entry).
pose proof(proj1(YgRg en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer v Me Ie Key Se Re Mark))as Tf.
pose proof(YgQ6 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr v Me Ie(Ynm s en msg Entry Sep)Key Mark)as Sf.
destruct(YgQ5 en fin bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr v Me Ie Key Mark)as(Fields & Words).
assert(Obs:Ymn en fin tx wanted).
{ split;[exact Fields|intros a W;destruct(Wc a W)as(b & len & O & Cell);exact(Words b len a O Cell)]. }
destruct(Suffix before last Reach Local(Frame fin before Back Tf)(Ynm fin before msg Back Sf)Tail)as((Tl & Sl) & Ol).
split;[exact(conj(Frame last t Exit Tl)(Ynm last t msg Exit Sl))|].
eapply YuP;[exact(YF3 s en tx wanted Entry)|].
eapply YuP;[exact Obs|].
eapply YuP;[exact(YF3 fin before tx wanted Back)|].
eapply YuP;[exact Ol|exact(YF3 last t tx wanted Exit)].
Qed.
End Qbh7.

Module QblA.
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
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaRN Qamo Qanc QXN QhV Qdj QaN Qcm QG Qfj Qan QbG QgN Qao QbO.
Import Qau Qaj Qcs Qai QfE QcA.
Local Definition witness_member f:=existsb(fun k=>bool_decide(f=k))Ya92.
Local Example storage_witness_frame_keys:
forallb(fun k=>forallb(Qah.entry_ok k witness_member)(functions guestAst) &&keeps_key k witness_member Yck)
[strlit "bs";strlit "ts";strlit "bal_accounts";Yae false]=true.
Proof. vm_compute;reflexivity. Qed.
End QblA.

Module QaUy.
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
Import Qba QSr Qafv QeY Qth Qah.
Import Qi4 QDZ Qvd Q3n QG.
Local Abbreviation Ygz:=(Yhh true).
Example storage_alloc_globals:
keeps_key(strlit "bs")Ydm Ygz=true /\keeps_key(strlit "ts")Yz1 Ygz=true.
Proof. split;reflexivity. Qed.
Import QbC QaA QDZ ProtectedGlobal Qab QZ QIq Qarr Qes Qvv Qfn QaA5 QhX QiI.
Import panLang.
Import QaRN Qamo QXN QhV Qdj QaN Qcm QG Qfj Qan QbG QgN Qao QbO.
Import Qau Qaj Qcs Qai QfE QcA.
Import Qbh7 QblA QAH QaW.
Import Qbzu Qb2F Qcn Qanc QaUv QcX.
Theorem YFb input ctxt s0 k sys s hp ws item lower X:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yck s ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
Yo s hp ->w2n hp<=w2n Yy ->Yba start ws ->
YbR s hp ws item ->Yat X item ->
lower<=clock(snd(evaluate(Yck,s))) ->YDG s X.
Proof.
intros D start Sys At U Pair H Limit Work Ready Apart Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(YcUd start s X lower M(Yad _ _ _ D)U Pair Root Cut(path_mapped _ _ _ _ M Root)_).
intros cache Path.
destruct(YdaX input ctxt s0 k sys s cache hp lower ws item D Sys At U Pair Work H Limit Ready Cut Path)as(h & P & C).
exists ws,(Yv item);split;[pose proof(proj1 Work);change(w2n YF)with 2701132496 in *;unfold sourceBase;lia|].
exists h,item;auto.
Qed.
End QaUy.

Module Qb91.
Import Qar Qcs Qdj.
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
Import QjB Qtj Q8u QahW QdrM QaLN Qas QT QU Qan Qp7 QaD Qlj QQ Qa6 Qsk Qab Qai QXN QJ Qcn Qaa QN QG Qaz QaUy Qby QdZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem Ydi9 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items addr v ws item kb:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun x=>Ybs x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys Yfg c ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
Ya c(strlit "addr")addr ->
FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
YeJ c bs addr ->
YbB c ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items item ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
Yat(YH5 pl)item ->
G c ->R c ->evaluate(Yfg,c)=(Some(panSem.Return v),t) ->lower<=clock t ->G t /\R t.
Proof.
intros D start main builder G R Map Sys At U P Sponge Order Work Addr Sk KeyOrd PL Gap After O BA Low Key Cache Sep HeadNib InputGap Gc Rc Run Time.
pose proof(Yn _ _ _ _ _ _ Sys At)as Root.
refine(Ylnc head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items addr v ws item kb
(path_mapped _ _ _ _ Map Root)Addr Sk KeyOrd PL Gap After O BA Low Cache Key _ Gc Rc Run).
intros before last Site _ Cb Gb Rb Read Cut.
pose proof(Yn _ _ _ _ _ _ At Site)as Visit.
pose proof(proj1 Cb)as(hp & Ptr & _ & Limit & _ & Ready).
pose proof Work as Proj.
destruct Proj as(_ & _ & _ & nib & Nib & _).
pose proof(YjS input ctxt s0 k sys Yck before D Sys Visit)as Eq.
assert(End:lower<=clock last)by lia.
refine(YdZ2 input ctxt s0 k sys head before last bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items nib lower v D Sys Visit U P Gb Rb PL _ After O BA Low Sponge(eq_trans Eq Nib) (Order nib Nib) (eq_trans HeadNib Nib)_ _ Read End).
- destruct KeyOrd;lia.
- apply(YFb input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready InputGap).
rewrite Read;exact End.
- apply(YFb input ctxt s0 k sys before hp ws item lower _ D Sys Visit U P Ptr Limit Work Ready
(Y9i before bs pl rows n bo arr tx log builder msg fence first items ws item kb Cb Sep)).
rewrite Read;exact End.
Qed.
End Qb91.

Module QcsU.
Import Qcs Qdj Qar QaLN.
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
Import QJf QjB Qtj Qpa QbGA Qbwx QCE Q8u Qb91 Qiw Qas QY QT Qan Qp7 Qap QaD QdN QQ Qa6 Qsk Q0P Qab Qai Qao QJ Qcn Qaa QN Qa3 QG Qaz Qby QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Theorem Yful input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,lreach(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->
Yat(YH5 pl)cache ->
G h ->R h ->
lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->
QJ.entry_call x(strlit "get_storage")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->G t /\R t.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YcBL head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))
Order PL Gap After O BA Low All Gh Rh Cache At Here)as(Gx & Rx & Cx & Keys & Shape & Slab).
subst site.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YbQi h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(YaRR x target args p ls rt(YcV _ _ _ _(proj1 M)At)T Here En)as(-> & Addr).
set(c:=set_locals ls(dec_clock x))in *.
pose proof(YeP _ _ _ _ _ _ _ _ _(Yac _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
exact(Ydi9 input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items target v ws cache kb D Map Sys(Yn _ _ _ _ _ _ Hit Body)
U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low
(YhW x c bs target eq_refl(Keys target Key))
(YcD x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep HeadNib InputGap
(Yci head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)
(YcK x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)
Run Time).
Qed.
End QcsU.

Module Qa9C.
Import QaA QbC Qb5.
Import Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import Qh9 Qd6 Qbe Qa9B Qxu QPb QCE Qaqw Qbww QaGx QaWQ QaQ7 QY QT Qa2 Qy3 Qp7 QZ QbF Qap QFC QaE Qij QaD QaV Qnf QQ Qa6 QEi QeV Qab Qd7 Qh7 Qcf QJ Qag Qis QaS5 Qaa QN QtW Qa3 QG QBl Qaz Qby Qad Qae.
Import QaVh Qbpl QaJM QbM Qni Qbn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma Ybl7 {F}(s t:state 64 F)ev rec:
YG ev ->Ya0 s ev rec ->
(forall k,List.In k frame_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->Ya0 t ev rec.
Proof.
intros(Lo & Roof & _) (V & C & B & Stack)Gk Mem.
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YD;rewrite Gk by(cbn;tauto);exact V|split;[rewrite Gk by(cbn;tauto);exact C|split;[unfold Ybd in *;rewrite Gk by(cbn;tauto);exact B|]]].
destruct Stack as(base & h & cap & fp & top & Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite !Gk by(cbn;tauto);exact Facts.
Qed.

Definition YabS bs pl rows n bo arr tx log builder fence first(kb:word 64)a:Prop:=
(w2n a+8<=w2n kb \/w2n kb+32<=w2n a) /\
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) /\
~(w2n log<=w2n a<w2n log+YH) /\
exists b len,YR bs pl rows n bo arr tx log builder fence first b len /\YA b len a.

Lemma YbaE bs pl rows n bo arr tx log builder fence first kb a:
w2n kb+32<=w2n bs ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n tx+72<=w2n fence ->
YA tx 72 a \/YA fence(w2n first-w2n fence)a ->
YabS bs pl rows n bo arr tx log builder fence first kb a.
Proof.
intros Low B Hi Order Room W.
assert(Bound:w2n tx<=w2n a)by(unfold YA in W;lia).
split;[right;lia|split;[right;lia|split;[lia|]]].
destruct W as[T|F].
- exists tx,72;split;[left;right;split;reflexivity|exact T].
- exists fence,(w2n first-w2n fence);split;[right;split;reflexivity|exact F].
Qed.

Example stack_storage_key:forallb(preserves_key(Yae true)7)Y01=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yddu {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ev rec kb r:
let Q:=fun x=>Ybs x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in
mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->
rfq h bs pl rows n bo arr tx log builder msg fence first(YEn ev kb) ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->
w2n(YE bs)+64<=w2n log ->w2n log+YH<=w2n tx ->
FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yah bs tx ->
(forall tab,Yj h tx 64=Word tab ->w2n log+YH<=w2n tab) ->
Ya0 h ev rec ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yaf r ->
Q t /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h t /\(forall a,YabS bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory h a) /\Ya0 t ev rec.
Proof.
intros Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_ & (_ & _ & _ & (hp0 & _ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & J & Cap & _) & _) & _ &
(hp & _ & _ & _ & _ & _ & Max & _ & TxEnd & FM & MF & FH & _ & _ & _ & _ & _ & _ & _ & Bnd) & _) & _).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YA tx 72(tx+n2w 64)%w)by(unfold YA;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,YabS bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)
by(intros a(_ & _ & _ & b & len & Rg & Cell);pose proof(Bnd b len Rg);unfold YA in Cell;change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
set(P:=fun x=>Q x /\beacon_pair_step bs pl rows n bo arr tx log builder msg fence first h x /\(forall a,YabS bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\Ya0 x ev rec).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx & PairX & Slot & Current).
split;[|split].
2:{ refine(Yap7 h x y bs pl rows n bo arr tx log builder msg fence first PairX(YbUl x y bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ _));
intros;rewrite ?(f_equal fst E:memory y=memory x), ?(f_equal snd E:globals y=globals x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(YhF x y ev rec E Current)]. }
refine(Yx7 x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
refine(YZa(Yh guestFn_op_tstore)h P Move YJD _ M tstore_checked r t
(conj Rows(conj(YbCK h h bs pl rows n bo arr tx log builder msg fence first eq_refl)(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here.
unfold YJD in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply YsG;intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
destruct(YCm _ h x ev rec M Fr site f args Stack Here x b ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ & Keys & LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[|split].
2:{ pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(Yap7 h x z bs pl rows n bo arr tx log builder msg fence first PairX(YbUl x z bs pl rows n bo arr tx log builder msg fence first Mx Before After D B _ _ LowW)).
- intros k In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(Ybw _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YAd f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Ptr & A & Lim & _) & _) & _).
refine(Yv0 x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+ constructor;[exact Ptr|unfold Yo;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybw key 7 f((proj1(forallb_forall _ _))Check f(YAd f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs & A & Lk & _)Body Flow.
pose proof(YcV _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
exact(Move x z(path_mapped _ _ _ _ M(Yac _ _ _ _ At)) (YbP 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
destruct(Ywn guestFn_op_tstore h x z site args b ls rt o kb
ltac:(unfold YFM;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G & Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & B & _).
split;[exact(Yaae x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+ refine(Yap7 h x z bs pl rows n bo arr tx log builder msg fence first PairX _).
intros buf cell dir lower packet last Eq IdxLo FloorLo owns Inv Pair;subst builder.
pose proof Rx as(_ & (_ & _ & _ & _ & _ & RM & _) & _).
refine(YbUj x z bs pl rows n bo arr tx log buf cell dir msg fence first lower owns kb 32
(path_mapped _ _ _ _ M(Yac _ _ _ _ At))Pair RM ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia) (or_introl Kgap)_ G D B Words).
exists(n2w 88),(w2n bs+80-88);split;[left;left;unfold Ybp;right;right;right;right;right;split;reflexivity|change(w2n(n2w 88:word 64))with 88;lia].
+ split.
* intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
* apply(Ybl7 x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx & PairX & Slot & Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YaEO h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt
M Rh Ev Fr Kb Fit64 At Here En)as(_ & _ & G).
pose proof(YcV _ _ _ _(proj1 M)At)as C.
pose proof(Ybl7 x z ev rec Fr Current(YaeK x z args b ls rt o C En Body)
(YaeM h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o
M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:Yeu(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret & ->).
pose proof(QtW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(Qij.lookup_body _ _ _ _ _ _ _ _ _ C En YayD)as ->.
set(en:=set_locals ls(dec_clock x))in *.
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ At))as Hit.
destruct(YbAo start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret
M0(reached_child _ _ _ _ _ _ Hit(Qh7.call_child _ _ _ _ _ _ _ Here En))
Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(YbaE bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So
(YcK x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz & PairEn & Keep).
split;[exact Rz|split].
+ exact(Yap7 h x z bs pl rows n bo arr tx log builder msg fence first PairX(Yap7 x en z bs pl rows n bo arr tx log builder msg fence first(YbCK x en bs pl rows n bo arr tx log builder msg fence first eq_refl)PairEn)).
+ split;[|exact End].
intros i Hi;pose proof Hi as(_ & KeyAway & Away & b0 & len & Rg & Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End Qa9C.

Module QcsV.
Import Qcs Qdj QaLN Qar.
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
Import panLang.
Import Qh9 Qd6 Qbe QjB QaLP Qxu QLx QEj QPb QaVh Qtj QaUx Qbez QcsU QaIr QbGA QCE Q8u Qaqw Qa9C Qiw Qas QY QT Qa2 Qjf Qan Qp7 Qap QaD QaV QdN QQ QbZ Qa6 QEi QeV Qsk Qab Qai Qd7 QJ Qcn Qag QaS5 Qaa QN Qa3 QG QBl Qaz Qby Qad QdZ Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.


Theorem YhIt input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target rec r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let main:=Yh guestFn_process_unchecked_system_transaction in
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
let R:=fun s=>Ybs s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in
mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sload)h ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
w2n YF<=w2n pl ->Ya9 start pl ->Yba start ws ->
YcZ h bs pl rows n bo arr tx log builder msg fence first ev a b ->
FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YG ev ->
FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->
Yah bs tx ->w2n pl+64<=w2n bs ->w2n(YE bs)+64<=w2n log ->
w2n log+YH<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->
(forall q u,reached(Yh guestFn_op_sload)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->
w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->
Yj h ev 112=Word cm ->Yj h cm 32=Word target ->YeJ h bs target ->
YbB h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->
Ygj bs pl bo tx log msg fence items cache ->
FLOOKUP(globals head)YaD=FLOOKUP(globals(YcA start))YaD ->
Yat(YH5 pl)cache ->
G h ->R h ->
w2n rec+104<=w2n ev ->YhM h ev rec ->
YNs h rec bs pl rows n bo arr tx log builder msg fence first ev ->
evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yaf r ->lower<=clock t ->
G t /\R t /\Ydo h t ev rec /\Yhd h t ev rec.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All
Top Away Ptr Cell Key Cache Sep HeadNib InputGap Gh Rh Room Live Frames Run Good Time.
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Sys Hit))as M.
destruct(YaK3 h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r
M Links Ev Fr Room Kb K88 ltac:(lia)All Order Frames Live Run Good)as(Bank & Meter & Sites).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Q:=fun y=>G y /\R y).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y).
{ intros x y Mx Eq Dom Byte(Gx & Rx).
assert(Op:Yk5 x y).
{ refine(conj(f_equal snd Eq)(conj Dom(conj Byte _)));intros;now rewrite(f_equal fst Eq:memory y=memory x). }
exact(conj(YL4 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)
(Yx7 x y bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Op Rx)). }
assert(Post:Q t).
2:{ exact(conj(proj1 Post)(conj(proj2 Post)(conj Bank Meter))). }
refine(YZa(Yh guestFn_op_sload)h Q Move YLG _ M sload_checked r t
(conj Gh Rh)Run _).
2:{ destruct r;exact Good || contradiction. }
intros site f args Ch Here x body ls rt o z Visit(Gx & Rx)En Body Flow.
pose proof(Yac _ _ _ _ Visit)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(Sites site x Visit)))as Current.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom & _ & Byte & _).
unfold YLG in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:Yyp f=true \/f=strlit "charge_gas").
{ unfold Ytc in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcE f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q & I & E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
destruct(YCm _ h x ev rec M Fr site f args Stack Here x body ls rt o z At
(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_ & Keys & LowW).
split.
{ refine(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z Mx Dom Byte _ _ LowW Gx).
- intros name In;apply Keys;apply in_or_app;now right.
- destruct En as(vs & _ & Lookup & _);rewrite(proj1 Mx)in Lookup.
exact(Ybw _ 7 f((proj1(forallb_forall _ _))stack_storage_key f(YAd f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
pose proof Rx as(_ & (_ & _ & _ & _ & _ & (top & _ & _ & _ & Hp & A & Lim & _) & _) & _).
refine(Yv0 x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ _ Before After).
+ constructor;[exact Hp|unfold Yo;rewrite Keys by(cbn;tauto);exact Hp|exact A|exact(conj(N.le_refl _)Lim)|
apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros addr End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+ intros key In;destruct En as(vs & _ & Lookup & _).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(Ybw key 7 f((proj1(forallb_forall _ _))Check f(YAd f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- destruct En as(vs & _ & Lk & _);rewrite(proj1 Mx)in Lk.
exact(Move x z Mx(YbP 8 f Ch vs body ls rt Lk(set_locals ls(dec_clock x))z o(proj1 Mx)Body)Dom Byte(conj Gx Rx)).
- apply bool_decide_spec in Ch;subst f.
pose proof(proj1 Links)as(hp & _ & _ & _ & _ & _ & Lim & BT & TF & FM & MF & FH & _).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(Ywn guestFn_op_sload h x z site args body ls rt o kb
(or_introl eq_refl)(proj1 M)Kb Fit Visit Here En Body Flow)as(Gl & Words).
destruct(Yaeq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z
prior kbuf address lo items kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte
(or_intror(or_introl Words)))as(Gz & Rz & _).
exact(conj Gz Rz).
- apply bool_decide_spec in Ch.
assert(Quiet:Yeu f=true)by(destruct Ch as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcG _ _ _ _ _ _ _ _(proj1 Mx)Quiet En Body Flow)as(v & ->).
destruct(classic(f=strlit "get_storage"))as[->|Other].
+ pose proof(YeP _ _ _ _ _ _ _ _ _ At Here En)as Enter.
pose proof(Ya4 _ _ _ _ _ _ _ _ Enter Run Body)as Bound.
exact(Yful input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b ws cache cm target site args body ls rt v D Map Sys Hit U P Sponge Nib Work Links
Ev Fr Kb K88 Kpl Order PL Gap After O BA Low(fun q u L=>All q u(Yac _ _ _ _ L))
Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Here En Body ltac:(lia)).
+ assert(Allowed:YGd f=true)by(destruct Ch as[->|[->|Bad]];[reflexivity|reflexivity|contradiction]).
destruct(YdXW head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
prior kbuf address lo items ev kb a b site f args body ls rt v M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(reached_root _ _))
Order PL Gap After O BA Low Visit Here Allowed En Body(proj1 Current) (All _ _ At)Gx Rx)as(_ & Gz & Rz & _).
exact(conj Gz Rz).
Qed.
End QcsV.

Module QbGB.
Import QaLN Qar Qlj.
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
Import QaRQ QJf QjB QEj Qtj QCm Qpa QaGY QaKE QcsV QbGA QCE Q8u QaTb QaS8 QaSw QaS7 Qas QY QT Qah QR6 Qfq QQH QaDp QaBA Qan Qp7 QaK Qap QuH QaD QacC QdN QQ Qsk Q0P Qab Qai Qcf Qaf Qc1 QJ QaW Qcn Qag Qaa Q6C QN Qa3 QG Qaz Qby QdZ.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
End QbGB.

Module QcsW.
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
Import QY QT QU Qa6A Qa31 Qan QZ Qaj Qba Qbk Qbi QQ QfK QJ Qfj QaS QN QbyO QboU QbRS QbtC Qbv0 Qbv1 Qih QG Qam Qav Qaw Qben.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Lemma Yg56 {F}(s u:state 64 F)high:
mapped s ->Y7 s ->YaG high(globals s) ->reached Ybpj s Yec u ->
exists ws,FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\high<=w2n ws.
Proof.
intros M A Floor Path;rewrite state_setup_shape in Path.
destruct(YbP0(panLang.Call(Some(None,None))(strlit "state_init")YH4)YaFi s Yec u eq_refl(proj1 M)eq_refl Path eq_refl)as(z & Init & Rest).
pose proof(Yaln z u(proj1(YP _ _ _ _ Init M))Rest)as <-.
destruct(YbI _ _ _ _ _ Init Logic.I)as(vs & pc & ls & rt & val & mid & Args & Look & Call & _ & ->).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(YdaF(set_locals ls(dec_clock s))mid val M A Call)
as(hp & ws & bs & item & _ & _ & _ & _ & _ & In & Cache).
destruct Floor as(ptr & H & Low & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord ws))in In.
rewrite In in H;injection H as <-.
exists ws;exact(conj(proj1 Cache)Low).
Qed.

Theorem YgaZ input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yec u ->
exists pl ws,Ya u(strlit "pl")pl /\FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\w2n pl+136<=w2n ws.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yd6 Yec=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct(YaIp HostMemory _ start _ u _ M Site Tail Mk)as(d & c & At & Run & Suffix).
destruct(Ye7f input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Digit & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Slice & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM)).
destruct(YaRJ b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in *.
assert(W:YtY v(w2n fin)Yc3 Yc2 out)by(unfold YtY;change(YtY b(w2n fin)Yc3 Yc2 out);unfold YtY;auto 8).
pose proof(proj1 Desc)as Size.
destruct(Ya9v v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(YaRI h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
destruct(YbkV db u si n m _ _ _ _ _ Mdb Wdb Sdb Ndb BoundN Cdb BoundM As Ap ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Fit Rdb Mk)
as(z & Rz & Mz & (Az & Fz & _) & Kz & Lz).
destruct(Yg56 z u _ Mz Az Fz Rz)as(ws & Wstate & Wfloor).
destruct(YaZ8 z u _ _ Mz Az Fz Rz Mk)as(last & Rest & Ml & Ll & Al & Fl & Kl).
pose proof(Yaln last u(proj1 Ml)Rest)as ->.
exists pl,ws;split;[unfold Ya;rewrite Ll,Lz by discriminate;exact Pdb|].
split;[exact Wstate|lia].
Qed.
End QcsW.

Module QaWT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfP Qig QcsW Qah QU Qan Qaj Qa2T Qfl QaKw QchK QbGh Qb2J QaZ Qbz QQ Qab Qai QdB Qaf QaVV QJ Qbv2 QN Qb2I QG QeY Qam.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import extra.

Definition YaX0 {F}(s:state 64 F)(pl:word 64):=
exists ws,FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\ w2n pl+136<=w2n ws.

Lemma header_payload_world input ctxt s0 k h si pl:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yyk h ->Ya h(strlit "si")si ->memory h si=Word pl ->
YaX0 h pl.
Proof.
intros D start Root S Obj;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Ye9 _ _ _ _ _ _(proj1 header_scan_checked)C Root)as(st & At & Path).
destruct(YcBh input ctxt s0 k st D At)as(i & payload & bs & Si & O & P & B & Fl & Rows).
pose proof Rows as(_ & arr & n & Arr & Count & Bound & _).
destruct(YaBw st h payload arr n(YN _ _ C _ _ At)P Arr Count ltac:(lia)Path)as(_ & Mem & G & _ & _ & Loc).
unfold Ya in S,Si;rewrite Loc,Si in S;injection S as <-;rewrite Mem,O in Obj;injection Obj as <-.
destruct(YgaZ input ctxt s0 k st D At)as(p & ws & Hp & W & End).
unfold Ya in P,Hp;rewrite P in Hp;injection Hp as <-.
exists ws;rewrite G;auto.
Qed.

Theorem returned_payload_world input ctxt s0 k h bindings rt fin ret lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->reached QG.entry_call start Yyk h ->
QJ.entry_call h(strlit "payload_header")[Var Local(strlit "si")]YfU bindings rt ->let en:=set_locals bindings(dec_clock h)in
evaluate(YfU,en)=(Some(panSem.Return ret),fin) ->
exists si pl hdr,FLOOKUP(globals fin)(strlit "bs")=Some(ValWord hdr) /\Ya h(strlit "si")si /\Ya en(strlit "si")si /\w2n YF<=w2n si /\w2n si+96<=w2n pl /\memory fin si=Word pl /\YaX0 fin pl.
Proof.
intros D start Prior Saved Time To Act en Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(At:reached QG.entry_call start YfU en)by(eapply reached_child;[exact To|eapply bound_run;exact Act]).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(YdAJ input ctxt s0 k h D To)
as(hdr & si & pl & arr & n & Ptr & Cap & Table & Si & Obj & Low & Room & Arr & Count & Bound & Ord & Size & Values & Rows & Gap & Fit & PlOrder & Front & SiOrder & After).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
assert(A:extra.OPT_MMAP(eval h)[Var Local(strlit "si")]=Some[ValWord si])by(cbn[extra.OPT_MMAP eval];rewrite Si;reflexivity).
destruct Act as(vs & Args & Lookup & _);rewrite A in Args;injection Args as <-.
assert(Param:Ya en(strlit "si")si)by(exact(ProofBatch0075.Qb2J.YdyQ h _ _ _ _ _ _ si(proj1(path_mapped _ _ _ _ M To))Fn Lookup)).
destruct(YdyW input ctxt s0 k h si pl D To Si Obj)as(bs & Block & Bfloor & FitB & row & cnt & Arow & Lcnt & Small & _ & Ext & _).
rewrite Arr in Arow;injection Arow as <-;rewrite Count in Lcnt;injection Lcnt as Len.
assert(cnt=n)by(change(dimword 64)with 18446744073709551616 in Len;rewrite !N.mod_small in Len by lia;lia);subst cnt.
exists si,pl,bs;split;[rewrite(Yao _ _(proj1 QeY.block_pointer_after_init)(YfU,en)(proj1 Me)eq_refl _ _ Run);exact Block|].
split;[exact Si|split;[exact Param|split;[exact Front|split;[exact Gap|split]]]].
- destruct(memory h(si+n2w 8)%w)as[other]eqn:Other.
exact(proj1(YaKo input ctxt s0 k _ fin hdr si pl arr n ret lower si pl other D At Ptr Cap Table Param Obj Low Room Arr Count ltac:(lia)Ord Size Values(conj Obj Other)Front ltac:(lia)SiOrder Prior Saved Run Time)).
- destruct(header_payload_world input ctxt s0 k h si pl D To Si Obj)as(ws & W & End).
exists ws;rewrite(Yao _ _(proj1 ws_pointer_after_init)(YfU,en)(proj1 Me)eq_refl _ _ Run).
exact(conj W End).
Qed.

Theorem hash_payload_world input ctxt s0 k site lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock site ->
reached QG.entry_call start Yqq site ->
exists si pl hdr,FLOOKUP(globals site)(strlit "bs")=Some(ValWord hdr) /\Ya site(strlit "si")si /\w2n YF<=w2n si /\w2n si+96<=w2n pl /\memory site si=Word pl /\YaX0 site pl.
Proof.
intros D start Prior Saved Cut Root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Ye9 _ _ _ _ _ _ header_hash_binding_route(proj1 M)Root)as(h & To & q & b & [= <-] & Bind & q2 & u & [= <-] & Sk & _ & <-).
assert(E:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in E;injection E as <-.
destruct(YoS[seq_second]Y7R _ _ _ _ _ Yqq h b header_hash_binding_route(proj1(path_mapped _ _ _ _ M To))Bind)
as(pc & ls & rt & rv & fin & Act & Run & ->).
assert(Fn:FLOOKUP Yi(strlit "payload_header")=Some([(strlit "si",One)],(YfU,One)))by(vm_compute;reflexivity).
destruct Act as(vs & Args & Look & Tick);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1(path_mapped _ _ _ _ M To))Fn Look)as ->.
destruct(returned_payload_world input ctxt s0 k h ls rt fin rv lower D Prior Saved Cut To(ex_intro _ vs(conj Args(conj Look Tick)))Run)as(si & pl & hdr & Block & Si & En & Front & Gap & Obj & World).
exists si,pl,hdr;split;[exact Block|].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|exact(conj Front(conj Gap(conj Obj World)))].
Qed.
End QaWT.

Module Q8L.
Import QaQ5.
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
Import Qi7 QaA Qig QcH QjB QCm QbGt QbGB Q8u Qht Qas QY QT Qah QR6 QaDp QaBA QuV Qp7 QaK QaE Qr3 QaD Qhk QacC Qpb QdL QyH QQ QlC Qaf Qc1 QJ Qcn Q6C Qbf QaG QN Qaq Qar QG QcX.
Import QaWT.
Open Scope N_scope.

Definition YjX(pl bs msg:word 64)item :=
forall c k,YV item c k -> (w2n pl+64<=w2n c /\ w2n c+k<=w2n bs) \/ w2n msg+176<=w2n c.

Definition YfyE {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo item :=
exists prior L r b len c k,
YqY s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior /\
YfM prior(Yv r) /\lo<=w2n(Yv r) /\
Ybs s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L /\
List.In r L /\YV r b len /\YV item c k /\
w2n msg+176<=w2n c /\lo<w2n c+k /\~YS b len c k.

Lemma Ylep {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo item :
YjE s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+72<=w2n fence -> YjX pl bs msg item ->
~YfyE s bs pl rows n bo arr tx log buf address msg fence first lo item ->
exists L,Ybs s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L /\
Ygj bs pl bo tx log msg fence L item.
Proof.
intros Live PL BL LT LB BF Loc No.
destruct(YgRb s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Live)as(L & Rows & Registered).
pose proof Rows as(_ & (_ & _ & _ & _ & _ & (hp & old & fresh & warm & Lay) & _ & Ext & _) & _).
pose proof Lay as(_ & _ & _ & BT & TF & FM & MF & FH & _).
exists L;split;[exact Rows|].
intros b len c k Own Seg. pose proof(Loc c k Seg)as Where.
destruct Own as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(r & I & S)]]]]]]];try solve[unfold YS;lia].
destruct(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I)))as((Base & Width & Wide & Rep) & Away).
pose proof(Ycu s hp _ _ _ _ Rep Base Wide b len S)as(Min & Positive & End).
assert(Early:YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity).
specialize(Away _ _ _ _ Early S). unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away.
destruct Where as[EarlyCache|Late];[unfold YS;lia|].
destruct(Registered r I)as(Low & prior & Prev & Reg).
assert(H:w2n(Yv r)<=w2n b).
{ destruct Rep as(_ & _ & _ & _ & _ & pos & next & live & slots & ((Rn & Ro & _) & Rk & _) & _).
destruct S as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia. }
destruct(classic(YS b len c k))as[Yes|Bad];[exact Yes|].
exfalso;apply No;exists prior,L,r,b,len,c,k.
refine(conj Prev(conj Reg(conj Low(conj Rows(conj I(conj S(conj Seg(conj Late(conj _ Bad))))))))).
unfold YS in Bad;lia.
Qed.

Lemma YhSW {F}(start s:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws item:
YbR s bs ws item ->sourceBase<=w2n ws ->
Yba start ws ->
(forall kb,FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=w2n ws) ->
Yak s bs pl rows n bo arr tx log builder msg fence first ->
forall kb,FLOOKUP(globals s)Yd2=Some(ValWord kb) -> YbB s ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Cache Low Work Keys(hp & old & fresh & warm & Layout)kb At.
specialize(Keys kb At).
pose proof Layout as(H & A & Cap & BT & TF & FM & MF & FH & _ & _ & _ & _ & _ & Gr & _).
assert(Span:forall b len,YnD ws item b len ->w2n ws<=w2n b /\w2n b+len<=w2n bs).
{ intros b len Seg;split.
- destruct Seg as[(-> & _)|S];[lia|].
pose proof Cache as(_ & _ & _ & Gap & Ready).
pose proof(Ytb s bs item Ready b len S);lia.
- exact(proj2(proj2(Ykw s bs ws item Low Cache b len Seg))). }
split.
- exists hp;split;[exact H|split;[exact A|split;[exact Cap|split;[exact Low|]]]].
exact(Yh4 s s bs hp ws item Cache ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- split.
+ intros b len S;destruct(Span b len S);pose proof(YlI bs ltac:(lia));left;lia.
+ split.
* intros b len S;destruct(Span b len S);right;lia.
* exists hp,old,fresh,warm;split.
{ exact(Yqk s s bs pl rows n bo arr tx log builder msg fence first hp hp old fresh warm Layout H A(conj(N.le_refl _)Cap)eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)). }
intros r I b len c k S T.
destruct(Span b len S).
destruct(proj1 Gr r I)as((Base & Width & Stride & Rep) & Away).
destruct(Ycu s hp _ _ _ _ Rep Base Stride c k T)as(B & Min & End).
assert(Early:YR bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))
by(left;left;right;right;right;right;right;split;reflexivity).
specialize(Away _ _ _ _ Early T).
unfold YS in Away;change(w2n(n2w 88:word 64))with 88 in Away.
left;lia.
Qed.


Lemma Yjbh {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo ws item :
YbR s bs ws item ->sourceBase<=w2n ws ->w2n pl+64<=w2n ws ->w2n bs<=w2n msg ->
YjX pl bs msg item /\~YfyE s bs pl rows n bo arr tx log buf address msg fence first lo item.
Proof.
intros Cache Low PW BM.
assert(R:forall b len,YV item b len -> w2n pl+64<=w2n b /\w2n b+len<=w2n bs).
{ intros b len Seg.
pose proof(Ykw s bs ws item Low Cache b len(or_intror Seg))as(_ & _ & End).
pose proof Cache as(_ & _ & _ & Gap & Ready).
pose proof(Ytb s bs item Ready b len Seg);lia. }
split;[intros b len S;left;exact(R b len S)|].
intros(_ & _ & _ & _ & _ & c & k & _ & _ & _ & _ & _ & _ & Seg & Late & _).
specialize(R c k Seg);lia.
Qed.







Local Opaque evaluate Yi guestAst.
End Q8L.

Module Qbgf.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaAf QaU5 QbNi Qay1 Qnk QaDh QaS Qad QZ.

Import QatJ QaL QwB QaGS.
Open Scope N_scope.


 
Definition YcQS {F}(s:state 64 F)ws bs lo hi bound kinds live child :=
memory s(ws+n2w 24)%w=panSem.Word child /\
N.max(w2n ws+40)(w2n bound)<=w2n(bs:word 64) /\
YnC s bound lo hi kinds live /\
YLV 0(w2n ws+40)kinds live /\
Ygq live child /\hi<=w2n ws.




Definition Yeuf(ws:word 64)lo hi kinds live : footprint :=
fun a=>a=(ws+n2w 24)%w \/cells(Yli kinds live)a \/cells(YKm lo hi kinds live)a.

Lemma YbeU {F}(s t:state 64 F)ws bs lo hi bound kinds live child:
YcQS s ws bs lo hi bound kinds live child ->
FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) ->
YaG(w2n bs)(globals t) ->
FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->
(forall a,Yeuf ws lo hi kinds live a ->memory t a=memory s a) ->
Yul t ws bs lo hi.
Proof.
intros(Root & Fit & (Blocks & Graph & Values) & Sep & In & End)B Alloc W Keep.
refine(YgHs t ws bs bound kinds live child lo hi B Alloc W _ Fit _ Sep In End).
- rewrite Keep;[exact Root|now left].
- split;[exact Blocks|split].
+ apply(holds_local _(memory s) (memory t));[intros a C;apply Keep;right;left;exact C|exact Graph].
+ apply(holds_local _(memory s) (memory t));[intros a C;apply Keep;right;right;exact C|exact Values].
Qed.

Import Qfh Qtq Qm2.
Lemma YiOP {F}(s:state 64 F)ws bs lo hi bound kinds live child a:
YcQS s ws bs lo hi bound kinds live child ->
Yeuf ws lo hi kinds live a ->
w2n a=w2n ws+24 \/ (w2n ws+40<=w2n a /\w2n a+8<=w2n bound).
Proof.
intros(_ & Fit & ((Layout & _) & _) & Sep & _)Cell.
pose proof(w2n_lt bs)as Max.
assert(Lower:forall node,live node ->w2n ws+40<=w2n node).
{ intros node In;destruct(Sep node In)as[Bad|A];[|exact A].
destruct(kinds node);cbn[Yde]in Bad;lia. }
destruct Cell as[->|Fields];[left;apply Yq;lia|right].
destruct Fields as[(node & In & [->|Edge])|(node & off & In & At & Either)].
- specialize(Layout node In);specialize(Lower node In);destruct(kinds node);cbn[Yde]in Layout;lia.
- specialize(Layout node In);specialize(Lower node In).
destruct(kinds node);cbn[Yde]in Layout;try contradiction.
+ subst a;rewrite Yq by lia;lia.
+ destruct Edge as(i & Small & ->);unfold slot_address;rewrite Yq by lia;lia.
- specialize(Layout node In);specialize(Lower node In).
assert(B:off+16<=Yde(kinds node)).
{ destruct(kinds node);cbn[YRi]in At;try discriminate At;
injection At as <-;cbn[Yde];lia. }
destruct Either as[->| ->];rewrite Yq by lia;lia.
Qed.
End Qbgf.

Module QdrN.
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
Import QN QT QU QaC Qat QQ Qag Qcv QaP QaL Qae QbL QaF QZ QgV Qfw QdF Qc7 Qbd QaJ Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbl QcG QkH QbJ Qg0 Qai QbG QG.

Import Qg7 QfO Qcg.
Import Qaa Qlf QlQ QlR QiA Qdk QcD Qc9 Qds Qad.
Import Qlh Qh3 Qi5 Qac.
Import Qda Qf4 QiE QaS.
Import QhT QfJ Qfu.
Import alignment.
Import QlS QhU QdK.
Import Qlx.
Import QlU QeQ Qhg.

Import QjT Qls.

Import QlW QlX.
Local Abbreviation union_body := (Yh guestFn_htab_union_into).
Local Abbreviation setter := (Yh guestFn_htab_set).
Import Qlw Qe2 Qaq QfL.
Import Qdp Qd0 QbT.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qco Qnd Qo0 Qmx QlE.
Import Qud Qbs Qlm QtH QkA Qq8 Qgt.
Import QY QaI.
Import QaO QaMJ QbI Qam QyO Qah Qkr QbY QaB.
Definition Ydfp:record_table:={|record_offset:=32;record_key_size:=32;record_stride:=32;record_half:=32|}.
Definition Yeab := Seq(Yk2(strlit "bs")80)YAa.
Definition YcUD:=DecCall(strlit "t")One(strlit "htab_new")(YGh 32 32)
(Seq(YbIA(strlit "ws")Ydfp)Yeab).
Example world_cache_initializer:YbmR=Seq(Store(YUA(strlit "ws")(n2w 24))(Var Local(strlit "root")))YcUD.
Proof. reflexivity. Qed.

Theorem YkPf {F}(s t:state 64 F)ws tab ret:
mapped s ->Yo s tab ->aligned 3 tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n tab ->
evaluate(YcUD,s)=(Some(panSem.Return ret),t) ->
exists block final base,mapped block /\YzJ block ws tab base Ydfp /\
Yo block base /\aligned 3 base /\w2n base<=w2n Yy /\
evaluate(Yeab,block)=(Some(panSem.Return ret),final) /\Yl t=Yl final.
Proof.
intros M H Al Low Hi Ws Old Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & p & ls & rt & v & mid & last & Args & Look & New & Body & ->).
cbn[YGh extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(Y4k entry mid tab 32 32 32 v M H Low Hi Al ltac:(vm_compute;reflexivity)eq_refl eq_refl New)as(-> & base & Created).
lazymatch type of Body with evaluate(_,?en)=_=>set(st:=en)in * end.
destruct(YaB(YbIA(strlit "ws")Ydfp)Yeab st last ret eq_refl Body)as(block & Store & Rest).
assert(Name:FLOOKUP(globals st)(strlit "ws")=Some(ValWord ws)).
{ change(FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws));rewrite(Yao _ _ world_state_unchanged_by_tables(Yh guestFn_htab_new,entry)(proj1 M)eq_refl _ _ New);exact Ws. }
destruct(Yd1n st block ws(strlit "ws")tab base 40 Ydfp Name(YaS _ _ _)ltac:(reflexivity)Old Created Store)as(Layout & Gl & _).
exists block,last,base;split;[exact(YP _ st _ _ Store(YP _ entry _ _ New M))|];split;[exact Layout|split;[unfold Yo;rewrite Gl;exact(proj1 Created)|]].
split;[exact(proj1(proj2 Created))|split;[exact(proj2(proj1(proj2(proj2 Created))))|auto]].
Qed.

Import Qdo.
Theorem YlRI {F}(s t:state 64 F)ws tab ret:
mapped s ->Yo s tab ->aligned 3 tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n tab ->
evaluate(YcUD,s)=(Some(panSem.Return ret),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) /\YzJ t ws tab bs Ydfp.
Proof.
intros M H Al Low Hi W Old Run.
destruct(YkPf s t ws tab ret M H Al Low Hi W Old Run)as(block & final & bs & Mb & ((D & Slot) & Gap & Empty) & Ptr & A & Cap & Rest & Exit).
destruct(YaB(Yk2(strlit "bs")80)YAa block final ret eq_refl Rest)as(b & Alloc & Fields).
destruct(Yr6 block b _ 80 bs(proj1 Mb)Ptr Cap eq_refl Alloc)as(_ & _ & _ & G).
assert(OldWords:forall a,w2n a+8<=w2n bs ->memory t a=memory block a).
{ intros a Range;change(memory(Yl t)a=memory block a);rewrite Exit.
apply(YdhJ(strlit "bs")80 YAa ltac:(discriminate)eq_refl YdjY block final a ret Mb);[exists bs;auto|exact Rest]. }
exists bs;split.
- change(FLOOKUP(globals(Yl t))(strlit "bs")=Some(ValWord bs));rewrite Exit;change(FLOOKUP(globals final)(strlit "bs")=Some(ValWord bs)).
rewrite(Yao _ _ block_state_unchanged_by_tables(YAa,b)(proj1(YP _ _ _ _ Alloc Mb))initialized_block_key_frame _ _ Fields);change(FLOOKUP(globals b)(strlit "bs")=Some(ValWord bs));rewrite G,FLOOKUP_UPDATE;reflexivity.
- split;[rewrite(Yao _ _ world_state_unchanged_by_tables(YcUD,s)(proj1 M)eq_refl _ _ Run);exact W|].
assert(Dom:memaddrs t=memaddrs block).
{ change(memaddrs(Yl t)=memaddrs block);rewrite Exit;exact(proj1(evaluate_invariants _ _ _ _ Rest)). }
split;[split;[now rewrite Dom|unfold Yj in *;rewrite OldWords;[exact Slot|change(w2n(ws+n2w 32)%w+8<=w2n bs);rewrite Yq by(pose proof(w2n_lt bs);lia);lia]]|].
split;[exact Gap|apply(YMd block t bs bs tab _ _ _ Empty(N.le_refl _)Dom)].
intros off Fit;unfold Yj;apply OldWords;rewrite Yq by(pose proof(w2n_lt bs);lia);lia.
Qed.
End QdrN.

Module QXe.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.

Import panLang.
Import QbP QaB Qbgf QT Qah QU QaJ Qgt QQ QaML QbhC QaS Qay1 QBC Qmd QbRV Qad Qaw Qae QbI9 QdrN QbWB QbRU.
Open Scope N_scope.
Local Opaque evaluate.

Definition Ya2E {F}(s:state 64 F)ws bs lo hi :=
exists tab bound kinds live child,
memory s(ws+n2w 32)%w=panSem.Word tab /\w2n tab+88<=w2n bs /\
w2n bound<=w2n tab /\YcQS s ws bs lo hi bound kinds live child.

Theorem Ylj9 {F}(s t:state 64 F)
(ws fp sp db hash descriptors:word 64)n lo hi ret:
mapped s ->YaL s ws fp sp ->YbK ws fp sp ->
YvW s db descriptors n lo hi ->
w2n descriptors+16*n<=w2n ws ->hi<=w2n ws ->
Ya s(strlit "nodedb")db ->Ya s(strlit "state_root")hash ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\Ya2E t ws bs lo hi.
Proof.
intros M Arena Order Db Extent Cap DbWord Hash Run.
destruct(Yfap s t ws db hash descriptors n lo hi ret
M(proj1 Arena)(proj1(proj2 Order))Extent DbWord Hash Db Run)
as(en & decoded & value & post & closed & _ & DB & H & Owned & Decode & Map & Frame &
Room & Ws & DbCell & LocalRoot & MapPost & Mem & G & Finish & FinalMem & FinalG).
set(base:=Yaa ws(n2w 40))in *.
destruct(Frame fp sp Arena Order)as(Old & Ord).
destruct(YfMO en decoded base fp sp db hash descriptors n lo hi value
Map Old Ord Owned ltac:(lia)ltac:(lia)DB H Decode)
as(bound & kinds & live & root & -> & Alloc & Forest & Sep & In).
assert(W:YaG(w2n ws+40)(globals post)).
{ rewrite G.
destruct(YaYr en decoded base fp sp _ Map Old Ord Decode)as(top & Ptr & Grow & Limit).
exists top;split;[exact Ptr|lia]. }
assert(A:YaG(w2n bound)(globals post))by(rewrite G;exact Alloc).
assert(Post:Ya post(strlit "root")root)by exact LocalRoot.
assert(Where:FLOOKUP(globals post)(strlit "ws")=Some(ValWord ws)).
{ rewrite G;destruct decoder_keeps_ws as(Closed & Check).
rewrite(Yao _ _ Closed(Yh guestFn_decode_witness_to_mpt,en)
(proj1 Map)Check _ _ Decode);exact Ws. }
assert(Graph:YnC post bound lo hi kinds live)by(unfold YnC;rewrite Mem;exact Forest).
destruct(YhrN post closed bound ws root(w2n base)lo hi kinds live ret
MapPost A W Where Post Room Graph Sep Finish)as(Stored & FinalForest & Keeps).
assert(Floor:YaG(N.max(w2n ws+40)(w2n bound))(globals post)).
{ destruct W as(h & Heap & WH & Limit);destruct A as(h' & OldHeap & Bound & _).
rewrite Heap in OldHeap;injection OldHeap as <-.
exists h;split;[exact Heap|lia]. }
destruct(YhrM post closed _ ret MapPost Floor Finish)
as(bs & Bs & Older & Backed).
destruct(YvL _ YbUN(Yh guestFn_decode_witness_to_mpt)eq_refl en decoded _ Map
(ex_intro _ _(ex_intro _ fp(ex_intro _ sp(conj Old Ord))))Decode Logic.I)
as(tab & f & p & AP & O).
destruct O as(TabLow & TabMax & _ & _ & _ & Al & _).
destruct Floor as(front & HTab & Fit & _);rewrite G,(proj1 AP)in HTab;injection HTab as <-.
rewrite world_cache_initializer in Finish.
destruct(YaB(Store(YUA(strlit "ws")(n2w 24))(Var Local(strlit "root")))
YcUD post closed ret eq_refl Finish)as(store & First & Rest).
destruct(Ybi _ _ _ _ First)as(_ & Gl).
destruct(YlRI store closed ws tab ret(YP _ _ _ _ First MapPost)
ltac:(unfold Yo;rewrite Gl,G;exact(proj1 AP))Al TabLow TabMax ltac:(rewrite Gl;exact Where)ltac:(lia)Rest)
as(block & B & _ & (_ & Slot) & Gap & _).
rewrite Bs in B;injection B as <-.
exists bs;split;[rewrite FinalG;exact Bs|].
exists tab,bound,kinds,live,root.
split;[rewrite FinalMem;exact Slot|split;[exact Gap|split;[lia|]]].
split;[rewrite FinalMem;exact Stored|split;[exact Older|split]].
- unfold YnC;rewrite FinalMem;exact FinalForest.
- split;[|exact(conj In Cap)].
intros node Live;destruct(Sep node Live)as[Prev|Next];[now left|right;lia].
Qed.
End QXe.

Module QdrO.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.

Import QXe QcJ QPi QT QU Qa0 QQ QaML Qfj QN Qad Qav Qaw Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition witness_root_body:=Yh guestFn_decode_witness_to_mpt.

Theorem Yk9J {F}(s t:state 64 F)
(hp db descriptors:word 64)n lo hi:
mapped s ->Y7 s ->Yo s hp ->w2n hp<=w2n Yy ->hi<=w2n hp ->
w2n descriptors+16*n<=w2n hp ->Ya s(strlit "nodedb")db ->
YvW s db descriptors n lo hi ->
evaluate(discard "state_init"YH4,s)=(None,t) ->
exists bs,FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\Ya2E t hp bs lo hi.
Proof.
intros M(base & fp & sp & Arena & Ord)Hp Top Hi Descs Db Owner Run.
assert(base=hp)by(pose proof(proj1 Arena)as H;rewrite Hp in H;now injection H).
subst base.
destruct(YbI _ _ _ _ _ Run Logic.I)
as(args & pc & ls & rt & val & u & Args & Look & Call & _ & ->).
pose proof Args as ActualArgs.
cbn[YH4 extra.OPT_MMAP]in Args.
change(eval s(Var Local(strlit "nodedb")))with(FLOOKUP(locals s)(strlit "nodedb"))in Args.
change(eval s(Var Local(strlit "codedb")))with(FLOOKUP(locals s)(strlit "codedb"))in Args.
rewrite Db in Args;cbn[option.OPTION_BIND]in Args.
destruct(eval s(YkL(strlit "parent")32))as[h|]eqn:H in Args;[|discriminate Args].
destruct(Yhm _ _ _ H)as(hash & ->).
destruct(FLOOKUP(locals s)(strlit "codedb"))as[c|]eqn:C in Args;[|discriminate Args].
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some
([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],
(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
exact(Ylj9 entry u hp fp sp db hash descriptors n lo hi val
M Arena Ord Owner Descs Hi eq_refl eq_refl Call).
Qed.
End QdrO.

Module QdrP.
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

Import QXe QdrO QatJ QY QU QbM6 Qa6A Qbd QZ Qbk Qa0 QQ QcDe QfK QJ Qfj QcDd QN QboU QbRS QcDh Qa6z Qad QaZK Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma witness_workspace_frontier {F}(s:state 64 F)low st pad out:
YtY s low st pad out ->
exists hp,Yo s hp /\sourceBase<=w2n hp<=w2n Yy /\low<=w2n hp /\w2n hp mod 8=0.
Proof.
intros((hp & fp & sp & (Hp & _) & Base & _ & _ & _ & _ & Al & _) & (q & Q & Floor & Top) & _).
rewrite Hp in Q;injection Q as <-.
apply aligned_iff in Al.
exists hp;exact(conj Hp(conj(conj Base Top)(conj Floor Al))).
Qed.

Theorem Yk99 {F}(s u:state 64 F)
(si descriptors st pad out:word 64)n m lo hi high p:
mapped s ->YtY s high st pad out ->Ya s(strlit "si")si ->
Yj s si 40=panSem.Word descriptors ->Yj s si 48=panSem.Word(n2w n) ->
Yj s si 64=panSem.Word(n2w m) ->n<1073741824 ->m<1073741824 ->
YFG s descriptors n lo hi ->sourceBase<=w2n si ->hi<=high ->w2n descriptors+16*n<=high ->
(0<n ->w2n si+96<=w2n descriptors) ->
aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->w2n si+96<=high ->
reached(Ybdx(strlit "nodedb"))s p u ->Yd6 p=true ->
exists finish ws bs,reached YaFi finish p u /\code finish=Yi /\
FLOOKUP(globals finish)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals finish)(strlit "ws")=Some(ValWord ws) /\Ya2E finish ws bs lo hi.
Proof.
intros M W Si Ptr N Code SmallN SmallM Rows InputBase Hi Extent Older As Ap St Pad Out Size At Marker.
destruct(witness_workspace_frontier _ _ _ _ _ W)as(tab & Tab & TabRange & High & Al).
pose proof(proj2(proj2 W))as Scratch;destruct Scratch as(StG & PadG & OutG).
rewrite database_bindings_shape in At.
destruct(setup_database_binding s u(strlit "nodedb")40 _ p(proj1 M)Marker At)
as(pc & ls & rt & val & t & Entry & Run & R1).
destruct(Ye1E s t si descriptors tab st pad out 40 n lo hi pc ls rt val
M Si Ptr N SmallN ltac:(lia)Rows Tab TabRange Al StG PadG OutG As Ap
ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Entry Run)as(-> & Owner).
lazymatch type of R1 with reached _ ?v _ _=>set(b:=v)in * end.
destruct(YbFf s t si 40 n(w2n si)high st pad out(strlit "nodedb")
pc ls rt(ValWord tab)M W Si N SmallN As Ap St Pad Out Entry Run)
as(Mb & Wb & Frame & Locals).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Locals by discriminate;exact Si).
assert(Count:Yj b si 64=panSem.Word(n2w m)).
{ unfold Yj;rewrite Frame;[exact Code| |];rewrite Yq by(pose proof(w2n_lt tab);lia);lia. }
destruct(witness_workspace_frontier _ _ _ _ _ Wb)as(codebase & Base & CodeRange & CodeHigh & CodeAlign).
pose proof(proj2(proj2 Wb))as ScratchB;destruct ScratchB as(StB & PadB & OutB).
destruct(setup_database_binding b u(strlit "codedb")56 _ p(proj1 Mb)Marker R1)
as(pc2 & ls2 & rt2 & codevalue & t2 & Entry2 & Run2 & R2).
pose proof(Yeir b t2 si tab descriptors codebase st pad out n m lo hi pc2 ls2 rt2
codevalue Mb Sib Base CodeRange CodeAlign Count SmallM StB PadB OutB As Ap
ltac:(lia)ltac:(lia)ltac:(lia)
ltac:(intro Positive;specialize(Older Positive);repeat split;lia)ltac:(lia)Owner Entry2 Run2)as Owner2.
lazymatch type of R2 with reached _ ?v _ _=>set(z:=v)in * end.
assert(Mz:mapped z)by exact(YP _ _ _ _ Run2 Mb).
pose proof(YdqG b t2 high st pad out _ pc2 ls2 rt2 codevalue(strlit "codedb")
Mb Wb Entry2 Run2)as Wz.
destruct(witness_workspace_frontier _ _ _ _ _ Wz)as(hp & Hp & HpRange & HpHigh & _).
assert(DbZ:Ya z(strlit "nodedb")tab).
{ apply Yav;[discriminate|].
unfold Ya;change(FLOOKUP(locals b)(strlit "nodedb")=Some(ValWord tab)).
apply YaS. }
rewrite state_setup_shape in R2.
destruct(YbP0(discard "state_init"YH4)YaFi z p u
eq_refl(proj1 Mz)eq_refl R2 Marker)as(finish & Init & Rest).
destruct(Yk9J z finish hp tab descriptors n lo hi Mz(proj1 Wz)Hp
(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(bs & Bs & Bound).
destruct(Ye11 z finish hp tab descriptors n lo hi Mz(proj1 Wz)Hp
(proj2 HpRange)ltac:(lia)ltac:(lia)DbZ Owner2 Init)as(en & last & hash & root & _ & _ & _ & _ & _ & _ & block & Forest & _).
destruct(YcgH finish hp block lo hi Forest)as(_ & _ & _ & _ & Ws & _).
exists finish,hp,bs;exact(conj Rest(conj(proj1(YP _ _ _ _ Init Mz))(conj Bs(conj Ws Bound)))).
Qed.
End QdrP.

Module QdrQ.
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
Import QXe QdrP QY Qa6A Qa31 Qan QZ Qaj Qba Qbk Qbi QbI6 QQ QJ QN QbyO QbtC Qbv0 Qbv1 QcEo QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Local Opaque guestAst evaluate_decls.
Theorem Yjcs input ctxt s0 k u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start Yec u ->
exists ws bs lo hi,88<=lo /\
FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\
FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws) /\Ya2E u ws bs lo hi.
Proof.
intros D start Path.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Mk:Yd6 Yec=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Bad & _)|(q & en & Edge & Tail)];[discriminate Bad|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
destruct(YaIp HostMemory _ start _ u _ M Site Tail Mk)as(d & c & At & Run & Suffix).
destruct(Yg5G input ctxt s0 k d c _ u D At Run Suffix Mk)
as(si & pl & fin & key & b & Reach & Mb & F & Si & Obj & Gap & Key & Front & Room & Desc & Arena & (St & Pad & As & Ap & SL & PL) & (out & Out & OutStart & OutRoom) & (n & m & N0 & BoundN & M0 & BoundM) & SiSpan & DigitFit & (lo & arr & count & Lo & Rows & Extent)).
destruct(YaRJ b u _ si pl Reach Mk Si Obj)as(R & Pv & Sv).
set(v:=set_var(strlit "pl")(ValWord pl)b)in *.
assert(W:YtY v(w2n fin)Yc3 Yc2 out)by(unfold YtY;change(YtY b(w2n fin)Yc3 Yc2 out);unfold YtY;auto 8).
pose proof(proj1 Desc)as Size.
destruct(Ya9v v u _ si pl _ _ _ _ Mb W Sv Pv As Ap ltac:(lia)ltac:(lia)ltac:(lia)R Mk)
as(h & Rh & Mh & Wh & Sh & Ph & Kh).
destruct(YaRI h u _ si pl _ _ _ _ Mh Wh Sh Ph Rh Mk)
as(db & Rdb & Mdb & Wdb & Sdb & Pdb & Memdb).
assert(Slots:forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory db a=memory b a).
{ intros a A B;rewrite Memdb;exact(Kh a A B). }
assert(Fit:w2n fin<dimword 64)by apply w2n_lt.
assert(Ndb:Yj db si 48=Word(n2w n))by(unfold Yj;rewrite Slots;[exact N0| |];rewrite Yq by lia;lia).
assert(Cdb:Yj db si 64=Word(n2w m))by(unfold Yj;rewrite Slots;[exact M0| |];rewrite Yq by lia;lia).
assert(Base:sourceBase<=w2n si)by(assert(B0:sourceBase<=w2n YF)by(vm_compute;discriminate || reflexivity);lia).
pose proof(YbAJ b db si arr fin count lo ltac:(lia)Extent Slots Rows)
as(Small & RowPtr & RowCount & RowData & RowOrder).
destruct(Yk99 db u si arr Yc3 Yc2 out
count m lo(w2n si) (w2n fin)Yec
Mdb Wdb Sdb RowPtr RowCount Cdb Small BoundM RowData Base ltac:(lia)Extent RowOrder
As Ap ltac:(lia)ltac:(lia)ltac:(lia)SiSpan Rdb Mk)
as(finish & ws & bs & Route & Code & Bs & Ws & Bound).
pose proof(Yaln finish u Code Route)as Equal;subst finish.
exists ws,bs,lo,(w2n si);split;[|exact(conj Bs(conj Ws Bound))].
eapply N.le_trans;[|exact Lo];vm_compute;discriminate.
Qed.
End QdrQ.

Module Qh0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Parameters.
Import QXe Qbgf QdrQ Qci Qaj Qfl Qd5 QaZ QQ Qab QaVV QJ Qag Qay1 Qcv QN QG.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.

Definition Yb7 {F}(s:state 64 F)ws bs :=
exists lo hi,88<=lo /\Ya2E s ws bs lo hi.

Theorem Yf6h input ctxt s0 k h:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yyk h ->
forall ws bs,FLOOKUP(globals h)(strlit "ws")=Some(ValWord ws) ->
FLOOKUP(globals h)(strlit "bs")=Some(ValWord bs) ->Yb7 h ws bs.
Proof.
intros D start Site.
assert(M:mapped start).
{ split.
- change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D).
- change(memaddrs s0=ordinaryDomain);exact(YQ guestAst _ s0 D). }
destruct header_scan_checked as(U & Check & Read).
destruct(Ye9 _ _ _ _ _ _ U(proj1 M)Site)as(st & Origin & Route).
pose proof(path_mapped _ _ _ _ M Origin)as Ms.
destruct(YfW _ _ _ _ _(YxG _ _ _ _ _ _ _ U Check(proj1 Ms)Route))as(t & Run & Mg).
pose proof(Yf6 _(@YgZ _)_ Read _ _ _(proj1 Ms)Run)as Same.
assert(Gl:globals h=globals st)by(rewrite <-(f_equal snd Mg:globals t=globals h);exact(f_equal snd Same)).
assert(Mem:memory h=memory st)by(rewrite <-(f_equal fst Mg:memory t=memory h);exact(f_equal fst Same)).
intros ws bs W B;rewrite Gl in W,B.
destruct(Yjcs input ctxt s0 k st D Origin)as(w & b & lo & hi & Low & Name & Ptr & Bound).
rewrite W in Ptr;injection Ptr as <-;rewrite B in Name;injection Name as <-.
exists lo,hi;split;[exact Low|].
unfold Ya2E,YcQS,Qay1.YnC in *;rewrite Mem;exact Bound.
Qed.
End Qh0.

Module Qvg.
Import QaQ5.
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
Import Qi7 QaA Qig QcH QjB QCm QbGt QbGB Q8u Qht Qas QY QT Qah QR6 QaDp QaBA QuV Qp7 QaK QaE Qr3 QaD Qhk QacC Qpb QdL QyH QQ QlC Qaf Qc1 QJ Qcn Q6C Qbf QaG QN Qaq Qar QG QcX.
Import QaWT.
Import Qad Q8L Qh0 Qbgf QatJ.
Open Scope N_scope.

 
Definition storage_layout {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb :=
exists ws item L,Yba start ws /\w2n pl+64<=w2n ws /\
Yb7 s ws bs /\YjX pl bs msg item /\
YbB s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
Ygj bs pl bo tx log msg fence L item /\
Ybs s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L.

Definition YbQY {F}(s:state 64 F)bs tx(pl:word 64) :=
forall ev,YD s ev ->exists cm target,
w2n pl<=w2n cm /\w2n cm+40<=scratchStart /\
Yj s ev 112=Word cm /\Yj s cm 32=Word target /\
(w2n target+20<=w2n bs \/YdQ s bs tx target).




Lemma Ylmp {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb ws item:
YbR s bs ws item ->Yba start ws ->
Yb7 s ws bs ->w2n pl+64<=w2n ws ->
FLOOKUP(globals s)Yd2=Some(ValWord kb) ->w2n kb+32<=w2n pl ->
Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YjE s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->
w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YH<=w2n tx ->
w2n log<=w2n bo ->w2n bo+72<=w2n fence ->
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb.
Proof.
intros C W Placed PW K Early Tables Live PL BL LT LB BF.
pose proof Tables as(hp & old & fresh & warm & _ & _ & _ & BT & TF & FM & _).
assert(S:sourceBase<=w2n ws)by(eapply N.le_trans;[|exact(proj1 W)];vm_compute;discriminate).
destruct(Yjbh s bs pl rows n bo arr tx log buf address msg fence first lo ws item C S PW ltac:(lia))as(Loc & No).
destruct(Ylep s bs pl rows n bo arr tx log buf address msg fence first lo item Live PL BL LT LB BF Loc No)as(L & Rows & Gap).
exists ws,item,L;refine(conj W(conj PW(conj Placed(conj Loc(conj _(conj Gap Rows)))))).
refine(YhSW start s bs pl rows n bo arr tx log _ msg fence first ws item C S W _ Tables kb K).
intros q E;change(FLOOKUP(globals s)Yd2=Some(ValWord q))in E;rewrite K in E;injection E as <-;lia.
Qed.
End Qvg.

Module Quw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qp7 Qeu.
Import QauF Qvg Qas Qhk QdY QaO Qng.
Open Scope N_scope.

Definition YfO {F}(s:state 64 F)tx:Prop:=
YfH s tx(Build_record_table 24 52 56 32) /\
YfH s tx(Build_record_table 56 20 24 8).

Lemma Y16 {F}(s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo L:
Ybs s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L ->
YdG s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
YbT s tx ->YfO s tx ->
Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros(prior &
(rn & Count & _ & (hp & outer & registry & _ & _ & _ & Dir & _) & _ & _ & Hist & _) & _)
(Tables & Cache & Ix)Order(Storage & Created).
destruct Dir as(_ & (_ & Field) & _ & _ & Heap & _ & Log & _ & (Outer & _) & _).
split;[refine(conj Tables(conj Ix(conj Order _)))|exact Log].
destruct Cache as(hc & codeRow & Hc & (_ & Code) & LinkedCode & _).
destruct(proj1 Ix)as(ha & readRow & Ha & (_ & Read) & LinkedRead & _).
intros spec In;destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]].
1:exists ha,readRow;exact(conj Ha(conj Read LinkedRead)).
2:exact Storage.
2:exists hp,outer;exact(conj Heap(conj Field Outer)).
2:exists hc,codeRow;exact(conj Hc(conj Code LinkedCode)).
3:exact Created.
all:match goal with |-YfH _ _(Build_record_table ?off _ _ _)=>
destruct(Hist hp rn Heap Count off ltac:(cbn;auto))as(row & Cell & Live & _);
exists hp,row;exact(conj Heap(conj Cell Live))end.
Qed.

Lemma Y5C {F}(start s:state 64 F)bs pl rows n bo arr tx log buf address msg fence first lo kb:
storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->
YdG s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Yq4 msg tx s ->YfO s tx ->
Ybu s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log).
Proof.
intros(ws & item & L & _ & _ & _ & _ & _ & _ & Rows)Ix(_ & Order)Links.
exact(Y16 s bs pl rows n bo arr tx log buf address msg fence first lo L Rows Ix Order Links).
Qed.
End Quw.

Module QaE4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qh1 Qxq QY QT QU Qap QaE QaM QQ QQy Qbq Qrq QN QeN QcZ Qhz Qy8 Qam Qlu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Definition YaaW(ev a:word 64):Prop:=
a<>(ev+n2w 16)%w /\ (w2n a+8<=w2n ev+240 \/w2n ev+260<=w2n a).

Lemma YePh {F}(s t:state 64 F)key f args ev cost:
Yrh f=Some cost ->mapped s ->YG ev ->YD s ev ->
Yw5 s t key f args ->
YD t ev /\forall a,YaaW ev a ->memory t a=memory s a.
Proof.
intros Check M Fm Ev(vs & b & ls & sh & rv & z & Args & Look & Run & ->).
assert(Room:w2n ev+280<=dimword 64)by(destruct Fm as(_ & Hi & _);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold Yrh in Check;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f;injection Check as <-.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in *.
destruct(Yj en ev 16)as[sp]eqn:S.
assert(R:eval en(Yf3 16)=Some(ValWord sp))by(apply(YeC en ev 16 sp Ev);[apply(Yca en ev 16 M Fm);lia|exact S]).
destruct(YDF en z ev sp rv Ev R Run)as(G & _ & Other).
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|].
intros a(Diff & _);exact(Other a Diff).
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f;injection Check as <-|discriminate Check].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Ywr(set_locals ls(dec_clock s))z ev rv(proj1 M)Ev ltac:(lia)Run)as(G & Mem).
split;[change(FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev));rewrite G;exact Ev|].
intros a(_ & Out);apply Mem;lia.
Qed.

Fixpoint paid_chain(n:nat)(p:prog 64):option(prog 64):=
match n,p with
|O,_=>Some p
|S k,DecCall _ _ name _ q=>match Yrh name with
|Some _=>paid_chain k q|None=>None end
|_,_=>None end.

Lemma Yj2I {F} ev name tgt(u:state 64 F)n:
forall p tail s bound,paid_chain n p=Some tail ->caller_path YbU tgt u p s ->
mapped s ->YG ev ->YD s ev ->
(bound=true ->Ya s name(ev+n2w 240)%w) ->
exists z,caller_path YbU tgt u tail z /\mapped z /\YD z ev /\
(forall a,YaaW ev a ->memory z a=memory s a) /\
(scanned_to name n p bound=true ->Ya z name(ev+n2w 240)%w).
Proof.
induction n as[|n IH];intros p tail s bound Cut Path M Fr Ev Prev.
- injection Cut as <-;exists s;exact(conj Path(conj M(conj Ev(conj(fun _ _=>eq_refl)Prev)))).
- destruct p;try discriminate Cut;cbn[paid_chain]in Cut.
lazymatch type of Path with caller_path _ _ _(DecCall ?key ?sh ?f ?args ?q)_=>
destruct(Yrh f)as[cost|]eqn:Price;[|discriminate Cut];
destruct(YaCW _ _ _ _ _ _ _ _ _ eq_refl Path)as(pc & ls & rt & val & mid & (vs & Args & Look & _) & Run & Next);
set(y:=set_var key val(set_locals(locals s)mid))in *;
assert(Bind:Yw5 s y key f args)by(exists vs,pc,ls,rt,val,mid;auto);
destruct(YePh s y key f args ev cost Price M Fr Ev Bind)as(Ey & Keep);
pose proof(Ya2o name s y ev bound key f args M Ev Bind Prev)as Track;
destruct(IH q tail y(YbAf name bound key f)Cut Next(YP _ _ _ _ Run M)Fr Ey Track)
as(z & PathZ & Mz & Ez & KeepZ & KeyZ);
exists z;refine(conj PathZ(conj Mz(conj Ez(conj _ _))));
[intros a Safe;rewrite KeepZ by exact Safe;exact(Keep a Safe)|cbn[scanned_to];rewrite Price;exact KeyZ]
end.
Qed.
End QaE4.

Module Q8v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbe QdP QG2 QY QT QU Q3M QTA QLv QFp QaC Qd9 QJ Qac Qag QN Qln.
Open Scope N_scope.

Definition YRW:exp 64:=panLang.Load One(increment(strlit "msg")(n2w 32)).
Definition to_target:exp 64:=Var Local(strlit "to").

Lemma YcRP {F}(s:state 64 F)args vs p ls rt:
(List.nth_error args 3=Some YRW \/List.nth_error args 3=Some to_target) ->
List.nth_error args 4=Some to_target ->
extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code Yi(strlit "generic_call")vs=Some(p,(ls,rt)) ->
exists sender recipient,FLOOKUP ls(strlit "caller")=Some(ValWord sender) /\
FLOOKUP ls(strlit "to")=Some(ValWord recipient) /\
Ya s(strlit "to")recipient /\
(sender=recipient \/forall msg,Ya s(strlit "msg")msg ->Yj s msg 32=panSem.Word sender).
Proof.
intros Third Fourth Eval L.
unfold lookup_code in L;rewrite generic_formals_lookup in L;destruct(_ && _)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_ & Types);apply bool_decide_spec in Types;unfold YbHr in Types.
inversion Types as[|? v0 ? ? ty0 tail0];subst;clear Types.
inversion tail0 as[|? v1 ? ? ty1 tail1];subst;clear tail0.
inversion tail1 as[|? v2 ? ? ty2 tail2];subst;clear tail1.
inversion tail2 as[|? v3 ? ? ty3 tail3];subst;clear tail2.
inversion tail3 as[|? v4 ? ? ty4 tail4];subst;clear tail3.
inversion tail4 as[|? v5 ? ? ty5 tail5];subst;clear tail4.
inversion tail5 as[|? v6 ? ? ty6 tail6];subst;clear tail5.
inversion tail6 as[|? v7 ? ? ty7 tail7];subst;clear tail6.
inversion tail7 as[|? v8 ? ? ty8 tail8];subst;clear tail7.
inversion tail8 as[|? v9 ? ? ty9 tail9];subst;clear tail8.
inversion tail9 as[|? v10 ? ? ty10 tail10];subst;clear tail9.
inversion tail10 as[|? v11 ? ? ty11 tail11];subst;clear tail10.
inversion tail11 as[|? v12 ? ? ty12 tail12];subst;clear tail11.
inversion tail12 as[|? v13 ? ? ty13 tail13];subst;clear tail12.
inversion tail13 as[|? v14 ? ? ty14 tail14];subst;clear tail13.
inversion tail14 as[|? v15 ? ? ty15 tail15];subst;clear tail14.
inversion tail15;subst. injection L as <- <- <-.
destruct v3 as[[sender]| |];try discriminate ty3.
destruct v4 as[[recipient]| |];try discriminate ty4.
exists sender,recipient;split;[reflexivity|split;[reflexivity|]].
destruct(QdP.mmap_nth _ _ _ _ _ Eval Fourth)as(rv & [= <-] & To).
split;[exact To|].
destruct Third as[At|At];destruct(QdP.mmap_nth _ _ _ _ _ Eval At)as(sv & [= <-] & From).
- right;intros msg M.
unfold YRW in From;cbn[eval]in From;rewrite(Ybc _ _ _ _ M)in From.
cbn[ValWord mem_load mem_load_f]in From.
destruct(classical_dec _)in From;destruct(is_wf_shape _ _)in From;try discriminate From.
injection From as H;exact H.
- left;rewrite To in From;now injection From.
Qed.

Lemma YhKc {F} k sh f args q(s t:state 64 F):
evaluate(DecCall k sh f args q,s)=(None,t) ->
exists en last,child_run(DecCall k sh f args q)s q en /\evaluate(q,en)=(None,last) /\t=YcP s last k /\
(forall key,key<>k ->FLOOKUP(locals en)key=FLOOKUP(locals s)key).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:Run;[destruct r|];try discriminate.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Body;intros[= -> <-].
do 2 eexists;split;[eapply continuation_run;[exists vs;exact(conj A(conj L C))|exact Run|exact S|exact T]|split;[exact Body|split;[reflexivity|]]].
intros key N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma YaKE {F} root(start s t:state 64 F)k sh a q:
code s=Yi ->reached root start(DecCall k sh(strlit "sat_word")a q)s ->evaluate(DecCall k sh(strlit "sat_word")a q,s)=(None,t) ->
exists en last,reached root start q en /\Yx en=Yx s /\code en=Yi /\evaluate(q,en)=(None,last) /\t=YcP s last k /\
(forall key,key<>k ->FLOOKUP(locals en)key=FLOOKUP(locals s)key).
Proof.
intros C R Run.
destruct(YhKc _ _ _ _ _ _ _ Run)as(en & last & Child & Rq & -> & Slots).
assert(Rd:arithmetic_reader 5(strlit "sat_word")=true)by(vm_compute;reflexivity).
assert(MC:Yx en=Yx s /\code en=Yi).
{ inversion Child;subst;[split;[reflexivity|exact C]|].
destruct(YAp s u(strlit "sat_word")a body ls _ _ Rd C H7 H8)as(Mz & Gz).
split;[transitivity(Yx u);[reflexivity|unfold Yx;rewrite Mz,Gz;reflexivity]
|transitivity(code u);[reflexivity|rewrite(evaluate_code_invariant _ _ _ _ H8);exact C]]. }
exists en,last;split;[exact(reached_child _ _ _ _ _ _ R Child)|split;[exact(proj1 MC)|split;[exact(proj2 MC)|split;[exact Rq|exact(conj eq_refl Slots)]]]].
Qed.

Definition YDt {F}(u en:state 64 F):Prop:=
exists sender recipient,Ya en(strlit "caller")sender /\Ya en(strlit "to")recipient /\
Ya u(strlit "to")recipient /\
(sender=recipient \/forall msg,Ya u(strlit "msg")msg ->Yj u msg 32=panSem.Word sender).

Definition Yb53(pay:prog 64):Prop:=
pay=DecCall(strlit "is")(dc_sh pay)(strlit "sat_word")(dc_a pay)(dc_q pay) /\
dc_q pay=DecCall(strlit "isz")(dc_sh(dc_q pay))(strlit "sat_word")(dc_a(dc_q pay))(dc_q(dc_q pay)) /\
dc_q(dc_q pay)=DecCall(strlit "os")(dc_sh(dc_q(dc_q pay)))(strlit "sat_word")(dc_a(dc_q(dc_q pay)))(dc_q(dc_q(dc_q pay))) /\
dc_q(dc_q(dc_q pay))=DecCall(strlit "osz")(dc_sh(dc_q(dc_q(dc_q pay))))(strlit "sat_word")(dc_a(dc_q(dc_q(dc_q pay))))(dc_q(dc_q(dc_q(dc_q pay)))) /\
dc_q(dc_q(dc_q(dc_q pay)))=panLang.Call(Some(Some(Local,strlit "started"),None))(strlit "generic_call")(call_args(dc_q(dc_q(dc_q(dc_q pay))))).

Lemma YbLI {F} pay root(start u m:state 64 F):
(pay=cc_pay \/ pay=Yum) ->code u=Yi ->reached root start pay u ->evaluate(pay,u)=(None,m) ->
exists en flag mid,reached root start(Yh guestFn_generic_call)en /\Yx en=Yx u /\
evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yl m=Yl mid /\
FLOOKUP(locals m)(strlit "started")=Some flag /\YDt u en.
Proof.
intros Pay C R Run.
assert(Sh:Yb53 pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1 & E2 & E3 & E4 & E5).
rewrite E1 in R,Run;destruct(YaKE _ _ _ _ _ _ _ _ C R Run)as(e1 & l1 & R1 & M1 & C1 & Run1 & -> & Slots1).
rewrite E2 in R1,Run1;destruct(YaKE _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2 & l2 & R2 & M2 & C2 & Run2 & -> & Slots2).
rewrite E3 in R2,Run2;destruct(YaKE _ _ _ _ _ _ _ _ C2 R2 Run2)as(e3 & l3 & R3 & M3 & C3 & Run3 & -> & Slots3).
rewrite E4 in R3,Run3;destruct(YaKE _ _ _ _ _ _ _ _ C3 R3 Run3)as(e4 & l4 & R4 & M4 & C4 & Run4 & -> & Slots4).
rewrite E5 in R4,Run4.
destruct(YaLZ _ _ _ e4 l4 Run4)as(b & ls & rt & flag & mid & Entry & Body & ->).
pose proof Entry as(vs & _ & Look & _);rewrite C4 in Look;apply YajO in Look;subst b.
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yx e4=Yx u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
split.
2:{ pose proof Entry as(vs' & Eval & L & _);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in *.
assert(A3:List.nth_error args 3=Some YRW \/List.nth_error args 3=Some to_target)
by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(YcRP _ _ _ _ _ _ A3 A4 Eval L)as(sender & recipient & From & To & LocalTo & Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold Ya in LocalTo;rewrite Slots4,Slots3,Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold Yj;rewrite <-(f_equal fst M4:memory e4=memory u).
apply Msg;unfold Ya;rewrite Slots4,Slots3,Slots2,Slots1 by discriminate;exact Mm. }
rewrite !YbJg by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.
End Q8v.

Module QbXO.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaE4 Q8v Qxq QY Q44 QT QU Qiu QZ Qap QaE Qgx QaM QQ QjR Qbq QN QcZ Qhz Qy8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.



Definition after_message op:=match YnY op with Dec _ _ _ q=>q|p=>p end.
Definition after_target op:=match after_message op with Dec _ _ _ q=>q|p=>p end.

Lemma paid_scan op:(op=241 \/op=242) ->
paid_chain 8(Yh(Yaz op))=Some(YnY op) /\
scanned_to(Ygx op)8(Yh(Yaz op))false=true /\
YnY op=Dec(strlit "msg")One(Yf3 112)(after_message op) /\
spine_keeps(strlit "msg")YbU(after_message op)=true.
Proof. intros[->| ->];vm_compute;repeat split;reflexivity. Qed.

Lemma Yj4R:
spine_keeps(strlit "to")YbU(after_message 241)=true /\
after_message 242=Dec(strlit "to")One YRW(after_target 242) /\
spine_keeps(strlit "to")YbU(after_target 242)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Lemma Ygpi ev:YG ev ->YaaW ev(ev+n2w 112)%w.
Proof.
intros(_ & Fit & _);change(w2n ev+280<=2965299200)in Fit.
assert(L:w2n ev+112<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split.
- intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by lia;lia.
- left;rewrite Yq by lia;lia.
Qed.

Definition Ydyg {F}(h u:state 64 F)ev:Prop:=
exists pm to,Yj h ev 112=panSem.Word pm /\Ya u(strlit "msg")pm /\
Ya u(strlit "to")to /\
(to=(ev+n2w 240)%w \/(YaaW ev(pm+n2w 32)%w ->Yj h pm 32=panSem.Word to)).

Theorem YbZL {F}(h u:state 64 F)ev op tgt:
(op=241 \/op=242) ->mapped h ->YG ev ->YD h ev ->
caller_path YbU tgt u(Yh(Yaz op))h ->
Ydyg h u ev.
Proof.
intros Op M Fr Ev Path.
destruct(paid_scan op Op)as(Cut & Scan & Sh & KeepMsg).
destruct(Yj2I ev(Ygx op)tgt u 8 _ _ h false Cut Path M Fr Ev ltac:(discriminate))
as(z & Here & Mz & Ez & Keep & Mask).
specialize(Mask Scan);rewrite Sh in Here.
destruct(YS3 _ _ _ _ _ _ _ _ Here eq_refl)as(v & Read & Rest).
destruct(Yj h ev 112)as[pm]eqn:Ptr.
assert(Cell:Yj z ev 112=panSem.Word pm)by(unfold Yj;rewrite Keep by exact(Ygpi ev Fr);exact Ptr).
rewrite(YeC z ev 112 pm Ez(Yca z ev 112 Mz Fr ltac:(lia)eq_refl)Cell)in Read.
injection Read as <-.
assert(Msg:Ya u(strlit "msg")pm)by(unfold Ya;rewrite(YaiX _ _ _ _ _ _ Rest KeepMsg);apply Ybt7).
destruct Yj4R as(KeepCall & Code & KeepCode).
destruct Op as[->| ->].
- exists pm,(ev+n2w 240)%w;refine(conj Ptr(conj Msg(conj _(or_introl eq_refl)))).
unfold Ya;rewrite(YaiX _ _ _ _ _ _ Rest KeepCall).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Mask.
- rewrite Code in Rest.
destruct(YS3 _ _ _ _ _ _ _ _ Rest eq_refl)as(rv & ReadTo & Tail).
set(x:=set_var(strlit "msg")(ValWord pm)z)in *.
assert(Key:Ya x(strlit "msg")pm)by apply Ybt7.
unfold YRW in ReadTo;cbn[eval]in ReadTo;rewrite(Ybc _ _ _ _ Key)in ReadTo.
cbn[ValWord mem_load mem_load_f]in ReadTo.
destruct(classical_dec _)in ReadTo;destruct(is_wf_shape _ _)in ReadTo;try discriminate ReadTo.
injection ReadTo as <-.
destruct(Yj z pm 32)as[to]eqn:At.
exists pm,to;refine(conj Ptr(conj Msg(conj _(or_intror _)))).
+ unfold Ya;rewrite(YaiX _ _ _ _ _ _ Tail KeepCode),Ybt7.
change(Some(Val(Yj z pm 32))=Some(ValWord to));now rewrite At.
+ intro Safe;unfold Yj in At;rewrite Keep in At by exact Safe;exact At.
Qed.
End QbXO.

Module Qfm.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJn Qs2 Qb4 Qzu Qba Qbk Qez QaU Qc8 Qah QG Qaf QJ QQ QT QN Qaz Qby QaD QeH Qau Qaj QaG Qae QdW Qph QdY Qnl QY Qht Qa6 QcF.
Open Scope N_scope.
Local Opaque evaluate.

Example prologue_requires_initialization:
Ye0 Yd6 ProofBatch0086.Qs2.YZE ProofBatch0086.Qs2.YaiN prologue=false.
Proof. vm_compute;reflexivity. Qed.







Import Qfg.
End Qfm.

Module QTX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import QJn Qfm Qht QeH QY QT Qah Qdd QU Qau Qc5 Qap Qbg QaU QaE Qaj Q97 Qba Qnl QaD Qzu Qb4 Qbk QQ QbZ Qa6 Qn5 Qab Qai Qbq Qc8 Qd7 QkG QdW Q3B QB0 QC6 Qaf Qao Qs2 QJ Qaa QN QdY QG Qaz Qby QO6.
Open Scope N_scope.

Local Abbreviation move := (Yh guestFn_move_ether).

Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
Local Lemma loaded_transfer_domains {F}(en caller:state 64 F)site args body ls rt ev msg:
mapped en ->YD en ev ->YG ev ->Yj en ev 112=panSem.Word msg ->
reached prologue en site caller ->YJ site(strlit "move_ether")args ->
QJ.entry_call caller(strlit "move_ether")args body ls rt ->
memaddrs en(msg+n2w 16)%w /\memaddrs en(msg+n2w 32)%w.
Proof.
intros M E Fr Cell At Here(vs & Args & _).
pose proof(YbMy en caller site args msg(proj1 M)At Here
(YUX en ev msg E(Yca en ev 112 M Fr ltac:(lia)eq_refl)Cell))as Msg.
rewrite(Ybwn en caller site args(proj1 M)At Here)in Args.
change(extra.OPT_MMAP(eval caller)[panLang.Load One(increment(strlit "msg")(n2w 16));
panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 16))))as[from|]eqn:A;[|discriminate].
destruct(eval caller(panLang.Load One(increment(strlit "msg")(n2w 32))))as[to|]eqn:B;[|discriminate].
rewrite(proj2 M),<-(proj2(path_mapped _ _ _ _ M At));split;
[exact(YaO9 caller _ _ from(Ybc _ _ _ _ Msg)A)
|exact(YaO9 caller _ _ to(Ybc _ _ _ _ Msg)B)].
Qed.

 
Definition YcYI {F}(en:state 64 F)msg:=exists bs pl rows n bo arr tx log builder anchor fence first sender recipient,
Ybu en bs pl rows n bo arr tx log builder anchor fence first /\
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) /\
Yj en msg 16=panSem.Word sender /\Yj en msg 32=panSem.Word recipient /\
YcL bs sender /\YcL bs recipient.

Theorem Ygri input ctxt s0 k lower en r fin ev msg:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->
YD en ev ->YG ev ->Yj en ev 112=panSem.Word msg ->YcYI en msg ->
forall a,scratchStart<=w2n a ->YdS(w2n a)(globals en) ->Yw2 en a.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg(bs & pl & rows & n & bo & arr & tx & log & builder & anchor & fence & first
& sender & recipient & Live & Journal & From & To & SR & RR)
a High Cursor.

assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good Qfm.prologue_requires_initialization Pro)as(q & st & Q & Init & Path).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h & old & fresh & warm & Ptr & _ & Limit & Positive & Tx & Fence & Fits & Bound & B & T & _).
destruct(YCZ input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j & AfterKey & BeforeTx & J).
destruct journal_globals_fixed as((JStable & JK) & (CapStable & CK)).
rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as <-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block & BG & Key).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as <-.
destruct initialized_tail_checked as(_ & _ & _ & _ & Stable & Keeps & _).
destruct(YIw input ctxt s0 k st D Init)as(buf & _ & block' & table & B' & _ & Sponge & _).
rewrite BG in B';injection B' as <-.
destruct(YBd start st M(Yad _ _ _ D)Init)as(buf' & log' & stop & (_ & JJ & Cap & _) & _).
assert(Above:w2n block+80<=w2n(YE block))by(apply YlI;lia).
assert(Order:Yah block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yam _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yam _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbC)))by(rewrite(proj2(Yam _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(Y8B en s site args body ls rt ev msg sender recipient Me Visit Here Ev
(Yca en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> & Same & Sender & Recipient).
destruct(YcG s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)
ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in *.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(Yn _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yeb en m block pl rows n bo arr tx j builder anchor fence first Same Dom
(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya4 _ _ _ _ _ _ _ _ Move Whole Run)).
assert(Witness:YQ3 move m a).
{ intros u y rv Seen Exit;pose proof(Yn _ _ _ _ _ _ Move Seen)as Read.
exact(Yahv input ctxt s0 k en u y rv a lower D U P
(N.le_trans _ _ _ Cut(Ya4 _ _ _ _ _ _ _ _ Read Whole Exit))Pro Read High Cursor Exit). }
exact(proj2(YgaR input ctxt s0 k m t v lower a block pl rows n bo arr tx j builder anchor fence first
sender recipient D At Initial U P Run Time Sponge Sender Recipient SR RR Order ltac:(rewrite G;exact Buf)Before BeforeTx
ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)High Witness)).
Qed.
End QTX.

Module QcGg.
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
Import QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qar.
Import QuV Qr3.
Import QrK Qbd QaI Qj8 QY.
 
Definition YdZS {F}(s:state 64 F)log address p:Prop:=
(exists nodes next i width,Yaj s address 40 nodes /\Yaj s address 64 next /\
Yaj s address 0 width /\0<w2n i<w2n next /\Yfa s nodes i 24(width*n2w 8)%w /\Yfa s nodes i 8 p) \/
(exists count i,FLOOKUP(globals s)journal_key=Some(ValWord count) /\w2n i<w2n count /\
(Yj s(YgA log i)0=Word p \/
(Yj s(YgA log i)0=Word address /\Yj s(YgA log i)16<>Word(n2w 0) /\
Yj s(YgA log i)24=Word p))).

Lemma YkE7(all:list table_instance)(P:word 64->Prop):
exists selected,forall r,List.In r selected <->List.In r all /\P(Yv r).
Proof.
induction all as[|a rest(xs & Spec)].
- exists[];cbn;tauto.
- destruct(classic(P(Yv a)))as[A|A].
+ exists(a::xs);intro r;cbn;rewrite Spec;split;[intros[<-|H];tauto|tauto].
+ exists xs;intro r;rewrite Spec;cbn;split;[tauto|intros([<-|H] & J);tauto].
Qed.

Lemma YffK(rows:list table_instance)(P:word 64->Prop):
exists small,(forall r,List.In r small ->List.In r rows) /\
forall p,YfM small p <->YfM rows p /\P p.
Proof.
destruct(YkE7 rows P)as(xs & Spec).
exists xs;split;[intros r I;exact(proj1(proj1(Spec r)I))|].
intro p;split.
- intros(q & I & E & W);apply Spec in I as(J & K);split;[exists q;auto|now rewrite <-E].
- intros((q & I & E & W) & K);exists q;split;[apply Spec;split;[exact I|now rewrite E]|auto].
Qed.

Theorem Ykjw {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior:
YqY s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->
exists small,YqY s bs pl rows n bo arr tx floor log kbuf address builder msg fence first small /\
forall p,YfM small p <->YfM prior p /\YdZS s log address p.
Proof.
intros(rn & L & N & Cap & (hp & outer & registry & Eq & Low & A & Tx & Ret & Keys & Inner) & Hist & Rt & O & Ext & Cv).
destruct(YffK registry(YdZS s log address))as(small & Sub & Spec).
assert(S:forall p,YfM small p <->YfM prior p /\YdZS s log address p).
{ intro p;rewrite Spec,Eq;tauto. }
exists small;split;[|exact S].
exists rn,L;refine(conj N(conj Cap(conj _(conj _(conj Rt(conj O(conj Ext _))))))).
- exists hp,outer,small;refine(conj(fun _=>iff_refl _) (conj Low(conj A(conj _(conj _(conj Keys _)))))).
+ destruct Tx as(Ts & Slot & Base & Al & H & Max & J & C & (Tr & Bound & Good & Apart) & nodes & next & Ns & Nx & Term).
refine(conj Ts(conj Slot(conj Base(conj Al(conj H(conj Max(conj J(conj C(conj _ _))))))))).
* split;[exact Tr|split;[exact Bound|split]].
-- intros r I;exact(Good r(Sub r I)).
-- intros r q I K;exact(Apart r q(Sub r I)(Sub q K)).
* exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i p I Tag Val;apply Spec;split;[exact(Term i p I Tag Val)|left].
destruct Tr as((_ & _ & _ & _ & _ & _ & _ & _ & pos & nxt & live & slots & (_ & _ & _ & _ & _ & Width & _) & _) & _).
rewrite <-A;exists nodes,next,i,(n2w(Yas outer));auto 9.
+ intros i I Target Nonzero.
destruct(Ret i I Target Nonzero)as(p & P & Reg);exists p;split;[exact P|apply Spec;split;[exact Reg|right]].
exists rn,i;split;[exact N|split;[exact I|right;rewrite <-A;auto]].
+ intros r I;exact(Inner r(Sub r I)).
- intros i I;destruct(Hist i I)as(t & k & v & T & K & V & Known).
exists t,k,v;refine(conj T(conj K(conj V _))).
destruct Known as[H|[H|H]];[now left|right;now left|right;right].
apply S;split;[exact H|right;exists rn,i;auto].
- intros p Reg;exact(Cv p(proj1(proj1(S p)Reg))).
Qed.
End QcGg.

Module QbXP.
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
Import QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qar.
Import QuV Qr3.
Import QrK Qbd QaI Qj8 QY.
Import QcGg QbW.
 
Theorem YdBt {F}(s:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior other:
YqY s bs pl rows n bo arr tx floor log kbuf address builder msg fence first prior ->
YqY s bs pl rows n bo arr tx floor log kbuf address builder msg fence first other ->
exists small,YqY s bs pl rows n bo arr tx floor log kbuf address builder msg fence first small /\
forall p,YfM small p <->YfM prior p /\YfM other p.
Proof.
intros(rn & L & N & Cap & (hp & outer & registry & Eq & Low & A & Tx & Ret & Keys & Inner) & Hist & Rt & O & Ext & Cv).
intros(rn2 & L2 & N2 & _ & (hp2 & outer2 & registry2 & Eq2 & _ & A2 & Tx2 & Ret2 & _) & Hist2 & _).
rewrite N in N2;injection N2 as <-.
destruct Tx2 as(_ & _ & _ & _ & _ & _ & _ & _ & (Tr2 & _) & nodes2 & next2 & Ns2 & Nx2 & Term2).
pose proof Tx as(_ & _ & _ & _ & _ & _ & _ & _ & (Tr1 & _) & _).
destruct(Ya6 s hp hp2 outer outer2(proj1 Tr1) (proj1 Tr2)ltac:(congruence)).
destruct(YffK registry(YfM other))as(small & Sub & Spec).
assert(S:forall p,YfM small p <->YfM prior p /\YfM other p).
{ intro p;rewrite Spec,Eq;tauto. }
exists small;split;[|exact S].
exists rn,L;refine(conj N(conj Cap(conj _(conj _(conj Rt(conj O(conj Ext _))))))).
- exists hp,outer,small;refine(conj(fun _=>iff_refl _) (conj Low(conj A(conj _(conj _(conj Keys _)))))).
+ destruct Tx as(Ts & Slot & Base & Al & H & Max & J & C & (Tr & Bound & Good & Apart) & nodes & next & Ns & Nx & Term).
refine(conj Ts(conj Slot(conj Base(conj Al(conj H(conj Max(conj J(conj C(conj _ _))))))))).
* split;[exact Tr|split;[exact Bound|split]].
-- intros r I;exact(Good r(Sub r I)).
-- intros r q I K;exact(Apart r q(Sub r I)(Sub q K)).
* exists nodes,next;split;[exact Ns|split;[exact Nx|]].
intros i p I Tag Val;apply Spec;split;[exact(Term i p I Tag Val)|].
destruct Ns as[_ Ns],Ns2 as[_ Ns2],Nx as[_ Nx],Nx2 as[_ Nx2].
rewrite Ns in Ns2;injection Ns2 as <-.
rewrite Nx in Nx2;injection Nx2 as <-.
apply(proj1(Eq2 p));exact(Term2 i p I Tag Val).
+ intros i I Target Nonzero.
destruct(Ret i I Target Nonzero)as(p & P & Reg);exists p;split;[exact P|apply Spec;split;[exact Reg|]].
destruct(Ret2 i I Target Nonzero)as(q & Q & Reg2).
rewrite P in Q;injection Q as <-;apply Eq2;exact Reg2.
+ intros r I;exact(Inner r(Sub r I)).
- intros i I;destruct(Hist i I)as(t & k & v & T & K & V & Known).
exists t,k,v;refine(conj T(conj K(conj V _))).
destruct Known as[H|[H|H]];[now left|right;now left|].
destruct(Hist2 i I)as(q & k2 & v2 & T2 & _ & _ & Known2).
rewrite T in T2;injection T2 as <-.
destruct Known2 as[J|[J|J]];[now left|right;now left|right;right;apply S;auto].
- intros p Reg;exact(Cv p(proj1(proj1(S p)Reg))).
Qed.
End QbXP.

Module Qb3i.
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
Import QT QN QU Qak QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 Qfi QG9 QaP Qa0 QaJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Import QZ Q7k Qfe Qae Qad.
Import QcE QbfM Qyl Qnr Qbo.
Import alignment.
Import QbJm Qm4 Qgf Qhk QaG QdX Ql3 Qcf Qbq.

Import QR5 QbNw Q6d QcJ.
Import Qmj QbSg QbW3 QJ QaC Qdr QT7.
Import QRe Qet QbQ QUq QahF QbSf Q7k.
Import QQd QdL Qee QaL Qar QgR.
Import Qb9L.
Import Qamb Qbt0 QaJM QbM Q9R Qtj Qas QbC QlT QfG Qeu QtA.
Definition YaMp {F}(s:state 64 F)ev(fence:word 64):=
Yj s ev 216=Word(n2w 0) \/w2n fence<=w2n(theWord(Yj s ev 144)).

Lemma Yfuc {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
YxA s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yn7,s)=(None,t) ->
YaMp s ev fence ->
(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) /\
FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") /\
(forall flag,FLOOKUP(globals t)(Yae flag)=FLOOKUP(globals s)(Yae flag)) /\
YaMp t ev fence.
Proof.
intros M Fr(Stack & Ix)Valid Run Floor;pose proof Stack as(Ev & Cur & (empty & Empty) & Pl).
pose proof Fr as(Low & Roof & _);change(w2n ev+280<=2965299200)in Roof.
destruct(Yad9 s t M Run)as(len & Len & Limit).
assert(Fit:w2n len+32<dimword 64)by(change(w2n len<=33806089704+31)in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(YzW s _ _ _ _ _ _ _ _ _ _ _ _ Ix)as(hp & old & fresh & warm & L).
pose proof(proj1 L)as(Ptr & Al & Hi & _ & _ & FM & MF & FH & _).
assert(Sep:forall a,w2n a+8<=w2n fence ->forall j,List.In j[144;152;216] ->a<>(ev+n2w j)%w).
{ intros a A j J;apply Ypy;[exact Fr|destruct J as[<-|[<-|[<-|[]]]];lia|change(w2n hp<=scratchStart)in Hi;lia]. }
destruct(decide(len=n2w 0))as[->|NZ].
- destruct(Yaiu s t ev empty(proj1 M)Len Ev Empty Run)as(Gl & Keep).
split;[intros a Bound;apply Keep,Sep;lia|rewrite Gl;split;[reflexivity|split;[auto|left;exact(Yhs1 s t ev(proj1 M)Ev Len Run)]]].
- destruct(Yj s ev 216)as[cap]eqn:Capacity.
pose proof(YQ0 s ev 216 cap M Fr Ev ltac:(cbn;auto)Capacity)as Cap.
destruct(N.lt_ge_cases(w2n cap)(w2n len))as[Grow|Within].
+ destruct(YacS s t ev hp len cap(proj1 M)Ev Ptr Hi Low ltac:(change(dimword 64)with 18446744073709551616;lia)Len Cap Grow Fit Run)as(Keys & Span & Dst & _ & _ & Keep).
split;[intros a Bound;apply Keep;[left;lia|apply Sep;lia]|].
split;[now rewrite Keys,FLOOKUP_UPDATE|split;[intros[];now rewrite Keys,FLOOKUP_UPDATE|]].
right;rewrite Dst;change(w2n fence<=w2n hp);lia.
+ destruct(YcES _ _ _ _ _ _ _ _ _ _ _ _ _ _ Valid len cap Len Capacity NZ Within)as(hp2 & old2 & fresh2 & warm2 & dst & cap' & Layout & Dst & Cap' & Bound & Disj).
rewrite Capacity in Cap';injection Cap' as <-;pose proof(proj1 Layout)as(Ptr2 & _ & Hi2 & _).
unfold Yo in Ptr,Ptr2;rewrite Ptr in Ptr2;injection Ptr2 as <-.
destruct(YaQ YI Yn7 s)as(k & W).
destruct(YczH s t ev dst cap len k(proj1 M)Ev Len Cap(YQ0 s ev 144 dst M Fr Ev ltac:(cbn;auto)Dst)NZ Within Fit ltac:(pose proof(w2n_lt hp);change(w2n hp<=scratchStart)in Hi;lia)Run W)as(_ & Keys & _ & Keep).
assert(Lower:w2n fence<=w2n dst).
{ destruct Floor as[Zero|Ord];[rewrite Capacity in Zero;injection Zero as ->;change(w2n len<=0)in Within;exfalso;apply NZ;rewrite <-(n2w_w2n len);f_equal;lia|rewrite Dst in Ord;exact Ord]. }
split;[intros a B;apply Keep;[left;lia|apply(Sep a B);cbn;auto]|].
split;[apply Keys|split;[intro;apply Keys|]].
right;unfold Yj;rewrite Keep.
* unfold Yj in Dst;rewrite Dst;exact Lower.
* right;change(w2n hp<=scratchStart)in Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
* intro E;apply WORD_EQ_ADD_LCANCEL in E;discriminate.
Qed.

Import QaA Qaq.
Theorem Yfub {F}(head s t:state 64 F)ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->YG ev ->Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
YxA s ev bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yn7,s)=(None,t) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
YaMp s ev fence ->G s ->G t /\YaMp t ev fence.
Proof.
intros builder G M Fr Ix Valid Run Pl Bo Floor(Inv & (Warm & Fields) & Old).
destruct(Yfuc s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run Floor)
as(Early & Accounts & Names & FT).
destruct(YgVl s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)
as(_ & (hp & old & fresh & warm & Lay & LK)).
destruct(YaZk s t ev rec bs pl rows n bo arr tx log builder msg fence first M Fr Ix Valid Run)
as(hs & top & Hs & Hst & Al & Span & BG & TG).
destruct(evaluate_invariants _ _ _ _ Run)as(D & _ & B & _).
pose proof(proj1 Lay)as(H & _ & _ & _ & Tx & _ & MF & _).
assert(hs=hp)by(unfold Yo in H,Hs;rewrite H in Hs;now injection Hs);subst hs.
split;[|exact FT].
split.
- exact(YbbD s t bs pl rows n bo arr tx log buf cell dir msg fence first floor
(Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop)hp top old fresh warm
M Inv(proj1 Lay)Hst Al Span BG TG Accounts Names D B Early LK).
- pose proof(w2n_lt fence);pose proof(w2n_lt first).
split.
+ split.
* apply(YqU s t msg ltac:(lia));[intros a C;apply LK;right;right;left;exact C|exact Warm].
* apply(Yhg s t tx Fields);intros spec I;pose proof(YBv spec I).
unfold Yj;apply Early;rewrite Yq by lia;lia.
+ intros a E;rewrite <- (Old a E);apply Early.
destruct E as[[<-|[<-|[<-|[<-|[]]]]]|[L _]];try rewrite Yq by lia;lia.
Qed.


Import QBl Qqk QwA Qbr QBk QuS Qni.
Theorem YftW {F}(head s t:state 64 F)p ev rec r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
(p=Yy8 \/p=YtA) ->mapped s ->YG ev ->
Yd0 s ev rec bs pl rows n bo arr tx log builder msg fence first ->
YxA s ev bs pl rows n bo arr tx log builder msg fence first ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
YaMp s ev fence ->G s ->evaluate(p,s)=(r,t) ->
(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->G t.
Proof.
intros builder G Q M Fr Ix Valid Pl Bo Floor Inv Run Flow.
assert(Shape:p=Seq Yn7(Yyo p))by(destruct Q as[->| ->];reflexivity).
rewrite Shape in Run at 1.
destruct(YoZ Yn7(Yyo p)s t r ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(u & SetData & Push).
destruct(Yfub head s u ev rec bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Fr Ix Valid SetData Pl Bo Floor Inv)as(GU & _).
pose proof(YP _ _ _ _ SetData M)as Mu.
destruct(Yatn s u ev rec _ _ _ _ _ _ _ _ _ _ _ _ M Fr Ix Valid SetData)as(Iu & Vu).
assert(Flow':YaU r)by(destruct Flow as[->|(exn & ->)];[exact Logic.I|reflexivity]).
destruct(Ysx(Yyo p)u t ev rec 1 r(Ya6q p Q)
Mu Fr(proj1 Iu)Push Flow')as(_ & Keys & Low).
destruct(evaluate_invariants _ _ _ _ Push)as(D & _ & B & _).
apply(YuC head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t Mu D B);[| |exact Low|exact GU].
- intros k In;apply Keys;apply in_or_app;now right.
- exact(YbD(Yae true)_(Ybw _ 8)(Yyo p)
ltac:(destruct Q as[->| ->];vm_compute;reflexivity)u t _(proj1 Mu)Push).
Qed.
End Qb3i.

Module Qb3j.
Import QaA.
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
Import QT QN QU Qak QoZ QY QaF Qav Qap QaE Qam QaY QQ Qay QaH Qee Qbc QfZ Qkr Qah Qa2 Qfi QG9 QaP Qa0 QaJ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import asm.
Import QdG QaX Q9c Qn9 Qk9 Qak QG9 Qat QcZ QsO.
Import QZ Q7k Qfe Qae Qad.
Import QcE QbfM Qyl Qnr Qbo.
Import alignment.
Import QbJm Qm4 Qgf Qhk QaG QdX Ql3 Qcf Qbq.

Import QR5 QbNw Q6d QcJ.
Import Qmj QbSg QbW3 QJ QaC Qdr QT7.
Import QRe Qet QbQ QUq QahF QbSf Q7k.
Import QQd QdL Qee QaL Qar QgR.
Import Qb9L.
Import Qamb Qbt0 QaJM QbM Q9R Qtj Qas QbC QlT QfG Qeu QtA.

Import Qpb QV2 Qb3i Qb2V Qqk QwA Qbr QgW Qcj QWy QBk QuS Qcd.
Theorem YftM {F}(head s u t:state 64 F)child parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in

Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->
mapped u ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->
YxA u parent bs pl rows n bo arr tx log builder msg fence first ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
YaMp u parent fence ->G u ->
evaluate(Yji,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->G t.
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Pl Bo Floor(Inv & Ord)Run Flow.
pose proof View as View';injection View' as Mem Dom Be.
rewrite failed_message_code in Run.
destruct(YoZ Yht _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Run Flow)as(a & Roll & After).
destruct(YaQ YI Yht u)as(k & W).
destruct(Yat6 s u a child parent previous k bs pl rows n bo arr tx log builder msg fence first
Joint Ch Fr Low Gap Parent M Name Active Buf Valid View Roll W)as(_ & Ja & Ia & Va & High & _).
pose proof(YP _ _ _ _ Roll M)as Ma.
destruct(YoZ YS6 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 Ma)After Flow)as(b & Merge & Next).
destruct(YoZ Yo2 _ _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Merge)(proj1 Ma))Next Flow)as(c & Refund & End).
assert(Account:evaluate(Ynh,a)=(None,c)).
{ unfold Ynh;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Merge;exact Refund. }
pose proof(Ya39 a c parent previous None _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr Ia Account)as Ic.
pose proof(Ya1K a c None parent _ _ _ _ _ _ _ _ _ _ _ _ Ma Fr(proj1(proj1 Ia))Va Account)as Vc.
pose proof(YP _ _ _ _ Account Ma)as Mc.
pose proof(proj1(proj1 Ia))as Act.

assert(FC:YaMp c parent fence).
{ pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof.
assert(Keep:forall i,i=144 \/i=216 ->Yj c parent i=Yj u parent i).
{ intros i I;unfold Yj;rewrite(YKC a c parent None(proj1 Ma)Act Account).
- rewrite High;[now rewrite Mem|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros j J Eq;apply WORD_EQ_ADD_LCANCEL in Eq.
destruct I as[->| ->];destruct J as[<-|[<-|[<-|[<-|[]]]]];discriminate. }
unfold YaMp;rewrite(Keep 144 ltac:(tauto)),(Keep 216 ltac:(tauto));exact Floor. }
destruct Joint as(_ & (ev & rec & x & y & Fc & _ & _ & (Ev & _) & _ & (bound & Rows) & Links) & _).
unfold YD in Ev,Ch;rewrite Ch in Ev;injection Ev as <-.
assert(Ru:YeH u bound child x y).
{ destruct Rows as(A & B & Wa & Wb & Ra & Rb & Sep).
unfold YeH;rewrite Mem;exact(conj A(conj B(conj Wa(conj Wb
(conj(Yhs s u bound x Mem Dom Be Ra)(conj(Yhs s u bound y Mem Dom Be Rb)Sep)))))). }
destruct(Yfue head u a child bs pl rows n bo arr tx log buf cell dir msg fence first floor
(Yag(YR bs pl rows n bo arr tx log builder fence first)packet stop)bound x y
M Name(fun _ _ W=>or_introl W)Inv Ord Ru(Ym7 s u child msg Mem Links)Fc Roll)
as(Ta & Oa & _).
pose proof(YftL head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
a c parent None Ma Act Fr Account(conj Ta Oa))as GC.
exact(YftW head c t Yy8 parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
(or_introl eq_refl)Mc Fr Ic Vc Pl Bo FC GC End Flow).
Qed.
End Qb3j.

Module QcsX.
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
Import QN QU Qap QQ QJ QZ QaE QaL QbU Qqk Qcj Qpb Qm4 QbQ Qa2 QuS QQ9 QbV Qbw Qb3j Qtj Qvk Qni QbM Qas.
Open Scope N_scope.
Local Opaque Yi evaluate.
Theorem YhHT {F}(head s u t:state 64 F)child parent previous rec r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in

Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->
mapped u ->Ya u(strlit "child")child ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->
holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->
G u ->
evaluate(Yji,u)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->G t.
Proof.
intros builder G Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Run Flow.
pose proof View as V;injection V as Mem Dom Be.
assert(Su:holds(suspended_output parent rec)(memory u))by(now rewrite Mem).
exact(YftM head s u t child parent previous r bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint Ch Fr Low Gap Parent M Name Active Buf(YheC u parent rec _ _ _ _ _ _ _ _ _ _ _ _ Su)
View Pl Bo(or_introl(proj1 Su))Gu Run Flow).
Qed.
Section Suffix.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YrJ)(Yae true::Yie)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YiF)(Yae true::Yie)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhHM(s t:state 64 F)hi:
mapped s ->hi+32<dimword 64 ->Ywl s scratchStart hi ->
evaluate(YrJ,s)=(None,t) ->G s ->G t.
Proof.
intros M End Range Run Gi.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
pose proof(Yao7 s t scratchStart hi(proj1 M)End Range Run)as K.
assert(Keys:forall k,List.In k(Yae true::Yie) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))copy_registered _ Kk)s t _(proj1 M)Run). }
eapply YuC;[exact M|exact Dom|exact Be|intros;apply Keys;now right|apply Keys;now left|intros;apply K;now left|exact Gi].
Qed.
Local Example release_writes_checked:YoO YiF=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yft8(s t:state 64 F) (ev:word 64)r:
mapped s ->YG ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
evaluate(YiF,s)=(r,t) ->G s ->G t.
Proof.
intros M Fe Ev Run Gi.
pose proof Fe as(Pf & Roof & _);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Be & _).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:YeI YiF s a).
{ destruct Y8O as(Calls & Glob & Body).
apply(YAI _ _ _ _ _ _(proj1 M)Ev(Yyb _ _ Glob)(YvH _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YgH YiF s a(proj1 M)Safe(YiF,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k(Yae true::Yie) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbD _ _(Ybw _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }

eapply YuC;[exact M|exact Dom|exact Be|intros;apply Keys;now right|apply Keys;now left|intros;apply HK;lia|exact Gi].
Qed.
End Suffix.

Import Qow QJ8 Qm5 QcE Qyl QwA QyE Qbr Qah Qce Qoj QaE.
Import Qb3i QBk QwM Q8r QY.
Section Dispatch.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let Good:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Lemma YhHH root(start s t:state 64 F)kind r hi:
mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YdO s ->
hi+32<dimword 64 ->
(forall p u o,(p=Yji \/ p=YkE) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->Ywl u scratchStart hi)) ->
evaluate(YiG,s)=(r,t) ->(r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->
Good t.
Proof.
intros M K NC At End Arms Run Flow.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence ||reflexivity. }
unfold YiG in Run;apply(YaHL _ _ _ _ _ _ G)in Run.
pose proof(YaG7 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in * end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\
(o=None ->Ywl u scratchStart hi)).
{ intros u o Pick OK;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn & ->)];discriminate Pick];
pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm;[apply(Arms Yji u o(or_introl eq_refl)Arm Pick OK)|apply(Arms YkE u o(or_intror eq_refl)Arm Pick OK)]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as <- <-;exact(proj1(Transfer u(Some q)Pick Flow)).

- destruct(Transfer u None Pick(or_introl eq_refl))as(Gu & Imp).
destruct Flow as[->|(exn & ->)].
+ exact(YhHM head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t hi
(YP _ _ _ _ Pick M)End(Imp eq_refl)Run Gu).
+ exfalso;exact(YlY YrJ ltac:(unfold YlJ;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run).
Qed.


Theorem YhH9 root(start s t:state 64 F)kind ev r hi:
mapped s ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached root start YdO s ->
YG ev ->YD s ev ->hi+32<dimword 64 ->
(forall p u o,(p=Yji \/ p=YkE) ->reached root start p s ->
evaluate(p,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->
Good u /\(o=None ->Ywl u scratchStart hi)) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(YdO,s)=(Some r,t) ->Good t.
Proof.
intros M K NC At Fr Act End Arms Flow Run.
pose proof(fun u o=>YhHH root start s u kind o hi M K NC At End Arms)as Keep.
change(evaluate(Seq YiG YiF,s)=(Some r,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YiG,s))as[[q|]u]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv & ->)|(exn & ->)].
+ exfalso;exact(Yih YiG eq_refl _ _ _ Prefix).
+ exact(Keep t _ Prefix(or_intror(ex_intro _ exn eq_refl))).
- pose proof(YP _ _ _ _ Prefix M)as Mu.

assert(Ev:YD u ev).
{ unfold YD;rewrite(Yao _ _(proj1 active_writer_table)(YiG,s)(proj1 M)dispatch_before_release_check None u Prefix);exact Act. }
exact(Yft8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u t ev _
Mu Fr Ev Run(Keep u None Prefix(or_introl eq_refl))).
Qed.



 
Theorem YhID root(start s u t:state 64 F)kind child parent previous rec r hi:
let builder:=BuilderKeyBuffer buf in
Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->
mapped u ->Ya u(strlit "child")child ->YD u parent ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Good u ->
Ya u(strlit "kind")kind ->kind<>n2w 2 ->reached root start YdO u ->
hi+32<dimword 64 ->
(forall p v,(p=Yji \/p=YkE) ->reached root start p u ->
evaluate(p,u)=(None,v) ->Ywl v scratchStart hi) ->
(forall c,reached root start Yc0 u ->evaluate(Yc0,u)=(None,c) ->
Good c /\Yd0 c parent previous bs pl rows n bo arr tx log builder msg fence first /\
parent_fields u c parent) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(YdO,u)=(Some r,t) ->Good t.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range Merge Flow Run.
apply(YhH9 root start u t kind parent r hi M K NC At Fr Ev High);[|exact Flow|exact Run].
intros p v o Which Site Arm OK;split;[|intros ->;exact(Range p v Which Site Arm)].
destruct Which as[->| ->].
- exact(YhHT head s u v child parent previous rec o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
Joint Ch Fr Low Gap Parent M Name Active Buf SO View Pl Bo Gu Arm OK).
- unfold YkE in Arm,Site.
destruct(YoZ Yc0 YtA _ _ _ ltac:(apply YlY;unfold YlJ;cbn[List.In];tauto) (proj1 M)Arm OK)as(c & Succ & End).
destruct(Merge c(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))Succ)as(Gc & Ic & Fields).
injection View as Mem Dom Be.
assert(Zero:Yj c parent 216=Word(n2w 0)).
{ rewrite Fields by(unfold Yzi;cbn;tauto).
unfold Yj;rewrite Mem;exact(proj1 SO). }
exact(YftW head c v YtA parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
(or_intror eq_refl) (YP _ _ _ _ Succ M)Fr Ic(or_introl Zero)Pl Bo(or_introl Zero)Gc End OK).
Qed.
End Dispatch.
End QcsX.

Module QabO.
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
Import QN QT QQ QaO QU QZ QY Qm4 QaE QdL QaL Qap QQd Qbev QaxV QKb Qm5 Q8r QbaU Q9B QxN QP2 Qa2 Qbt0 QbM Qtj Qas QlT Qeu QtA QwM.
Open Scope N_scope.
Local Opaque Yi evaluate.
 
Definition YaiM bs tx msg items parent(fence:word 64):footprint:=
fun a=>YbvN bs tx msg items parent a \/w2n a+8<=w2n fence.

Local Example success_builder_keys:forallb(fun k=>call_global_check k(preserves_key k 12)Yc0)
[strlit "bal_accounts";Yae false;Yae true]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem Yafc {F}(head s t:state 64 F)child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop:
let builder:=BuilderKeyBuffer buf in
let G:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in
mapped s ->YG parent ->w2n child+280<=w2n parent ->Ya s(strlit "child")child ->
Yd0 s parent previous bs pl rows n bo arr tx log builder msg fence first ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->G s ->
(forall hp old fresh warm,YUE s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=YaiM bs tx msg((old++fresh)++warm)parent fence in
Yiy s parent P /\Yuh s P) ->
evaluate(Yc0,s)=(None,t) ->
G t /\Yd0 t parent previous bs pl rows n bo arr tx log builder msg fence first /\parent_fields s t parent.
Proof.
intros builder G M Fr Gap Ch(Stack & Handles)Pl Bo(Inv & (Warm & Fields0) & Old)Sites E.
destruct(YzW s _ _ _ _ _ _ _ _ _ _ _ _ Handles)as(hp & old & fresh & warm & L).
destruct(Sites hp old fresh warm L)as(Own & Union).
pose proof(proj1 L)as Layout;pose proof Layout as(Ptr & Al & Limit & _ & Tx & FM & MF & FH & _).
destruct(YabK s t hp M Ptr Al Limit E)as(top & P & A & Span).
pose proof(YbRa s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr)as Apart.
set(R:=YaiM bs tx msg((old++fresh)++warm)parent fence).
assert(Band:forall a,R a ->w2n a+8<=w2n hp \/w2n parent<=w2n a).
{ intros a[B|B];[exact(YbvM s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm parent Layout Fr a B)|left;lia]. }
assert(Away:forall a,R a ->YzZ parent a /\a<>(parent+n2w 96)%w).
{ intros a[[Read| ->]|Low].
- exact(Apart a Read).
- split;[intros i I Eq|intro Eq];apply WORD_EQ_ADD_LCANCEL in Eq;try destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate.
- pose proof Fr as(Pf & Roof & _).
change(w2n parent+280<=2965299200)in Roof;change(scratchStart<=w2n parent)in Pf.
change(w2n hp<=scratchStart)in Limit.
assert(Off:forall i,i<=192 ->a<>(parent+n2w i)%w).
{ intros i Bound Eq;rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[intros i I;apply Off;cbn in I;intuition lia|apply Off;lia]. }
pose proof(YbzN s t parent child hp R M Fr Gap(proj1 Stack)Ch Ptr Limit Band(or_introl(or_intror eq_refl))Away Own Union E)as All.
assert(Early:forall a,w2n a+8<=w2n fence ->memory t a=memory s a)by(intros;apply All;now right).
assert(Keep:forall a,YdbM bs tx msg((old++fresh)++warm)parent a ->memory t a=memory s a)by(intros a Read;apply All;left;now left).
assert(Fields:forall i,List.In i Yzi ->Yj t parent i=Yj s parent i)by(intros i I;apply Keep;right;exists i;auto).
pose proof(fun key I=>YbRb s t None key I(proj1 M)E)as Keys.
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).

assert(LK:forall a,YhQ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a)by(intros;apply Keep;now left).
assert(KB:forall k,List.In k[strlit "bal_accounts";Yae false;Yae true] ->
FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;exact(YbD _ _(Ybw _ 12)_((proj1(forallb_forall _ _))success_builder_keys _ I)s t _(proj1 M)E). }
assert(New:YUE t bs pl rows n bo arr tx log builder msg fence first top old fresh warm).
{ apply(YbsN s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm L P A Span);try assumption;apply Keys;cbn;auto. }
split.
- split.
+ eapply(YbbD s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp top old fresh warm M Inv Layout P A Span);
try assumption;[apply Keys;cbn;auto|apply Keys;cbn;auto|apply KB;now left|intro b;apply KB;destruct b;cbn;auto].
+ pose proof(w2n_lt fence);pose proof(w2n_lt first).
split.
* split.
-- apply(YqU s t msg ltac:(lia));[intros a C;apply LK;right;right;left;exact C|exact Warm].
-- apply(Yhg s t tx Fields0);intros spec I;pose proof(YBv spec I).
unfold Yj;apply Early;rewrite Yq by lia;lia.
* intros a D;rewrite <- (Old a D);apply Early.
destruct D as[[<-|[<-|[<-|[<-|[]]]]]|[Lword _]];try rewrite Yq by lia;lia.
- split;[split;[|exact(proj2 New)]|exact Fields].
destruct Stack as(Ev & Cur & (e & Empty) & base & h & cap & fp & stackTop & Facts).
split;[unfold YD;rewrite(Keys(strlit "ev")ltac:(cbn;auto));exact Ev|split;[rewrite(Keys(strlit "cur_cont")ltac:(cbn;auto));exact Cur|split;[exists e;rewrite(Keys(strlit "evm_empty")ltac:(cbn;auto 8));exact Empty|]]].
exists base,h,cap,fp,stackTop;rewrite(Fields 8 ltac:(cbn;auto)),(Fields 16 ltac:(cbn;auto)),(Fields 232 ltac:(cbn;auto 10)),(Keys(strlit "scratch_ptr")ltac:(cbn;auto 10)),(Keys(strlit "frame_mem_ptr")ltac:(cbn;auto 10));exact Facts.
Qed.

Import QcsX Qqk QJ Qpb Qcj QbQ Qvk QaL Qow QQ9 QwA Qbr.
Section Dispatch.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop:word 64).
Let Good:=Ybq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Theorem YhIe root(start s u t:state 64 F)kind child parent previous rec r hi:
let builder:=BuilderKeyBuffer buf in
Yez bs pl rows n bo arr tx log builder msg fence first s ->YD s child ->
YG parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->
Ybf s parent msg ->
mapped u ->Ya u(strlit "child")child ->YD u parent ->
Yd0 u parent previous bs pl rows n bo arr tx log builder msg fence first ->
Yab u parent ->holds(suspended_output parent rec)(memory s) ->
(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s) ->
w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Good u ->
Ya u(strlit "kind")kind ->kind<>n2w 2 ->reached root start YdO u ->
hi+32<dimword 64 ->
(forall p v,(p=Yji \/p=YkE) ->reached root start p u ->
evaluate(p,u)=(None,v) ->Ywl v scratchStart hi) ->

w2n child+280<=w2n parent ->
(forall hp old fresh warm,YUE u bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ->
let P:=YaiM bs tx msg((old++fresh)++warm)parent fence in
Yiy u parent P /\Yuh u P) ->
((exists rv,r=panSem.Return rv) \/ (exists exn,r=Exception(strlit "EvmErr")exn)) ->
evaluate(YdO,u)=(Some r,t) ->Good t.
Proof.
intros builder Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View Pl Bo Gu K NC At High Range Above Sites Flow Run.
exact(YhID head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
root start s u t kind child parent previous rec r hi Joint Ch Fr Low Gap Parent M Name Ev Active Buf SO View
Pl Bo Gu K NC At High Range
(fun c _ Succ=>Yafc head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop
M Fr Above Name Active Pl Bo Gu Sites Succ)Flow Run).
Qed.
End Dispatch.
End QabO.
