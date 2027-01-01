From Candidate Require Import ProofBatch0125 ProofBatch0036 ProofBatch0023 ProofBatch0026 ProofBatch0035 ProofBatch0002 ProofBatch0000 ProofBatch0028 ProofBatch0007 ProofBatch0024 ProofBatch0003 ProofBatch0010 ProofBatch0040 ProofBatch0012 ProofBatch0013 ProofBatch0006 ProofBatch0021 ProofBatch0054 ProofBatch0001 ProofBatch0034 ProofBatch0025 ProofBatch0044 ProofBatch0022 ProofBatch0005 ProofBatch0029 ProofBatch0014 ProofBatch0037 ProofBatch0056 ProofBatch0055 ProofBatch0039 ProofBatch0038 ProofBatch0046 ProofBatch0009 ProofBatch0018 ProofBatch0004 ProofBatch0043 ProofBatch0063 ProofBatch0057 ProofBatch0091 ProofBatch0064 ProofBatch0067 ProofBatch0066 ProofBatch0058 ProofBatch0089 ProofBatch0084 ProofBatch0045 ProofBatch0082 ProofBatch0078 ProofBatch0062 ProofBatch0077 ProofBatch0122 ProofBatch0092 ProofBatch0090 ProofBatch0124 ProofBatch0123 ProofBatch0121 ProofBatch0047 ProofBatch0093 ProofBatch0106 ProofBatch0083 ProofBatch0081 ProofBatch0011 ProofBatch0085 ProofBatch0051 ProofBatch0065 ProofBatch0073 ProofBatch0052 ProofBatch0120 ProofBatch0087 ProofBatch0061 ProofBatch0041 ProofBatch0116 ProofBatch0076 ProofBatch0095 ProofBatch0059 ProofBatch0072 ProofBatch0119 ProofBatch0074 ProofBatch0113 ProofBatch0086 ProofBatch0094 ProofBatch0080 ProofBatch0071 ProofBatch0104 ProofBatch0103 ProofBatch0019 ProofBatch0088 ProofBatch0069 ProofBatch0112 ProofBatch0068 ProofBatch0079 ProofBatch0115 ProofBatch0070 ProofBatch0053 ProofBatch0020 ProofBatch0060 ProofBatch0100 ProofBatch0101 ProofBatch0102 ProofBatch0098 ProofBatch0049 ProofBatch0097 ProofBatch0099 ProofBatch0096 ProofBatch0075 ProofBatch0118 ProofBatch0105 ProofBatch0032 ProofBatch0114.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Stdlib Require Lia ZArith.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
Module QcTH.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT Qdx Qf5 QN QJ Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import QcTD Qab QHK QyN Qzx.
Definition YiQ0 f:=Ybps f||bool_decide(f=strlit "acct_new") ||bool_decide(f=strlit "sk_make").
Definition YiQ1(p:prog 64):=match p with StoreByte a e=>Ybpo a e|_=>false end.
Definition YiQ2 p:=YmL p||YiQ1 p||copy_mark p.
End QcTH.
Module QcTI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ Qaf QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB QaM Qd7 QaX QZ Qa2 Qa7 Qg6 Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QqE Qkf Q3v Qaa.
Definition YiQ3 {F}(s:state 64 F)msg:=Ybw s msg 40<=16777216 \/Yl s msg 40=panSem.Word(n2w 30000000).
Import Qxu.
Lemma YiQ4 {F}(start last:state 64 F)msg:mapped start ->(forall s,clock last<=clock s ->reached QG.entry_call start YhO s ->Ya s(strlit "msg")msg ->Y1a s msg/\YiQ3 s msg) ->reached QG.entry_call start(Ysd(strlit "process_message"))last ->Ya last(strlit "msg")msg ->YiQ3 last msg.
Proof.
intros M Source At Msg;destruct(YeX _ _ _ _ _ _ ordinary_route_checked(proj1 M)At)as(entry&R&Steps).
pose proof(YPO _ _ _ _ _ Steps)as Earlier.
change(follows_route(YpR++[seq_first;conditional_no])YhO entry(Ysd(strlit "process_message"))last)in Steps.
destruct(YHH _ _ _ _ _ _ Steps)as(p&u&Prefix&Suffix).
pose proof(YN _ _(proj1 M)_ _ R)as C.
destruct(YV7 entry u p C Prefix)as(Slot& ->);apply YbSl in Suffix;subst last.
assert(Name:Ya entry(strlit "msg")msg)by(unfold Ya;rewrite<-Slot;exact Msg).
destruct(Source entry Earlier R Name)as((hp&fp&sp&Ptr&Ord&End&_) &Gas).
assert(Reg:Yqk entry msg)by(exists hp,fp,sp;auto).
pose proof(Yd6d entry u _ msg C Reg Prefix(msg+n2w 40)%w ltac:(rewrite Yq by(pose proof(w2n_lt hp);lia);lia))as Keep.
unfold YiQ3,Ybw,Yl in*;now rewrite Keep.
Qed.
End QcTI.
Module QcTJ.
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
Import QAw.
Open Scope N_scope.
Import QZ QT QU.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal Qge.
Import Qbr QQ QbQ Qab.
Local Opaque evaluate.
Import QvI QaH.
Import SourceSemantics.
Import QbX.
Import list.
Import Parameters.
Import QjY Qs3 QYK Qar QfF Qap.
Theorem YiQ5 {F}(s t:state 64 F)parent prev msg ret:mapped s ->YZ s ->w2n msg+176<=scratchStart ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 0) ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\Ykn child rec[] /\root_credit t child rec(Ybw s msg 40) /\spendable t child=Ybw s msg 40.
Proof.
intros M Arena Range Empty Ev Cur K Msg E.
pose proof Arena as Arr;destruct Arr as(hp&fp&sp& (Hp&Fp&Sp) &Lo&High&Floor&Order&Top&Align).
assert(Gap:w2n msg+176<=w2n fp)by lia;assert(Fit:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
destruct(Yl s msg 120)as[len]eqn:L;destruct(Yl s msg 40)as[reg]eqn:R;destruct(Yl s msg 48)as[bank]eqn:B.
pose proof(YH7 s t parent msg fp sp len ret M Ev Msg Fp Sp Order(or_introl Gap)Fit L E)as Length.
destruct(Yaxp s t parent prev msg len reg bank ret M Arena Range Ev Cur K Msg L Length R B E)as(child&rec& -> &Ct&Kind&Et&Sep&Room&Reg&Reserve&_).
destruct(YazG s t parent(n2w 0)msg fp sp len reg bank(ValWord child)M Empty Ev(ex_intro _ prev Cur)K Msg Fp Sp Order(or_introl Gap)Fit L Length R B E)as(c&Eq&_&_&_&Spill);injection Eq as<-.
destruct(YbQv s t _(proj1 M)ltac:(exists fp,sp;repeat split;assumption)E)as(c&Eq&Record);injection Eq as<-.
exists child,rec;split;[reflexivity|split;[split;[exact Record|split;[exact Sep|intros f[]]]|]].
assert(Same:spendable t child=Ybw s msg 40)by(unfold spendable,Ybw;rewrite Reg,Spill,R;cbn;lia).
split;[split;[exact(conj Et(conj Ct(spill_root t child rec Kind)))|lia]|exact Same].
Qed.
End QcTJ.
Module QcTK.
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
Import QAw QZ QN QT QU Qao.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal Qge.
Import Qbr QQ Qaj Qab QbP QvI QaH Qaf QG.
Import SourceSemantics.
Import Qah QbX.
Import list.
Import Parameters.
Import QG QbP QfF Qap QbW QaH Qdg Qao Qay.
Import QiB QvI Qdx QsS Qzg QAR.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Import Qzg Qdg QbW QcTI QcTJ Qac QvI QiH Qgm QalD Qa2 Qge QsS.
Definition YiQ6 {F}(s:state 64 F)child rec gas:=Yre s child rec/\spendable s child=gas/\exists n,YBo 1 s=Some n/\gas+1<=n<=gas+2.
Lemma YiQ7 {F}(s:state 64 F)ev rec gas:QvI.root_credit s ev rec gas ->spendable s ev=gas ->YiQ6 s ev rec gas.
Proof.
intros((E&C&Chain) &Bound)Value.
assert(Tag:Yl s rec 16=panSem.Word(n2w 0))by(inversion Chain;subst;try assumption;match goal with H:spill_chain _ _ _[] |- _=>inversion H end).
assert(Single:Yre s ev rec)by(exact(conj E(conj C Tag))).
split;[exact Single|split;[exact Value|]];rewrite(Ydfk s ev rec Single);eexists;split;[reflexivity|].
unfold spendable in Value;unfold YgL;destruct(_&&_)%bool;lia.
Qed.
Theorem YiQ8 input ctxt s0 k s lower(fallback:Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(forall proc msg,lower<=clock proc ->reached QG.entry_call start Ycq proc ->Ya proc(strlit "msg")msg -> (YbR6 proc msg/\YiQ3 proc msg) \/fallback) ->lower<=clock s ->reached QG.entry_call start prepared s ->fallback \/exists u child rec gas work,reached QG.entry_call start after_open_site u/\evaluate(preparation,u)=(None,s) /\ source_work YA preparation u=Some work/\Ykn child rec[] /\(gas<=16777216 \/gas=30000000) /\YiQ6 u child rec gas/\ ((YiQ6 s child rec gas/\work=YbAe) \/exists en fin ret j,reached preparation u Ya4 en/\YiQ6 en child rec gas/\evaluate(Ya4,en)=(Some(panSem.Return ret),fin) /\ source_work YA Ya4 en=Some j/\Yx s=Yx fin/\work=YbAd+j).
Proof.
intros D start Fund Time Site;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
destruct(YbeQ start s C Site)as(x&u&en&z&ret&T&Open&Enter&Body&Kind& (msg&Msg&Arg) &Same&Back&At&Prep).
destruct(YbeO start x msg C Open Arg)as(proc&Earlier&Process&Name&Frame).
destruct(Fund proc msg ltac:(lia)Process Name)as[(Operand&Amount)|Other].
{ right;pose proof(eq_trans Same Frame)as From.
destruct(YbR7 proc en msg From Operand)as(Arena&Range&Cap).
pose proof From as Memory;apply(f_equal fst)in Memory;change(memory en=memory proc)in Memory.
set(gas:=Ybw en msg 40).
assert(Bound:gas<=16777216 \/gas=30000000).
{ unfold gas,Ybw,Yl;rewrite Memory;destruct Amount as[Low|Fixed];[now left|right;unfold Yl in Fixed;now rewrite Fixed]. }
pose proof(Ye8 input ctxt s0 k _ _ en(strlit "evm_empty")D Enter ltac:(cbn;auto))as Empty.
destruct(Ye8 input ctxt s0 k _ _ en(strlit "cur_cont")D Enter ltac:(cbn;auto))as(prev&Cur).
destruct(Ye8 input ctxt s0 k _ _ en(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Ev).
destruct(YiQ5 en z parent prev msg ret(path_mapped _ _ _ _ M Enter)Arena Range Empty Ev Cur Kind Msg Body)as(child&rec&_&Geo&Credit&Bal).
assert(Copy:forall v:state 64 HostMemory.HostMemory,Yx v=Yx z ->YiQ6 v child rec gas).
{ intros v Eq;apply(YiQ7 v child rec gas(YAY z v _ _ _ Eq Credit)).
unfold spendable,Ybw,Yl;rewrite(f_equal fst Eq:memory v=memory z);exact Bal. }
destruct(Yaz YA preparation u)as(work&W).
exists u,child,rec,gas,work;split;[exact At|split;[exact Prep|split;[exact W|split;[exact Geo|split;[exact Bound|split;[exact(Copy u Back)|]]]]]].
destruct(YDx u s work(YN _ _ C _ _ At)Prep W)as[(Eq&Price)|(e&f&v&j&_&Eq&Eval&Grade&Final&Price&_&R)].
- left;exact(conj(Copy s(eq_trans Eq Back))Price).
- right;exists e,f,v,j;exact(conj R(conj(Copy e(eq_trans Eq Back))(conj Eval(conj Grade(conj Final Price))))). }
now left.
Qed.
End QcTK.
Module QcTL.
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
Import QAw QN QT Qao.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qbr Qaj Qab QaH QG.
Import SourceSemantics.
Import QbX.
Import list.
Import Parameters.
Import QG QfF Qap QbW QaH Qdg Qao Qay.
Import QiB Qdx QAR.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Import Qdg QbW QcTJ Qa2 QcTK.
Definition YiQ9 {F}(cap:N)(start post:state 64 F):=exists u child rec gas work,reached QG.entry_call start after_open_site u/\evaluate(preparation,u)=(None,post) /\ source_work YA preparation u=Some work/\Ykn child rec[] /\(gas<=cap) /\YiQ6 u child rec gas/\ ((YiQ6 post child rec gas/\work=YbAe) \/exists en fin ret j,reached preparation u Ya4 en/\YiQ6 en child rec gas/\evaluate(Ya4,en)=(Some(panSem.Return ret),fin) /\ source_work YA Ya4 en=Some j/\Yx post=Yx fin/\work=YbAd+j).
End QcTL.
Module QcTM.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QvI QbK QT Qdx Qdg QN QJ Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics.
Import QcTD QcI QG Qab Qaq.
Definition YiQA {F}(en:state 64 F)ev rec cap:= (forall site args,YJ site(strlit "set_delegation")args ->YcR Ya4 en(fun s=>root_credit s ev rec cap)site(strlit "set_delegation")args) /\ (forall site s args b ls rt,reached Ya4 en site s ->YJ site(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->YfJ b(set_locals ls(dec_clock s))(ev+n2w 112)%w).
End QcTM.
Module QcTN.
Import Base.
Import extra.
Import QT Qag Qj5 Qcu Qil QiK Qah QnN QmD Qn2 QbP QQ QbF QaH Qac Qbr Qf5 QmV QjF Qna Qaf QJ Qab QY QN QG Qng Qak.
Import HostMemory.
Import BBCopy Qaw Qah Qpd QQ QN Qgs QG.
Import Parameters SourceSemantics.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qiq Qkh Qab QfW Qfp Ql5 QfY Qa2 QoP Qbp QaP Qjv QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qap QbJO QY QJ Qaq Qaf QG QbFD QQ QN QT QbFE Qac Qaw Qah Qak QF4 Q4J QcI Q17 QaH Q1q QSm QR4 QcK QcTH Q0u QHK QyN Qzx Q9i QbI Qcu Qag.
Import panSem.
Import Qa9O Qbr Qcu QJ Qab QY Qaf QN QT QbK QQ Qaq Qak QyN Qzx QvI QbP QiB Qac Qa9q Qf5 Qa9r Qdx Qa9o Qap QsQ.
Import asm.
Import Q9i QY Qbz QBH QDH QbP Qah Qaw.
Import SourceSemantics Parameters.
Import QR4 QSm QyN Q0u QHK QcTH.
Import ffi.
Import lemmas.
Import QAw QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qbr QQ Qab QbP QvI QaH Qaf QG Qah Qak Qag Qcu QbI QcI QbK Qaq Qa9O QbX.
Import list.
Import QG QbP QfF Qap QaH.
Import QiB Qdx QbK Qaq Qa9O Qa9r Qf5 Qcu QcI QbI QY QAR QcTJ Qac QvI Qa2 Qaw QgV.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QcT7 Qa9q Qbr Qa9O QvI QbK QQ QT Qdx QsQ Qa9r Qf5 QN QJ Qab Qac Qaf Qak.
Import SourceSemantics.
Import QcTD Qa9O QcI QQ QG Qab Qac QY Qah Qaw Qaq.
Open Scope N_scope.
Import ListNotations.
Local Opaque Yi guestAst evaluate.
  Lemma YiQB input ctxt s0 k en addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YcL en ->scratchStart<=w2n addr ->forall p u g xs q loc sh,reached YcL en p u ->YJ p g xs ->YiQ0 g=true ->Ybq6 g=false ->QJ.entry_call u g xs q loc sh ->YfJ q(set_locals loc(dec_clock u))addr.
Proof.
intros D start Root Floor p u g xs q loc sh Visit Call Class Un Entry.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
pose proof(YN _ _(proj1 M)_ _ Root)as C.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All.
unfold YiQ0 in Class;repeat rewrite Bool.orb_true_iff in Class;destruct Class as[[More|Acct]|Sk].
- destruct(Ybq7 g More)as[Eq|[Eq|Other]];[subst g|subst g|rewrite Un in Other;discriminate Other].
+exact(Ybq3 start u p xs q loc sh addr M Base All Call Entry Floor).
+exact(Ybq5 input ctxt s0 k en p u xs q loc sh addr D Root Visit Call Entry Floor).
- apply bool_decide_spec in Acct;subst g.
assert(G:YiN start(strlit "empty_trie_root")).
{ change(YiN s0(strlit "empty_trie_root"));eapply(Y5x _ guestAst _ s0 false);[discriminate|exact D|vm_compute;reflexivity]. }
exact(Ybp1 start u p xs q loc sh addr M Base G All Call Entry Floor).
- apply bool_decide_spec in Sk;subst g.
destruct(Ybop start M Base(Yboq _ _ D)p u All)as(buf&Buf&End).
destruct Entry as(vs&A&L&Tick);pose proof(YN _ _ C _ _ Visit)as Cu.
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cu Fn L)as ->.
exact(Ybos(set_locals loc(dec_clock u))buf addr Cu Buf ltac:(lia)).
Qed.
Definition YiQC {F} root(start:state 64 F)ev rec:=forall site s f args b ls rt,reached root start site s ->YJ site f args ->YiQ0 f=true ->Q17.hash_site site f=true ->QJ.entry_call s f args b ls rt ->YbQa b(set_locals ls(dec_clock s))ev rec.
Definition YiQD f:=checked_writer_sites YiQ0 Q17.hash_site 12 panLang.Skip f.
Fixpoint marked_funding(n:nat)(f:funname):bool:=if YbQd f then true else if YnL f&&YiQD f then true else match n with O=>false|S k=>match FLOOKUP Yi f with|Some(_,(body,_))=>Yfm YmL(marked_funding k)body|None=>false end end.
Example marked_delegation_checked:Yfm YiQ2(marked_funding 10)YcL=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YiQE {F} root(start:state 64 F)ev rec:code start=Yi ->YiQC root start ev rec ->forall site s f args b ls rt a,reached root start site s ->YJ site f args ->YiQD f=true ->QJ.entry_call s f args b ls rt ->List.In a(YbOq ev rec) ->YfJ b(set_locals ls(dec_clock s))a.
Proof.
intros C Writers site s f args b ls rt a At Here Good Enter InA.
refine(YfW6 YiQ0 Q17.hash_site root start a C(fun q u g xs p loc sh V H K Mk E=>Writers q u g xs p loc sh V H K Mk E a InA)12 site s f args b ls rt At Here _ Enter).
unfold YiQD in Good;cbn[checked_writer_sites]in Good|-*;destruct(YiQ0 f);[|exact Good].
unfold Q17.hash_site in Good|-*;destruct(bool_decide(f=strlit "keccak256"));[discriminate Good|reflexivity].
Qed.
Theorem YiQF {F} root(start:state 64 F)ev rec cap:mapped start ->Ykn ev rec[] ->YiQC root start ev rec ->forall fuel,forall site f args,marked_funding fuel f=true ->YJ site f args ->YcR root start(fun s=>root_credit s ev rec cap)site f args.
Proof.
intros M Geo Writers;induction fuel as[|fuel IH];intros site f args Good Here;cbn[marked_funding]in Good.
all:destruct(YbQd f)eqn:Fee.
1,3:unfold YbQd in Fee;apply orb_true_iff in Fee as[Fee|Fee];apply bool_decide_spec in Fee;subst f;first[exact(YbQN root start site args ev rec cap M Geo)|exact(YbQQ root start site args ev rec cap M Geo)].
all:destruct(YnL f&&YiQD f)eqn:Space.
2:discriminate Good.
1,2:apply Bool.andb_true_iff in Space as[Active W];apply(YbOs root start site f args ev rec cap(proj1 M)Active);intros s b ls rt At Enter a InA;exact(YiQE root start ev rec(proj1 M)Writers site s f args b ls rt a At Here W Enter InA).
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Good;[|discriminate Good].
intros s b ls rt r t At Prior Enter E Flow;pose proof(YN _ _(proj1 M)_ _ At)as Cs.
pose proof Enter as(vs&A&L&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
pose proof(YAr root start _(fun x y=>YAY x y ev rec cap)YmL(marked_funding fuel) (fun p Pure=>YbQb root start p ev rec cap(proj1 M)Pure)IH body Good)as Keep.
apply(Keep _ _ _ Inside(YAY s(set_locals ls(dec_clock s))ev rec cap eq_refl Prior)E).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
Theorem YiQG {F}(start en:state 64 F)ev rec cap:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YcL en ->Ykn ev rec[] ->scratchStart<=w2n rec ->YiQC YcL en ev rec ->Yez YcL en(fun s=>root_credit s ev rec cap)YcL.
Proof.
intros M B Root Geo Low Writers;pose proof(path_mapped _ _ _ _ M Root)as Me.
refine(YAr YcL en _(fun s t=>YAY s t ev rec cap)YiQ2(marked_funding 10)_(YiQF YcL en ev rec cap Me Geo Writers 10)YcL marked_delegation_checked).
intros p Q;unfold YiQ2 in Q;repeat rewrite Bool.orb_true_iff in Q;destruct Q as[[Pure|Header]|Copy].
- exact(YbQb _ _ _ _ _ _(proj1 Me)Pure).
- destruct p;try discriminate Header;intros s r t At Live Run Flow.
pose proof(YN _ _(proj1 Me)_ _ At)as C.
apply(YbOr s t ev rec cap Live).
+exact(Yao _ _(proj1 active_writer_table) (StoreByte e e0,s)C eq_refl r t Run).
+exact(Yao _ _(proj2 active_writer_table) (StoreByte e e0,s)C eq_refl r t Run).
+intros a InA;assert(Floor:=proj1(YiPj en ev rec a Geo Low InA)).
refine(Yh0(StoreByte e e0)s a C _(StoreByte e e0,s)(reached_root _ _)eq_refl r t Run).
refine(YbRs(fun _ _=>false)Ybpo(fun _=>false) (StoreByte e e0)s a Header _ _ _).
*intros site u f args b ls rt Visit Here Bad;discriminate Bad.
*intros ad va u dst val Visit Bad;discriminate Bad.
*intros ad va u dst Visit Mark Dest;exact(Ybpq start u ad va dst a M B Floor(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Visit))Mark Dest).
- intros s r t At Live Run Flow.
destruct header_parents as(_&_&_&_&_&_&_&Parent).
pose proof(Ybpp _ _ _ _ _ _ Parent eq_refl(proj1 M) (reached_trans _ _ _ _ _ _ Root At)Copy)as ->.
refine(YbNH YcL en _(fun x y=>YAY x y ev rec cap)None _ _ eq_refl _ s r t At Live Run Flow).
apply(YbOs YcL en Ybpb(strlit "memcpy")copy_args ev rec cap(proj1 Me)eq_refl).
intros u b ls rt Hit Enter a InA;exact(Ybpr start u Ybpb copy_args b ls rt a M B(proj1(YiPj en ev rec a Geo Low InA)) (reached_trans _ _ _ _ _ _ Root Hit)eq_refl(conj eq_refl eq_refl)Enter).
Qed.
  End QcTN.
Module QcTO.
Import QcT3.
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
Import QAw Qac QcK QbQo Q17 Qea QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qbr QQ Qaa Qab QvI QaH Qaf QG.
Import SourceSemantics.
Import Qah Qak Qag Qcu QbI QcI Qaq QvI QiH QiB Qac Qdx Qap QsQ Qdg Qch Qaa.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import QY Qah Qaw.
Import SourceSemantics Parameters.
Import QPj Qv7 QHK QyN Q0u QaEs QZJ QaEz QZC QaF2 QcS Qar Qln QbQo Q17 QeW Q1W QcT6.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem YiQH input ctxt s0 k en lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in setter_tables_from start(lower+1) ->lower<=clock(snd(evaluate(Ya4,en))) ->YiPJ en ->YiPU start en.
Proof.
intros D start Setters Last Sites ev rec msg Depth Root Gap Cells Floor Ext Value EntryArena.
destruct(YHk start en(evaluate_decls_functions _ guestAst s0 D)Depth)as(Cursor&actual&Ptr&Init).
rewrite(proj1(proj2 Root))in Ptr;injection Ptr as<-.
assert(Raw:forall entry,reached Ya4 en YcL entry ->forall site s f args b ls rt,reached YcL entry site s ->YJ site f args ->Ybq6 f=true ->QJ.entry_call s f args b ls rt ->forall addr,addr=(ev+n2w 112)%w \/addr=(rec+n2w 16)%w ->YfJ b(set_locals ls(dec_clock s))addr).
{ intros entry Deleg site s f args b ls rt Visit Here _ Enter addr Field.
apply(YfW9 YcL entry b _ addr(Ybz _ _ _ _ _ _ _ _ _ Visit Here Enter)).
refine(YiPK input ctxt s0 k en entry ev msg addr D Sites Depth Deleg EntryArena(proj1 Root)ltac:(lia)Cells Value Ext _ _ _).
- destruct Field as[->| ->];rewrite Yq by(pose proof(proj1 Cells);lia);lia.
- apply(Yg3m start en rec _(evaluate_decls_functions _ guestAst s0 D)Depth(proj1(proj2 Root))).
destruct Field as[->| ->];rewrite Yq by(pose proof(proj1 Cells);lia);lia.
- intros i In Bad;apply(f_equal w2n)in Bad;destruct Field as[Eq|Eq];rewrite Eq in Bad;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Bad by(pose proof(proj1 Cells);lia);lia. }
pose proof(Ybq8 input ctxt s0 k en ev rec msg D Depth Root Gap Cells Floor Ext Value Raw)as Delegate.
assert(C:code en=Yi)by exact(YN _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Depth).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
intros site f args Helper Here;unfold YFB in Helper;apply orb_true_iff in Helper as[H|H];apply bool_decide_spec in H;subst f.
- apply(YbNR _ _ _ _ _ _ _ C);[vm_compute;reflexivity|].
intros s b ls rt At Enter Local;exact(proj2(Delegate _ _ _ _ _ _ At Here Enter)Local).
- intros s b ls rt r t At Credit Enter Run Flow;apply YbNQ in Credit.
pose proof(YN _ _ C _ _ At)as Cs.
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaN,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&Args&L&Tick);pose proof(Yal _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
set(entry:=set_locals ls(dec_clock s))in*.
assert(Body:reached Ya4 en YaN entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(V:Yl s ev 112=panSem.Word msg).
{ apply(YbpX en s ev msg site args C Value);try assumption.
apply(YbpZ en ev msg Me(proj1 Root)Cells Value Ext ltac:(lia)).
intros q u xs p loc sh Visit Call E;exact(proj1(Delegate _ _ _ _ _ _ Visit Call E)). }
assert(Offset:w2n(rec+n2w 16)%w=w2n rec+16)by(apply Yq;pose proof(proj1 Cells);lia).
assert(Ord:YgY entry(rec+n2w 16)%w).
{ intros q u Seen Mark;split.
2:{ exact(YbrG start en u q M(Yaa _ _ _ D)Depth EntryArena(reached_trans _ _ _ _ _ _ Body Seen)Mark). }
destruct(YbrA en u(w2n rec)q C Init(reached_trans _ _ _ _ _ _ Body Seen)Mark)as(fp&sp&Fp&Sp&Bound).
exists fp,sp;repeat split;try assumption;lia. }
assert(End:lower+1<=clock t+1)by(pose proof(YiPS _ _ _ _ _ _ Body Run)as T;lia).
pose proof(YbqS input ctxt s0 k entry ev msg(rec+n2w 16)%w r t D(reached_trans _ _ _ _ _ _ Depth Body)(proj1 Credit)Cells V Ext ltac:(lia)ltac:(lia) (YbrI entry _ _(path_mapped _ _ _ _ Me Body)Ord) (Yd66 input ctxt s0 k entry(rec+n2w 16)%w(memory entry(rec+n2w 16)%w)D(reached_trans _ _ _ _ _ _ Depth Body)ltac:(lia)Ord(timed_setter_frames start entry t r(lower+1)_ Setters(reached_trans _ _ _ _ _ _ Depth Body)Run Flow End))Run Flow)as Mem.
assert(Allowed:YnL(strlit "prepare_dispatch")=true)by(vm_compute;reflexivity).
assert(G:forall key,List.forallb(entry_ok key YnL)(functions guestAst)=true ->FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key Table;exact(Yao _ _ Table(YaN,entry)Cs(YCw _ _ Table _ _ _ _ _ _ Cs Enter Allowed)r t Run). }
apply YbNQ;destruct Credit as(E&Cur&K);unfold Yre;rewrite(G _(proj1 active_writer_table)),(G _(proj2 active_writer_table)).
split;[exact E|split;[exact Cur|unfold Yl;rewrite Mem;exact K]].
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QiK Qil Qdg QsQ QPj Qv7 Qig QHK Q0u QyN Qch Qap Qea QZ QcI Qcu Qag QQ Qah Qaw Qak QY QG QJ Qaf Qaq QN QT QaEs Qln QcS QaF2 QZC Qar QbI Qac Qaa QcK QbQo Q17 QeW Q1W QcD9.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Local Example empty_dispatch_decl:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaN,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YiQI input ctxt initial k en lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in setter_tables_from start(lower+1) ->lower<=clock(snd(evaluate(Ya4,en))) ->YiPJ en ->Yhgy start en.
Proof.
intros D start Setters Last Sites ev msg a Depth Active Message Extent Record Cells Above Fresh Arena Order cell Later Region p f args s body ls rt result z Helper Here Visit Entry Run Flow.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map Depth)as Me;pose proof(proj1 Me)as Code.
pose proof(YN _ _ Code _ _ Visit)as Cs.
assert(Delegated:forall q v xs bd loc sh,reached Ya4 en q v ->YJ q(strlit "set_delegation")xs ->QJ.entry_call v(strlit "set_delegation")xs bd loc sh ->forall c,c=(ev+n2w 112)%w \/ (w2n a<w2n c/\YdyS ev c) ->YfJ bd(set_locals loc(dec_clock v))c).
{ intros q v xs bd loc sh At Call Enter cell' Choice.
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(YcL,One)))by(vm_compute;reflexivity).
assert(Id:bd=YcL).
{ destruct Enter as(vs&_&L&_);exact(Yal _ _ _ _ _ _ _ _ _(YN _ _ Code _ _ At)Fn L). }
subst bd;pose proof(Ybz _ _ _ _ _ _ _ _ _ At Call Enter)as Deleg.
refine(YiPK input ctxt initial k en _ ev msg cell' D Sites Depth Deleg Arena Active(proj1 Record)Cells Message Extent _ _ _).
- destruct Choice as[->|[Later' _]];[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Record);lia|lia].
- destruct Order as(fp&sp&Fp&Sp&R);exists fp,sp;split;[exact Fp|split;[exact Sp|]].
destruct Choice as[->|[Later' _]];[rewrite Yq by(pose proof(proj1 Cells);lia);destruct Fresh as(l&data&Below&Buffer&Header&_);lia|lia].
- intros i In Bad;apply(f_equal w2n)in Bad.
destruct Choice as[Eq|[Later' [Below|Eq]]];try rewrite Eq in Bad;destruct In as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in Bad by(pose proof(proj1 Cells);lia);lia. }
unfold YFB in Helper;apply orb_true_iff in Helper as[Name|Name];apply bool_decide_spec in Name;subst f.
- exact(Yh0 body(set_locals ls(dec_clock s))cell Cs(Delegated p s args body ls rt Visit Here Entry cell(or_intror(conj Later Region))) (_,_) (reached_root _ _)(checked_callee _ _ _ _ _ _ Cs Entry)result z Run).
- pose proof Entry as(vs&Operands&Lookup&Tick).
pose proof(Yal _ _ _ _ _ _ _ _ _ Cs empty_dispatch_decl Lookup)as ->.
set(inner:=set_locals ls(dec_clock s))in*.
assert(Entered:reached Ya4 en YaN inner).
{ eapply reached_child;[exact Visit|].
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(reached_trans _ _ _ _ _ _ Depth Entered)as Root.
assert(Value:Yl s ev 112=panSem.Word msg).
{ apply(YbpX en s ev msg p args Code Message);try assumption.
assert(Ace:w2n a<w2n ev)by(destruct Fresh as(l&data&Space&Buffer&Header&_);lia).
apply(YbpZ en ev msg Me Active Cells Message Extent ltac:(lia)).
intros q u xs bd loc sh At Called Enter;exact(Delegated q u xs bd loc sh At Called Enter(ev+n2w 112)%w(or_introl eq_refl)). }
pose proof(proj2(Yaf _ _(proj1 active_writer_table)Ya4 en _ _ Code depth_keeps_active Visit))as Current.
assert(Cur:FLOOKUP(globals inner)(strlit "ev")=Some(ValWord ev))by exact(eq_trans Current Active).
assert(Ord:YgY inner cell).
{ intros q u At Mark.
pose proof(reached_trans _ _ _ _ _ _ Entered At)as Within.
split;[|exact(YbrG start en u q Map(Qaw.Yaa _ _ _ D)Depth Arena Within Mark)].
destruct(YbrA en u(w2n a)q Code Order Within Mark)as(fp&sp&Fp&Sp&Range).
exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(Watched:scratchStart<=w2n cell)by lia.
assert(Away:forall i,i<=192 ->i<>88 ->cell<>(ev+n2w i)%w).
{ destruct Region as[Below|AtLog];[exact(YbqP ev cell Cells Below)|].
intros i Small Diff Eq;apply(f_equal w2n)in Eq;rewrite AtLog in Eq.
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Record as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
rewrite !YxH in Eq by lia;lia. }
assert(End:lower+1<=clock z+1)by(pose proof(YiPS _ _ _ _ _ _ Entered Run)as T;lia).
exact(YbqR input ctxt initial k inner ev msg cell result z D Root Cur Cells Value Extent Watched Away(YbrI inner cell _(path_mapped _ _ _ _ Me Entered)Ord) (Yd66 input ctxt initial k inner cell _ D Root Watched Ord(timed_setter_frames start inner z result(lower+1)cell Setters Root Run Flow End))Run Flow).
Qed.
Import Base.
Import extra.
Import HostMemory.
Import Parameters SourceSemantics.
Import Qas.
Import FrameIterationWork.
Import Qa3 Qkh Qaa Qab QfW Qfp Ql5 Qa2 QoP Qbp QaP Qjv QgZ.
Import BBPc BBJump BBSwap BBCopy Qee Qj5.
Import Qv7 QaG Qap QbJR QbJO QbQo QY QJ Qaq Qaf QG QbFD QQ QN QT QbFE Qac Qaw Qah Qak Qdg QZ QPj QF4 QaF2 Qar QCr Q4J QcI Q17 QbP1 QcS Qch Q6p QaH Qai QbFA QcK Q0u QiH QHK QyN Qzx QbI Qcu Qag.
Import panSem.
Import Qa9O Qbr Qcu QJ Qab QY Qaf QN QT QQ Qaq Qak QyN Qzx QvI QiH QiB Qac Qdx Qap QsQ Qdg Qch Qaa.
Import asm.
Import Qig QY Qah Qaw.
Import SourceSemantics Parameters.
Import QPj Qv7 QyN Q0u QHK.
Import ffi.
Import lemmas.
Import QAw QZ QN QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import Qbr QQ Qaa Qab QvI QaH Qaf QG Qah Qak Qag Qcu QbI QcI Qaq Qa9O QbX Qea.
Import list.
Import Qar QG QfF Qap QaH.
Import QiB QaY Qdx Qaq Qa9O Qcu QcI QbI QY QAR Qdg QcTJ Qac QvI QiH Qa2 Qai Qaw QgV.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbr Qa9O QvI QQ QT Qdx QsQ Qdg QN QJ Qab Qac Qaa Qaf Qak QZ.
Import SourceSemantics.
Import QcTD Qa9O QcI Qv7 QPj Qig QaG QQ QG Qab Qac QY Qah Qaw Qch Qaq QcTM QcTA QeW Qai Qar QcTN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate.
Theorem YiQJ input ctxt s0 k en entry ev msg addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YiPJ en ->reached QG.entry_call start Ya4 en ->reached Ya4 en YcL entry ->YZ en ->YF en ev ->scratchStart<=w2n ev ->Yer ev ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->scratchStart<=w2n addr ->YeK(w2n addr)(globals en) ->forall q u f xs b ls rt,reached YcL entry q u ->YJ q f xs ->Ybq6 f=true ->Q17.hash_site q f=true ->QJ.entry_call u f xs b ls rt ->YfJ b(set_locals ls(dec_clock u))addr.
Proof.
intros D start Raw Depth Deleg Arena Ev Low Cells Message Ext High Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Depth)as Me.
pose proof(reached_trans _ _ _ _ _ _ Depth Deleg)as At.
pose proof(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(proj1 Me)depth_keeps_active Deleg))Ev)as Active.
destruct(YfAW en entry ev msg Me Ev Cells Message Deleg)as(te&count&Te&Count&Pos).
destruct(Raw ev msg te count Ev Low(proj1 Cells)Message Ext Te Count Pos entry Deleg)as(Recipient&Inputs).
assert(Dom:memaddrs en(ev+n2w 112)%w)by(rewrite(proj2 Me);apply(proj2 Cells);[lia|reflexivity]).
pose proof(Yg06 en entry ev msg Me Ev Dom Message Deleg Recipient)as Seed.
pose proof(YfjF input ctxt s0 k entry D At(YiPG input ctxt s0 k entry ev D At Active Low(proj1 Cells) (fun v V=>YbrG start en v Yw0 M(Yaa _ _ _ D)Depth Arena(reached_trans _ _ _ _ _ _ Deleg V)eq_refl)Seed Inputs))as Tables.
intros q u f xs b ls rt Visit Here Other Mark Enter.
destruct(decide(f=strlit "keccak256"))as[->|Diff].
- pose proof(reached_trans _ _ _ _ _ _ At Visit)as All.
assert(Matched:YfVr q=true)by exact Mark.
pose proof(Ybpp _ YfVq QbFA.hash_tail start u q(proj1 QbFA.hash_parents)eq_refl(proj1 M)All Matched)as ->.
destruct Here as[_ EqArgs];subst xs;exact(YfVx input ctxt s0 k u b ls rt addr D All Enter High).
- exact(Yg3o input ctxt s0 k en entry q u f xs b ls rt addr D Depth Deleg Visit Here Enter High Order(Yg3p entry(YN _ _(proj1 M)_ _ At)Tables q u f xs b ls rt Visit Here Other Diff Enter addr)).
Qed.
Theorem YiQK input ctxt s0 k lower en ev rec msg gas:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YiPJ en ->reached QG.entry_call start Ya4 en ->lower<=clock en ->Ykn ev rec[] ->scratchStart<=w2n rec ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->root_credit en ev rec gas ->YiQA en ev rec gas.
Proof.
intros D start U P Raw Root Cut Geo Low Link Ext Credit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(proj1 Me)as C.
pose proof Geo as(Fr&Gap&_);pose proof Fr as(Lo&Hi&_);change(w2n ev+280<=2965299200)in Hi.
pose proof Credit as((Ev&Cur&_) &_).
assert(Dim:dimword 64=18446744073709551616)by reflexivity.
assert(Cells:Yer ev).
{ apply YlU;rewrite<-(proj2 Me);apply(Ycr en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]. }
pose proof(YiPq start en lower M(Qaw.Yaa _ _ _ D)U P Root Cut)as Arena.
assert(Up:forall a,List.In a(YbOq ev rec) \/a=(ev+n2w 112)%w ->w2n rec<=w2n a).
{ intros a[[<-|[<-|[<-|[]]]]| ->];rewrite Yq by lia;lia. }
assert(Body:forall site s args b ls rt,reached Ya4 en site s ->YJ site(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->b=YcL/\reached Ya4 en YcL(set_locals ls(dec_clock s))).
{ intros site s args b ls rt At Here Enter;pose proof(YN _ _ C _ _ At)as Cs.
pose proof Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "set_delegation")=Some([],(YcL,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _ Cs Fn Lookup)as ->;split;[reflexivity|].
eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
split.
- intros site args Here s b ls rt r z At Live Enter Run Flow.
destruct(Body site s args b ls rt At Here Enter)as(-> &Inside).
set(st:=set_locals ls(dec_clock s))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Inside)as Top.
refine(YiQG start st ev rec gas M(Qaw.Yaa _ _ _ D)Top Geo Low _ st r z(reached_root _ _) (YAY s st ev rec gas eq_refl Live)Run _).
+intros p u f xs q loc sh Hit Call Class Mark Entry a InA.
pose proof(Up a(or_introl InA))as Ua.
destruct(Ybq6 f)eqn:Un.
*exact(YiQJ input ctxt s0 k en st ev msg a D Raw Root Inside Arena Ev Lo Cells Link Ext ltac:(lia) (Yg3m start en rec _(proj1 M)Root Cur Ua)p u f xs q loc sh Hit Call Un Mark Entry).
*assert(More:f<>strlit "keccak256")by(intros ->;discriminate Un).
refine(YiQB input ctxt s0 k st a D Top ltac:(lia)p u f xs q loc sh Hit Call Class Un Entry).
+destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
- intros site s args b ls rt At Here Enter.
destruct(Body site s args b ls rt At Here Enter)as(-> &Inside).
pose proof(Up _(or_intror eq_refl))as Ua.
refine(YiPK input ctxt s0 k en _ ev msg(ev+n2w 112)%w D Raw Root Inside Arena Ev Lo Cells Link Ext ltac:(lia) (Yg3m start en rec _(proj1 M)Root Cur Ua)_).
intros i Li Eq;apply(f_equal w2n)in Eq;cbn[List.In]in Li.
repeat(destruct Li as[<-|Li];[rewrite !Yq in Eq by lia;lia|]);exact Li.
Qed.
  End QcTO.
Module QcTP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QcT Qck QaH QG Qak Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qib Qaf QU QiB QbX QaM Qaj QaI.
Local Opaque Yi guestAst evaluate.
Import Lia.
Open Scope N_scope.
Lemma YiQL {F}(v z:state 64 F):child_run YbNT v YbNS z ->clock z+1<=clock v.
Proof.
intros E;unfold YbNT in E;inversion E;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(? & ? & ? &Tick)end.
change(clock v-1+1<=clock v);lia.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>destruct H as(? & ? & ? &Tick)end.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),?u)|-_=>pose proof(evaluate_clock _ _ _ _ H)as Le;change(clock u<=clock v-1)in Le;change(clock u+1<=clock v);lia end.
Qed.
Theorem YiQM {F}(start x:state 64 F):code start=Yi ->reached QG.entry_call start Ycj x ->exists s z,clock x+1<=clock s/\ reached QG.entry_call start prepared s/\evaluate(Yrm,z)=(None,x) /\Yx z=Yx s/\exists w,Ya z(strlit "snapshot")w.
Proof.
intros Code X;destruct snapshot_origins as((D&P) & (D1&P1) & (D2&P2)).
destruct(Ygm _ _ _ D P QG.entry_call start x Ycj Code eq_refl eq_refl X eq_refl)as(p&z&At&Edge& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YBG _ _ _ _ Edge)as T1.
apply YbNb in Mark;subst p;unfold YbNS in Edge;inversion Edge;subst.
destruct(Ygm _ _ _ D1 P1 QG.entry_call start z YbNS Code eq_refl eq_refl At eq_refl)as(p&v&R&Step& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YBG _ _ _ _ Step)as T2.
apply YbNc in Mark;subst p;pose proof(YiQL _ _ Step)as Tick.
assert(Mem:Yx z=Yx v/\exists w,Ya z(strlit "snapshot")w).
{ unfold YbNT in Step;inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ Code _ _ R)Fn L)as Bad;discriminate Bad end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(args&_&L&_);assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity);pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ Code _ _ R)Fn L)as Eq;match goal with B:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rewrite Eq in B end end.
split;[|match goal with H:shape_of ?a=One|- _=>destruct(YfI a H)as[w ->];exists w;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity end].
match goal with B:evaluate(panLang.Return _,?st)=(_,?last) |- _=>exact(YgH(fun _=>false)ltac:(intros f Bad;discriminate Bad) (panLang.Return(Var Global(strlit "journal_n")))eq_refl st last _(YN _ _ Code _ _ R)B)end. }
destruct(Ygm _ _ _ D2 P2 QG.entry_call start v YbNT Code eq_refl eq_refl R eq_refl)as(p&s&Prep&Before& [Mark|(f&a&ls&sh&Bad&_)]);[|discriminate Bad].
pose proof(YBG _ _ _ _ Before)as T3.
apply YbNd in Mark;subst p;rewrite root_prepare_tail_shape in Before;inversion Before;subst.
match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
exists s,z;split;[lia|auto].
Qed.
End QcTP.
Module QcTQ.
Import QcTO QcT5 QcTP.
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
Import QgE QAw.
Open Scope N_scope.
Import Qam QZ QN QT.
Import FrameIterationWork QeG QgE.
Import Qc8 Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qaj Qab QbP.
Local Opaque evaluate.
Import QaH Qck Qaf QG.
Import SourceSemantics.
Import Qah QbP QiH QiB Qc8 Qac Qch QRr QZa Qdg QaO QaK.
Import Parameters.
Import QY Q33 Qzr Qacf QaEp Qzg Qai Qaw Qar QaEu Qlr QfF Qap QeW.
Theorem YiQN input ctxt s0 k x lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->setter_tables_from start(lower+1) ->Y3d start lower ->lower<=clock x ->reached QG.entry_call start Ycj x ->exists ev rec,Yre x ev rec/\w2n rec+104<=w2n ev/\Yer ev/\ YH ev/\scratchStart<=w2n rec.
Proof.
intros D start Prior Saved Setters Rows Low At;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
destruct(YiQM start x C At)as(s&z&Clock&Site&Store&Same&w&V).
destruct(YbeQ start s C Site)as(opening&u&frame&done_&ret&Earlier&Open&Enter&Run&Kind& (msg&Msg&Op) &InData&OutData&Path&Prep).
destruct(YbeO start opening msg C Open Op)as(proc&Time&Process&Ptr&_).
pose proof(YcTK start proc msg lower Map(YNg start lower Map Base Prior Saved)ltac:(lia)Process Ptr)as Extent.
pose proof(YcSQ start opening root_open lower Map Base Prior Saved eq_refl Open ltac:(lia))as Arenas.
assert(A:YZ frame)by(unfold YZ,YaH in*;rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(Ye8 input ctxt s0 k QG.entry_call(Yh guestFn_frame_open)frame(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Parent).
pose proof(Ye8 input ctxt s0 k QG.entry_call(Yh guestFn_frame_open)frame(strlit "cur_cont")D Enter ltac:(cbn;auto))as Cur.
destruct(Yd81 frame done_ parent(n2w 0)msg ret(path_mapped _ _ _ _ Map Enter)A Extent Parent Cur Kind Msg Run)as(ev&rec&Returned&Active&Record&Gap&Cells&Value&Floor&Away).
assert(FA:YbQu frame).
{ destruct A as(h&fp&sp& (_&Fp&Sp) &_&_&Lo&Order&Hi&_).
exists fp,sp;auto 8. }
destruct(YbQv frame done_ ret(YN _ _ C _ _ Enter)FA Run)as(allocated&Exact&Layout).
rewrite Returned in Exact;injection Exact as<-.
destruct(YaXU frame done_ parent(n2w 0)msg ret Parent Cur Kind Msg Run)as(c&r&prev&_&Ec&Rc&_&_&Tag&_).
rewrite Active in Ec;injection Ec as<-;rewrite Record in Rc;injection Rc as<-.
assert(Pub:Yre u ev rec)by(exact(YbQK done_ u ev rec OutData(conj Active(conj Record Tag)))).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ Map Path).
assert(Foot:forall en,reached preparation u Ya4 en ->Yx en=Yx u ->YbRF en ev rec/\YbqT en ev rec).
{ intros en Edge Eq;pose proof(YbQK u en ev rec Eq Pub)as Root;split.
- apply(YbpR en ev rec msg(path_mapped _ _ _ _ Mu Edge)Root Cells);[|exact Away].
unfold Yl;rewrite(f_equal fst Eq:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value.
- assert(AtOpen:YZ done_)by exact(YIz frame done_ _(path_mapped _ _ _ _ Map Enter)A Run Logic.I).
assert(Entry:YZ en).
{ unfold YZ,YaH in*;rewrite(f_equal snd Eq:globals en=globals u),(f_equal snd OutData:globals u=globals done_);exact AtOpen. }
assert(Pu:reached QG.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(Tu:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
apply(YiQH input ctxt s0 k en lower D Setters ltac:(pose proof(YiPT _ _ _ _ _ _ Prep Edge);lia) (Rows u en Pu Tu Edge Eq ltac:(rewrite Prep;cbn[snd];lia))ev rec msg);try assumption.
2:{ unfold Yl;rewrite(f_equal fst Eq:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value. }
eapply reached_trans;[eapply reached_child;[exact Path|apply seq_left_run]|exact Edge]. }
pose proof(YbQK s z ev rec Same(YbqV u s ev rec Mu Pub Gap Cells Foot Prep))as(E&R&K).
destruct(YbT z x _ _ _ _(YdQ z _ rec 24 R) (V:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
destruct(Ybr _ _ _ _ Store)as(_&G);exists ev,rec;split;[|exact(conj Gap(conj Cells(conj Layout Floor)))];unfold Yre;rewrite G;split;[exact E|split;[exact R|]].
unfold Yl;rewrite Keep;[exact K|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
Qed.
End QcTQ.
Module QcTR.
Import QcTO QcT5 QcTP.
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
Import QgE QAw.
Open Scope N_scope.
Import Qea Qam QZ QN QT.
Import FrameIterationWork QeG QgE.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab QbP.
Local Opaque evaluate.
Import QaH Qck QG.
Import SourceSemantics.
Import Qah Qcu QbP QiB Qac Qdg QaO QaK.
Import Parameters.
Import QY Q33 Qzr Qacf Qzg Qai Qaw Qar Qlr QfF Qrr QcS Qg2 QOd Qil QiK Qar5 Qar6 QZ Qap Qea Qip QeW.
Theorem YiQO input ctxt s0 k x lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->setter_tables_from start(lower+1) ->Y3d start lower ->lower<=clock x ->reached QG.entry_call start Ycj x ->exists ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\ YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\Yhy x ev(rec+n2w 103)%w.
Proof.
intros D start Prior Saved Setters Rows Low At.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
destruct(YiQM start x C At)as(s&z&Clock&Site&Store&Same&w&Snapshot).
destruct(YbeQ start s C Site)as(opening&u&frame&done_&ret&Earlier&Open&Enter&Run&Kind& (msg&Msg&Op) &InData&OutData&Path&Prep).
destruct(YbeO start opening msg C Open Op)as(proc&Time&Process&Ptr&_).
pose proof(YcTK start proc msg lower Map(YNg start lower Map Base Prior Saved)ltac:(lia)Process Ptr)as Extent.
pose proof(YcSQ start opening root_open lower Map Base Prior Saved eq_refl Open ltac:(lia))as Arenas.
assert(A:YZ frame)by(unfold YZ,YaH in*;rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(Ye8 input ctxt s0 k QG.entry_call(Yh guestFn_frame_open)frame(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Parent).
pose proof(Ye8 input ctxt s0 k QG.entry_call(Yh guestFn_frame_open)frame(strlit "cur_cont")D Enter ltac:(cbn;auto))as Cur.
pose proof(path_mapped _ _ _ _ Map Enter)as Mf.
destruct(Yd81 frame done_ parent(n2w 0)msg ret Mf A Extent Parent Cur Kind Msg Run)as(ev&rec&Returned&Active&Current&Gap&Cells&Value&Floor&Away).
assert(FA:YbQu frame).
{ destruct A as(h&fp&sp& (_&Fp&Sp) &_&_&Lo&Order&Hi&_).
exists fp,sp;auto 8. }
destruct(YbQv frame done_ ret(proj1 Mf)FA Run)as(allocated&Exact&Layout).
rewrite Returned in Exact;injection Exact as<-.
destruct(YcOC frame done_ parent(n2w 0)msg ret Mf Parent Cur Kind Msg Run)as(other&linked&Other&_&Linked&_&_&Logs&AddressOrder).
rewrite Returned in Other;injection Other as<-;rewrite Current in Linked;injection Linked as<-.
set(a:=(rec+n2w 103)%w).
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Layout as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(A32:w2n a=w2n rec+103)by(unfold a;apply YxH;lia).
assert(Above:scratchStart<=w2n a)by lia.
pose proof(YIz frame done_ _ Mf A Run Logic.I)as DoneArena.
destruct(YbqZ frame done_ ret(proj1 Mf)Run)as(_&cursor&Key&Order).
rewrite Current in Key;injection Key as<-.
assert(OpenedOrder:YeK(w2n a)(globals done_)).
{ destruct Order as(fp&sp&Fp&Sp&Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
assert(StartLogs:Yhy done_ ev a).
{ apply(YdyQ done_ ev a Logs);intros l data L Data;pose proof(AddressOrder l data L Data);lia. }
assert(FromOpen:Yhy u ev a).
{ apply(YuF done_ u ev a Layout StartLogs);intros addr _;exact(f_equal(fun m=>m addr)(f_equal fst OutData)). }
pose proof(path_mapped _ _ _ _ Map Path)as Mu.
assert(PrepLogs:Yhy s ev a).
{ refine(YdyU u s ev a(proj1 Mu)Layout FromOpen _ Prep).
intros en result value Depth In Call.
assert(Dp:reached QG.entry_call start Ya4 en).
{ eapply reached_trans;[eapply reached_child;[exact Path|apply seq_left_run]|exact Depth]. }
assert(Ev:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd In:globals en=globals u),(f_equal snd OutData:globals u=globals done_);exact Active. }
assert(Message:Yl en ev 112=panSem.Word msg).
{ unfold Yl;rewrite(f_equal fst In:memory en=memory u),(f_equal fst OutData:memory u=memory done_);exact Value. }
assert(EnLogs:Yhy en ev a).
{ apply(YuF u en ev a Layout FromOpen);intros addr _;exact(f_equal(fun m=>m addr)(f_equal fst In)). }
assert(G:globals en=globals done_)by exact(eq_trans(f_equal snd In)(f_equal snd OutData)).
assert(EnArena:YZ en)by(unfold YZ,YaH in*;rewrite G;exact DoneArena).
assert(EnOrder:YeK(w2n a)(globals en))by(rewrite G;exact OpenedOrder).
intros cell Later Region.
pose proof(path_mapped _ _ _ _ Map Dp)as Men.
assert(Pu:reached QG.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
assert(Tu:lower<=clock u)by(pose proof(evaluate_clock _ _ _ _ Prep);lia).
refine(YdyX en result ev msg value cell Men Ev Message Cells Extent _ _(YiQI input ctxt s0 k en lower D Setters ltac:(pose proof(YiPT _ _ _ _ _ _ Prep Depth);lia) (Rows u en Pu Tu Depth In ltac:(rewrite Prep;cbn[snd];lia))ev msg a Dp Ev Message Extent Layout Cells Above EnLogs EnArena EnOrder cell Later Region)Call).
- lia.
- destruct Region as[Below| ->];[lia|rewrite YxH by lia;lia].
}
assert(Curz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.Qip.YdyY u s(strlit "cur_cont")(proj1 Mu) (proj2 active_writer_table)(proj2 ProofBatch0066.Qip.depth_prepare_keeps_active_pair)Prep).
rewrite(f_equal snd OutData:globals u=globals done_);exact Current. }
assert(Evz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.Qip.YdyY u s(strlit "ev")(proj1 Mu) (proj1 active_writer_table)(proj1 ProofBatch0066.Qip.depth_prepare_keeps_active_pair)Prep).
rewrite(f_equal snd OutData:globals u=globals done_);exact Active. }
destruct(YbT z x(YfP(strlit "cur_cont")24)(Var Local(strlit "snapshot")) (rec+n2w 24)%w w(YdQ z _ rec 24 Curz)Snapshot Store)as(_&_&Keep).
destruct(Ybr _ _ _ _ Store)as(_&Globals).
exists ev,rec;rewrite Globals;split;[exact Evz|split;[exact Curz|split;[exact Layout|split;[exact Floor|split;[exact Gap|]]]]].
assert(After:Yhy x ev a).
{ apply(YuF s x ev a Layout PrepLogs);intros addr Later.
rewrite Keep.
- exact(f_equal(fun m=>m addr)(f_equal fst Same)).
- intro Eq;apply(f_equal w2n)in Eq;rewrite YxH in Eq by lia;lia. }
exact After.
Qed.
Theorem YiQP input ctxt s0 k x lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->setter_tables_from start(lower+1) ->Y3d start lower ->lower<=clock x ->reached QG.entry_call start Ycj x ->exists ev rec,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\ Yhy x ev(rec+n2w 16)%w.
Proof.
intros D start Prior Saved Setters Rows Low At.
destruct(YiQO input ctxt s0 k x lower D Prior Saved Setters Rows Low At)as(ev&rec&E&C&Fr&Floor&Gap&l&data&Older&Rest).
exists ev,rec;split;[exact E|split;[exact C|exists l,data;split;[|exact Rest]]].
destruct Fr as(_&Room&_);change scratchEnd with 2965299200 in Room.
rewrite YxH in Older by(change(dimword 64)with 18446744073709551616;lia).
rewrite YxH by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcTR.
Module QcTS.
Import QcT3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qv7 Qaj Qdg QsQ Qdx QZJ Qch Qap QZ Qcu Qag QJ Qaq Qaf Qac QQ QbI QG QN QT QcI Qak.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Import QaG Qbr Qah QY QaI Qai QbF.
Import QaH Qig Q2A Qkj Qlz QbBB Q1e Qakg Qgk QeW Q1W Qln Qv7 QPj QyN Qch QS8 QJ Qaq QsQ Qaa Qaw Qad7 Qaj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q17 Qgk Q1e Q2A Q0u QcK QeW Qap QG QQ QT QN QJ Qaa Qaw Qah QZ QY Qab QsQ Qig QPj QHK QyN Qaq Qlz Qai QaH Qdg QcI Qaj Qaf Qv7 QR4 QSm Qag Qcu.
Open Scope N_scope.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qgk Q1e Q2A Q0u QeW Qap QG QQ QT QN QJ Qaw Qah QZ QY Qab QsQ Qig QPj QHK QyN Qaq Qlz Qai QaH Qdg QcI Qaj Qaf Qv7 QR4 QSm Qag Qcu Qac Qaa QcK QbQo Q17.
Open Scope N_scope.
Import Ql8 QbQo Qa9v Qbq QS8 QaG QzZ QBz Qgk Qap QJd Qln QbQ Qch.
Example opening_arena_check:arena_check(YrI YbRP(strlit "frame_new"))Yf3=true.
Proof. vm_compute;reflexivity. Qed.
Import Ql8 Qmr QcT4.
Definition YiQQ {F}(field:word 64->word 64->Prop)(start:state 64 F)lower:=forall prep en ev rec msg,reached QG.entry_call start preparation prep ->lower<=clock prep ->opened_child_layout prep ev ->FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->reached preparation prep Ya4 en ->Yx en=Yx prep -> (exists rv fin,evaluate(Ya4,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart -> (forall a,a=(ev+n2w 112)%w \/field ev a ->YfAX en msg a).
Definition YiQR {F}:=@YiQQ F YeuJ.
Definition YiQS {F}:=@YiQQ F YfAM.
Theorem YiQT input ctxt s0 k lower(field:word 64->word 64->Prop): (forall ev a,field ev a ->YfAN ev a) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiQQ field start lower ->forall s en fin ev rec v,reached QG.entry_call start preparation s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->reached preparation s Ya4 en ->Yx en=Yx s ->evaluate(Ya4,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->forall a,field ev a ->memory fin a=memory en a.
Proof.
intros Class D start U P Setters Sites prep en fin ev rec v Site Ev Cur Fr Gap Inside Same Run Cut a Field.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
assert(Time:lower<=clock prep)by(pose proof(Yas _ _ _ _ Inside);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(Yd80 input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg&Value&Ext).
assert(A:YF en ev)by(unfold YF in*;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:Yl en ev 112=panSem.Word msg)by(unfold Yl in*;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:Yer ev)by(apply YlU;rewrite<-(proj2 Me);apply(Ycr en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
pose proof(Sites prep en ev rec msg Site Time Layout Cur Gap Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Cut)))V Ext)as Auth.
assert(Init:Qad7.word_locals start).
{ change(Qad7.word_locals s0);eapply YfAR;[exact D|apply Yd9b]. }
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(High:w2n ev<=w2n a).
{ destruct(YfAO _ _(Class ev a Field))as(i&Fits& ->);rewrite Yq by(cbn in Fits;intuition lia);lia. }
assert(Away:forall i,List.In i[48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ destruct(YfAO _ _(Class ev a Field))as(i&Fits& ->);intros j J Eq;apply(f_equal w2n)in Eq.
rewrite !Yq in Eq by(cbn in Fits,J;intuition lia);cbn in Fits,J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached Ya4 en p s ->YJ p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/cell=a ->YfJ b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(YfAY input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite Yq by lia|];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app[48;56;80] [64;72;184;192]i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
apply(YfAQ en fin ev msg v a Me A V Cells Fr Ext(Class ev a Field));[| |exact Run].
- intros p x At;exact(proj1(Yd9i QG.entry_call start p x(proj1 M)eq_refl Init(reached_trans _ _ _ _ _ _ Hit At))).
- intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold YFB in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
+exact(Yh0 body(set_locals ls(dec_clock x))a(YN _ _ C _ _ At) (Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(YN _ _ C _ _ At)Enter)r z Body).
+pose proof Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaN,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ C _ _ At)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in*.
assert(R:reached Ya4 en YaN entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:Yl x ev 112=panSem.Word msg).
{ apply(YbpX en x ev msg site args C V);try assumption.
apply(YbpZ en ev msg Me A Cells V Ext(proj1 Fr)).
intros;eapply Delegate;try eassumption;now left. }
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
pose proof(Yde6 start prep en entry lower ev rec a M(Yaa _ _ _ D)U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(pose proof(YiPR _ _ _ _ _ _ _ _ Run R Body);lia).
exact(YfAT input ctxt s0 k entry ev msg a r z D Global(eq_trans G A)Cells Msg Ext Floor Away(YbrI entry a _(path_mapped _ _ _ _ Me R)Ord) (Yd66 input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r(lower+1)a Setters Global Body Good End))Body Good).
Qed.
Theorem YiQU input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiQR start lower ->YfAL start lower.
Proof. exact(YiQT input ctxt s0 k lower YeuJ(fun ev a H=>or_introl H)). Qed.
Definition YiQV {F}(start:state 64 F)lower:=forall prep en ev rec msg,reached QG.entry_call start preparation prep ->lower<=clock prep ->opened_child_layout prep ev ->FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec+104<=w2n ev ->reached preparation prep Ya4 en ->Yx en=Yx prep -> (exists rv fin,evaluate(Ya4,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->Yl en ev 112=panSem.Word msg ->w2n msg+176<=scratchStart ->forall a,a=(ev+n2w 112)%w \/YfAN ev a ->Yg2o en msg a.
Theorem YiQW input ctxt s0 k lower field: (forall ev a,field ev a ->YfAN ev a) ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YiQV start lower ->YiQQ field start lower.
Proof.
intros Class D start Sites prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Choice.
assert(Field:addr=(ev+n2w 112)%w \/YfAN ev addr)by(destruct Choice;[now left|right;now apply Class]).
pose proof(Sites prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field)as Raw.
intros te count T Cnt Pos entry InDeleg site s f args b ls rt Site Call Sel Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Hit InDeleg)as At.
destruct Layout as((Lo&Hi&Al) &Ev&_).
assert(Off:exists i,List.In i[112;8;16;232;24;32;40] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|F];[exists 112;split;[now left|exact Eq]|].
destruct(YfAO _ _ F)as(i&I&E);exists i;split;[now right|exact E]. }
destruct Off as(i&Off&Eq).
change(w2n ev+280<=2965299200)in Hi.
assert(Range:w2n ev+280<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(High:scratchStart<=w2n addr)by(rewrite Eq,Yq by(cbn in Off;intuition lia);lia).
apply(YfW9 YcL entry b(set_locals ls(dec_clock s))addr(Ybz _ _ _ _ _ _ _ _ _ Site Call Enter)).
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _(YN _ _(proj1 M)_ _ Hit)depth_keeps_active InDeleg))as G.
assert(Active:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(now rewrite(f_equal snd Same:globals en=globals prep)).
refine(YfW8 input ctxt s0 k entry ev addr D At(eq_trans G Active)High _ _).
- intros j J Bad;rewrite Eq in Bad;apply(f_equal w2n)in Bad;rewrite !Yq in Bad by(cbn in Off,J;intuition lia).
cbn in Off,J;intuition lia.
- intros q u g xs body loc sh Visit Here SelG Diff E;destruct(Ybq7 g SelG)as[->|[->|Other]].
+exact(Ybq3 start u q xs body loc sh addr M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ At Visit)Here E High).
+exact(Ybq5 input ctxt s0 k entry q u xs body loc sh addr D At Visit Here E High).
+exact(Raw te count T Cnt Pos entry InDeleg q u g xs body loc sh Visit Here Other Diff E).
Qed.
Theorem YiQX input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YiPL start lower ->YiQV start lower.
Proof.
intros D start U P Raw prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field te count T Cnt Pos entry Deleg site s f args b ls rt Hit Here Class Diff Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as At.
pose proof(proj1 Layout)as Record.
assert(Active:YF en ev)by(unfold YF;rewrite(f_equal snd Same:globals en=globals prep);exact(proj1(proj2 Layout))).
assert(Room:w2n ev+280<=dimword 64)by(destruct Record as(_&Hi&_);unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Cells:Yer ev).
{ split;[exact Room|intros i Range Align;pose proof(path_mapped _ _ _ _ M At)as Me;rewrite<-(proj2 Me);exact(Yg07 en ev Me Record i ltac:(lia)Align)]. }
assert(Off:exists i,List.In i[112;8;16;232;24;32;40] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|F];[exists 112;split;[now left|exact Eq]|];destruct(YfAO _ _ F)as(i&I&E);exists i;split;[now right|exact E]. }
destruct Off as(i&Off& ->).
apply(YfW9 YcL entry b _ _(Ybz _ _ _ _ _ _ _ _ _ Hit Here Enter)).
refine(YiPK input ctxt s0 k en entry ev msg _ D(Raw prep en Root Time Depth Same Exit)At Deleg(preparation_depth_arenas start prep en lower M(Yaa _ _ _ D)U P Root Time Same)Active(proj1 Record)Cells Msg Ext _ _ _).
- rewrite Yq by(cbn in Off;intuition lia);pose proof(proj1 Record);lia.
- apply(Yg3m start en rec _(proj1 M)At);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite Yq by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia.
Qed.
End QcTS.
Module QcTT.
Import QcT4 QcT3 QcTS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qch QyN QbQo Qaw QcK Qaa QaG Qah QQ Qac Qai QJd Qmr QY QN Q17 QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiQY input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YiPL start lower ->YiQQ(fun ev a=>a=(ev+n2w 136)%w)start lower.
Proof.
intros D start U P Raw prep en ev rec msg Root Time Layout Cur Gap Depth Same Exit Msg Ext addr Field te count T Cnt Pos entry Deleg site s f args b ls rt Hit Here Class Enter.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Depth)as At.
pose proof(proj1 Layout)as Record.
assert(Active:YF en ev)by(unfold YF;rewrite(f_equal snd Same:globals en=globals prep);exact(proj1(proj2 Layout))).
assert(Room:w2n ev+280<=dimword 64)by(destruct Record as(_&Hi&_);unfold scratchEnd in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Cells:Yer ev).
{ split;[exact Room|intros i Range Align;pose proof(path_mapped _ _ _ _ M At)as Me;rewrite<-(proj2 Me);exact(Yg07 en ev Me Record i ltac:(lia)Align)]. }
assert(Off:exists i,List.In i[112;136] /\ addr=(ev+n2w i)%w).
{ destruct Field as[Eq|Eq];[exists 112|exists 136];split;cbn;auto. }
destruct Off as(i&Off& ->).
apply(YfW9 YcL entry b _ _(Ybz _ _ _ _ _ _ _ _ _ Hit Here Enter)).
refine(YiPK input ctxt s0 k en entry ev msg _ D(Raw prep en Root Time Depth Same Exit)At Deleg(preparation_depth_arenas start prep en lower M(Yaa _ _ _ D)U P Root Time Same)Active(proj1 Record)Cells Msg Ext _ _ _).
- rewrite Yq by(cbn in Off;intuition lia);pose proof(proj1 Record);lia.
- apply(Yg3m start en rec _(proj1 M)At);[rewrite(f_equal snd Same:globals en=globals prep);exact Cur|].
rewrite Yq by(cbn in Off;intuition lia);lia.
- intros j J Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(cbn in Off,J;intuition lia);cbn in Off,J;intuition lia.
Qed.
End QcTT.
Module QcTU.
Import QcT3 QcTS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qv7 Qaj Qdg QsQ Qdx QZJ Qch Qap QZ Qcu Qag QJ Qaq Qaf Qac QQ QbI QG QN QT QcI Qak.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Import Qar6 QaG Qbr Qah QY Qai QbF.
Import QaH Qig QbBB Q1e Qakg Qgk QeW Q1W Qln Qv7 QPj QyN Qch QS8 QJ Qaq QsQ Qaa Qaw Qad7 Qaj.
  Theorem YiQZ input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiQQ(fun ev a=>a=(ev+n2w 136)%w)start lower ->forall prep en ev rec,reached QG.entry_call start preparation prep ->lower<=clock prep ->YF prep ev ->FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->reached preparation prep Ya4 en ->Yx en=Yx prep -> (exists rv fin,evaluate(Ya4,en)=(Some(panSem.Return rv),fin) /\lower<=clock fin) ->YdyV en(ev+n2w 136)%w.
Proof.
intros D start U P Setters Sites prep en ev rec Site Time Ev Cur Fr Gap Inside Same Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
destruct(Yd80 input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg&Value&Ext).
assert(A:YF en ev)by(unfold YF in*;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:Yl en ev 112=panSem.Word msg)by(unfold Yl in*;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:Yer ev)by(apply YlU;rewrite<-(proj2 Me);apply(Ycr en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
assert(Layout:opened_child_layout prep ev)by(exact(conj Fr(conj Ev(ex_intro _ rec(conj Cur Gap))))).
pose proof(Sites prep en ev rec msg Site Time Layout Cur Gap Inside Same Exit V Ext)as Auth.
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
set(a:=(ev+n2w 136)%w).
assert(Ha:w2n a=w2n ev+136)by(unfold a;rewrite Yq by lia;reflexivity).
assert(Away:forall i,List.In i[48;56;80;64;72;184;192] ->a<>(ev+n2w i)%w).
{ intros j J Eq;apply(f_equal w2n)in Eq;rewrite Ha,Yq in Eq by(cbn in J;intuition lia);cbn in J;intuition lia. }
assert(Delegate:forall p s args b ls rt,reached Ya4 en p s ->YJ p(strlit "set_delegation")args ->QJ.entry_call s(strlit "set_delegation")args b ls rt ->forall cell,cell=(ev+n2w 112)%w \/cell=a ->YfJ b(set_locals ls(dec_clock s))cell).
{ intros p s args b ls rt At Here Enter cell Choice.
refine(YfAY input ctxt s0 k en ev msg cell D Hit A Cells V _ _ _ p s args b ls rt At Here Enter).
- destruct Choice as[->| ->];[rewrite Yq by lia|rewrite Ha];pose proof(proj1 Fr);lia.
- intros i J;destruct Choice as[->| ->];[|apply Away;exact(in_or_app[48;56;80] [64;72;184;192]i(or_intror J))].
intro E;apply(f_equal w2n)in E;destruct J as[<-|[<-|[<-|[<-|[]]]]];rewrite !Yq in E by lia;lia.
- apply Auth;destruct Choice as[->| ->];auto. }
intros site f args x body ls rt r z Sel Here At Enter Body Good.
unfold YFB in Sel;apply orb_true_iff in Sel as[S|S];apply bool_decide_spec in S;subst f.
- exact(Yh0 body(set_locals ls(dec_clock x))a(YN _ _ C _ _ At) (Delegate site x args body ls rt At Here Enter a(or_intror eq_refl))(_,_) (reached_root _ _) (QbI.checked_callee _ _ _ _ _ _(YN _ _ C _ _ At)Enter)r z Body).
- pose proof Enter as(vs&Args&Lookup&Tick).
assert(Fn:FLOOKUP Yi(strlit "prepare_dispatch")=Some([],(YaN,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(YN _ _ C _ _ At)Fn Lookup)as ->.
set(entry:=set_locals ls(dec_clock x))in*.
assert(R:reached Ya4 en YaN entry).
{ eapply reached_child;[exact At|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
assert(Msg:Yl x ev 112=panSem.Word msg).
{ apply(YbpX en x ev msg site args C V);try assumption.
apply(YbpZ en ev msg Me A Cells V Ext(proj1 Fr)).
intros;eapply Delegate;try eassumption;now left. }
pose proof(proj2(Yaf _ _(proj1 active_writer_table)_ en _ _ C depth_keeps_active At))as G.
pose proof(Yde6 start prep en entry lower ev rec a M(Yaa _ _ _ D)U P Site Time Layout Inside Same R Cur ltac:(lia))as Ord.
pose proof(reached_trans _ _ _ _ _ _ Hit R)as Global.
assert(Floor:scratchStart<=w2n a)by(pose proof(proj1 Fr);lia).
assert(End:lower+1<=clock z+1)by(destruct Exit as(rv&fin&Run&Cut);pose proof(YiPR _ _ _ _ _ _ _ _ Run R Body);lia).
exact(YfAT input ctxt s0 k entry ev msg a r z D Global(eq_trans G A)Cells Msg Ext Floor Away(YbrI entry a _(path_mapped _ _ _ _ Me R)Ord) (Yd66 input ctxt s0 k entry a _ D Global Floor Ord(timed_setter_frames start entry z r(lower+1)a Setters Global Body Good End))Body Good).
Qed.
End QcTU.
Module QcTV.
Import QcT4 QcT3 QcTS QcTU QcTO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZV QZ QT Qch QcS Qar6 Qea Qaw Qav Qcu Qil Qaa QbQ Qap QiK QfB QaG Qah Qce QbH Qacf Q4N QbP QQ QbF QaH Q33 Qzg Qdg QbER QOd Qrr Qkj Qe3 QwM Qac Qai Qzr Qay Qfd Qbr QS8 QbCJ QbCI QeW QJ Qaj Qme Qlr Qck Qlz QgE QfF QbFy QY QN QG Qao Qip Qar.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Local Example prepare_heap_checks:check_marks[]Ya4=true/\Yg8 Ya4=true/\ excludes_site Ynb Yno Ya4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem YiQa input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiQQ(fun ev a=>a=(ev+n2w 136)%w)start lower ->YiPL start lower ->forall prep en fin ev rec cut v,reached QG.entry_call start preparation prep ->lower<=clock prep ->YF prep ev ->FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->reached preparation prep Ya4 en ->Yx en=Yx prep ->scratchStart<=w2n cut ->w2n cut<w2n ev ->Yhy en ev cut ->YZ en ->YeK(w2n cut)(globals en) ->YcG en ev rec -> (forall a,YeP en ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n cut<w2n a/\w2n a<w2n ev)) ->evaluate(Ya4,en)=(Some(panSem.Return v),fin) ->lower<=clock fin ->YcG fin ev rec/\(forall a,YeP fin ev a ->YeP en ev a) /\ memory fin(ev+n2w 88)%w=memory en(ev+n2w 88)%w.
Proof.
intros D start U P Setters Auth136 Rows prep en fin ev rec cut v Site Time Ev Cur Fr Gap Inside Same Low Below Fresh Arena Order Pk Where Run Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Site Inside)as Hit.
pose proof(path_mapped _ _ _ _ M Hit)as Me;pose proof(proj1 Me)as C.
destruct(Yd80 input ctxt s0 k prep ev lower D U P Site Time Ev)as(msg&Value&Ext).
assert(A:YF en ev)by(unfold YF in*;now rewrite(f_equal snd Same:globals en=globals prep)).
assert(V:Yl en ev 112=panSem.Word msg)by(unfold Yl in*;now rewrite(f_equal fst Same:memory en=memory prep)).
assert(Cells:Yer ev)by(apply YlU;rewrite<-(proj2 Me);apply(Ycr en ev _ Me Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(YiQZ input ctxt s0 k lower D U P Setters Auth136 prep en ev rec Site Time Ev Cur Fr Gap Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Exit))))as Out136.
assert(Range:w2n ev+280<dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
pose proof(YI _ _ _ _ Run Me)as Mf.
assert(Keep:forall a,YeP en ev a ->memory fin a=memory en a).
{ intros a O.
assert(Cell:scratchStart<=w2n a/\w2n a<w2n ev+192/\YdyV en a).
{ destruct(Where a O)as[->|[->|(Hi&Lo)]].
- rewrite Yq by lia;split;[lia|split;[lia|]].
apply(YiQI input ctxt s0 k en lower D Setters ltac:(rewrite Run;exact Exit) (Rows prep en Site Time Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Exit))))ev msg cut Hit A V Ext Fr Cells Low Fresh Arena Order);[rewrite Yq by lia;lia|right;reflexivity].
- rewrite Yq by lia;split;[lia|split;[lia|exact Out136]].
- split;[lia|split;[lia|]].
exact(YiQI input ctxt s0 k en lower D Setters ltac:(rewrite Run;exact Exit) (Rows prep en Site Time Inside Same(ex_intro _ v(ex_intro _ fin(conj Run Exit))))ev msg cut Hit A V Ext Fr Cells Low Fresh Arena Order a Hi(or_introl Lo)). }
destruct Cell as(Sc&Bl&Calls).
exact(YdyX en fin ev msg v a Me A V Cells Ext Sc Bl Calls Run). }
assert(O88:YeP en ev(ev+n2w 88)%w)by(destruct Pk as(tab&keys&nodes&ord&cap&size&stride&P136&_);left;exists tab;split;[exact P136|left;reflexivity]).
split;[|split;[intros a O;exact(YfHB en fin ev rec a Pk Keep O)|exact(Keep _ O88)]].
apply(YoF en fin ev rec Pk(YCh en fin Me Mf));[|exact Keep].
intros low L;destruct prepare_heap_checks as(Marks&Pure&No).
exact(YGM Ya4 en fin low _ C Marks Pure No L Run I).
Qed.
  Theorem YiQb input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiQQ(fun ev a=>a=(ev+n2w 136)%w)start lower ->YiPL start lower ->forall prep s ev rec cut,reached QG.entry_call start preparation prep ->lower<=clock prep ->YF prep ev ->FLOOKUP(globals prep)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n cut ->w2n cut<w2n ev -> (forall en,reached preparation prep Ya4 en ->Yx en=Yx prep ->Yhy en ev cut/\YZ en/\YeK(w2n cut)(globals en)) ->YcG prep ev rec -> (forall a,YeP prep ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n cut<w2n a/\w2n a<w2n ev)) ->evaluate(preparation,prep)=(None,s) ->lower<=clock s ->YcG s ev rec/\(forall a,YeP s ev a ->YeP prep ev a) /\ memory s(ev+n2w 88)%w=memory prep(ev+n2w 88)%w.
Proof.
intros D start U P Setters Auth136 Rows prep s ev rec cut Site Time Ev Cur Fr Gap Low Below Hyp Pk Where Run Exit.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Mp.
pose proof(YI _ _ _ _ Run Mp)as Ms.
destruct(Qay.Yaz YA preparation prep)as(cost&Work).
destruct(YDx prep s cost(proj1 Mp)Run Work)as[(Same&_)|(en&z&value&i&Ce&In&Call&W&Out&Cost&Dom&Visit)].
- destruct(YfHG prep s ev rec Same Mp Ms Pk)as(A&B);split;[exact A|split;[exact B|exact(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst Same))]].
- assert(Men:mapped en)by(split;[exact Ce|rewrite Dom;exact(proj2 Mp)]).
destruct(YfHG prep en ev rec In Mp Men Pk)as(Pen&Oen).
destruct(Hyp en Visit In)as(Fresh&Arena&Order).
destruct(YiQa input ctxt s0 k lower D U P Setters Auth136 Rows prep en z ev rec cut value Site Time Ev Cur Fr Gap Visit In Low Below Fresh Arena Order Pen(fun a A=>Where a(Oen a A))Call ltac:(pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Run Call);lia))as(Pz&Oz&Kz).
pose proof(YI _ _ _ _ Call Men)as Mz.
destruct(YfHG z s ev rec Out Mz Ms Pz)as(Ps&Os).
split;[exact Ps|split;[intros a A;exact(Oen a(Oz a(Os a A)))|]].
rewrite(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst Out:memory s=memory z)),Kz;exact(f_equal(fun m=>m(ev+n2w 88)%w)(f_equal fst In:memory en=memory prep)).
Qed.
  Theorem YiQc input ctxt s0 k x lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiQQ(fun ev a=>a=(ev+n2w 136)%w)start lower ->YiPL start lower ->YfAL start lower ->lower+1<=clock x ->reached QG.entry_call start Ycj x ->exists ev rec l,FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\ YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\YcG x ev rec/\ (forall a,YeP x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/(w2n rec+104<=w2n a/\w2n a<w2n ev)) /\ YEY x ev rec l/\Yl x ev 88=panSem.Word l.
Proof.
intros D start U P Setters Auth136 Rows OpF Low At.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
destruct(YbeP start x C At)as(s&z&Clock&Site&Store&Same&w&Snapshot).
destruct(YbeQ start s C Site)as(opening&u&frame&done_&ret&Earlier&Open&Enter&Run&Kind& (msg&Msg&Op) &InData&OutData&Path&Prep).
destruct(YbeO start opening msg C Open Op)as(proc&Time&Process&Ptr&_).
pose proof(YcTK start proc msg(lower+1)Map(YNg start(lower+1)Map Base U P)ltac:(lia)Process Ptr)as Extent.
pose proof(YcSQ start opening root_open(lower+1)Map Base U P eq_refl Open ltac:(lia))as Arenas.
assert(A:YZ frame)by(unfold YZ,YaH in*;rewrite(f_equal snd InData:globals frame=globals opening);exact Arenas).
destruct(Ye8 input ctxt s0 k QG.entry_call(Yh guestFn_frame_open)frame(strlit "ev")D Enter ltac:(cbn;auto))as(parent&Parent).
pose proof(Ye8 input ctxt s0 k QG.entry_call(Yh guestFn_frame_open)frame(strlit "cur_cont")D Enter ltac:(cbn;auto))as Prev.
pose proof(Ye8 input ctxt s0 k QG.entry_call(Yh guestFn_frame_open)frame(strlit "evm_empty")D Enter ltac:(cbn;auto))as EmptyFrame.
pose proof(path_mapped _ _ _ _ Map Enter)as Mf.
destruct(Yd81 frame done_ parent(n2w 0)msg ret Mf A Extent Parent Prev Kind Msg Run)as(ev&rec&Returned&Active&Current&Gap&Cells&Value&Floor&Away).
assert(FA:YbQu frame).
{ destruct A as(h&fp&sp& (_&Fp&Sp) &_&_&Lo&Order&Hi&_).
exists fp,sp;auto 8. }
destruct(YbQv frame done_ ret(proj1 Mf)FA Run)as(allocated&Exact&Layout).
rewrite Returned in Exact;injection Exact as<-.
set(a:=(rec+n2w 103)%w).
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Layout as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
assert(A32:w2n a=w2n rec+103)by(unfold a;apply YxH;lia).
assert(Above:scratchStart<=w2n a)by lia.
assert(Below:w2n a<w2n ev)by lia.
pose proof(YIz frame done_ _ Mf A Run Logic.I)as DoneArena.
destruct(YbqZ frame done_ ret(proj1 Mf)Run)as(_&cursor&Key&Order).
rewrite Current in Key;injection Key as<-.
assert(OpenedOrder:YeK(w2n a)(globals done_)).
{ destruct Order as(fp&sp&Fp&Sp&Range);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]]. }
destruct(YcOC frame done_ parent(n2w 0)msg ret Mf Parent Prev Kind Msg Run)as(other&linked&Other&_&Linked&_&_&Logs&AddressOrder).
rewrite Returned in Other;injection Other as<-;rewrite Current in Linked;injection Linked as<-.
assert(StartLogs:Yhy done_ ev a).
{ apply(YdyQ done_ ev a Logs);intros l data L Data;pose proof(AddressOrder l data L Data);lia. }
assert(FromOpen:Yhy u ev a).
{ apply(YuF done_ u ev a Layout StartLogs);intros addr _;exact(f_equal(fun m=>m addr)(f_equal fst OutData)). }
pose proof(path_mapped _ _ _ _ Map Path)as Mu.
pose proof(YI _ _ _ _ Run Mf)as Md.
assert(EmptyDone:empty_word done_).
{ pose proof(Ye8 input ctxt s0 k QG.entry_call _ u(strlit "evm_empty")D Path ltac:(cbn;auto))as(e&Ee).
exists e;rewrite<-(f_equal snd OutData:globals u=globals done_);exact Ee. }
destruct(Yf94 input ctxt s0 k frame done_(n2w 0)msg ret D Enter Kind Msg Run DoneArena EmptyDone)as(child&rec' &Ret' &Cur' &_&Full).
rewrite Returned in Ret';injection Ret' as<-;rewrite Current in Cur';injection Cur' as<-.
pose proof(Full ltac:(destruct Layout as(_&Roof&_);lia))as Pd.
destruct(YfRp input ctxt s0 k frame done_(n2w 0)msg ret D Enter Kind Msg Run DoneArena EmptyDone)as(child&rec' &Ret' &Cur' &Where).
rewrite Returned in Ret';injection Ret' as<-;rewrite Current in Cur';injection Cur' as<-.
destruct(Yf9Q frame done_ parent(n2w 0)msg ret Mf EmptyFrame Parent Prev Kind Msg Run)as(child&rec' &l&Ret' &Cur' &L88&Pl).
rewrite Returned in Ret';injection Ret' as<-;rewrite Current in Cur';injection Cur' as<-.
destruct(YfHG done_ u ev rec OutData Md Mu Pd)as(Pu&Ou).
assert(Gu:globals u=globals done_)by exact(f_equal snd OutData).
assert(SiteU:reached QG.entry_call start preparation u)by(eapply reached_child;[exact Path|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Prep)as Tp.
assert(ActU:YF u ev)by(unfold YF;rewrite Gu;exact Active).
assert(CurU:FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gu;exact Current).
assert(Hyp:forall en,reached preparation u Ya4 en ->Yx en=Yx u ->Yhy en ev a/\YZ en/\YeK(w2n a)(globals en)).
{ intros en Depth In.
assert(G:globals en=globals done_)by exact(eq_trans(f_equal snd In)(f_equal snd OutData)).
split;[|split;[unfold YZ,YaH in*;rewrite G;exact DoneArena|rewrite G;exact OpenedOrder]].
apply(YuF u en ev a Layout FromOpen);intros addr _;exact(f_equal(fun m=>m addr)(f_equal fst In)). }
assert(WhereU:forall c,YeP u ev c ->c=(ev+n2w 88)%w \/c=(ev+n2w 136)%w \/(w2n a<w2n c/\w2n c<w2n ev)).
{ intros c O;destruct(Where c(Ou c O))as[E|[E|(Lo&Hi)]];[left;exact E|right;left;exact E|right;right;lia]. }
destruct(YiQb input ctxt s0 k lower D U P Setters Auth136 Rows u s ev rec a SiteU ltac:(lia)ActU CurU Layout Gap Above Below Hyp Pu WhereU Prep ltac:(lia))as(Ps&Os&K88s).
assert(Ops:forall j,(j=8 \/j=232) ->memory s(ev+n2w j)%w=memory u(ev+n2w j)%w).
{ intros j J.
assert(Af:YeuJ ev(ev+n2w j)%w)by(exists j;split;[destruct J as[-> | ->];cbn;tauto|reflexivity]).
destruct(Yaz YA preparation u)as(jj&W).
destruct(YDx u s jj(proj1 Mu)Prep W)as[(Eq&_)|(en&fin&v&cost&C' &SameE&Body&Grade&End&_&_&Inside)].
- now rewrite(f_equal fst Eq:memory s=memory u).
- assert(Cut:lower<=clock fin)by(pose proof(Ya7 _ _ _ _ _ _ _ _ Inside Prep Body);lia).
rewrite(f_equal fst End:memory s=memory fin),(OpF u en fin ev rec v SiteU ActU CurU Layout Gap Inside SameE Body Cut _ Af).
now rewrite(f_equal fst SameE:memory en=memory u). }
pose proof(path_mapped _ _ _ _ Map At)as Mx.
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
assert(Mz:mapped z).
{ destruct(evaluate_invariants _ _ _ _ Store)as(Dz&_&_&_&_&_&Cz&_).
split;[rewrite<-Cz;exact(proj1 Mx)|rewrite<-Dz;exact(proj2 Mx)]. }
assert(Sz:Yx z=Yx s)by exact Same.
destruct(YfHG s z ev rec Sz Ms Mz Ps)as(Pz&Oz).
assert(Curz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.Qip.YdyY u s(strlit "cur_cont")(proj1 Mu) (proj2 active_writer_table)(proj2 ProofBatch0066.Qip.depth_prepare_keeps_active_pair)Prep).
rewrite Gu;exact Current. }
assert(Evz:FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev)).
{ rewrite(f_equal snd Same:globals z=globals s).
rewrite(ProofBatch0066.Qip.YdyY u s(strlit "ev")(proj1 Mu) (proj1 active_writer_table)(proj1 ProofBatch0066.Qip.depth_prepare_keeps_active_pair)Prep).
rewrite Gu;exact Active. }
assert(WhereZ:forall c,YeP z ev c ->c=(ev+n2w 88)%w \/c=(ev+n2w 136)%w \/(w2n rec+104<=w2n c/\w2n c<w2n ev))by(intros c O;exact(Where c(Ou c(Os c(Oz c O))))).
destruct(Yfa2 z x ev rec w Mz Mx Curz Snapshot Store Layout Gap Pz WhereZ)as(Px&Ox&Kx).
destruct(Yfa1 z x rec w Curz Snapshot Store)as(Gx&_).
assert(Mzs:memory z=memory s)by exact(f_equal fst Same).
assert(Mud:memory u=memory done_)by exact(f_equal fst OutData).
assert(F8:forall j,(j=8 \/j=232) ->memory x(ev+n2w j)%w=memory done_(ev+n2w j)%w).
{ intros j J;rewrite(Kx j ltac:(destruct J as[-> | ->];auto)),Mzs,(Ops j J),Mud;reflexivity. }
assert(F88:memory x(ev+n2w 88)%w=memory done_(ev+n2w 88)%w)by(rewrite(Kx 88 ltac:(auto)),Mzs,K88s,Mud;reflexivity).
exists ev,rec,l;rewrite Gx.
split;[exact Evz|split;[exact Curz|split;[exact Layout|split;[exact Floor|split;[exact Gap|split;[exact Px|split]]]]]].
- intros c O;exact(WhereZ c(Ox c O)).
- split.
+intros base cap B8 B232;apply Pl;unfold Yl in*;[rewrite<-(F8 8(or_introl eq_refl));exact B8|rewrite<-(F8 232(or_intror eq_refl));exact B232].
+unfold Yl in*;rewrite F88;exact L88.
Qed.
End QcTV.
Module Quf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QZ QT Qap QdI Qna QJ Qab Qck QvI QG QiH.
Open Scope N_scope.
Import Qil QiK.
Import QiX QmD QjF Q3W.
  Definition Yit {F}(start:state 64 F)(cut:N):=forall x en r fin ev rec msg,cut<=clock x ->reached QG.entry_call start Ycj x ->reached QG.entry_call start prologue en ->Yj en=Yj x ->Yre x ev rec ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->evaluate(prologue,en)=(r,fin) ->Yb6d r ->cut<=clock fin ->Yl en ev 112=Word msg ->~YiP en msg ->Yfue en.
Lemma Y4F {F}(start:state 64 F)low high:low<=high ->Yit start low ->Yit start high.
Proof.
intros Le Sites x en r fin ev rec msg Cut Origin Site Frame Root Fr Floor Gap Run End Time Ptr Busy.
exact(Sites x en r fin ev rec msg ltac:(lia)Origin Site Frame Root Fr Floor Gap Run End ltac:(lia)Ptr Busy).
Qed.
End Quf.
Module QcTW.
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
Import QPQ QbX0 QbX2 QZ QT Qag Qa4 QgH QdX Qh6 Qcu Qil Qaa QbQ Qap QfB QaG QbP QaV QQ QwM Qac QjF QdI QbCI QbB0 QJ Qab Qaj QY QN QG QbB4 Qk1 QA9 QfP Qae QaU Q4N.
Open Scope N_scope.
Local Opaque evaluate.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Local Example heap_key_handler:forallb(fun k=>call_global_check k(preserves_key k 5)YnY)[strlit "heap_ptr"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YiQd input ctxt s0 k s t ev rec ret cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_frame_start)s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YcG s ev rec -> (forall a,YeP s ev a ->scratchStart<=w2n a) -> (forall a,YeP s ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) -> (forall en,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->forall r z,evaluate(prologue,en)=(r,z) ->Yah r ->clock t<=clock z ->forall a,YeP s ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->YxS en a) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yhy s ev cut ->scratchStart<=w2n cut ->YgM4 t ev/\ YcG t ev rec/\(forall a,YeP t ev a ->YeP s ev a) /\ memory t(ev+n2w 8)%w=memory s(ev+n2w 8)%w/\memory t(ev+n2w 232)%w=memory s(ev+n2w 232)%w/\ memory t(ev+n2w 88)%w=memory s(ev+n2w 88)%w.
Proof.
intros D start M Rs Empty Act Cur Fr Gap Rlow Pk Scr Out Move Run Fresh High.
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
destruct(YW9 _ _ _(proj1 Ms)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(reached_trans _ _ _ _ _ _ Rs Site)as Ren.
assert(Mem:memory en=memory s)by exact(f_equal memory Entry).
assert(Glo:globals en=globals s)by exact(f_equal globals Entry).
assert(MG:Yx en=Yx s)by(unfold Yx;rewrite Mem,Glo;reflexivity).
destruct(YfHE s s en ev rec MG Ms Men(conj Pk(conj(fun a A=>A)(conj eq_refl(conj eq_refl eq_refl)))))as(Pen&Oen&_&_&_).
assert(Ev:FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev))by exact Act.
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite Glo;exact Cur. }
assert(Mid:exists rr,evaluate(prologue,en)=(rr,z) /\Yah rr/\ FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals before)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr") /\ forall a,Yfq ev rec a ->memory before a=memory z a).
{ destruct Path as[(v&B&_&S)|(v&handler&B&Err&S&Ch&Catch)].
- exists(Some(panSem.Return v));rewrite(f_equal globals S:globals before=globals z),(f_equal memory S:memory before=memory z).
split;[exact B|split;[exact Logic.I|split;[exact(proj2(Bind _ B))|split;[reflexivity|intros a _;reflexivity]]]].
- destruct(Yiv handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(YiN z(strlit "evm_empty")).
refine(Yuv _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(Ypr st u ev rec err rv[strlit "heap_ptr"]heap_key_handler Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YNU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
exists(Some(panSem.Exception(strlit "EvmErr")v));rewrite(f_equal globals Res:globals before=globals u),(f_equal memory Res:memory before=memory u).
split;[exact B|split;[reflexivity|split;[exact Cu|split]]].
+rewrite(Keys _(or_introl eq_refl));exact(f_equal(fun g=>FLOOKUP g(strlit "heap_ptr"))Gs).
+intros a Away;rewrite(Safe a Away);exact(f_equal(fun m=>m a)(f_equal memory Hst:memory st=memory z)). }
destruct Mid as(rr&B&Flow&Rb&Hb&Kb).
pose proof(YaP _ _ _ _ Site)as Zt;rewrite Run,B in Zt;cbn[snd]in Zt.
specialize(Move en Site Entry rr z B Flow Zt).
destruct(YLE _ _ _ _ Rb Tail)as(G&W).
assert(Gt:globals t=globals before)by(rewrite(f_equal globals End:globals t=globals last);exact G).
assert(Kt:forall a,Yfq ev rec a ->memory t a=memory z a).
{ intros a Away;rewrite(f_equal memory End:memory t=memory last),<-(Kb a Away).
destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))]. }
pose proof(YI _ _ _ _ B Men)as Mz.
pose proof(YI _ _ _ _ Run Ms)as Mt.
destruct(YfHF input ctxt s0 k en z rr ev rec D M Ren ltac:(unfold YF;rewrite Glo;exact Ev)Fr Pen(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A)) (fun a A=>Move a ltac:(destruct A as[O|R];[left;exact(Oen a O)|right;exact R]))B Flow)as(Pz&Oz&K8&K232&K88).
assert(Hpz:exists hp,Yn z hp)by(destruct Pz as(tab&keys&nodes&ord&cap&size&stride&_&R&_);destruct(ready_heap z _ _ _ _ _ _ _ R)as(hp&H&_);exists hp;exact H).
destruct Hpz as(hp&Hpz).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Bank:forall j,(j=8 \/j=232 \/j=88) ->Yfq ev rec(ev+n2w j)%w).
{ intros j J;split;[intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];destruct J as[-> |[-> | ->]];rewrite !Off in E by lia;lia|intro E;apply(f_equal(@w2n 64))in E;destruct J as[-> |[-> | ->]];rewrite Off,R32 in E by lia;lia]. }
assert(Keep:forall a,YeP z ev a ->memory t a=memory z a)by(intros a A;exact(Kt a(Yf9S z ev rec hp a(YfC z ev rec Pz)Fr Hpz Rlow A))).
split.
2:{
split;[|split;[|split;[|split]]].
- apply(YoF z t ev rec Pz(YCh z t Mz Mt));[|exact Keep].
intros low(h&H&L);exists h;rewrite Gt,Hb;exact(conj H L).
- intros a A;apply Oen,Oz;exact(YfHB z t ev rec a Pz Keep A).
- rewrite(Kt _(Bank 8(or_introl eq_refl))),K8;exact(f_equal(fun m=>m(ev+n2w 8)%w)Mem).
- rewrite(Kt _(Bank 232(or_intror(or_introl eq_refl)))),K232;exact(f_equal(fun m=>m(ev+n2w 232)%w)Mem).
- rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl)))),K88;exact(f_equal(fun m=>m(ev+n2w 88)%w)Mem).
}
assert(Fen:Yhy en ev cut).
{ unfold Yhy,Yl;rewrite Mem;exact Fresh. }
destruct(YgMA input ctxt s0 k en z rr ev rec cut D M Ren ltac:(unfold YF;rewrite Glo;exact Ev)Fr Pen(fun a A=>Move a(or_introl(Oen a A)))Fen High B Flow)as(l&data&Lo&Buf&Header&Slot&Data&Size).
exists l,data;split;[exact Lo|split;[exact Buf|split;[exact Header|]]].
assert(HeaderKeep:forall i,List.In i[0;16] ->Yl t l i=Yl z l i).
{ intros i I;apply Keep;right;exists l;split;[exact Slot|exists i;split;[cbn in I|-*;tauto|reflexivity]]. }
rewrite !HeaderKeep by(cbn;auto);split;[|auto].
unfold Yl;rewrite(Kt _(Bank 88(or_intror(or_intror eq_refl))));exact Slot.
Qed.
End QcTW.
Module QcTX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT Qav Qil Qap QiK Qce QbH QbF QaH Qdg Qe3 Qfd QbCJ QJ QfF QN.
Open Scope N_scope.
Local Opaque evaluate.
Local Opaque Yi guestAst.
Local Example prepare_heap_checks:check_marks[]Ya4=true/\Yg8 Ya4=true/\ excludes_site Ynb Yno Ya4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
      End QcTX.
Module QcTY.
Import QcT5 QcTQ QcTR QhQ QcTT QcTV QcTS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qng Qaa QaV QbQ QaG SiteTracker QbF QY Qx4.
Import Qwz QVF QQi Qag Qcu QiB Qak QZ QT Qap Qai QdI Qna Qaf QJ Qab Qck QN QG Qip Qil QiK QeW QQ Qah Qac QiX QmD QjF QcS.
Import Base.
Import panLang.
Import SourceSemantics.
Import QT Qah QQ QbF Qac Qai Qaf QJ QY QN QG Qak QZ Qap QaG QdI QjF QcK QcS Qaj.
Import Parameters.
Import extra.
Import QeW Q17 Q0u QcK QyN QHK Qa7.
Import QbES QbBM QbBJ QBR Qq3 Qip QbBL Qai Qck QcS Qab QbF.
Import Qil SiteTracker.
Import QiK Qaa QjF QaG QQ QbQ Qdx Qaj QdI QG QJ Qaf QN QT QY QaV QVF Qap Qag Qcu QiX QZ Q8R QmV QbR5 QQi.
Import list.
Import QZE Q8x QbBr QbBs QbBu QbBz QBR Qcu Qag Qap QG QJ Qaf QN QT QY Qk2 QaQ QaV Qq3 SiteEm.
Import QVF QmV QbR0 QbR1 QbR2 QbR3 QbR4 Qaa Qna Qng Qn2 QnN QjF Qip QiK.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QGm Quf.
Local Opaque evaluate Yi guestAst.
Theorem YiQe input ctxt s0 k cut x en r fin ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->setter_tables_from start(cut+1) ->Y3d start cut ->Yit start cut ->cut<=clock x ->reached QG.entry_call start Ycj x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->reached QG.entry_call start prologue en ->Yj en=Yj x ->evaluate(prologue,en)=(r,fin) ->Yah r ->cut<=clock fin ->forall cell,w2n rec<=w2n cell ->YxS en cell.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiQN input ctxt s0 k x cut D U P Setters Auth Time At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YN _ _ C0 _ _ Site).
destruct(Ydyb start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
destruct(Yl en ev 112)as[msg]eqn:Ptr.
intros cell Later.
destruct(classic(YiP en msg))as[Quiet|Busy].
{ assert(NoErr:r<>Some Error)by(intro E;subst r;contradiction).
destruct(YazM en fin ev msg r Even Ptr Run NoErr)as(D1&D2).
intros q caller args body ls rt Hit Here.
exact(False_rect _(Y6f en caller q args ev msg Ce Even D1 Ptr D2 Quiet Hit Here)). }
assert(Scopes:forall w,scratchStart<=w2n w ->YeK(w2n w)(globals en) ->YxS en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
apply Scopes;[lia|].
rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia.
Qed.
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
Import SourceSemantics.
Import Parameters.
Import Q8h QbX0 QZ QT Qag Qcu Qil Qaa QbQ Qap QfB QaG Qah QgJ QbP QQ QaH QwM Qac Qai QbCJ QjF QdI Qaf QeW QkR QJ Qab Qaj Qgz Qck QN QG Qip Qak QaA QY QcTW QaV.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Quf.
Local Opaque evaluate Yi guestAst.
Theorem YiQf input ctxt s0 k x y ev rec cut:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Ycj x ->evaluate(Qck.start_call,x)=(None,y) ->empty_word x ->YF x ev ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->YcG x ev rec -> (forall a,YeP x ev a ->scratchStart<=w2n a) -> (forall a,YeP x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a) -> (forall a,YeP x ev a ->w2n rec<=w2n a) ->YC QG.entry_call start cut ->YB QG.entry_call start cut ->setter_tables_from start(cut+1) ->Y3d start cut ->Yit start cut ->cut<=clock y ->Yhy x ev(rec+n2w 103)%w ->YgM4 y ev/\ YcG y ev rec/\(forall a,YeP y ev a ->YeP x ev a) /\ memory y(ev+n2w 8)%w=memory x(ev+n2w 8)%w/\memory y(ev+n2w 232)%w=memory x(ev+n2w 232)%w/\ memory y(ev+n2w 88)%w=memory x(ev+n2w 88)%w.
Proof.
intros D start M At Call Empty Act Cur Fr Gap Rlow Pk Scr Out Bound U P Se Auth Sites Time Fresh.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(YI _ _ _ _ Call Mx)as My.
pose proof(evaluate_clock _ _ _ _ Call)as Le.
pose proof(Yerq _ _ _ _ _ Call)as Tick.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last& [= <-] &L&Body&_& ->).
destruct(QgJ.YeOg)as(ps&Fn).
pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(En:QJ.entry_call x(strlit "frame_start")[](Yh guestFn_frame_start)ls sh).
{ exists[];split;[reflexivity|split;[exact L|exact Tick]]. }
assert(Act2:reached QG.entry_call start(Yh guestFn_frame_start)entry).
{ refine(reached_child _ _ Qck.start_call x _ _ _(called_run _ _ _ _ _ _ _ En)).
exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _)). }
pose proof(path_mapped _ _ _ _ M Act2)as Men.
assert(MG:Yx entry=Yx x)by reflexivity.
destruct(YfHG x entry ev rec MG Mx Men Pk)as(Pen&Oen).
assert(High:scratchStart<=w2n(rec+n2w 103)%w).
{ rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
assert(Move:forall en,reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->forall r z,evaluate(prologue,en)=(r,z) ->Yah r ->clock last<=clock z ->forall a,YeP entry ev a \/a=(ev+n2w 8)%w \/a=(ev+n2w 232)%w ->YxS en a).
{ intros en Here Frame r z Run Good Z a A.
change(cut<=clock last)in Time.
refine(YiQe input ctxt s0 k cut x en r z ev rec D U P Se Auth Sites(N.le_trans _ _ _ Time Le)At Act Cur(reached_trans _ _ _ _ _ _ Act2 Here)Frame Run Good(N.le_trans _ _ _ Time Z)a _).
destruct A as[Own|[-> | ->]];[exact(Bound a(Oen a Own))| |];destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YiQd input ctxt s0 k entry last ev rec ret(rec+n2w 103)%w D M Act2 Empty Act Cur Fr Gap Rlow Pen(fun a A=>Scr a(Oen a A))(fun a A=>Out a(Oen a A))Move Body Fresh High)as(Log&Pl&Ol&K8&K232&K88).
split;[exact Log|].
pose proof(YI _ _ _ _ Body Men)as Ml.
destruct(YfHG last(set_locals(locals x)last)ev rec eq_refl Ml My Pl)as(Py&Oy).
split;[exact Py|split;[intros a A;exact(Oen a(Ol a(Oy a A)))|split;[exact K8|split;[exact K232|exact K88]]]].
Qed.
Theorem YiQg input ctxt s0 k lower head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->Yih start lower ->Yit start(lower+1) ->reached QG.entry_call start driver head ->lower+1<=clock head ->YJF head.
Proof.
intros D start U P Setters Rows Sites At Time ev rec Ev Cur.
pose proof(proj1(Ym0 start lower(lower+1)ltac:(lia)Rows))as Auth.
pose proof(YiQY input ctxt s0 k lower D U P(proj2 Rows))as Auth136.
pose proof(YiQX input ctxt s0 k lower D U P(proj2 Rows))as Fields.
pose proof(YiQU input ctxt s0 k lower D U P Setters(YiQW input ctxt s0 k lower _(fun ev a H=>or_introl H)D Fields))as OpF.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ _ _ _ D)]).
destruct(YcN7 _ _ C At)as(x&y&Cl&Cy&Xt&Call&End).
assert(Cx:=YN _ _ C _ _ Xt).
assert(Eq:globals head=globals y)by exact(f_equal snd End).
unfold YF in Ev;rewrite Eq in Ev,Cur.
rewrite(Yao _ _(proj1 active_writer_table)(Qck.start_call,x)Cx eq_refl _ _ Call)in Ev.
rewrite(Yao _ _(proj2 active_writer_table)(Qck.start_call,x)Cx eq_refl _ _ Call)in Cur.
destruct(YiQc input ctxt s0 k x lower D U P Setters Auth136(proj2 Rows)OpF ltac:(lia)Xt)as(ev' &rec' &l&Evx&Curx&Fr&Rlow&Gap&Px&Where&Pl&L88).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev))in Ev;rewrite Evx in Ev;injection Ev as ->.
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Curx in Cur;injection Cur as ->.
pose proof(Ye8 input ctxt s0 k _ _ x(strlit "evm_empty")D Xt ltac:(cbn;auto))as Empty.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Scr:forall a,YeP x ev a ->scratchStart<=w2n a)by(intros a A;destruct(Where a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
assert(Out:forall a,YeP x ev a ->a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev \/w2n ev+280<=w2n a)by(intros a A;destruct(Where a A)as[E|[E|(_&Hi)]];[left;exact E|right;left;exact E|right;right;left;exact Hi]).
destruct(YiQO input ctxt s0 k x(lower+1)D U P(YiC _ _ Setters)Auth ltac:(lia)Xt)as(e&r&E&R&_&_&_&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Bound:forall a,YeP x ev a ->w2n rec<=w2n a)by(intros a A;destruct(Where a A)as[->|[->|(Lo&_)]];[rewrite Off by lia;lia|rewrite Off by lia;lia|lia]).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
pose proof(YI _ _ _ _ Call Mx)as My.
pose proof(path_mapped _ _ _ _ M At)as Mh.
destruct(YiQf input ctxt s0 k x y ev rec(lower+1)D M Xt Call Empty Evx Curx Fr Gap Rlow Px Scr Out Bound U P(YiC _ _ Setters)Auth Sites ltac:(lia)Fresh)as((q&data&Above&_&_&Handle&Ptr&Cap) &Py&Oy&K8&K232&K88).
destruct(YfHG y head ev rec End My Mh Py)as(Ph&Oh).
pose proof(f_equal fst End:memory head=memory y)as Mhy.
assert(Slot:Yl head ev 88=panSem.Word l)by(unfold Yl in*;rewrite Mhy,K88;exact L88).
exists l;refine(conj Ph(conj _(conj Slot(conj(fun a A=>Scr a(Oy a(Oh a A)))_)))).
- intros base cap B8 B232;apply Pl;unfold Yl in*;[rewrite<-K8,<-Mhy;exact B8|rewrite<-K232,<-Mhy;exact B232].
- unfold Yl in*;rewrite Mhy in Slot|- *.
rewrite Handle in Slot;injection Slot as<-.
split;[exact Cap|intros d Read;rewrite Ptr in Read;injection Read as<-;exact Above].
Qed.
End QcTY.
Module QcTZ.
Import QcTS.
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
Import QG Qai Qck QJ Qaf QT QN Qah QQ Qap QaH QaG QY Qab Qa3 FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaP Qbp Qj5 Qzg Qij QiB Qaa Qam QQ QaK QaO.
Import Q2A QeW QbD QazR QdU Qait QbF ProtectedGlobal Qa4 QaX Qao Qay Qdg.
Theorem YiQh input ctxt s0 k lower x ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiQS start lower ->reached QG.entry_call start Ycj x ->YF x ev ->lower<=clock x ->Yad x ev.
Proof.
intros D start U P Setters Auth Xt Ex Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YbeP start x(proj1 M)Xt)as(post&z&T&Ready&Store&Eq&w&Snap).
destruct(YbeQ start post(proj1 M)Ready)as(open&s&op&fin&out&_&_&_&_&_&_&_&_&After&Run).
assert(Site:reached QG.entry_call start preparation s)by(eapply reached_child;[exact After|apply seq_left_run]).
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(YeYr input ctxt s0 k lower s D U P Site ltac:(lia))as(child&rec&Fr&Lo&Gap& (Ev&R&Empty&Stack) &Buf).
pose proof(YMm s post(YN _ _(proj1 M)_ _ Site)Run)as Keys.
destruct(Ybr _ _ _ _ Store)as(_&G).
assert(KeysX:forall key,key=strlit "ev" \/key=strlit "cur_cont" ->FLOOKUP(globals x)key=FLOOKUP(globals s)key).
{ intros key K;rewrite G,(f_equal snd Eq:globals z=globals post);auto. }
unfold YF in Ex,Ev;rewrite KeysX,Ev in Ex by auto;injection Ex as<-.
assert(Cz:FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal snd Eq:globals z=globals post),Keys by auto;exact R).
destruct(YbT _ _ _ _ _ _(YdQ z _ rec 24 Cz) (Snap:eval z(Var Local(strlit "snapshot"))=_)Store)as(_&_&Keep).
assert(Bpost:Yad post child).
{ destruct(Yaz YA preparation s)as(j&W).
destruct(YDx s post j(YN _ _(proj1 M)_ _ Site)Run W)as[(Same&_)|(en&last&v&cost&C&Same&Body&Grade&End&_&_&Inside)].
- exact(Yem s post child Same Buf).
- apply(Yem last post child End).
apply(YjP en last child).
+exact(YbU _ _(@Yoh _ _)_ depth_keeps_frame_floor en last _(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Site Inside))Body).
+intros i I;apply(YiQT input ctxt s0 k lower YfAM(fun ev a H=>or_intror H)D U P Setters Auth s en last child rec v Site Ev R Fr Gap Inside Same Body).
*pose proof(Ya7 _ _ _ _ _ _ _ _ Inside Run Body);lia.
*exists i;split;[destruct I as[->|[->| ->]];cbn;auto|reflexivity].
+exact(Yem s en child Same Buf). }
apply(YjP z x child);[now rewrite G| |exact(Yem post z child Eq Bpost)].
intros i I;apply Keep;intro Bad;apply(f_equal w2n)in Bad;destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi.
unfold Yn8 in I;rewrite !Yq in Bad by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QcTZ.
Module QsG.
Import QcT5 QcTQ QcTR QcTS QcTZ.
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
Import Qoh QZ QT Qag Qch QcS Qca QdP Qea QdX Qj5 Qcu Qil Qaa Qk0 QiK QaG QbD Qah QnN Qg4 QmD Qn2 QbP QaV QQ QbF QaH QlX Qdg Qkj Qac Qai Qay Qbr Qf5 QmV QjF QdI Qna QnQ Qd8 QiX Qaf QeW QkR QJ Qab Qgz Qck Qlz Qb0 QY QN QG Qao QdU Qj9 Qng Qk1 QfP Qip QnX Qak QaA QiH.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Quf.
Local Opaque evaluate Yi guestAst.
Theorem YGG input ctxt initial k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in setter_tables_from start(lower+1) ->Y3d start lower ->Yit start lower ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall s,lower<=clock s+1 ->reached QG.entry_call start Yb6P s ->Yoy s.
Proof.
intros D start Setters Auth Sites U P.
apply(YcN8 input ctxt initial k lower D).
- intros x Time At;exact(YiQN input ctxt initial k x lower D U P Setters Auth Time At).
- intros x en fin r ev rec Cut Origin Site Frame Root Record Floor Gap Run End Time.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
assert(Re:Yre en ev rec)by(change(Yre(Yj en)ev rec);rewrite Frame;exact Root).
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YxH;destruct Record as(_&Room&_);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia. }
destruct(Yl en ev 112)as[msg]eqn:Ptr;destruct(classic(YiP en msg))as[Quiet|Busy].
+destruct(YczM en fin r(YN _ _ C0 _ _ Site)Run)as[Ev Cur].
destruct Re as(E&C&T);split;[exact(eq_trans Ev E)|split;[exact(eq_trans Cur C)|]].
unfold Yl;rewrite(YfXc input ctxt initial k en ev msg(rec+n2w 16)%w r fin D Site E Record ltac:(lia)ltac:(left;lia)Ptr Quiet Run End);exact T.
+destruct(YiQP input ctxt initial k x lower D U P Setters Auth Cut Origin)as(e&cursor&E&R&Fresh).
rewrite(proj1 Root)in E;injection E as<-;rewrite(proj1(proj2 Root))in R;injection R as<-.
assert(FreshEn:Yhy en ev(rec+n2w 16)%w).
{ apply(YuF x en ev _ Record Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
refine(YfRx input ctxt initial k lower x en r fin ev rec D U P FreshEn Cut Origin Site Frame Root Record Floor Gap Run End Time _(Y5R(rec+n2w 16)%w ltac:(lia))).
exact(Sites x en r fin ev rec msg Cut Origin Site Frame Root Record Floor Gap Run End Time Ptr Busy).
Qed.
Theorem YiQi input ctxt s0 k cut x en r fin ev rec a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start cut ->YB QG.entry_call start cut ->setter_tables_from start(cut+1) ->Y3d start cut ->Yit start cut ->cut<=clock x ->reached QG.entry_call start Ycj x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->reached QG.entry_call start prologue en ->Yj en=Yj x ->evaluate(prologue,en)=(r,fin) ->Yah r ->cut<=clock fin ->Yg4I ev a ->w2n ev<=w2n a ->memory fin a=memory en a.
Proof.
intros D start U P Setters Auth Sites Time At Evx Curx Site Frame Run Flow TimeFin Obs High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ _ _ D).
destruct(YiQN input ctxt s0 k x cut D U P Setters Auth Time At)as(ev' &rec' &Root&Gap&Cells&Fr&Lo).
pose proof Root as(E1&E2&_).
rewrite Evx in E1;injection E1 as<-;rewrite Curx in E2;injection E2 as<-.
pose proof Fr as(FLo&FRoof&_);change scratchEnd with 2965299200 in FRoof;change(scratchStart<=w2n ev)in FLo.
assert(Above:scratchStart<=w2n a)by lia.
assert(Ge:globals en=globals x)by exact(f_equal(@globals _ _)Frame).
assert(Even:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Ge;exact Evx).
assert(Ce:code en=Yi)by exact(YN _ _ C0 _ _ Site).
destruct(Yl en ev 112)as[msg]eqn:Ptr;destruct(classic(YiP en msg))as[Quiet|Busy].
- exact(Yg4u input ctxt s0 k en ev msg a r fin D Site Even Fr Above Obs Ptr Quiet Run Flow).
- destruct(YiQP input ctxt s0 k x cut D U P Setters Auth Time At)as(e&cursor&E&R&Fresh).
rewrite Evx in E;injection E as<-;rewrite Curx in R;injection R as<-.
assert(Tag:w2n(rec+n2w 16)%w=w2n rec+16).
{ apply YxH;change(dimword 64)with 18446744073709551616;lia. }
assert(FreshEn:Yhy en ev(rec+n2w 16)%w).
{ apply(YuF x en ev _ Fr Fresh);intros cell _;exact(f_equal(fun st=>memory st cell)Frame). }
destruct(Ydyb start x C0 At)as(saved&Current&Scratch).
rewrite Curx in Current;injection Current as<-.
assert(Scopes:forall w,scratchStart<=w2n w ->YeK(w2n w)(globals en) ->YxS en w).
{ exact(Sites x en r fin ev rec msg Time At Site Frame Root Fr Lo Gap Run Flow TimeFin Ptr Busy). }
refine(YfRz input ctxt s0 k en fin r ev(rec+n2w 16)%w a cut D Site Even Fr FreshEn ltac:(lia)ltac:(lia)High Run Flow TimeFin _ _).
+intros site y args b ls rt o z AtY Call Entry Eval Good _ w Later.
assert(Ord:YeK(w2n w)(globals en)).
{ rewrite Ge;destruct Scratch as(fp&sp&Fp&Sp&Range);exists fp,sp;repeat split;try assumption;lia. }
exact(Scopes w ltac:(lia)Ord site y args b ls rt AtY Call Entry o z Eval Good).
+intros site y args b ls rt o z AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord ev)).
{ rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yi)by exact(YN _ _ Ce _ _ AtY).
assert(Target:b=Yia)by(rewrite(Qca.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(Yg4s input ctxt s0 k site y args ls rt ev a o z D(QY.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(Y5R a Above)Eval Good).
Qed.
Theorem YiQj input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YfAL start lower ->setter_tables_from start(lower+1+1) ->Y3d start(lower+1) ->Yit start(lower+1) ->forall head,reached QG.entry_call start driver head ->lower+1<=clock head ->Y4h head.
Proof.
intros D start U P Depth Setters Auth Sites.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
apply(Yg50 input ctxt s0 k lower D U P).
- intros s t ev Site E Time Run a A;destruct(Yaz YA preparation s)as(j&W).
destruct(YDx s t j(YN _ _(proj1 M)_ _ Site)Run W)as[(Eq&_)|(en&fin&v&cost&C&Same&Body&Grade&End&_&_&Inside)].
+now rewrite(f_equal fst Eq:memory t=memory s).
+destruct(Yd8e input ctxt s0 k lower s D U P Site ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia))as(child&rec&Ev&Fr&Cur&Lo&Gap).
unfold YF in E,Ev;rewrite Ev in E;injection E as<-.
assert(Cut:lower<=clock fin)by(pose proof(Ya7 _ _ _ _ _ _ _ _ Inside Run Body);lia).
rewrite(f_equal fst End:memory t=memory fin),(Depth s en fin child rec v Site Ev Cur Fr Gap Inside Same Body Cut a A).
now rewrite(f_equal fst Same:memory en=memory s).
- intros x y ev At E Time Call a A;pose proof(evaluate_clock _ _ _ _ Call)as Tick.
destruct(Y0a input ctxt s0 k lower x ev D U P At ltac:(lia)E)as(rec&Fr&Cur&Lo&Gap).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(Ye8 input ctxt s0 k _ _ x(strlit "evm_empty")D At ltac:(cbn;auto))as Empty.
assert(Cells:Yer ev)by(apply YlU;rewrite<-(proj2 Mx);apply(Ycr x ev _ Mx Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(proj1(YeuK ev rec a Fr Gap A))as Outside.
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(Yerq _ _ _ _ _ Call)).
pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in*.
destruct(classic(YkC x ev))as[Q|B].
+exact(proj2(Yd8z en last ev rec ret Mx Empty E Cur Fr Gap Q Body)a Outside).
+assert(Entry:reached Ycj x(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with(rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
assert(Keep:forall pen z rr,reached(Yh guestFn_frame_start)en prologue pen ->Yj pen=Yj en ->evaluate(prologue,pen)=(rr,z) ->Yah rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good.
pose proof(Ya7 _ _ _ _ _ _ _ _ Sub Body Do)as T.
destruct A as(i&Ii& ->).
assert(Hi:w2n ev<=w2n(ev+n2w i)%w)by(assert(Ib:i<=232)by(cbn in Ii;destruct Ii as[<-|[<-|[<-|[]]]];lia);rewrite Yq by(pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia);lia).
refine(YiQi input ctxt s0 k(lower+1)x pen rr z ev rec _ D U P Setters Auth Sites ltac:(lia)At E Cur(QY.reached_trans _ _ _ _ _ _ At(QY.reached_trans _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(lower+1<=clock last)in Time;lia)_ Hi).
left;right;exists i;split;[cbn in Ii;destruct Ii as[<-|[<-|[<-|[]]]];tauto|reflexivity]. }
exact(proj2(Y4x en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
Theorem YiQk input ctxt s0 k lower head ev:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->YiQS start lower ->Y3d start(lower+1) ->Yit start(lower+1) ->reached QG.entry_call start driver head ->lower+1<=clock head ->YF head ev ->Yad head ev.
Proof.
intros D start U P Setters Auth Rows Sites At Time Active.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(YcN7 _ _(proj1 M)At)as(x&y&Cl&Cy&Xt&Call&End).
pose proof(path_mapped _ _ _ _ M Xt)as Mx.
assert(E:YF x ev).
{ unfold YF in*;rewrite(f_equal snd End:globals head=globals y)in Active.
rewrite(Yao _ _(proj1 active_writer_table)(Qck.start_call,x)(proj1 Mx)eq_refl _ _ Call)in Active;exact Active. }
pose proof(YiQh input ctxt s0 k lower x ev D U P Setters Auth Xt E ltac:(lia))as Buf.
destruct(Y0a input ctxt s0 k lower x ev D U P Xt ltac:(lia)E)as(rec&Fr&Cur&Lo&Gap).
pose proof(Ye8 input ctxt s0 k _ _ x(strlit "evm_empty")D Xt ltac:(cbn;auto))as Empty.
apply(Yem y head ev End).
destruct(YbP _ _ _ _ _ Call Logic.I)as(vs&p&ls&sh&ret&last&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(NZ:clock x<>0)by(exact(Yerq _ _ _ _ _ Call)).
pose proof(Yal x _ _ _ _ _ _ _ _(proj1 Mx)Fn L)as ->.
set(en:=set_locals ls(dec_clock x))in*;change(Yad last ev).
destruct(classic(YkC x ev))as[Q|B].
- exact(Ydcr en last ev rec ret Mx Empty E Cur Fr Gap Q Body Buf).
- assert(Entry:reached Ycj x(Yh guestFn_frame_start)en).
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
eapply called_run with(rt:=sh);exists vs;exact(conj Args(conj L NZ)). }
apply(YjP en last ev);[exact(Yb6h(Yh guestFn_frame_start)en last _(proj1 Mx)ltac:(vm_compute;reflexivity)Body)| |exact Buf].
intros i I;set(a:=(ev+n2w i)%w).
assert(Outside:Yfq ev rec a).
{ unfold a;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;unfold Yn8 in I.
split;[intros off K Eq;apply(f_equal w2n)in Eq;cbn in K;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
assert(Keep:forall pen z rr,reached(Yh guestFn_frame_start)en prologue pen ->Yj pen=Yj en ->evaluate(prologue,pen)=(rr,z) ->Yah rr ->memory z a=memory pen a).
{ intros pen z rr Sub Same Do Good;pose proof(Ya7 _ _ _ _ _ _ _ _ Sub Body Do)as T.
pose proof(evaluate_clock _ _ _ _ Call)as Tick.
assert(Hi:w2n ev<=w2n a)by(unfold a;unfold Yn8 in I;rewrite Yq by(pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);lia).
refine(YiQi input ctxt s0 k(lower+1)x pen rr z ev rec a D U P(YiC _ _ Setters)Rows Sites ltac:(change(clock head+1<=clock last)in Cy;lia)Xt E Cur(QY.reached_trans _ _ _ _ _ _ Xt(QY.reached_trans _ _ _ _ _ _ Entry Sub))Same Do Good ltac:(change(clock head+1<=clock last)in Cy;lia)_ Hi).
right;exists i;split;[exact I|reflexivity]. }
exact(proj2(Y4x en last ev rec a ret Mx Empty E Cur Fr Gap Outside Keep Body)).
Qed.
End QsG.
Module QcTa.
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
Import Qml QcD Qju Qhe Qe5 Q8h Qas QzU QbJ QaE Qb7 Qd3 QcKs QIa QfJ Qb0 Qau Qat Qae Qa9.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate guestAst.
  Theorem YiQl {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws item kb address:let s:=Ydf head in Yoy s ->YJF head -> (forall b len,YV item b len ->w2n b+len<=w2n tx) ->YbV s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ycm s ws bs ->YuW bs tx msg item -> (forall b len,YV item b len ->YU log YP b len) ->w2n log<=w2n tx ->Yks s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->forall ev rec tail,YaC s ev rec tail ->Yf9 bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail).
Proof.
intros s Root Fields Bound Prefix Place New Journal End(prior&State&Floor)ev rec tail Chain.
assert(Before:forall w q,Yay s w q ->forall b len,YV q b len ->w2n b+len<=w2n tx).
{ intros w q Live b len Seg.
destruct(live_cache_unique s ws item w q(proj1 Prefix)Live)as(-> & ->).
exact(Bound b len Seg). }
split.
- exists ws,item;refine(conj New(conj Place(conj(proj1 Prefix)_))).
exact(YG4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix).
- split;[intros w q Live;destruct(live_cache_unique s ws item w q(proj1 Prefix)Live)as(-> & ->);exact Journal|].
split.
+intros _ w q Live p r I b len Rel.
pose proof(Yi24 head b Root Fields ev rec tail Chain p r I b len Rel);lia.
+exists address,(w2n tx),prior;refine(conj(N.le_refl _)(conj State(conj Floor _))).
intros h q Top ReadyQ Reg b len c k[(_&p&r&I&Rel)|(Above&w&it&Live&Seg)]S.
*pose proof(Yi24 head b Root Fields ev rec tail Chain p r I b len Rel);lia.
*pose proof(Before w it Live b len Seg);lia.
Qed.
Theorem YiQm {F}(old head:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws item kb hp oldTx oldMsg address:let s:=Ydf head in Yoy s ->YJF head ->Yay old ws item ->Yn old hp ->w2n hp<=w2n tx ->YbV s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Ycm s ws bs ->YuW bs oldTx oldMsg item -> (forall b len,YV item b len ->YU log YP b len) ->w2n log<=w2n tx ->Yks s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx) ->forall ev rec tail,YaC s ev rec tail ->Yf9 bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail).
Proof.
intros s Root Fields(top&H&_&_&Low&Ready)Ptr Early Prefix Place Gaps Journal End Live ev rec tail Chain.
unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
pose proof Prefix as(_&_&_&_&_&_&_& (_&_&_&_&TF&FM&_) &_).
pose proof(Yi21 old hp bs oldTx oldMsg tx msg item Gaps(proj2(proj2(proj2(proj2 Ready))))Early ltac:(lia))as New.
refine(YiQl head bs pl rows n bo arr tx log buf msg fence first ws item kb address Root Fields _ Prefix Place New Journal End Live ev rec tail Chain).
intros b len Seg.
pose proof(Yl7 old hp ws item Low Ready b len(or_intror Seg))as(_&_&Fit);lia.
Qed.
End QcTa.
Module Qsv.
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
Import QMm QVT QbVx Qas QDW Qvo QaE Qx7 Qd3 Qn9 Qfb Qau Qat Qae Qby QbZ.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YyU(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YlR s t ->Yjw s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjw t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Op(RT&item&address&inner& (Place&Prefix) &Gaps&Loc&High&Rows&Sep).
pose proof Prefix as((hp&H&A&Cap&_) &_).
pose proof Op as(G&D&Byte&K).
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact H|unfold Yn;now rewrite G|exact A|exact(conj(N.le_refl _)Cap)|now rewrite G|now rewrite G|exact D|exact Byte|].
intros a End;apply K;exact(N.le_trans _ _ _ End Cap). }
split;[exact(YuI s t bs tx msg fence first X hp hp RT Frame)|].
set(builder:=BuilderKeyBuffer buf).
exists item,address,inner;refine(conj _(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- refine(YgK9 s t ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp Place Prefix H _ A(conj(N.le_refl _)Cap)_ D Byte _).
+unfold Yn;now rewrite G.
+intros;now rewrite G.
+intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
- exact(YzW s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner B L Op Rows).
Qed.
  Theorem YiQn(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:let builder:=BuilderKeyBuffer buf in 88<=w2n log ->w2n log+YP<=w2n tx ->Yjw s bs pl rows n bo arr tx log buf msg fence first ws kb X -> (forall item address inner,YoV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YuW bs tx msg item ->YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner -> (forall c k,YV item c k ->YU log YP c k) -> (forall r,List.In r inner ->Yau(YV item)r) ->Ycb s t bs tx msg fence first/\ YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner/\ exists post,YoV t ws post kb bs pl rows n bo arr tx log builder msg fence first/\ YuW bs tx msg post/\forall hp,Yn s hp ->Yo7 hp item post) ->Yjw t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder Low After(RT&item&address&inner&Cache&Gaps&Loc&High&Rows&Sep)Read.
assert(Clear:forall r,List.In r inner ->Yau(YV item)r).
{ intros q I b len c k Seg;exact(Sep q I b len c k(or_intror(or_intror Seg))). }
destruct(Read item address inner Cache Gaps Rows Loc Clear)as(Keep&Next&it&Pc&New&Grow).
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof Lay as(H&_&_&_&Tx&Fence&Msg&Bound&_).
specialize(Grow hp H).
split;[exact(Keep X RT)|].
exists it,address,inner;refine(conj Pc(conj New(conj _(conj _(conj Next _))))).
- exact(Grow log YP Low ltac:(vm_compute;discriminate)ltac:(lia)Loc).
- intros b len Part.
destruct RT as(h&_&_&_&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-.
destruct(Bounds b len Part)as(Min&Size&End).
exact(Grow b len Min ltac:(lia)End(High b len Part)).
- intros q I b len c k Part Seg.
destruct Part as[P|[P|P]].
+exact(Sep q I b len c k(or_introl P)Seg).
+exact(Sep q I b len c k(or_intror(or_introl P))Seg).
+pose proof(proj1(YE6 s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
destruct(YKA s hp q c k Rq Seg)as(Lc&Width&End).
pose proof(proj1 Rq)as Base;change(2701131776<=w2n(Yo q))in Base.
assert(Apart:forall d size,YV item d size ->YU c k d size).
{ intros d size Hit;destruct(Clear q I d size c k Hit Seg);[right|left];assumption. }
destruct(Grow c k ltac:(lia)ltac:(lia)End Apart b len P);[right|left];assumption.
Qed.
End Qsv.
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
Import QcD Qhe Qe5 Qas QDW Qvo QeR QcF Qd3 QWi QfJ QTb Qey QaR Qae Qlu QeK Qnc Qmj Qat.
Open Scope N_scope.
  Lemma YiQo {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h os fs ws owns:Yhe s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->Yhe t bs pl rows n bo arr tx log builder msg fence first h os fs ws ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns.
Proof.
intros(H&_&_&_&_&_&_&_&_&_&O&R&W&Group&_) (Pt&Al&Max&Bl&Tx&Fence&Msg&Top&Bs&Ts&Ot&Rt&Wt&Gt&Unique&_) (h' &os' &fs' &ws' &H' &_&_&_&_&_&_&_&_&_&O' &R' &W' &Group' &_&Bounds').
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
subst os' fs' ws';exists h,os,fs,ws.
refine(conj Pt(conj Al(conj Max(conj Bl(conj Tx(conj Fence(conj Msg(conj Top(conj Bs(conj Ts(conj Ot(conj Rt(conj Wt(conj _(conj Unique Bounds'))))))))))))))).
split;[|exact(proj2 Gt)];intros item I;exact(conj(proj1(proj1 Gt item I))(proj2(proj1 Group' item I))).
Qed.
Theorem YiQp {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:let builder:=BuilderKeyBuffer buf in Yf9 bs pl rows n bo arr tx log buf msg fence first s frames -> (forall ws item,Yay s ws item ->Ycm s ws bs ->YuW bs tx msg item ->Yay t ws item/\Ycm t ws bs) ->Yfz s t bs tx msg fence first -> (forall address lo inner,YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner -> (Ycx s bs tx msg fence first frames ->forall p v,List.In(p,v)frames ->forall q,List.In q inner ->Yau(YcF s p)q) ->YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) -> (Ycx t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcF t p b len -> (Ycx s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcF s u b len) \/ (forall base,Yn s base ->w2n base<=w2n b)) ->Yf9 bs pl rows n bo arr tx log buf msg fence first t next/\ (forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
Proof.
intros builder((ws&item&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart)CC Move Rows Step.
destruct(CC ws item Cache Place Gaps)as(Live&Placed).
destruct(Y7F s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
assert(Same:forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
{ intros owns Own;destruct(Move owns Own)as(more&Rt&Sub).
exact(YeA t bs tx msg fence first owns more Rt Sub). }
split;[|exact Same].
split;[exists ws,item;exact(conj Gaps(conj Placed(conj Live(Same _ Tables))))|].
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old&u&v&Hit&Prev0)|New].
- exact(High Old ws item Cache u v Hit b len Prev0).
- intros d size Seg _;right.
destruct Cache as(h&H&_&_&Min&Ready).
exact(N.le_trans _ _ _(proj2(proj2(Yl7 s h ws item Min Ready d size(or_intror Seg))))(New h H)). }
assert(Clear:Ycx s bs tx msg fence first frames ->forall p v,List.In(p,v)frames ->forall q,List.In q inner ->Yau(YcF s p)q).
{ intros Res p v I q Hit b len c k Part Seg.
pose proof(proj1(YE6 s bs pl rows n bo arr tx log builder msg fence first inner q Ext Hit hp old fresh warm Lay))as Rq.
refine(Apart hp q(proj1 Lay)Rq(Reg q Hit)b len c k(or_introl _)Seg).
split;[exact Res|exists p,v;auto]. }
destruct(Rows address lo inner Prev Clear)as(nextP& (rn&Data) &Floor).
exists address,lo,nextP;split;[exact Low|split;[exists rn,inner;exact Data|split;[exact Floor|]]].
destruct Data as(_&_&_&_& (top&os&fs&hot&Post) &_&Et&Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q&I&Eq).
destruct(YE6 t bs pl rows n bo arr tx log builder msg fence first inner q Et I top os fs hot Post)as(Q&_).
assert(q=r)by exact(Yba t top h q r Q Ready Eq);subst q.
pose proof(proj1(YE6 s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct Alloc as[(Res&p0&v&Hit&Rel)|(Above&w&it&Curr&S)].
- destruct(Step Res p0 v Hit b len Rel)as[Prev0|New].
+exact(Apart hp r(proj1 Lay)Rq(Reg r I)b len c k(or_introl Prev0)Seg).
+right;exact(N.le_trans _ _ _(YSc s hp r c k Rq Seg)(New hp(proj1 Lay))).
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
refine(Apart hp r(proj1 Lay)Rq(Reg r I)b len c k(or_intror _)Seg).
split;[exact Above|exists ws,item;auto].
Qed.
Theorem YiQq {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:let builder:=BuilderKeyBuffer buf in Yf9 bs pl rows n bo arr tx log buf msg fence first s frames -> (forall ws item,Yay s ws item ->Ycm s ws bs ->YuW bs tx msg item ->Yay t ws item/\Ycm t ws bs) ->Yfz s t bs tx msg fence first -> (forall address lo inner,YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) -> (Ycx t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcF t p b len ->Ycx s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcF s u b len) ->Yf9 bs pl rows n bo arr tx log buf msg fence first t next/\ (forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
Proof.
intros builder Head CC Move Rows Step.
refine(YiQp s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC Move(fun a l i R _=>Rows a l i R)_).
intros Res p r I b len Rel;left;exact(Step Res p r I b len Rel).
Qed.
Theorem YiQr {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:let builder:=BuilderKeyBuffer buf in Yf9 bs pl rows n bo arr tx log buf msg fence first s frames -> (forall ws item,Yay s ws item ->Ycm s ws bs ->YuW bs tx msg item ->Yay t ws item/\Ycm t ws bs) -> (forall hp os fs hot,Yhe s bs pl rows n bo arr tx log builder msg fence first hp os fs hot ->Yhe t bs pl rows n bo arr tx log builder msg fence first hp os fs hot) -> (forall address lo inner,YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) -> (Ycx t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcF t p b len ->Ycx s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcF s u b len) -> (exists ws item,Yay s ws item/\Yay t ws item) /\ Yf9 bs pl rows n bo arr tx log buf msg fence first t next/\ (forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
Proof.
intros builder Head CC Layout Rows Step.
split.
{ pose proof Head as((ws&item&Gap&Place&Cache&_) &_).
exists ws,item;exact(conj Cache(proj1(CC ws item Cache Place Gap))). }
refine(YiQq s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC _ Rows Step).
destruct Head as(_&_&_&address&lo&prior&Low&R&Fl&Apart).
destruct(Y7F s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
intros owns Own;exists owns;split;[|auto].
exact(YiQo s t bs pl rows n bo arr tx log builder msg fence first hp old fresh warm owns Lay(Layout hp old fresh warm Lay)Own).
Qed.
End QcTb.
Module Q8r.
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
Import Qlu QcD Qhe Qe5 Qas Qvo Qmj Qab Qd3 Qn9 QfJ QcTb Qey Qae.
Open Scope N_scope.
Definition Yq8 {F}(s t:state 64 F):Prop:=forall hp ws item next,Yn s hp ->Yay s ws item ->Yay t ws next ->Yo7 hp item next.
Lemma YiQs {F}(s t:state 64 F)ws item next:Yay s ws item ->Yay t ws next -> (forall hp,Yn s hp ->Yo7 hp item next) ->Yq8 s t.
Proof.
intros A B Keep hp w i j H C D.
destruct(live_cache_unique s ws item w i A C)as(E&G);subst w i.
destruct(live_cache_unique t ws next ws j B D)as(_&Eq);subst j.
exact(Keep hp H).
Qed.
Lemma YiQt {F}(x a u y:state 64 F):Yj a=Yj x ->Yj y=Yj u ->Yq8 a u ->Yq8 x y.
Proof.
intros Entry End Move.
change(Yq8(Yj x)(Yj y));rewrite<-Entry,End;exact Move.
Qed.
Theorem YiQu {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next:let builder:=BuilderKeyBuffer buf in Yf9 bs pl rows n bo arr tx log buf msg fence first s frames -> (forall ws item,Yay s ws item ->Ycm s ws bs ->YuW bs tx msg item ->Yay t ws item/\Ycm t ws bs) ->Yfz s t bs tx msg fence first -> (forall address lo inner,YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner) -> (Ycx t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcF t p b len ->Ycx s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcF s u b len) ->Yf9 bs pl rows n bo arr tx log buf msg fence first t next/\ Yq8 s t.
Proof.
intros builder Head CC Move Rows Step.
split;[exact(proj1(YiQq s t bs pl rows n bo arr tx log buf msg fence first frames next Head CC Move Rows Step))|].
destruct Head as((ws&item&Gap&Place&Cache&_) &_).
refine(YiQs s t ws item item Cache(proj1(CC ws item Cache Place Gap))_).
intros hp H b len _ _ _ Clear;exact Clear.
Qed.
End Q8r.
Module QiM.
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
Import QcD QVT Qas Qvo QaE Q8r Qd3 Qfb QaR Qau Qat.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
    Definition YfQ:Type:=(table_instance* (N*word 64))%type.
Definition YpT(tx:word 64)(tag:YfQ):N:=N.max(w2n tx) (fst(snd tag)).
Definition YcU {F}(stamp:YfQ)(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws kb(X:word 64->N->Prop):=let builder:=BuilderKeyBuffer buf in Y7 s bs tx msg fence first X/\ exists item address inner,YoV s ws item kb bs pl rows n bo arr tx log builder msg fence first/\ YuW bs tx msg item/\ (forall c k,YV item c k ->YU log YP c k) /\ (forall b len,X b len ->forall c k,YV item c k ->YU b len c k) /\ YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(YpT tx stamp)inner/\ (forall q,List.In q inner ->Yau(fun b len=>X b len \/YoH ws item b len)q) /\ item=fst stamp/\ address=snd(snd stamp).
Section Fixed.
Context {F:Type}(bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Pack:=(fun x:state 64 F=>Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Local Abbreviation Pin:=(fun stamp(x:state 64 F)=>YcU stamp x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YXz x:Pack x ->exists stamp,Pin stamp x.
Proof.
intros(R&item&address&L&P&G&J&H&Rows&Sep).
exists(item,(0,address));split;[exact R|].
exists item,address,L;unfold YpT;cbn[fst snd];rewrite N.max_0_r;exact(conj P(conj G(conj J(conj H(conj Rows(conj Sep(conj eq_refl eq_refl))))))).
Qed.
Lemma YiQv stamp x:Pin stamp x ->Pack x/\Yay x ws(fst stamp).
Proof.
intros(R&item&address&L&P&G&J&H&Rows&Sep&Eq&_).
subst item;split;[|exact(proj1(proj2 P))].
split;[exact R|].
exists(fst stamp),address,L;refine(conj P(conj G(conj J(conj H(conj _ Sep))))).
destruct Rows as(reg&Data&Low).
exists reg;split;[exact Data|].
intros ptr Registered;exact(N.le_trans _ _ _(N.le_max_l _ _) (Low ptr Registered)).
Qed.
Lemma YiQw x y:Pack x ->(forall stamp,Pin stamp x ->Pin stamp y) ->Pack y/\Yq8 x y.
Proof.
intros Pre Keep;destruct(YXz x Pre)as(stamp&Initial).
destruct(YiQv stamp y(Keep stamp Initial))as(Post&End).
split;[exact Post|].
refine(YiQs x y ws(fst stamp) (fst stamp) (proj2(YiQv stamp x Initial))End _).
intros base Top b len Min Size Bound Clear;exact Clear.
Qed.
End Fixed.
End QiM.
Module QkF.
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
Import Qsv QiM Qab QMm QbVx Qas QaE Qx7 Qfb Qat Qae Qby.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Pin.
Context(stamp:YfQ).
Local Abbreviation Pack:=(YcU stamp).
Lemma YtI(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YlR s t ->Pack s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Pack t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Op(RT&item&address&inner& (Place&Prefix) &Gaps&Loc&High&Rows&Sep&Stable).
pose proof Prefix as((hp&H&A&Cap&_) &_).
pose proof Op as(G&D&Byte&K).
assert(Frame:table_heap_frame s t hp hp).
{ constructor;[exact H|unfold Yn;now rewrite G|exact A|exact(conj(N.le_refl _)Cap)|now rewrite G|now rewrite G|exact D|exact Byte|].
intros a End;apply K;exact(N.le_trans _ _ _ End Cap). }
split;[exact(YuI s t bs tx msg fence first X hp hp RT Frame)|].
set(builder:=BuilderKeyBuffer buf).
exists item,address,inner;refine(conj _(conj Gaps(conj Loc(conj High(conj _(conj Sep Stable)))))).
- refine(YgK9 s t ws item kb bs pl rows n bo arr tx log builder msg fence first hp hp Place Prefix H _ A(conj(N.le_refl _)Cap)_ D Byte _).
+unfold Yn;now rewrite G.
+intros;now rewrite G.
+intros a End;apply K;exact(N.le_trans _ _ _ End Cap).
- exact(YzW s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(YpT tx stamp)inner B L Op Rows).
Qed.
Lemma pinned_frame(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj t=Yj s ->Pack s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Pack t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Eq;apply(YtI s t bs pl rows n bo arr tx log buf msg fence first ws kb X B L).
apply(Yfey s s t Eq);repeat split;intros;reflexivity.
Qed.
End Pin.
End QkF.
Module QlZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qhr QYN QMm QyT QbnH QHf QbNd Qas QT Qag QU QbFX QgH QaF Qft QaE QaV QbFU QQ Qbc Qay Qb4 Qct QJ Qab Qaj Qfb Qsv QtD Qgz Qnc QN Qao QMy Qad.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiQx(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj t=Yj s ->Yjw s bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjw t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros B L Eq;apply(YyU s t bs pl rows n bo arr tx log buf msg fence first ws kb X B L).
apply(Yfey s s t Eq);repeat split;intros;reflexivity.
Qed.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Lemma YiQy(s u:S)op bs pl rows n bo arr tx log buf msg fence first ws kb X:let Q:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) -> (forall h t r,reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->evaluate(Yh(Yax op),h)=(r,t) ->Yah r ->(forall v,r=Some(panSem.Return v) ->Yj u=Yj t) ->Q t/\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t)) ->Q u.
Proof.
intros Q M Before After K Fetch Call Step.
destruct(Yaz YA Yz s)as(j&W).
pose proof(Yjn _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(Ya2 s(n2w op))=Yi)by exact(proj1 M).
destruct(YhL s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYf _ s _ z op rv C Cen Hop DL Run)|exact(YfYN _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(pinned_frame cacheTag t(set_locals(locals s)z)bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin(proj1(Step h t _ At En Hr I(fun _ _=>Fin)))).
- assert(Body:exists h t,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYg _ s _ z op exn C Cen Hop DL Run)|exact(YfYO _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as(Layout&Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YI _(Ya2 s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(pinned_frame cacheTag t entry bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin Layout)as(RT&item&address&items& (Placed&Cache) &Gaps&Loc&High&Rows&Sep).
destruct(YiU t entry ev rec(f_equal(@Yx _)Fin)St)as(Ev&Cur&Empty&_).
destruct(Yvn entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
apply(pinned_frame cacheTag last u bs pl rows n bo arr tx log buf msg fence first ws kb X Before After End).
split;[exact(Yji entry last bs tx msg fence first X RT D B Keys ltac:(intros;apply Words;lia))|].
exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+apply(Yhg entry last ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Placed).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Words;change(w2n Yy)with scratchStart in Max;lia.
+refine(YzN ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first entry last _ _ D B _ Cache).
*intros key J0;apply Keys;apply in_or_app;now left.
*exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_frame_exception,entry)(proj1 Mz)eq_refl _ _ Exec).
*intros q Bound;apply Words;lia.
+apply(Yfvp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(YpT tx cacheTag)items Before After entry last(Yh guestFn_frame_exception)_ Rows Exec).
*intros key In;apply Keys;apply in_or_app;now left.
*intros key In;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yao key allow _((Yh guestFn_frame_exception),entry)(proj1 Mz)_ _ _ Exec);destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
*intros q Bound;apply Words;lia.
Qed.
Lemma YiQz(s t:S)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->refund_path s t ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcU cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Path(RT&item&address&L& (Placed&Prefix) &Gaps&Loc&High&Rows&Sep).
split.
{ clear -Path RT;revert RT.
induction Path as[x y(G&D&B&K)|stmt x y ev rec fuel r Check M Fr St Run Flow|stmt x y r Run Keys Low|x y z A IH B J];intro R.
- apply(Yji x y _ _ _ _ _ _ R D B);[intros;now rewrite G|exact K].
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
destruct(Yt0 stmt x y ev rec fuel r Check M Fr St Run Flow)as(_&Keys&Low).
refine(Yji x y _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;apply in_or_app;now right.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(Yji x y _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
- exact(J(IH R)). }
exists item,address,L;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(Yhg s t ws bs item kb pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix Placed).
pose proof Prefix as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max.
intros q _ Bound;apply(Ygxc s t Path);lia.
- exact(YJr s t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Path Prefix).
- exact(YJs s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path Rows).
Qed.
End TrackCache.
End QlZ.
Module QcTc.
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
Import QU QaF QcO Qcm FrameIterationWork QbS Qam QkJ Qay QaC QaZ QJ Qab QN QAF Qao.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YiR0 {F} root(start s t:state 64 F):code s=Yi ->reached root start YR s ->evaluate(YR,s)=(None,t) -> (exists mid fin,reached root start Ybo mid/\evaluate(Yex,YaZ s)=(None,mid) /\ Ya mid(strlit "done")(n2w 1) /\Yj mid=Yj s/\evaluate(Ybo,mid)=(None,fin) /\t=YcX s fin(strlit "done")) \/ (exists pc u,let call:=Ybp(YaZ s)pc in reached root start Yz call/\ evaluate(Yz,call)=(None,u) /\t=Yku s u pc/\ eval s(Ybc(strlit "ev")0)=Some pc/\forall j,~YbS s t j).
Proof.
intros C At E;destruct(YbN2 _ _ _ _ _ _ _ _ At E)as(x&fin& [= <-] &Sq&B& ->).
destruct(Ya5 _ _ _ _ B)as(mid&Left&Right).
assert(Visit:reached root start Yex(YaZ s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(YbN3 _ _ _ _ Visit Left)as[(D&Data)|(pc&u&Pc&Path&Call& ->)].
- left;exists mid,fin;split;[eapply reached_child;[exact Sq|eapply seq_right_run;exact Left]|auto 8].
- right;destruct(Yaz YA Yz(Ybp(YaZ s)pc))as(n&N).
assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(Yahy(Ybp(YaZ s)pc)u n C Call N);unfold Ybp,YaZ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Right with evaluate(_,?st)=_=>set(last:=st)in*end.
assert(Dl:Ya last(strlit "done")(n2w 0)).
{ unfold last,YcX,Ya;cbn[set_locals set_var locals res_var];repeat match goal with|-context[match ?x with Some _=>_|None=>_ end]=>destruct x end;rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
destruct(Yaz YA Ybo last)as(j&J);destruct(Yahx _ _ _ Dl Right J)as(-> &_).
exists pc,u;split;[exact Path|split;[exact Call|split;[reflexivity|split;[exact Pc|]]]].
intros j0(m&final&k&Sel&Done&_).
lazymatch type of Left with evaluate(_,_)=(None,?mid0)=>change(evaluate(Yex,YaZ s)=(None,mid0))in Left end;rewrite Left in Sel;injection Sel as<-.
change(Ya last(strlit "done")(n2w 1))in Done.
unfold Ya in Done,Dl;rewrite Dl in Done;discriminate Done.
Qed.
End QcTc.
Module QcTd.
Import Qcm Qay Qao QbWA Qb4 Qb51 Qby Qae Qct Qas QnT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qno QzU QaF FrameIterationWork Qa3 QbS Qcj QaE Qbp QaP QQ QaH Qb7 Qac Qaf QJ Qab QgQ Qb63 QN.
Import QcTc Qcm QkJ Qam.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Section PrefixFloor.
Context {F:Type}(head:state 64 F)(lower:N) (bs pl rows n bo arr tx log buf address msg fence first:word 64)(low:N)(Live:state 64 F->Prop).
Let P:state 64 F->Prop:=Yh2 bs pl rows n bo arr tx log buf address msg fence first low.
  Lemma YiR1(a out:state 64 F) (op:word 8):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped a ->Ycs a ->Ye6 a op ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,out) ->P a ->P out.
Proof.
intros Before After M(ev&rec&Fe&Small&Gap&Stack)Price Fetch Call LiveA.
pose proof LiveA as(_& (_&_&_&_&_&_& (hp&_&_&_&Hp&Al&Hi&_) &_) &_).
destruct(YH0 a out ev rec hp op Price Fetch M Fe Small Gap Stack Hp Hi Call)as(_&K&W).
pose proof(YgKU a out ev rec op M Fe Stack Price Fetch Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(Yes2 a out hp hp bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first low LiveA _(J QnT.journal_key ltac:(cbn;tauto)) (J(strlit "journal")ltac:(cbn;tauto)) (J(strlit "journal_cap")ltac:(cbn;tauto))Before After).
constructor;[exact Hp|unfold Yn;rewrite K by(cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W].
Qed.
Definition YiR2 {G}(x y u:state 64 G)pc:=y=Yku(dec_clock x)u pc/\ eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc/\ forall j,~YbS(dec_clock x)y j.
Definition YiR3:=forall x y,live_history Live head x ->Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<clock y ->Live x ->Live y ->P x -> (forall j,YbS(dec_clock x)y j ->P y) /\ (forall pc u,let a:=Ybp(YaZ(dec_clock x))pc in reached driver head Yz a ->evaluate(Yz,a)=(None,u) ->Yj y=Yj u ->lower<clock u ->YiR2 x y u pc ->P a -> ~YeuU a ->forall op:word 8,eval a Yar=Some(ValWord(w2w op)) ->Ycs a -> ~Ye6 a op ->P u).
Theorem YiR4:mapped head ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n tx+72<=w2n address ->P head ->(forall a,Live a ->Ycs a) ->YiR3 ->forall z,live_history Live head z ->Yam Yap z=true ->lower<clock z ->P z.
Proof.
intros M Low Before After Addr Seed Placed Steps z History On Time.
assert(Frame:forall x y:state 64 F,Yj y=Yj x ->P x ->P y)by(intros x y E;exact(YYT x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E)).
induction History as[|x y Previous IH Past Enabled Run Lx Ly].
- exact(Frame head(Ydf head)eq_refl Seed).
- pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
specialize(IH Enabled ltac:(lia)).
destruct(Steps x y Previous Past Enabled Run On Time Lx(Ly On)IH)as(Child&Dispatch).
destruct(Qb7.Yfo x Enabled)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w Guard NZ Cl))as At.
destruct(YiR0 driver head _ _(YN _ _(proj1 M)_ _ At)At Run)as[(mid&fin&Site&Sel&Done&E&End& ->)|(pc&out&Site&Body& -> &Pc&NC)].
+destruct(Yaz YA Ybo mid)as(j&W).
apply(Child(12+j)).
exists mid,fin,j;exact(conj Sel(conj Done(conj E(conj End(conj W(conj eq_refl(or_introl eq_refl))))))).
+set(a:=Ybp(YaZ(dec_clock x))pc)in*.
pose proof(Frame x a eq_refl IH)as Pa.
eapply(Frame out);[reflexivity|].
apply(Yeui bs pl rows n bo arr tx log buf address msg fence first low Before After a out(path_mapped _ _ _ _ M Site)Body Pa).
intro Miss.
destruct(YVI a out Body)as(op&Fetch).
assert(Stack:Ycs a).
{ destruct(Placed x Lx)as(ev&rec&Fr&Small&Gap&S).
exists ev,rec;exact(conj Fr(conj Small(conj Gap(YiU x a ev rec eq_refl S)))). }
destruct(classic(Ye6 a op))as[Price|Rest].
*exact(YiR1 a out op Before After(path_mapped _ _ _ _ M Site)Stack Price Fetch Body Pa).
*exact(Dispatch pc out Site Body eq_refl Time(conj eq_refl(conj Pc NC))Pa Miss op Fetch Stack Rest).
Qed.
End PrefixFloor.
End QcTd.
Module Qtw.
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
Import QaD Qio QBo Qhr Qb56 QnY QbW0 QEU QeA Qas QZ Qag Qwr QaF Qap QaW Qlh QazD Qzs Qyf QaE Qbd Qlb QeR QQ Qac Qp9 Qct QJ QcKE QfJ QcTb Qey QaR QN Qau QG Qaz Qbz QgP Qae QbEZ Qmj QcD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example counter92:YVs(n2w 92)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YvM input ctxt s0 k s bs tx log:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n bs+80<=w2n tx ->w2n(YE bs)+64<=w2n log.
Proof.
intros D start M Site Bs Ts J BT.
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YyF input ctxt s0 k st _ s bs tx D Visit From Bs Ts BT)as(j&Fit&_&Name).
destruct(proj1 journal_globals_fixed)as(Stable&All).
rewrite(proj2(Yaf _ _ All _ _ _ _(proj1(path_mapped _ _ _ _ M Visit))Stable From))in J.
rewrite J in Name;injection Name as<-;exact Fit.
Qed.
Theorem YiR5 input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first frames next:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 92)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 s ev rec ->evaluate(Yz,s)=(None,t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yf9 bs pl rows n bo arr tx log buf msg fence first s frames -> (Ycx t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcF t p b len ->Ycx s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcF s u b len) -> (exists ws item,Yay s ws item/\Yay t ws item) /\ Yf9 bs pl rows n bo arr tx log buf msg fence first t next/\ (forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
Proof.
intros D start M0 Site Fetch Fr Lo Gap Stack Call Before After Head Step.
pose proof Head as(_&_&_&ad&low&prior&_& (rn&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key&_).
pose proof Head as(_&_&_&z&l0&pri&_& (r0&ll&_&_& (h0&o&rr&_&_&_& (_&_&_&_&_&_&Name&_) &_) &_) &_).
pose proof(YvM input ctxt s0 k s bs tx log D M0 Site Bs Ts Name BT)as KeyGap.
change(w2n hp<=scratchStart)in Max.
destruct(YM5 input ctxt s0 k s D Site)as(block&kb&Al0&B&Kb&Space).
rewrite Bs in B;injection B as<-.
assert(Sk:forall q u,reached Yz s q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros q u R;destruct(Ykt input ctxt s0 k s q u D Site R)as(b' &B' &K').
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)Yz s q u(proj1 M)eq_refl R))in B'.
rewrite Bs in B';injection B' as<-;exact K'. }
destruct(YfTB input ctxt s0 k s t ev rec kb(YE bs)D Site Fetch Fr Lo Gap Stack Kb Sk ltac:(lia)ltac:(lia)Call)as(_&G&Mem).
pose proof(YVB s t _ M Fetch counter92 Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(W:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->YgKD bs log a ->memory t a=memory s a).
{ intros a Low End Safe;specialize(Safe Key KeyGap);apply Mem;[unfold YWy;lia|lia]. }
assert(Pt:Yn t hp)by(unfold Yn;rewrite G by(cbn;tauto);exact H).
refine(YiQr s t bs pl rows n bo arr tx log buf msg fence first frames next Head _ _ _ Step).
- intros ws item Cache Place Gaps.
pose proof(Yk9 s ws bs item Cache Place)as(_&Span).
destruct Cache as(h&H0&A0&Cap&L0&R).
pose proof(Ydo s hp h H H0)as Eq;subst h.
pose proof(proj2(Yhzg input ctxt s0 k s ws kb D Site(proj1 R)Kb))as Bottom.
split.
+exists hp;refine(conj Pt(conj A(conj Cap(conj L0 _)))).
refine(Yjd s t hp hp ws item R(N.le_refl _)_ Dom Byte _).
*exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,s) (proj1 M)eq_refl _ _ Call).
*intros c len q Seg Fit;apply Mem.
-- unfold YD,YWy in*;destruct Seg as[(-> & ->)|Seg];[lia|].
pose proof R as(_&_&_&Room&Ready).
pose proof(YuG _ _ _ Ready _ _ Seg).
destruct(proj1(Gaps c len Seg));lia.
-- pose proof(Yl7 s hp ws item L0 R c len Seg)as(_&_&End).
unfold YD in Fit;lia.
+destruct Place as(l&u&Min&P).
pose proof P as(tab&b&i&v&c&S&Bound&_).
pose proof R as(_& (_&Slot) &_&Room&_).
unfold Yl in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yr7 s t ws bs l u tab P S);[now rewrite E|].
intros;apply Mem;[unfold YWy;lia|lia].
- intros h os fs hot Layout;pose proof(Ydo s hp h H(proj1 Layout))as Eq;subst h.
refine(Ysg s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp os fs hot Layout Pt A(conj(N.le_refl _)Max)_ _ Dom Byte _).
+apply G;cbn;tauto.
+apply G;cbn;tauto.
+intros q Cell;apply W.
*exact(YKF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
*exact(YuH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout q Cell).
*intros K1 K2.
destruct Cell as[I|[I|[I|(r&c&len&I&Seg&Fq)]]];unfold YD in*;try lia.
pose proof Layout as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_).
destruct(proj1 Group r I)as(_&Away).
assert(Region:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(YE bs)64)by(left;apply Qio.active_key_region).
specialize(Away _ _ c len Region Seg);unfold YU in Away;lia.
- intros addr lo inner Rows.
refine(YgKE s t bs pl rows n bo arr tx first log(n2w 0)addr(BuilderKeyBuffer buf)msg fence first lo inner Before After G J Dom Byte _ Rows).
intros top x Ptr;pose proof(Ydo s hp top H Ptr)as Eq;subst top;exact(W x).
Qed.
End Qtw.
Module QDT.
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
Import QbV Qbm QZ Qaa QJG Qbi Qab QcF QazI QaJ QN QVy Qau Qat QlC QbpF QaT Qa0 QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Definition YiR6 {F}(s t:state 64 F)bs:=forall spec,List.In spec block_rows ->forall z h br,YaB z h br ->Yl s bs(record_offset spec)=panSem.Word(Yo br) ->Ycf(YV br)z s ->Yl t bs(record_offset spec)=panSem.Word(Yo br) /\ Ycf(YV br)z t.
Lemma YiR7 {F}(s:state 64 F)bs:YiR6 s s bs.
Proof. intros spec I z h br R Name Keep;exact(conj Name Keep). Qed.
Lemma YiR8 {F}(s u v:state 64 F)bs:Yj v=Yj u ->YiR6 s u bs ->YiR6 s v bs.
Proof.
intros Frame P spec I z h br R Name Keep.
change(Yl(Yj v)bs(record_offset spec)=panSem.Word(Yo br) /\ Ycf(YV br)z(Yj v)).
rewrite Frame;exact(P spec I z h br R Name Keep).
Qed.
Lemma YiR9 {F}(s u v:state 64 F)bs:YiR6 s u bs ->YiR6 u v bs ->YiR6 s v bs.
Proof.
intros A B spec I z h br R Name Keep.
destruct(A spec I z h br R Name Keep)as(Nm&K).
exact(B spec I z h br R Nm K).
Qed.
Lemma YiRA {F}(s t:state 64 F)bs tx hp os fs ws:List.Forall2(YaU s bs)(block_rows++[YaL])os ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybl s hp r) ->List.NoDup(map Yo((os++fs)++ws)) ->w2n bs+80<dimword 64 ->Ycf(scan_kept s bs tx(os++fs))s t ->YiR6 s t bs.
Proof.
intros Bl Tl Rd ND Fit Keep spec J z h br R Name Old.
split.
- rewrite(YhSB s t _ bs 80(record_offset spec)Keep(or_introl(conj eq_refl eq_refl))ltac:(pose proof(Yh12 spec J);lia)Fit);exact Name.
- destruct(List.Forall2_app_inv_l _ _ Bl)as(prefix&tail&B&T& ->).
inversion T as[|spec0 mark sl ol Bound Nil];subst;inversion Nil;subst.
destruct(YA2 _ _ _ B spec J)as(q&I& (_&Stamp) &_).
rewrite Name in Stamp;injection Stamp as Addr.
assert(Incl:List.In q((prefix++[mark])++fs))by(apply in_or_app;left;apply in_or_app;now left).
assert(Head:YV br(Yo br)88)by(left;auto).
pose proof(proj2(Ydw z h br _ _ R Head))as Room.
pose proof(w2n_lt h)as Cap.
assert(W:forall i,i<=80 ->Yl s(Yo br)i=Yl z(Yo br)i).
{ intros i Low;unfold Yl;apply(Old _ _ _ Head).
unfold YD;rewrite Yq by lia;lia. }
assert(Same:br=q).
{ pose proof(YrX s hp q(Rd q Incl))as Read.
rewrite<-Addr in Read;unfold YEc,YQU in Read.
rewrite !W in Read by lia.
exact(eq_trans(eq_sym(YrX z h br(YaQ z h br R)))Read). }
subst br;intros b k a Seg Cell;refine(eq_trans(Keep b k a _ Cell)(Old b k a Seg Cell)).
right;right;exists q;split;[exact Incl|split;[|split;[|exact Seg]]].
+destruct Bound as((_&M) &_);change(Yl s bs 72=panSem.Word(Yo mark))in M.
change(Yo q<>theWord(Yl s bs 72));rewrite M.
rewrite<-!List.app_assoc in ND;apply(YeXB prefix _ q mark ND I);now left.
+destruct(YA2 _ _ _ Tl(Build_record_table 40 52 56 8)ltac:(cbn;tauto))as(codeRow&Ic& (_&Code) &_).
change(Yl s tx 40=panSem.Word(Yo codeRow))in Code.
change(Yo q<>theWord(Yl s tx 40));rewrite Code.
rewrite<-List.app_assoc in ND.
apply(YeXB(prefix++[mark])_ q codeRow ND);[apply in_or_app;now left|apply in_or_app;now left].
Qed.
End QDT.
Module QCj.
Import Qpl.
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
Import QaD Qbp8 Qbm QzS Qev Qas QZ QT QU Qbow Qb3 Qan Qaa Qht QbpE QbpG Qboq QeR QHT QasU QJG Qai QbO QJ Qab QcF QB5 QfO Qlq QY QMF Q0l QaJ QaR QN Qau Qat QG QvS QlC Qae Qa9 QbE QcC.
Open Scope N_scope.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Local Opaque evaluate Yi guestAst.
  Definition YiRB {F}(s:state 64 F)bs(tx:word 64)(X:word 64->N->Prop) :=forall h r,Ybl s h r ->Yl s bs 72=panSem.Word(Yo r) ->forall b len,YV r b len ->w2n b<w2n tx ->X b len.
Definition mark_step {F}(s t:state 64 F)bs tx:=forall X,YiRB s bs tx X ->YiRB t bs tx X.
Lemma YJg {F}(s t:state 64 F)bs tx:Yj t=Yj s ->mark_step s t bs tx.
Proof.
intros E X Prev hp r(Base&Width&Wide&Live)Slot b len Seg Early.
assert(Mem:memory t=memory s)by exact(f_equal(@memory 64 _)E).
refine(Prev hp r(conj Base(conj Width(conj Wide _)))_ b len Seg Early).
- refine(Ymt t s hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)Width eq_refl(eq_sym(f_equal(@memaddrs 64 _)E)) (eq_sym(f_equal(@be 64 _)E))_).
intros;now rewrite Mem.
- unfold Yl in*;now rewrite Mem in Slot.
Qed.
Lemma YiRC {F}(s:state 64 F)(hp:word 64)top r q b k:Ybl s top q ->Yo q=Yo r ->(q=r \/w2n hp<=w2n(array_keys(table_arrays_at q))) ->YV q b k ->YV r b k \/w2n hp<=w2n b.
Proof.
intros(_&_&_&Live)Addr[->|Low]Seg;[left;exact Seg|].
destruct Live as(Min&Ak&An&Ao&End&Shape).
destruct Shape as(pos&next&live&slots& ((F0&N0&O0) &K0&K1&_) &_).
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];[left;left;auto|right;lia|right;lia|right;lia].
Qed.
Lemma YiRD {F}(s t:state 64 F)bs tx h top r q:Ybl s h r ->Yl s bs 72=panSem.Word(Yo r) ->Ybl t top q ->Yl t bs 72=panSem.Word(Yo q) ->w2n tx<=w2n h ->Yo q=Yo r -> (q=r \/w2n h<=w2n(array_keys(table_arrays_at q))) ->mark_step s t bs tx.
Proof.
intros R A Q B Low Eq Loc X Prior hp u Ru Slot p len Seg Early.
rewrite B in Slot;injection Slot as Same.
assert(q=u)by exact(Yba t top hp q u Q Ru Same).
subst u;destruct(YiRC t h hp r q p len Ru Eq Loc Seg)as[Old|New];[exact(Prior h r R A p len Old Early)|lia].
Qed.
Theorem YiRE input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret(wanted:word 64->Prop)X(scope:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Yd2 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X en dir packet) ->Yc3 en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->YbA en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) -> (forall a,wanted a ->exists b n,owns b n/\YD b n a) -> (forall h,Yn en h ->w2n bo+72<=w2n h) -> (forall addr,Ya en(strlit "addr")addr ->Ynr en tx addr) ->YP5 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step en t bs tx.
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room ArgKey Sites Run Cut.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(YVS en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin&registry&R&ks&ns&ord&half&parts&records&zones&hp&r&ix&Name&Size& (Live&CProt) &H&Group&Priv&Dir&Db&AT&Bind&Ready&W&Str&Bound&Buffer&Apart&Ret&RowLow&PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr&slot&ws&item&A&S&Suffix&Alloc&CacheSites&WsLow&WC& (HeadEnd&CacheSeg) &Peer&InitialCache&PI).
pose proof(ArgKey addr A)as Key.
assert(SepBuf:forall b n,YFN bs r b n ->YU b n buf 64).
{ intros b0 size[(-> & ->)|Seg];[left;exact BsBuf|].
pose proof(proj1(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(ht&os&fs&ws0&Ptr&_&_&_&_&_&_&_&_&_&Bl&Tr&Wa&Gr&_).
assert(ht=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
destruct(Ybv en bs _ _ YaL Bl ltac:(apply in_or_app;right;left;reflexivity))as(xs&q&ys&Eq& (_&Field) &_).
assert(J:List.In q((os++fs)++ws0))by(apply in_or_app;left;apply in_or_app;left;rewrite Eq;apply in_elt).
change(Yl en bs 72=Word(Yo q))in Field.
assert(q=r)by(apply(Yba en hp hp q r(proj1(proj1 Gr q J))(proj1(proj2(proj2(proj2(proj2(proj2 Ret)))))));pose proof(proj2 Bind);congruence);subst q.
assert(Scratch:owns buf 64)by(left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
pose proof(proj2(proj1 Gr r J)buf 64 b0 size Scratch Seg)as Apart0;unfold YU in*;lia. }
pose proof(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(proj1 Ts)as(ht&os&fs&ws0&Ptr&Pal&Lim&BL&TL&MF&Fst&Limit&_).
assert(ht=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
specialize(Room hp H).
set(Tables:=fun u:state 64 HostMemory.HostMemory=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns).
assert(Getter:forall g z v,reached index_body en(YVm true)g ->Ya g(strlit "addr")addr ->Tables g ->YbA g msg ->Ynr g tx addr ->evaluate(YVm true,g)=(Some(panSem.Return v),z) ->lower<=clock z ->Tables z).
{ intros g z v G Arg Tg Sg(outer&SlotField&Indexed)Get Time.
exact(proj1(proj1(Yh0U input ctxt s0 k sys g z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr outer lower v wanted D Sys(reached_trans _ _ _ _ _ _ At G)U Pair Low Tg Sg Arg SlotField Indexed Owned(fun u h Site=>Suffix u h(reached_trans _ _ _ _ _ _ G Site))Get Time))). }
assert(FreshRow:forall pre h,reached index_body en(YhT true)pre ->Tables pre ->Yn pre h ->exists Z,(forall b n,Z b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n h) /\(forall b n,Z b n ->YU b n buf 64) /\Yz7 pre h buf Z/\Y7 pre bs tx msg fence first owns/\Yj7 pre bs tx msg owns Z).
{ intros pre h Site Tb Ph;destruct(Alloc pre h Site Tb Ph)as(Z&B&Diff0&NewLive&C&Rest);exists Z;exact(conj B(conj Diff0(conj NewLive(conj(proj1 Tb)C)))). }
destruct(Yh0s input ctxt s0 k sys en t lower bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first bo hp r addr slot ret D Sys At U Pair Ret RowLow Room ltac:(lia)H Pal Lim Front Key A KB ltac:(pose proof(w2n_lt hp);lia)SepBuf CacheSites ltac:(lia)ltac:(lia)ltac:(lia)Al BsBuf BufTx Ts Sep S Getter FreshRow Run Cut)as(h&q&P&_&_&Eq&Loc&Final&_).
exact(YiRD en t bs tx hp h r q(YaQ en hp r Ready) (proj2 Bind) (proj1(proj2(proj2(proj2(proj2(proj2 Final)))))) (proj2(proj1(proj2 Final)))ltac:(lia)Eq Loc).
Qed.
Lemma YEy {F}(s u t:state 64 F)bs tx:mark_step s u bs tx ->mark_step u t bs tx ->mark_step s t bs tx.
Proof. intros A B X H;exact(B X(A X H)). Qed.
Lemma YiRF {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns ->Yj7 s bs tx msg owns X ->Ycf X s t ->mark_step s t bs tx.
Proof.
intros((h&os&fs&ws&H&_&_&BT&TF&_&_&_&_&_&B&T&W&Group&_) &hp&parts&records&zones&old&fresh&index&_&_&Bl&_&_&Ready&_)Cover Keep.
specialize(Cover h os fs ws H B T W Group).
destruct(YA2 _ _ _ Bl YaL ltac:(apply in_or_app;right;now left))as(r&I& (_&Field) &_).
change(Yl s bs 72=panSem.Word(Yo r))in Field.
pose proof(Ready r(in_or_app _ _ _(or_introl I))(or_introl I))as R.
destruct(YA2 _ _ _ B YaL ltac:(apply in_or_app;right;now left))as(other&J& (_&Nm) &_).
change(Yl s bs 72=panSem.Word(Yo other))in Nm.
rewrite Field in Nm;injection Nm as Eq.
assert(Old:Yl t bs 72=panSem.Word(Yo r)).
{ rewrite<-Field;unfold Yl.
assert(InBs:YD bs 80(bs+n2w 72)%w)by(unfold YD;rewrite Yq by(pose proof(w2n_lt tx);lia);lia).
destruct(Cover(bs+n2w 72)%w(or_introl InBs))as(b&k&A&C);exact(Keep b k _ A C). }
intros Z Prev top q Q Fld b len Seg Early.
rewrite Old in Fld;injection Fld as Addr.
assert(q=r).
{ refine(YIe s t hp top r q(YaQ s hp r R)Q(eq_sym Addr)_).
intros a C.
assert(Cell:Yi1 bs tx msg((os++fs)++ws)a).
{ right;right;right;exists other,(Yo r),88;split.
- apply in_or_app;left;apply in_or_app;now left.
- exact(conj(or_introl(conj Eq eq_refl))C). }
destruct(Cover a Cell)as(p&l&A&D).
exact(Keep p l a A D). }
subst q;exact(Prev hp r(YaQ s hp r R)Field b len Seg Early).
Qed.
End QCj.
Module QcTe.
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
Import QJG QDT QBY Q0l QN QVy Qat QbpF QaT QcC.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiRG {F}(mid s:state 64 F)bs tx sources:w2n bs+72<dimword 64 ->Yp5 mid s bs tx sources ->YiR6 mid s bs.
Proof.
intros Fit(h&os&fs&Bl&_&Ready&_&Keep)spec J z h0 br R Name Old.
pose proof(eq_trans(YhSB mid s _ bs 72(record_offset spec)Keep(or_introl(conj eq_refl eq_refl))(Yh12 spec J)Fit)Name)as Slot.
split;[exact Slot|].
destruct(YA2 _ _ _ Bl spec J)as(cur&InB& (_&B) &_).
rewrite Slot in B;injection B as Addr.
pose proof(in_or_app os fs cur(or_introl InB))as I.
assert(Same:cur=br).
{ refine(YIe z s h0 h br cur(YaQ z h0 br R) (Ready cur I)(eq_sym Addr)_).
intros a C;refine(eq_trans(Keep(Yo br)88 a _ C) (Old _ _ a(or_introl(conj eq_refl eq_refl))C)).
right;right;exists cur;split;[exact I|left;auto]. }
subst cur;intros b k a Seg Cell.
exact(eq_trans(Keep b k a(or_intror(or_intror(ex_intro _ br(conj I Seg))))Cell)(Old b k a Seg Cell)).
Qed.
End QcTe.
Module QcTf.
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
Import Qbm QZ QJG Qbi Qab QazI QaJ QN QVy Qau Qat QlC QaT Qa0 QcC QCj Qbv Q0l.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YiRH {F}(s t:state 64 F)bs tx hp os fs ws:List.Forall2(YaU s bs)(block_rows++[YaL])os ->List.Forall2(YaU s tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybl s hp r) ->List.NoDup(map Yo((os++fs)++ws)) ->w2n bs+80<dimword 64 ->Ycf(scan_kept s bs tx(os++fs))s t -> (forall r,List.In r os ->Yo r=load_table(memory s)bs 72 ->YaB s hp r) -> (forall r,List.In r os ->Yo r<>load_table(memory s)tx 40 ->forall a,YD(Yo r)88 a ->memory t a=memory s a) ->mark_step s t bs tx.
Proof.
intros Bl Tl Rd ND Fit Keep Fresh Header X Old h row R Field b len Seg Early.
destruct(YA2 _ _ _ Bl YaL ltac:(apply in_or_app;right;now left))as(q&I& (_&Stamp) &_).
change(Yl s bs 72=panSem.Word(Yo q))in Stamp.
rewrite(YhSB s t _ bs 80 72 Keep(or_introl(conj eq_refl eq_refl))ltac:(lia)Fit),Stamp in Field.
injection Field as Addr.
assert(Q:YaB s hp q).
{ apply(Fresh q I);change(Yo q=theWord(Yl s bs 72));now rewrite Stamp. }
assert(row=q).
{ refine(YIe s t hp h q row(YaQ s hp q Q)R(eq_sym Addr) (Header q I _)).
destruct(YA2 _ _ _ Tl(Build_record_table 40 52 56 8)ltac:(cbn;tauto))as(codeRow&Ic& (_&Code) &_).
change(Yl s tx 40=panSem.Word(Yo codeRow))in Code.
change(Yo q<>theWord(Yl s tx 40));rewrite Code.
rewrite<-List.app_assoc in ND.
apply(YeXB os _ q codeRow ND I);apply in_or_app;now left. }
subst row;exact(Old hp q(YaQ s hp q Q)Stamp b len Seg Early).
Qed.
End QcTf.
Module QQS.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import Qae Qat Qb5 QcC QcF.
Import QMP Qau QBD.
Open Scope N_scope.
  Definition YiRI(dir buf limit:word 64)(keep:word 64->N->Prop)b len:=w2n dir<=w2n b/\ w2n b+len<=w2n limit/\ YU b len buf 64/\ forall p k,keep p k ->YU b len p k.
Definition Ywo {F}(s:state 64 F)dir buf limit keep:=forall hp ix,Yn s hp ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b len,YV ix b len ->YiRI dir buf limit keep b len.
Lemma YiRJ {F}(s t:state 64 F)dir buf limit keep:YrP s t ->Ywo s dir buf limit keep ->Ywo t dir buf limit keep.
Proof.
intros O W h r H N R;destruct(O h r H N R)as(h0&P&G&I);exact(W h0 r P G I).
Qed.
Lemma YiRK {F}(s:state 64 F)dir buf limit keep:Ywo s dir buf limit keep ->YPR s dir limit.
Proof.
intros W h r H N R b len Seg;destruct(W h r H N R b len Seg)as(L&U&_);auto.
Qed.
Lemma YiRL {F}(s:state 64 F)dir buf limit keep hp ix:FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->YaB s hp ix ->(forall b len,YV ix b len ->YiRI dir buf limit keep b len) ->Ywo s dir buf limit keep.
Proof.
intros Name Ready Span h q H Named Live;assert(ix=q).
{ apply(Yba s hp h ix q(YaQ s hp ix Ready)(YaQ s h q Live));rewrite Name in Named;now injection Named. }
subst q;exact Span.
Qed.
End QQS.
Module QcTg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qio QsF Qb5 Qas Qld QZ QT Qag Qb7l QQf Qb7r Qb3 Qaa QQ Qba QQS Qbv Qb8S QB5 Qlq QaJ Qau Qat Qaz QBD QayR Qb7o Qb7m Qb7n Qb7p QaT Qae Qa9 QbE Qa0.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Theorem YiRM(reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X Y:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let key:=YE bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yaj bs tx ->w2n key+52<=w2n arr+128 ->X key 52 ->(forall hp r,Yn s hp ->Ybl s hp r ->Yl s tx 40=Word(Yo r) ->forall b len,YV r b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->Ywo s dir buf tx reserve ->w2n key+52<=w2n dir ->w2n dir<=w2n buf ->w2n buf<=w2n tx ->w2n tx<=w2n(load_table(memory s)tx 40) ->evaluate(body,s)=(Some(panSem.Return rv),t) -> (forall hp top,Yn s hp ->Yn t top ->YeyW hp top X Y) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y t dir packet) /\ YrP s t/\ Ywo t dir buf tx reserve/\ load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns key M Sk Order Early Xkey Cover Initial Span KeyFloor DirBuf BufTx RowFloor Run Ext.
pose proof(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Initial)as Storage.
pose proof(YdV s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Storage)as Plain.
pose proof(YeyZ s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y packet M Sk Order Early Xkey Cover Storage Run Ext)as Next.
destruct Initial as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Runtime as(h&os&fs&ws&Ptr&A&L&BT&TF&FM&MF&FP&_&Ts&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
destruct Order as(Before&After);change(w2n key+64<=w2n tx)in After.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv s tx _ _ spec T Member)as(xs&q&ys&Eq&Slot&W&Str).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite Eq;apply in_or_app;right;now left).
destruct(proj1 G q InQ)as(Row&Apart).
assert(Safe:forall p size,YV q p size ->YU key 52 p size).
{ intros p size S;pose proof(Apart key 64 p size ltac:(apply Qio.active_key_region)S)as Ap.
unfold YU in*;lia. }
destruct(YeyT s t hp tx key q rv M H A L Sk ltac:(lia)ltac:(pose proof(w2n_lt fence);lia)Ts Slot Row Safe Run)as(Top&KeptName&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Top as(top&Pt&Al&Grow).
assert(Addr:load_table(memory s)tx 40=Yo q).
{ unfold load_table;pose proof(proj2 Slot)as V;change(memory s(tx+n2w 40)%w=Word(Yo q))in V;now rewrite V. }
rewrite Addr in RowFloor.
assert(NamedT:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo item))).
{ rewrite(Yao _ _(proj1 storage_index_global_closed)(body,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Live:YaB t top item).
{ pose proof(Span hp item H Named Ready60)as Window.
destruct Ready60 as(Base0&Wi&Wide&Old).
refine(conj Base0(conj Wi(conj Wide _))).
apply(Ygu s t hp top _ _ _(table_lanes item)_ Old(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C.
destruct(Yh1 _ _ _ _ _ _ Old Base0 Wide b len Seg)as(Lo&Size&End).
destruct(Window b len Seg)as(Left&Right&_);apply(Keep b len a Lo Size End);[right;lia| |exact C].
intros c k Src;pose proof(YtX s hp q c k Row Src);left;lia. }
destruct Accounts as(_&Base&AC);destruct(YGp s hp dir _ _ AC)as(ks&ns&ord&half&AT).
split;cycle 1.
{ split;[exact(Yezb s t hp top item H Named Ready60 NamedT Live)|].
split;[exact(YiRL t dir buf tx reserve top item NamedT Live(Span hp item H Named Ready60))|].
unfold load_table;rewrite(Keep tx 72(tx+n2w 40)%w);[reflexivity| |lia| |right;lia| |].
- destruct(proj1 G q InQ)as((Lq&_)&_);destruct Dir as(_&_&LD&_);lia.
- lia.
- intros c k S;exact(Apart tx 72 c k(or_intror(conj eq_refl eq_refl))S).
- unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
refine(Yeze t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60(conj Live Guard)).
refine(YqC s t hp top dir parts parts records zones Dir M Dom Byte Pt(proj1 Grow)(or_introl eq_refl)KeptName _).
intros p len Piece a Cell;assert(Phys:Y6G s hp dir registry R ks ns ord half parts records zones p len)by(now right).
destruct(YeyU X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir p len Phys)as(Low&Width' &End).
apply(Keep p len a Low Width' End);[| |exact Cell].
- destruct Regions as(_&_&_&_&KeyPart);exact(YWw X origin s hp dir registry R ks ns ord half parts records zones packet key 52 Group AT Dir Xkey KeyPart p len Phys).
- intros c k S;exact(YWw X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir(Cover hp q H Row(proj2 Slot)c k S)(Sep q InQ c k S)p len Phys).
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
Import Qb3 Qc2 QaQ QJG QCj QfO Qb83 QaD QZ QcF Qaa QaT QU Qa9 Qas Q3o QQ QN QbO QbE QcC Qbm Qat Qau QJ Qae QbV QT Qab.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiRN {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:registered_scan_tables t bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns -> (forall h r,Yn t h ->YaB t h r ->Yl t bs 72=Word(Yo r) ->exists hp,Yn s hp/\YaB s hp r/\Yl s bs 72=Word(Yo r)) ->mark_step s t bs tx.
Proof.
intros(_&hp&parts&records&zones&old&fresh&index&H&_&Bl&_&_&Ready&_)Back X Prev h r R Name b len Seg Early.
destruct(YA2 _ _ _ Bl YaL ltac:(apply in_or_app;right;now left))as(q&I& (_&Stamp) &_).
change(Yl t bs 72=Word(Yo q))in Stamp.
pose proof(Ready q(in_or_app _ _ _(or_introl I))(or_introl I))as Q.
destruct(Back hp q H Q Stamp)as(h0&_&R0&Slot).
rewrite Name in Stamp;injection Stamp as Addr.
assert(r=q)by exact(Yba t h hp r q R(YaQ t hp q Q)Addr).
subst r;exact(Prev h0 q(YaQ s h0 q R0)Slot b len Seg Early).
Qed.
Theorem YiRO {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YvZ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->registered_scan_tables s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ->evaluate(p,s)=(None,t) ->mark_step s t bs tx.
Proof.
intros owns Piece M K Low Hi Plain Run X Cov h r Rt Bd.
destruct(Yeyw s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final&Fd&Words).
destruct Plain as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Rest).
assert(Own:YdP(YbE bs pl rows n log bo arr(BuilderKeyBuffer buf)tx)tx buf 64).
{ left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(Same:forall r,YaB s hp r ->(forall b len,YV r b len ->YU buf 64 b len) ->YEc t(Yo r)=YEc s(Yo r)).
{ intros rr Rdy A;assert(S:YV rr(Yo rr)88)by(left;auto).
pose proof(Ydw s hp rr _ _ Rdy S)as(_&End);specialize(A _ _ S).
assert(W:forall off,List.In off[0;8;32;40;48;80] ->Yl t(Yo rr)off=Yl s(Yo rr)off).
{ intros off O;unfold Yl;apply Words;assert(off+8<=88)by(cbn in O;lia);rewrite Yq by(pose proof(w2n_lt hp);lia);unfold YU in A;lia. }
unfold YEc,YQU;repeat rewrite W by(cbn;tauto);reflexivity. }
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL B Member)as(xs&q&ys&Eq&Bind&_).
assert(Q:List.In q old)by(rewrite Eq;apply in_elt);assert(InQ:List.In q(old++fresh))by(apply in_or_app;now left).
pose proof(proj2 Bind)as S;change(Yl s bs 72=Word(Yo q))in S.
assert(Kept:Yl t bs 72=Yl s bs 72)by(unfold Yl;apply Words;rewrite Yq by(pose proof(w2n_lt tx);lia);left;lia).
pose proof(Strong q InQ(or_introl Q))as Live.
rewrite Kept,S in Bd;injection Bd as Id.
assert(Away:forall b len,YV q b len ->YU buf 64 b len)by(intros b len S0;exact(proj2(proj1 G q InQ)buf 64 b len Own S0)).
assert(E:r=q)by(rewrite<-(YrX t h r Rt),<-Id,(Same q Live Away);exact(YrX s hp q(YaQ s hp q Live))).
subst r;exact(Cov hp q(YaQ s hp q Live)S).
Qed.
End QcTh.
Module QcTi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbLa QVC Qb49 Qb8E QaD QsF Qc7 QES Qb5 QzS Q3o Qfi Qb8T Qas Qxc QeH Qld QT Qag Qb7s QU Qb3 Qan Qaa Qah QatX Qb83 Qht QQ Qc1 Qac Qai ProtectedGlobal QJ QcF QQS Qbv Qb8S Qb80 QB5 Qlq Qcw Qau Qat QG QBD QayR Qb7o Qb82 Qb7m Qb7n QEj Qae Qa9 QcC Qaup QhW Qh9.
Open Scope N_scope.
Import panLang.
Import lemmas.
Import alignment.
Local Abbreviation allocation:=(YhT false).
Theorem YiRP(reserve:word 64->N->Prop) {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(X:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YvZ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->X buf 64 ->YBC s bs X ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->Ywo s dir buf tx reserve ->evaluate(p,s)=(None,t) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X t dir packet) /\YrP s t/\ Ywo t dir buf tx reserve/\load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns Piece M K Low Hi Xb Cov Init Span Run.
pose proof(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yeyz s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X packet Piece M K Low Hi Xb Cov PlainStorage Run))as Next.
pose proof(YdV s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
destruct(Yeyw s t p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece M K Low Hi Plain Run)as(Final&Fd&Words).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YGp s hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(Gl:globals t=globals s).
{ apply fmap_ext;intro k;refine(ProtectedGlobal.globals_check_sound k _(Yuj k 5)p _ s t _(proj1 M)Run).
destruct Piece as[->|[->| ->]];reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Stop:Yn t hp)by(unfold Yn;rewrite Gl;exact H).
pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
assert(Ret:YaB t hp item).
{ destruct Ready60 as(Base&WidthI&Wide&Live);split;[exact Base|split;[exact WidthI|split;[exact Wide|]]].
apply(Ygu s t hp hp _ _ _(table_lanes item)_ Live(N.le_refl _)WidthI eq_refl Dom Byte).
intros b len a Seg C;apply Words;specialize(Span hp item H Named(conj Base(conj WidthI(conj Wide Live)))b len Seg);unfold YiRI,YU in*;unfold YD in C;lia. }
split;[|split;[exact(Yezb s t hp hp item H Named Ready60 ltac:(now rewrite Gl)Ret)|split]].
- refine(Yeze t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X hp parts records zones item Next _ _ Width60(conj Ret Guard));[|now rewrite Gl].
refine(YqC s t hp hp dir parts parts records zones Dir M Dom Byte Stop(N.le_refl _)(or_introl eq_refl)(f_equal(fun g=>FLOOKUP g(strlit "bal_accounts"))Gl)_).
intros b len Part a C;apply Words.
pose proof(YWw X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb(proj1(proj2(proj2(proj2 Regions))))b len(or_intror Part))as Away.
unfold YD,YU in*;lia.
- apply(YiRL t dir buf tx reserve hp item);[now rewrite Gl|exact Ret|exact(Span hp item H Named Ready60)].
- unfold load_table;rewrite(Words(tx+n2w 40)%w);[reflexivity|].
destruct Runtime as(h&os&fs&ws&_&_&_&_&Tx&_).
rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
Theorem YiRQ(reserve:word 64->N->Prop) {F}(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Ygb s t X in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->X buf 64 ->(forall hp ix,Yn s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b len,YV ix b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->YbA s msg ->Ywo s dir buf tx reserve ->YzB s ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y t dir packet) /\ YrP s t/\ Ywo t dir buf tx reserve/\YzB t/\load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Span Pairs Run.
pose proof(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(Yfpm initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet M Base Root Low Before Hi Align KB Xb Cov PlainStorage Stable Run))as Next.
pose proof(Yeyt initial s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv M Base Root Low Before Hi Align KB(YdV s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)Stable Run)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YGp s hp dir _ _ AC)as(ks&ns&ord&half&AT).
set(keep:=fun b len=>Y6G s hp dir registry R ks ns ord half parts records zones b len \/YV item b len \/ (b=tx/\len=72)).
pose proof(proj2 Group)as(_&_&_&_&_&Hp&Al&Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap&os&fs&ws&P&_&_&BL&TL&MF&Fst&Limit0&_).
assert(heap=hp)by(unfold Yn in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs&Tx&Cell&Buf&Key).
assert(Bounds:forall b n0,YuR keep buf b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros b n0[[Phys|[Seg|(-> & ->)]]|(-> & ->)];try(unfold sourceBase in Low;lia).
- exact(YeyU X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b n0 Phys).
- destruct Ready60 as(B0&W&Wide&Live);exact(Yh1 _ _ _ _ _ _ Live B0 Wide b n0 Seg). }
assert(Apart:Yau(YuR keep buf)ix).
{ intros b n0 c k[[Phys|[Seg|TxSeg]]|BufReg]Piece;[|exact(Yezf _ _(Pairs hp ix item H Name Named Ready Ready60)b n0 c k Seg Piece)|exact(IXapart _ _ _ _(or_intror(or_introl TxSeg))Piece)|exact(Scratch _ _ _ _ BufReg Piece)].
exact(YWw X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir(Cov hp ix H Name Ready c k Piece)(SI c k Piece)b n0 Phys). }
destruct(YeBx initial s t hp ix buf rv keep M Base Root H Al ltac:(lia)Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Hit&A&Grow&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yao _ _(proj1 accounts_key_preserved)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run)).
assert(NamedT:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo item))).
{ rewrite(Yao _ _(proj1 storage_index_global_closed)(allocation,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaB t top item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base0&Wi&Wide&Live);split;[exact Base0|split;[exact Wi|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes item)_ Live(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C;apply(Words b len a(or_intror(or_introl Seg))C);specialize(Slab b len Seg);unfold YiRI,YU in*;unfold YD in C;lia. }
split;[|split;[exact(Yezb s t hp top item H Named Ready60 NamedT Ret)|split;[exact(YiRL t dir buf tx reserve top item NamedT Ret(Span hp item H Named Ready60))|split]]].
- refine(Yeze t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item Next _ NamedT Width60(conj Ret Guard)).
refine(YqC s t hp top dir parts parts records zones Dir Ms Dom Byte Hit(proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:Y6G s hp dir registry R ks ns ord half parts records zones b len)by(now right).
apply(Words b len a(or_introl Phys)C).
pose proof(YWw X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb Buf b len Phys);unfold YD,YU in*;lia.
- intros h ac st P0 Na Ns Ra Rs.
assert(st=item)by(apply(Yba t h top st item(YaQ t h st Rs)(YaQ t top item Ret));rewrite NamedT in Ns;now injection Ns).
assert(ac=Yd7 ix arrays).
{ apply(Yba t h top ac _(YaQ t h ac Ra)(YaQ t top _ New)).
assert(NamedA:FLOOKUP(globals t)(Yag false)=Some(ValWord(Yo ix)))by(rewrite(Yao _ _(proj1 fill_preserves_builder_index)(allocation,s)(proj1 Ms)(proj2 fill_preserves_builder_index)_ _ Run);exact Name).
rewrite NamedA in Na;now injection Na. }
subst st ac;exact(Yezg s t hp top ix item _ Ready60 New eq_refl Origin(Pairs hp ix item H Name Named Ready Ready60)).
- unfold load_table;rewrite(Words tx 72 _(or_intror(or_intror(conj eq_refl eq_refl))));[reflexivity| |].
all:try unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
Theorem YiRR(reserve:word 64->N->Prop)input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->X(n2w 88)prefix ->lo<=88+prefix ->Yd2 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X en dir packet) ->Ywo en dir buf tx reserve ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yd2 last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X last dir packet) /\ YrP en last/\ Ywo last dir buf tx reserve/\load_table(memory last)tx 40=load_table(memory en)tx 40.
Proof.
intros owns D start At Nib lo L F I U P Xprefix EndPrefix Init Span Run Time.
pose proof(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(YezD input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X packet prefix D At Nib L F I U P Xprefix EndPrefix PlainStorage Run Time)as Next.
pose proof(YdV en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(Yep3 input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D At Nib L F I U P Plain Run Time)as Final.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YGp en hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
destruct(Yie after_block_read en last(w2n hp)rv(proj1 Me)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
pose proof(proj1 Final)as(other&os&fs&ws&Other&Align&Hi&_).
assert(E:other=next)by(unfold Yn in Other,Hn;rewrite Hn in Other;now injection Other);subst other.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yao _ _(proj1 witness_accounts_key)(after_block_read,en) (proj1 Me) (proj2 witness_accounts_key)_ _ Run)as Gl.
assert(Lower:YxE dir records zones lo)by(destruct Floor as(Lo&Recs&Zones);split;[lia|split;[intros ad Member;specialize(Recs ad Member);lia|intros ad j p len Member Z;specialize(Zones ad j p len Member Z);lia]]).
assert(Keep:forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Low End;apply(YkW en last a rv(proj1 Me));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib);unfold lo in*;try assumption;lia. }
assert(NamedT:FLOOKUP(globals last)(Yag true)=Some(ValWord(Yo item))).
{ rewrite(Yao _ _(proj1 storage_index_global_closed)(after_block_read,en)(proj1 Me)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaB last next item).
{ pose proof(Span hp item H Named Ready60)as Slab;destruct Ready60 as(Base&W&Wide&Live).
split;[exact Base|split;[exact W|split;[exact Wide|]]].
apply(Ygu en last hp next _ _ _(table_lanes item)_ Live(proj1 Grow)W eq_refl Dom Byte).
intros b len a Seg C;destruct(Slab b len Seg)as(LowDir&_);pose proof(Yh1 _ _ _ _ _ _ Live Base Wide b len Seg).
destruct Lower as(LD&_);apply Keep;unfold YD in C;lia. }
split;[|split;[exact(Yezb en last hp next item H Named Ready60 NamedT Ret)|split]].
- refine(Yeze last bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns X next parts records zones item Next _ NamedT Width60(conj Ret Guard)).
refine(YqC en last hp next dir parts parts records zones Dir Me Dom Byte Hn(proj1 Grow)(or_introl eq_refl)Gl _).
intros b len Piece a C;assert(Phys:Y6G en hp dir registry R ks ns ord half parts records zones b len)by(now right).
pose proof(Yeyv X origin en hp dir registry R ks ns ord half parts records zones packet lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(YeyU X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(_&_&End).
apply Keep;unfold YD in C;lia.
- exact(YiRL last dir buf tx reserve next item NamedT Ret(Span hp item H Named Ready60)).
- unfold load_table;rewrite(Keep(tx+n2w 40)%w);[reflexivity| |].
all:destruct Runtime as(h&os0&fs0&ws0&Ptr&A&Lim&BT&TF&FM&MF&FP&_);unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcTi.
Module QcTj.
Import QCj QcTh.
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
Import QbLZ QbLb QbLa QVC Qb8L Qbok Qc4m Qb8H Qb86 Qb8V Qb8J Qb8I QaD QsF Qb8U Qb8F Qb8G Qc7 Qb9 Qbm QES Qb5 Q3o Qc4l Qb8T Qev Qas QeN Qld QZ QT Qag Qb7s QU Qrz Qaw Qb3 Qan Qaa Qah Qht Qb84 Qb6r QKz Qb8Q QbLX QZv QQ QHT Qc1 QSq Qac Qai Qb8a Qkt Qaf QJ QaU Qab QcF QQS QcTi Qbv Qb8S Qb4W Q5t QB5 QfO Qlq Qs2 QY QMF QaJ QN QOH Qau Qat QG QBD QayR Qb7o Qb7m Qb7n QaT Qae Qa9 QbE Qa0 QcC.
Open Scope N_scope.
  Lemma scan_window_frame {F}(s t:state 64 F)dir buf tx reserve:Yj t=Yj s ->Ywo s dir buf tx reserve ->Ywo t dir buf tx reserve.
Proof. intros E;exact(YiRJ s t dir buf tx reserve(YCR s t E)). Qed.
Theorem YiRS(reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv(X:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Ygb s t X in mapped s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) -> (forall h r,Yn s h ->YaB s h r ->Yo r=dst ->forall c k,YV r c k ->X c k) ->List.In br(block_rows++[YaL]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->YiB s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Ywo s dir buf tx reserve ->Yezh s dst ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) -> (br=YaL ->mark_step s t bs tx) /\ Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y t dir packet) /\ YrP s t/\ Ywo t dir buf tx reserve/\Yezh t dst/\ load_table(memory t)tx 40=load_table(memory s)tx 40.
Proof.
intros owns Y M Init Cov Bin Tin Size D S Indexed Tab Key Val Span Away Run.
pose proof(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as PlainStorage.
pose proof(proj1(YezF s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv X packet M PlainStorage Cov Bin Tin Size D S Indexed Tab Key Val Run))as Next.
pose proof(YdV s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Init)as Plain.
pose proof(Yeps s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Plain Bin Tin Size D S Indexed Tab Key Val Run)as Final.
destruct(YZg s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as(Rt&Cat).
destruct(YezE s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop br tr dst src key value rv M Rt Cat Bin Tin Size D S Indexed Tab Key Val Run)as((h&top&r&q&Ph&Hit&A&Grow&Ready&New&Id&IdT&Origin) &W).
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&IxReady&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item0&Named&Width60&Ready60&Guard) &IX).
assert(E:hp=h)by(unfold Yn in H,Ph;rewrite H in Ph;now injection Ph);subst h.
destruct Accounts as(_&Addr&AC);destruct(YGp s hp dir _ _ AC)as(ks&ns&ord&half&AT).
destruct(Ybv s bs _ _ br B Bin)as(xs&item&ys&Eq&Bind&_).
assert(InR:List.In item(old++fresh))by(apply in_or_app;left;rewrite Eq;apply in_elt).
assert(Er:r=item)by(apply(Yba s hp hp r item(YaQ s hp r Ready)(proj1(proj1 G item InR)));pose proof(proj2 Bind)as Fd;change(Yl s bs(record_offset br)=Word(Yo item))in Fd;congruence).
subst item.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Names:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts"))by(exact(Yao _ _(proj1 accounts_key_preserved)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run)).
pose proof(Away hp item0 r H Named Ready60 Ready Id)as Separated.
assert(NamedT:FLOOKUP(globals t)(Yag true)=Some(ValWord(Yo item0))).
{ rewrite(Yao _ _(proj1 storage_index_global_closed)(Yh guestFn_htab_set,s)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Run);exact Named. }
assert(Ret:YaB t top item0).
{ destruct Ready60 as(Base&Wi&Wide&Live);split;[exact Base|split;[exact Wi|split;[exact Wide|]]].
apply(Ygu s t hp top _ _ _(table_lanes item0)_ Live(proj1 Grow)Wi eq_refl Dom Byte).
intros b len a Seg C;destruct(Yh1 _ _ _ _ _ _ Live Base Wide b len Seg)as(L&Size0&End).
apply(Ylk s t hp r key value rv(YaQ s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
exact(proj1(YfV(YV item0)r)(Yezf r item0 Separated)b len Seg). }
split.
{ intros ->.
pose proof Runtime as(h0&os0&fs0&ws0&Ptr&_&_&Low&High&FM&MF&FH&_).
assert(h0=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h0.
refine(YiRD s t bs tx hp top r q(YaQ s hp r Ready)_(YaQ t top q New)_ ltac:(lia) (eq_trans IdT(eq_sym Id))Origin).
- rewrite Id;exact D.
- rewrite IdT;change(Yl s bs 72=Word dst)in D;rewrite<-D;unfold Yl.
apply(W bs 80);[left;left;left;left;auto|unfold YD;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
split;[|split;[exact(Yezb s t hp top item0 H Named Ready60 NamedT Ret)|split;[exact(YiRL t dir buf tx reserve top item0 NamedT Ret(Span hp item0 H Named Ready60))|split]]].
- refine(Yeze t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Y top parts records zones item0 Next _ NamedT Width60(conj Ret Guard)).
refine(YqC s t hp top dir parts parts records zones Dir M Dom Byte Hit(proj1 Grow)(or_introl eq_refl)Names _).
intros b len Piece a C;assert(Phys:Y6G s hp dir registry R ks ns ord half parts records zones b len)by(now right).
destruct(YeyU X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(L&Size0&End).
apply(Ylk s t hp r key value rv(YaQ s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
apply(proj1(YfV(fun c k=>c=b/\k=len)r));[|auto].
intros c k p size(-> & ->)Seg;exact(YWw X origin s hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir(Cov hp r H Ready Id p size Seg)(Sep r InR p size Seg)b len Phys).
- intros h ix' r' P0 N0 ReadyI ReadyR Address.
assert(ix'=item0)by(apply(Yba t h top ix' item0(YaQ t h ix' ReadyI)(YaQ t top item0 Ret));rewrite NamedT in N0;now injection N0).
assert(r'=q)by(apply(Yba t h top r' q(YaQ t h r' ReadyR)(YaQ t top q New));congruence).
subst ix' r';exact(Yezg s t hp top r item0 q Ready60 New(eq_trans IdT(eq_sym Id))Origin Separated).
- unfold load_table;rewrite(W tx 72);[reflexivity|left;left;right;auto|].
destruct Runtime as(h&os&fs&ws&_&_&_&_&TF&_);unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
Qed.
Theorem YiRT(reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv(X:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) -> (forall h r,Yn s h ->YaB s h r ->Yl s bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len) ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->Ywo s dir buf tx reserve ->Yezh s(load_table(memory s)bs 72) ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->mark_step s t bs tx/\ YrP s t/\Ywo t dir buf tx reserve/\Yezh t(load_table(memory t)bs 72) /\load_table(memory t)tx 40=load_table(memory s)tx 40/\exists Y,(forall b len,X b len ->Y b len) /\Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y t dir packet) /\ forall h r,Yn t h ->YaB t h r ->Yl t bs 72=Word(Yo r) ->forall b len,YV r b len ->Y b len.
Proof.
intros owns M Init Cover Addr Aw Indexed Span Away Run.
pose proof(proj1 Init)as(h&os&fs&ws&_&_&_&BL&TL&_&_&_&Bs&_&Block&_).
assert(Member:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ YaL Block Member)as(xs&q&ys&Eq& (Slot&_) ).
destruct(Yp7 s t bs(Yo q)rv(proj1 M)Bs Slot Run)as(en&fin&ret&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
pose proof(YHb s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Ie.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(D:Yl en bs(record_offset YaL)=Word(Yo q))by(change(Yl(Yj en)bs 72=Word(Yo q));rewrite Entry;exact(proj2 Slot)).
assert(S:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(I:YiB en aw addr)by(change(YiB(Yj en)aw addr);rewrite Entry;exact Indexed).
set(spec:=Build_record_table 16 20 24 32).
assert(InSpec:List.In spec tx_rows)by(right;left;reflexivity).
assert(Cov:forall h r,Yn en h ->YaB en h r ->Yo r=Yo q ->forall b len,YV r b len ->X b len).
{ intros hp r P Rt E;apply(Cover hp r);[change(Yn(Yj en)hp)in P;now rewrite Entry in P|change(YaB(Yj en)hp r)in Rt;now rewrite Entry in Rt|rewrite E;exact(proj2 Slot)]. }
assert(Ls:load_table(memory s)bs 72=Yo q)by(change(theWord(Yl s bs(record_offset YaL))=Yo q);rewrite(proj2 Slot);reflexivity).
rewrite Ls in Away.
destruct(YiRS reserve en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaL spec _ aw addr(n2w 1)ret X Me Ie Cov Member InSpec eq_refl D S I T K V(scan_window_frame s en dir buf tx reserve Entry Span)(Yezk s en _ Entry Away)Body)as(MarkStep&FinalIx&Origin&SpanF&ApartF&ReadF).
pose proof(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ie)as Plain.
destruct(YezF en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaL spec _ aw addr(n2w 1)ret X packet Me Plain Cov Member InSpec eq_refl D S I T K V Body)as(Final&W&top&row&Hp&R&Id&All).
set(Y:=Ygb en fin X)in*.
assert(Cell:Yl fin bs 72=Yl en bs 72).
{ unfold Yl;apply(W bs 80);[left;left;left;left;auto|unfold YD;rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(BindT:load_table(memory t)bs 72=Yo q).
{ change(load_table(memory(Yj t))bs 72=Yo q);rewrite Exit;unfold load_table;change(theWord(Yl fin bs 72)=Yo q);rewrite Cell;change(theWord(Yl en bs(record_offset YaL))=Yo q);rewrite D;reflexivity. }
split;[exact(YEy s en t bs tx(YJg s en bs tx Entry)(YEy en fin t bs tx(MarkStep eq_refl)(YJg fin t bs tx Exit)))|].
split;[exact(YFU s en t(YCR s en Entry)(YFU en fin t Origin(YCR fin t Exit)))|].
split;[exact(scan_window_frame fin t dir buf tx reserve Exit SpanF)|split;[rewrite BindT;exact(Yezk fin t _ Exit ApartF)|split]].
- change(load_table(memory(Yj t))tx 40=load_table(memory(Yj s))tx 40);rewrite Exit,<-Entry;exact ReadF.
- exists Y;split;[intros b len H;now left|split;[exact(YHb fin t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit FinalIx)|]].
intros hp r P Rt Fd;assert(Rf:YaB fin hp r)by(change(YaB(Yj t)hp r)in Rt;rewrite Exit in Rt;exact Rt).
assert(Bind:Yl fin bs 72=Word(Yo r))by(change(Yl(Yj t)bs 72=Word(Yo r))in Fd;rewrite Exit in Fd;exact Fd).
assert(E:r=row)by(apply(Yba fin hp top r row(YaQ fin hp r Rf)(YaQ fin top row R));change(Yl en bs 72=Word(Yo q))in D;congruence).
subst r;exact All.
Qed.
Theorem YiRU(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out block_lookup_tail s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->X(n2w 88)prefix ->lo<=88+prefix -> (forall h r,Yn s h ->YaB s h r ->Yl s bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->Ywo s dir buf tx reserve ->Yru s bs ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step s t bs tx/\ YrP s t/\Ywo t dir buf tx reserve/\ Yru t bs/\ load_table(memory t)tx 40=load_table(memory s)tx 40/\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yj7 s bs tx msg owns X ->Yj7 t bs tx msg owns Y) /\YOA s t/\YezO t bs Y/\Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Xprefix Wide Cover Init Arg Slot Row Span InitialSep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(YqK block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- split;[exact(YJg s t bs tx Eq)|]. split;[exact(YCR s t Eq)|]. split;[exact(scan_window_frame s t dir buf tx reserve Eq Span)|split;[exact(YJu s t bs Eq InitialSep)|split;[exact(f_equal(fun z=>load_table(memory z)tx 40)Eq)|]]].
exists X;split;[auto|];split;[exact(YUu s t bs tx msg owns X Eq)|];split;[exact(YAG s t Eq)|split;[exact(YezP s t bs X Eq Cover)|]];exact(YHb s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Eq Init).
- assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(YHb s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Entry Init)as Te.
assert(SlotE:Yl en tx 16=Word aw)by(change(Yl(Yj en)tx 16=Word aw);now rewrite Entry).
assert(RowE:YiB en aw addr)by(change(YiB(Yj en)aw addr);rewrite Entry;exact Row).
assert(Cov:forall h r,Yn en h ->YaB en h r ->Yl en bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Cover hp r);[change(Yn(Yj en)hp)in Hp;now rewrite Entry in Hp|change(YaB(Yj en)hp r)in R;now rewrite Entry in R|change(Yl(Yj en)bs 72=Word(Yo r))in S;now rewrite Entry in S]. }
destruct(YiRT reserve en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv X Me Te Cov In SlotE RowE(scan_window_frame s en dir buf tx reserve Entry Span)(proj2(YJu s en bs Entry InitialSep))Exec)as(MarkStep&OriginM&SpanM&ApartM&WM&Y&Ext&Reg&Block).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as To.
assert(Nb:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out before _ D Root To),<-(YiY input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,RunW in Time;cbn[snd]in Time.
pose proof(YdV fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Tf.
pose proof(YrY fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next Tf)as Tb.
pose proof(YezG en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me(YdV en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te)In Exec)as Am.
pose proof(YezI input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia))as Aw.
pose proof(YezJ input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P Tb RunW ltac:(lia))as Bw.
destruct(YiRR reserve input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret Y prefix D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(Ext _ _ Xprefix)Wide(YHb fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Next Reg)(scan_window_frame fin before dir buf tx reserve Next SpanM)RunW ltac:(lia))as(Done&OriginW&SpanW&WW).
assert(SepF:Yru fin bs)by(exact(conj(YTP en fin Am OriginM(proj1(YJu s en bs Entry InitialSep)))ApartM)).
assert(SepW:Yru last bs).
{ apply(Yezw before last bs OriginW);[|exact(Y67 last bs tx msg fence first owns(proj1 Done))|exact(YJu fin before bs Next SepF)].
intros h r P0 R0[B0|N0]W Older.
- destruct(Bw h r P0 R0 B0)as(h0&Ptr&R&B1);exact(Older h0 r Ptr R(or_introl B1)).
- destruct(Aw h r P0 R0 N0)as(h0&Ptr&R&N1);exact(Older h0 r Ptr R(or_intror N1)). }
split.
{ exact(YEy s en t bs tx(YJg s en bs tx Entry) (YEy en fin t bs tx MarkStep(YEy fin before t bs tx(YJg fin before bs tx Next) (YEy before last t bs tx(YiRN before last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YdV last _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Done)Bw) (YJg last t bs tx Exit))))). }
split;[exact(YFU s en _(YCR s en Entry) (YFU en fin _ OriginM(YFU fin before _(YCR fin before Next) (YFU before last _ OriginW(YCR last t Exit)))))|].
split;[exact(scan_window_frame last t dir buf tx reserve Exit SpanW)|split;[exact(YJu last t bs Exit SepW)|split]].
{ change(load_table(memory(Yj t))tx 40=load_table(memory(Yj s))tx 40);rewrite Exit,<-Entry;change(load_table(memory last)tx 40=load_table(memory en)tx 40);rewrite WW,<-WM;exact(f_equal(fun z=>load_table(memory z)tx 40)Next). }
exists Y;split;[exact Ext|]. split.
{ intros Cs;pose proof(Yez5 en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y Me(proj1 Te)(YdV fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)(YUu s en bs tx msg owns X Entry Cs)Ext Block Exec)as Cf.
apply(YUu last t bs tx msg owns Y Exit).
exact(YezM input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(YrY fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(YdV fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)Y(YUu fin before bs tx msg owns Y Next Cf)). }
split.
{ refine(Yyw s en t(YAG s en Entry)(Yyw en fin t _(Yyw fin before t(YAG fin before Next)(Yyw before last t _(YAG last t Exit))))).
- exact(YezG en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr rv Me(YdV en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Te)In Exec).
- exact(YezI input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(YrY fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(YdV fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)). }
split.
{ apply(YezP last t bs Y Exit);intros hp r H R S.
destruct(YezJ input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(YrY fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Next(YdV fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))RunW ltac:(lia)hp r H R S)as(h0&P0&R0&S0).
exact(YezP fin before bs Y Next Block h0 r P0 R0 S0). }
exact(YHb last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Exit Done).
Qed.
Theorem YiRV(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yq7 false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix -> (forall h r,Yn s h ->YaB s h r ->Yl s bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len) -> (forall h r,Yn s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo r)) ->forall b len,YV r b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->YbA s msg ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ywo s dir buf tx reserve ->Yru s bs ->evaluate(Yq7 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step s t bs tx/\ YrP s t/\Ywo t dir buf tx reserve/\Yru t bs/\load_table(memory t)tx 40=load_table(memory s)tx 40/\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yj7 s bs tx msg owns X ->Yj7 t bs tx msg owns Y) /\YBC t bs Y/\Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y t dir packet).
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
destruct(Ye5b false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yl g tx 16=Word aw)by(change(Yl(Yj g)tx 16=Word aw);now rewrite En).
assert(Rg:YiB g aw addr)by(change(YiB(Yj g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj g))YaF=Some(ValWord nib));now rewrite En).
assert(SgT:=YHb s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,Yn g h ->YaB g h r ->Yl g bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yn(Yj g)hp)in Hp;now rewrite En in Hp|change(YaB(Yj g)hp r)in R;now rewrite En in R|change(Yl(Yj g)bs 72=Word(Yo r))in S;now rewrite En in S]. }
destruct(YiRU reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(scan_window_frame s g dir buf tx reserve En Span)(YJu s g bs En InitialSep)Read ltac:(lia))as(MarkStep&OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).
assert(IndexA:forall h r,Yn a h ->FLOOKUP(globals a)(Yag false)=Some(ValWord(Yo r)) ->YaB a h r ->forall b len,YV r b len ->Y b len).
{ intros h r P0 N0 R0 q len Piece;destruct(Yyw s g a(YAG s g En)(Yyw g m a Origin(YAG m a After))h r P0 R0 N0)as(h0&H0&Ready0&Name0).
apply Ext;exact(Index h0 r H0 Ready0 Name0 q len Piece). }
assert(B:sourceBase<=w2n bs)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
pose proof(Yfpj input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P(YdV g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ SgT) (YmU s g msg En Stable)Low Hi Ga Sg Rg Read ltac:(lia))as Sep.
pose proof(YHb m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y After Reg)as RegA.
pose proof(YJu m a bs After SepM)as SepA.
destruct(YiRQ reserve start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA RegA(YmU m a msg After Sep)(scan_window_frame m a dir buf tx reserve After SpanM)(proj1 SepA)Alloc)as(DoneI&OriginS&SpanZ&PairZ&WZ).
destruct(Yfpm start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y packet M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) (YmU m a msg After Sep)Alloc)as(Done&top&ix&Ptr&IxR&NewCover&IxName).
assert(SepZ:Yru z bs).
{ split;[exact PairZ|];intros h st r P0 N0 Rs Rr Eq.
destruct(Y67 z bs tx msg fence first owns(proj1 DoneI))as(tab&Cell).
change(Yo r=theWord(Yl z bs 72))in Eq;rewrite Cell in Eq;cbn in Eq.
destruct(Yfpl start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA)Alloc h r P0 Rr ltac:(rewrite Eq;exact Cell))as(h0&H0&Ready0&B0).
destruct(OriginS h st P0 N0 Rs)as(h1&H1&St&SR).
unfold Yn in H0,H1;rewrite H0 in H1;injection H1 as<-.
apply(proj2 SepA h0 st r H0 St SR Ready0);change(Yo r=theWord(Yl a bs 72));now rewrite B0. }
split.
{ exact(YEy s g t bs tx(YJg s g bs tx En) (YEy g m t bs tx MarkStep(YEy m a t bs tx(YJg m a bs tx After) (YEy a z t bs tx(YiRN a z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(YdV z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ DoneI) (Yfpl start a z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns ret M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA)Alloc)) (YJg z t bs tx Exit))))). }
split;[exact(YFU s g _(YCR s g En) (YFU g m _ OriginM(YFU m a _(YCR m a After) (YFU a z _ OriginS(YCR z t Exit)))))|].
split;[exact(scan_window_frame z t dir buf tx reserve Exit SpanZ)|split;[exact(YJu z t bs Exit SepZ)|split]].
{ change(load_table(memory(Yj t))tx 40=load_table(memory(Yj s))tx 40);rewrite Exit,<-En;change(load_table(memory z)tx 40=load_table(memory g)tx 40);rewrite WZ,<-WM;exact(f_equal(fun z=>load_table(memory z)tx 40)After). }
exists(Ygb a z Y);split;[intros b len H;left;now apply Ext|]. split.
{ intros Cs;pose proof(YUu m a bs tx msg owns Y After(Track(YUu s g bs tx msg owns X En Cs)))as Ca.
pose proof(Yfpn start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(YrY m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After(YdV m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)) (YmU m a msg After Sep)Alloc Y Ca)as Cz.
apply(YUu z t bs tx msg owns _ Exit).
exact(Yez4 z bs tx msg owns Y(Ygb a z Y)(fun b len Own=>or_introl Own)Cz). }
split;[|exact(YHb z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit DoneI)].
apply(Yeyy z t bs _ Exit);intros hp r H R[Field|Name]b0 len Piece.
- destruct(Yfpl start a z bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns ret M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(YrY m a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ After(YdV m _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))Alloc hp r H R Field)as(h0&P0&R0&Field0).
left;exact(YezP m a bs Y After BlockM h0 r P0 R0 Field0 b0 len Piece).
- assert(E:r=ix)by(apply(Yba z hp top r ix(YaQ z hp r R)(YaQ z top ix IxR));rewrite IxName in Name;now injection Name).
subst r;exact(NewCover b0 len Piece).
Qed.
Theorem YiRW(reserve:word 64->N->Prop)input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u Y=>Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y u dir packet) /\ Ywo u dir buf tx reserve/\Yru u bs/\load_table(memory u)tx 40=load_table(memory en)tx 40/\YrP en u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->reached YbX x(Yh guestFn_idx_start_account)en ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YBC en bs X ->Reg en X ->aligned 3 buf ->YbA en msg ->evaluate((Yh guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t ->mark_step en t bs tx/\ exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yj7 en bs tx msg owns X ->Yj7 t bs tx msg owns Y) /\YBC t bs Y/\Reg t Y.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>mark_step en a bs tx/\Reg a X/\(Yj7 en bs tx msg owns X ->Yj7 a bs tx msg owns X) /\YBC a bs X/\YbA a msg).
set(Post:=fun a=>mark_step en a bs tx/\exists Y:word 64->N->Prop,(forall b len,X b len ->Y b len) /\(Yj7 en bs tx msg owns X ->Yj7 a bs tx msg owns Y) /\YBC a bs Y/\Reg a Y).
assert(RegFrame:forall u v Y,Yj v=Yj u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T&Span&S&W&OrU);split;[exact(YHb u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(scan_window_frame u v dir buf tx reserve E Span)(conj(YJu u v bs E S)(conj(eq_trans(f_equal(fun z=>load_table(memory z)tx 40)E)W)(YFU en u v OrU(YCR u v E))))). }
assert(Fr:forall a b,Yj b=Yj a ->Pre a ->Pre b).
{ intros a b E(Hist&T&Cx&Mk&A);split;[exact(YEy en a b bs tx Hist(YJg a b bs tx E))|]. refine(conj(RegFrame a b X E T)(conj(fun Ce=>YUu a b bs tx msg owns X E(Cx Ce))(conj(Yeyy a b bs X E Mk)(YmU a b msg E A)))). }
assert(After:forall a b,Yj b=Yj a ->Post a ->Post b).
{ intros a b E(Hist&Y&Ext&Cx&C&T);split;[exact(YEy en a b bs tx Hist(YJg a b bs tx E))|]. exists Y;exact(conj Ext(conj(fun Ce=>YUu a b bs tx msg owns Y E(Cx Ce))(conj(Yeyy a b bs Y E C)(RegFrame a b Y E T)))). }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
apply(After(Yj t)t(eq_sym(Id t))).
refine(YhTG false en buf Pre Post _ Me _ _ t ret KB(Fr en _(Id en)(conj(YJg en en bs tx eq_refl)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable)))))Run).
- intros a(Hist&T&Trk&I0&_);split;[exact Hist|]. exists X;exact(conj(fun b len O=>O)(conj Trk(conj I0 T))).
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YKo a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Fr b _(Id b));destruct(Fr(Yj a)a(eq_sym(Id a))Ta)as(Hist& (Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(YiRP reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib&Origin&SpanB&WB).
pose proof(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YhTH a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:Yru b bs).
{ apply(Yezw a b bs Origin);[|exact(Y67 b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YFU en a b OrA Origin)))))).
split;[exact(YEy en a b bs tx Hist(YiRO a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev))|].
refine(conj Rb(conj _(conj Cb(Yeyx a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(YezN a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(Yh0F start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib))by(rewrite(YiY input ctxt s0 k out a _ D Root OA),<-(YiY input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached(Yh guestFn_idx_start_account)en(Yq7 false)a)in Reach;pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(After b _(Id b));destruct(Fr(Yj a)a(eq_sym(Id a))Ta)as(Hist& (Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(YiRV reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root OA Na L F I U P Xb Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N))Ra Sa Arg Slot Row Key Low Hi Align SpanA SepA Ev ltac:(lia))as(MarkStep&Origin&SpanB&SepB&WB&Y&Ext&Step&Covered&Done).
split;[exact(YEy en a b bs tx Hist MarkStep)|]. exists Y;exact(conj Ext(conj(fun Ce=>Step(Trk Ce))(conj Covered(conj Done(conj SpanB(conj SepB(conj(eq_trans WB WA)(YFU en a b OrA Origin)))))))).
Qed.
End QcTj.
Module QGf.
Import Qc4V.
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
Import Qc4c QVC Qb6p Qaza Qc4q Qb85 Qb87 QaD Qh0 Qb9 Qb5 Qev Qas Qki QeN Qr5 QZ QT Qag Qc4Z Qb7s Qc4b QU Qb3 Qan Qaa Qah Qht QzC Qb6r QCP Qb8b Qb8Q Qav8 Qc4X Qc4k Qc4Y Qc4W QdG QQ Qba Qc1 Qac Qai Qek Qb8a Qb7w Qaf QJ QaU Qc4d Qab QQS QcTg QcTj Qbv Qaww Q5t QB5 QfO Qlq QY QaJ QaR QN QOH Qb6q Q7I Qb6o Qau Qat SiteTracker QG Qaz QvS QBD QaT QfA Qcv QbU Qae Qazc QOQ QFn QatG.
Import Qef QmZ.
Open Scope N_scope.
  Definition YoQ(reserve:word 64->N->Prop) {F}(u:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:=Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X u dir packet) /\ Ywo u dir buf tx reserve/\Yru u bs/\w2n tx<=w2n(load_table(memory u)tx 40) /\named_storage_index_covered u X.
Lemma YIY(reserve:word 64->N->Prop) {F}(u v:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X:Yj v=Yj u ->YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YoQ reserve v bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros E(Reg&Span&S&Ptr&Cov);split;[exact(YHb u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Reg)|split;[exact(scan_window_frame u v dir buf tx reserve E Span)|split;[exact(YJu u v bs E S)|]]].
split;[change(w2n tx<=w2n(load_table(memory(Yj v))tx 40));now rewrite E|exact(Yf00 u v X X(YCR u v E)(fun _ _ H=>H)Cov)].
Qed.
Theorem YiRX(reserve:word 64->N->Prop) {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv X:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X u dir packet) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->YnD x u tx ->Ywo u dir buf tx reserve ->YrP u z/\ Ywo z dir buf tx reserve/\load_table(memory z)tx 40=load_table(memory u)tx 40.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span.
pose proof(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Plain.
pose proof(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Plain)as Tables.
destruct Input as(Runtime&Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)).
{ intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeZH x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
assert(Body:List.In cmd YZB)by(change(List.In cmd(map snd Yqi));apply in_map_iff;exists(f,cmd);auto).
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Here)))as Code.
assert(Ks:forall flag,keeps_key(Yag flag)YeCq cmd=true).
{ intros[];destruct Target as[Eq|[Eq|[Eq|[Eq|[]]]]];inversion Eq;reflexivity. }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat&Storage&ix&Named&Width60&Ready60&Guard) &IX).
destruct Runtime as(h&os&fs&ws&Ptr&A&Max&BT&TF&FM&MF&FP&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(YeZU u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(YezY start en b u z hp dir parts records zones f vs cmd ls rt rv ix M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)Operand(conj Ready60 Guard))as(top&more&rs&zs&Grow&Step&End&Live&GuardT).
split;[exact(Yezb u z hp top ix H Named Ready60 ltac:(rewrite(Yao _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named)Live)|].
split.
- apply(YiRL z dir buf tx reserve top ix);[rewrite(Yao _ _ vector_storage_index_closed(cmd,u)Code(Ks true)_ _ Run);exact Named|exact Live|exact(Span hp ix H Named Ready60)].
- destruct(YeZL start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir A ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(_top&_parts&_rs&_zs&_&_&_&Keep).
unfold load_table;rewrite(Keep tx 72 _(proj1(proj2 Regions)));[reflexivity|unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia].
Qed.
Theorem YiRY(reserve:word 64->N->Prop) {F}(start en b x z:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 F->Prop):let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in let Inv2:=fun u=>Inv u/\Carry u in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->reached YaY en Ybb b ->reached Ybb b YbX x -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) ->sourceBase<=w2n msg ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->YbA x msg -> (forall u v,Yj v=Yj u ->Carry u ->Carry v) -> (forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) ->Carry x ->YlE YbX x Inv2(Ysy YexG) ->evaluate(YbX,x)=(None,z) ->Inv2 z.
Proof.
intros Reg Tables Inv Inv2 M Base Root Build Scan Range Low Rx Capture Init Stable CF CV Cx Rest Run.
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan)))as C.
assert(Frame:forall u v,Yj v=Yj u ->Inv u ->Inv v).
{ intros u v E(((X&Inc&T) &Su) & (Slot&Fields) &Early);split;[split;[exists X;split;[exact Inc|];destruct T as[T Mk];split;[exact(YIY reserve u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E T)|exact(Yvh u v bs tx buf arr msg owns X E Mk)]|exact(YmU u v msg E Su)]|].
split;[split|];[change(Yl(Yj v)tx 16=Yl x tx 16);now rewrite E|intros aw H off I;change(Yl(Yj v)aw off=Yl x aw off);rewrite E;exact(Fields aw H off I)|].
intros a W;change(memory(Yj v)a=memory x a);rewrite E;exact(Early a W). }
assert(Frame2:forall u v,Yj v=Yj u ->Inv2 u ->Inv2 v)by(intros u v E[I0 C0];exact(conj(Frame u v E I0)(CF u v E C0))).
assert(Fns:YlE YbX x Inv2 Qb6p.account_scan_writer).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
unfold Qb6p.account_scan_writer in Allowed;apply Bool.orb_true_iff in Allowed as[Other|Vec];[exact(Rest _ _ _ _ _ _ _ Here Call Other Entry _ _ Exec Pre)|].
destruct Pre as[Pre CPre].
pose proof(YeF YbX x site caller f args body ls rt(Y8 _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Ydb _ _ _ _ C Here)in Look.
unfold Ysy in Vec;apply existsb_exists in Vec as(name&Ns&Eq);apply bool_decide_spec in Eq;subst name.
assert(Target:List.In(f,body)Yqi).
{ change(List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))in Ns;destruct Ns as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Look(Yh guestFn_add_balance_change)|lookup_merge_table_body Look(Yh guestFn_add_nonce_change)|lookup_merge_table_body Look(Yh guestFn_add_code_change)|lookup_merge_table_body Look(Yh guestFn_bal_remove_change)];cbn[Yqi List.In];auto. }
set(u:=set_locals ls(dec_clock caller))in*.
destruct(Frame(Yj caller)u eq_refl Pre)as((Avail&Su) &Ret&Early).
destruct Avail as(X&Inc&Facts).
destruct(proj1 Facts)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as T.
destruct(YZg u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)as(Group&Cat).
pose proof(Yezy start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret)as Next.
destruct(YiRX reserve start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low Strong Rx Capture Ret Span)as(Origin&SpanT&Word).
pose proof(Yez1 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret)as Adv.
assert(SepT:Yru last bs).
{ apply(Yezw u last bs Origin);[|exact(Y67 last bs tx msg fence first owns(proj1 Next))|exact Apart].
intros h r P R S W CW;exact(Adv W CW h r P R S). }
assert(FloorT:w2n tx<=w2n(load_table(memory last)tx 40))by(now rewrite Word).
assert(Good:Reg last X)by(exact(conj Next(conj SpanT(conj SepT(conj FloorT(Yf00 u last X X Origin(fun _ _ O=>O)CovIx)))))).
destruct(YexF start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Group Cat Rx Capture Ret)as(Keep&Slot&Fields).
enough(Old:Inv last).
{ split;[exact(Frame last(Yj last)eq_refl Old)|exact(CF last(Yj last)eq_refl(CV u last f vs body ls rt rv Target Look At Exec(Frame(Yj caller)u eq_refl Pre)Old(CF(Yj caller)u eq_refl CPre)))]. }
split;[split;[exists X;split;[exact Inc|];split;[exact Good|destruct(proj2 Facts)as(Mk&Buf&Prefix&Index&LC);split;[exact(Yeyo start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv X M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret Mk)|exact(conj Buf(conj Prefix(conj(Yez1 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X Index)(Yez6 start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec Low T Rx Capture Ret X LC))))]]|exact(YexH start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs body ls rt rv M Base Root Target Look Build Scan At Exec T Su Rx Capture Ret)]|split;[split|]].
- exact(eq_trans Slot(proj1 Ret)).
- intros aw H off I;rewrite(Fields aw ltac:(now rewrite(proj1 Ret))off I);exact(proj2 Ret aw H off I).
- intros a W;destruct(Range a W)as(L&U);exact(eq_trans(Keep a L U)(Early a W)). }
assert(Calls:YlE YbX x Inv2(fun f=>Ysy Qaww.scan_readers f||Qb6p.account_scan_writer f)).
{ intros site caller f args body ls rt Here Call Allowed Entry last rv Exec Pre.
apply Bool.orb_true_iff in Allowed as[Reader|Writer];[|exact(Fns _ _ _ _ _ _ _ Here Call Writer Entry _ _ Exec Pre)].
eapply(YeGc YbX x Inv2[]C);[intros site0 caller0 f0 args0 body0 ls0 rt0 R0 C0 Bad;discriminate Bad|exact Here|exact Call|apply Bool.orb_true_iff;now left|exact Entry|exact Exec|exact Pre]. }
apply(Frame2(Yj z)z eq_refl).
apply(Y2S YbX x Inv2 C(fun _=>false)_ Calls ltac:(intros p Bad;discriminate Bad)_ checked_account_scan_writers _ _ _(lr0 _ _)Run Logic.I).
apply(Frame2 x(Yj x)eq_refl);split;[split;[exact(conj Init Stable)|split;[split;intros;reflexivity|intros;reflexivity]]|exact Cx].
Qed.
Theorem YiRZ(reserve:word 64->N->Prop)input ctxt s0 k out en b x z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop)(Carry:state 64 HostMemory.HostMemory->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in let Inv2:=fun u=>Inv u/\Carry u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->reached Ybb b YbX x ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->sourceBase<=w2n msg ->(forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Tables x ->FLOOKUP(globals x)Ybm=Some(ValWord buf) ->FLOOKUP(globals x)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA x msg -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z -> (forall u v,Yj v=Yj u ->Carry u ->Carry v) -> (forall u z f(vs:list(panSem.v 64))cmd ls rt rv,List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->Inv u ->Inv z ->Carry u ->Carry z) -> (forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_idx_start_account)u ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->Inv(Yj caller) ->Inv(Yj fin) ->Carry(Yj caller) ->Carry(Yj fin)) -> (forall caller ls fin rv,let u:=set_locals ls(dec_clock caller)in reached YbX x(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->Inv(Yj caller) ->Inv(Yj fin) ->Carry(Yj caller) ->Carry(Yj fin)) ->Carry x ->evaluate(YbX,x)=(None,z) ->Inv2 z.
Proof.
intros owns Reg Tables Inv Inv2 D start Base Root Sys Build Scan KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Capture Init Key Nib lo L F I Before Hi Align Stable Words U P Cut CF CV CIdx CCode Cx Run.
destruct Init as(X0&Inc0&Initial&Mark0);pose proof(YdV x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Initial))as Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Scan))as ToScan.
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YN _ _(proj1 M)_ _ Sx)as C.
refine(YiRY reserve start en b x z bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns wanted seed Carry M Base(reached_trans _ _ _ _ _ _ Root Sys)Build Scan Range Msg(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Capture(ex_intro _ X0(conj Inc0(conj Initial Mark0)))Stable CF CV Cx _ Run).
intros site caller f args cmd ls rt Here Call Allowed Entry fin rv Ev[Pre CPre].
change(bool_decide(f=strlit "idx_start_account") ||Ysy[strlit "get_code"]f=true)in Allowed.
apply Bool.orb_true_iff in Allowed as[Idx|Code].
- apply bool_decide_spec in Idx;subst f.
pose proof(YeF YbX x site caller _ args cmd ls rt(Y8 _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Ydb _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yh guestFn_idx_start_account).
set(u:=set_locals ls(dec_clock caller))in*.
pose proof(YhSz start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybm=Some(ValWord buf))by(change(FLOOKUP(globals(Yj u))Ybm=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj u))YaF=Some(ValWord nib));now rewrite Fr).
pose proof(YaP _ _ _ _ At)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(YhSy input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv D Root ToScan At Ku Nu L F I Before Hi U P Capture(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init)) (YrY x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YmU x u msg Fr Stable)Ev ltac:(lia))as((Tf&Sf) &Obs).
destruct(YIY reserve x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X0 Fr Initial)as(Input&Span&Apart&ReadFloor&CovIx).
destruct(Yvh x u bs tx buf arr msg owns X0 Fr Mark0)as(MkX&Xb&Xp&IndexCov&LookupCov).
set(prefix:=w2n arr+128-88);assert(Wide:lo<=88+prefix)by(unfold prefix;lia).
destruct(YiRW reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X0 prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Xb Xp Wide IndexCov(conj Input(conj Span(conj Apart(conj eq_refl(YCR u u eq_refl)))))Align(YmU x u msg Fr Stable)Ev ltac:(lia))as(_&Y&Ext&LookupAfter&NewIndexes&Got&NewSpan&NewSep&Eq40&EndOrigin).
assert(FloorT:w2n tx<=w2n(load_table(memory fin)tx 40))by(now rewrite Eq40).
assert(PrevMk:Yeym u bs tx Y)by(destruct MkX as(Key0&Cover);split;[exact(Ext _ _ Key0)|intros h r H R S b0 len Piece;exact(Ext _ _(Cover h r H R S b0 len Piece))]).
destruct(YhTC input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(Build_record_table 40 52 56 8)ltac:(cbn;tauto)D Root ToScan At Ku Nu L F I Before Hi U P Capture(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init)) (YrY x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init)Align(YmU x u msg Fr Stable)Ev ltac:(lia))as(_&Peer).
pose proof(YhT5 u fin bs tx msg fence first owns Y(proj1(YrY x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fr Init))Peer PrevMk)as Mk.
enough(Old:Inv(Yj fin))by(exact(conj Old(CIdx caller ls fin rv At Ev ltac:(lia)Pre Old CPre))).
split;[split;[exists Y;split;[intros p k0 A0;exact(Ext p k0(Inc0 p k0 A0))|];split;[|exact(Yvh fin(Yj fin)bs tx buf arr msg owns Y eq_refl(conj Mk(conj(Ext _ _ Xb)(conj(Ext _ _ Xp)(conj NewIndexes(LookupAfter LookupCov))))))];exact(YIY reserve fin(Yj fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y eq_refl(conj Got(conj NewSpan(conj NewSep(conj FloorT(Yf00 u fin X0 Y EndOrigin Ext CovIx))))))|exact(YmU fin(Yj fin)msg eq_refl Sf)]|].
pose proof(YtY x u fin tx(Yew owns lo bs arr buf) (YDd x u tx _ Fr)Obs)as(Dsc&W).
split;[exact Dsc|intros a Own;exact(W a(Words a Own))].
- unfold Ysy in Code;apply existsb_exists in Code as(nm& [<-|[]] &E);apply bool_decide_spec in E;subst f.
pose proof(YeF YbX x site caller _ args cmd ls rt(Y8 _ _ _ _ Here)Call Entry)as At.
destruct Entry as(vs&Args&Look&_);rewrite(Ydb _ _ _ _ C Here)in Look.
lookup_merge_table_body Look(Yh guestFn_get_code).
set(u:=set_locals ls(dec_clock caller))in*.
pose proof(reached_trans _ _ _ _ _ _ ToScan At)as To.
pose proof Pre as PreKeep;destruct Pre as(((X&Inc&T&Mk) &Sc) & (Slot&Fields) &Early).
destruct(YIY reserve(Yj caller)u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X eq_refl T)as(Strong&Span&Apart&ReadFloor&CovIx).
pose proof(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Plain.
destruct(Yvh(Yj caller)u bs tx buf arr msg owns X eq_refl Mk)as(Cover&Xb&Xp&Cov&LC).
pose proof(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(Yo3 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
destruct(proj1 Tu)as(h&os&fs&ws&_&_&_&_&_&_&_&_&Block&_).
rewrite Block in B;injection B as<-.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct(Yeyp u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X packet Mu Sk Ord Low Cover Plain Ev)as(_&Mf).
destruct(YiRM reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Ygb u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>Yeya u fin hp top X H T))as(Done&Origin&NewSpan&Eq40).
assert(FloorT:w2n tx<=w2n(load_table(memory fin)tx 40))by(now rewrite Eq40).
assert(NewSep:Yru fin bs).
{ apply(Yezw u fin bs Origin);[|exact(Y67 fin bs tx msg fence first owns(proj1 Done))|exact Apart].
intros heap1 row1 Hp1 Ready1 Slot1 Zone CZ;exact(YhT4 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Zone Mu Sk Ord Low Tu Ev CZ heap1 row1 Hp1 Ready1 Slot1). }
pose proof(YhT4 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Mu Sk Ord Low Tu Ev Cov)as CI.
assert(CY:YBC fin bs(Ygb u fin X))by(intros hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece;left;exact(CI hp0 tbl Heap0 Ready0 Slot0 base0 size0 Piece)).
pose proof(YhT1 u fin bs pl rows n bo arr tx log buf packet stop msg fence first rv X(Ygb u fin X)Mu Sk Ord(proj1 Tu)LC(fun p len O=>or_introl O)Mf Ev)as FinalCov.
pose proof(YhT0 u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu(YmU(Yj caller)u msg eq_refl Sc)Ev)as Sf.
destruct(YhSw u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv Mu Sk Ord Low Tu Ev)as((Slot' &Fields') &W).
enough(Old:Inv(Yj fin))by(exact(conj Old(CCode caller ls fin rv At Ev PreKeep Old CPre))).
split;[split;[exists(Ygb u fin X);split;[intros p k0 A0;exact(or_introl(Inc p k0 A0))|];split;[exact(YIY reserve fin(Yj fin)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl(conj Done(conj NewSpan(conj NewSep(conj FloorT(Yf00 u fin X(Ygb u fin X)Origin(fun _ _ A=>or_introl A)CovIx))))))|exact(Yvh fin(Yj fin)bs tx buf arr msg owns _ eq_refl(conj Mf(conj(or_introl Xb)(conj(or_introl Xp)(conj CY FinalCov)))))]|exact(YmU fin(Yj fin)msg eq_refl Sf)]|].
split;[split|];[exact(eq_trans Slot' Slot)|intros aw H off J;exact(eq_trans(Fields' aw(eq_trans Slot H)off J)(Fields aw H off J))|].
intros a A;destruct(Words a A)as(_&_&_&_&base&len&Own&Word).
exact(eq_trans(W base len a Own Word(Selected a A))(Early a A)).
Qed.
End QGf.
Module QcTk.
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
Import QVC Qb8L Qbok Qc4m Qb86 QRV QaD Qc7 Qb9 Qbm Qb5 Q3o Qc4l Qfi Qev Qas QeN QZ QT QU Qrz Qaw Qb3 Qan Qaa Qah Qht Qb84 Qb6r QKz Qb8Q QZv QaL QQ QHT Qc1 QSq Qac Qai QbO Qb8a ProtectedGlobal Qkt Qaf QJ QaU Qab QcF QQS QcTj QcTi Qbv QB5 Qlq Qcw Qpl Qs2 QY QMF QaJ QN QOH Qau Qat QG QlC QBD Qae Qa9 QbE QcC Qaup QhW Qh9.
Open Scope N_scope.
  Theorem YiRa(reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix(K:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yq7 false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix -> (forall h r,Yn s h ->YaB s h r ->Yl s bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len) -> (forall h r,Yn s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo r)) ->forall b len,YV r b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->YbA s msg ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ywo s dir buf tx reserve ->Yru s bs ->(forall h b len,Yn s h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) -> (forall b len,K b len ->YU b len buf 64) -> (forall h r,Yn s h ->Ybl s h r ->Yl s bs 72=Word(Yo r) ->Yau K r) -> (forall h r,Yn s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo r)) ->Yau(YuR K buf)r) ->evaluate(Yq7 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycf K s t.
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep KBd KBf K72 KAI Run Cut.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ Full).
destruct(Ye5b false _ s s t addr buf ret C(reached_root _ _)Arg KB Run)as(g&m&a&z&v&G&En&Ga&Read&A&After&Key&Alloc&Exit&Cl&Time).
assert(Sg:Yl g tx 16=Word aw)by(change(Yl(Yj g)tx 16=Word aw);now rewrite En).
assert(Rg:YiB g aw addr)by(change(YiB(Yj g)aw addr);rewrite En;exact Row).
assert(Ng:FLOOKUP(globals g)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj g))YaF=Some(ValWord nib));now rewrite En).
assert(SgT:=YHb s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X En Init).
assert(BlockG:forall h r,Yn g h ->YaB g h r ->Yl g bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len).
{ intros hp r Hp R S;apply(Block hp r);[change(Yn(Yj g)hp)in Hp;now rewrite En in Hp|change(YaB(Yj g)hp r)in R;now rewrite En in R|change(Yl(Yj g)bs 72=Word(Yo r))in S;now rewrite En in S]. }
destruct(YiRU reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(scan_window_frame s g dir buf tx reserve En Span)(YJu s g bs En InitialSep)Read ltac:(lia))as(_&OriginM&SpanM&SepM&WM&Y&Ext&Track&Origin&BlockM&Reg).
pose proof(proj1 Init)as(hs&os&fs&ws&Hs&Als&Ms&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&Wl&Gr&ND&OB).
destruct(Ybv s bs _ _ YaL Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
pose proof(proj1(proj1 Gr q Iq))as Rq.
assert(G72:Yl s bs 72=Word(Yo q))by(exact(proj2 Slot72)).
pose proof(K72 hs q Hs Rq G72)as Kq.
assert(Lm:lower<=clock m)by lia.
assert(Hg:Yn g hs)by(change(Yn(Yj g)hs);rewrite En;exact Hs).
assert(Cg:code g=Yi)by(change(code(Yj g)=Yi);rewrite En;exact C).
destruct(Yie(YVm false)g m(w2n hs)v Cg eq_refl eq_refl eq_refl(ex_intro _ hs(conj Hg(conj(N.le_refl _)Ms)))Read)as(hm&Hm&HmB).
assert(KeepM:Ycf K s m).
{ destruct(YqK block_lookup_tail g g m addr v(reached_root _ _)Cg Ga Read)as[Fm|(en2&fin2&before&last2&rv2&Mk&Entry2&In2&Exec2&Next2&_&Visit2&RunW&Exit2)].
- intros b len c Kb Cc;change(memory(Yj m)c=memory s c);rewrite Fm;change(memory(Yj g)c=memory s c);rewrite En;reflexivity.
- assert(Ce2:code en2=Yi)by(change(code(Yj en2)=Yi);rewrite Entry2;exact Cg).
assert(Bs2:FLOOKUP(globals en2)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj en2))(strlit "bs")=Some(ValWord bs));rewrite Entry2;change(FLOOKUP(globals(Yj g))(strlit "bs")=Some(ValWord bs));rewrite En;exact Bsg).
assert(Sl2:Yan en2 bs 72(Yo q))by(change(Yan(Yj en2)bs 72(Yo q));rewrite Entry2;change(Yan(Yj g)bs 72(Yo q));rewrite En;exact Slot72).
destruct(Yp7 en2 fin2 bs(Yo q)rv2 Ce2 Bs2 Sl2 Exec2)as(en3&fin3&v3&key3&Entry3&Exit3&_&T3&K3&V3&Body3).
assert(R3:Ybl en3 hs q)by(exact(Yv5 en2 en3 hs q Entry3(Yv5 g en2 hs q Entry2(Yv5 s g hs q En Rq)))).
assert(H3:Yn en3 hs)by(change(Yn(Yj en3)hs);rewrite Entry3;change(Yn(Yj en2)hs);rewrite Entry2;exact Hg).
assert(M3:mapped en3)by(change(mapped(Yj en3));rewrite Entry3;change(mapped(Yj en2));rewrite Entry2;change(mapped(Yj g));rewrite En;exact(path_mapped _ _ _ _ M Full)).
assert(Keep3:forall b len c,K b len ->YD b len c ->memory fin3 c=memory en3 c).
{ intros b len c Kb Cc;destruct(KBd hs b len Hs Kb)as(B1&B2&B3&_).
exact(Ylk en3 fin3 hs q key3(n2w 1)v3 R3 H3 Ms M3 T3 K3 V3 Body3 b len c B1 B2 B3(proj1(YfV K q)Kq b len Kb)Cc). }
assert(He2:Yn en2 hs)by(change(Yn(Yj en2)hs);rewrite Entry2;exact Hg).
destruct(Yie(Yh guestFn_record_pre_state_read)en2 fin2(w2n hs)rv2 Ce2 eq_refl eq_refl eq_refl(ex_intro _ hs(conj He2(conj(N.le_refl _)Ms)))Exec2)as(hb&Hf2&HbB).
assert(Hb:Yn before hb)by(change(Yn(Yj before)hb);rewrite Next2;exact Hf2).
assert(Cb:code before=Yi)by(exact(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Full(reached_trans _ _ _ _ _ _ G Visit2)))).
assert(ToB:reached QG.entry_call start after_block_read before)by(exact(reached_trans _ _ _ _ _ _ Full(reached_trans _ _ _ _ _ _ G Visit2))).
assert(NibB:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out before _ D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ G Visit2))),<-(YiY input ctxt s0 k out s _ D Root At);exact Nib. }
pose proof(YaP _ _ _ _ Visit2)as TimeW;change(evaluate(YVm false,g))with(evaluate(block_lookup_tail,g))in Read;rewrite Read,RunW in TimeW;cbn[snd]in TimeW.
assert(KeepW:forall b len c,K b len ->YD b len c ->memory last2 c=memory before c).
{ intros b len c Kb(C1&C2);destruct(KBd hs b len Hs Kb)as(B1&B2&B3&B4).
assert(Lo1:w2n nib+64<=w2n c/\w2n YG<=w2n c)by(unfold lo in B4;lia).
apply(YkW before last2 c v Cb);[|exact RunW].
exact(initialized_witness_word input ctxt s0 k before last2 hb nib c lower v D ToB Hb(proj2 HbB)ltac:(lia)NibB(proj1 Lo1)(proj2 Lo1)U P RunW ltac:(lia)). }
intros b len c Kb Cc.
change(memory(Yj m)c=memory s c);rewrite Exit2;change(memory last2 c=memory s c);rewrite(KeepW b len c Kb Cc).
change(memory(Yj before)c=memory s c);rewrite Next2;change(memory(Yj fin2)c=memory s c);rewrite Exit3;change(memory fin3 c=memory s c);rewrite(Keep3 b len c Kb Cc).
change(memory(Yj en3)c=memory s c);rewrite Entry3;change(memory(Yj en2)c=memory s c);rewrite Entry2;change(memory(Yj g)c=memory s c);rewrite En;reflexivity. }
destruct Reg as(RtM&hp2&parts&records&zones&old&fresh&ai&Ptr&Dir&B&T&G2&Strong&Sep&NameAI&WidthAI&StartAI&ReadyAI&_).
assert(hp2=hm)by(unfold Yn in Ptr,Hm;rewrite Hm in Ptr;now injection Ptr);subst hp2.
pose proof RtM as(hm' &_&_&_&Hm' &AlM&_).
assert(hm'=hm)by(unfold Yn in Hm',Hm;rewrite Hm in Hm';now injection Hm');subst hm'.
assert(OriginB:YOA s m)by(exact(Yyw s g m(YAG s g En)Origin)).
destruct(OriginB hm ai Hm ReadyAI NameAI)as(h0&H0&R0&N0).
assert(h0=hs)by(unfold Yn in H0,Hs;rewrite Hs in H0;now injection H0);subst h0.
pose proof(KAI hs ai Hs R0 N0)as ApartAI.
assert(Ha:Yn a hm)by(change(Yn(Yj a)hm);rewrite After;exact Hm).
assert(RA:YaB a hm ai)by(change(YaB(Yj a)hm ai);rewrite After;exact ReadyAI).
assert(NA:FLOOKUP(globals a)(Yag false)=Some(ValWord(Yo ai)))by(change(FLOOKUP(globals(Yj a))(Yag false)=Some(ValWord(Yo ai)));rewrite After;exact NameAI).
assert(AlA:aligned 3 hm)by exact AlM.
assert(SB:sourceBase<=w2n hm)by(unfold lo in L;change(w2n YG)with 2701132496 in L;unfold sourceBase;lia).
assert(Bounds:forall b len,YuR K buf b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hm).
{ intros b len[Kb|(-> & ->)];[destruct(KBd hs b len Hs Kb)as(B1&B2&B3&_);lia|unfold lo in L;change(w2n YG)with 2701132496 in L;lia]. }
destruct(YeBx start a z hm ai buf ret K M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)Ha AlA SB(proj2 HmB)WidthAI RA ApartAI Bounds Align ltac:(pose proof(w2n_lt tx);lia)Key NA Alloc)as(top&arrays&_&_&_&_&_&_&KeepZ).
intros b len c Kb Cc.
change(memory(Yj t)c=memory s c);rewrite Exit;change(memory z c=memory s c).
rewrite(KeepZ b len c Kb Cc);[|pose proof(KBf b len Kb)as Sa;destruct Cc;unfold YU in Sa;lia].
change(memory(Yj a)c=memory s c);rewrite After;change(memory m c=memory s c);exact(KeepM b len c Kb Cc).
Qed.
Theorem YiRb(reserve:word 64->N->Prop)input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix(K:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u Y=>Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y u dir packet) /\ Ywo u dir buf tx reserve/\Yru u bs/\load_table(memory u)tx 40=load_table(memory en)tx 40/\YrP en u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->reached YbX x(Yh guestFn_idx_start_account)en ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YBC en bs X ->Reg en X ->aligned 3 buf ->YbA en msg ->(forall h b len,Yn en h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) -> (forall b len,K b len ->YU b len buf 64) -> (forall h r,Yn en h ->Ybl en h r ->Yl en bs 72=Word(Yo r) ->Yau K r) -> (forall h r,Yn en h ->YaB en h r ->FLOOKUP(globals en)(Yag false)=Some(ValWord(Yo r)) ->Yau(YuR K buf)r) ->evaluate((Yh guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycf K en t.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable KBd KBf K72 KAI Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>Reg a X/\(Yj7 en bs tx msg owns X ->Yj7 a bs tx msg owns X) /\YBC a bs X/\YbA a msg).
set(Same:=fun a:state 64 HostMemory.HostMemory=>(forall key,FLOOKUP(globals a)key=FLOOKUP(globals en)key) /\memaddrs a=memaddrs en/\be a=be en/\forall c,(w2n c+8<=w2n buf \/w2n buf+64<=w2n c) ->memory a c=memory en c).
assert(RegFrame:forall u v Y,Yj v=Yj u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T&Span&S&W&OrU);split;[exact(YHb u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(scan_window_frame u v dir buf tx reserve E Span)(conj(YJu u v bs E S)(conj(eq_trans(f_equal(fun z=>load_table(memory z)tx 40)E)W)(YFU en u v OrU(YCR u v E))))). }
assert(Fr:forall a b,Yj b=Yj a ->Pre a ->Pre b).
{ intros a b E(T&Cx&Mk&A);refine(conj(RegFrame a b X E T)(conj(fun Ce=>YUu a b bs tx msg owns X E(Cx Ce))(conj(Yeyy a b bs X E Mk)(YmU a b msg E A)))). }
assert(SameFr:forall a b,Yj b=Yj a ->Same a ->Same b).
{ intros a b E(G&Dm&Bm&Mm);split;[intro gk;change(FLOOKUP(globals(Yj b))gk=FLOOKUP(globals en)gk);rewrite E;exact(G gk)|split;[change(memaddrs(Yj b)=memaddrs en);rewrite E;exact Dm|split;[change(be(Yj b)=be en);rewrite E;exact Bm|intros c Cc;change(memory(Yj b)c=memory en c);rewrite E;exact(Mm c Cc)]]]. }
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
  pose proof Initial as(Ren&SpanEn&SepEn&_&_).
pose proof(proj1 Ren)as(hen&os&fs&ws&Hen&_&Mx&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&_&Gr&_).
destruct(Ybv en bs _ _ YaL Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(BufOwn:owns buf 64)by(left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
assert(QBuf:forall c w,YV q c w ->YU c w buf 64).
{ intros c w S;pose proof(proj2(proj1 Gr q Iq)buf 64 c w BufOwn S)as A;unfold YU in*;lia. }
destruct(proj2 Ren)as(hc&parts&records&zones&old&fresh&ai&Pc&Dir&B&T&G&Strong&Sep&NameAI&WidthAI&_&ReadyAI&_&BufAI&_).
assert(hc=hen)by(unfold Yn in Pc,Hen;rewrite Hen in Pc;now injection Pc);subst hc.
assert(Moved:forall a,Same a -> (forall h b len,Yn a h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b) /\ (forall h r,Yn a h ->Ybl a h r ->Yl a bs 72=Word(Yo r) ->Yau K r) /\ (forall h r,Yn a h ->YaB a h r ->FLOOKUP(globals a)(Yag false)=Some(ValWord(Yo r)) ->Yau(YuR K buf)r)).
{ intros a(Ga&Da&Ba&Ma).
assert(HA:forall h,Yn a h ->h=hen)by(intros h H;unfold Yn in H,Hen;rewrite Ga,Hen in H;now injection H).
split;[intros h b len H Kb;rewrite(HA h H);exact(KBd hen b len Hen Kb)|split].
- intros h r H R Gr72;rewrite(HA h H)in R.
destruct(proj1(proj1 Gr q Iq))as(Lq&Wq&Wideq&Cq).
assert(Rqa:Ybl a hen q).
{ split;[exact Lq|split;[exact Wq|split;[exact Wideq|]]].
refine(Ymt en a hen hen _ _ _(table_lanes q)_ Cq(N.le_refl _)Wq eq_refl Da Ba _).
intros b bn c S C;apply Ma;destruct(QBuf b bn S);destruct C;lia. }
assert(Cell:Yl a bs 72=Yl en bs 72).
{ unfold Yl;apply Ma;rewrite Yq by(pose proof(w2n_lt buf);lia);left;lia. }
assert(r=q).
{ apply(Yba a hen hen r q R Rqa);pose proof(proj2 Slot72)as G72;change(Yl en bs 72=Word(Yo q))in G72;rewrite Cell,G72 in Gr72;now injection Gr72. }
subst r;exact(K72 hen q Hen(proj1(proj1 Gr q Iq))(proj2 Slot72)).
- intros h r H R N;rewrite(HA h H)in R.
destruct ReadyAI as(La&Wa&Widea&Ca).
assert(Raa:YaB a hen ai).
{ split;[exact La|split;[exact Wa|split;[exact Widea|]]].
refine(Ygu en a hen hen _ _ _(table_lanes ai)_ Ca(N.le_refl _)Wa eq_refl Da Ba _).
intros b bn c S C;apply Ma;pose proof(BufAI buf 64 b bn(conj eq_refl eq_refl)S)as A;unfold YU in A;destruct C;lia. }
assert(r=ai).
{ apply(Yba a hen hen r ai(YaQ a hen r R)(YaQ a hen ai Raa)).
rewrite Ga,NameAI in N;now injection N. }
subst r;exact(KAI hen ai Hen(conj La(conj Wa(conj Widea Ca)))NameAI). }
cut(Ycf K en(Yj t));[intros Kt b0 len c Kb C;exact(Kt b0 len c Kb C)|].
refine(YhTG false en buf(fun a=>Pre a/\Same a)(fun a=>Ycf K en a)_ Me _ _ t ret KB(conj(Fr en _(Id en)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))))(SameFr en _(Id en)(conj(fun _=>eq_refl)(conj eq_refl(conj eq_refl(fun _ _=>eq_refl))))))Run).
- intros a(_& (_&_&_&Ma))b0 len c Kb C;apply Ma;pose proof(KBf b0 len Kb)as A;unfold YU in A;destruct C;lia.
- intros p a b Piece Reach Key Ev(Ta&Sa0);pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
destruct(YKo a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev)as(Loc&Around).
split;[exact Loc|split;cycle 1].
{ apply(SameFr b _(Id b));destruct(SameFr(Yj a)a(eq_sym(Id a))Sa0)as(Ga&Da&Ba&Mm).
destruct(evaluate_invariants _ _ _ _ Ev)as(Db&_&Bb&_).
split;[intro gk;rewrite<-(Ga gk);refine(ProtectedGlobal.globals_check_sound gk _(Yuj gk 5)p _ a b _(proj1 Ma)Ev);destruct Piece as[->|[->| ->]];reflexivity|].
split;[rewrite Db;exact Da|split;[rewrite Bb;exact Ba|intros c Cc;rewrite(Around c Cc);exact(Mm c Cc)]]. }
clear Loc Around.
apply(Fr b _(Id b));destruct(Fr(Yj a)a(eq_sym(Id a))Ta)as((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(YiRP reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib&Origin&SpanB&WB).
pose proof(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YhTH a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:Yru b bs).
{ apply(Yezw a b bs Origin);[|exact(Y67 b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YFU en a b OrA Origin)))))).
refine(conj Rb(conj _(conj Cb(Yeyx a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(YezN a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key(Ta&Sa0)Ev.
pose proof(SameFr(Yj a)a(eq_sym(Id a))Sa0)as Sa.
destruct(Yh0F start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib))by(rewrite(YiY input ctxt s0 k out a _ D Root OA),<-(YiY input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached(Yh guestFn_idx_start_account)en(Yq7 false)a)in Reach;pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
destruct(Fr(Yj a)a(eq_sym(Id a))Ta)as((Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa1).
pose proof(Moved a Sa)as(MB&M72&MAI).
pose proof(YiRa reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix K D Root OA Na L F I U P Xb Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N))Ra Sa1 Arg Slot Row Key Low Hi Align SpanA SepA MB KBf M72 MAI Ev ltac:(lia))as KeepAB.
intros b0 len c Kb C;change(memory b c=memory en c);rewrite(KeepAB b0 len c Kb C).
apply(proj2(proj2(proj2 Sa)));pose proof(KBf b0 len Kb)as A;unfold YU in A;destruct C;lia.
Qed.
End QcTk.
Module QcP.
Import QCj QcTf Qab QDT.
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
Import QVC Qaza QaD Qio Qb9 Qbm Qb5 Qfi Qev Qas QeN Qr5 QZ QT Qag Qb7l Qb7s QQf QU Qb3 Qan Qaa Qah Qht Qav8 QQ Qba Qc1 Qbi Qac Qai Qek QbO Qaf QJ QcF QQS QcTg QGf QcTk QcTj Qbv QB5 QfO Qlq Qcw Qpl QY Qbh QaJ QN Qc5Z Qc4v QVy QOH Q7I Qau Qat QG Qaz QvS QlC QBD Qyq QaT Qcv QbU Qae QbE Qbog Qa0 QcC Qazc QOQ.
Open Scope N_scope.
Example vector_storage_index_closed:forallb(Qag.entry_ok(Yag true)YeCq)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition account_snapshot {F}(s t:state 64 F)bs tx:=YiR6 s t bs/\mark_step s t bs tx.
Lemma Yjc {F}(s:state 64 F)bs tx:account_snapshot s s bs tx.
Proof. exact(conj(YiR7 s bs)(YJg s s bs tx eq_refl)). Qed.
Lemma Yej {F}(s u v:state 64 F)bs tx:Yj v=Yj u ->account_snapshot s u bs tx ->account_snapshot s v bs tx.
Proof.
intros E(B&M);exact(conj(YiR8 s u v bs E B) (YEy s u v bs tx M(YJg u v bs tx E))).
Qed.
Lemma Ych {F}(s u v:state 64 F)bs tx:account_snapshot s u bs tx ->account_snapshot u v bs tx ->account_snapshot s v bs tx.
Proof.
intros(B&M)(C&N);exact(conj(YiR9 s u v bs B C)(YEy s u v bs tx M N)).
Qed.
  Theorem YiRc(reserve:word 64->N->Prop) {F}(u v:state 64 F)bs tx buf arr dir hu os fs:memaddrs v=memaddrs u ->be v=be u ->Yn u hu ->List.Forall2(YaU u bs)(block_rows++[YaL])os ->List.Forall2(YaU u tx)tx_rows fs -> (forall r,List.In r(os++fs) ->Ybl u hu r) ->w2n bs+80<w2n tx ->w2n tx+72<w2n hu -> (forall h,Yn v h ->w2n hu<=w2n h) ->Ycf(scan_kept u bs tx(os++fs))u v ->YrP u v ->Ywo v dir buf tx reserve ->w2n tx<=w2n(load_table(memory v)tx 40) -> (forall h r,Yn v h ->Ybl v h r ->Yo r=load_table(memory v)bs 72 ->YaB v h r) ->Yru v bs ->Yjp u bs tx buf arr ->Yjp v bs tx buf arr.
Proof.
intros D Be Hu Bl Tr Rd BsTx TxHu Grow Keep Origin Span Floor Fresh72 Sep P hv old' fresh' ix Hv B' T' R' G' I'.
destruct(Origin hv ix Hv G' I')as(h0&H0&G0&I0).
assert(h0=hu)by(unfold Yn in H0,Hu;rewrite Hu in H0;now injection H0);subst h0.
destruct(P hu os fs ix Hu Bl Tr Rd G0 I0)as(S1&S2&S3).
pose proof(Grow hv Hv)as Le;pose proof(w2n_lt hu).
assert(Slot72:load_table(memory v)bs 72=load_table(memory u)bs 72).
{ change(theWord(Yl v bs 72)=theWord(Yl u bs 72));f_equal;apply(YhSB u v _ bs 80 72 Keep(or_introl(conj eq_refl eq_refl)));lia. }
assert(Slot40:load_table(memory v)tx 40=load_table(memory u)tx 40).
{ change(theWord(Yl v tx 40)=theWord(Yl u tx 40));f_equal;apply(YhSB u v _ tx 72 40 Keep(or_intror(or_introl(conj eq_refl eq_refl))));lia. }
  assert(KeptReady:forall r,List.In r(os++fs) ->Yo r<>load_table(memory u)bs 72 ->Yo r<>load_table(memory u)tx 40 ->Ybl v hv r).
{ intros r In N72 N40;destruct(Rd r In)as(L&W&Wide&Content).
split;[exact L|split;[exact W|split;[exact Wide|]]].
refine(Ymt u v hu hv _ _ _(table_lanes r)_ Content Le W eq_refl D Be _).
intros b n a S C;exact(Keep b n a(or_intror(or_intror(ex_intro _ r(conj In(conj N72(conj N40 S))))))C). }
  assert(Same:forall base specs rows p spec len,(base=bs/\len=80 \/base=tx/\len=72) ->(forall sp,List.In sp specs ->record_offset sp+8<=len) ->List.Forall2(YaU u base)specs rows ->(forall r,List.In r rows ->List.In r(os++fs)) ->List.In spec specs ->YaU v base spec p ->Ybl v hv p ->Yo p<>load_table(memory v)bs 72 ->Yo p<>load_table(memory v)tx 40 ->List.In p(os++fs)).
{ intros base specs rows p spec len Base Off Rows Sub Ins Rp Ready N72 N40.
destruct(Ybv u base specs rows spec Rows Ins)as(pre&r&post&Eq&Rr).
assert(Ir:List.In r rows)by(rewrite Eq;apply List.in_elt).
destruct Rp as((_&Gp) &_);destruct Rr as((_&Gr) &_).
assert(Cell:Yl v base(record_offset spec)=Yl u base(record_offset spec)).
{ pose proof(Off spec Ins);destruct Base as[(-> & ->)|(-> & ->)]; [apply(YhSB u v _ bs 80 _ Keep(or_introl(conj eq_refl eq_refl)));lia|apply(YhSB u v _ tx 72 _ Keep(or_intror(or_introl(conj eq_refl eq_refl))));lia]. }
rewrite Cell,Gr in Gp;apply YhSC in Gp.
rewrite Slot72 in N72;rewrite Slot40 in N40.
assert(r=p).
{ apply(Yba v hv hv r p);[apply KeptReady;[exact(Sub r Ir)|rewrite Gp;exact N72|rewrite Gp;exact N40]|exact Ready|exact Gp]. }
subst r;exact(Sub p Ir). }
split;[exact S1|split;[|exact S3]].
intros b len c k Prot Sg.
destruct Prot as[(-> & ->)|[(-> & ->)|(p&In&PS)]].
- exact(S2 _ _ c k(or_introl(conj eq_refl eq_refl))Sg).
- exact(S2 _ _ c k(or_intror(or_introl(conj eq_refl eq_refl)))Sg).
- pose proof(R' p In)as Rp.
destruct(classic(Yo p=load_table(memory v)bs 72))as[E72|N72].
{ exact(proj2 Sep hv ix p Hv G' I'(Fresh72 hv p Hv Rp E72)E72 b len c k PS Sg). }
destruct(classic(Yo p=load_table(memory v)tx 40))as[E40|N40].
{ pose proof(YtX v hv p b len Rp PS)as Above.
pose proof(proj1(proj2(Span hv ix Hv G' I' c k Sg)))as Below.
right;rewrite E40 in Above;lia. }
assert(Ip:List.In p(os++fs)).
{ apply List.in_app_iff in In;destruct In as[In|In].
- destruct(YhSA _ _ _ _ B' In)as(spec&Is&Rs).
exact(Same bs _ os p spec 80(or_introl(conj eq_refl eq_refl))Yf0G Bl(fun r I=>List.in_or_app _ _ _(or_introl I))Is Rs Rp N72 N40).
- destruct(YhSA _ _ _ _ T' In)as(spec&Is&Rs).
exact(Same tx _ fs p spec 72(or_intror(conj eq_refl eq_refl))Yf0H Tr(fun r I=>List.in_or_app _ _ _(or_intror I))Is Rs Rp N72 N40). }
exact(S2 b len c k(or_intror(or_intror(ex_intro _ p(conj Ip PS))))Sg).
Qed.
Theorem YiRd(reserve:word 64->N->Prop) {F}(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv X Y:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->YoQ reserve z bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns Y ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->YnD x u tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Yjp u bs tx buf arr ->(YPh u z tx/\account_snapshot u z bs tx) /\Yjp z bs tx buf arr/\(forall a,YD tx 72 a ->memory z a=memory u a).
Proof.
intros M Base Root Target Look Build Scan At Run Low Ru Rz Rx Capture Retained BsBuf BufTx P.
destruct Ru as(Input&Span&Apart&ReadFloor&CovIx).
destruct Rz as(InputZ&SpanZ&SepZ&FloorZ&_).
destruct(YiRX reserve start en b x u z bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f vs cmd ls rt rv X M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Span)as(Origin&_&_).
pose proof(YhTQ u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Fresh.
destruct Input as(Runtime&Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)).
{ intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeZH x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
pose proof(reached_trans _ _ _ _ _ _ Scan At)as Here.
destruct Cat as(hp&parts&records&zones&old&fresh&ix&Ptr&Dir&B&T&G&Strong&Sep&_&_&_&_&_&_&_&_&_&Regions&_).
pose proof Runtime as(h&os&fs&ws&H&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tl&_&Gr&ND&_).
assert(h=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst h.
pose proof(YeZU u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
destruct(YeZL start en b u z hp dir parts records zones f vs cmd ls rt rv M Base Root Target Look Build Here Run Dir Al ltac:(change sourceBase with 2701131776 in Low;lia)Operand)as(top&more&rs&zs&Grow&_&End&Keep).
assert(Rd:forall r,List.In r(os++fs) ->Ybl u hp r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(Eo:old=os).
{ apply(YtW u hp hp bs _ old os B Bl);[intros r I;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_introl I))))|intros r I;apply Rd;apply List.in_or_app;now left]. }
assert(Ef:fresh=fs).
{ apply(YtW u hp hp tx _ fresh fs T Tl);[intros r I;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_intror I))))|intros r I;apply Rd;apply List.in_or_app;now right]. }
subst old fresh.
destruct Regions as(Bs&Trr&_).
assert(Kept:Ycf(scan_kept u bs tx(os++fs))u z).
{ intros b0 len a K C;apply(Keep b0 len a);[|exact C].
destruct K as[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]];[exact Bs|exact Trr|exact(Sep r Ir b0 len S)]. }
assert(Grows:forall h',Yn z h' ->w2n hp<=w2n h').
{ intros h' P';pose proof(proj1 End)as Pt;unfold Yn in Pt,P';rewrite Pt in P';injection P' as<-;exact(proj1 Grow). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(MarkStep:mark_step u z bs tx).
{ refine(YiRH u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept _ _).
- intros r Ir;exact(Fresh hp r H(Rd r(in_or_app _ _ _(or_introl Ir)))).
- intros r Ir _ a C;exact(Keep _ _ a(Sep r(in_or_app _ _ _(or_introl Ir))_ _(or_introl(conj eq_refl eq_refl)))C). }
split;[split;[exact(YhU8 u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(conj(YiRA u z bs tx hp os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)MarkStep)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YiRc reserve u z bs tx buf arr dir hp os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanZ FloorZ(YhTQ z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputZ)SepZ P).
Qed.
Theorem YiRe(reserve:word 64->N->Prop)input ctxt s0 k out u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Y:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yh guestFn_get_code)u ->evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return rv),fin) ->YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yc3 u bs tx buf arr msg owns X ->YoQ reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->88<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->Yjp u bs tx buf arr ->(YPh u fin tx/\account_snapshot u fin bs tx) /\Yjp fin bs tx buf arr/\(forall a,YD tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root To Ev Ru Wu Rf KeyDir DirBuf Ord Low BsLow BsBuf BufTx P.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root To))as Mu.
destruct Ru as(Strong&Span&Apart&ReadFloor&CovIx).
destruct Rf as(StrongF&SpanF&SepF&FloorF&_).
destruct Wu as(Cover&Xb&Xp&Cov&LC).
pose proof(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong)as Tu.
destruct(Yo3 input ctxt s0 k out _ u D Root To)as(owner&B&Sk).
pose proof(proj1 Tu)as(hu&os&fs&ws&H&A&L&BsTx&TxF&FM&MF&FH&Block&Ts&Bl&Tl&_&Gr&ND&_).
rewrite Block in B;injection B as<-.
destruct(YiRM reserve u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X(Ygb u fin X)Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Span KeyDir DirBuf ltac:(lia)ReadFloor Ev(fun hp top H T=>Yeya u fin hp top X H T))as(_&Origin&_&_).
set(key:=YE bs)in*.
destruct Ord as(KeyLo&KeyHi);change(w2n bs+80<=w2n key)in KeyLo;change(w2n key+64<=w2n tx)in KeyHi.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybv u tx _ fs spec Tl Member)as(xs&q&ys&Eq&Rq).
assert(Iq:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;right;rewrite Eq;apply List.in_elt).
assert(Rd:forall r,List.In r(os++fs) ->Ybl u hu r)by(intros r I;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl I))))).
assert(KeyOwn:owns key 64)by(left;left;exact(active_key_region bs pl rows n bo arr tx log(BuilderKeyBuffer buf))).
assert(BsOwn:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(Safe:forall p size,YV q p size ->YU key 52 p size).
{ intros p size S;pose proof(proj2(proj1 Gr q Iq)key 64 p size KeyOwn S)as Ap;unfold YU in*;lia. }
destruct Rq as(Slot&_).
pose proof(w2n_lt fence).
destruct(YeyT u fin hu tx key q rv Mu H A L Sk ltac:(lia)ltac:(lia)Ts Slot(proj1(proj1 Gr q Iq))Safe Ev)as((top&Pt&_&Grow&_) &_&Keep).
assert(Q40:Yo q=load_table(memory u)tx 40).
{ destruct Slot as(_&G40);change(Yl u tx 40=Word(Yo q))in G40;change(Yo q=theWord(Yl u tx 40));rewrite G40;reflexivity. }
assert(Kept:Ycf(scan_kept u bs tx(os++fs))u fin).
{ intros b0 len a K C;destruct K as[(-> & ->)|[(-> & ->)|(r&Ir&N72&N40&S)]].
- apply(Keep bs 80 a);[lia|lia|lia|unfold YU;lia| |exact C].
intros c w Sc;exact(proj2(proj1 Gr q Iq)bs 80 c w BsOwn Sc).
- apply(Keep tx 72 a);[lia|lia|lia|unfold YU;lia| |exact C].
intros c w Sc;exact(proj2(proj1 Gr q Iq)tx 72 c w TxOwn Sc).
- assert(Ir':List.In r((os++fs)++ws))by(apply List.in_or_app;now left).
destruct(Rd r Ir)as(Lr&Wr&Wide&Live).
destruct(YcE u hu _ _ _ _ Live Lr Wide b0 len S)as(B1&B2&B3).
apply(Keep b0 len a B1 B2 B3);[|intros c w Sc|exact C].
+pose proof(proj2(proj1 Gr r Ir')key 64 b0 len KeyOwn S)as Ap;unfold YU in*;lia.
+refine(proj2 Gr q r Iq Ir' _ b0 len c w S Sc);rewrite Q40;intros E;apply N40;now rewrite E. }
assert(Grows:forall h',Yn fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold Yn in Pt,P';rewrite Pt in P';injection P' as<-;lia. }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
assert(MarkStep:mark_step u fin bs tx).
{ refine(YiRH u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(lia)Kept _ _).
- intros r Ir;exact(YhTQ u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Strong hu r H(Rd r(in_or_app _ _ _(or_introl Ir)))).
- intros r J N40 a C.
assert(Ir:List.In r(os++fs))by(apply in_or_app;now left).
assert(S:YV r(Yo r)88)by(left;auto).
assert(Ir':List.In r((os++fs)++ws))by(apply List.in_or_app;now left).
destruct(Rd r Ir)as(Lr&Wr&Wide&Live).
destruct(YcE u hu _ _ _ _ Live Lr Wide(Yo r)88 S)as(B1&B2&B3).
apply(Keep(Yo r)88 a B1 B2 B3);[|intros c w Sc|exact C].
+pose proof(proj2(proj1 Gr r Ir')key 64(Yo r)88 KeyOwn S)as Ap;unfold YU in*;lia.
+refine(proj2 Gr q r Iq Ir' _(Yo r)88 c w S Sc);rewrite Q40;intros E;apply N40;now rewrite E. }
split;[split;[exact(YhU8 u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(conj(YiRA u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)MarkStep)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YiRc reserve u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanF FloorF(YhTQ fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ StrongF)SepF P).
Qed.
Theorem YiRf(reserve:word 64->N->Prop)input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix Y:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->reached YbX x(Yh guestFn_idx_start_account)u ->FLOOKUP(globals u)Ybm=Some(ValWord buf) ->FLOOKUP(globals u)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YBC u bs X ->YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->aligned 3 buf ->YbA u msg ->evaluate(Yh guestFn_idx_start_account,u)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->YoQ reserve fin bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Y ->Yjp u bs tx buf arr ->(YPh u fin tx/\account_snapshot u fin bs tx) /\Yjp fin bs tx buf arr/\(forall a,YD tx 72 a ->memory fin a=memory u a).
Proof.
intros owns D start Root ToScan At Ku Nu lo L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Ru Align Stable Ev Cut Rf Prot.
destruct Ru as(Input&Span&Apart&ReadFloor&CovIx).
destruct Rf as(InputF&SpanF&SepF&FloorF&_).
assert(Initial:Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X u dir packet) /\ Ywo u dir buf tx reserve/\Yru u bs/\load_table(memory u)tx 40=load_table(memory u)tx 40/\YrP u u)by exact(conj Input(conj Span(conj Apart(conj eq_refl(YCR u u eq_refl))))).
destruct(YiRW reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable Ev Cut)as(MarkStep&Y' &_&_&_& (_&_&_&_&Origin)).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ ToScan At)))as Cu.
pose proof(proj1 Input)as(hu&os&fs&ws&H&A&Lim&BsTx&TxF&FM&MF&FH&Bsg&Tsg&Bl&Tl&_&Gr&ND&_).
destruct(proj2 Input)as(hc&parts&records&zones&old&fresh&ai&Pc&Dir&B&T&G&Strong&Sep&NameAI&WidthAI&StartAI&ReadyAI&ApartAI&BufAI&_).
assert(hc=hu)by(unfold Yn in Pc,H;rewrite H in Pc;now injection Pc);subst hc.
assert(Rd:forall r,List.In r(os++fs) ->Ybl u hu r)by(intros r Ir;exact(proj1(proj1 Gr r(List.in_or_app _ _ _(or_introl Ir))))).
assert(Eo:old=os).
{ apply(YtW u hu hu bs _ old os B Bl);[intros r Ir;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_introl Ir))))|intros r Ir;apply Rd;apply List.in_or_app;now left]. }
assert(Ef:fresh=fs).
{ apply(YtW u hu hu tx _ fresh fs T Tl);[intros r Ir;exact(proj1(proj1 G r(List.in_or_app _ _ _(or_intror Ir))))|intros r Ir;apply Rd;apply List.in_or_app;now right]. }
subst old fresh.
destruct(Ybv u bs _ _ YaL Bl ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (Slot72&_&_)).
assert(Iq:List.In q(os++fs))by(apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(Q72:Yo q=load_table(memory u)bs 72).
{ destruct Slot72 as(_&G72);change(Yl u bs 72=Word(Yo q))in G72;change(Yo q=theWord(Yl u bs 72));rewrite G72;reflexivity. }
assert(PreOwn:owns(n2w 88)(w2n bs+80-88))by(left;left;left;unfold YbE;right;right;right;right;right;split;reflexivity).
assert(BufOwn:owns buf 64)by(left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]).
assert(TxOwn:owns tx 72)by(left;left;right;split;reflexivity).
assert(InAll:forall r,List.In r(os++fs) ->List.In r((os++fs)++ws))by(intros r Ir;apply List.in_or_app;now left).
assert(Above:forall r b len,List.In r(os++fs) ->YV r b len ->w2n bs+80<=w2n b/\w2n b+len<=w2n hu/\24<=len).
{ intros r b len Ir S;destruct(Rd r Ir)as(Lr&Wr&Wide' &Live).
destruct(YcE u hu _ _ _ _ Live Lr Wide' b len S)as(B1&B2&B3).
pose proof(proj2(proj1 Gr r(InAll r Ir))_ _ b len PreOwn S)as Ap;unfold YU in Ap;change(w2n(n2w 88:word 64))with 88 in Ap;lia. }
set(K:=scan_kept u bs tx(os++fs)).
assert(LoB:lo<=w2n bs)by exact L.
assert(KBd:forall h b len,Yn u h ->K b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h/\lo<=w2n b).
{ intros h b len Hh Kb;assert(h=hu)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
unfold lo in LoB;change(w2n YG)with 2701132496 in LoB.
destruct Kb as[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]];[lia|lia|destruct(Above r b len Ir S);unfold lo;lia]. }
assert(KBf:forall b len,K b len ->YU b len buf 64).
{ intros b len[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]];unfold YU;[lia|lia|].
pose proof(proj2(proj1 Gr r(InAll r Ir))buf 64 b len BufOwn S)as Ap;unfold YU in Ap;lia. }
assert(K72:forall h r,Yn u h ->Ybl u h r ->Yl u bs 72=Word(Yo r) ->Yau K r).
{ intros h r Hh R Gr72;assert(h=hu)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(r=q).
{ apply(Yba u hu hu r q R(Rd q Iq));rewrite Q72;change(Yo r=theWord(Yl u bs 72));rewrite Gr72;reflexivity. }
subst r;intros b len c w Kb Sc;destruct(Above q c w Iq Sc)as(Cq&_).
destruct Kb as[(-> & ->)|[(-> & ->)|(r&Ir&N72&_&S)]].
- unfold YU;lia.
- exact(proj2(proj1 Gr q(InAll q Iq))tx 72 c w TxOwn Sc).
- refine(proj2 Gr q r(InAll q Iq)(InAll r Ir)_ b len c w S Sc);rewrite Q72;intros E;apply N72;now rewrite E. }
assert(KAI:forall h r,Yn u h ->YaB u h r ->FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo r)) ->Yau(YuR K buf)r).
{ intros h r Hh R N;assert(h=hu)by(unfold Yn in Hh,H;rewrite H in Hh;now injection Hh);subst h.
assert(r=ai).
{ apply(Yba u hu hu r ai(YaQ u hu r R)(YaQ u hu ai ReadyAI));rewrite NameAI in N;now injection N. }
subst r;intros b len c w[Kb|Bf]Sc;[|exact(BufAI b len c w Bf Sc)].
destruct Kb as[(-> & ->)|[(-> & ->)|(r&Ir&_&_&S)]].
- pose proof(ApartAI(n2w 88)(w2n bs+80-88)c w(or_introl(conj eq_refl eq_refl))Sc)as Ap;unfold YU in Ap|-*;change(w2n(n2w 88:word 64))with 88 in Ap;unfold lo in LoB;change(w2n YG)with 2701132496 in LoB;lia.
- exact(ApartAI tx 72 c w(or_intror(or_introl(conj eq_refl eq_refl)))Sc).
- exact(ApartAI b len c w(or_intror(or_intror(ex_intro _ r(conj Ir S))))Sc). }
pose proof(YiRb reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X prefix K D Root ToScan At Ku Nu L F I Before Hi U P Capture Rx Xb Xp Wide IndexCov Initial Align Stable KBd KBf K72 KAI Ev Cut)as Kept.
destruct(Yie(Yh guestFn_idx_start_account)u fin(w2n hu)rv Cu eq_refl eq_refl eq_refl(ex_intro _ hu(conj H(conj(N.le_refl _)Lim)))Ev)as(top&Pt&GrowT).
assert(Grows:forall h',Yn fin h' ->w2n hu<=w2n h').
{ intros h' P';unfold Yn in P';rewrite Pt in P';injection P' as<-;exact(proj1 GrowT). }
destruct(evaluate_invariants _ _ _ _ Ev)as(Dom&_&Byte&_).
pose proof(w2n_lt fence).
split;[split;[exact(YhU8 u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)|exact(conj(YiRA u fin bs tx hu os fs ws Bl Tl Rd ND ltac:(pose proof(w2n_lt fence);lia)Kept)MarkStep)]|].
split;[|intros a0 C0;exact(Kept tx 72 a0(or_intror(or_introl(conj eq_refl eq_refl)))C0)];exact(YiRc reserve u fin bs tx buf arr dir hu os fs Dom Byte H Bl Tl Rd ltac:(lia)ltac:(lia)Grows Kept Origin SpanF FloorF(YhTQ fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ InputF)SepF Prot).
Qed.
End QcP.
Module QcTl.
Import Qpl.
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
Import Qbm QZ QJG Qbi Q0l QN Qat QaT QcC QcP QlC Qa9 QaJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YiRg {F}(t before:state 64 F)bs tx h os:memaddrs before=memaddrs t ->be before=be t ->List.Forall2(YaU t bs)(block_rows++[YaL])os -> (forall i,i<=48 \/i=72 ->Yl before bs i=Yl t bs i) -> (forall q,List.In q os ->Ybl t h q/\Ycf(YV q)t before) ->account_snapshot t before bs tx.
Proof.
intros Dom Byte Bl Slots Keep.
split.
- intros spec J origin hp r R Name Old.
split;[rewrite Slots;[exact Name|left;cbn[block_rows List.In]in J;repeat destruct J as[<-|J];try contradiction;vm_compute;discriminate]|].
destruct(YA2 _ _ _ Bl spec(in_or_app _ _ _(or_introl J)))as(q&I& (_&Field) &_).
rewrite Name in Field;injection Field as Addr.
destruct(Keep q I)as(Q&Same).
assert(q=r).
{ refine(YIe origin t hp h r q(YaQ origin hp r R)Q(eq_sym Addr)_).
intros a C;exact(Old _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;intros b k a Seg Cell;exact(eq_trans(Same b k a Seg Cell)(Old b k a Seg Cell)).
- intros X Prev hp r R Name b len Seg Early.
destruct(YA2 _ _ _ Bl YaL ltac:(apply in_or_app;right;now left))as(q&I& (_&Field) &_).
change(Yl t bs 72=panSem.Word(Yo q))in Field.
rewrite Slots,Field in Name by lia;injection Name as Addr.
destruct(Keep q I)as(Q&Same).
assert(r=q).
{ refine(YIe t before h hp q r Q R(eq_sym Addr)_).
intros a C;exact(Same _ _ a(or_introl(conj eq_refl eq_refl))C). }
subst r;refine(Prev hp q _ Field b len Seg Early).
destruct R as(Base&Width&Stride&Contents).
split;[exact Base|split;[exact Width|split;[exact Stride|]]].
refine(Ymt before t hp hp _ _ _(table_lanes q)_ Contents(N.le_refl _)Width eq_refl(eq_sym Dom)(eq_sym Byte)_).
intros p k a Piece C;exact(eq_sym(Same p k a Piece C)).
Qed.
Lemma Y7Z {F}(t before:state 64 F)bs tx h os:memaddrs before=memaddrs t ->be before=be t ->List.Forall2(YaU t bs)(block_rows++[YaL])os -> (forall i,i<=72 ->Yl before bs i=Yl t bs i) -> (forall q,List.In q os ->Ybl t h q/\Ycf(YV q)t before) ->account_snapshot t before bs tx.
Proof.
intros Dom Byte Bl Slots Keep;exact(YiRg t before bs tx h os Dom Byte Bl(fun i J=>Slots i ltac:(lia))Keep).
Qed.
End QcTl.
Module QJE.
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
Import HostMemory.
Import Q1E QbW1 QbW0 Qno Qas Qwr FrameIterationWork Qa3 Qbp QaP QaH QJ Qab QcTd QgQ Qb63 QN Qaz Qae.
Import QcTl QcP QaR Qbh Qaa QZ Qat Qau QaD Qio QbO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Y1A {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:Y7 s bs tx msg fence first owns -> (forall b k,YS bs pl rows n bo arr tx log builder fence first b k ->owns b k) ->memaddrs t=memaddrs s ->be t=be s -> (forall top a,Yn s top ->w2n bs<=w2n a ->w2n a+8<=w2n top ->YR2 bs a ->YgKD bs log a ->memory t a=memory s a) ->account_snapshot s t bs tx.
Proof.
intros(hp&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Bl&_&_&Gr&_)Sub Dom Byte W.
change(w2n hp<=scratchStart)in Max.
refine(YiRg s t bs tx hp os Dom Byte Bl _ _).
- intros i J;unfold Yl;apply(W hp _ H);unfold YR2,YgKD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros q I.
destruct(proj1 Gr q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))as(Q&Clear).
split;[exact Q|];intros b k a Seg Cell.
destruct Q as(Lo&_&Wide&Live).
destruct(YcE s hp _ _ _ _ Live Lo Wide b k Seg)as(B&Size&End).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ apply Sub;left;left;unfold YbE;right;right;right;right;right;auto. }
assert(Key:owns(YE bs)64).
{ apply Sub;left;exact(active_key_region bs pl rows n bo arr tx log builder). }
pose proof(Clear _ _ b k Pre Seg)as Low.
pose proof(Clear _ _ b k Key Seg)as Away.
unfold YD in Cell;unfold YU in Low,Away.
change(w2n(n2w 88:word 64))with 88 in Low.
apply(W hp _ H);unfold YR2,YgKD;lia.
Qed.
Lemma Y5z {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:Y7 s bs tx msg fence first owns -> (forall b k,YS bs pl rows n bo arr tx log builder fence first b k ->owns b k) ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=scratchStart ->YR2 bs a ->YgKD bs log a ->memory t a=memory s a) ->account_snapshot s t bs tx.
Proof.
intros Rt Sub Dom Byte W.
refine(Y1A s t bs pl rows n bo arr tx log builder msg fence first owns Rt Sub Dom Byte _).
destruct Rt as(hp&os&fs&ws&H&A&Max&_).
intros top a P Low End;unfold Yn in H,P;rewrite H in P;injection P as<-.
change(w2n hp<=scratchStart)in Max;apply W;lia.
Qed.
End QJE.
Module Qra.
Import QEU QJE QcP QiM Qat Qae.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QYN QbnH QHf Qas QT Qbc QJ Qab Qfb Qsv QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cells.
Context(tag:YfQ)(bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Local Abbreviation Pin:=(fun x:S=>YcU tag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Lemma YiRh(x y:S)hp:Pin x ->Yn x hp ->memaddrs y=memaddrs x ->be y=be x -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->QcP.account_snapshot x y bs tx.
Proof.
intros(_&item&address&inner& (Placed&Cache) &_&_&_& (prior& (rn&_&_&_&_&RM&_) &_) &_)H Dom B Keep.
destruct(Yk9 x ws bs item(proj1 Cache)Placed)as(Wlo&Floor).
refine(Y1A x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ RM(fun _ _ W=>W)Dom B _).
intros h a Ph Low End _ _;unfold Yn in H,Ph;rewrite H in Ph;injection Ph as<-;apply Keep;lia.
Qed.
Lemma Y3W(x y:S):Pin x ->memaddrs y=memaddrs x ->be y=be x -> (forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->QcP.account_snapshot x y bs tx.
Proof.
intros(_&item&address&inner&_&_&_&_& (prior& (rn&_&_&_&_&RM&_) &_) &_)Dom B Keep.
refine(Y5z x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first _ RM(fun _ _ W=>W)Dom B _).
intros a _ End _ _;exact(Keep a End).
Qed.
Lemma YiRi(x y:S):Pin x ->refund_path x y ->QcP.account_snapshot x y bs tx.
Proof.
intros Seed Path.
assert(E:memaddrs y=memaddrs x/\be y=be x).
{ clear Seed;induction Path as[u v(_&D&B&_)|stmt u v ev rec fuel r Check M Fr St Run Flow|stmt u v r Run Keys Low|u v w A IH C J].
- exact(conj D B).
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);auto.
- destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);auto.
- exact(conj(eq_trans(proj1 J)(proj1 IH))(eq_trans(proj2 J)(proj2 IH))). }
exact(Y3W x y Seed(proj1 E)(proj2 E)(Ygxc x y Path)).
Qed.
End Cells.
End Qra.
Module QcTm.
Import Qra QcP.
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
Import Qbh4 QbjV QbZ QbjY QFa QbVx Qas QZ QT QU Qcs Qaa Qap QbAw QaG QaE QQ Qx7 QJ QFo QN Qby Qcp Qad QkF QiM Qat.
Open Scope N_scope.
Section TrackCache.
Context(cacheTag:YfQ).
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
Lemma YiRj(x y:T)bs pl rows n bo arr tx log buf msg fence first ws kb X hp stop:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->table_heap_frame x y hp stop -> (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcU cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros BL LT F Keys(R&item&address&L& (Placed&Prefix) &Gaps&Loc&High&Rows&Saved).
pose proof F as[H T0 Al Span _ _ D B W].
split;[exact(YuI x y bs tx msg fence first X hp stop R F)|].
exists item,address,L;refine(conj _(conj Gaps(conj Loc(conj High(conj _ Saved))))).
- exact(YgK9 x y ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp stop Placed Prefix H T0 Al Span Keys D B W).
- refine(YxN x y hp stop bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(YpT tx cacheTag)L Rows F _ BL LT).
intros k I;apply Keys;destruct I as[<-|[<-|[<-|[]]]];discriminate.
Qed.
Definition YiRk(en:T)child message bs pl rows n bo arr tx log buf msg fence first ws kb X:=forall x y rv hp len key,reached Qcs.finish_body en(Yh guestFn_set_code)x ->table_heap_frame en x hp(Yac hp(len+n2w 8)%w) ->mapped x ->YF x child ->FLOOKUP(globals x)(strlit "scratch_ptr")=FLOOKUP(globals en)(strlit "scratch_ptr") ->Yl x child 160=panSem.Word(n2w 0) ->Ya x(strlit "code")hp ->Ya x(strlit "code_len")len ->Ya x(strlit "addr")key ->Yl x message 32=panSem.Word key -> (w2n child+280<=w2n(message+n2w 32)%w ->Yl x message 32=Yl en message 32) ->w2n len<=65536 ->w2n hp+w2n len<=w2n Yy ->Ycb en x bs tx msg fence first ->Yav x ->evaluate(Yh guestFn_set_code,x)=(Some(panSem.Return rv),y) ->YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->exists ws1 kb1,YcU cacheTag y bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X/\account_snapshot x y bs tx.
Lemma YiRl(en mid:T)child message bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped en ->YF en child ->YH child ->Yav en ->returned_deposit en en mid child message ->YcU cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb X ->YiRk en child message bs pl rows n bo arr tx log buf msg fence first ws kb X ->exists ws1 kb1,YcU cacheTag mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X/\account_snapshot en mid bs tx.
Proof.
intros BL LT M A Fr Links Ret Seed Publish.
pose proof(proj1 Seed)as R.
pose proof R as(hp&os&fs&warm&H&Al&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(YgqN en en mid child message hp M A H Cap Ret)as(c&x&y&rv&len&key&At&Mc&Mx&Fee&Size&Small&Code&Len&Addr&Cell&Bound&Heap&Gl&High&Body&Back).
pose proof(YW6 en c x child _ _ Fr Fee Heap)as Step.
destruct(YgqJ en c x child _ Fee Gl High)as(Safe&W).
assert(Ax:YF x child)by(unfold YF;rewrite(proj2 Safe)by(cbn;tauto);exact A).
assert(Zero:Yl x child 160=panSem.Word(n2w 0)).
{ unfold Yl;rewrite W;[exact(proj1 Ret)| |].
all:destruct Fr as(L&Roof&_);assert(D:scratchEnd<dimword 64)by(vm_compute;reflexivity).
- rewrite Yq by lia;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Yq in Eq by lia;lia. }
assert(Pass:Ycb en x bs tx msg fence first).
{ intros Q Tq;destruct Step as[Ptr P Alx Span Bs Ts D B W0].
exact(Y4d en x bs tx msg fence first _ _ Q Q(fun _ _ I=>or_introl I)Tq Ptr P Alx Span Bs Ts D B W0). }
destruct Back as(MG&D&B).
assert(Msg:w2n child+280<=w2n(message+n2w 32)%w ->Yl x message 32=Yl en message 32).
{ intro Above;unfold Yl;apply W.
- pose proof(proj1 Fr);lia.
- intros i I Eq;apply(f_equal w2n)in Eq.
destruct Fr as(_&Roof&_);assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
cbn in I;rewrite(Yq child i)in Eq by lia;lia. }
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x)k=FLOOKUP(globals en)k).
{ intros k Ne;rewrite Gl,FLOOKUP_UPDATE,(proj1 Fee).
unfold bool_decide;destruct(decide _);congruence||reflexivity. }
pose proof(YiRj en x bs pl rows n bo arr tx log buf msg fence first ws kb X _ _ BL LT Step Keys Seed)as Sx.
destruct(Publish x y rv hp len key At Step Mx Ax(proj2 Safe(strlit "scratch_ptr")ltac:(cbn;tauto))Zero Code Len Addr Cell Msg Small Bound Pass(YtH en x bs tx msg fence first X _ _ R Step Links)Body Sx)as(ws1&kb1&Sy&Sxy).
exists ws1,kb1;split.
2:{ refine(Ych en x mid bs tx _(Ych x y mid bs tx Sxy(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X y mid Sy D B(fun a _=>f_equal(fun m=>m a) (f_equal fst MG:memory mid=memory y))))).
destruct Step as[Ptr P Alx Span Bs Ts Dx Bx W0].
exact(YiRh cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X en x _ Seed Ptr Dx Bx(fun a _=>W0 a)). }
refine(YtI cacheTag y mid bs pl rows n bo arr tx log buf msg fence first ws1 kb1 X BL LT _ Sy).
exact(conj(f_equal snd MG)(conj D(conj B(fun a _=>f_equal(fun m=>m a) (f_equal fst MG:memory mid=memory y))))).
Qed.
End TrackCache.
End QcTm.
Module QoQ.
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
Import QaD QcD QblM QyT QEU Qas Qwr QaE QnT Qlb QeR Qp9 QTb Qbh QaR QN Qau Qae Qad.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque Yi evaluate.
Import ListNotations.
Lemma YiRm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first h top os fs ws owns:w2n h<=w2n top ->Yhe s bs pl rows n bo arr tx log builder msg fence first h os fs ws ->Yhe t bs pl rows n bo arr tx log builder msg fence first top os fs ws ->Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns.
Proof.
intros Grow(H&_&_&_&_&_&_&_&_&_&O&R&W&Group&_) (Pt&Al&Max&Bl&Tx&Fence&Msg&Top&Bs&Ts&Ot&Rt&Wt&Gt&Unique&_) (h' &os' &fs' &ws' &H' &_&_&_&_&_&_&_&_&_&O' &R' &W' &Group' &_&Bounds').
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
2:{ intros b len I;specialize(Bounds' b len I);lia. }
split;[|exact(proj2 Gt)];intros item I;exact(conj(proj1(proj1 Gt item I))(proj2(proj1 Group' item I))).
Qed.
Lemma YGn(x z:state 64 HostMemory.HostMemory)hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X:let builder:=BuilderKeyBuffer buf in Yn x hp ->Yn z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->memaddrs z=memaddrs x ->be z=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X ->YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder P T Al Span D B0 Keys Before After Mem(RT&item&address&items& (Placed&Cache) &Gaps&Loc&High&Rows&Sep).
destruct(Yk9 x ws bs item(proj1 Cache)Placed)as(Wlo&Floor).
pose proof Cache as(_&_&_&p&old&fresh&warm&Lay&Apart).
pose proof(Ydo x hp p P(proj1 Lay))as E;subst p.
pose proof Lay as(_&_&_&BT&TF&FM&Top&FH&_).
assert(Bs:FLOOKUP(globals z)(strlit "bs")=FLOOKUP(globals x)(strlit "bs"))by(apply Keys;cbn;tauto).
assert(Ts:FLOOKUP(globals z)(strlit "ts")=FLOOKUP(globals x)(strlit "ts"))by(apply Keys;cbn;tauto).
assert(Post:Yhe z bs pl rows n bo arr tx log builder msg fence first stop old fresh warm).
{ refine(Ysg x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm Lay T Al Span Bs Ts D B0 _).
intros a A;apply Mem;[pose proof(YKF x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A);lia|exact(YuH x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a A)]. }
split;[exact(YiRm x z _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm X(proj1 Span)Lay Post RT)|].
exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
- apply(Yhg x z ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros q Low End;apply Mem;lia.
- pose proof Cache as((h&H&_&_&Base&Ready) &Clear&Buf&_).
pose proof(Ydo x hp h P H)as E;subst h.
split.
+exists stop;refine(conj T(conj Al(conj(proj2 Span)(conj Base _)))).
refine(Yjd x z hp stop ws item Ready(proj1 Span) (Keys(strlit "ws")ltac:(cbn;tauto))D B0 _).
intros b len a R C.
destruct(Yl7 x hp ws item Base Ready b len R)as(_&_&End).
unfold YD in C.
apply Mem;[|lia].
destruct R as[(-> &_)|Seg];[lia|].
destruct Ready as(_&_&_&Fit&Re).
pose proof(YuG x hp item Re b len Seg);lia.
+refine(conj Clear(conj Buf _)).
exists stop,old,fresh,warm;exact(conj Post Apart).
- pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
refine(YgtX x z bs pl rows n bo arr tx first log _ address builder msg fence first(YpT tx cacheTag)hp old fresh warm items Rows Lay After D B0 _ Bs Ts _(ex_intro _ stop(conj T(conj Al Span)))).
+intros k I;apply Keys;cbn in I|-*;tauto.
+pose proof(proj1(Ext hp old fresh warm Lay))as Gr.
intros a[[B|[Tx|[M|(r&b&len&I&Seg&Cell)]]]|J];apply Mem;try solve[unfold YD in*;lia].
all:destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Rep);destruct(YcE x hp _ _ _ _ Rep Base Wide b len Seg)as(Lb&_&End);assert(Early:YS bs pl rows n bo arr tx log builder fence first(n2w 88)(w2n bs+80-88))by(left;left;right;right;right;right;right;split;reflexivity);pose proof(proj2(proj1 Gr r I)_ _ _ _ Early Seg)as Away;unfold YD in Cell;unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;lia.
Qed.
End TrackCache.
End QoQ.
Module QQN.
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
Import QbNb Qhr Qml QcD Qju Qhe QbUo QyT Qbcf Qc7 QZ QT Qag QU QO1 Qan QaF Qah QQ QbF QtJ Qnz Q2b Qac Qai Qp9 Qaf QJ QbR Qnu QY QSv QaJ QaR QQ6 QN Qau QG Qae QzD Qd4 Qc1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiRn input ctxt initial k main sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC start))YaF) ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya1 start ws ->w2n YG<=w2n bs ->forall key,(account_key_phase true s tx key/\Yfv s bs key \/Yfp s tx 8 20 key/\Yfp s bs 72 20 key) ->Ya s(strlit "addr")key ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm s ws bs ->Ycm t ws bs/\YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Origin Sys At U P Run Time Work Sponge key Mode Ka Prefix Placed.
pose proof Prefix as Initial.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YG4 s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=YnU ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
destruct Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yak s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
pose proof Placed as(l&r&Min&tab&_&_&_&_&Slot&Below&_).
pose proof(proj2(proj1(proj2 C)))as Tab.
unfold QZ.Yl in Tab;rewrite Slot in Tab;injection Tab as ->.
pose proof(proj1(proj2(proj2(proj2 C))))as Span0.
assert(Early:w2n ws<=w2n bs)by lia.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qah.YQ guestAst _ initial D)).
assert(W:YIM(Yh guestFn_get_account_optional)s(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first O/\frozen O ws s u)).
{ intros en last v AtW(Rm&Ro&Fz)Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(Origin after_block_read en(QY.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(q&os&fs&warm' &Hq&Aq&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k en last lower ws q nib v D Where U P ltac:(lia)Hq Aq ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
assert(BK:forall a,w2n bs<=w2n a ->w2n a+8<=w2n q ->memory last a=memory en a)by(intros;apply Keep;lia).
split;[exact(Y6y en last bs pl rows n bo arr tx log builder msg fence first q next Rm Hq Hn Aln Span BG TG Dom Be BK)|].
split;[exact(Yf4c en last bs tx msg fence first O q next Ro P88 Hq Hn Aln Span BG TG Dom Be BK)|].
intros a T;rewrite(Keep a(proj1 T)(Yfvi ws en bs tx msg fence first O q a Ro Hq T));exact(Fz a T). }
assert(Done:Yak t bs pl rows n bo arr tx log builder msg fence first/\ Y7 t bs tx msg fence first O/\frozen O ws s t).
{ destruct Mode as[(Kp&Kb)|(Kp&Kb)].
- exact(Yfvh ws(Yh guestFn_get_account_optional)s s t s key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run).
- exact(resident_frozen(Yh guestFn_get_account_optional)s s t s ws key ret bs pl rows n bo arr tx log builder msg fence first O(path_mapped _ _ _ _ M Visit) (reached_root _ _)RM Tables(fun a _=>eq_refl)BsR TxR MsgR Kp Kb Ka W Run). }
destruct Done as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
split.
{ apply(Yhg s t ws bs item kb pl rows n bo arr tx log builder msg fence first Initial Placed).
intros a L Upper;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
change sourceBase with 2701131776 in Low;unfold YD;change(w2n(n2w 88:word 64))with 88;lia. }
refine(YRo t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(YgIQ s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yn in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yjd s t hp stop ws item C Grow _ Dom B _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_account_optional,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YuG s hp item Ready b len Seg);lia.
Qed.
Theorem YiRo input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya1 start ws ->w2n YG<=w2n bs ->forall key,(account_key_phase true s tx key/\Yfv s bs key \/Yfp s tx 8 20 key/\Yfp s bs 72 20 key) ->Ya s(strlit "addr")key ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm s ws bs ->Ycm t ws bs/\YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys.
exact(YiRn input ctxt initial k Yz sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first D(fun p u=>Y22 input ctxt initial k sys p u D Sys)Sys).
Qed.
End QQN.
Module QP0.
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
Import Qjr Qbt QaB Q26 QbUp QyT QVT QbkO Q9M QFa QT QU Qbjg Qaw Qan Qvo QaF QaE QQ QbF QtJ Qnz Qda QbA4 Qac Qai QbC QJ QbR Qab QQN Qfv Qic Qnu QY QN Qu2 QG QO1 Qd4 Qc1.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If YrW Yg7 panLang.Skip).
Theorem Y8H input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=fun x=>YoV x ws item kb bs pl rows n bo arr tx log builder msg fence first/\YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC start))YaF) ->mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n bs ->Ya1 start ws -> (account_key_phase true s tx key/\ Yfv s bs key \/Yfp s tx 8 20 key/\Yfp s bs 72 20 key) ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Origin Map Sys Path U P Tables B After Sponge Work Mode Addr Run Time.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys Path)as Root.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yj b=Yj a ->G a ->G b).
{ intros a b E(Pl&Rows);exact(conj(YoN a b ws item kb bs pl rows n bo arr tx log builder msg fence first E Pl) (Yc2 a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E Rows)). }
assert(Optional:forall en last v,reached(Yh guestFn_get_account)s(Yh guestFn_get_account_optional)en ->Yj en=Yj s -> (forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
assert(ModeE:account_key_phase true en tx key/\Yfv en bs key \/Yfp en tx 8 20 key/\Yfp en bs 72 20 key).
{ destruct Mode as[(Phase&Block)|(Phase&Block)].
- left;exact(conj(account_key_phase_frame true s en tx key E Phase)(Yi7 s en bs key E Block)).
- right;exact(conj(YoZ s en tx 8 20 key E Phase)(YoZ s en bs 72 20 key E Block)). }
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Get)as Cut.
destruct GE as((Place&Cache) &Rows).
split.
- exact(YiRn input ctxt s0 k main sys en last v lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Origin Sys(QY.reached_trans _ _ _ _ _ _ Path At)U P Get ltac:(lia)Work Sponge key ModeE(Ad _ Addr)Cache Place).
- destruct ModeE as[(Tx&Bs)|(Tx&Bs)].
+exact(YgIV input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout D(QY.reached_trans _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)Rows).
+exact(YgZL input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout D(QY.reached_trans _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)Rows). }
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
rewrite YxI in Visit,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yed _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaG empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(Ykz _ _ _ _ End))).
destruct(YrC _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yh guestFn_get_account)s Yg7 b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YrW Yg7 panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
destruct Tb as((Place&Cache) &Rows).
pose proof Rows as(_& (_&_&_&_&_& (hp&os&fs&warm&H&A&Hi&BT&TF&FM&MF&FH&_) &_) &_).
pose proof(QY.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Ygqb start b u hp Map(Yaa _ _ _ D)Site H A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
split.
{ destruct Alloc as[_ Pt Al Span BG TG Dom By Keep].
split.
- refine(Yhg b u ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros;apply Keep;lia.
- exact(Ygrb b u ws item kb bs pl rows n bo arr tx log builder msg fence first hp next Cache H Pt Al Span(YgZi b u(path_mapped _ _ _ _ Map Site)Empty)Dom By Keep). }
exact(YxN b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Rows Alloc(fun k I=>YgZi b u(path_mapped _ _ _ _ Map Site)Empty k ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate))B After).
Qed.
Theorem YiRp input ctxt s0 k lower sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=fun x=>YoV x ws item kb bs pl rows n bo arr tx log builder msg fence first/\YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in let main:=Yz in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n bs ->Ya1 start ws -> (account_key_phase true s tx key/\ Yfv s bs key \/Yfp s tx 8 20 key/\Yfp s bs 72 20 key) ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G main Map Sys.
exact(Y8H input ctxt s0 k lower main sys s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret ws item kb D(fun p u=>Y22 input ctxt s0 k sys p u D Sys)Map Sys).
Qed.
End QP0.
Module QcTn.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QBo QfK QeA Qag Qaw Qah Qa6 QaE Qcd QQ Qba Qdf Qaf QJ QaJ QN QG Qaz Qbz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiRq input ctxt s0 k d body en bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yev d ->reached Yev d body en ->Yak en bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->w2n(YE bs)+64<=w2n log/\Yaj bs tx/\FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) /\ w2n bs+80<=w2n log/\w2n log+YP<=w2n tx/\ FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)).
Proof.
intros D start Visit Path R J.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof R as(h&old&fresh&warm&_&_&Limit&Positive&Tlo&Fence&Msg&Bound&B&T&_).
destruct(YyF input ctxt s0 k d _ en bs tx D Visit Path B T Positive)as(j&Low&High&Name).
destruct journal_globals_fixed as((Stable&JK) & (Fixed&CK)).
pose proof(YN _ _(proj1 M)_ _ Visit)as Cs.
rewrite(proj2(Yaf _ _ JK _ _ _ _ Cs Stable Path)),Name in J;injection J as ->.
destruct(Yyj start d M(Qaw.Yaa _ _ _ D)Visit)as(buf&actual&stop& (_&_&Cap&_) &_).
destruct(Qcd.initialized_block_key_address input ctxt s0 k d D Visit)as(base&BG&K).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Path)),BG in B.
injection B as ->.
destruct initialized_tail_checked as(_&_&_&_&StableKey&Keeps&_).
pose proof(Yk3 bs ltac:(lia)).
split;[exact Low|]. split;[split;lia|]. split;[rewrite(proj2(Yaf _ _ Keeps _ _ _ _ Cs StableKey Path));exact K|].
split;[lia|]. split;[exact High|].
rewrite(proj2(Yaf _ _ CK _ _ _ _ Cs Fixed Path));exact Cap.
Qed.
End QcTn.
Module QcTo.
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
Import Qjr QfZ QQ0 QblL QzM Qbg4 QbfU QyT QEb Qdl QD8 QbZ Q06 QEU QeA Qas QT QDz QU Qan Qah Qtt QQ QbF QtJ Qnz Qac Qai QJ QbR Qab Qaj QcRP QP0 QlZ Qfb QoQ Qnu QY QN Qau Qc5 QG QcTn Qhr Qag Qa6 QnM Qd4 Qc1 QkH Qjp Qaf.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Theorem YiRr sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycp bs tx msg fence first u ca in reached QG.entry_call boot Yev d ->reached Yev d nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YcU cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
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
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yj g=Yj s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Key z/\YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel).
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
split;[exact(Keep sel RT)|].
pose proof(YiKx g bs pl rows n bo arr tx log builder msg fence first L Order)as Ig.
assert(Mode:account_key_phase true g tx ca/\ Yfv g bs ca \/Yfp g tx 8 20 ca/\Yfp g bs 72 20 ca).
{ destruct(YwL bs tx msg fence first g ca Kg(proj2(proj2 Ig)))as[SepKey|Res];[left|now right].
apply(Ygo g bs tx ca(proj2(proj2 Ig))).
destruct SepKey as[KeyLow|Upper];[exact(Yp0 g bs pl rows n bo arr tx log builder msg fence first ca Ig KeyLow)|now left]. }
destruct(Y8H input ctxt initial k lower Yev d g z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(YpT tx cacheTag)items ca val ws item kb D Origin Map Root(reached_trans _ _ _ _ _ _ Rd At)U P(conj Place Rows)Before After Floor Work Mode Arg Get ltac:(lia))as(Post&Next).
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))). }
unshelve epose proof(YggU s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz).
pose proof(Yq1 z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yca z u _ _ _ _ _ _(fun X H=>proj1(Yv4 z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(reached_trans _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ destruct(proj1 journal_globals_fixed)as(StableJ&JK).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C StableJ Path)), <-(proj2(Yaf _ _ JK _ _ _ _ C StableJ Rd));exact J. }
destruct(YiRq input ctxt initial k d _ u bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 New)Ju)as(_&_&Buf&_&_&Cap).
assert(Bu:YcU cacheTag u bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ destruct Fresh as[Ptr Stop Al Span G Dom Byte Keep _].
refine(YGn cacheTag z u hp top bs pl rows n bo arr tx log buf msg fence first ws kb sel Ptr Stop Al Span Dom Byte _ Before After _ Rz).
- intros key Q;apply G;cbn in Q;repeat destruct Q as[<-|Q];try contradiction;discriminate.
- intros cell Start UpperBound;apply Keep;[pose proof(proj1 Work);lia|exact UpperBound]. }
destruct Bu as(RT&item&address&inner& (Placed&Cache) &Gap0&JGap&Above&Rows&Sep).
apply(pinned_frame cacheTag last t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After End).
assert(ReadTx:Ynu tx ca \/Yci u bs tx msg fence first ca).
{ destruct Ku as[[Older|Upper]|Owned];[left;left;lia|left;now right|now right]. }
pose proof New as(Rm&Idx&Floors&All).
destruct(YgyJ u last bs pl rows n bo arr tx log builder msg fence first v ca(path_mapped _ _ _ _ M At)Rm Idx Floors All Order Buf Before After Ju Cap A ReadTx Body)as(_&_&_&_&Move&_&Early).
split;[exact(Move sel RT)|].
assert(Gap:YpC log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0&In0&Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(proj1 Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YU in*;tauto. }
destruct(Yk9 u ws bs item(proj1 Cache)Placed)as(Base&Span).
destruct(YgtW bs pl rows n bo arr tx log buf address msg fence first(YpT tx cacheTag)boot u last v ca inner ws item kb Map(reached_trans _ _ _ _ _ _ Root Path)Base Span Gap Order High After New Buf Rows Cache A Ku Body)as(Rend&Cend).
exists item,address,inner;refine(conj(conj _ Cend)(conj Gap0(conj JGap(conj Above(conj Rend Sep))))).
apply(Yhg u last ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;assert(Min:88<=w2n cell)by lia;exact(Early cell(conj Min Top)).
Qed.
End TrackCache.
End QcTo.
Module QcTp.
Import QazI.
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
Import QaD QZ QT QU Qaa QQ QcTl QcP Qm5 Qs2 Qbh QaJ QN Qau Qat QaT QbE Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
  Lemma YiRs {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(access:bool)sp tab ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In sp(if access then message_access_rows else tx_rows) ->Yl s(if access then msg else tx)(record_offset sp)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->QcP.account_snapshot s t bs tx.
Proof.
intros(hp&old&fresh&warm&H&Al&Lim&BT&TF&FM&Top&Fit&BG&TG&Block&Tx&Warm&Group&ND&Bounds)Sp Field M T Body.
assert(Binding:exists item,List.In item(fresh++warm) /\tab=Yo item).
{ destruct access.
- destruct(Ybv _ _ _ _ sp Warm Sp)as(pre0&item&rest0&Eq0&Sl&_).
exists item;split;[apply in_or_app;right;rewrite Eq0;apply in_elt|].
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;now injection Read0.
- destruct(Ybv _ _ _ _ sp Tx Sp)as(pre0&item&rest0&Eq0&Sl&_).
exists item;split;[apply in_or_app;left;rewrite Eq0;apply in_elt|].
pose proof(proj2 Sl)as Read0;rewrite Field in Read0;now injection Read0. }
destruct Binding as(item&It& ->).
assert(In:List.In item((old++fresh)++warm))by(rewrite<-app_assoc;apply in_or_app;auto).
pose proof(proj1(proj1 Group item In))as Ready.
assert(Effect:memaddrs t=memaddrs s/\be t=be s/\ forall b len a,88<=w2n b ->24<=len ->w2n b+len<=w2n hp -> (forall c k,YV item c k ->YU b len c k) ->YD b len a ->memory t a=memory s a).
{ destruct Body as[(key&value&K&V&Run)|Run];destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);split;[exact D|split;[exact B|]|exact D|split;[exact B|]].
- intros b len a Low Size End Apart Cell.
assert(A:Yau(fun x n=>x=b/\n=len)item).
{ intros x nn c k(-> & ->);apply Apart. }
exact(Ylk s t hp item key value ret Ready H Lim M T K V Run b len a Low Size End(proj1(YfV _ _)A b len(conj eq_refl eq_refl))Cell).
- intros b len a Low Size End Apart Cell.
apply(Ywu s t item hp ret Ready(proj1 M)T Run).
intros(c&k&Seg&C);pose proof(Apart c k Seg);unfold YD,YU in*;lia. }
destruct Effect as(D&B&Keep).
set(O:=YS bs pl rows n bo arr tx log builder fence first).
assert(Owned:forall b len a,O b len ->YD b len a ->memory t a=memory s a).
{ intros b len a Ob Cell;destruct(Bounds b len Ob)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>proj2(proj1 Group item In)b len c k Ob)Cell). }
refine(Y7Z s t bs tx hp old D B Block _ _).
- intros i J;unfold Yl;apply(Owned bs 80);[left;left;left;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
split;[exact(proj1(proj1 Group r I))|].
assert(Ne:Yo item<>Yo r).
{ rewrite<-app_assoc in ND;exact(not_eq_sym(YeXB old(fresh++warm)r item ND Old It)). }
intros b len a Seg Cell.
pose proof(proj2 Group item r In I Ne)as Peer.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Str b len Seg)as(Low&Size&End).
exact(Keep b len a Low Size End(fun c k=>Peer b len c k Seg)Cell).
Qed.
Lemma YiRt {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first sp tab ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In sp tx_rows ->Yl s tx(record_offset sp)=Word tab ->mapped s ->Ya s(strlit "t")tab -> ((exists key value,Ya s(strlit "key")key/\Ya s(strlit "value")value/\ evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t)) \/evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t)) ->QcP.account_snapshot s t bs tx.
Proof.
exact(YiRs s t bs pl rows n bo arr tx log builder msg fence first false sp tab ret).
Qed.
End QcTp.
Module QcTq.
Import QcTp QcP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeO QZ QT QU QQ QgY Qab QaJ Qat QaT QbE Qa0.
Open Scope N_scope.
Theorem YiRu {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yep(record_offset row)name,s)=(None,t) ->QcP.account_snapshot s t bs tx.
Proof.
intros G Member M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybv s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Ymj s t(record_offset row)name tx(Yo item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx(record_offset row)=Word(Yo item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
refine(Yej s fin t bs tx Exit _).
refine(Ych s en fin bs tx(Yej s s en bs tx Entry(Yjc s bs tx))_).
refine(YiRt en fin bs pl rows n bo arr tx log builder msg fence first row _ rv(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)Member SlotE Me T _).
left;exists key,(n2w 1);auto.
Qed.
End QcTq.
Module QcTr.
Import QYv QKw Qbh QT.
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
Import Qbm QZ Qaa QJG Qab QcF QaJ QN Qau Qat QaT QCj QDT QcP QaD Qy6 QcU Qs2 Qae Qa9 QQ QU QJ QuP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Lemma YiRv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yl s bs 72=Word(Yo r) ->YaT s hp r -> (YMH(Yo r)(array_order(table_arrays_at r))(Yde(table_arrays_at r))key hp(Yaw r) \/YLv hp r key) ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->QcP.account_snapshot s t bs tx.
Proof.
intros(h&old&fresh&warm&H&Al&Lim&BT&TF&FM&MF&FH&_&_&Bl&Tx&_&Group&ND&Bounds)Ptr Slot Tr Rel M T K V Run.
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YA2 _ _ _ Bl YaL ltac:(apply in_or_app;right;now left))as(q&I& (_&Field) &_).
change(Yl s bs 72=Word(Yo q))in Field.
rewrite Slot in Field;injection Field as Addr.
assert(InQ:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(r=q)by exact(Yba s hp hp r q(proj1 Tr)(proj1(proj1 Group q InQ))Addr).
subst q.
assert(Keep:forall b k a,YS bs pl rows n bo arr tx log builder fence first b k ->YD b k a ->memory t a=memory s a).
{ intros b k a Own Cell;destruct(Bounds b k Own)as(Low&Size&End).
exact(Ylk s t hp r key value ret(proj1 Tr)Ptr Lim M T K V Run b k a Low Size End(proj1(YfV _ _)(proj2(proj1 Group r InQ))b k Own)Cell). }
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt tx);lia).
split.
- refine(YiRA s t bs tx hp old fresh warm Bl Tx(fun item J=>proj1(proj1 Group item(in_or_app _ _ _(or_introl J))))ND Fit _).
intros b k a[(-> & ->)|[(-> & ->)|(item&J&Ne&_&Seg)]]Cell.
+apply(Keep bs 80);[left;left;left;auto|exact Cell].
+apply(Keep tx 72);[left;right;auto|exact Cell].
+change(Yo item<>theWord(Yl s bs 72))in Ne;rewrite Slot in Ne.
assert(A:List.In item((old++fresh)++warm))by(apply in_or_app;now left).
destruct(proj1(proj1 Group item A))as(Base&_&Str&Live).
destruct(YcE s hp _ _ _ _ Live Base Str b k Seg)as(Low&Size&End).
apply(Ylk s t hp r key value ret(proj1 Tr)Ptr Lim M T K V Run b k a Low Size End);[|exact Cell].
exact(proj1(YfV _ _)(proj2 Group r item InQ A(not_eq_sym Ne))b k Seg).
- assert(Field:Yl t bs 72=Word(Yo r)).
{ rewrite<-Slot;unfold Yl;apply(Keep bs 80);[left;left;left;auto|].
unfold YD;rewrite Yq by lia;lia. }
assert(Shape:YaT t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaT t stop(relocated_row r hp nodes order)).
{ destruct Rel as[Public|Resident].
- exact(YdF1 s t hp r key(Word value)ret Tr Ptr Al Lim Public M T K V Run).
- exact(YeIx s t hp r key value ret Tr Ptr Al Lim Resident M T K V Run). }
destruct Shape as[Same|(ns&ord&stop&_&_&Grown)].
+exact(YiRD s t bs tx hp hp r r(proj1 Tr)Slot(proj1 Same)Field ltac:(lia)eq_refl(or_introl eq_refl)).
+exact(YiRD s t bs tx hp stop r(relocated_row r hp ns ord) (proj1 Tr)Slot(proj1 Grown)Field ltac:(lia)eq_refl(or_intror(N.le_refl _))).
Qed.
End QcTr.
Module QcTs.
Import Qnu QYv Qa9 QaL.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeO QaB Qc7 QT QU Q1v Qgo QQ Qnz QO5 Qac QgY Qkt QJ Qab QaJ QN QaT.
Open Scope N_scope.
Import QcTr QcTq QcP QtJ Qrz QcU Qy6 Qat QZ Qae.
Import SourceSemantics Parameters.
Local Opaque evaluate Yi guestAst.
Lemma YiRw {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:Yak s bs pl rows n bo arr tx log builder msg fence first -> (Yfv s bs key \/Yfp s bs 72 20 key) ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->QcP.account_snapshot s t bs tx.
Proof.
intros Tables Phase M K Run.
assert(Ready:exists hp item,Yn s hp/\Yan s bs 72(Yo item) /\ YaT s hp item/\ (YMH(Yo item)(array_order(table_arrays_at item)) (Yde(table_arrays_at item))key hp(Yaw item) \/YLv hp item key)).
{ destruct Phase as[Phase|(hp&item&P&S&R&Size&Rel)].
2:{ exists hp,item;exact(conj P(conj S(conj R(or_intror Rel)))). }
destruct Phase as[((hp&item&P&S&R&Size) &Above&Fit)|(hp&item&P&S&R&Size&Rel)].
- exists hp,item;split;[exact P|split;[exact S|split;[exact R|left;right;rewrite Size;auto]]].
- exists hp,item;exact(conj P(conj S(conj R(or_introl(or_introl Rel))))). }
destruct Ready as(hp&item&Ptr&Slot&Row&Rel).
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Yp7 s t bs(Yo item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en bs 72=Word(Yo item))by(change(Yl(Yj en)bs 72=Word(Yo item));rewrite Entry;exact(proj2 Slot)).
refine(Yej s fin t bs tx Exit _).
refine(Ych s en fin bs tx(Yej s s en bs tx Entry(Yjc s bs tx))_).
exact(YiRv en fin bs pl rows n bo arr tx log builder msg fence first hp item key(n2w 1)rv(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Pe Field(YiZ s en hp item Entry Row)Rel Me T Key V Body).
Qed.
Theorem YiRx {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in mapped start ->reached root start block_lookup_tail s ->R s ->Yfv s bs key ->Ya s(strlit "addr")key -> (forall x y v,reached root start after_block_read x ->R x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->QcP.account_snapshot x y bs tx) ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->QcP.account_snapshot s t bs tx.
Proof.
intros R Map Visit Tables Phase Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
destruct(YqK _ _ s t key ret Visit(proj1 Ms)Addr Run)as[Frame|(mark&marked&before&done_&value&AtMark&Entry&Key&Write&Next&_&AtWitness&Read&Exit)].
- exact(Yej s s t bs tx Frame(Yjc s bs tx)).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Ms).
pose proof(Ycu s mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Tm.
assert(Tz:R marked).
{ destruct(ProofBatch0081.QtJ.Yf4O s mark bs key Entry Phase)as[(Linked&Lo&Hi)|Heap].
- exact(proj1(YdaK mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Linked Lo Hi Mm Key Write)).
- exact(Ydav mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm Heap Mm Key Write). }
pose proof(Ycu marked before _ _ _ _ _ _ _ _ _ _ _ _ Next Tz)as Tb.
refine(Yej s done_ t bs tx Exit _).
refine(Ych s before done_ bs tx _(Witness before done_ ret AtWitness Tb Read)).
refine(Yej s marked before bs tx Next _).
refine(Ych s mark marked bs tx(Yej s s mark bs tx Entry(Yjc s bs tx))_).
exact(YiRw mark marked bs pl rows n bo arr tx log builder msg fence first key value Tm(or_introl(ProofBatch0081.QtJ.Yf4O s mark bs key Entry Phase))Mm Key Write).
Qed.
Local Definition optional_tail:=Yoe(Yh guestFn_get_account_optional).
Theorem YiRy {F} root(start s t:state 64 F)key ret bs pl rows n bo arr tx log builder msg fence first:let R:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in mapped start ->reached root start(Yh guestFn_get_account_optional)s ->R s ->account_key_phase true s tx key ->Yfv s bs key ->Ya s(strlit "addr")key -> (forall x y v,reached root start after_block_read x ->R x ->evaluate(after_block_read,x)=(Some(panSem.Return v),y) ->QcP.account_snapshot x y bs tx) ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->QcP.account_snapshot s t bs tx.
Proof.
intros R Map Visit Tables Phase Block Addr Witness Run.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
rewrite(proj1 installed_account_marks)in Run.
destruct(YaG(Yep 8 "addr")optional_tail s t ret eq_refl Run)as(u&Mark&Tail).
destruct(account_mark_step true s u bs pl rows n bo arr tx log builder msg fence first key Tables Phase Ms Addr Mark)as(Ru&PhaseU).
pose proof(ProofBatch0081.QtJ.Yf4P s u bs pl rows n bo arr tx log builder msg fence first key Tables Block Ms Addr Mark)as BlockU.
assert(AtTail:reached root start optional_tail u).
{ rewrite(proj1 installed_account_marks)in Visit;exact(reached_child _ _ _ _ _ _ Visit(seq_right_run _ _ _ _ Mark)). }
pose proof(path_mapped _ _ _ _ Map AtTail)as Mu.
pose proof(YFZ s u key Addr Mark)as Au.
pose proof(YiRu s u bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key Tables(or_introl eq_refl)Ms Addr Mark)as Su.
destruct(YzX _ _ u t key ret AtTail(proj1 Mu)Au Tail)as[Same|(mark&marked&last&value&AddrM&Entry&MarkM&AtBlock&Read&Exit)].
- exact(Yej s u t bs tx Same Su).
- assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Mu).
pose proof(Ycu u mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Ru)as Rm.
destruct(account_mark_step false mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(account_key_phase_frame false u mark tx key Entry(PhaseU eq_refl))Mm AddrM MarkM)as(Rmark&_).
pose proof(ProofBatch0081.QtJ.Yf4P mark marked bs pl rows n bo arr tx log builder msg fence first key Rm(ProofBatch0081.QtJ.Yf4O u mark bs key Entry BlockU)Mm AddrM MarkM)as BlockZ.
refine(Yej s last t bs tx Exit _).
refine(Ych s marked last bs tx _(YiRx root start marked last key value bs pl rows n bo arr tx log builder msg fence first Map AtBlock Rmark BlockZ(YFZ mark marked key AddrM MarkM)Witness Read)).
refine(Ych s mark marked bs tx(Yej s u mark bs tx Entry Su)_).
exact(YiRu mark marked bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key Rm(or_introl eq_refl)Mm AddrM MarkM).
Qed.
End QcTs.
Module QPD.
Import Qbcd Qnu QcTq QaT QEb Qdl Qf8 Qae QcTs QJE QcP QaD QgY Qc7.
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
Import Qjr QbUn QbNl QT QU Qan Qah QS3 QQ QbF QtJ Qnz QbA4 Qac Qai QJ QY Qbh QaJ QQ6 QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YVO input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Yak s bs pl rows n bo arr tx log builder msg fence first ->forall key,(account_key_phase true s tx key/\Yfv s bs key \/Yfp s tx 8 20 key/\Yfp s bs 72 20 key) ->Ya s(strlit "addr")key ->QcP.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge RM key Key Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yak u bs pl rows n bo arr tx log builder msg fence first).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(All:R t/\QcP.account_snapshot s t bs tx).
2:{ exact(proj2 All). }
refine(YMw input ctxt initial k(Yh guestFn_get_account)s s t ret(fun u=>R u/\QcP.account_snapshot s u bs tx)D Visit(reached_root _ _)(conj RM(Yjc s bs tx))_ _ _ _ Run).
- intros u v E(A&B);exact(conj(Ycu u v _ _ _ _ _ _ _ _ _ _ _ _ E A) (Yej s u v bs tx E B)).
- intros u((hp&_&_&_&H&Al&Hi&B&T&Fm&Mf&End&_) &_).
exists hp;split;[exact H|split;[exact Al|lia]].
- intros u v hp next(A&Snap)Fr.
split;[exact(YIP u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|].
destruct Fr as[H _ _ _ _ _ Dom Byte Keep].
refine(Ych s u v bs tx Snap(Y1A u v bs pl rows n bo arr tx log builder msg fence first owns A(fun _ _ W=>W)Dom Byte _)).
intros top addr Ptr _ End _ _;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact(Keep addr End).
- intros en last v At Fr Ad(A&Snap)Opt.
assert(Witness:forall x y rv,reached(Yh guestFn_get_account)s after_block_read x ->R x ->evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->R y/\QcP.account_snapshot x y bs tx).
{ intros x y rv AtW Rm Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(YWi input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)|].
refine(Y1A x y bs pl rows n bo arr tx log builder msg fence first owns Rm(fun _ _ W=>W)Dom Be _).
intros top addr Ptr Low End _ _;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact(Keep addr Low End). }
destruct Key as[(Kp&Kb)|Resident].
2:{ refine(Y8D bs pl rows n bo arr tx log builder msg fence first _ s Ms(fun z=>QcP.account_snapshot s z bs tx)_ _ _ _ en last key v At A(YoZ s en tx 8 20 key Fr(proj1 Resident)) (YoZ s en bs 72 20 key Fr(proj2 Resident)) (Ad key Ka)Opt Snap).
- intros x y _ E Old;exact(Yej s x y bs tx E Old).
- intros x y addr Rx _ Mx _ Bind Write Old.
exact(Ych s x y bs tx Old(YiRu x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" addr Rx(or_introl eq_refl)Mx Bind Write)).
- intros x y addr rv Rx _ Mx B Bind Write Old.
exact(Ych s x y bs tx Old(YiRw x y bs pl rows n bo arr tx log builder msg fence first addr rv Rx(or_intror B)Mx Bind Write)).
- intros x y rv W Q E Old;destruct(Witness x y rv W Q E)as(Ry&Sxy).
exact(conj Ry(Ych s x y bs tx Old Sxy)). }
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(Yi7 s en bs key Fr Kb)as Block.
split.
+exact(Yf4R _ s en last key v bs pl rows n bo arr tx log builder msg fence first Ms At A Phase Block(Ad key Ka) (fun x y rv W Q E=>proj1(Witness x y rv W Q E))Opt).
+exact(Ych s en last bs tx Snap(YiRy _ s en last key v bs pl rows n bo arr tx log builder msg fence first Ms At A Phase Block(Ad key Ka) (fun x y rv W Q E=>proj2(Witness x y rv W Q E))Opt)).
Qed.
Theorem YiRz input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->forall key,Ycp bs tx msg fence first s key ->Ya s(strlit "addr")key ->QcP.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge Ix key Key Ka.
refine(YVO input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Run Time Sponge(proj1 Ix)key _ Ka).
destruct(YwL bs tx msg fence first s key Key(proj2(proj2 Ix)))as[Sep|Resident];[left|now right].
assert(Mode:Yet s bs tx key).
{ destruct Sep as[Lo|Hi];[exact(Yp0 s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
exact(Ygo s bs tx key(proj2(proj2 Ix))Mode).
Qed.
End QPD.
Module QcTt.
Import Qra QcP QcTs.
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
Import ListNotations.
Import QaD Qbcw Qbd1 Qbcz Qbd2 Qbd3 Qbnw QyT QbZ Qbd7 QeK QbdB Qbd6 QEU QbA7 Qas QT QU QO1 Qan Qah QaE Qf8 QrE QQ QbF Qac Qai QJ QbR QgY Qab QlZ Qfb QoQ Qnu QY QN QsA QG Qae Qd4 Qc1.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).
Theorem YiS0 sel ws kb main sys input ctxt s0 k(s t:S)sp key ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC start))YaF) ->reached QG.entry_call start main sys ->reached main sys deploy_checks s ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Yfp s bs 72 20 key ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YcU cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros D start builder Origin Sys Visit Work Before After U P Run Low Sp Floor Sponge Key Bk Ix Seed.
pose proof(reached_trans _ _ _ _ _ _ Sys Visit)as At.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgaQ _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ split;[|exact(Yej s s t bs tx Eq(Yjc s bs tx))]. exact(pinned_frame cacheTag s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Seed). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycu s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf4f x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)as(G&hp&H&Fit).
pose proof(YoZ s x bs 72 20 key Ex Bk)as Bx.
pose proof(Yga0 x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark(Yfg s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(reached_trans _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct Work as(Front&_&_&nib&Nib&Below).
pose proof(eq_trans(Origin _ a(reached_trans _ _ _ _ _ _ Visit Ra))Nib)as Now.
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name Yx7 ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold Yx7;cbn[List.map List.In];tauto]. }
assert(Ha:Yn a hp)by(change(Yn(Yj a)hp);rewrite Ea;exact H).
pose proof(Ya7 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2&os&fs&warm2&HH&Align&Hi&BT&TF&FM&MF&Fh&_).
unfold Yn in H,HH;rewrite H in HH;injection HH as<-.
destruct(pinned_frame cacheTag s x bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Ex Seed)as(RT&item&address&items& (Placed&Prefix) &Gaps&Loc&High&Rows&Sep).
destruct(Yk9 x ws bs item(proj1 Prefix)Placed)as(LowWs&Top).
assert(Mid:YcU cacheTag y bs pl rows n bo arr tx log buf msg fence first ws kb sel).
{ split.
- set(O:=YS bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/sel b len).
pose proof(Yi6 x bs tx msg fence first O sel R RT)as Joined.
destruct(YgZw x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark Both Joined ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity))as(Y&_).
exact(YeA y bs tx msg fence first sel Both Y(fun _ _ I=>or_intror I)).
- exists item,address,items;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+apply(Yhg x y ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros cell A;apply(Ygyz ws x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark LowWs Top cell);lia.
+exact(YgZz x y key r bs pl rows n bo arr tx log builder msg fence first ws item kb Mx R Bx Kx Mark Prefix).
+exact(Yga3 x y key r bs pl rows n bo arr tx log builder msg fence first first(n2w 0)address(YpT tx cacheTag)items Mx R Bx Kx Mark Before After Rows). }
destruct(YgaH input ctxt s0 k a b lower ws hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)Front Now Below Read Floor(N.le_refl _)Spa)as(stop&Out).
destruct Out as[H0 H1 Al0 Span Keys Dom Byte Keep _].
split.
2:{ pose proof(Ych s x y bs tx(Yej s s x bs tx Ex(Yjc s bs tx)) (YiRw x y bs pl rows n bo arr tx log builder msg fence first key r R(or_intror Bx)Mx Kx Mark))as Sy.
exact(Yej s b t bs tx Et(Ych s a b bs tx(Yej s y a bs tx Ea Sy) (YiRh cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb sel a b hp(pinned_frame cacheTag y a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Mid)H0 Dom Byte Keep))). }
apply(pinned_frame cacheTag b t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Et).
refine(YGn cacheTag a b hp stop bs pl rows n bo arr tx log buf msg fence first ws kb sel H0 H1 Al0 Span Dom Byte _ Before After Keep(pinned_frame cacheTag y a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Ea Mid)).
intros name N;apply Keys;unfold Yga8;cbn[List.map List.In]in N|-*;tauto.
Qed.
End TrackCache.
End QcTt.
Module Qy3.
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
Import QlK Qfa Qbf Qxd Qas QBV Qgu QT QpT Qa4 QU Q2L Qap QaO QaK Qcf Q7k QaE QV1 QCM Qbo QpI QbOP Qj7 Qs4 QAB QQ QvE Qka Qac Q3r Qaq QbK Qaj Q1j QcRU QcRW Q68 Qfb Qsv QoQ Qmx Qfz QN SiteTracker QMy Qae Qak QaA Qad.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma YiS1:forallb(fun k=>forallb(preserves_key k 7)Y5d)Yr3=true.
Proof. vm_compute;reflexivity. Qed.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log buf msg fence first ws kb:word 64)(X:word 64->N->Prop).
Let builder:=BuilderKeyBuffer buf.
Local Abbreviation Live:=(YsK a e o ev rec bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Bundle:=(fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X).
Definition Yrg(x:S):=Live x/\Bundle x/\account_snapshot a x bs tx.
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma YiS2(x z:S):YH ev ->w2n rec+104<=w2n ev ->globals z=globals x ->memaddrs z=memaddrs x ->be z=be x -> (forall q,(forall i,List.In i(184::Ykg) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->Yrg x ->qbb o ev rec z ->Yrg z.
Proof.
intros Fr Gap G D B Keep(L&Ix&Snap)Iz.
split;[exact(YiL4 a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap G D B Keep L Iz)|].
split.
2:{ refine(Ych a x z bs tx Snap(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z Ix D B _)).
intros q H;apply Keep;intros i I;apply Yrv;[exact Fr|cbn[Ykg List.In]in I;intuition lia|lia]. }
refine(YtI cacheTag x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After(conj G(conj D(conj B _)))Ix).
intros q H;apply Keep;intros i I;apply Yrv;[exact Fr|cbn[Ykg List.In]in I;intuition lia|lia].
Qed.
Lemma YiS3(x z:S):YH ev ->w2n rec+104<=w2n ev ->Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Yrg x ->Yrg z.
Proof.
intros Fr Gap E D B L.
exact(YiS2 x z Fr Gap(f_equal snd E:globals z=globals x)D B(fun q _=>f_equal(fun m=>m q)(f_equal fst E:memory z=memory x))L(YqP o x z ev rec E(proj1(proj1 L)))).
Qed.
Lemma YiS4(x z:S)dst val r:YH ev ->w2n rec+104<=w2n ev ->YwN[64;72;184]dst val=true ->Yrg x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaX r ->Yrg z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1(proj1 L))as Ix.
pose proof(YfyB x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev ptr w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
refine(YiS2 x z Fe Gap(proj2(Ybr _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In Ykg]in In|-*;tauto.
Qed.
Lemma YiS5(x z:S)r:mapped x ->YH ev ->w2n rec+104<=w2n ev ->Yrg x ->evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaX r ->Yrg z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(YfyA x z o ev rec r Mx Fe Gap(proj1(proj1 L))Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1(proj1(proj1 L))))as Sx.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YEX HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YBJ _(Yn9 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:QaA.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbP _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9C entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(YiS2 x y Fe Gap G D B _ L Iz)end.
intros q Free;apply Keep;intros i I;apply Free;cbn[Ykg List.In]in I|-*;tauto.
Qed.
Lemma YiS6 root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev -> (f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund") ->YJ site f args ->YcR root h Yrg site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1 L))as Ix.
pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Free:forall q,(forall i,List.In i(184::Ykg) ->q<>(ev+n2w i)%w) ->forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[Ykg List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(Yfy9 root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiS2 x z Fr Gap(YfYJ c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YHt c z ev _ YbOb r(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked)) (proj2(proj2 state_charge_writes_checked))charge_cw Run q(Free q H)).
- pose proof(Yfxw root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YfYI Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiS2 x z Fr Gap(YfYK c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YHt c z ev _[strlit "min"]r(proj1 Mx) (proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked)) (proj2(proj2 credit_writes_checked))credit_cw Run q(Free q H)).
Qed.
Lemma YiS7 root(h:S)site f args:mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcN f=true ->YJ site f args ->YcR root h Yrg site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At(L&BundleX&Snap)Enter Run Flow.
split;[exact(YiL9 a e o ev rec bs pl rows n bo arr tx log builder msg fence first root h site f args M Fr Gap Check Here x p ls rt r z At L Enter Run Flow)|].
pose proof(proj1(proj1(proj1 L)))as Sx.
destruct(YDF root h x ev rec M Fr site f args Check Here x p ls rt r z At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof BundleX as((hp&_&_&_&Ptr&Al&Max&_) &_).
assert(Pt:Yn z hp).
{ unfold Yn;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact Ptr. }
split.
2:{ refine(Ych a x z bs tx Snap(YiRh cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X x z hp BundleX Ptr D B _)).
intros q _ End;apply Low;change(w2n Yy)with scratchStart in Max;lia. }
refine(YGn cacheTag x z hp hp bs pl rows n bo arr tx log buf msg fence first ws kb X Ptr Pt Al(conj(N.le_refl _)Max)D B _ Before After _ BundleX).
- intros key I.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&_&Found&_);rewrite(proj1 Mx)in Found.
exact(YbM key 7 f((proj1(forallb_forall _ _))((proj1(forallb_forall _ _))YiS1 key I)f(YCc f Check))vs p ls rt Found(set_locals ls(dec_clock x))z r(proj1 Mx)Run).
- intros q _ End;apply Low;change(w2n Yy)with scratchStart in Max;lia.
Qed.
Lemma YiS8(s t:S)stmt r writers:Yjk YGL(YC3 writers)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yrg s -> (forall site f args,writers f=true ->YJ site f args ->Yhc stmt s Yrg site f args) ->evaluate(stmt,s)=(r,t) ->YaX r ->Yrg t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>YiS3 x z Fe Gap)as T.
refine(YEx stmt s Yrg(fun p=>YGL p||arithmetic_read_only(arithmetic_reader 5)p) (YFY(YC3 writers))M(fun x z _=>T x z)_ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Y8 _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(T x z(YdJ _(Yb3 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold YGL in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfYA in Rc;subst q.
exact(YiS5 x z r0 Mx Fe Gap Full Body Fl).
+destruct q;try discriminate Sp.
exact(YiS4 x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply Ytz;exact(reader_invocation stmt s Yrg f Ar T M site args Here). }
unfold YC3 in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+apply Ytz.
exact(YiS7 stmt s site f args M Fe Gap Stack Here).
+apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytz;exact(reader_invocation stmt s Yrg _ Ar T M site args Here).
+apply bool_decide_spec in Cg;apply Ytz.
exact(YiS6 stmt s site f args M Fe Gap(or_introl Cg)Here).
+apply bool_decide_spec in Credit;apply Ytz.
exact(YiS6 stmt s site f args M Fe Gap(or_intror Credit)Here).
+exact(Writers site f args Wr Here).
Qed.
End LocalWrite.
End TrackCache.
End Qy3.
Module QcTu.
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
Import QaD Qbcd Qc7 QT QU Qan Qah QS3 QQ QbF QtJ Qnz Qac Qai QJ QJE QcTs QcTq QcP Qnu QY QaJ QQ6 QN QG QaT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiS9 input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account_optional)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account_optional,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->w2n YG<=w2n bs ->Yak s bs pl rows n bo arr tx log builder msg fence first ->forall key,(account_key_phase true s tx key/\ Yfv s bs key \/Yfp s tx 8 20 key/\Yfp s bs 72 20 key) ->Ya s(strlit "addr")key ->Yak t bs pl rows n bo arr tx log builder msg fence first/\ QcP.account_snapshot s t bs tx.
Proof.
intros D start Visit U P Run Time Sponge RM key Mode Ka.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
set(R:=fun u:state 64 HostMemory.HostMemory=>Yak u bs pl rows n bo arr tx log builder msg fence first).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
assert(Witness:forall x y rv,reached(Yh guestFn_get_account_optional)s after_block_read x ->R x ->evaluate(after_block_read,x)=(Some(panSem.Return rv),y) ->R y/\QcP.account_snapshot x y bs tx).
{ intros x y rv AtW Rm Read.
pose proof(QY.reached_trans _ _ _ _ _ _ Visit AtW)as Where.
destruct(indexed_witness_nibble_order input ctxt initial k x D Where)as(bs' &nib&B&Nib&Before).
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
rewrite Bs in B;injection B as<-.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k x y lower bs hp nib rv D Where U P ltac:(lia)H Al ltac:(lia)Sponge Nib Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
split;[exact(YWi input ctxt initial k x y lower bs pl rows n bo arr tx log builder msg fence first nib rv D Where U P ltac:(lia)Rm Sponge Nib Before Read)|].
refine(Y1A x y bs pl rows n bo arr tx log builder msg fence first owns Rm(fun _ _ W=>W)Dom Be _).
intros top addr Ptr Low End _ _;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-;exact(Keep addr Low End). }
destruct Mode as[(Phase&Block)|(Tx&Bl)].
- split.
+exact(Yf4R _ s s t key ret bs pl rows n bo arr tx log builder msg fence first Ms(reached_root _ _)RM Phase Block Ka(fun x y rv W Q E=>proj1(Witness x y rv W Q E))Run).
+exact(YiRy _ s s t key ret bs pl rows n bo arr tx log builder msg fence first Ms(reached_root _ _)RM Phase Block Ka(fun x y rv W Q E=>proj2(Witness x y rv W Q E))Run).
- refine(Y8D bs pl rows n bo arr tx log builder msg fence first _ s Ms(fun z=>QcP.account_snapshot s z bs tx)_ _ _ _ s t key ret(reached_root _ _)RM Tx Bl Ka Run(Yjc s bs tx)).
+intros x y _ E Old;exact(Yej s x y bs tx E Old).
+intros x y addr Rx _ Mx _ Bind Write Old.
exact(Ych s x y bs tx Old(YiRu x y bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" addr Rx(or_introl eq_refl)Mx Bind Write)).
+intros x y addr rv Rx _ Mx B Bind Write Old.
exact(Ych s x y bs tx Old(YiRw x y bs pl rows n bo arr tx log builder msg fence first addr rv Rx(or_intror B)Mx Bind Write)).
+intros x y rv W Q E Old;destruct(Witness x y rv W Q E)as(Ry&Sxy).
exact(conj Ry(Ych s x y bs tx Old Sxy)).
Qed.
End QcTu.
Module QcTv.
Import QcP QPD QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qbt Q7y QWa QEb Qbgd Qdl Qas QT Qkq Q2L QcMr QoG Qan QaF QbQ Qap Qbl QaG Qah QaE Qf8 Qbo Qsl QQ Qba QtJ Qnz Qac Qw7 Qai Qaq QJ QbR QcOd Qy3 Q1j QP0 QcPe QlZ Qfz Qnu QY QN SiteTracker QG Qak.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Lemma YiSA sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YF h ev ->empty_word h ->Yd5 h bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yaj bs tx ->YJ site(strlit "get_account")args ->Yhc(before_mark gc_m1 Yby)h(Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "get_account")args.
Proof.
intros Decl start builder Work Before After U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route(L&Seed&Snap)Enter Body Fl.
split;[exact(YiKq input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args Decl U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(_&_&_&Index&_).
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Yi90 h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgjF h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi91 h x ev Fr Clear)as Outer.
destruct(YCl h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ymd bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(Ysk a u h x z gc_m1 Yby site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YpA(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as Into.
pose proof(YiX x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Ymd bs tx msg fence first h c addr(YvD h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(pinned_frame cacheTag x c bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 Decl)|exact(YQ guestAst _ s0 Decl)]).
assert(Mode:account_key_phase true c tx addr/\ Yfv c bs addr \/Yfp c tx 8 20 addr/\Yfp c bs 72 20 addr).
{ destruct(YwL bs tx msg fence first c addr Kc(proj2(proj2 Ic)))as[SepKey|New];[left|now right].
apply(Ygo c bs tx addr(proj2(proj2 Ic))).
destruct SepKey as[KeyLow|UpperKey];[exact(Yp0 c bs pl rows n bo arr tx log builder msg fence first addr Ic KeyLow)|now left]. }
destruct(YiRp input ctxt s0 k lower a c z bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(YpT tx cacheTag)items addr rv ws item kb Decl M0 Site Rp U P(conj Place Rows)Before After Floor Work Mode Addr Body Lz)as(Post&Next).
split.
2:{ exact(Ych a x z bs tx Snap(Ych x c z bs tx(Yej x x c bs tx eq_refl(Yjc x bs tx)) (YVO input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first Decl Into U P Body Lz Floor(proj1 Ic)addr Mode Addr))). }
split.
+exact(proj1(YiGO sel input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first Decl Into U P Body Lz Floor addr(YwL bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic sel RT)).
+exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma YiSB sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcA bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yaj bs tx ->Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->evaluate(before_mark gc_m1 Yby,h)=(r,t) ->YaX r ->Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel t.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(YiS8 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h t _ r YWW(proj1 Y48)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold YWW in Name;apply bool_decide_spec in Name;subst f.
destruct(proj1 L)as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(YiSA sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first site args D Work Before After U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End TrackCache.
End QcTv.
Module QcTw.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qdl QcA Quw Qji QBV Qkq Q2L Qan QaF Qap Qbl QaE QaV QCw Qbo QaM QQ Qba Qac Qai Qaq QJ QbR Qab Qaj QcOd Qy3 QcTv Q68 Qfz QN QG QSe.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import SourceSemantics Parameters.
Import extra.
Import SourceAllocation.
Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(buf msg fence first ws kb:word 64)(sel:word 64->N->Prop).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Abbreviation Live:=(Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel).
Lemma creation_registered_stage(en:S)p mark c yes b(s t:S)r arm:mapped en ->YH ev ->w2n rec+104<=w2n ev ->prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) -> (forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaX v ->Live y) ->Yjk YGL(YC3 arm)yes=true -> (forall u,reached Yby en yes u ->forall site f args,arm f=true ->YJ site f args ->Yhc yes u Live site f args) ->reached Yby en p s ->evaluate(p,s)=(r,t) ->Yah r ->Live t \/exists m last,reached Yby en b m/\Live m/\evaluate(b,m)=(r,last) /\Yj t=Yj last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\ reached Yby en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(Yhh _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YDG _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaX r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YI _ _ _ _ Exec Ms)as Mp.
refine(YiS3 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After pre u Fr Gap(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))), (reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaX v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YiS8 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap Iu(ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test)) (conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YiS3 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.
Lemma YiSC sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcA bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yaj bs tx ->Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h ->evaluate(Yby,h)=(r,t) ->Yah r ->let P:=Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in P t \/exists m last,reached Yby h Ygg m/\P m/\evaluate(Ygg,m)=(r,last) /\Yj t=Yj last.
Proof.
intros D start Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
refine(creation_registered_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h _ _ _ _ _ h t r(fun _=>false)M Fr Gap C1 _(proj1(proj2 Y48))_(reached_root _ _)Run Flow).
- intros y v;exact(YiSB cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first y v D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.
Lemma YiSD sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->YH ev ->w2n rec+104<=w2n ev ->YcA bs tx msg fence first h ev ->w2n YG<=w2n bs ->Yaj bs tx ->Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h -> (forall m,reached Yby h Ygg m ->Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel m ->forall site f args,YI7 f=true ->YJ site f args ->Yhc(before_mark gc_m2 Ygg)m(Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site f args) -> (forall x,reached Yby h gc_col x ->forall site args,YJ site(strlit "increment_nonce")args ->Yhc gc_col x(Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->evaluate(Yby,h)=(r,t) ->Yah r ->let P:=Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in P t \/exists m last,reached Yby h YcK m/\P m/\evaluate(YcK,m)=(r,last) /\Yj t=Yj last.
Proof.
intros D start Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(YiSC sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct Y48 as(_&_&K&J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 Ygg,m)=(v,y) ->YaX v ->Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel y).
{ intros y v;exact(YiS8 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After m y _ v YI7 K(path_mapped _ _ _ _ M Visit)Fr Gap Im(Reads m Visit Im)). }
destruct(creation_registered_stage a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After h _ _ _ _ _ m last r YNK M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold YNK in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here))Visit Rest Flow)as[Done|(y&z&Hit&Iy&Body&Final)].
- left;exact(YiS3 cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After last t Fr Gap(f_equal(@Yx HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End TrackCache.
End QcTw.
Module QcTx.
Import QcP QcTp QaT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import ListNotations.
Import QaD Qbt QSI QfZ QyT QbZ QbOE QEU Qas QZ QT QU Qkq Q7n QcM3 Q4t Qko Qap Qbl QaE Qf8 QrE Qsl QQ Qhl QYW Qbr Qkm Qaq Qab Qbhg Qy3 QcRT QcRS QlZ Qfb Qfz QjJ QN Qau Qat SiteTracker QaT Qae QcU.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiSE sel ws kb(s t:S)ev bs pl rows n bo arr tx log buf msg fence first ca:let builder:=BuilderKeyBuffer buf in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Yl s msg 152 ->YjZ s msg 152 ->Ya s(strlit "contract_address")ca ->Yci s bs tx msg fence first ca ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->evaluate(YsG,s)=(None,t) ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YcU cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel/\account_snapshot s t bs tx.
Proof.
intros builder Before After M Fr Ev Link Tr K Created I Run Seed.
pose proof(proj1(creation_warm_packet sel s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created I Run))as Pass.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&Al&Lim&_).
destruct(Tr hp Ptr)as(r&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycr s ev 168 M Fr);[lia|reflexivity]).
destruct(Y9O s t ev(Yo r)ca M K Ev(conj D(eq_trans Link Slot))Run)as(en&fin&rv&Entry&Exit&Names&Tab&Key&V&SetCall).
pose proof(Yfg s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm&Cache&Idx).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en msg 152=Word(Yo r))by(rewrite(f_equal(fun x=>Yl x msg 152)Entry:Yl en msg 152=Yl s msg 152);exact Slot).
assert(H:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
pose proof(Yh6 s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Yca s en bs tx msg fence first ca(Ya0 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(Yi5V en bs tx msg fence first ca hp r Ce SlotE H(proj1 Re))as Query.
pose proof(pinned_frame cacheTag s en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Entry Seed)as(_&item&address&inner& (Placed&Prefix) &Gaps&Loc&High&Rows&Sep).
split.
2:{ refine(Yej s fin t bs tx Exit(Ych s en fin bs tx(Yej s s en bs tx Entry(Yjc s bs tx))_)).
exact(YiRs en fin bs pl rows n bo arr tx log builder msg fence first true(Build_record_table 152 20 24 4) (Yo r)rv Rm(or_introl eq_refl)SlotE Me Tab(or_introl(ex_intro _ ca(ex_intro _(n2w 1)(conj Key(conj V SetCall)))))). }
apply(pinned_frame cacheTag fin t bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After Exit).
split.
- exact(YhE t fin _ _ _ _ _ sel(eq_sym Exit)(proj1(Pass sel(proj1 Seed)))).
- exists item,address,inner;refine(conj(conj _ _)(conj Gaps(conj Loc(conj High(conj _ Sep))))).
+destruct(Yk9 en ws bs item(proj1 Prefix)Placed)as(Low&Top).
destruct(Yi5W en fin bs tx msg fence first r hp ca(n2w 1)rv(YS bs pl rows n bo arr tx log builder fence first)ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)Me Rm(or_introl SlotE)Re H Query Tab Key V SetCall)as(_&Keep&_).
apply(Yhg en fin ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros q Bound End;apply(Keep(n2w 88)(w2n bs+80-88)q ltac:(left;left;do 5 right;auto));unfold Qau.YD;change(w2n(n2w 88:word 64))with 88;lia.
+exact(YgmU en fin ws item kb bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)r hp ca(n2w 1)rv Prefix(or_introl eq_refl)SlotE Re H Al Lim Query Me Tab Key V SetCall).
+exact(YfxB en fin bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(YpT tx cacheTag)inner r hp ca(n2w 1)rv Me After Rows(or_introl SlotE)Re H(or_intror Query)Tab Key V SetCall).
Qed.
Lemma YiSF sel ws kb(a e o s:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:let builder:=BuilderKeyBuffer buf in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yl s ev 168=Yl s msg 152 ->YjZ s msg 152 ->Ya s(strlit "contract_address")ca ->Yci s bs tx msg fence first ca ->YJ site(strlit "warm_address")args ->Yhc(before_mark gc_m2 Ygg)s(Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "warm_address")args.
Proof.
intros builder Before After M Fr Gap Link Tr K Created Here x p ls rt r z Route(L&Seed&Snap)Enter Body Fl.
split;[exact(YiL3 a e o s ev rec bs pl rows n bo arr tx log builder msg fence first ca site args M Fr Gap Link Tr K Created Here x p ls rt r z Route L Enter Body Fl)|].
destruct L as(Ix&Quiet&Words&Idx&Pack).
assert(E:x=s/\args=QSI.YnJ).
{ change(lreach(Seq YsG YSu)s site x)in Route.
destruct(YdW _ _ _ _ _ Route)as[[->_]|[L|(u&_&L)]];[contradiction Here| |].
- destruct(YeOY _ _ _ _ _ _ L)as[[-> ->]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(Yfj _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
exact(Y2F(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(YiL2 s z p ls rt rv M Enter Body)as(t&Run&Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(YiSE sel ws kb s t ev bs pl rows n bo arr tx log buf msg fence first ca Before After M Fr Ev Link Tr K Created Idx Run Seed)as(Pin&Step).
exact(conj(pinned_frame cacheTag t z bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After(eq_sym Exit)Pin) (Yej a t z bs tx(eq_sym Exit)(Ych a s t bs tx Snap Step))).
Qed.
End TrackCache.
End QcTx.
Module Qll.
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
Import QYN QAC QMm QyT QVT QFa Qas QT Qvo Qap QaE Qbc QJ Qab QN Qat SiteTracker Qae.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi dispatcher guestAst.
Section Layout.
Context {F:Type}(s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Context(ws:word 64)(item:table_instance)(L:list table_instance).
Definition Yut(x:state 64 F):=YbN x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\ YoV x ws item kb bs pl rows n bo arr tx log builder msg fence first.
Local Abbreviation Step:=Yut.
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Lemma YTY(x y:state 64 F):YlR x y ->Step x ->Step y.
Proof.
intros(G&D&B&W) (Rows&Place&Cache).
split.
- pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&A&Max&_) &_) &_).
refine(YxN x y hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows _ _ Before After).
+constructor;[exact H|unfold Yn;rewrite G;exact H|exact A|exact(conj(N.le_refl _)Max)|now rewrite G|now rewrite G|exact D|exact B|].
intros a End;apply W;change(w2n hp<=scratchStart)in Max;lia.
+intros;now rewrite G.
- split.
2:refine(YzN ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ D B W Cache);intros;now rewrite G.
refine(Yhg x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
pose proof Cache as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max;intros;apply W;lia.
Qed.
Lemma YDS(x y:state 64 F):Yj y=Yj x ->Step x ->Step y.
Proof.
intros Eq;apply YTY;apply(Yfey x x y Eq);repeat split;intros;reflexivity.
Qed.
End Layout.
End Qll.
Module QcTy.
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
Import Qbt Qbf QSI QfZ QbZ Q9M Qas QT QU Qkq Q2L Q75 Q7K Q7n Q4t QoG Qko Qan QaF Qap Qbl Qah QaE Qf8 QaV QrE Qsl QQ QbF Qac Qai Qkm Qaq QJ QbR Qab QcRZ QcRR Qy3 QcTw QcTx Qll QQN QlZ Qfz QjJ QY QN Qkc SiteTracker QG.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation opcode:=(Yh guestFn_op_selfdestruct).
Theorem created_alive_rows_placed input ctxt s0 k sys(en z o:S)ret lower kb bs pl rows n bo arr tx log buf address msg fence first lo target ws item items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in let builder:=BuilderKeyBuffer buf in let C:=@Yut HostMemory.HostMemory bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_is_account_alive)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->C en ->evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->C z/\account_snapshot en z bs tx.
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
destruct(YlJ x bs tx msg fence first target(Yca en x _ _ _ _ _ _(Ya0 en x _ _ _ _ _ eq_refl)Mode)(proj2(proj2 I)))as(Kp&Kb).
destruct(YiS9 input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge(proj1 I)target(or_intror(conj Kp Kb))eq_refl)as(Ry&Sxy).
assert(Mid:C y).
{ destruct(YDS bs pl rows n bo arr tx log buf address msg fence first lo kb ws item items Before After en x eq_refl Live)as(Rows&Place&Cache).
split.
- exact(YgZL input ctxt s0 k x y _ lower bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items D(reached_trans _ _ _ _ _ _ Sys At)U P B ltac:(lia)Sponge Before After target Kp Kb eq_refl Rows).
- exact(YiRo input ctxt s0 k sys x y _ lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys At U P B ltac:(lia)Layout Sponge target(or_intror(conj Kp Kb))eq_refl Cache Place). }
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
Lemma YiSG sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Ygg s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y2X s ev bs tx msg fence first ca ->YJ site(strlit "is_account_alive")args ->Yhc(before_mark gc_m2 Ygg)s(Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "is_account_alive")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle&Snap)Enter Body Fl.
split;[exact(YiLF input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Ysk a u s x z gc_m2 Ygg site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YsG YSu)s site x)in Route.
destruct(YdW _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Yfj _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QSI.YnJ Y6V)w site x)in L.
destruct(Yfy _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(Yfj _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(YZV s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yip(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(Yfg w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca w en bs tx msg fence first ca(Ya0 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yft w ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
destruct(YiL1(fun _ _=>True)input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass&High).
destruct(pinned_frame cacheTag w en bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Bundle)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
destruct(created_alive_rows_placed input ctxt s0 k a en z e rv lower kb bs pl rows n bo arr tx log buf address msg fence first(YpT tx cacheTag)ca ws item items D Site Rp U P Lz Floor Before After Work Index Addr Cx(conj Rows Place)Body)as((Next&Post) &Step).
split;[|exact(Ych a w z bs tx Snap(Ych w en z bs tx(Yej w w en bs tx eq_refl(Yjc w bs tx))Step))].
split;[exact(proj1(Pass sel RT))|].
exists item,address,items;exact(conj Post(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Lemma YiSH sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y0n h ev bs tx msg fence first ->Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->YjZ h msg 152 ->Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h -> (forall m,reached Yby h Ygg m ->Y2X m ev bs tx msg fence first ca ->Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel m ->forall site args,YJ site(strlit "account_deployable")args ->Yhc(before_mark gc_m2 Ygg)m(Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args) -> (forall x,reached Yby h gc_col x ->forall site args,YJ site(strlit "increment_nonce")args ->Yhc gc_col x(Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->evaluate(Yby,h)=(r,t) ->Yah r ->let P:=Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in P t \/exists m last,reached Yby h YcK m/\P m/\evaluate(YcK,m)=(r,last) /\Yj t=Yj last.
Proof.
intros D start Work Before After U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_&_&_&Target&Floor&Order&_).
refine(YiSD cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first t r D Work Before After U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(Yi96 input ctxt s0 k lower a u h m ev bs tx msg fence first D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold YI7 in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&Link&T&Arg&C&_).
exact(YiSF cacheTag sel ws kb a e o m ev rec bs pl rows n bo arr tx log buf msg fence first ca site args Before After Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(YiSG sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args D Work Before After U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End TrackCache.
End QcTy.
Module QcTz.
Import QPD Qra QcP.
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
Import Qbt Qbcb Qbae QSI QfZ Qbcw QbZ Qas QT QU Qkq QcMC QcMJ Q75 Q7K Q7n Q4t Qko Qan Qco QaF Qap QP6 Qbl QaG Qah QaE Qf8 QaV QrE Qsl QQ QbF Qba Qf2 Qac Qai Qbr Qkm Qaf Qaq QJ QbR Qab QcTt QcRa QcRd Qy3 QcTy QP0 QcPe QlZ Qfb Qbv Qfz Qfv Qnu QjJ QY QN Qkc SiteTracker QG.
Import Qd4 Qc1 QO1.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Lemma deploy_entry:Yh guestFn_account_deployable=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.
Theorem deploy_snapshot sel ws kb main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC start))YaF) ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yaj bs tx ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->YcU cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel/\QcP.account_snapshot en z bs tx.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
pose proof(reached_trans _ _ _ _ _ _ Sys Sub)as Visit.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run,Sub.
destruct(Yfw _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.
pose proof(Ya7 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yca en e bs tx msg fence first target(Ya0 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi6k input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value D Root U P(Yfg en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(Yfg mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yca e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YVb mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
pose proof(YK9 e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya7 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
pose proof(Yfg en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(YlJ e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx&Bl).
destruct(pinned_frame cacheTag en e bs pl rows n bo arr tx log buf msg fence first ws kb sel Before After eq_refl Seed)as(RT&item&address&items&Place&Gap0&Loc&Above&Rows&Sep).
destruct(Y8H input ctxt s0 k lower main sys e mid bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(YpT tx cacheTag)items target value ws item kb D Origin Map Sys(reached_trans _ _ _ _ _ _ Sub ReadSite)U P(conj Place Rows)Before After Sponge Work(or_intror(conj Tx Bl))eq_refl Get ltac:(lia))as(Placed&Next).
pose proof(YiGO sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie)as P1.
assert(Px:YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb sel).
2:{ destruct(YiS0 cacheTag sel ws kb main sys input ctxt s0 k x last sp target ret lower bs pl rows n bo arr tx log buf msg fence first D Origin Sys(reached_trans _ _ _ _ _ _ Sub Post)Work Before After U P Tail ltac:(lia)Sx Floor Sponge Key(YoZ mid x _ _ _ _ eq_refl Bk)Ixx Px)as(Last&Snap).
split;[exact(pinned_frame cacheTag last z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Frame Last)|].
pose proof(YVO input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first D Root U P Get ltac:(lia)Sponge(proj1 Ie)target(or_intror(conj Tx Bl))eq_refl)as Read.
exact(Yej en last z bs tx Frame(Ych en x last bs tx(Yej en mid x bs tx eq_refl(Ych en e mid bs tx(Yej en en e bs tx eq_refl(Yjc en bs tx))Read))Snap)). }
apply(pinned_frame cacheTag mid x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl).
split;[exact(proj1(P1 sel RT))|].
exists item,address,items;exact(conj Placed(conj Gap0(conj Loc(conj Above(conj Next Sep))))).
Qed.
Theorem YiSI sel ws kb main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC start))YaF) ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yaj bs tx ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->YcU cacheTag en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YcU cacheTag z bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D start builder Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed.
exact(proj1(deploy_snapshot sel ws kb main sys input ctxt s0 k en z sp target ret lower bs pl rows n bo arr tx log buf msg fence first D Origin Sys Sub Work Before After U P Run Low Sp Floor Sponge Order Addr Created Ix Seed)).
Qed.
Lemma YiSJ sel ws kb input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca site args:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Ygg s ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y2X s ev bs tx msg fence first ca ->YJ site(strlit "account_deployable")args ->Yhc(before_mark gc_m2 Ygg)s(Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "account_deployable")args.
Proof.
intros D start builder Work Before After U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(L0&Bundle&Snap)Enter Body Fl.
split;[exact(YiLL input ctxt s0 k lower a u s o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args D U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route L0 Enter Body Fl)|].
destruct L0 as(Ix0&Quiet&Words&Ix&Pack).
pose proof(Y8 _ _ _ _ Route)as At.
destruct(Ysk a u s x z gc_m2 Ygg site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Route))as Mx.
change(lreach(Seq YsG YSu)s site x)in Route.
destruct(YdW _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(Yfj _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QSI.YnJ Y6V)w site x)in L.
destruct(Yfy _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite YgYy,YgZ2 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(YZV s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YF w ev).
{ destruct(Y9O s w ev(load_table(memory s)ev 168)ca M K0 Ev(conj(Ycr s ev 168 M Fr ltac:(lia)eq_refl)(Ybx s ev 168))Warm)as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals w=globals endw), (YXd en endw _(proj1 Me)RunW _(or_introl eq_refl)), (f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiLH input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca D U P(reached_trans _ _ _ _ _ _ Site Hit)(YI _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YI _ _ _ _ Call(YI _ _ _ _ Warm M)).
destruct(Yi6C ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiLI q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QSI.YnJ extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yfg x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yca x en bs tx msg fence first ca(Ya0 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(reached_trans _ _ _ _ _ _ Site Rp)as V.
destruct(Yft x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(deploy_snapshot sel ws kb Yz a input ctxt s0 k en z sp ca rv lower bs pl rows n bo arr tx log buf msg fence first D(fun p u=>Y22 input ctxt s0 k a p u D Site)Site Rp Work Before After U P Body Lz Sp Lo Floor Order Addr Cx Index(pinned_frame cacheTag x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Bundle))as(Pin&Step).
exact(conj Pin(Ych a x z bs tx Snap(Ych x en z bs tx(Yej x x en bs tx eq_refl(Yjc x bs tx))Step))).
Qed.
Lemma YiSK sel ws kb input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log buf msg fence first ca t r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->reached Yz a Yby h ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->mapped h ->w2n rec+104<=w2n ev ->Y0n h ev bs tx msg fence first ->Ya h(strlit "contract_address")ca ->Yci h bs tx msg fence first ca ->YjZ h msg 152 ->Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel h -> (forall x,reached Yby h gc_col x ->forall site args,YJ site(strlit "increment_nonce")args ->Yhc gc_col x(Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel)site(strlit "increment_nonce")args) ->evaluate(Yby,h)=(r,t) ->Yah r ->let P:=Yrg cacheTag a e o ev rec bs pl rows n bo arr tx log buf msg fence first ws kb sel in P t \/exists m last,reached Yby h YcK m/\P m/\evaluate(YcK,m)=(r,last) /\Yj t=Yj last.
Proof.
intros D start Work Before After U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_).
refine(YiSH cacheTag sel ws kb input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log buf msg fence first ca t r D Work Before After U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(YiSJ sel ws kb input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log buf msg fence first ca site args D Work Before After U P Site(reached_trans _ _ _ _ _ _ R At)DRun Low(path_mapped _ _ _ _ M At)Fr Gap Seed Here).
Qed.
End TrackCache.
End QcTz.
Module QcU0.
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
Import QfZ QblL QbmA Qbo3 QyT Qbfw QEU Qas QT QU QaE QQ QJ Qfb QN Qc5.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiSL(s t:S)bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:let builder:=BuilderKeyBuffer buf in mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->Yci s bs tx msg fence first addr ->evaluate(Yh guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->YcU cacheTag s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->YcU cacheTag t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder M Before After I A K Run(R&item&address&L& (Placed&Cache) &Gap&J&High&Rows&Sep).
destruct(YQX s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run)as(_&Move&_).
split;[exact(Move sel R)|].
destruct(Yguw s t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(YpT tx cacheTag)L ws item kb addr ret M Before After I A K Rows Cache Run)as(Next&Post).
exists item,address,L;refine(conj(conj _ Post)(conj Gap(conj J(conj High(conj Next Sep))))).
pose proof(proj1(Yk9 s ws bs item(proj1 Cache)Placed))as Base.
apply(Yhg s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
intros cell Low Top;exact(YgzH s t bs pl rows n bo arr tx log builder msg fence first addr ret M I A K Run cell ltac:(lia)Top).
Qed.
End TrackCache.
End QcU0.
Module QWG.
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
Import QfZ Qdl Qas QT QU Qan Qa6 QaE Qf8 Qd4 QnT QQ Qba Qc1 Qai QJ QbR QcTo QcTz QcU0 QiM Qfb QoQ QN Qc5 QG Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiSM(x z:state 64 HostMemory.HostMemory)hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X:let builder:=BuilderKeyBuffer buf in Yn x hp ->Yn z stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->memaddrs z=memaddrs x ->be z=be x -> (forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap";strlit "ws";strlit "bs";strlit "ts"] ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory z a=memory x a) ->Yjw x bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros builder P T Al Span D B0 Keys Before After Mem Seed.
exact(proj1(YiQw bs pl rows n bo arr tx log buf msg fence first ws kb X x z Seed(fun stamp=>YGn stamp x z hp stop bs pl rows n bo arr tx log buf msg fence first ws kb X P T Al Span D B0 Keys Before After Mem))).
Qed.
Lemma YiSN(s t:S)bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel:let builder:=BuilderKeyBuffer buf in mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->Ya s(strlit "addr")addr ->Yci s bs tx msg fence first addr ->evaluate(Yh guestFn_mark_account_created,s)=(Some(panSem.Return ret),t) ->Yjw s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Yjw t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros builder M Before After I A K Run Seed.
exact(proj1(YiQw bs pl rows n bo arr tx log buf msg fence first ws kb sel s t Seed(fun stamp=>YiSL stamp s t bs pl rows n bo arr tx log buf msg fence first addr ret ws kb sel M Before After I A K Run))).
Qed.
Lemma YiSO sel ws kb input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log buf msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let builder:=BuilderKeyBuffer buf in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in let Key:=fun u:S=>Ycp bs tx msg fence first u ca in reached QG.entry_call boot Yev d ->reached Yev d(Yh guestFn_increment_nonce)s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->evaluate(Yh guestFn_increment_nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Yjw s bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Yjw t bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D boot builder Tables Key R T U P Map Tbl Addr Ke Jo Sp Run End Seed.
exact(proj1(YiQw bs pl rows n bo arr tx log buf msg fence first ws kb sel s t Seed(fun stamp=>YiRr stamp sel ws kb input ctxt initial k d s t ca lower bs pl rows n bo arr tx log buf msg fence first ret D R T U P Map Tbl Addr Ke Jo Sp Run End))).
Qed.
Lemma YiSP sel ws kb main sys input ctxt s0 k(en z:S)sp target ret lower bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in(forall p u,reached main sys p u ->FLOOKUP(globals u)YaF=FLOOKUP(globals(YcC start))YaF) ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_account_deployable)en ->Ya1 start ws ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->w2n YG<=w2n bs ->Yaj bs tx ->Ya en(strlit "addr")target ->Yci en bs tx msg fence first target ->Yd5 en bs pl rows n bo arr tx log builder msg fence first ->Yjw en bs pl rows n bo arr tx log buf msg fence first ws kb sel ->Yjw z bs pl rows n bo arr tx log buf msg fence first ws kb sel.
Proof.
intros D start builder Nib Src Reach Work B L U P Run Time Hp Low Front Order Addr Created Look Seed.
exact(proj1(YiQw bs pl rows n bo arr tx log buf msg fence first ws kb sel en z Seed(fun stamp=>YiSI stamp sel ws kb main sys input ctxt s0 k en z sp target ret lower bs pl rows n bo arr tx log buf msg fence first D Nib Src Reach Work B L U P Run Time Hp Low Front Order Addr Created Look))).
Qed.
End QWG.
Module QcU1.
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
Import Q8h QT QbJ QaE Qb7 Qab QlZ QcTm QIa QfJ Qfb QoQ QQa Qb0 QN Qby QiM.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Abbreviation T:=(state 64 HostMemory.HostMemory).
  Lemma YiSQ(head:T)bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yoy(Ydf head) ->YJF head ->Yjw head bs pl rows n bo arr tx log buf msg fence first ws kb X ->forall ev rec tail,YaC(Ydf head)ev rec tail ->Yf9 bs pl rows n bo arr tx log buf msg fence first(Ydf head) ((ev,rec)::tail).
Proof.
intros Before After Root Fields B ev rec tail Chain.
refine(YiPV(Ydf head)bs pl rows n bo arr tx log buf msg fence first((ev,rec)::tail)ws kb X(YiQx head(Ydf head)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl B)_).
intros p r I b len Alloc.
pose proof(Yi24 head b Root Fields ev rec tail Chain p r I b len Alloc);lia.
Qed.
Lemma YiSR(post launch en:T)hp bs pl rows n bo arr tx log buf msg fence first ws kb X:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->table_heap_frame post launch hp hp ->Yfni post launch ->Yj en=Yj launch ->Yjw post bs pl rows n bo arr tx log buf msg fence first ws kb X ->Yjw en bs pl rows n bo arr tx log buf msg fence first ws kb X.
Proof.
intros Before After Frame(Gl&_)In Old.
apply(YiQx launch en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After In).
refine(proj1(YiQw bs pl rows n bo arr tx log buf msg fence first ws kb X post launch Old _)).
intros tag Seed.
exact(YiRj tag post launch bs pl rows n bo arr tx log buf msg fence first ws kb X hp hp Before After Frame(fun k _=>f_equal(fun g=>FLOOKUP g k)Gl)Seed).
Qed.
End QcU1.
Module Qqy.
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
Import ListNotations.
Import QaD QcD Qju Qhe Qe5 Qas QzU Qb68 QaE QaH Qb7 Qb50 QJ Qd3 QcKs Qn6 QfI QfJ QaJ Q80 Qau Qat Qae Qcr Qfb.
Open Scope N_scope.
Local Opaque evaluate guestAst.
  Theorem YiSS {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first address ws item frames:Ydg s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->YHc s tx log address ->YbY s bs ws item ->sourceBase<=w2n ws ->Ycm s ws bs ->w2n bs+80<=w2n log ->Yf9 bs pl rows n bo arr tx log buf msg fence first s frames.
Proof.
intros Active Seed W Low Place Before.
pose proof(Yl7 s bs ws item Low W)as Fit.
pose proof(Fit ws 40(or_introl(conj eq_refl eq_refl)))as(_&_&Bound).
destruct(Yeud s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first Active ltac:(lia) (N.le_refl _)Seed)as(hp&os&fs&ws0&J&Cap&Dir&Targets&Layout&Owners&Ext&Reg).
assert(Rt:Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exists hp,os,fs,ws0;exact Layout).
pose proof(Yi20 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item W Low Place Rt)as Cache.
split;[exact Cache|].
assert(Old:forall u r,Yay s u r ->forall c k,YV r c k ->w2n c+k<=w2n bs).
{ intros u r C c k Seg.
pose proof Layout as(H&Al&Max&BT&TF&FM&MF&FH&_).
assert(Live:Yay s ws item).
{ exists hp;refine(conj H(conj Al(conj Max(conj Low _)))).
exact(Yjd s s bs hp ws item W ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)). }
pose proof(proj2(live_cache_unique s ws item u r Live C))as E.
subst r;exact(proj2(proj2(Fit c k(or_intror Seg)))). }
split;[intros u r C c k Seg;right;specialize(Old u r C c k Seg);lia|split].
- intros _ u r C p v I b len Rel c k Seg High.
pose proof Layout as(_&_&_&BT&TF&FM&_).
specialize(Old u r C c k Seg);lia.
- exists address,(w2n tx),nil;split;[lia|split].
+exists(n2w 0),nil;exact(conj J(conj Cap(conj Dir(conj Targets(conj Rt(conj Owners(conj Ext Reg))))))).
+split;[apply Yerx|intros h r H R(src& [] &_)].
Qed.
  Definition storage_entry {F}(head:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=let s:=Ydf head in(exists address ws item,Ydg s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ YHc s tx log address/\ YbY s bs ws item/\sourceBase<=w2n ws/\Ycm s ws bs) \/ (exists(old:state 64 F)ws item kb hp oldTx oldMsg address,Yay old ws item/\Yn old hp/\w2n hp<=w2n tx/\ YbV s ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ Ycm s ws bs/\YuW bs oldTx oldMsg item/\ (forall b len,YV item b len ->YU log YP b len) /\ Yks s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n tx)) \/ (exists ws kb X,Yjw head bs pl rows n bo arr tx log buf msg fence first ws kb X) \/Yim bs pl rows n bo arr tx log buf msg fence first s.
End Qqy.
Module QcU2.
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
Import Q1E QbW1 QbW2 Qhr Qb56 QnY QEU Qas QZ Qag Qwr QaF Qap Qzs QaE QeR QQ Qac Qct QJ QfJ QcTb Qey QaR QN Qau QG Qae Qmj QcD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiST input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first frames next:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 64)) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya9 s ev rec ->evaluate(Yz,s)=(None,t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yf9 bs pl rows n bo arr tx log buf msg fence first s frames -> (Ycx t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcF t p b len ->Ycx s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcF s u b len) -> (exists ws item,Yay s ws item/\Yay t ws item) /\ Yf9 bs pl rows n bo arr tx log buf msg fence first t next/\ (forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
Proof.
intros D start M0 Site Fetch Fr Lo Gap Stack Call Before After Head Step.
pose proof Head as(_&_&_&ad&low&prior&_& (rn&L&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&Bs&Ts&_).
destruct(YfT input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as(Key&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgKF start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia)Call)as(St&G&Mem).
pose proof(YVB s t _ M Fetch YgKH Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(W:forall a,YR2 bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a B Below;apply Mem;[exact B|lia]).
assert(Pt:Yn t hp)by(unfold Yn;rewrite G by(cbn;tauto);exact H).
assert(Keep:forall h os fs hot,Yhe s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first h os fs hot ->Yhe t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first h os fs hot).
{ intros h os fs hot R;pose proof(Ydo s hp h H(proj1 R))as Eq;subst h.
exact(YgKG s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp os fs hot R Pt A(conj(N.le_refl _)Max)ltac:(apply G;cbn;tauto)ltac:(apply G;cbn;tauto)Dom Byte W). }
refine(YiQr s t bs pl rows n bo arr tx log buf msg fence first frames next Head _ Keep _ Step).
- intros ws item Cache Place Gaps.
pose proof(Yk9 s ws bs item Cache Place)as(_&Span).
destruct Cache as(h&H0&A0&Cap&L0&R).
pose proof(Ydo s hp h H H0)as Eq;subst h.
split.
+exists hp;refine(conj Pt(conj A(conj Cap(conj L0 _)))).
refine(Yjd s t hp hp ws item R(N.le_refl _)_ Dom Byte _).
*exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,s) (proj1 M)eq_refl _ _ Call).
*intros c len q Seg Fit;apply W.
-- unfold YD,YR2 in*;destruct Seg as[(-> & ->)|Seg];[lia|].
destruct(proj1(Gaps c len Seg));lia.
-- pose proof(Yl7 s hp ws item L0 R c len Seg)as(_&_&End).
unfold YD in Fit;lia.
+destruct Place as(l&u&Min&P).
pose proof P as(tab&b&i&v&c&S&Bound&_).
pose proof R as(_& (_&Slot) &_&Room&_).
unfold Yl in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yr7 s t ws bs l u tab P S);[now rewrite E|].
intros;apply W;[left|];lia.
- intros address lo inner Rows.
exact(YgKJ s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo inner hp old fresh warm Before After G J Dom Byte W Lay(Keep hp old fresh warm Lay)Rows).
Qed.
End QcU2.
Module QcU3.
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
Import QbEY QcD QnY Qe5 Qas QZ QbFb Qb9a QDW Qb5j Qwr QzU Qyg QaE QnT Qp9 QcF QfJ Qey Qw2 Qbh QaJ QaR Qat Qae Qad Qmj.
Open Scope N_scope.
  Theorem YiSU {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first address prior hp stop:YsC s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->memaddrs t=memaddrs s ->be t=be s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YsC t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\ forall h r,Yn t h ->Ybl t h r ->YgF prior(Yo r) ->Ybl s hp r.
Proof.
intros(rn&L&N&Cap&Dir&Targets& (h&old&fresh&warm&Lay) &Hist&Ext&Cover)Ptr Top Al Span Bs Ts J Log C Dom Byte Before After Keep.
pose proof(Ydo s hp h Ptr(proj1 Lay))as E;subst h.
assert(W:Yeta s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L hp old fresh warm)by exact(conj N(conj Cap(conj Dir(conj Targets(conj Lay(conj Hist(conj Ext Cover))))))).
assert(Post:Yeta t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L stop old fresh warm).
{ apply(YfYz s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L hp old fresh warm stop Before After W Top Al Span Bs Ts J Log C Dom Byte).
intros b len x R(Low&End).
destruct(YfYy s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first rn prior L hp old fresh warm W b len R)as(_&_&Bound).
apply Keep;[|lia].
pose proof Lay as(_&_&_&BT&TF&_).
destruct R as[(-> & ->)|[(-> & ->)|[(-> & ->)|[(-> & ->)|(q&I&S)]]]];try lia.
pose proof(Yf33 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm L q b len Lay Ext I S);lia. }
destruct Post as(Nt&Ct&Dt&Tt&Lt&Ht&Et&Vt).
split.
- exists rn,L;refine(conj Nt(conj Ct(conj Dt(conj Tt(conj _(conj Ht(conj Et Vt))))))).
exists stop,old,fresh,warm;exact Lt.
- intros h r P R Reg.
destruct(Cover _ Reg)as(q&I&Eq).
destruct(YE6 t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L q Et I stop old fresh warm Lt)as(Q&_).
assert(q=r)by exact(Yba t stop h q r Q R Eq);subst q.
exact(proj1(YE6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L r Ext I hp old fresh warm Lay)).
Qed.
Theorem YiSV {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next hp base:Yf9 bs pl rows n bo arr tx log buf msg fence first s frames ->Yn s hp ->FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->base<=w2n bs ->(forall ws item,Yay s ws item ->base<=w2n ws) -> (forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (Ycx t bs tx msg fence first next ->forall p r,List.In(p,r)next ->forall b len,YcF t p b len -> (Ycx s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcF s u b len) \/w2n hp<=w2n b) -> (exists ws item,Yay s ws item/\Yay t ws item) /\ Yf9 bs pl rows n bo arr tx log buf msg fence first t next/\ (forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
Proof.
intros((ws&item&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart)Ptr Kh Bs Ts Dom Byte Front Work Words Ws J L C Before After Step.
pose proof Cache as(h&H&Al&Max&BaseWs&W).
pose proof(Ydo s hp h Ptr H)as Same;subst h.
assert(Top:Yn t hp)by(unfold Yn;rewrite Kh;exact Ptr).
pose proof(Work ws item Cache)as Bottom.
assert(Runtime:forall owns,Y7 s bs tx msg fence first owns ->Y7 t bs tx msg fence first owns).
{ intros owns Own.
apply(YfSu s t bs tx msg fence first owns _ base Own Tables(or_introl(Ylb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first))Front Kh Bs Ts Dom Byte).
intros q P;pose proof(Ydo s hp q Ptr P)as Eq;subst q;exact Words. }
pose proof(Yl7 s hp ws item BaseWs W)as Fit.
assert(Live:Yay t ws item).
{ exists hp;refine(conj Top(conj Al(conj Max(conj BaseWs _)))).
apply(Yjd s t hp hp ws item W(N.le_refl _)Ws Dom Byte).
intros b len a Seg(Begin&End);specialize(Fit b len Seg);apply Words;[|lia].
destruct Seg as[(-> & ->)|Seg];[lia|].
pose proof W as(_&_&_&Span&Ready).
pose proof(YuG s hp item Ready b len Seg);lia. }
split;[exists ws,item;auto|split;[|exact Runtime]].
split.
{ exists ws,item;refine(conj Gaps(conj _(conj Live(Runtime _ Tables)))).
destruct Place as(l&u&Min&P).
pose proof P as(tab&b&k&v&c&S&Bound&_).
pose proof W as(_& (_&Slot) &_&Span&_).
unfold Yl in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yr7 s t ws bs l u tab P S);[now rewrite E|].
subst tab;destruct(Fit(Yo item)88(or_intror(or_introl(conj eq_refl eq_refl))))as(_&_&End).
intros;apply Words;lia. }
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel c k Seg New.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old&u&v&Hit&Prev)|Above].
- exact(High Old ws item Cache u v Hit b len Prev c k Seg New).
- right;pose proof(Fit c k(or_intror Seg));lia. }
destruct(YiSU s t bs pl rows n bo arr tx log buf msg fence first address prior hp hp R Ptr Top Al(conj(N.le_refl _)Max)Bs Ts J L C Dom Byte Before After ltac:(intros;apply Words;lia))as(Rt&Back).
exists address,lo,prior;refine(conj Low(conj Rt(conj Fl _))).
intros h r Ht Ready Registered b len c k Alloc Seg.
pose proof(Back h r Ht Ready Registered)as Rq.
pose proof Rq as(Base&Width&Wide&Contents).
pose proof(YcE s hp _ _ _ _ Contents Base Wide)as Bounds.
destruct Alloc as[(Res&p0&v&Hit&Rel)|(Above&w&it&Curr&S)].
- destruct(Step Res p0 v Hit b len Rel)as[Old|New].
+exact(Apart hp r Ptr Rq Registered b len c k(or_introl Old)Seg).
+right;destruct(Bounds c k Seg)as(_&_&Bound);lia.
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
apply(Apart hp r Ptr Rq Registered b len c k);[right;split;[exact Above|exists ws,item;auto]|exact Seg].
Qed.
End QcU3.
Module QcU4.
Import alignment.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbW6 Qhr QcD Qb56 QbW8 Qe5 QfY Qf3 QZ Qag Qaw QeY Qb1 Qwr QaF Qap QbD QazD Qmq QQ Qbc QJ QcKE QfJ QN Qgn Qdu QG Qae Qar Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Theorem YiSW input ctxt s0 k(s t:state 64 HostMemory.HostMemory) (op:word 8)ev rec hp bs pl rows n bo arr tx log buf msg fence first frames:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s -> (Ylf op \/Ynd s(w2n op)) ->mapped s ->YZ s ->YaE s ev rec ->(Ynd s(w2n op) ->Yad s ev) ->eval s Yar=Some(ValWord(w2w op)) ->YH ev ->w2n rec+104<=w2n ev ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yz,s)=(None,t) ->Yf9 bs pl rows n bo arr tx log buf msg fence first s frames -> (forall key,List.In key Ynv ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") /\ (forall key,List.In key Qb56.rollback_counter_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\ exists base,base<=w2n bs/\(forall ws item,Yay s ws item ->base<=w2n ws) /\ (forall a,base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
Proof.
intros D start Ms Site Kind M Arena X Buffer Fetch Fr Gap Ptr Lim Call((ws&item&_& (lo&hi&_&tab&b&i&v&c&Gas&Bound&_) &Cache&_) &_).
pose proof Cache as(_&_&_&_&_&Name& (_&Slot) &_&Span&_).
unfold Yl in Slot;rewrite Gas in Slot;injection Slot as Eq;subst tab.
destruct(YM5 input ctxt s0 k s D Site)as(block&kb&_&_&Key&_).
destruct(Yhzg input ctxt s0 k s ws kb D Site Name Key)as((Front&_& (digits&Origin&Room) &_) &_).
assert(Each:forall w q,Yay s w q ->w2n ws<=w2n w).
{ intros w q Curr;destruct(live_cache_unique s ws item w q Cache Curr)as(-> & ->);lia. }
pose proof(Yao _ _(proj1 ws_pointer_after_init) (Yz,s) (proj1 M)eq_refl _ _ Call)as Ws.
assert(Small:w2n ws<=w2n bs)by lia.
pose proof(YcS s ev rec X)as Floor.
destruct Kind as[Ar|Mem].
- assert(Low:Yis start ws).
{ intros d H;pose proof(Ydo _ digits d Origin H)as Eq;subst d;exact Room. }
destruct(YgKP input ctxt s0 k s t op ws D Ms Site Ar Fetch Call Low(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Floor(conj Gap(proj1 X)))))))as(_&Keys&_&J&W).
split;[intros key I;apply Keys,in_or_app;now left|].
refine(conj Ws(conj J(ex_intro _(w2n ws)(conj Small(conj Each _))))).
change(w2n Yy)with scratchStart in Lim;intros;apply W;lia.
- pose proof(YVU start s Ms(Yaa guestAst _ s0 D)Site)as Rdy.
destruct(YgEV input ctxt s0 k s t _ ev rec hp D Site Mem Rdy M Arena X(Buffer Mem)Fetch Fr Floor Gap Ptr Lim Call)as(_&Keys&W).
pose proof(YVB s t _ M Fetch(YgKS s _ Mem)Call)as J.
refine(conj Keys(conj Ws(conj J(ex_intro _(w2n ws)(conj Small(conj Each _)))))).
intros;apply W;lia.
Qed.
End QcU4.
Module QcU5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfY Qf3 Qas Qaw Qgp QeY QdM Qan QaF Qcm FrameIterationWork Qa3 QbS Qam QbJ QaG QbD Qah Qcj QaE QnT Qbp QaP QQ QaH Qbu Qac Qhb Qai Qcc Qay Qb4 QoY QJ Qab Qaj Qtw QcU2 QcLS QcKu Qn6 Q5b Qm4 Qk4 QfI QfJ QcU3 QcU4 Qey QY QaR QN QG Qao Qa2 Qar.
Import QgQ Qux Qmj QcD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiSX input ctxt s0 k(x a u y:S)bs pl rows n bo arr tx log buf msg fence first(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz a ->Yj a=Yj x ->Yj y=Yj u ->clock y<=clock x -> ((Ylf op \/Ynd a(w2n op)) \/w2n op=64 \/w2n op=92) ->w2n YG<=w2n bs ->YZ a ->(forall ev,YF a ev ->Ynd a(w2n op) ->Yad a ev) ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YsA start bs pl rows n bo arr tx log buf msg fence first x -> (exists ws item,Yay x ws item/\Yay y ws item) /\ Yim bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros D start Site Entry End Time Kind Front Arena Buffer Fetch Call Before After(Full&Old&Owned&Order&Store).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof Full as((ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_) &Pack).
pose proof(proj1 Exec)as(E&Cur&_).
assert(Cx:YaC x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(Pack ev rec tail Cx)as((l&X) &_).
assert(Ca:YaC a ev rec tail).
{ pose proof(f_equal(@globals 64 _)Entry:globals a=globals x)as G.
unfold YaC;rewrite G;exact(conj E(conj Cur(Yhj x a ev rec _(f_equal(@memory 64 _)Entry)Spill))). }
pose proof(YfR x a root stack ev rec tail l Nest(f_equal(@Yx _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj2(proj1(Ygt start x bs tx msg fence first Full Old Owned))ev rec tail Cx)as R.
pose proof(Yib x a bs tx msg fence first _(f_equal(@memory 64 _)Entry) (f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)R)as Ra.
destruct(YDa x a bs tx msg fence first Entry Owned)as(owns&Rt&_).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&_).
pose proof(YEJ x a Entry Order)as Ord.
destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
pose proof(proj1 Xa)as Sx.
specialize(Buffer ev(proj1 Ca)).
pose proof(Yf0 bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Cx))as Sa.
assert(Class:(((Ylf op \/w2n op=64) \/w2n op=92) \/Ynd a(w2n op)))by tauto.
pose proof(YzZ x a msg Entry Old)as Floor.
pose proof(fun Q=>Yi3a input ctxt s0 k a u root stack ev rec tail l op bs tx msg fence first owns Q D Site Class Front Buffer Arena Fetch Ma Nest Xa Ca Rt Call Floor)as Step.
destruct(Step _(conj(YiNh a ev rec tail Ca)Ord))as(Keep&Xu&Obs&Backward&_).
pose proof(YiNi a u ev rec tail root stack Ca Nest(proj1(proj1 Xu))Obs)as Cu.
assert(Back:Ycx u bs tx msg fence first((ev,rec)::tail) ->forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcF u p b len ->Ycx a bs tx msg fence first((ev,rec)::tail) /\ exists x0 y0,List.In(x0,y0)((ev,rec)::tail) /\YcF a x0 b len).
{ intros _ p r I b len Rs;exact(conj Ra(Backward ev rec tail Cu p r I b len Rs)). }
assert(Both:(exists ws item,Yay a ws item/\Yay u ws item) /\ Yf9 bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\ (forall region,Y7 a bs tx msg fence first region ->Y7 u bs tx msg fence first region)).
{ destruct Kind as[Kind|[Block|Transient]].
2:{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Block in Fetch.
exact(YiST input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first _ _ D M Site Fetch Fe(YcS a ev rec Sx)Gap(proj1 Sx)Call Before After Sa Back). }
2:{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Transient in Fetch.
exact(YiR5 input ctxt s0 k a u ev rec bs pl rows n bo arr tx log buf msg fence first _ _ D M Site Fetch Fe(YcS a ev rec Sx)Gap(proj1 Sx)Call Before After Sa Back). }
destruct(YiSW input ctxt s0 k a u op ev rec hp bs pl rows n bo arr tx log buf msg fence first _ D M Site Kind Ma Arena Sx Buffer Fetch Fe Gap Hp Hi Call Sa)as(Keys&Ws&J&base&Low&Work&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(YiSV a u bs pl rows n bo arr tx log buf msg fence first _ _ hp base Sa Hp(Keys(strlit "heap_ptr")ltac:(cbn;tauto)) (Keys(strlit "bs")ltac:(cbn;tauto)) (Keys(strlit "ts")ltac:(cbn;tauto))Dom Byte Low Work Words Ws(J journal_key ltac:(cbn;tauto)) (J(strlit "journal")ltac:(cbn;tauto)) (J(strlit "journal_cap")ltac:(cbn;tauto))Before After _).
intros C p r I b len Rs;left;exact(Back C p r I b len Rs). }
destruct Both as((ws&item&LiveA&LiveU) &Both).
split.
{ exists ws,item;change(Yay(Yj x)ws item/\Yay(Yj y)ws item).
rewrite<-Entry,End;exact(conj LiveA LiveU). }
exact(YiNk start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first Entry End Time Nest Spill Launch Xu Obs(proj1 Both)).
Qed.
Lemma YiSY start(x y:S)bs pl rows n bo arr tx log buf msg fence first:Yj y=Yj x ->clock y<=clock x ->YsA start bs pl rows n bo arr tx log buf msg fence first x ->Yim bs pl rows n bo arr tx log buf msg fence first y.
Proof.
intros Same Time(Full&Old&Owned&Order&Store).
intros e r rest(A&B&Ch).
rewrite(f_equal(@globals 64 _)Same:globals y=globals x)in A,B.
exact(Yf0 bs pl rows n bo arr tx log buf msg fence first x y _ Same(Store e r rest(conj A(conj B(Yhj y x e r _(eq_sym(f_equal(@memory 64 _)Same))Ch))))).
Qed.
Definition YiSZ(a:S)(op:word 8):=Ylf op \/w2n op=64 \/w2n op=92 \/ (Ynd a(w2n op) /\forall ev,YF a ev ->Yad a ev).
Lemma YiSa a op:YiSZ a op -> ((Ylf op \/Ynd a(w2n op)) \/w2n op=64 \/w2n op=92) /\ (forall ev,YF a ev ->Ynd a(w2n op) ->Yad a ev).
Proof.
unfold YiSZ;intro H;split;[tauto|].
intros ev Act Mem.
destruct H as[Ar|[B|[T|(_&Ready)]]];[| | |exact(Ready ev Act)].
- assert(Fit:w2n op<=9 \/w2n op=74).
{ destruct Ar as[[<-|[<-|[<-|[<-|[<-|[]]]]]]|[<-|[<-|[]]]];lia. }
destruct Mem as[Eq|[(Eq&_)|[Eq|[([|] &Eq)|(Eq&_)]]]];cbn in Eq;lia.
- destruct Mem as[Eq|[(Eq&_)|[Eq|[([|] &Eq)|(Eq&_)]]]];cbn in Eq;lia.
- destruct Mem as[Eq|[(Eq&_)|[Eq|[([|] &Eq)|(Eq&_)]]]];cbn in Eq;lia.
Qed.
Section Prefix.
Context(start head:S)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=YsA start bs pl rows n bo arr tx log buf msg fence first.
Definition YiSb(Live:S->Prop):=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->source_work YA YR(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->Yj y<>Yj x -> (YbS(dec_clock x)y j ->Yim bs pl rows n bo arr tx log buf msg fence first y) /\ (forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->Yj y=Yj u -> ~Ye6 a op ->~YiSZ a op ->Yim bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.
Theorem YiSc input ctxt s0 k head lower bs pl rows n bo arr tx log buf msg fence first(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YiSb start head lower bs pl rows n bo arr tx log buf msg fence first Live ->YiNn start head lower bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros D start At U P Front Before After Rest x y j Past On Run Next Low W Lx History Ly Old.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
destruct(classic(Yj y=Yj x))as[Same|Diff].
{ pose proof(YiSY start x y bs pl rows n bo arr tx log buf msg fence first Same ltac:(lia)Old)as Done.
split;intros;exact Done. }
destruct(Rest x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean&Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No.
destruct(classic(YiSZ a op))as[Placed|R].
- destruct(YiSa a op Placed)as(Kind&Buffer).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ At(Yck head x Past))as Visit.
pose proof(Yme start x Yce lower M(Yaa _ _ _ D)U P eq_refl Visit ltac:(lia))as Arena.
exact(proj2(YiSX input ctxt s0 k x a u y bs pl rows n bo arr tx log buf msg fence first op D Site eq_refl End ltac:(lia)Kind Front Arena Buffer Fetch Call Before After Old)).
- exact(Other pc u op NC Pc Site Fetch Call End No R).
Qed.
End QcU5.
Module QpB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfY QeJ Qas QaF Qcm FrameIterationWork Qa3 QbS Qam QaG QbD Qcj Qbp QaP QQ QaH Qb7 Qac Qay Qb4 QlP QJ Qab Qmg QgQ Qn6 Q5b QfI QcU5 QN QG Qao.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prefix.
Context {F:Type}(start head:state 64 F)(lower:N)(bs pl rows n bo arr tx log buf msg fence first:word 64).
Let Inv:=YsA start bs pl rows n bo arr tx log buf msg fence first.
Definition YiSd(Live:state 64 F->Prop):=forall x y j,Qbp.driver_prefix head x ->Yam Yap x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yam Yap y=true ->lower<=clock y ->source_work YA YR(dec_clock x)=Some j ->Live x ->live_history Live head x ->Live y ->Inv x ->Yj y<>Yj x -> (YbS(dec_clock x)y j ->Yim bs pl rows n bo arr tx log buf msg fence first y) /\ (forall pc u(op:word 8),let a:=Ybp(YaZ(dec_clock x))pc in ~YbS(dec_clock x)y j ->eval(dec_clock x)(Ybc(strlit "ev")0)=Some pc ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->Yj y=Yj u -> ~Ye6 a op ->reached driver head Yz a ->List.In(w2n op)Yf2 ->Yim bs pl rows n bo arr tx log buf msg fence first y).
End Prefix.
  Definition YiSe(head:S)lower(Live:S->Prop):=forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->live_history Live head x ->forall a(op:word 8),Yj a=Yj x ->reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->Ynd a(w2n op) ->forall ev,YF a ev ->Yad a ev.
Theorem YiSf(start head:S)cut bs pl rows n bo arr tx log buf msg fence first Live:mapped start ->YkT head cut Live ->YiSe head(cut+1+1)Live ->YiSd start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->YiSb start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live.
Proof.
intros M Fuel Buff Writers x y j Past On Run Next Low W Lx History Ly Old Diff.
destruct(Writers x y j Past On Run Next Low W Lx History Ly Old Diff)as(Clean&Other).
split;[exact Clean|].
intros pc u op a NC Pc Site Fetch Call End No Rest.
assert(Time:cut+1<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia).
destruct(Qb7.Yfo x On)as(w&Guard&NZ&Cl).
pose proof(reached_child _ _ _ _ _ _(Yck head x Past)(while_body_run _ _ _ w Guard NZ Cl))as Inside.
pose proof(proj1(path_mapped _ _ _ _ M Site))as Code.
assert(LocalSite:reached driver head Yz a)by exact(Yk6 _ head(dec_clock x)y j pc Code Inside Run W NC Pc).
apply(Other pc u op NC Pc Site Fetch Call End No LocalSite).
apply(Yi3j a op);[|exact No|].
- intros[[[Ar|B]|T]|Mem];apply Rest;unfold YiSZ.
+now left.
+right;now left.
+right;right;now left.
+right;right;right;split;[exact Mem|exact(Buff x Past On ltac:(pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le;lia)Lx History a op eq_refl LocalSite Fetch No Mem)].
- intros Range;exact(YHX start a x(proj1 M)Site eq_refl(Fuel x Past On Time History a op eq_refl LocalSite Fetch(or_introl Range))).
Qed.
  End QpB.
Module QqK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas Qa3 QaP QaH Qb4 QJ Qab Qlj QhK QgQ Qh4 Qn6 QpB QcG QN Qa2 Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
End Driver.
End QqK.
Module QcU6.
Import QcTY QhQ QsG QcTS Qkz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8h Qas Qgp Qj5 QaF FrameIterationWork Qa3 QbJ QaG Qah Qcj QaE Qbp QaP QQ QaH Qbu Qb7 Qai Qb4 QeW QJ Qab Qaj QpP QcKu Qn6 Q5b QfJ Qux Qb0 QN QG Qa2.
Import QgQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QfI Quf.
Local Opaque evaluate Yi guestAst.
Theorem YiSg input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->setter_tables_from start(cut+1) ->Yih start cut ->Yit start(cut+1) ->cut+1<=clock head -> (Yoy(Ydf head) ->YJF head ->forall ev rec tail,YaC(Ydf head)ev rec tail ->Yf9 bs pl rows n bo arr tx log buf msg fence first(Ydf head) ((ev,rec)::tail)) ->YsA start bs pl rows n bo arr tx log buf msg fence first(Ydf head).
Proof.
intros D start At U P Ready Auth Prologue Low Head.
pose proof(YiQg input ctxt s0 k cut head D U P Ready Auth Prologue At Low)as Seed.
pose proof Prologue as Transfers.
pose proof(proj1(Ym0 start cut(cut+1)ltac:(lia)Auth))as Rows.
pose proof(YGG input ctxt s0 k(cut+1)D(YiC _ _ Ready)Rows Transfers U P head ltac:(lia)At)as Root.
pose proof(YiQX input ctxt s0 k cut D U P(proj2 Auth))as Fields.
pose proof(YiQj input ctxt s0 k cut D U P(YiQU input ctxt s0 k cut D U P Ready(YiQW input ctxt s0 k cut _(fun ev a H=>or_introl H)D Fields)) (YiC _ _ Ready)Rows Transfers head At Low)as RootPlace.
exact(YiNp input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first D At U P ltac:(lia)Root RootPlace Seed Head).
Qed.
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
Import ListNotations.
Import QaD Qas QaE QaH Qb7 Qai QeW QJ QpP Qn6 QfI QfJ QcTa Qat QG QcU1 Qfb.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Import Qqy Quf.
Local Opaque evaluate guestAst.
Theorem YiSh input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->setter_tables_from start(cut+1) ->Yih start cut ->Yit start(cut+1) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->YiNm start head(cut+1)bs tx msg fence first Live ->YiNn start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->YiMC start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf/\ YiI4 start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Before After Initial Packets Steps.
refine(YiNo input ctxt s0 k head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live D At Before After _ Packets Steps).
intro Time;refine(YiSg input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first D At U P Ready Auth Prologue Time _).
intros Root Fields ev rec tail Chain.
destruct(Initial Time)as[(address&ws&item&Active&Seed&W&Low&Place)|[ (old&ws&item&kb&hp&oldTx&oldMsg&address&Cache&H&Early&Prefix&Place&Gaps&Journal&State)|[(ws&kb&X&Bundle)|Chains]]].
- exact(YiSS(Ydf head)bs pl rows n bo arr tx log buf msg fence first address ws item _ Active Seed W Low Place Before).
- exact(YiQm old head bs pl rows n bo arr tx log buf msg fence first ws item kb hp oldTx oldMsg address Root Fields Cache H Early Prefix Place Gaps Journal ltac:(lia)State ev rec tail Chain).
- exact(YiSQ head bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Root Fields Bundle ev rec tail Chain).
- exact(Chains ev rec tail Chain).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfY Qf3 Qas Qgp Qan QaF FrameIterationWork Qa3 QbJ QaG QbD Qah Qcj QaE Qbp QaP QQ QaH Qbu Qai Qb4 QeW QJ Qab Qaj QpP QcKu Qn6 Q5b QfI Qqy QfJ QaR QN QG Qa2.
Import QgQ Qux.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import QcU5 Quf.
Local Opaque evaluate Yi guestAst.
Theorem YiSi input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->setter_tables_from start(cut+1) ->Yih start cut ->Yit start(cut+1) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->YiNm start head(cut+1)bs tx msg fence first Live ->YiSb start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->YiMC start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf/\ YiI4 start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Packets Steps.
exact(YiSh input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first Live D At U P Ready Auth Prologue Before After Initial Packets(YiSc input ctxt s0 k head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live D At U P Front Before After Steps)).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfY QeJ Qas Qan QaF FrameIterationWork Qa3 QaG QbD Qah QaI Qcj QaE Qbp QaP QQ QaH Qb7 Qai Qb4 QeW QJ Qab QpP Qmg QgQ Qn6 Q5b QfI Qqy QcU5 QbL QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Import QpB Quf.
Local Opaque evaluate Yi guestAst.
Theorem YiSj input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->setter_tables_from start(cut+1) ->Yih start cut ->Yit start(cut+1) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->YkT head cut Live ->YiNm start head(cut+1)bs tx msg fence first Live ->YiSe head(cut+1+1)Live ->YiSd start head(cut+1)bs pl rows n bo arr tx log buf msg fence first Live ->YiMC start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf/\ YiI4 start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Fuel Packets Buff Steps.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
exact(YiSi input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first Live D At U P Ready Auth Prologue Front Before After Initial Packets(YiSf start head cut bs pl rows n bo arr tx log buf msg fence first Live M Fuel Buff Steps)).
Qed.
Theorem YiSk input ctxt s0 k head cut bs pl rows n bo arr tx log buf msg fence first(Live:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start driver head ->YC QG.entry_call start(cut+1) ->YB QG.entry_call start(cut+1) ->setter_tables_from start(cut+1) ->Yih start cut ->Yit start(cut+1) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (cut+1<=clock head ->storage_entry head bs pl rows n bo arr tx log buf msg fence first) ->YkT head cut Live -> (forall high,cut<=high -> (YiMC start head(high+1+1)bs tx msg fence first Live pl rows n bo arr log buf/\ YiI4 start head(high+1+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live) ->YiNm start head(high+1)bs tx msg fence first Live/\ YiSe head(high+1+1)Live/\ YiSd start head(high+1)bs pl rows n bo arr tx log buf msg fence first Live) ->YiMC start head(cut+1)bs tx msg fence first Live pl rows n bo arr log buf/\ YiI4 start head(cut+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros D start At U P Ready Auth Prologue Front Before After Initial Fuel Rule.
enough(All:forall(budget:nat)high,cut<=high ->clock head<high+1+N.of_nat budget ->YC QG.entry_call start(high+1) ->YB QG.entry_call start(high+1) ->YiMC start head(high+1)bs tx msg fence first Live pl rows n bo arr log buf/\ YiI4 start head(high+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live)by exact(All(N.to_nat(clock head))cut ltac:(lia)ltac:(lia)U P).
induction budget as[|budget IH];intros high H Size Uh Ph.
- split.
+intros x y j Past On Run Next Lx Hx Ly Low.
pose proof(Yas _ _ _ _(Yck head x Past))as Le.
pose proof(evaluate_clock _ _ _ _ Run)as T;change(clock y<=clock x-1)in T;lia.
+intros x Past On Time.
pose proof(Yas _ _ _ _(Yck head x Past));lia.
- destruct(Ycd _ _ _ Uh Ph)as(Up&Sp).
destruct(Rule high H(IH(high+1)ltac:(lia)ltac:(lia)Up Sp))as(Packets&Buff&Steps).
refine(YiSj input ctxt s0 k head high bs pl rows n bo arr tx log buf msg fence first Live D At Uh Ph(setter_tables_up _(cut+1) (high+1)ltac:(lia)Ready)_(Y4F _(cut+1)(high+1)ltac:(lia)Prologue)Front Before After _ _ Packets Buff Steps).
+exact(Ym0 start cut high H Auth).
+intro Time;exact(Initial ltac:(lia)).
+intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
Qed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD QeJ Qf3 Qas Qb2 Qdv Qan QaF Qa3 QaG QbD QmE QaE QaP QQ QaH Qb7 Qai Qb4 QeW QJ Qab Qaj QpP Qqt Qmg Qlj QhK QiV QgQ Qo1 Qh4 Qn6 Qqy QpB Qim Qi4 Qjx QcG Qb0 QaR QN Qgn QG Qa2 Qaz Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QqK Quf.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
Lemma YiSl(start s:state 64 HostMemory.HostMemory)lower: (forall high,lower<=high ->YiNO start(high+1)) ->code start=Yi ->reached QG.entry_call start driver s ->Yis start pl ->w2n YG<=w2n pl ->w2n pl<=w2n bs ->w2n pl<=floor ->w2n pl<=w2n arr+128 -> (forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len) ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor -> (forall x,reached driver s Yce x ->YbC x log) ->Y7 s bs tx msg fence first owns ->Yjv s msg owns -> (Yoy(Ydf s) ->Yp2 s bs msg(Ydf s)) -> (forall child,YF s child ->Ybi s child msg) -> (forall ev,YF s ev ->Ybw s ev 16=0) ->mapped s ->owns packet bytes ->w2n msg+176<=w2n packet ->Yny owns s ->YBj bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns s lower ->YkT s lower L ->YiNL start s(lower+1)bs tx msg fence first(payment_history L s) -> (forall a b(op:word 8),reached driver s Yz a ->eval a Yar=Some(ValWord(w2w op)) -> ~Ye6 a op ->~Ylf op ->w2n op<>64 ->YIE(w2n op) ->~(w2n op=71/\Yny owns a) -> (forall ev,YF a ev ->YvA(w2w op)<=Ybw a ev 16/\(Ybw a ev 16=0 ->w2n op=71)) ->Yx a<>Yx s ->evaluate(Yz,a)=(None,b) ->lower<=clock b ->Yd4 L s a(lower+1) ->L a -> (List.In(w2n op)Yf2 ->YiGr bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns a op lower)) ->forall input ctxt s0 k,evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->setter_tables_from start(lower+1) ->Yih start lower ->Yit start(lower+1) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (lower+1<=clock s ->storage_entry s bs pl rows n bo arr tx log buf msg fence first) -> (forall high,lower<=high -> (YiMC start s(high+1+1)bs tx msg fence first L pl rows n bo arr log buf/\ YiI4 start s(high+1+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L) -> (forall x,live_history L s x ->Yam Yap x=true ->high+1+1<=clock x ->YhM start s bs pl rows n bo arr tx log buf msg fence first L x) ->YiM9 s(lower+1)bs tx msg fence first L ->YiSd start s(high+1)bs pl rows n bo arr tx log buf msg fence first L) ->YiMC start s(lower+1)bs tx msg fence first L pl rows n bo arr log buf/\ YiI4 start s(lower+1)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first L.
Proof.
intros Seed Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target Balance Fuel Step Dispatch input ctxt s0 k D Eq U P Ready Auth Prologue Front Before After Entry Rule.
subst start.
refine(YiSk input ctxt s0 k s lower bs pl rows n bo arr tx log buf msg fence first L D At U P Ready Auth Prologue Front Before After Entry Fuel _).
intros high H Pair.
assert(Heads:forall x,live_history L s x ->Yam Yap x=true ->high+1+1<=clock x ->YhM(set_clock k s0)s bs pl rows n bo arr tx log buf msg fence first L x).
{ refine(YiNR bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(set_clock k s0)s(high+1) (Seed high H)Code At Digit Sponge Low Floor Arr Sub Bound Geo Journal Reg Query0 Initial Links0 Empty M Own Room Target _(conj _(conj Pair _))_).
- intros a u op A Fetch Byte T Run Time;exact(Balance a u op A Fetch Byte T Run ltac:(lia)).
- intros x Past On Time;exact(Fuel x Past On ltac:(lia)).
- intros x y j Past On Run Next Lx Ly Time;exact(Step x y j Past On Run Next Lx Ly ltac:(lia)).
- intros a b op A Fetch No Ar Hash Cases Missing Ops Diff E Time(pre&Past&On&Cut&Same&Hist)Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow EndTime.
assert(Earlier:lower+1+1<=clock pre)by lia.
exact(Dispatch a b op A Fetch No Ar Hash Cases Missing Ops Diff E ltac:(lia) (ex_intro _ pre(conj Past(conj On(conj Earlier(conj Same Hist)))))Live Writer wide W SubW steps dest fn args ret Route Here res z Run Flow ltac:(lia)). }
split;[intros x Hist On Time;exact(proj1(proj2(Heads x Hist On Time)))|].
split;[|exact(Rule high H Pair Heads(YiNQ bs pl rows n bo arr tx log buf ws dir floor msg fence first packet bytes owns(set_clock k s0)s lower Code At Empty M Own Room Target Balance Fuel Dispatch))].
intros x Past On Time Lx Hist a op Same Here Fetch No Mem ev Active.
destruct(proj1(proj1(Heads x Hist On Time)))as(e&r&tail&root&stack&Exec&_&_&_&_&Buf&_).
change(Yad(Yj a)ev);rewrite Same.
pose proof(proj1(proj1 Exec))as E;unfold YF in E,Active.
rewrite(f_equal(@globals 64 _)Same:globals a=globals x),E in Active;injection Active as<-;exact Buf.
Qed.
End Driver.
End QcU6.
Module QcU7.
Import Qkz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qas Qgp Qj5 FrameIterationWork Qa3 Qbp QaP QaH Qbu QJ Qab QcKu Qn6 Q5b Qux QN Qa2.
Import QgQ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QfI.
Local Opaque evaluate Yi guestAst.
End QcU7.
Module QcU8.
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
Import ListNotations.
Import Qas QaH QJ Qn6 QfI Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst.
Local Opaque evaluate guestAst.
End QcU8.
Module QcU9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qas Qgp FrameIterationWork Qa3 Qbp QaP QaH Qbu QJ Qab QcKu Qn6 Q5b QfI QN Qa2.
Import QgQ Qux.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcU5 QcU7.
Local Opaque evaluate Yi guestAst.
End QcU9.
Module QcUA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qas FrameIterationWork Qa3 Qbp QaP QaH QJ Qab QgQ Qn6 Q5b QfI QcU5 QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QpB QcU7 QcU9.
Local Opaque evaluate Yi guestAst.
End QcUA.
Module QcUB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas Qa3 QaP QaH Qb4 QJ Qab Qlj QhK QgQ Qh4 Qn6 QpB QcG QN Qa2 Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QqK.
Local Opaque evaluate Yi guestAst.
Section Driver.
Context(bs pl rows n bo arr tx log buf ws dir:word 64)(floor:N) (msg fence first packet:word 64)(bytes:N)(owns:word 64->N->Prop).
Let G:=fun s:state 64 HostMemory.HostMemory=>YbK s bs pl rows n bo arr tx log buf ws dir floor msg fence first owns packet bytes/\Yav s.
Let L:=fun s=>G s/\Ycs s.
End Driver.
End QcUB.
Module Qvc.
Import QlZ Qra QcP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QYN QbnH QHf QbNd Qas QT QU QbFX QgH QaF Qft QaE QaV QbFU QQ Qbc Qay Qb4 Qct QJ Qab Qaj Qfb Qsv QtD Qgz QN Qao.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Lemma YiSm(s u:S)op bs pl rows n bo arr tx log buf msg fence first ws kb X:let Q:=fun x=>YcU cacheTag x bs pl rows n bo arr tx log buf msg fence first ws kb X in mapped s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((op=240 \/op=245) \/ (op=241 \/op=242 \/op=244 \/op=250)) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) -> (forall h t r,reached Yz s(Yh(Yax op))h ->Yj h=Yj s ->evaluate(Yh(Yax op),h)=(r,t) ->Yah r ->(forall v,r=Some(panSem.Return v) ->Yj u=Yj t) ->(Q t/\QcP.account_snapshot s t bs tx) /\(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Ycs t)) ->Q u/\QcP.account_snapshot s u bs tx.
Proof.
intros Q M Before After K Fetch Call Step.
split.
{ refine(YiQy cacheTag s u op bs pl rows n bo arr tx log buf msg fence first ws kb X M Before After K Fetch Call _).
intros h t r At Eq Run Flow End.
destruct(Step h t r At Eq Run Flow End)as((P&_) &Err);exact(conj P Err). }
destruct(Yaz YA Yz s)as(j&W).
pose proof(Yjn _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(Ya2 s(n2w op))=Yi)by exact(proj1 M).
destruct(YhL s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- assert(Body:exists h t value,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYf _ s _ z op rv C Cen Hop DL Run)|exact(YfYN _ s _ z op rv A Cen Hop DL Run)]. }
destruct Body as(h&t&v&At&En&Hr&Fin).
exact(Yej s t(set_locals(locals s)z)bs tx Fin(proj2(proj1(Step h t _ At En Hr I(fun _ _=>Fin))))).
- assert(Body:exists h t,reached Yz s(Yh(Yax op))h/\ Yj h=Yj s/\evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Yj z=Yj t).
{ destruct K as[C|A];[exact(YfYg _ s _ z op exn C Cen Hop DL Run)|exact(YfYO _ s _ z op exn A Cen Hop DL Run)]. }
destruct Body as(h&t&At&En&Hr&Fin).
destruct(Step h t _ At En Hr eq_refl ltac:(intros;discriminate))as((Layout&Snap) &Stack).
destruct(Stack exn eq_refl)as(ev&rec&Fr&Lo&Gap&St).
pose proof(YI _(Ya2 s(n2w op))_ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yiv caught u exn(proj1 Mz)eq_refl Handler)as(err&ls&last&v&_&Arg&Exec&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YiU t entry ev rec(f_equal(@Yx _)Fin)St)as(Ev&Cur&Empty&_).
destruct(Yvn entry last ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Exec)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
refine(Yej s last u bs tx End _).
refine(Ych s entry last bs tx(Yej s t entry bs tx Fin Snap)_).
exact(Y3W cacheTag bs pl rows n bo arr tx log buf msg fence first ws kb X entry last(pinned_frame cacheTag t entry bs pl rows n bo arr tx log buf msg fence first ws kb X Before After Fin Layout)D B(fun a Bound=>Words a ltac:(lia))).
Qed.
End TrackCache.
End Qvc.
Module QcUC.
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
Import QaD Qbbe Qas QZ QT QU Qvo Qaa QaE QQ Qac QJ QcTl QcTp QcP QbM8 QlH Qbh QaJ QN Qau QG Qaz QaT Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma region_snapshot {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp reg len:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->memaddrs t=memaddrs s ->be t=be s ->YS bs pl rows n bo arr tx log builder fence first reg len ->w2n bs+80<=w2n reg ->w2n reg+len<=w2n tx -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n reg \/w2n reg+len<=w2n a) ->memory t a=memory s a) ->QcP.account_snapshot s t bs tx.
Proof.
intros(top&old&fresh&warm&Ptr&_&_&BT&TF&FM&MF&FH&_&_&Bl&Tx&W&Group&_)H D B Own Before After Keep.
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
refine(Y7Z s t bs tx hp old D B Bl _ _).
- intros i J;unfold Yl;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros r Old.
assert(I:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
split;[exact(proj1(proj1 Group r I))|].
intros b size x Seg Cell.
destruct(proj1(proj1 Group r I))as(Base&_&Str&Rep).
destruct(YcE s hp _ _ _ _ Rep Base Str b size Seg)as(_&_&End).
pose proof(proj2(proj1 Group r I)reg len b size Own Seg)as Apart.
unfold YD in Cell;unfold YU in Apart;apply Keep;lia.
Qed.
Theorem YiSn {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first rowfloor kbuf address lo L tab ret:mapped start ->YbN s bs pl rows n bo arr tx rowfloor log kbuf address(BuilderKeyBuffer buf)msg fence first lo L ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yl s tx 64=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")(YE bs) -> ((exists value,Ya s(strlit "value")value/\reached QG.entry_call start(Yh guestFn_jset)s/\ evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t)) \/ (reached QG.entry_call start(Yh guestFn_jdel)s/\ evaluate(Yh guestFn_jdel,s)=(Some(panSem.Return ret),t))) ->Yak t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->QcP.account_snapshot s t bs tx.
Proof.
intros Ms(prior& (rn&N&_&D&_&R&O&_) &_)Before After Slot T K Cases Post.
set(owns:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Own:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof R as(hp&old&fresh&warm&H&Al&Lim&_).
pose proof D as(_&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_).
assert(Fit:w2n log+YP<=dimword 64)by(pose proof(w2n_lt tx);lia).
destruct Cases as[(value&V&At&Run)|(At&Run)].
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YEM QG.entry_call start s t hp log tab(YE bs)value ret M H Lim Fit J Cap T K V At Run)as(en&fin&rv&next&nj&AtE&Ev&Ft&_&Te&Ke&Ve&Aln&Span&_&Ge&De&Be&Jf).
destruct(YgWC s en bs tx log msg fence first hp next _ rn tab owns M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
refine(Ych s en t bs tx(region_snapshot s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YP R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(Yej en fin t bs tx Ft _).
refine(YiRt en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Build_record_table 64 52 56 8)tab rv Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ Ms AtE)Te _).
left;exists(YE bs),value;auto.
- pose proof(path_mapped _ _ _ _ Ms At)as M.
destruct(YfrL QG.entry_call start s t hp log tab(YE bs)rn ret M H Lim Fit J Cap T K N At Run)as[Same|(en&fin&rv&next&AtE&Ev&Ft&Te&Ke&Aln&Span&Ge&De&Be&Jf)].
+destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(region_snapshot s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YP R H Dom Byte Own Before After _).
intros a _ _;rewrite(f_equal fst Same:memory t=memory s);reflexivity.
+destruct(YgWC s en bs tx log msg fence first hp next _ rn tab owns M R H Aln Span Before After Own O N Slot Ge De Be Jf)as(Pen&Hen&Se&r&A&Tr).
refine(Ych s en t bs tx(region_snapshot s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp log YP R H De Be Own Before After(fun a E Gap=>Jf a(or_introl E)ltac:(lia)))_).
refine(Yej en fin t bs tx Ft _).
refine(YiRt en fin bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(Build_record_table 64 52 56 8)tab rv Pen ltac:(cbn;auto 10)Se(path_mapped _ _ _ _ Ms AtE)Te _).
now right.
Qed.
End QcUC.
Module QcUD.
Import QC5.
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
Import Qio Qbt Qbf QaB QFa QbO5 QbIo QbFi QbO3 QeS Qas QT QU Qyx Qeu QME Qwr QwW Qvo QnC QgJ QaE QQ Qba Qbe Qax Qac QJV Qk2 Qaf Qaq QbME QJ QgY QcUC QcP QY QaJ QN SiteTracker QG Qaz Qbz QIJ Qae QaA QanS Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import ListNotations.
Import list.
Import alist.
Lemma YiSo {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:let buf:=YE bs in w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->Yeh s t(w2n buf)52 ->Yak s bs pl rows n bo arr tx log builder msg fence first ->QcP.account_snapshot s t bs tx.
Proof.
intros buf Low High G D B W RM.
pose proof RM as(hp&old&fresh&warm&H&_).
refine(region_snapshot s t bs pl rows n bo arr tx log builder msg fence first hp buf 64 RM H D B _ Low High _).
- left;apply active_key_region.
- intros a End Away;apply W;lia.
Qed.
Theorem YiSp {F}(start u t:state 64 F)f rest ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L:let args:=Yfwr::Var Local(strlit "k")::rest in let site:=panLang.Call(Some(None,None))f args in let builder:=BuilderKeyBuffer buf in mapped start ->reached QG.entry_call start site u ->f=strlit "jset" \/f=strlit "jdel" ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya u(strlit "k")(YE bs) ->YbN u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ->evaluate(Seq site(panLang.Return(panLang.Const(n2w 0))),u)=(Some(panSem.Return ret),t) ->Yak t bs pl rows n bo arr tx log builder msg fence first ->QcP.account_snapshot u t bs tx.
Proof.
intros args site builder M At Kind Before After Key Rows Run Post.
destruct(seq_call_ret _ _ _ _ _ _ Run)as(mid&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbP _ _ u mid None Call Logic.I)as(vs&b&ls&rt&v&z&A&D&Body&_& ->).
assert(En:QJ.entry_call u f args b ls rt).
{ exists vs;exact(conj A(conj D(Y2O _ _ _ _ _ Call))). }
pose proof(YN _ _(proj1 M)_ _ At)as C.
pose proof Rows as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_) &_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&Ts&_&Tx&_).
destruct(YeVt u f tx 64 _ b ls rt C Kind Ts En)as(tab&T&Slot).
pose proof(Yfwq u f Yfwr rest b ls rt _ C Kind Key En)as K.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(Yc2 u en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rows)as Inp.
refine(Ych u en _ bs tx(Yej u u en bs tx eq_refl(Yjc u bs tx))_).
refine(Yej en z(empty_locals(set_locals(locals u)z))bs tx eq_refl _).
refine(YiSn start en z bs pl rows n bo arr tx log buf msg fence first floor kbuf address lo L tab v M Inp Before After Slot T K _(Ycu(empty_locals(set_locals(locals u)z))z _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)).
assert(Here:YJ site f args)by(split;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At(Qk2.call_child _ _ _ _ _ _ _ Here En))as Visit.
destruct Kind as[->| ->].
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeVv)as ->.
destruct(YfrR false start en(proj1 M)Visit)as(_&_&_&_&Value).
destruct(Value eq_refl)as(val&V).
left;exists val;exact(conj V(conj Visit Body)).
- pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeVw)as ->.
right;exact(conj Visit Body).
Qed.
Theorem YiSq {F}(start e t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret:let builder:=BuilderKeyBuffer buf in let P:=fun s=>YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start YAC e ->Yaj bs tx ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals e)sk_key=Some(ValWord(YE bs)) ->sok(params(strlit "set_transient_storage"))e ->P e ->evaluate(YAC,e)=(Some(panSem.Return ret),t) ->Yak t bs pl rows n bo arr tx log builder msg fence first ->QcP.account_snapshot e t bs tx.
Proof.
intros builder P M0 At(Early&_)KeyGap After Sk So Rows Run Post.
assert(Before:w2n bs+80<=w2n log)by lia.
pose proof(path_mapped _ _ _ _ M0 At)as M.
pose proof Rows as(_& (_&_&_&_&_&R&_) &_).
pose proof(proj1 M)as C.
destruct(So(strlit "value")(Comb[One;One;One;One])ltac:(vm_compute;reflexivity))as(vv&Lv&Sv).
destruct(shape4 vv Sv)as(w1&w2&w3&w4& ->).
pose proof R as(h&_&_&_&Hp&Al&Hi&_&TxF&FM&MF&FH&_&_&_&_&_&_&_&Bnd).
assert(Fit:w2n(YE bs)+52<=scratchStart)by(change scratchStart with 2952790016;rewrite YGa in Hi;lia).
cbn[YAC Yh guestFn_set_transient_storage body]in Run.
destruct(Yxm YAC e e t _ _ _ _ _ ret(lr0 _ _)Run)as(b1&ls1&rt1&v1&z1&t1&En1&Run1&L1&Post1& ->).
pose proof(QgJ.lookup_body e _ _ _ _ _ _ _ _ C En1 YeVz)as ->.
destruct(YjU(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(change scratchStart with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia)Run1)as(G1&W1).
pose proof(YGf(set_locals ls1(dec_clock e))z1(YE bs)v1 C Sk ltac:(pose proof(w2n_lt tx);lia)Run1)as Ekey.
set(x1:=set_var(strlit "k")v1(set_locals(locals e)z1))in*.
destruct(Yxm _ _ _ _ _ _ _ _ _ _ L1 Post1)as(b2&ls2&rt2&v2&z2&t2&En2&Run2&L2&Post2& ->).
pose proof(Ydb _ _ _ _ C L1)as C1.
destruct En2 as(vs2&_&D2&_);rewrite C1 in D2.
pose proof(Yb3 8(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)vs2 b2 ls2 rt2 D2(set_locals ls2(dec_clock x1))z2 _ C1 Run2)as Data.
injection Data as W2 G2.
set(x2:=set_var(strlit "z")v2(set_locals(locals x1)z2))in*.
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
destruct(evaluate_invariants _ _ _ _ Run2)as(Dom2&_&B2&_).
assert(W:forall a,w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a ->memory x2 a=memory e a).
{ intros a Good;change(memory z2 a=memory e a);rewrite W2;exact(W1 a Good). }
assert(R2:P x2).
{ exact(YD2 e x2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Early KeyGap After(eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W Rows). }
pose proof(YiSo e x2 bs pl rows n bo arr tx log builder msg fence first Early ltac:(lia) (eq_trans G2 G1) (eq_trans Dom2 D1) (eq_trans B2 B1)W R)as Pair2.
assert(K2:Ya x2(strlit "k")(YE bs)).
{ unfold Ya,x2,x1;lk;now rewrite Ekey. }
lazymatch goal with|-QcP.account_snapshot _ ?last _ _=>pose proof(Ycu last t2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)as Tables2;refine(Yej e t2 last bs tx eq_refl _)end.
destruct(YfhA _ _ _ _ _ _ _ L2 Post2)as[(Ly&Ey)|[(Ln&En)|(u&Bad)]].
- refine(Ych e x2 t2 bs tx Pair2 _).
exact(YiSp start x2 t2(strlit "jdel") []ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _(lrs _ _ _ _ _ _ Ly(l_seql _ _ _))))) (or_intror eq_refl)Before After K2 R2 Ey Tables2).
- pose proof(Ydb _ _ _ _ C Ln)as C2.
destruct(Yxm _ _ _ _ _ _ _ _ _ _ Ln En)as(b4&ls4&rt4&v4&z4&t4& (vs4&A4&D4&_) &Run4&L4&Post4& ->).
rewrite C2 in D4.
destruct(Yed _ _ _ _ _ _ _ _ Yey D4)as(size& -> &N4& ->).
cbn[extra.OPT_MMAP eval]in A4;injection A4 as<-.
destruct(Yd8(set_locals ls4(dec_clock x2))z4(n2w 32)v4 C2 N4 Run4)as(p0&Pp&Room&Lim& -> &Mem&G4).
change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G2 in Pp.
change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord p0))in Pp;rewrite G1 in Pp.
change(Yn e p0)in Pp;unfold Yn in Hp,Pp;rewrite Hp in Pp;injection Pp as<-.
specialize(Room Hi);change(w2n(n2w 32:word 64))with 32 in Room.
set(x4:=set_var(strlit "v")(ValWord h)(set_locals(locals x2)z4))in*.
destruct(YaG(panLang.Store(Var Local(strlit "v")) (Var Local(strlit "value")))_ x4 t4 ret eq_refl Post4)as(x5&E5&Rest).
pose proof(lrs _ _ _ _ _ _ L4(l_seqr _ _ _ _ E5))as L5.
destruct(YeTd _ _ _ _ E5)as(Names&G5&_&Writes).
assert(Keep:forall a,w2n a+8<=w2n h ->memory x5 a=memory x2 a).
{ intros a Earlier.
rewrite Writes;[change(memory z4 a=memory x2 a);rewrite Mem;reflexivity|].
assert(V:FLOOKUP(locals x4)(strlit "value")=Some(panSem.RStruct[Val w1;Val w2;Val w3;Val w4]))by(unfold x4,x2,x1;lk;exact Lv).
intros dst v D E;cbn[eval]in D,E;rewrite V in E;unfold x4 in D;rewrite Ypo in D.
injection D as<-;injection E as<-;apply YeLJ;[exact Earlier|].
change(w2n h+8*4<dimword 64);pose proof(w2n_lt(Yac h(n2w 32)));lia. }
set(stop:=Yac h(n2w 32))in*.
assert(G:globals x5=globals x2|+ (strlit "heap_ptr",ValWord stop))by exact(eq_trans G5 G4).
assert(RestG:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals x5)k=FLOOKUP(globals x2)k).
{ intros k Ne;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence. }
destruct(evaluate_invariants _ _ _ _ Run4)as(D4' &_&B4&_).
destruct(evaluate_invariants _ _ _ _ E5)as(D5&_&B5&_).
assert(R5:P x5).
{ refine(YxN x2 x5 h stop bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L R2 _ _ Before After).
- constructor.
+unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+unfold Yn;rewrite G,FLOOKUP_UPDATE;destruct(decide _);congruence.
+unfold stop,Yac;apply aligned_align.
+lia.
+apply RestG;discriminate.
+apply RestG;discriminate.
+exact(eq_trans D5 D4').
+exact(eq_trans B5 B4).
+exact Keep.
- intros k In;apply RestG;destruct In as[<-|[<-|[<-|[]]]];discriminate. }
lazymatch goal with|-QcP.account_snapshot _ ?last _ _=>pose proof(Ycu last t4 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Tables2)as Tables4;refine(Yej e t4 last bs tx eq_refl _)end.
assert(K5:Ya x5(strlit "k")(YE bs))by(unfold Ya;rewrite Names;unfold x4;lk;exact K2).
refine(Ych e x2 t4 bs tx Pair2 _).
refine(Ych x2 x5 t4 bs tx _ _).
+pose proof R2 as(_& (_&_&_&_&_&RM2&_) &_).
pose proof R5 as(_& (_&_&_&_&_&RM5&_) &_).
refine(region_snapshot x2 x5 bs pl rows n bo arr tx log builder msg fence first h log YP RM2 _(eq_trans D5 D4') (eq_trans B5 B4)ltac:(left;left;right;right;right;left;right;split;reflexivity)Before After(fun a E _=>Keep a E)).
unfold Yn;change(FLOOKUP(globals z2)(strlit "heap_ptr")=Some(ValWord h));rewrite G2;change(FLOOKUP(globals z1)(strlit "heap_ptr")=Some(ValWord h));rewrite G1;exact Hp.
+exact(YiSp start x5 t4(strlit "jset") [Var Local(strlit "v")]ret bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L M0 ltac:(exact(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _(lrs _ _ _ _ _ _ L5(l_seql _ _ _))))) (or_introl eq_refl)Before After K5 R5 Rest Tables4).
- rewrite evaluate_eqn in Bad;cbn[evaluate_body]in Bad;rewrite fix_clock_evaluate in Bad.
destruct(evaluate _)as[[o|]z]in Bad;[discriminate|rewrite evaluate_eqn in Bad;discriminate].
Qed.
End QcUD.
Module QcUE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaD QlK Qfa Qbf QbO9 Qtq QMm QbO7 QFa QbIn QbO6 QbIq QbOa QbIp Qas QZ QT Qa4 QD2 Qvo Qaa Qap QgJ QaE QaV QsI QQ Qba Qzo Qf2 Qac QdF Qk2 Qct QJ Qaj QJE QcUD QcUC QcP Qfz Qb5m QY QN Qau QzW SiteTracker QG QMy Qaz Qbz Qae Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiSr {F}(start h t:state 64 F)bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ev rec kb r:let builder:=BuilderKeyBuffer buf in let Q:=fun x=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L in mapped start ->reached QG.entry_call start(Yh guestFn_op_tstore)h ->rfq h bs pl rows n bo arr tx log builder msg fence first(YDg ev kb) ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals h)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx -> (forall tab,Yl h tx 64=Word tab ->w2n log+YP<=w2n tab) ->Ya9 h ev rec ->Q h ->evaluate(Yh guestFn_op_tstore,h)=(r,t) ->Yah r ->Q t/\QcP.account_snapshot h t bs tx/\(forall a,YfyX bs pl rows n bo arr tx log builder fence first kb a ->memory t a=memory h a) /\Ya9 t ev rec.
Proof.
intros builder Q M0 Site Rh Ev Fr Gap Kb Low Kgap KeyGap After Sk Order Floor Live Rows Run Good.
pose proof(path_mapped _ _ _ _ M0 Site)as M.
pose proof Rows as(_& (_&_&_& (hp0&_&_&_&_&_& (_&_&_&_&_&_&J&Cap&_) &_) &_& (hp&_&_&_&_&_&Max&_&TxEnd&FM&MF&FH&_&_&_&_&_&_&_&Bnd) &_) &_).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Fit:w2n kb+32<=scratchStart)by(change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
assert(Adr:YD tx 72(tx+n2w 64)%w)by(unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia).
assert(Tx:forall a,YfyX bs pl rows n bo arr tx log builder fence first kb a ->w2n a+8<=scratchStart)by(intros a(_&_&_&b&len&Rg&Cell);pose proof(Bnd b len Rg);unfold YD in Cell;change scratchStart with 2952790016;change(w2n Yy)with 2952790016 in Max;lia).
set(P:=fun x=>Q x/\QcP.account_snapshot h x bs tx/\(forall a,YfyX bs pl rows n bo arr tx log builder fence first kb a ->memory x a=memory h a) /\Ya9 x ev rec).
assert(Move:forall x y,mapped x ->Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Mx E D B(Rx&PairX&Slot&Current).
split;[|split].
2:{ pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(top&_&_&_&Ptr&_).
refine(Ych h x y bs tx PairX(region_snapshot x y bs pl rows n bo arr tx log builder msg fence first top log YP RM Ptr D B ltac:(left;left;right;right;right;left;right;split;reflexivity)Before After _)).
intros a _ _;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
2:{ split;[rewrite(f_equal fst E:memory y=memory x);exact Slot|exact(YiU x y ev rec E Current)]. }
refine(YzW x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After _ Rx).
refine(conj(f_equal snd E)(conj D(conj B _)));intros;rewrite(f_equal fst E:memory y=memory x);reflexivity. }
refine(Y1j(Yh guestFn_op_tstore)h P Move YLJ _ M tstore_checked r t(conj Rows(conj(Yjc h bs tx)(conj(fun _ _=>eq_refl)Live)))Run _).
2:{ destruct r;exact Good||contradiction. }
intros site f args Ch Here.
unfold YLJ in Ch;apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch];[apply orb_true_iff in Ch as[Ch|Ch]|]|].
- assert(Types:YAS f=true \/f=strlit "charge_gas").
{ unfold Yux in Ch;apply orb_true_iff in Ch as[H|H];[now left|right;now apply bool_decide_spec in H]. }
assert(Stack:YcN f=true).
{ destruct Types as[T| ->];[|reflexivity].
apply existsb_exists in T as(q&I&E);apply bool_decide_spec in E;subst q.
destruct I as[<-|[<-|[<-|[]]]];reflexivity. }
apply Ytz;intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(YDF _ h x ev rec M Fr site f args Stack Here x b ls rt o z At(conj Current(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(StackZ&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[|split].
2:{ pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(top&_&_&_&Ptr&_&MaxX&_).
refine(Ych h x z bs tx PairX(region_snapshot x z bs pl rows n bo arr tx log builder msg fence first top log YP RM Ptr D B ltac:(left;left;right;right;right;left;right;split;reflexivity)Before After _)).
intros a End _;apply LowW;exact(N.le_trans _ _ _ End MaxX). }
2:{ split;[intros i Hi;rewrite LowW by exact(Tx i Hi);exact(Slot i Hi)|exact StackZ]. }
pose proof Rx as(_& (_&_&_&_&_& (top&_&_&_&Ptr&A&Lim&_) &_) &_).
refine(YxN x z top top bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Rx _ _ Before After).
+constructor;[exact Ptr|unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B|].
intros a End;apply LowW;exact(N.le_trans _ _ _ End Lim).
+intros key In;destruct En as(vs&_&Lookup&_).
pose proof(path_mapped _ _ _ _ M At)as Mx;rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbM key 7 f((proj1(forallb_forall _ _))Check f(YCc f Stack))vs b ls rt Lookup(set_locals ls(dec_clock x))z o(proj1 Mx)Body).
- intros x b ls rt o z At W(vs&A&Lk&_)Body Flow.
pose proof(Ydb _ _ _ _(proj1 M)At)as C;rewrite C in Lk.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(Move x z(path_mapped _ _ _ _ M(Y8 _ _ _ _ At)) (Yb3 8 f Ch vs b ls rt Lk(set_locals ls(dec_clock x))z o C Body)D B W).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
destruct(Yxe guestFn_op_tstore h x z site args b ls rt o kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb Fit At Here En Body Flow)as(G&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
split;[exact(Y5j x z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L kb Low Kgap Before After G D B Words Rx)|split].
+pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(top&_&_&_&Ptr&_).
refine(Ych h x z bs tx PairX(Y1A x z bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)D B _)).
intros hi a _ L0 _ _ _;apply Words;right;lia.
+split.
*intros i Hi;rewrite Words by exact(proj1 Hi);exact(Slot i Hi).
*apply(YfyW x z ev rec Fr Current);[intros k _;now rewrite G|].
intros a A;exact(Words a(or_intror(N.le_trans _ _ _ Fit A))).
- apply bool_decide_spec in Ch;subst f.
intros x b ls rt o z At(Rx&PairX&Slot&Current)En Body Flow.
assert(Fit64:w2n kb+32<=dimword 64)by(pose proof(w2n_lt bs);lia).
destruct(YeW8 h x bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt M Rh Ev Fr Kb Fit64 At Here En)as(_&_&G).
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
pose proof(YfyW x z ev rec Fr Current(Yfh8 x z args b ls rt o C En Body) (YfhC h x z bs pl rows n bo arr tx log builder msg fence first ev kb site args b ls rt o M Rh Ev Fr Kb Fit64 Before After J Cap Sk Order At Here En Body Flow))as End.
assert(Quiet:YeU(strlit "set_transient_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(ret& ->).
pose proof(QzW.entry_sok _ _ _ _ _ _ C En)as So.
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YeW9)as ->.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Site(Y8 _ _ _ _ At))as Hit.
destruct(Yfwu start en z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qk2.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk) (fun tab F0=>Floor tab(eq_trans(eq_sym(Slot(tx+n2w 64)%w(YfyY bs pl rows n bo arr tx log builder fence first kb _ Kgap Before KeyGap After TxEnd(or_introl Adr))))F0))So(Yc2 x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body)as(Rz&PairEn&Keep).
split;[exact Rz|split].
+pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
refine(Ych h x z bs tx PairX _).
refine(Ych x en z bs tx(Yej x x en bs tx eq_refl(Yjc x bs tx))_).
exact(YiSq start en z bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo L ret M0(reached_child _ _ _ _ _ _ Hit(Qk2.call_child _ _ _ _ _ _ _ Here En))Order KeyGap After ltac:(rewrite G;exact Sk)So(Yc2 x en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo L Before After eq_refl Rx)Body RMz).
+split;[|exact End].
intros i Hi;pose proof Hi as(_&KeyAway&Away&b0&len&Rg&Cell).
exact(eq_trans(Keep b0 len i Rg Cell Away KeyAway)(Slot i Hi)).
Qed.
End QcUE.
Module QcUF.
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
Import QaD QbrP QbrO QbNd QFa Qas QZ QhH QKZ QD2 QKm Qvo QaF Qap Qzs Qyf QaE QQ Qac Qct QJ QgY Qaj QJE Qtw QcUE QcP QaJ QN QG QaT Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition dispatch_snapshot {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first(y:state 64 F):=Yak y bs pl rows n bo arr tx log builder msg fence first/\ QcP.account_snapshot s y bs tx.
Lemma YiSs {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:let Q:=dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first in forall x y,YW3 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y.
Proof.
intros Q;intros x y[F0|(_&D0&B0&Keys&_)]Mem(RM&Snap).
- split;[exact(Ycu x y _ _ _ _ _ _ _ _ _ _ _ _ F0 RM)|exact(Yej s x y bs tx F0 Snap)].
- split.
+exact(proj1(Yh55 bs pl rows n bo arr tx log builder msg fence first x x y(conj RM(Yh4y x x bs tx msg eq_refl))D0 B0(fun key J=>Keys key(in_or_app _ _ _(or_introl J)))Mem)).
+refine(Ych s x y bs tx Snap(Y5z x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)D0 B0 _)).
intros a _ End _ _;exact(Mem a End).
Qed.
Theorem YiSt input ctxt s0 k s t ev rec bs pl rows n bo arr tx log buf msg fence first floor kbuf address lo items:let builder:=BuilderKeyBuffer buf in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz s ->w2n log+YP<=w2n tx ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->Ya9 s ev rec ->Yav s ->YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->QcP.account_snapshot s t bs tx.
Proof.
intros builder D start M Site After Fr Gap Lim Live Links Rows Fetch Run.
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
pose(Q:=dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first).
pose proof(YiSs s bs pl rows n bo arr tx log builder msg fence first)as Keep.
assert(Result:YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Q t/\Ya9 t ev rec).
2:{ exact(proj2(proj1(proj2 Result))). }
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
destruct(YiSr start h y bs pl rows n bo arr tx floor log kbuf address buf msg fence first lo items ev rec kb r M Hit Ready(proj1 Stack)Fr Gap ltac:(rewrite G;exact Key)Lo ltac:(lia)KeyGap After ltac:(rewrite G;exact K0)Order F Stack H Body Good)as(Ry&Snap&Same&St).
split;[exact Ry|split;[|exact St]].
pose proof Ry as(_& (_&_&_&_&_&RB&_) &_).
exact(conj RB(Ych s h y bs tx(Yej s s h bs tx Eq(Yjc s bs tx))Snap)).
Qed.
End QcUF.
Module Q0a.
Import QcTp QcP QgY QaJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkZ QaB QiD QbIM Qas QZ QT QU Qco Qap QQ Qhl Qbu Qbr Qab Qbv Qbj QkB QN Qat QaT Qc9 Qjf Q3n QVT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import alignment.
Theorem YiSu {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r addr ret:YH ev ->Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yo r) ->Yl s msg 152=Word(Yo r) ->Ya s(strlit "addr")addr ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->QcP.account_snapshot s t bs tx.
Proof.
intros Fr C M Ev S168 S152 Addr Run.
set(tab:=Yo r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycr s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yl s ev 168=Word(load_table(memory s)ev 168))by apply Ybx.
assert(Tab:load_table(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaG warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydh s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Yhb 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Yfl s ev 168(load_table(memory s)ev 168)Ev D(Ybx s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
refine(Yej s fin t bs tx FrT _).
refine(Ych s en fin bs tx(Yej s s en bs tx eq_refl(Yjc s bs tx))_).
refine(YiRs en fin bs pl rows n bo arr tx log builder msg fence first true(Build_record_table 152 20 24 4) (Yo r)rv(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl C) (or_introl eq_refl)S152 M eq_refl _).
left;exists addr,(n2w 1);exact(conj eq_refl(conj eq_refl SetCall)).
Qed.
Theorem YiSv {F}(s t:state 64 F)ev bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first r addr c ret:YH ev ->Yak s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 168=Word(Yo r) ->Yl s msg 152=Word(Yo r) ->Ya s(strlit "addr")addr ->Ya s(strlit "c")c ->evaluate(Yh guestFn_warm_after_charge,s)=(Some(panSem.Return ret),t) ->QcP.account_snapshot s t bs tx.
Proof.
intros Fr C M Ev S168 S152 Addr Cw Run.
change(evaluate(panLang.Seq(panLang.If YJB YZN panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaG(panLang.If YJB YZN panLang.Skip)_ s t ret eq_refl Run)as(u&Guard&End).
assert(EndFrame:Yj t=Yj u).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
refine(Yej s u t bs tx EndFrame _).
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
cbn[YJB eval]in Guard;unfold Ya in Cw;rewrite Cw in Guard;cbn[ValWord word_cmp]in Guard.
destruct(bool_decide(c=n2w 3000)).
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Guard.
destruct(Ydh s u None _ _ Guard)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &WCall&Inner&_).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of WCall with evaluate(_,?st)=_=>set(en:=st)in*end.
refine(Yej s fin u bs tx Inner _).
refine(Ych s en fin bs tx(Yej s s en bs tx eq_refl(Yjc s bs tx))_).
exact(YiSu en fin ev bs pl rows n bo arr tx log builder msg fence first r addr rv Fr(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl C)M Ev S168 S152 eq_refl WCall).
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Guard.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-;exact(Yjc s bs tx).
Qed.
Lemma YiSw {F}(s t o:state 64 F)root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b c ck:mapped s ->Yco o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b s ->Ya s(strlit "addr")(ev+n2w 240)%w ->Ya s ck c ->evaluate(Yyb ck,s)=(None,t) ->QcP.account_snapshot s t bs tx.
Proof.
intros M(N&Ix&LF&LH)Addr Cw E.
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
pose proof LF as((Act&_) &RM& (fl&Rows) &Links).
pose proof RM as(hp&old&fresh&warm&Hp&Al&Lim&_).
pose proof(YyC s bs tx hp msg fence first _ ev fl a b RM Hp Rows(proj1 Links)(proj2 Links))as Rows'.
pose proof Rows' as(TA&_&Bytes&_&Row&_&_).
assert(S168:Yl s ev 168=Word(Yo a))by(rewrite TA;apply Ybx).
assert(S152:Yl s msg 152=Word(Yo a))by(rewrite TA,(proj1 Links);apply Ybx).
destruct(Ydh s t None _ _ E)as(bd&ls&sh&rv&z& (vals&Read&L&_) &Body&Ft&Loc).
cbn[extra.OPT_MMAP eval]in Read;unfold Ya in Addr,Cw;rewrite Addr,Cw in Read;injection Read as<-.
assert(Fn:FLOOKUP Yi(strlit "warm_after_charge")=Some([(strlit "addr",One);(strlit "c",One)],(Yh guestFn_warm_after_charge,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
refine(Yej s z t bs tx Ft _).
refine(Ych s en z bs tx(Yej s s en bs tx eq_refl(Yjc s bs tx))_).
exact(YiSv en z ev bs pl rows n bo arr tx log builder msg fence first a(ev+n2w 240)%w c rv Fr(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)M Act S168 S152 eq_refl eq_refl Body).
Qed.
End Q0a.
Module QcUG.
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
Import Qjr QbNb Qhr Qml QcD Qju Qhe QyT Qbcf Qc7 Qas QT Qag QU QO1 Qan QaF QP6 Qah QQ QbF QtJ Qnz Qx7 QbA4 QYW Q2b Qac Qai Qp9 Qaf QJ QbR QgY Qnu QY Qbh QaJ QaR QQ6 QN Qau QG Qae Qby QzD.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Lemma YiSx(base:word 64)input ctxt initial k sys s t ret0 lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop)(s0:state 64 HostMemory.HostMemory):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret0),t) ->lower<=clock t ->reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_get_account)s ->Ya1 start base ->owns base 40 ->w2n YG<=w2n bs ->owns(n2w 88)(w2n bs+80-88) ->YIM(Yh guestFn_get_account)s(fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first/\Y7 u bs tx msg fence first owns/\frozen owns base s0 u).
Proof.
intros D start Root U P Run Low Sys At Work Below Sponge P88 en last v AtW(Rm&Ro&Fz)Read.
destruct(Yf4d input ctxt initial k s t ret0 lower bs pl rows n bo arr tx log builder msg fence first owns D Root U P Run Low Sponge P88 en last v AtW(conj Rm Ro)Read)as(Rl&Rol).
split;[exact Rl|split;[exact Rol|]].
pose proof(QY.reached_trans _ _ _ _ _ _ Root AtW)as Visit.
destruct Work as(Front&_&_&nib&Nib&Before).
pose proof(eq_trans(Y22 input ctxt initial k sys after_block_read en D Sys(QY.reached_trans _ _ _ _ _ _ At AtW))Nib)as NibNow.
pose proof Rm as(hp&old&fresh&warm&H&Al&Hi&BsTx&TxF&Fence&Msg&First&Bs&_).
pose proof Ro as(h&os&fs&ws&Hh&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yn in Hh,H;rewrite H in Hh;injection Hh as<-.
pose proof(Bounds base 40 Below)as Fit.
pose proof(Ya7 _ _ _ _ _ _ _ _ AtW Run Read)as Tl.
destruct(YyS input ctxt initial k en last lower base hp nib v D Visit U P ltac:(lia)H Al ltac:(lia)Front NibNow Before Read)as(next&Hn&Aln&Span&BG&TG&Dom&Be&Keep).
intros a T;rewrite(Keep a(proj1 T)(Yfvi base en bs tx msg fence first owns hp a Ro H T));exact(Fz a T).
Qed.
Local Lemma tracked_account(base:word 64)input ctxt initial k root scope s t ret bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first(owns:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let RM:=fun u=>Yak u bs pl rows n bo arr tx log builder msg fence first in let RO:=fun u=>Y7 u bs tx msg fence first owns in reached QG.entry_call start root scope ->reached root scope(Yh guestFn_get_account)s ->RM s ->RO s ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n YG<=w2n bs ->forall key,(account_key_phase true s tx key/\Yfv s bs key \/Yfp s tx 8 20 key/\Yfp s bs 72 20 key) ->Ya s(strlit "addr")key ->YIM root scope(fun u=>RM u/\RO u/\frozen owns base s u) ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->RM t/\RO t/\frozen owns base s t.
Proof.
intros D start RM RO Root Visit Tables TablesO BsR TxR MsgR Sponge key Mode Ka Witness Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ guestAst _ initial D)]).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
refine(YMw input ctxt initial k root scope s t ret(fun u=>RM u/\RO u/\frozen owns base s u)D Root Visit(conj Tables(conj TablesO(fun a _=>eq_refl)))_ _ _ _ Run).
- intros u v E(A&B&C);exact(conj(Ycu u v bs pl rows n bo arr tx log builder msg fence first E A)(conj(YhE u v bs tx msg fence first owns E B)(frozen_frame owns base s u v E C))).
- intros u(Live&_);destruct Live as(hp&old&fresh&warm&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u v hp next(A&B&C)Fr;split;[exact(YIP u v bs pl rows n bo arr tx log builder msg fence first hp next A Fr)|split;[exact(YuI u v bs tx msg fence first owns hp next B Fr)|]].
intros a T;rewrite(table_older_words _ _ _ _ Fr a(Yfvi base u bs tx msg fence first owns hp a B(table_heap_before _ _ _ _ Fr)T));exact(C a T).
- intros en last v At Fr Ad(A&B&C)Opt.
destruct Mode as[(Kp&Kb)|(Kp&Kb)].
2:{ exact(resident_frozen root scope en last s base key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR(YoZ s en tx 8 20 key Fr Kp) (YoZ s en bs 72 20 key Fr Kb)(Ad key Ka)Witness Opt). }
pose proof(account_key_phase_frame true s en tx key Fr Kp)as Phase.
pose proof(Yi7 s en bs key Fr Kb)as Block.
pose proof(Ad key Ka)as Addr.
exact(Yfvh base root scope en last s key v bs pl rows n bo arr tx log builder msg fence first owns Ms At A B C BsR TxR MsgR Phase Block Addr Witness Opt).
Qed.
Theorem YiSy input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya1 start ws ->w2n YG<=w2n bs ->forall key,(account_key_phase true s tx key/\Yfv s bs key \/Yfp s tx 8 20 key/\Yfp s bs 72 20 key) ->Ya s(strlit "addr")key ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm s ws bs ->Ycm t ws bs/\ YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge key Mode Ka Prefix Placed.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys At)as Visit.
pose proof(YN _ start(evaluate_decls_functions _ guestAst initial D)_ _ Visit)as Code.
pose proof(YG4 s ws item kb bs pl rows n bo arr tx log builder msg fence first Prefix)as Tables.
set(O:=YnU ws item bs pl rows n bo arr tx log builder fence first).
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(P88:O(n2w 88)(w2n bs+80-88))by(left;left;left;right;right;right;right;right;split;reflexivity).
assert(WsR:O ws 40)by(right;left;split;reflexivity).
pose proof Prefix as((hp&H&Al&Lim&Low&C) &Gap&Buf&h&old&fresh&warm&Layout&_).
assert(RM:Yak s bs pl rows n bo arr tx log builder msg fence first)by(exists h,old,fresh,warm;exact Layout).
destruct(tracked_account ws input ctxt initial k(Yh guestFn_get_account)s s t ret bs pl rows n bo arr tx log builder msg fence first O D Visit(reached_root _ _)RM Tables BsR TxR MsgR Sponge key Mode Ka(YiSx ws input ctxt initial k sys s t ret lower bs pl rows n bo arr tx log builder msg fence first O s D Visit U P Run Time Sys At Work WsR Sponge P88)Run)as((stop&_&_&_&Ptr&A&Cap&_) &Post&Keep).
split.
{ apply(Yhg s t ws bs item kb pl rows n bo arr tx log builder msg fence first Prefix Placed).
intros a L U0;apply Keep;split;[lia|].
exists(n2w 88),(w2n bs+80-88);split;[exact P88|].
unfold YD;change(w2n(n2w 88:word 64))with 88.
change sourceBase with 2701131776 in Low;lia. }
refine(YRo t ws item kb bs pl rows n bo arr tx log builder msg fence first _ Gap Buf Post).
exists stop;refine(conj Ptr(conj A(conj Cap(conj Low _)))).
destruct(YfYp s t(w2n hp)ret Code(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(next&N&Grow&_).
unfold Yn in Ptr;rewrite Ptr in N;injection N as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&B&_).
refine(Yjd s t hp stop ws item C Grow _ Dom B _).
- exact(Yao _ _(proj1 ws_pointer_after_init) (Yh guestFn_get_account,s)Code eq_refl _ _ Run).
- intros b len a Reg Cell;apply Keep;split;[|exists b,len;exact(conj(or_intror Reg)Cell)].
destruct Cell as(L&_);destruct Reg as[(-> & ->)|Seg];[exact L|].
destruct C as(_&_&_&Bound&Ready).
pose proof(YuG s hp item Ready b len Seg);lia.
Qed.
End QcUG.
Module QcUH.
Import QPD Q0a QcP QJE QaD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qfa QiD QXh QbIR QYN QbWG QMm QyT QVT QbWU QFa QbWO QbIM Qas Qgu QU Qkq QoG Qaw Qan Qvo QaF Qaa Qc0 Qah QrX QaE Qf8 QaV Qbo QtB QdE QQ QbF Qbu Qfx Qac Qai Qct QJ QbR Qec Qab Qaj QcUG QY QN Qkc QG QMy Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YiSz input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b floor kbuf address lo items ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxC(panLang.DecCall(if ext then strlit "code" else strlit "a")(YRe ext)(Yxh ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeo(effect_function YcN 3)T=true -> (Yeo(effect_function YcN 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->Ya1 start ws ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->let C:=fun x=>YoV x ws item kb bs pl rows n bo arr tx log builder msg fence first in let Rows:=fun x=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in(ext=true ->forall en z v aa ak,reached main sys(YCV ext)en ->YZ en ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YCV ext,en)=(Some(panSem.Return v),z) ->lower<=clock z ->Rows en ->C en ->(Ya9 z ev rec/\Rows z/\C z) /\QcP.account_snapshot en z bs tx) ->Rows h ->C h ->(Ya9 t ev rec/\Rows t/\C t) /\(QcP.account_snapshot h t bs tx).
Proof.
intros D start main Shape Ct Ch Sys At Work Bh Sponge U P Run Good Low Before After C Rows Code Init Ch0.
set(Snap:=fun x=>QcP.account_snapshot h x bs tx).
assert(Advance:forall x y,Rows x ->Snap x ->memaddrs y=memaddrs x ->be y=be x -> (forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y(_& (_&_&_&_&_&RM&_) &_)Prior Dom Byte W.
refine(Ych h x y bs tx Prior(Y5z x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros q _ End _ _;exact(W q End). }
assert(Op:forall x y,Rows x ->Snap x ->YlR x y ->Snap y).
{ intros x y R X(_&D0&B0&W);exact(Advance x y R X D0 B0 W). }
pose proof(Yjc h bs tx)as Start.
assert(Transport:forall x y,Yj y=Yj x -> (Ya9 x ev rec/\Rows x/\C x) /\(Snap x) ->(Ya9 y ev rec/\Rows y/\C y) /\(Snap y)).
{ intros x y Eq((St&Rx&Cx) &Prev).
split;[|exact(Yej h x y bs tx Eq Prev)].
split;[exact(YiU x y ev rec(f_equal(@Yx _)Eq)St)|].
split;[exact(Yc2 x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Rx)|].
exact(YoN x y ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Cx). }
assert(Operand:forall x y,YlR x y ->C x ->C y).
{ intros x y(G&Dom&Byte&Keep) (Placed&Cache).
split.
- apply(Yhg x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Keep;change(w2n Yy)with scratchStart in Max;lia.
- refine(YzN ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dom Byte Keep Cache);intros;now rewrite G. }
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
destruct(Yff1 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(DoneInv& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[split;[|exact(Op h t Init Start Done)];exact(conj(proj1(proj1(proj2(proj2 DoneInv))))(conj(YzW h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Done Init)(Operand h t Done Ch0)))|apply(Transport l1 t F1)].
pose proof(Op h u1 Init Start Keep1)as Snap1.
pose proof(YzW h u1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep1 Init)as Rows1.
pose proof(Operand h u1 Keep1 Ch0)as C1.
destruct(Yff4 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(Transport l2 l1 F2).
pose proof(Op u1 u2 Rows1 Snap1 Keep2)as Snap2.
pose proof(YzW u1 u2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep2 Rows1)as Rows2.
pose proof(Operand u1 u2 Keep2 C1)as C2.
destruct(Yff2 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(DoneInv& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[split;[|exact(Op u2 l2 Rows2 Snap2 Done)];exact(conj(proj1(proj1(proj2(proj2 DoneInv))))(conj(YzW u2 l2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Done Rows2)(Operand u2 l2 Done C2)))|apply(Transport l3 l2 F3)].
pose proof(Op u2 u3 Rows2 Snap2 Keep3)as Snap3.
pose proof(YzW u2 u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Keep3 Rows2)as Rows3.
pose proof(Operand u2 u3 Keep3 C2)as C3cache.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ split.
2:{ destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exact(Advance u3 l3 Rows3 Snap3 Dom Byte(proj2(proj2(Yt0 chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf)))). }
split;[exact(proj1(Yt0 chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf))|].
split;[|exact(YgKx ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf C3cache)].
exact(Yfex chg u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Lf Before After Rows3). }
pose proof(Yfex chg u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Logic.I Before After Rows3)as Rows4.
pose proof(YgKx ws item kb bs pl rows n bo arr tx log builder msg fence first chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I C3cache)as C4cache.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeO _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWK u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxC u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YIX start u4 lower(strlit "c")M0(Yaa _ _ _ D)U P WarmSite ltac:(lia))as Arena.
assert(Snap4:Snap u4).
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exact(Advance u3 u4 Rows3 Snap3 Dom Byte(proj2(proj2(Yt0 chg u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I)))). }
pose proof(Ych h u4 u5 bs tx Snap4(YiSw u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5))as Snap5.
pose proof(YgL7 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")ws item kb M4(conj N(conj I4(conj LF4(proj2 IS4))))C4cache A4 C4 E5)as C5.
destruct(YK0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
pose proof(YgKm u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")floor kbuf address lo items M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before After Rows4)as Rows5.
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yir _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yxh ext)=Some([(strlit "addr",One)],(YCV ext,YRe ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(Yxh ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yip(Yxh ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Transport last l3 Ft).
pose proof(Ykm u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yft en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YCV ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(Yc2 u5 en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Rows5).
pose proof(YoN u5 en ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl C5)as Cen.
assert(Both:(Ya9 z ev rec/\Rows z/\C z) /\QcP.account_snapshot en z bs tx).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body ltac:(lia)RowsE Cen).
- pose proof(YiRz input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge(proj1(proj2(proj2(proj2 Ben)))) (ev+n2w 240)%w(or_introl(or_intror(conj Hi Fit)))Kaddr)as Sz.
split;[|exact Sz].
assert(Key:Yet en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygo en bs tx _(Yek u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YQF input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
split.
2:{ exact(YiSy input ctxt s0 k sys en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Body ltac:(lia)Work Sponge _(or_introl(conj Kp Kb))Kaddr(proj2 Cen) (proj1 Cen)). }
exact(YgKd input ctxt s0 k en z v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)Sponge Before After _ Kp Kb Kaddr RowsE). }
destruct Both as(HZ&Sz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
pose proof(path_mapped _ _ _ _ Ms Next)as M6.
pose proof(YiU z u6 ev rec eq_refl(proj1 HZ))as St6.
split.
2:{
pose proof(Ych h en z bs tx(Yej h u5 en bs tx eq_refl Snap5)Sz)as Pass.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
refine(Advance u6 last _(Yej h z u6 bs tx eq_refl Pass)Dom Byte(proj2(proj2(Yt0 T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf)))).
exact(Yc2 z u6 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl(proj1(proj2 HZ))). }
split;[exact(proj1(Yt0 T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf))|].
split.
2:{ exact(YgKx ws item kb bs pl rows n bo arr tx log builder msg fence first T u6 last ev rec 3 r Ct M6 Fr St6 Tail Lf(YoN z u6 ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl(proj2(proj2 HZ)))). }
exact(Yfex T u6 last ev rec 3 r bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Ct(path_mapped _ _ _ _ Ms Next)Fr(YiU z u6 ev rec eq_refl(proj1 HZ))Tail Lf Before After(Yc2 z u6 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl(proj1(proj2 HZ)))).
Qed.
End QcUH.
Module QcUI.
Import QgY QJE QcTq QcP QaD QaT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QeO Qbf QaB QbWK QMm QFa QbO5 QT QU Qbg Qeu Qvo Qbk QQJ QaE Qul QQ QcZ Qax Qac QbX Qaj Qac6 Q7M QN Qaz Qak Qad.
Open Scope N_scope.
Import extra.
Local Opaque evaluate Yi guestAst.
Theorem YiT0 {F}(s t:state 64 F)bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ret:let buf:=YE bs in YbN s bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->Ygz s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return ret),t) ->QcP.account_snapshot s t bs tx.
Proof.
intros buf Prefix Cache Lo Hi After M Buf Run.
assert(Floor:w2n buf+64<=w2n tx)by lia.
assert(BeforeLog:w2n bs+80<=w2n log)by lia.
pose proof Prefix as(_& (_&_&_&_&_& (hp&_&_&_&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_) &_) &_).
assert(Interval:forall x y:state 64 F,YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->memaddrs y=memaddrs x ->be y=be x -> (forall p,w2n p+8<=w2n buf \/w2n buf+64<=w2n p ->memory y p=memory x p) ->QcP.account_snapshot x y bs tx).
{ intros x y(_& (_&_&_&_&_&RM&_) &_)Dom Byte K.
refine(Y5z x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)Dom Byte _).
intros p _ _ _ Safe;exact(K p(Safe Lo Hi)). }
destruct(YP0 _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
exact(Interval s t Prefix D B(fun c _=>f_equal(fun m=>m c)(f_equal fst Data))).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s)by exact(reached_byte_order _ _ _ _ At).
assert(Pre:YbN en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
{ refine(YzW s en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After _ Prefix).
exact(conj Ge(conj De(conj Be(fun c _=>f_equal(fun m=>m c)(f_equal fst Before))))). }
assert(Ce:Ygz en tx buf)by(apply(Yx2 s en _ _ Cache Ge);[exact De|exact Be|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfI val(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf).
pose proof(YQ6 entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id).
destruct(YjU entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around).
pose proof(YD2 entry z bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Lo Hi After Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around(Yc2 en entry bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After eq_refl Pre))as Ck.
assert(Centry:Ygz entry tx buf)by(exact(Yx2 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl)).
pose proof(YdaG entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaG(Yep 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaS).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdJ _(Yb3 8)YJD(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
assert(Cu:Ygz u tx buf)by(exact(Yx2 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
pose proof(YgKi u mid bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items buf Mu After(Yc2 z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items BeforeLog After eq_refl Ck)Cu Key Write)as Imid.
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
refine(Ych s mid t bs tx _(Interval mid t Imid D B(fun c _=>f_equal(fun m=>m c)(f_equal fst All)))).
pose proof Ck as(_& (_&_&_&_&_&RM&_) &_).
refine(Ych s u mid bs tx _(YiRu u mid bs pl rows n bo arr tx log builder msg fence first(Build_record_table 40 52 56 8) "k" buf(QgY.Ycu z u _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)ltac:(cbn;auto 8)Mu Key Write)).
refine(Yej s z u bs tx eq_refl _).
refine(Ych s en z bs tx(Interval s en Prefix De Be(fun c _=>f_equal(fun m=>m c)(f_equal fst Before)))_).
destruct(evaluate_invariants _ _ _ _ Make)as(Dom&_&Byte&_).
refine(Interval en z Pre Dom Byte _).
intros p Gap;apply Around;lia.
Qed.
End QcUI.
Module Q09.
Import QPD QcUI QcP.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qx1 QiD QbWL QbWG QbYs QVT QbWW QbZ QFa Qas QT QU QbIP Qan Qvo QaF Qah QRI QRs QaE Qf8 QKi Qul QQ QbF Qba Qac Qai QJ QbR Qec QgY Qab QcUG QcRw QY QaJ QN QG Qaz Qak.
Open Scope N_scope.
Import QkF QiM Qat.
Section TrackCache.
Context(cacheTag:YfQ).
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YiT1 input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target ws row kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YbN ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx(YE bs) ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->Yet ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Ya1 start ws ->YoV ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->YoV ef ws row kb bs pl rows n bo arr tx log builder msg fence first/\ YbN ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\ QcP.account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr Mode Run Work Pc.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof(QY.reached_trans _ _ _ _ _ _ Sys Visit)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yir _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb0 en bs tx)by exact(Yek ex en _ _ eq_refl Idx).
assert(Key:Yet en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YJS true ex en tx target eq_refl A)(YDU ex en bs target eq_refl B)). }
destruct(Ygo en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(Get:reached Yz sys(Yh guestFn_get_account)en).
{ eapply reached_trans;[exact Visit|rewrite Sh;exact In]. }
pose proof(YoN ex en ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pc)as Cen.
pose proof(YiSy input ctxt s0 k sys en z v1 lower ws row kb bs pl rows n bo arr tx log builder msg fence first D Sys Get U P Body ltac:(lia)Work Sponge target(or_introl(conj Kp Kb))Kaddr(proj2 Cen)(proj1 Cen))as PlaceZ.
pose proof(YgKd input ctxt s0 k en z v1 lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge Before After target Kp Kb Kaddr(Yc2 ex en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Prefix))as CacheZ.
destruct(Y7I input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yj5 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yak u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Ygz u1 tx(YE bs))by exact(Yj5 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yir _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yak en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Ygz en2 tx(YE bs))by exact(Yj5 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YON input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(get_code_rows en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2(Yc2 z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)C2(proj1 Order)Gap After Me2 Sk Body2)as Cache2.
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yj last2=Yj u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
split.
{ pose proof(YgLB en2 z2 ws row kb bs pl rows n bo arr tx log builder msg fence first v2(YoN z en2 ws row kb bs pl rows n bo arr tx log builder msg fence first eq_refl PlaceZ)C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Place2.
refine(YoN z2 ef ws row kb bs pl rows n bo arr tx log builder msg fence first _ Place2).
exact(eq_trans Ft1(eq_trans Ft2 Final)). }
split.
2:{
pose proof(YVO input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P Body ltac:(lia)Sponge RMen target(or_introl(conj Kp Kb))Kaddr)as Sacc.
pose proof(YiT0 en2 z2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items v2(Yc2 z en2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl CacheZ)C2(proj1 Order)Gap After Me2 Sk Body2)as Scode.
refine(Ych ex en ef bs tx(Yej ex ex en bs tx eq_refl(Yjc ex bs tx))_).
refine(Ych en en2 ef bs tx(Yej en z en2 bs tx eq_refl Sacc)_).
exact(Yej en2 z2 ef bs tx(eq_trans Ft1(eq_trans Ft2 Final))Scode). }
apply(Yc2 last1 ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft1).
apply(Yc2 last2 last1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Ft2).
exact(Yc2 u2 last2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Final(Yc2 z2 u2 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl Cache2)).
Qed.
Lemma YiT2 input ctxt s0 k lower sys ex ef v bs pl rows n bo arr tx log buf msg fence first ws kb X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->YIq ex bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->YcU cacheTag ex bs pl rows n bo arr tx log buf msg fence first ws kb X ->Ycb ex ef bs tx msg fence first/\ YcU cacheTag ef bs pl rows n bo arr tx log buf msg fence first ws kb X/\account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Gap After Work(key&Floor&Order& (RM&Cache&Idx) &Addr&Lookup)Run(RT&item&address&inner&Pc&Gaps&Loc&High&Rows&Sep).
assert(Keep:Ycb ex ef bs tx msg fence first).
{ intros own R;exact(proj1(YiLn X input ctxt s0 k ex ef v lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first key D(reached_trans _ _ _ _ _ _ Sys Visit)U P Time Floor RM Cache Idx Order Addr Lookup Run own R)). }
split;[exact Keep|].
destruct(YiT1 input ctxt s0 k sys ex ef v lower first(n2w 0)address(YpT tx cacheTag)inner bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first key ws item kb D Sys Visit U P Time Floor Gap After Rows RM Cache Idx Order Addr Lookup Run Work Pc)as(Post&Next&Snap).
split;[split;[exact(Keep X RT)|]|exact Snap].
exists item,address,inner;exact(conj Post(conj Gaps(conj Loc(conj High(conj Next Sep))))).
Qed.
End TrackCache.
End Q09.
Module QcUJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QVT Qas QT QU Qan Qvo QaF QaE Qul Qba Qai QJ QbR Qec Q09 QcP QaJ QN QG Qaz Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YiT3 input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first target ws row kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YbN ex bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->Yak ex bs pl rows n bo arr tx log builder msg fence first ->Ygz ex tx(YE bs) ->Yb0 ex bs tx ->Yaj bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->Ya1 start ws ->YoV ex ws row kb bs pl rows n bo arr tx log builder msg fence first ->YoV ef ws row kb bs pl rows n bo arr tx log builder msg fence first/\ YbN ef bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\ QcP.account_snapshot ex ef bs tx.
Proof.
intros D start Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr High Fit Run Work Pc.
exact(YiT1 input ctxt s0 k sys ex ef v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first target ws row kb D Sys Visit U P Time Sponge Gap After Prefix RM C Idx Order Addr(or_introl(conj High Fit))Run Work Pc).
Qed.
End QcUJ.
Module QcUK.
Import QMy Q0a QcP QJE QaD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QbIR QYN QXo QbIS QMm QyT QVT QbWU QFa QbWO QbIM Qs6 Qas Qgu QZ QU Qaw Qvo Qc0 QbD Qah QrX QaE QaV Qbo QtB QdE QQ QbF Qbu Qfx Qac Qai QJ Qab Qbj QY QN QG Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YiT4 input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b floor kbuf address lo items ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->let Place:=fun x=>YoV x ws item kb bs pl rows n bo arr tx log builder msg fence first in Place h ->YbN h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->QcP.account_snapshot h t bs tx/\Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\YbN t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Place t \/YA5(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,QcP.account_snapshot h u bs tx/\reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\YZ u/\ Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\YbN u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items/\Place u/\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start Root Buf Bh U P Before After Place Init Rows Run0 Good Low.
set(Floors:=fun x:state 64 HostMemory=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items).
set(Snap:=fun x=>QcP.account_snapshot h x bs tx).
assert(Advance:forall x y,Floors x ->Snap x ->memaddrs y=memaddrs x ->be y=be x -> (forall cell,w2n cell+8<=scratchStart ->memory y cell=memory x cell) ->Snap y).
{ intros x y(_& (_&_&_&_&_&RM&_) &_)Prior Dom Byte W.
refine(Ych h x y bs tx Prior(Y5z x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros cell _ End _ _;exact(W cell End). }
assert(Op:forall x y,Floors x ->Snap x ->YlR x y ->Snap y).
{ intros x y R X(_&D0&B0&W);exact(Advance x y R X D0 B0 W). }
pose proof(Yjc h bs tx)as Start.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Operand:forall x y,YlR x y ->Place x ->Place y).
{ intros x y(G&Dom&Byte&Keep) (Placed&Cache).
split.
- apply(Yhg x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
pose proof Cache as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros ptr _ Bound;apply Keep;change(w2n Yy)with scratchStart in Max;lia.
- refine(YzN ws item kb bs pl rows n bo arr tx log builder msg fence first x y _ _ Dom Byte Keep Cache);intros;now rewrite G. }
destruct(YffR h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact(Op h t Rows Start H)|];split;[exact Done|];split;[exact(YzW h t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H Rows)|exact(Operand h t H Init)]. }
pose proof(Operand h u3 H3 Init)as Cache3.
pose proof(YzW h u3 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H3 Rows)as Rows3.
assert(Ch:Yeo(effect_function YcN 2)Ye7=true/\ keeps_local(strlit "addr")Ye7=true/\keeps_local(strlit "acc")Ye7=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
pose proof(Op h u3 Rows Start H3)as Snap3.
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exact(Yej h l3 t bs tx F3(Advance u3 l3 Rows3 Snap3 Dom Byte(proj2(proj2(Yt0 Ye7 u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf))))). }
split.
2:{ split.
{ exact(Yc2 l3 t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F3(Yfex Ye7 u3 l3 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Lf Before After Rows3)). }
{ exact(YoN l3 t ws item kb bs pl rows n bo arr tx log builder msg fence first F3(YgKx ws item kb bs pl rows n bo arr tx log builder msg fence first Ye7 u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Cache3)). } }
apply(Ygj h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YOx h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ye7 2 _ Cc M3 B3 E Lf). }
pose proof(Yfex Ye7 u3 u4 ev rec 2 _ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Cc M3 Fr(proj1 LF3)E Logic.I Before After Rows3)as Rows4.
pose proof(YgKx ws item kb bs pl rows n bo arr tx log builder msg fence first Ye7 u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Cache3)as Cache4.
pose proof(YuY u3 u4 h root stack ev rec tail l bs tx msg fence first Ye7 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(Ysa Ye7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(YtG Ye7 u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeO _(Ye7,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeO _(Ye7,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yffo u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGx u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YIX start u4 lower(strlit "acc")M0(Yaa _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(YgKm u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")floor kbuf address lo items M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before After Rows4)as Rows5.
pose proof(YgL7 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")ws item kb M4(conj N(conj I4(conj LF4(proj2 IS4))))Cache4 A4 C4 E5)as Cache5.
destruct(YK0 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ytd Ye7 u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Ydh u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGx,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
assert(Snap4:Snap u4).
{ destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
exact(Advance u3 u4 Rows3 Snap3 Dom Byte(proj2(proj2(Yt0 Ye7 u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I)))). }
pose proof(Ych h u4 u5 bs tx Snap4(YiSw u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5))as Snap5.
exists u5,l3,aa,ak;split;[exact Snap5|];split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
exact(conj Cache5(conj A5(conj R5 F3))).
Qed.
End QcUK.
Module QcUL.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa QiD QXo Q7W QbWp QMm QrV Qs6 Qgu QZ QT Ql5 QbIY Qaa Qap QbD QaV Qbo QtB QQ Qbu Qfx Qac Qct Qaq QJ QbK Qaj QN Qkc QdU Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Section Window.
Context {F:Type}(h:state 64 F)(root:word 64)(stack:list(word 64))(ev rec:word 64)(tail:list(word 64*word 64))(l bs tx msg fence first:word 64).
Hypothesis Nest:nested_frames root stack((ev,rec)::tail).
Variable Q:state 64 F->Prop.
Hypothesis Keep:forall x y,YlR x y ->Q x ->Q y.
Hypothesis Pc:forall x y r,Yeo(effect_function YcN 3)copy_pc=true ->mapped x ->YH ev ->Ya9 x ev rec ->evaluate(copy_pc,x)=(r,y) ->YaX r ->Q x ->Q y.
Definition YiT5(x:state 64 F):=rj_inv h ev rec tail l bs tx msg fence first x/\Yad x ev/\Q x.
Lemma YiT6(x z:state 64 F)args p ls rt r:panSem.code x=Yi ->YiT5 x ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->YiT5 z.
Proof.
intros Cy(J&Buf&Cell)Span En Body Flow.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Ylq _(YkU 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfOQ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Buf as(fp&Fp&Base&Len&Cap).
destruct(Yft x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1(proj1(proj1 J)))as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
pose proof(Yffr x z h root stack ev rec tail l bs tx msg fence first Nest J G D B Low High)as Jz.
split;[exact Jz|split].
- refine(YjP x z ev _ _ Buf).
+now rewrite G.
+intros i I;unfold Yl;apply High;unfold Yn8 in I.
pose proof Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(Keep x z(conj G(conj D(conj B Low)))Cell).
Qed.
Lemma YiT7(x z:state 64 F)r:mapped x ->YiT5 x -> (forall site args u,reached copy_guard x site u ->YJ site(strlit "buffer_read")args ->Yad u ev ->copy_span u ev args) ->evaluate(YAi,x)=(r,z) ->Yah r ->YiT5 z.
Proof.
intros M B Span Run Good.
assert(Lf:YaX r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=YiT5).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&K);exact(conj(YXN h s t root stack ev rec tail l bs tx msg fence first Nest E D H I) (conj(Yem s t ev E Fp)(Keep s t(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s)))))K))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeo Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YJ site f args ->YcR copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
exact(YiT6 u y args p ls rt o(proj1(path_mapped _ _ _ _ M At)) (conj I(conj Fp K))(Span site args u At Here Fp)Entry Body Flow). }
pose proof(YvW copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
destruct(YlH _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- exact(Guard _ _(reached_root _ _)B E Lf).
- destruct(Guard _ _(reached_root _ _)B E Logic.I)as(I&Buf&K).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
assert(CheckPC:Yeo(effect_function YcN 3)copy_pc=true)by(vm_compute;reflexivity).
split;[exact(YuY y z h root stack ev rec tail l bs tx msg fence first copy_pc 3 r CheckPC My Nest I R Lf)|].
split;[exact(proj2(Ytd copy_pc y z ev rec 3 r CheckPC My Fr(conj(proj1(proj1(proj1 I)))Buf)R Lf))|].
exact(Pc y z r CheckPC My Fr(proj1(proj1(proj1 I)))R Lf K).
Qed.
End Window.
End QcUL.
Module QcUM.
Import QcP QJE QaD QAb Qhq QMy.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa BBCopy QiD QXo QbIX Q0y QbTO QbTT QbTU Q7W QbZC QMm QVT QbWj QFa Qas Qgu QZ QT QU Qkq QoG Qi9 QV9 Qan Qvo QaF Qaa Qap QbD Qah QaE QaV Qbo Qj7 QYc QQ QbF Qba Qbu Qfx Qac Qai Qct Qaq QJ QbR Qaj QcUK QcUL QcUJ Qbj QY QN QG QdU Qaz Qak Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YiT8 input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qas.builder_region)msg fence first a b floor kbuf address lo items ws item kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start Yz sys ->reached Yz sys fb h ->YeD h ->Yaj bs tx ->Yad h ev ->Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->let Rows:=fun x=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in let Place:=fun x=>YoV x ws item kb bs pl rows n bo arr tx log builder msg fence first in Rows h ->Place h ->(Ya9 t ev rec/\Rows t/\Place t) /\QcP.account_snapshot h t bs tx.
Proof.
intros D start fb Sys At Ready Order Buf Bh Sponge U P KeyGap After Work Run Good Low Rows Place Init Cache.
set(Snap:=fun x=>QcP.account_snapshot h x bs tx).
assert(Advance:forall x y,Rows x ->Snap x ->memaddrs y=memaddrs x ->be y=be x -> (forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y(_& (_&_&_&_&_&RM&_) &_)Prior Dom Byte W.
refine(Ych h x y bs tx Prior(Y5z x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros q _ End _ _;exact(W q End). }
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
pose proof Bh as(N&_).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
destruct(YiT4 input ctxt s0 k Ytf h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb D Root Buf Bh U P Before After Cache Init Run Good Low)as[(SnapT&Done)|(Warm&x&last&a1&b1&SnapX&S&M&Bf&Ba&Bx&RowsX&CacheX&Addr&Rx&F)].
{ split;[|exact SnapT];exact(conj(proj1(proj1(proj1(proj1(proj2(proj1 Done))))))(proj2 Done)). }
unfold Ytf in S,Rx.
destruct(YlH _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgDu x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YwY x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydh x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YgLY start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv floor kbuf address lo items C Hit M Bx Bf Ba Ent Eval Before After RowsX)as RowsY.
pose proof(YgLR start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv ws item kb C Hit M Bx Bf Ba Ent Eval CacheX)as CacheY.
destruct(Y1m start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygj h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:YZ u5)by(unfold YZ,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yem y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yir _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yip(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygj h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ Root In)as CodeSite.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run Body)as Ct.
pose proof(proj1(proj2 Ben))as Jen.
pose proof(YffH input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as Jz.
pose proof(YgRs input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D CodeSite U P ltac:(lia)Sponge N Jen RM CodeCache Idx Order Kaddr Hi Fit Body)as HighZ.
assert(Q:qbb h ev rec en)by exact(conj(conj(proj1(proj1 Jen))(proj2(proj2 Jen)))Buf5).
destruct(Yi3x input ctxt s0 k en z v lower h ev rec bs pl rows n bo arr tx log builder msg fence first _ D CodeSite U P ltac:(lia)Sponge Fr Gap Q RM Idx Order Kaddr(or_introl(conj Hi Fit))Body)as((_&Bz) &_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Code:YA5 fb h ev(strlit "ext_code_of")).
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;apply HighZ.
rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);lia. }
destruct(YiT3 input ctxt s0 k sys en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w ws item kb D Sys(reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge KeyGap After(Yc2 y en bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Frame RowsY)RM CodeCache Idx Order Kaddr Hi Fit Body Work(YoN y en ws item kb bs pl rows n bo arr tx log builder msg fence first Frame CacheY))as(CacheZ&RowsZ&Sc).
assert(Sy:Snap y).
{ set(ue:=set_locals ls0(dec_clock x))in*.
assert(ReachedExp:reached QG.entry_call start Ydm ue).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(Ys4 start ue C ReachedExp)as(amount&Arg&Small).
destruct(YqL ue y ev rec amount rv M Fr Gap Ba Bf(proj1(proj1(proj1(proj2 Bx))))Arg Small Eval)as(_&_&_&_&_&LowY).
destruct(evaluate_invariants _ _ _ _ Eval)as(Dom&_&Byte&_).
exact(Advance x y RowsX SnapX Dom Byte LowY). }
pose proof(Ych h en z bs tx(Yej h y en bs tx Frame Sy)Sc)as Sz.
pose proof(path_mapped _ _ _ _ Ms Root)as Mh.
assert(Span:forall site args w,reached copy_guard u site w ->YJ site(strlit "buffer_read")args ->Yad w ev ->copy_span w ev args).
{ intros site args w Here AtCall Bw.
exact(Y9I h ev rec Mh Fr Gap(proj1(proj1(proj1(proj2 Bh))))Buf Ready h eq_refl(YgEQ h ev(proj1 Mh)Warm Code)u Next site args w Here AtCall Bw). }
set(Qp:=fun st=>Rows st/\Place st/\Snap st).
assert(Keep:forall x y,YlR x y ->Qp x ->Qp y).
{ intros x0 y0 H(R0&P0&S0);split.
- exact(YzW x0 y0 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After H R0).
- destruct H as(G&Dom&Byte&K).
split;[|exact(Advance x0 y0 R0 S0 Dom Byte K)].
refine(YgLQ ws item kb bs pl rows n bo arr tx log builder msg fence first x0 y0 _ _ Dom Byte K P0);intros;now rewrite G. }
assert(Pc:forall x y r,Yeo(effect_function YcN 3)copy_pc=true ->mapped x ->YH ev ->Ya9 x ev rec ->evaluate(copy_pc,x)=(r,y) ->YaX r ->Qp x ->Qp y).
{ intros x0 y0 r1 C1 M1 F1 St E1 L1(R1&P1&S1);split.
- exact(Yfex copy_pc x0 y0 ev rec 3 r1 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items C1 M1 F1 St E1 L1 Before After R1).
- split.
2:{ destruct(evaluate_invariants _ _ _ _ E1)as(Dom&_&Byte&_).
exact(Advance x0 y0 R1 S1 Dom Byte(proj2(proj2(Yt0 copy_pc x0 y0 ev rec 3 r1 C1 M1 F1 St E1 L1)))). }
exact(YgKx ws item kb bs pl rows n bo arr tx log builder msg fence first copy_pc x0 y0 ev rec 3 r1 C1 M1 F1 St E1 L1 P1). }
destruct(YiT7 h root stack ev rec tail l bs tx msg fence first N Qp Keep Pc u fin r(path_mapped _ _ _ _ Mh Next) (conj(Ykm z u h root stack ev rec tail l bs tx msg fence first N eq_refl Jz)(conj Bz(conj(Yc2 z u bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After eq_refl RowsZ) (conj(YoN z u ws item kb bs pl rows n bo arr tx log builder msg fence first eq_refl CacheZ)(Yej h z u bs tx eq_refl Sz)))))Span Tail Good)as(Last&_&Rf0&Pf0&Sf0).
pose proof(eq_trans F Ft)as EndFrame.
split;[|exact(Yej h fin t bs tx EndFrame Sf0)].
split;[exact(YiU fin t ev rec(f_equal(@Yx _)EndFrame)(proj1(proj1(proj1 Last))))|].
exact(conj(Yc2 fin t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After EndFrame Rf0) (YoN fin t ws item kb bs pl rows n bo arr tx log builder msg fence first EndFrame Pf0)).
Qed.
End QcUM.
Module QcUN.
Import QcUF QcP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QiD QVT QbNd QbWD QbTN QFa QT QeY QV9 QdM Qan Qvo QaF Qaa Qah QaE QaV QdJ QQ QbF Qba Qbu Qbc QeU Qac Qai Qct QJ QbR Qab QcUH QcUJ Qey QY QN QJ8 QG Qaz Qad.
Import BBCopy QbD QaG QcUM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Theorem YiT9 input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->YeD s) ->Yad s ev ->reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->let Rows:=fun x=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in let C:=fun x=>YoV x ws item kb bs pl rows n bo arr tx log builder msg fence first in Rows s ->C s ->(Rows t/\C t) /\(QcP.account_snapshot s t bs tx).
Proof.
intros D start Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Rows C Init Pc.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1 X0)as St.
pose proof(YcS s ev rec St)as Lo.
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&_).
assert(Byte:List.In op YDf)by(destruct Kind as[[->|[->| ->]]| ->];cbn;auto 8).
assert(Before:w2n bs+80<=w2n log)by(pose proof(proj1 Order);lia).
assert(Branch:forall h y r,reached Yz s(Yh(YuP op))h ->Yj h=Yj s ->evaluate(Yh(YuP op),h)=(r,y) ->Yah r -> (Ya9 y ev rec/\Rows y/\C y) /\(QcP.account_snapshot h y bs tx)).
2:{ pose(Q:=fun y=>dispatch_snapshot s bs pl rows n bo arr tx log builder msg fence first y).
assert(Return:Rows t/\Q t/\Ya9 t ev rec).
{ refine(Yfvr Q(fun x y Frame W P0=>YiSs s bs pl rows n bo arr tx log builder msg fence first x y Frame W P0)Yz s s t ev rec op bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Byte(reached_root _ _)Fetch Ms Fr Gap Lo Before After _ Call).
intros h y r Hit E Body Good.
destruct(Branch h y r Hit E Body Good)as((H&Ry&_) &Snap).
pose proof Ry as(_& (_&_&_&_&_&RM&_) &_).
refine(conj Ry(conj _ H)).
exact(conj RM(Ych s h y bs tx(Yej s s h bs tx E(Yjc s bs tx))Snap)). }
split;[split;[exact(proj1 Return)|]|exact(proj2(proj1(proj2 Return)))].
refine(YgKX Yz s s t op ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first Byte(reached_root _ _)Fetch Ms Fr Lo Gap _ Call).
intros h y r Hit E Body Good.
destruct(Branch h y r Hit E Body Good)as((H&_&Cy) &_);exact(conj H Cy). }
intros h y r Site Eq Run Good.
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Call Run)as Sub.
assert(Ty:lower<=clock y)by lia.
pose proof(YoN s h ws item kb bs pl rows n bo arr tx log builder msg fence first Eq Pc)as Ch0.
pose proof(Yc2 s h bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After Eq Init)as Rh.
destruct(Ygj s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj(conj X0(conj R0(fun _ _=>eq_refl)))(conj(conj(proj1 St)L)Ix))))as(_& (X&R&_) &LF&Ih).
assert(Bh:Yco h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj N(conj(conj X(conj R(fun _ _=>eq_refl)))(conj LF Ih))).
destruct Kind as[Kind| ->].
2:{ pose proof(Ready0 eq_refl)as Ready.
assert(BufH:Yad h ev)by(change(Yad(Yj h)ev);rewrite Eq;exact Buf).
assert(ReadyH:YeD h).
{ intros child A;change(YzO(memory(Yj h))child=true);rewrite Eq.
apply Ready;change(YF(Yj s)child);rewrite<-Eq;exact A. }
exact(YiT8 input ctxt s0 k s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb D At Site ReadyH Order BufH Bh Floor U V GapKey After Work Run Good Ty Rh Ch0). }
destruct Kind as[->|[->| ->]].
- exact(YiSz input ctxt s0 k _ YBD Yka false s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb D op_balance_shape(proj1 account_tails_checked)YzL At Site Work Bh Floor U V Run Good Ty Before After ltac:(intro E;discriminate E)Rh Ch0).
- exact(YiSz input ctxt s0 k _ QiD.hash_tail Yka false s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb D op_extcodehash_shape(proj2 account_tails_checked)YzL At Site Work Bh Floor U V Run Good Ty Before After ltac:(intro E;discriminate E)Rh Ch0).
- refine(YiSz input ctxt s0 k _ size_tail YAy true s h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b floor kbuf address lo items ws item kb D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)At Site Work Bh Floor U V Run Good Ty Before After _ Rh Ch0).
intros _ en z v aa ak AtCode Arena Ben Addr Body Low RowsEn CacheEn.
pose proof Ben as(_&Jen&_& (RM&CacheCode&Idx) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
pose proof(YffH input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w D(QY.reached_trans _ _ _ _ _ _ At AtCode)U V Low Floor N Jen RM CacheCode Idx Order Addr Hi Fit Body)as Jz.
destruct(YiT3 input ctxt s0 k s en z v lower floor kbuf address lo items bs pl rows n bo arr tx log builder msg fence first(ev+n2w 240)%w ws item kb D At AtCode U V Low Floor GapKey After RowsEn RM CacheCode Idx Order Addr Hi Fit Body Work CacheEn)as(Cz&Rz&SnapZ).
exact(conj(conj(proj1(proj1(proj1 Jz)))(conj Rz Cz))SnapZ).
Qed.
Theorem YiTA input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->YeD s) ->Yad s ev ->reached QG.entry_call start Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n bs ->Yaj bs tx ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yff s bs pl rows n bo arr tx log builder msg fence first ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->let Rows:=fun x=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in let C:=fun x=>YoV x ws item kb bs pl rows n bo arr tx log builder msg fence first in Rows s ->C s ->Rows t/\C t.
Proof.
intros D start Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Rows C Init Pc.
exact(proj1(YiT9 input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b ws item kb floor kbuf address lo items D Kind Ready0 Buf At U V Floor Order N X0 R0 Ix L Fetch Call Time GapKey After Work Init Pc)).
Qed.
End QcUN.
Module QcUO.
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
Import QgA Qlu QcD Qhe Qe5 Qas QhH QdM Qan Qvo QaF QaG Qah QaE QQ Qbu QhV Qai QJ QcUN Qd3 QWi QfJ Qtw Qey QN QG.
Import BBCopy QbD.
Import Qmj Q8r.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiTB input ctxt s0 k lower op s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s -> ((op=49 \/op=63 \/op=59) \/op=60) ->(op=60 ->YeD s) ->Yad s ev ->w2n YG<=w2n bs ->Ym3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YkS s ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n log+YP<=w2n tx ->lower<=clock t ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->Yfz s t bs tx msg fence first ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yf9 bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcF t p b len ->YcF s p b len) ->Yf9 bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yq8 s t.
Proof.
intros D start U P Site Kind Ready Buf Sponge(e&rr&aa&ak&_&_&_&L)Core Journal After Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(Order&ws&item&_&Work&_&_&Place&Cache&_).
pose proof L as((E&_) &T&_).
pose proof(proj1(proj1(proj1 X)))as A.
unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof T as(hp&old&fresh&warm&_&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
pose proof(Ygw s _ _ _ _ _ _ _ _ _ _ _ _ T Core)as Handles.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(YvM input ctxt s0 k s bs tx log D M Site Bs Ts Journal Fit)as GapKey.
assert(Step:forall address lo items,YbN s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items ->YbN t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items/\ Ycm t ws bs/\Yay t ws item).
{ intros address lo items Prev.
destruct(YiTA input ctxt s0 k s t op lower root stack ev rec tail l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first aa ak ws item kb first(n2w 0)address lo items D Kind Ready Buf Site U P Sponge Order Nest X Reserved0 Handles(proj2 L)Fetch Run Time GapKey After Work Prev(conj Place Cache))as(Post&Pl&Live&_).
exact(conj Post(conj Pl Live)). }
refine(YiQu s t bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _).
- intros w q Curr _ _.
destruct(live_cache_unique s ws item w q(proj1 Cache)Curr)as(-> & ->).
destruct Old as(_&_&_&address&lo&prior&_&Hist&Fl&_).
destruct(Y7F s bs pl rows n bo arr tx log buf address msg fence first lo prior Hist Fl)as(items&Prev&_).
destruct(Step address lo items Prev)as(_&Pl&Live);exact(conj Live Pl).
- intros address lo items Prev;exact(proj1(Step address lo items Prev)).
- intros _ p0 r I b len Part;split;[exact Reserved0|exists p0,r;exact(conj I(Back p0 r I b len Part))].
Qed.
End QcUO.
Module QcUP.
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
Import Qml Qe5 QVT Qn9 Qas QDW Qvo QaE QcF Qd3 QWi QfJ Qey Qau Qat Qae Qa9 Qmj QaR Q8r.
Open Scope N_scope.
Theorem YiTC {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames ws item kb:let builder:=BuilderKeyBuffer buf in Yf9 bs pl rows n bo arr tx log buf msg fence first s frames ->88<=w2n log ->w2n log+YP<=w2n tx ->YoV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycx s bs tx msg fence first frames -> (exists owns,Y7 s bs tx msg fence first owns/\ forall p r,List.In(p,r)frames ->forall b len,YcF s p b len ->owns b len/\w2n msg+176<=w2n b) -> (forall p r,List.In(p,r)frames ->forall b len,YcF t p b len ->YcF s p b len) -> (forall address lo inner,YbN s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner ->YuW bs tx msg item -> (forall c k,YV item c k ->YU log YP c k) -> (forall r,List.In r inner ->Yau(YV item)r) ->YbN t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo inner/\ exists post,YoV t ws post kb bs pl rows n bo arr tx log builder msg fence first/\ YuW bs tx msg post/\ forall hp,Yn s hp ->Yo7 hp item post) ->Yf9 bs pl rows n bo arr tx log buf msg fence first t frames/\Yq8 s t.
Proof.
intros builder Head LowLog After(_&Live&_)Res Full Back Read.
destruct Head as((w&i&Gaps&_&OldCache&_) &Loc&High&address&lo&prior&Low&R&Fl&Apart).
destruct(live_cache_unique s ws item w i Live OldCache)as(-> & ->).
destruct(Y7F s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
pose proof Lay as(Hp&_&_&_&Tx&Fence&Msg&Bound&_).
assert(Inner:forall r,List.In r inner ->Yau(YV item)r).
{ intros r I b len c k Part Seg.
pose proof(proj1(YE6 s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct(N.lt_ge_cases lo(w2n b+len))as[Large|Small].
- exact(Apart hp r Hp Rq(Reg r I)b len c k(or_intror(conj Large(ex_intro _ ws(ex_intro _ item(conj Live Part)))))Seg).
- left;pose proof(Fl _(Reg r I))as Min.
pose proof(proj1(YKA s hp r c k Rq Seg));lia. }
destruct(Read address lo inner Prev Gaps(Loc ws item Live)Inner)as((nextP& (rn&Data) &Floor) &post& (Placed&Cache) &NewGaps&Step).
pose proof(proj1 Cache)as Curr.
pose proof(Step hp Hp)as Grow.
split;[|exact(YiQs s t ws item post Live Curr Step)].
split;[exists ws,post;exact(conj NewGaps(conj Placed(conj Curr(YG4 t ws post kb bs pl rows n bo arr tx log builder msg fence first Cache))))|].
split.
{ intros w q Now;destruct(live_cache_unique t ws post w q Curr Now)as(-> & ->).
exact(Grow log YP LowLog ltac:(vm_compute;congruence)ltac:(lia) (Loc ws item Live)). }
split.
{ intros _ w q Now p r I b len Rel d size S Above.
destruct(live_cache_unique t ws post w q Curr Now)as(-> & ->).
pose proof(Back p r I b len Rel)as Prev0.
pose proof Full as(owns& (h&os&fs&hot&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&B) &Areas).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
destruct(Areas p r I b len Prev0)as(Own&Hi).
destruct(B b len Own)as(Lb&Sz&EndB).
refine(Grow b len Lb ltac:(lia)EndB _ d size S).
intros c k Part.
destruct(Gaps c k Part)as(_&_& [Top|Below]).
- exact(High Res ws item Live p r I b len Prev0 c k Part Top).
- right;lia. }
exists address,lo,nextP;split;[exact Low|split;[exists rn,inner;exact Data|split;[exact Floor|]]].
destruct Data as(_&_&_&_& (top&os&fs&hot&Post) &_&Et&Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q&I&Eq).
destruct(YE6 t bs pl rows n bo arr tx log builder msg fence first inner q Et I top os fs hot Post)as(Q&_).
assert(q=r)by exact(Yba t top h q r Q Ready Eq);subst q.
pose proof(proj1(YE6 s bs pl rows n bo arr tx log builder msg fence first inner r Ext I hp old fresh warm Lay))as Rq.
destruct Alloc as[(_&p0&v&Hit&Rel)|(Above&w&it&Now&S)].
- exact(Apart hp r Hp Rq(Reg r I)b len c k(or_introl(conj Res(ex_intro _ p0(ex_intro _ v(conj Hit(Back p0 v Hit b len Rel))))))Seg).
- destruct(live_cache_unique t ws post w it Curr Now)as(-> & ->).
destruct(YKA s hp r c k Rq Seg)as(Lc&WidthC&BoundC).
pose proof(Fl _(Reg r I))as Min.
assert(Sep:forall d size,YV item d size ->YU c k d size).
{ intros d size Part;destruct(Inner r I d size c k Part Seg);[right|left];assumption. }
destruct(Grow c k ltac:(lia)ltac:(lia)BoundC Sep b len S);[right|left];assumption.
Qed.
End QcUP.
Module QcUQ.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qfa QbO8 Qji Qgu QT QrM QCJ Qap QaV Qbo QQ Qfx Qac Qkm Qct Qaq QJ Qab QN SiteTracker.
Open Scope N_scope.
Import string.
Import Ast.
Local Opaque evaluate Yi guestAst.
Lemma YiTD {F}(Q:state 64 F->Prop)(h t x z:state 64 F)ev rec site args body ls rt r v: (forall a b,Yj b=Yj a ->Q a ->Q b) -> (forall stmt a b o,Yeo(effect_function YcN 5)stmt=true ->mapped a ->YH ev ->Ya9 a ev rec ->evaluate(stmt,a)=(o,b) ->YaX o ->Q a ->Q b) ->mapped h ->YH ev ->Ya9 z ev rec ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Q z ->Q t.
Proof.
intros Frame Stack M Fr St Run Good At Here En Body PostZ.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
pose proof(YI _ _ _ _ Body Mx)as Mz.
destruct(YsW Yfwy(strlit "get_storage") (Yh guestFn_op_sload)Yfwz h x site args eq_refl At Here)as(mid&Prefix&Rest).
unfold Yfwz in Rest.
apply Yfy in Rest;destruct Rest as[[-> ->]|(p&l&ty&w&u&_&_&_&_&Later)].
2:{ exfalso;refine(Yjh _ _ _ _ _ _ _ Later Here);vm_compute;reflexivity. }
destruct(evaluate(Yfwz,mid))as[out last]eqn:Exit.
destruct(Ykq _ _ _ _ _ Prefix out last Exit)as(end_&Whole&Same).
rewrite Run in Whole;injection Whole as<- <-.
cbn[YJ]in Here;destruct Here as(_&Ha);subst args.
destruct En as(vs&Args&Look&Left).
unfold Yfwz in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
rewrite Args,Look in Exit;destruct(clock mid=?0)eqn:Zero;[apply N.eqb_eq in Zero;contradiction|].
rewrite fix_clock_evaluate,Body in Exit.
destruct(_&&_)%bool in Exit.
- lazymatch type of Exit with context[evaluate(?q,?s)]=>set(tail:=q)in*;set(entry:=s)in*end.
destruct(evaluate(tail,entry))as[result y]eqn:Post;injection Exit as<- <-.
refine(Frame y t Same(Stack tail entry y result ltac:(vm_compute;reflexivity)Mz Fr St Post _(Frame z entry eq_refl PostZ))).
destruct result;[exact Good|contradiction].
- injection Exit as<- <-;destruct Good.
Qed.
End QcUQ.
Module QcUR.
Import QaT QcP QJE QaD QMy.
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
Import QVT QFa QT Qvo Qap QaE QaV QQ Qct Qaq QJ QcUQ QN SiteTracker.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiTE {F}(h t x z:state 64 F)ev rec site args body ls rt r v bs pl rows n bo arr tx log builder msg fence first ws next kb prior kbuf address low inner:let Rows:=fun st=>YbN st bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner in let Place:=fun st=>YoV st ws next kb bs pl rows n bo arr tx log builder msg fence first in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped h ->YH ev ->Ya9 z ev rec ->evaluate(Yh guestFn_op_sload,h)=(r,t) ->Yah r ->lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->Rows z ->Place z ->Rows t/\Place t/\QcP.account_snapshot z t bs tx.
Proof.
intros Rows Place B L M Fr St Run Good At Here En Body R P.
refine(YiTD(fun st=>Rows st/\Place st/\QcP.account_snapshot z st bs tx)h t x z ev rec site args body ls rt r v _ _ M Fr St Run Good At Here En Body(conj R(conj P(Yjc z bs tx)))).
- intros a b Eq(A&C&Snap);split.
+exact(Yc2 a b bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Eq A).
+split;[|exact(Yej z a b bs tx Eq Snap)].
exact(YoN a b ws next kb bs pl rows n bo arr tx log builder msg fence first Eq C).
- intros stmt a b o Check Map Frame Stack E Flow(A&C&Snap);split.
+exact(Yfex stmt a b ev rec 5 o bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner Check Map Frame Stack E Flow B L A).
+split.
2:{ pose proof A as(_& (_&_&_&_&_&RM&_) &_).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
refine(Ych z a b bs tx Snap(Y5z a b bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)D Byte _)).
intros p _ End _ _;exact(proj2(proj2(Yt0 stmt a b ev rec 5 o Check Map Frame Stack E Flow))p End). }
exact(YgKx ws next kb bs pl rows n bo arr tx log builder msg fence first stmt a b ev rec 5 o Check Map Frame Stack E Flow C).
Qed.
End QcUR.
Module QcUS.
Import QaT QcTp QcP QJE QaD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QaD Qju Qhe QyT Q8D Qbhh QFa QbO5 QqS QbOE QbOC QjU Qb2 QT Qvo Qap QaE QQ Qba Qab QN Qau Qaz Qbz Qae QbZ QkM QbhV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Lemma YiTF {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb prior kbuf address lo items:mapped c ->YH ev ->FLOOKUP(globals c)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YfF c fl ev a b ->Ybi c ev msg ->Yaj bs tx ->YbV c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->88<=w2n ws ->Ycm c ws bs ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YbN c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items ->evaluate(Yh guestFn_warm_storage_key,c)=(Some(panSem.Return v),t) ->QcP.account_snapshot c t bs tx/\YbN t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\ YbV t ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ Ycm t ws bs/\(YgC c tx ->YgC t tx) /\ Ycb c t bs tx msg fence first/\ (forall addr,Yhw c bs addr ->Yhw t bs addr) /\ forall h,Yn c h ->exists top,Yn t top/\w2n h<=w2n top.
Proof.
intros M Fr Ev Sk Car Links Order Prefix Low Place K88 Fit Before Gap After Rows Run.
destruct(YgmV c t bs pl rows n bo arr tx log builder msg fence first ev fl a b v ws cache kb M Fr Ev Sk Car Links Order Prefix Run)as((e&u&hp&rv&G&D&B&W&Me&Slot&Tr&H&Q&T&K&V&Body&E) &Records&_&_&Read&Post).
pose proof(YD2 c e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items(proj1 Order)Gap After G D B W Rows)as Re.
split.
{ pose proof Re as(_& (_&_&_&_&_&Te&_) &_).
pose proof Rows as(_& (_&_&_&_&_&Tc&_) &_).
refine(Yej c u t bs tx E _).
refine(Ych c e u bs tx _ _).
- refine(Y5z c e bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)Tc(fun _ _ R=>R)D B _).
intros p _ _ _ Safe;apply W;specialize(Safe(proj1 Order)Gap);lia.
- refine(YiRs e u bs pl rows n bo arr tx log builder msg fence first true(Build_record_table 160 52 56 4)_ rv Te(or_intror(or_introl eq_refl))Slot Me T _).
left;exists(YE bs),(n2w 1);auto. }
split.
{ exact(Yc2 u t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After E(YfxB e u bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items b hp(YE bs) (n2w 1)rv Me After Re(or_intror Slot)Tr H(or_intror Q)T K V Body)). }
pose proof Re as(_& (_&_&_&_&_&Tables&_) &_).
destruct(Yfx7 e u bs tx msg fence first b hp _ _ rv(YS bs pl rows n bo arr tx log builder fence first)ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)Me Tables(or_intror Slot)Tr H(or_intror Q)T K V Body)as(_&Keep&_&top&Ptr&Grow).
refine(conj Post(conj _(conj(proj2 Records)(conj _(conj Read _))))).
- refine(Yhg c t ws bs cache kb pl rows n bo arr tx log builder msg fence first Prefix Place _).
intros x L U;change(memory(Yj t)x=memory c x);rewrite E;change(memory u x=memory c x).
rewrite(Keep(n2w 88)(w2n bs+80-88)x ltac:(left;left;do 5 right;auto)ltac:(unfold YD;change(w2n(n2w 88:word 64))with 88;lia)).
apply W;left;destruct Order;lia.
- pose proof Rows as(_& (_&_&_&_&_&Base&_) &_).
refine(Yfr c e t bs tx msg fence first(YKm c e kb bs pl rows n bo arr tx log builder msg fence first Base K88 Fit Order G D B(fun ptr _ _ Safe=>W ptr Safe))_).
refine(Yfr e u t bs tx msg fence first _(Ya0 u t bs tx msg fence first E)).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 e bs tx msg fence first base X Tables RX)as Joined.
apply(Yen u bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(Yfx7 e u bs tx msg fence first b hp _ _ rv Ow ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity)Me Joined(or_intror Slot)Tr H(or_intror Q)T K V Body)).
- intros h Hp;unfold Yn in H,Hp;rewrite G,Hp in H;injection H as<-.
exists top;split;[change(Yn(Yj t)top);now rewrite E|exact Grow].
Qed.
End QcUS.
Module QcUT.
Import QaT QcP QJE QaD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QD4 QI5 QbO9 QyT QVT Q8D Qbhh QbIl QbIm QFa QbO5 QbIn QqS QT Qx5 QwW Qvo Qap QgJ QaE QaV QsI Qj7 QcJy QdJ QQ Qba Qbe Qf2 Qac QdF Qaq QJ QcUS QN SiteTracker Qaz Qbz Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Definition YiTG {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr(base:word 64):=YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\ YoV x ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ YgC x tx/\Yhw x bs addr/\exists hp,Yn x hp/\w2n base<=w2n hp.
Theorem YiTH {F}(h x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r ws cache prior kbuf address lo items addr base:let P:=fun u=>YiTG u bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yaj bs tx ->Yhyk f=true ->lreach(Yh guestFn_op_sload)h site x ->YJ site f args ->QJ.entry_call x f args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(r,z) ->Yah r ->qbb h ev rec x ->P x ->f<>strlit "get_storage" ->P z/\QcP.account_snapshot x z bs tx.
Proof.
intros P Floor Low Before Gap After M Links Ev Fr Kb K88 KB All Order Allow At Here En Body Flow Bank(Rows& (Place&Prefix) &Marks&Read&top&Ptr0&Le)Get.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ At))as Mx.
pose proof(proj1 Mx)as C.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(hp&old&fresh&warm&Ptr&_&Lim&BT&TF&FM&MF&FH&_).
pose proof Order as(Lo&Hi).
pose proof(All _ _(Y8 _ _ _ _ At))as Sx.
assert(Buf:globals z=globals x -> (Yeh x z(w2n kb)32 \/Yeh x z(w2n(YE bs))52) ->P z/\QcP.account_snapshot x z bs tx).
{ intros G W.
destruct(YgmY x z bs pl rows n bo arr tx log builder msg fence first ws cache kb K88 KB Order Prefix G D B(or_intror W))as(Keep&_&_&Key&Post).
split.
2:{ refine(Y5z x z bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ R=>R)D B _).
intros p Min _ _ Safe;destruct W as[Early|Block].
- apply Early;right;lia.
- apply Block;specialize(Safe Lo Gap);lia. }
refine(conj _(conj(conj _ Post)(conj(proj2 Keep Marks)(conj(Key addr Read)_)))).
- destruct W as[Early|Block].
+exact(Y5j x z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items kb K88 ltac:(lia)Before After G D B Early Rows).
+exact(YD2 x z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Lo Gap After G D B Block Rows).
- apply(Yhg x z ws bs cache kb pl rows n bo arr tx log builder msg fence first Prefix Place).
intros u L H;destruct W as[Early|Block];[apply Early;right|apply Block;left];lia.
- exists top;split;[unfold Yn;now rewrite G|exact Le]. }
unfold Yhyk in Allow;apply orb_true_iff in Allow as[Key|Other].
- apply bool_decide_spec in Key;subst f.
destruct(Yxe guestFn_op_sload h x z site args body ls rt r kb ltac:(unfold YFa;cbn[List.In];tauto)(proj1 M)Kb ltac:(change(w2n hp<=scratchStart)in Lim;lia)At Here En Body Flow)as(G&W).
exact(Buf G(or_introl W)).
- apply bool_decide_spec in Other.
assert(Quiet:YeU f=true)by(destruct Other as[->|[->| ->]];vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
destruct Other as[->|[->| ->]].
+pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YJU)as ->.
destruct(YLe(set_locals ls(dec_clock x))z v(YE bs)C Sx ltac:(pose proof(w2n_lt tx);lia)Body)as(G&_&_&_&W&_).
exact(Buf G(or_intror W)).
+pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En Yxg)as ->.
pose proof(YUr h bs pl rows n bo arr tx log builder msg fence first ev kb a b Links K88 KB)as Cold.
destruct(Y8S h bs pl rows n bo arr tx log builder msg fence first ev kb M(proj1 Links)Ev Fr(proj2(proj2 Links))Kb K88 KB(All _ _(reached_root _ _))Order Cold x site _ args At Here(or_introl eq_refl))as((_&_&_&L) &_&Ready).
destruct(Ready eq_refl)as(fl&a' &b' &Car&_).
set(c:=set_locals ls(dec_clock x)).
destruct(YiTF c z bs pl rows n bo arr tx log builder msg fence first ev fl a' b' v ws cache kb prior kbuf address lo items Mx Fr(proj1(proj1(proj1(proj1 Bank))))Sx(Yi5 x c fl ev a' b' eq_refl Car)L Order(YcV x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Prefix)Low(proj1(YoN x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl(conj Place Prefix)))K88 KB Before Gap After(Yc2 x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rows)Body)as(Snap&Rz&Post&Pl&LinksZ&_&Key&Grow).
split.
2:{ exact(Ych x c z bs tx(Yej x x c bs tx eq_refl(Yjc x bs tx))Snap). }
destruct(Grow top Ptr0)as(stop&PtrZ&Ge).
refine(conj Rz(conj(conj Pl Post)(conj(LinksZ(proj2(YgX x c tx msg eq_refl)Marks))(conj(Key addr(Yiy x c bs addr eq_refl Read))_)))).
exists stop;exact(conj PtrZ(N.le_trans _ _ _ Le Ge)).
+contradiction Get;reflexivity.
Qed.
End QcUT.
Module QcUU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QYN QI5 QyT QFa QZ Qvo Qaa QaE QcUT Qks Qb5m QN Qau Qdu Qae Qfu.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Lemma YiTI {F}(x z:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base:let P:=fun u=>YiTG u bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> (forall k,List.In k Ynv ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->FLOOKUP(globals z)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") -> (forall k,List.In k rollback_counter_keys ->FLOOKUP(globals z)k=FLOOKUP(globals x)k) ->memaddrs z=memaddrs x ->be z=be x -> (forall a,w2n a+8<=scratchStart ->memory z a=memory x a) ->P x ->P z.
Proof.
intros P Before After Keys Ws Counters Dom Byte LowW(Rx& (Place&Cx) &Marks&Read&start&Init&Le).
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
pose proof RM as(top&_&_&_&Hp&A&Lim&BT&TF&FM&MF&FH&_).
assert(Ptr:forall hp,Yn x hp ->Yn z hp)by(intros p H;unfold Yn;rewrite Keys by(cbn;tauto);exact H).
assert(Rz:YbN z bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items).
{ refine(YxN x z top top bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Rx _ Counters Before After).
constructor;[exact Hp|exact(Ptr _ Hp)|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dom|exact Byte|].
intros q End;apply LowW;exact(N.le_trans _ _ _ End Lim). }
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
change(w2n top<=scratchStart)in Lim.
refine(conj Rz(conj(conj _(YzN ws cache kb bs pl rows n bo arr tx log builder msg fence first x z Keys Ws Dom Byte LowW Cx)) (conj _(conj _(ex_intro _ start(conj(Ptr start Init)Le)))))).
- apply(Yhg x z ws bs cache kb pl rows n bo arr tx log builder msg fence first Cx Place).
intros;apply LowW;lia.
- refine(proj2(YgNO x z bs pl rows n bo arr tx log builder msg fence first top RM RMz Hp Dom Byte _)Marks).
intros;apply LowW;lia.
- destruct Read as(hp&q&H&Slot&Row&Size&Pos).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
exists top,q;refine(conj(Ptr top Hp)(conj _(conj _(conj Size Pos)))).
+split;[rewrite Dom;exact(proj1 Slot)|unfold Yl;rewrite LowW;[exact(proj2 Slot)|]].
rewrite Yq by(pose proof(w2n_lt top);lia);lia.
+apply(Yfc x z top q Row Dom Byte).
intros b len a Seg Point;apply LowW;pose proof(Yjz x top q b len Row Seg).
unfold YD in Point;lia.
Qed.
End QcUU.
Module QcUV.
Import QaT QcP QJE QaD QMy.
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
Import QlK QVT QbIr QT Qa4 Qvo Qap QbOQ QaE QaV Qj7 Qs4 QcJy QdJ QQ Qba Qf2 Qac QdF Qaq QJ Qd3 QcUR QcUT QcUU Qn9 Qb5m QN SiteTracker QMy Qaz Qbz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Example stack_ws:forallb(preserves_key(strlit "ws")7)Y5d=true.
Proof. vm_compute;reflexivity. Qed.
Definition YiTJ {F}(x:state 64 F)bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base:=YbN x bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\ exists next,YoV x ws next kb bs pl rows n bo arr tx log builder msg fence first/\ YuW bs tx msg next/\Yo7 base cache next.
Theorem YiTK {F}(h t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o ws cache prior kbuf address lo items addr base:let P:=fun x=>YiTG x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in let Post:=fun x=>YiTJ x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YuW bs tx msg cache ->P h ->mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yaj bs tx ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev -> (forall x z site args body ls rt v,lreach(Yh guestFn_op_sload)h site x ->YJ site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->qbb h ev rec x ->P x ->Post z/\QcP.account_snapshot x z bs tx) ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yah o ->Post t/\QcP.account_snapshot h t bs tx.
Proof.
intros P Post Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Get Q Run Good.
set(Snap:=fun x=>QcP.account_snapshot h x bs tx).
assert(Advance:forall x y:state 64 F,P x ->Snap x ->memaddrs y=memaddrs x ->be y=be x -> (forall q,w2n q+8<=scratchStart ->memory y q=memory x q) ->Snap y).
{ intros x y(Rows&_)Prior Dom Byte W.
pose proof Rows as(_& (_&_&_&_&_&RM&_) &_).
refine(Ych h x y bs tx Prior(Y5z x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ Z=>Z)Dom Byte _)).
intros q _ End _ _;exact(W q End). }
set(I:=fun x=>P x/\Snap x \/Post t/\Snap t).
assert(End:I t).
2:{ destruct End as[((R&Pl&_) &Finish)|Result];[|exact Result].
split;[|exact Finish].
split;[exact R|exists cache;split;[exact Pl|split;[exact Loc|]]].
intros ptr len _ _ _ Sep;exact Sep. }
refine(proj2(Yhyp I h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o M Links Ev Fr Gap Kb Lo Hi All Order Frames _ _ _(or_introl(conj Init(Yjc h bs tx)))Q Run Good)).
- intros x z E D B[(Prior&Path)|Result];[left|now right].
split.
2:{ refine(Advance x z Prior Path D B _);intros;now rewrite(f_equal fst E:memory z=memory x). }
refine(YiTI x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base Before After _ _ _ D B _ Prior).
all:try(intros;now rewrite(f_equal snd E:globals z=globals x)).
intros;now rewrite(f_equal fst E:memory z=memory x).
- intros site f args Stack Here x body ls rt r z At(Bank&Prior)En Body Flow.
split;[exact(YX5 _ h h ev rec site f args M Fr Gap Stack Here x body ls rt r z At Bank En Body Flow)|].
destruct Prior as[(Prior&Path)|Result];[left|now right].
destruct(YDF _ h x ev rec M Fr site f args Stack Here x body ls rt r z At(conj(proj1(proj1(proj1 Bank)))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))En Body Flow)as(_&Keys&LowW).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
split;[|exact(Advance x z Prior Path Dom Byte LowW)].
pose proof(path_mapped _ _ _ _ M At)as Mx.
refine(YiTI x z bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base Before After _ _ _ Dom Byte LowW Prior).
+intros k' In;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+destruct En as(vs&_&Lookup&_);rewrite(proj1 Mx)in Lookup.
exact(YbM _ 7 f((proj1(forallb_forall _ _))stack_ws f(YCc f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z r(proj1 Mx)Body).
+intros key In;destruct En as(vs&_&Lookup&_).
rewrite(proj1 Mx)in Lookup.
pose proof((proj1(forallb_forall _ _))stack_helpers_keep_rollback_counters key In)as Check.
exact(YbM key 7 f((proj1(forallb_forall _ _))Check f(YCc f Stack))vs body ls rt Lookup(set_locals ls(dec_clock x))z r(proj1 Mx)Body).
- intros x z(site&f&args&body&ls&rt&r&Writer&At&Here&En&Body&Flow)Bank[(Prior&Path)|Result]Keys Words;[|now right].
destruct(bool_decide(f=strlit "get_storage"))eqn:Test.
{ apply bool_decide_spec in Test;subst f;right.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
assert(Quiet:YeU(strlit "get_storage")=true)by(vm_compute;reflexivity).
destruct(YcD _ _ _ _ _ _ _ _ C Quiet En Body Flow)as(v& ->).
pose proof(YDV h x z ev rec Fr Gap Keys Words(proj1 Bank)(proj2 Bank))as Bz.
destruct(Get x z site args body ls rt v At Here En Body Bank Prior)as((Rz&next&Pl&LocZ&Step) &ReadSnap).
destruct(YiTE h t x z ev rec site args body ls rt o v bs pl rows n bo arr tx log builder msg fence first ws next kb prior kbuf address lo items Before After M Fr(proj1(proj1(proj1 Bz)))Run Good At Here En Body Rz Pl)as(Rt&Pt&ExitSnap).
split;[|exact(Ych h x t bs tx Path(Ych x z t bs tx ReadSnap ExitSnap))].
split;[exact Rt|exists next;exact(conj Pt(conj LocZ Step))]. }
left;destruct(YiTH h x z bs pl rows n bo arr tx log builder msg fence first ev rec kb a b site f args body ls rt r ws cache prior kbuf address lo items addr base Floor Low Before Buffer After M Links Ev Fr Kb Lo Hi All Order Writer At Here En Body Flow Bank Prior ltac:(intros ->;discriminate Test))as(Data&Step).
exact(conj Data(Ych h x z bs tx Path Step)).
Qed.
End QcUV.
Module QcUW.
Import QaT QcP QJE QaD.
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
Import Qhr QYN Qju QyT QVT QbNd QT Qag Qvo QaF Qap QaE QaV QQ Qbc Qct QJ Qab Qd3 QcUV Qn9 QN Qdu.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Theorem YiTL(s t:state 64 HostMemory.HostMemory)ev rec bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base:let Post:=fun x=>YiTJ x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in eval s Yar=Some(ValWord(n2w 84)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbV s ws cache kb bs pl rows n bo arr tx log builder msg fence first -> (forall h y r,reached Yz s(Yh guestFn_op_sload)h ->Yj h=Yj s ->evaluate(Yh guestFn_op_sload,h)=(r,y) ->Yah r -> (Post y/\QcP.account_snapshot h y bs tx) /\Ya9 y ev rec) ->evaluate(Yz,s)=(None,t) ->Post t/\QcP.account_snapshot s t bs tx.
Proof.
intros Post Fetch Ms Fr Gap Low Before After Prefix Handler Run.
set(End:=exists next,YoV t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ YuW bs tx msg next/\Yo7 base cache next).
set(Q:=fun x:state 64 HostMemory.HostMemory=>memaddrs t=memaddrs x ->be t=be x -> (forall name,List.In name Ynv ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->End/\QcP.account_snapshot s t bs tx).
assert(KeepQ:forall x y,YW3 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q x ->Q y).
{ intros x y Frame W H.
intros Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:YbN t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\Q t/\Ya9 t ev rec).
2:{ destruct Result as(Rt&Qt&_);destruct(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))as(En&Snap);exact(conj(conj Rt En)Snap). }
refine(Yfvr Q KeepQ Yz s s t ev rec 84 bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items ltac:(cbn;auto 9) (reached_root _ _)Fetch Ms Fr Gap Low Before After _ Run).
intros h y r Body Eq Eval Good.
destruct(Handler h y r Body Eq Eval Good)as(((Ry&next& (Py&Cy) &Gaps&Step) &Snap) &Sy).
split;[exact Ry|split;[|exact Sy]].
intros Dm Byte Keys Words.
split.
2:{ pose proof Ry as(_& (_&_&_&_&_&RM&_) &_).
refine(Ych s h t bs tx(Yej s s h bs tx Eq(Yjc s bs tx))_).
refine(Ych h y t bs tx Snap(Y5z y t bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)Dm Byte _)).
intros p _ Last _ _;exact(Words p Last). }
assert(Ws:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals y)(strlit "ws")).
{ rewrite(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Run).
pose proof(proj1 Prefix)as(_&_&_&_&_&Ws&_).
pose proof(proj1 Cy)as(_&_&_&_&_&Wy&_).
exact(eq_trans Ws(eq_sym Wy)). }
exists next;split;[split|exact(conj Gaps Step)].
- apply(Yhg y t ws bs next kb pl rows n bo arr tx log builder msg fence first Cy Py).
pose proof Prefix as(_&_&_&hp&_&_&_& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
change(w2n hp<=scratchStart)in Max;intros;apply Words;lia.
- exact(YzN ws next kb bs pl rows n bo arr tx log builder msg fence first y t Keys Ws Dm Byte Words Cy).
Qed.
End QcUW.
Module QcUX.
Import QaT QcTq QcP QJE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import panLang.
Import QeO QaD Qio Q9L QD4 Qju Qhe QbaB QyT Q8D QbO5 QbFk QqS QbFi QT QEW QU Qbg Qeu FirstDirectRows QwW Qvo QgJ QaE QQ Qba Qbe Qab QcLB QcLC QN Qau SiteTracker Qaz Qbz QIJ QbAX Qae QaA.
Import QbZ QkM QbhV.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters SourceAllocation.
Import HostMemory.
Import lemmas.
Import alignment.
Import asm.
Import extra.
Theorem storage_read_prefix {F}(c t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr v ws cache kb prior kbuf address floor items:88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YbN c bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items ->88<=w2n ws ->Ycm c ws bs ->mapped c ->Ya c(strlit "addr")addr ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->Yaj bs tx ->YgC c tx ->YbV c ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhw c bs addr ->evaluate(Ygf,c)=(Some(panSem.Return v),t) ->exists mid last,lreach Ygf c YDz mid/\ evaluate(YDz,mid)=(Some(panSem.Return v),last) /\Yj t=Yj last/\ Ya mid(strlit "addr")addr/\Yhw mid bs addr/\ YbV mid ws cache kb bs pl rows n bo arr tx log builder msg fence first/\ Ycm mid ws bs/\ YbN mid bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items/\ QcP.account_snapshot c mid bs tx/\Ycb c mid bs tx msg fence first/\ forall hp,Yn c hp ->exists top,Yn mid top/\w2n hp<=w2n top.
Proof.
intros Low Room Gap After Rows WS Place M Addr Sk Order Links Cache Key Run.
pose proof Rows as(_& (_&_&_&_&_&Rc0&_) &_).
pose proof(proj1 M)as C.
cbn[Ygf Yh guestFn_get_storage body]in Run.
destruct(Yxm Ygf c c t _ _ _ _ _ v(lr0 _ _)Run)as(b&ls&rt&val&z1&last&En&Run1&L&Tail& ->).
pose proof(QgJ.lookup_body _ _ _ _ _ _ _ _ _ C En YCn)as ->.
set(c1:=set_locals ls(dec_clock c))in*.
assert(Sk1:FLOOKUP(globals c1)sk_key=Some(ValWord(YE bs)))by exact Sk.
assert(Fit:w2n(YE bs)+52<=dimword 64)by(destruct Order;pose proof(w2n_lt tx);lia).
pose proof(YGf c1 z1 _ val C Sk1 Fit Run1)as ->.
destruct(YjU c1 z1 _ _ C Sk1 Fit Run1)as(G1&U1).
destruct(evaluate_invariants _ _ _ _ Run1)as(D1&_&B1&_).
set(x1:=set_var(strlit "k")(ValWord(YE bs))(set_locals(locals c)z1))in*.
destruct(seq_call_ret _ _ _ _ _ _ Tail)as(mid&Mark&End).
exists mid,last;split;[exact(lrs _ _ _ _ _ _ L(l_seqr _ _ _ _ Mark))|split;[exact End|split;[reflexivity|split]]].
- destruct(YbP _ _ x1 mid None Mark Logic.I)as(vs&p2&ls2&rt2&v2&u2&_&_&_&_& ->).
change(Ya x1(strlit "addr")addr);apply Yat;[discriminate|exact Addr].
- pose proof(YgW c c1 _ _ _ _ _ _ _ _ _ _ _ _ Rc0 eq_refl eq_refl eq_refl eq_refl)as Rc1.
pose proof(YIL c1 z1 bs pl rows n bo arr tx log builder msg fence first _ C Sk1 Order Rc1 Run1)as Rz1.
pose proof(YgW z1 x1 _ _ _ _ _ _ _ _ _ _ _ _ Rz1 eq_refl eq_refl eq_refl eq_refl)as Rx.
pose proof(YgmP c1 z1 bs pl rows n bo arr tx log builder msg fence first addr Rc1 Order G1 D1 B1 U1(Yiy c c1 bs addr eq_refl Key))as Kz.
assert(Mx:mapped x1)by exact(YI _ _ _ _ Run1 M).
split;[exact(YgmR x1 mid bs pl rows n bo arr tx log builder msg fence first addr(YE bs)Rx(Yiy z1 x1 bs addr eq_refl Kz)Mx(YaS _ _ _)Mark)|].
pose proof(YgU2 c x1 bs pl rows n bo arr tx log builder msg fence first(proj1 Order)(proj2 Order)G1 D1 B1 U1 Rc0)as Keep.
pose proof(proj2 Keep Links)as Lx.
pose proof(Y68 c1 z1 ws cache kb bs pl rows n bo arr tx log builder msg fence first(YcV c c1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cache)Order G1 D1 B1 U1)as Cz.
destruct(Yi35 x1 mid bs tx msg fence first(YS bs pl rows n bo arr tx log builder fence first)ltac:(left;left;left;auto)ltac:(left;right;auto)ltac:(right;auto)Mx Rx(or_introl(active_key_region bs pl rows n bo arr tx log builder)) (proj1 Lx)Order(YaS _ _ _)Mark)as(_&Hold&Preserve).
split;[exact(Preserve ws cache kb pl rows n bo arr log builder(YcV z1 x1 ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cz))|].
assert(Buf:Yeh c x1(w2n(YE bs))52)by exact U1.
split.
+refine(Yhg c mid ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros a LowA HighA.
transitivity(memory x1 a).
*apply(Hold(n2w 88)(w2n bs+80-88));[left;left;do 5 right;auto|].
unfold YD;change(w2n(n2w 88:word 64))with 88;lia.
*apply Buf;left;destruct Order;lia.
+split.
*exact(Yi36 x1 mid bs pl rows n bo arr tx log builder msg fence first prior kbuf address floor items Mx After Order(proj1 Lx) (YD2 c x1 bs pl rows n bo arr tx prior log kbuf address builder msg fence first floor items(proj1 Order)Gap After G1 D1 B1 Buf Rows) (YaS _ _ _)Mark).
*split.
1:{ refine(Ych c x1 mid bs tx _(YiRu x1 mid bs pl rows n bo arr tx log builder msg fence first(Build_record_table 24 52 56 32) "k" (YE bs)Rx ltac:(cbn;auto 8)Mx(YaS _ _ _)Mark)).
refine(Y5z c x1 bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)Rc0(fun _ _ W=>W)D1 B1 _).
intros p _ _ _ Safe;apply Buf;specialize(Safe(proj1 Order)Gap);lia. }
split.
2:{ intros hp Hp.
destruct(proj1 Cache)as(h&H&A&Lim&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(Hx:Yn x1 hp)by(unfold Yn;change(globals x1)with(globals z1);rewrite G1;exact Hp).
destruct(Yf73(Yep 24 "k")x1 mid hp None ltac:(vm_compute;reflexivity)Mx Hx A Lim Mark Logic.I)as(top&Ptr&_&Grow&_).
exists top;exact(conj Ptr Grow). }
refine(Yfr c x1 mid bs tx msg fence first(YKm c x1 kb bs pl rows n bo arr tx log builder msg fence first Rc0 Low Room Order G1 D1 B1(fun a _ _ W=>U1 a W))_).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 x1 bs tx msg fence first base X Rx RX)as Joined.
apply(Yen mid bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(Yi35 x1 mid bs tx msg fence first Ow ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity)Mx Joined(or_introl(or_introl(active_key_region bs pl rows n bo arr tx log builder))) (proj1 Lx)Order(YaS _ _ _)Mark)).
Qed.
End QcUX.
Module QcUY.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qat Qau QcH Qae Qad QU QQ QN QT QfT QhU Qa9 QgU Qj8 QiP Qeg QOw.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem YiTM {F}(s t:state 64 F)hp tab size stride lanes a owns key value ret:Y2z s hp tab size stride a ->YcUa owns tab stride a -> (forall b n,owns b n ->w2n b+n<=w2n hp) -> (forall cell,YcI key size cell ->exists b n,owns b n/\YD b n cell) ->w2n key+size<=dimword 64 ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n tab ->YlI size ->stride=8*lanes ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Y2z t stop tab size stride new/\YcUa owns tab stride new.
Proof.
intros(Min&Ak&An&Ao&End&Shape)Sep Bounds Query Fit H A High Base Width Str M T K V Run.
destruct Shape as[(Lay&Head&Empty)|(p&q&Ready&Range&Twice)].
- pose proof(YbXP s t tab(n2w 1)size stride(array_keys a) (array_nodes a) (array_order a) (n2w 0) (Yde a) (Word value)ret M T V Empty Head ltac:(change(1<=2*array_half a);lia)ltac:(change(0<2*array_half a);lia)Lay Run)as(G&Ready).
exists hp,a;split;[unfold Yn;rewrite G;exact H|].
split;[exact A|split;[lia|split;[|exact Sep]]].
refine(conj Min(conj Ak(conj An(conj Ao(conj End _))))).
right;exists(n2w 1),(n2w 2);split.
+apply YbdM;[unfold Yde;lia|exact Ready].
+change(0<2<=2*array_half a/\2=2*1);lia.
- assert(L:YJk s hp tab size stride(Yxb owns tab stride)).
{ exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj Ready(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))). }
assert(Post:exists stop,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ YJk t stop tab size stride(Yxb owns tab stride)).
{ eapply YbmV;[exact L| |exact H|exact A|exact High|exact Base|exact Width|exact Str| |exact M|exact T|exact K|exact V|exact Run].
+intros ks ns os cap ns' os' Gap Nodes Order b len Hb.
destruct(Gap b len Hb)as(Header&_);pose proof(Bounds b len Hb)as Bound.
split;[exact Header|split;[left;exact Bound|split;left;lia]].
+intros ks ns os cap pos next Fresh Gap.
pose proof Fresh as(((_&_&_&_&Small&_) &_) &_).
apply Ybmb;[unfold YlI in Width;lia|exact Small|exact Fit| |].
*intros cell Kind;destruct(Query cell Kind)as(b&len&Hb& [_ Last]);specialize(Bounds b len Hb);lia.
*intros cell Kind;destruct(Query cell Kind)as(b&len&Hb&Own).
destruct(Gap b len Hb)as(A1&B&C&D);unfold YbmZ.
pose proof(contained_outside _ _ _ _ _ Own A1);pose proof(contained_outside _ _ _ _ _ Own B);pose proof(contained_outside _ _ _ _ _ Own C);pose proof(contained_outside _ _ _ _ _ Own D);tauto.
}
destruct Post as(stop&P&Al&Span&R).
destruct(YcUb _ _ _ _ _ _ R)as(new&Contents&S).
exists stop,new;exact(conj P(conj Al(conj Span(conj Contents S)))).
Qed.
End QcUY.
Module QcUZ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcr Qat QbV Qek Qau Qae Qad QU QQ QN QT QayY QcUY QcF QcC.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YiTN(hp:word 64)item next:=forall b len,w2n b+len<=w2n hp -> (forall c k,YV item c k ->YU b len c k) ->forall c k,YV next c k ->YU b len c k.
Lemma YiTO hp item:YiTN hp item item.
Proof. intros b len _ D;exact D. Qed.
Lemma YiTP(hp h:word 64)item next:w2n hp<=w2n h ->YiTN h item next ->YiTN hp item next.
Proof. intros G Step b len L;exact(Step b len ltac:(lia)). Qed.
  Theorem YiTQ {F}(s t:state 64 F)hp ws item owns key value ret:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->sourceBase<=w2n ws ->YbY s hp ws item ->Yau owns item -> (forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Ycg 32(YeMj ws owns)key ->Ya s(strlit "t")(Yo item) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop arrays,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ YbY t stop ws(Yd7 item arrays) /\Yau owns(Yd7 item arrays) /\ YiTN hp item(Yd7 item arrays) /\ forall b len a,owns b len ->YD b len a ->memory t a=memory s a.
Proof.
intros M H A Limit Low Cache Away Bounds Query T K V Run.
destruct(YeMk s t hp ws item owns key value ret M H A Limit Low Cache Away Bounds Query T K V Run)as(stop&arrays&Ptr&Al&Span&Next&Clear&Keep).
exists stop,arrays;refine(conj Ptr(conj Al(conj Span(conj Next(conj Clear(conj _ Keep)))))).
destruct Cache as(_&_&Width&Older&Ready).
destruct Query as(Fit&Cover).
set(regions:=YeMj ws owns).
assert(Header:YV item(Yo item)88)by(left;auto).
pose proof(proj2(Ydw s hp item _ _ Ready Header))as Room.
assert(Apart:Yau regions item).
{ intros b len c n[(-> & ->)|Own]Seg;[left|exact(Away b len c n Own Seg)].
pose proof(proj1(Ydw s hp item _ _ Ready Seg));lia. }
assert(RegionBounds:forall b len,regions b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[(-> & ->)|Own];[unfold sourceBase in Low;lia|exact(Bounds b len Own)]. }
intros b n Before Gap.
set(X:=fun(c:word 64)k=>regions c k \/ (c=b/\k=n)).
assert(Sep:Yau X item).
{ intros c k d j[R|(-> & ->)];[exact(Apart c k d j R)|exact(Gap d j)]. }
destruct Ready as(Base&Key&Wide&Contents).
destruct(YiTM s t hp(Yo item)(Yaw item)(table_stride item)(table_lanes item) (table_arrays_at item)X key value ret Contents(proj1(YfV X item)Sep)ltac:(intros c k[R|(-> & ->)];[exact(proj2(proj2(RegionBounds c k R)))|exact Before])ltac:(intros a W;rewrite Width in W;destruct(Cover a W)as(c&k&R&Cell);exists c,k;exact(conj(or_introl R)Cell))ltac:(now rewrite Width)H A Limit Base Key eq_refl M T K V Run)as(top&other&_&_&_&New&S).
assert(R:YaB t top(Yd7 item other))by exact(conj Base(conj Key(conj Wide New))).
destruct Next as(_&_&_&_&Actual).
pose proof(Yba t stop top(Yd7 item arrays)(Yd7 item other) (YaQ _ _ _ Actual)(YaQ _ _ _ R)eq_refl)as E.
rewrite E;intros c k;exact(proj2(YfV X(Yd7 item other))S b n c k(or_intror(conj eq_refl eq_refl))).
Qed.
End QcUZ.
Module QcUa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import Parameters SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import alignment.
Import QaB Qr8 QT QU Qjy FirstDirectRows QQ Qek QKu QbFa QJ Qaj Qann QN Qat SiteTracker Qae Qa9 Qar QayU QayY Qad Qcr.
Import QbTu QcUZ.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Definition YiTR {F}(t:state 64 F)(hp ws:word 64)item:=exists stop next,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\ YbY t stop ws next/\YiTN hp item next.
Lemma YiTS {F}(x y:state 64 F)hp ws item:Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->YiTR x hp ws item ->YiTR y hp ws item.
Proof.
intros E D B(stop&it&P&S&C&Step).
pose proof(f_equal snd E)as Gg;cbn in Gg.
exists stop,it;split;[unfold Yn in*;rewrite Gg;exact P|].
exact(conj S(conj(cache_transfer x y stop ws it E D B C)Step)).
Qed.
Theorem YiTT {F}(e t:state 64 F)root hp fp sp ws item owns v:mapped e ->Ya e(strlit "root")root ->YbY e hp ws item ->YaH e hp fp sp ->YbD hp fp sp ->w2n hp<=w2n Yy ->sourceBase<=w2n ws ->Yau owns item ->(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp) ->Ycg 32(YeMj ws owns)root ->evaluate(Yh guestFn_ws_storage_trie,e)=(Some(panSem.Return v),t) ->YiTR t hp ws item.
Proof.
intros M Hr Cache P O Lim Ws Ap Bound Key Run.
destruct trie_tables as(Tdec&Tset&Rget).
unfold guestFn_ws_storage_trie in Run;cbn[Yh]in Run.
destruct(YdMH _ _ _ _ e t _ Run ltac:(discriminate))as(val&u&Ev&_&Run1&Et).
rewrite(ws_slot_eval e hp ws item Cache)in Ev;injection Ev as<-.
set(e1:=set_var(strlit "t")(ValWord(Yo item))e)in*.
destruct(YdrM _ _ _ _ _ e1 u v Run1)as(b1&ls1&rt1&mv&mid&last&En1&G1&Edge1&Tail1&Eu).
destruct(FirstDirectRows.reader_entry e1 mid(strlit "htab_get")_ _ _ _ _(proj1 M)Rget En1 G1)as(Mm1&Gm1&Dm1&Bm1&Cm1).
lazymatch type of Tail1 with evaluate(_,?st0)=_=>set(n1:=st0)in*end.
assert(Mn1:Yx n1=Yx e)by(unfold n1,Yx;cbn;rewrite Mm1,Gm1;reflexivity).
assert(Dn1:memaddrs n1=memaddrs e)by exact Dm1.
assert(Bn1:be n1=be e)by exact Bm1.
assert(Cn1:code n1=Yi)by exact Cm1.
assert(Base:YiTR e hp ws item).
{ exists hp,item;split;[exact(proj1 P)|split;[lia|split;[exact Cache|apply YiTO]]]. }
rewrite evaluate_eqn in Tail1;cbn[evaluate_body]in Tail1;rewrite fix_clock_evaluate in Tail1.
destruct(evaluate(If _ _ _,n1))as[[r1|]u1]eqn:B1.
- injection Tail1 as -> <-.
lazymatch type of B1 with evaluate(?q,_)=_=>pose proof(YgH(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl n1 u1 _ Cn1 B1)as Du end.
destruct(evaluate_invariants _ _ _ _ B1)as(Du1&_&Bu1&_).
subst t u;apply(YiTS e);[unfold Yx in*;cbn;rewrite Du;exact Mn1|cbn;rewrite Du1;exact Dn1|cbn;rewrite Bu1;exact Bn1|exact Base].
- assert(Eu1:u1=n1).
{ revert B1;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval n1(Cmp _ _ _))as[x|];[destruct x;try match goal with w:word_lab _ _|-_=>destruct w end|];try(intros B;injection B as E0 _;discriminate E0).
match goal with|-match ?w with Word _=>_ end=_ ->_=>destruct w end.
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end;rewrite evaluate_eqn;cbn[evaluate_body];[|intros B;injection B as<-;reflexivity].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;intros B;try discriminate B. }
subst u1.
destruct(YdrM _ _ _ _ _ n1 last v Tail1)as(b2&ls2&rt2&nv&mid2&last2&En2&G2&Edge2&Tail2&Elast).
destruct(YdG n1(strlit "decode_witness_to_mpt")_ b2 ls2 rt2 _ _ _ 1%nat(strlit "root_hash")(Var Local(strlit "root"))Cn1 En2 Tdec eq_refl eq_refl)as(o2&Eb2&_&_);subst b2.
set(e2:=set_locals ls2(dec_clock n1))in*.
assert(Me2:mapped e2)by(split;[exact Cn1|change(memaddrs n1=ordinaryDomain);rewrite Dn1;exact(proj2 M)]).
assert(Ge2:globals e2=globals e)by exact(f_equal snd Mn1).
assert(P2:YaH e2 hp fp sp)by(unfold YaH in*;rewrite Ge2;exact P).
assert(Cache2:YbY e2 hp ws item)by exact(cache_transfer e e2 hp ws item Mn1 Dn1 Bn1 Cache).
destruct(YeMV e2 mid2 hp fp sp ws item nv Me2 P2 O Ws Cache2 G2)as(stop&Pstop&Span&CacheM).
destruct(YfYx e2 mid2 hp fp sp nv Me2 P2 O G2)as(stop' &Pstop' &Al&_).
assert(Es:stop'=stop)by(unfold Yn in*;rewrite Pstop in Pstop';injection Pstop' as ->;reflexivity).
subst stop'.
pose proof(YI _ e2 _ _ G2 Me2)as Mm2.
lazymatch type of Tail2 with evaluate(_,?st0)=_=>set(n2:=st0)in*end.
assert(Cn2:code n2=Yi)by exact(proj1 Mm2).
pose proof(fun Hf=>YaG _ _ n2 last2 v Hf Tail2)as RS;destruct(RS eq_refl)as(u3&Dc&Rt).
destruct(call_none _ _ n2 u3 Dc)as(b3&ls3&rt3&v3&z3&En3&Run3&Eu3).
destruct(YdG n2(strlit "htab_set")_ b3 ls3 rt3 _ _ _ 0%nat(strlit "t")(Var Local(strlit "t"))Cn2 En3 Tset eq_refl eq_refl)as(ot&Eb3&Eot&Hot);subst b3.
destruct(YdG n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 1%nat(strlit "key")(Var Local(strlit "root"))Cn2 En3 Tset eq_refl eq_refl)as(ok&_&Eok&Hok).
destruct(YdG n2(strlit "htab_set")_ _ ls3 rt3 _ _ _ 2%nat(strlit "value")(Op asm.Add[Var Local(strlit "node");panLang.Const(n2w 1)])Cn2 En3 Tset eq_refl eq_refl)as(ov&_&_&Hov).
assert(Lt:FLOOKUP(locals n2)(strlit "t")=Some(ValWord(Yo item))).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;reflexivity. }
assert(Lr0:FLOOKUP(locals n2)(strlit "root")=Some(ValWord root)).
{ unfold n2,n1,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;exact Hr. }
cbn[eval lookup_kvar]in Eot,Eok;rewrite Lt in Eot;rewrite Lr0 in Eok;injection Eot as<-;injection Eok as<-.
set(e3:=set_locals ls3(dec_clock n2))in*.
assert(Me3:mapped e3)by exact Mm2.
assert(Cache3:YbY e3 stop ws item)by exact(cache_transfer mid2 e3 stop ws item eq_refl eq_refl eq_refl CacheM).
assert(P3:Yn e3 stop)by exact Pstop.
assert(Bound3:forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop)by(intros b len Ob;destruct(Bound b len Ob)as(X1&X2&X3);repeat split;lia).
destruct(YiTQ e3 z3 stop ws item owns root ov v3 Me3 P3 Al(proj2 Span)Ws Cache3 Ap Bound3 Key Hot Hok Hov Run3)as(stop3&arrays&P3' &Al3&Span3&CacheZ&_&Step&_).
lazymatch type of Rt with evaluate(?q,_)=_=>pose proof(YgH(fun _=>false)ltac:(intros f NotRead;discriminate NotRead)q eq_refl u3 last2 _ ltac:(subst u3;exact(proj1(YI _ e3 _ _ Run3 Me3)))Rt)as Dr end.
destruct(evaluate_invariants _ _ _ _ Rt)as(Dr1&_&Br1&_).
subst t u last u3.
apply(YiTS z3);[unfold Yx in*;cbn;rewrite Dr;reflexivity|cbn;rewrite Dr1;reflexivity|cbn;rewrite Br1;reflexivity|].
exists stop3,(Yd7 item arrays);split;[exact P3'|split;[lia|exact(conj CacheZ(YiTP hp stop item _(proj1 Span)Step))]].
Qed.
End QcUa.
Module QcUb.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QbNX QbTw QbU0 QbTf QbTv QO1 Qaw QaF Qah Qai Qcc Q6S QbR Qab Qann QY QG Qaya QbV Qan QcB QQ Qac QbTt QaXA QJ QN Qat QarI QbIZ Qae Qar Qcr QbTu QcH Qek QayY Qau QcL0 QcUa QcUZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiTU {F}(s e t:state 64 F)hp fp sp lo hi ws nib empty code_hash item v:mapped s ->YaH s hp fp sp ->YbD hp fp sp ->Yb5 s YcZ YcY YG ->Y6d s ws lo hi ->w2n YG<=w2n ws ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->w2n ws<=w2n hp ->88<=w2n empty ->w2n empty+32<=w2n ws ->reached YuV s Ywa e ->YZ e ->(exists h,Yn e h/\w2n hp<=w2n h/\YbY e h ws item) ->evaluate(Ywa,e)=(Some(panSem.Return v),t) ->YiTR t hp ws item.
Proof.
intros M A O Layout Forest Floor Nib Room Default Hash Lo Hi Ws EL EH Into(h&f&p&Ar&Ord) (h' &P&Span&C)Run.
unfold Yn in P;rewrite(proj1 Ar)in P;injection P as<-.
pose proof(YgGt s hp ws nib lo hi M(proj1 A) (proj1(proj2 O))Layout Forest Floor Nib Room)as Leaf.
destruct(YgGy s e hp fp sp lo hi ws empty code_hash M A O ltac:(lia)Default Hash Leaf Lo Hi EL EH Into)as(root&R&L&U).
assert(Low:sourceBase<=w2n ws)by(change(2701132496<=w2n ws)in Floor;unfold sourceBase;lia).
set(X:=fun(b:word 64)len=>b=n2w 88/\len=w2n ws+40-88).
pose proof C as(_&_&_&Before&Ready).
assert(Apart:Yau X item).
{ intros b len c k(-> & ->)Sg;left;pose proof(proj1(Ydw e h item c k Ready Sg)).
change(w2n(n2w 88:word 64))with 88;lia. }
assert(Valid:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n h).
{ intros b len(-> & ->).
pose proof(proj2(Ydw e h item _ _ Ready(or_introl(conj eq_refl eq_refl)))).
change(w2n(n2w 88:word 64))with 88;lia. }
assert(Query:Ycg 32(YeMj ws X)root).
{ assert(Fit:w2n root+32<=dimword 64)by(pose proof(w2n_lt ws);lia).
split;[exact Fit|intros a(j&J& ->)].
exists(n2w 88),(w2n ws+40-88);split;[right;split;reflexivity|].
unfold YD;rewrite(YoW root 32 j Fit J).
change(w2n(n2w 88:word 64))with 88.
assert(First:11<=(w2n root+j)/8)by(change(88/8<=(w2n root+j)/8);apply N.Div0.div_le_mono;lia).
pose proof(N.div_mod(w2n root+j)8 ltac:(discriminate));lia. }
destruct(YiTT e t root h f p ws item X v(path_mapped _ _ _ _ M Into)R C Ar Ord(proj1(proj2 Ord))Low Apart Valid Query Run)as(top&next&Ptr&Grow&Cache&Step).
exists top,next;split;[exact Ptr|split;[lia|exact(conj Cache(YiTP hp h item next Span Step))]].
Qed.
Theorem YiTV input ctxt s0 k sys s t lower hp fp sp lo hi ws nib empty code_hash item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in reached QG.entry_call start main sys ->reached main sys YuV s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->YbY s hp ws item ->YaH s hp fp sp ->YbD hp fp sp ->Yb5 s YcZ YcY YG ->Y6d s ws lo hi ->FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib) ->w2n nib+64<=w2n ws ->FLOOKUP(globals s)(strlit "empty_trie_root")=Some(ValWord empty) ->FLOOKUP(globals s)(strlit "empty_code_hash")=Some(ValWord code_hash) ->88<=lo ->hi<=w2n ws ->88<=w2n empty ->w2n empty+32<=w2n ws ->evaluate(YuV,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\YbY t top ws next/\YiTN hp item next.
Proof.
intros D start main Sys At U P Work WC A O Layout Forest Nib Room Default Hash Lo Hi EL EH Run Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YgFS s t ret(proj1 Ms)Run)as(x&z&v&Read&Frame&Get&Cases).
assert(H:Yn x hp)by(change(Yn(Yj x)hp);rewrite Frame;exact(proj1 A)).
destruct(Yhz1 input ctxt s0 k sys x z lower hp hp ws item v D Sys(reached_trans _ _ _ _ _ _ At Read)U P H(conj(N.le_refl _)(proj1(proj2 O)))Work(Yyt s x hp ws item Frame WC)Get(N.le_trans _ _ _ Time(YgH0 _ _ _ _ _ _ _ _ Read Run Get)))as(h&Hz&Bz&Cz&_).
destruct Cases as[Done|(e&y&u&last&out&Into&Entry&Call&Site&Next&Body&Exit)].
- exists h,item;split;[change(Yn(Yj t)h);rewrite Done;exact Hz|exact(conj(Yyt z t h ws item Done Cz)(YiTO hp item))].
- assert(Ae:YZ e).
{ refine(Yld Yffu start e Ywa lower(proj1 trie_entry_excluded)(proj2 trie_entry_excluded)eq_refl eq_refl _ _ _ M(Yaa _ _ _ D)U P _(reached_trans _ _ _ _ _ _ Root Into)_).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
- vm_compute;reflexivity.
- exact(N.le_trans _ _ _ Time(N.le_trans _ _ _(YgH0 _ _ _ _ _ _ _ _ Into Run Call)(evaluate_clock _ _ _ _ Call))). }
assert(W:w2n ws<=w2n hp).
{ destruct WC as(_&_&_&Weak&Ready).
pose proof(proj2(Ydw s hp item _ _ Ready(or_introl(conj eq_refl eq_refl))));lia. }
assert(He:Yn e h)by(change(Yn(Yj e)h);rewrite Entry;exact Hz).
destruct(YiTU s e y hp fp sp lo hi ws nib empty code_hash item out Ms A O Layout Forest(proj1 Work)Nib Room Default Hash Lo Hi W EL EH Into Ae(ex_intro _ h(conj He(conj(proj1 Bz)(Yyt z e h ws item Entry Cz))))Call)as(top&next&Hy&Grow&Cy&Away).
assert(Hu:Yn u top)by(change(Yn(Yj u)top);rewrite Next;exact Hy).
destruct(Yi2Z input ctxt s0 k sys u last lower top ws next ret D Sys(reached_trans _ _ _ _ _ _ At Site)U P Work Hu(proj2 Grow)(Yyt y u top ws next Next Cy)Body(N.le_trans _ _ _ Time(YgH0 _ _ _ _ _ _ _ _ Site Run Body)))as(fin&Hf&Cf).
exists fin,next;split;[change(Yn(Yj t)fin);rewrite Exit;exact Hf|exact(conj(Yyt last t fin ws next Exit Cf)Away)].
Qed.
Theorem YiTW input ctxt s0 k sys s t lower hp ws item ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yz in reached QG.entry_call start main sys ->reached main sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->Yn s hp ->YbY s hp ws item ->YgH8 s ws ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists top next,Yn t top/\YbY t top ws next/\YiTN hp item next.
Proof.
intros D start main Sys At U P Work H WC((h&fp&sp&A&O) &Layout&lo&hi&empty&code_hash&Forest&Default&Hash&Lo&Hi&EL&EH)Run Time.
unfold Yn in H.
assert(Same:h=hp)by(unfold YaH in A;rewrite H in A;destruct A as[Eq _];now injection Eq).
subst h.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(proj1(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At)))as Code.
pose proof Work as(_&_&_&nib&K&Room).
pose proof(Y22 input ctxt s0 k sys Ycy s D Sys At)as Eq.
destruct(YdrM _ _ _ _ _ s t ret Run)as(b&ls&rt&v&z&last&En&Get&Edge&Tail&Exit).
assert(Decl:FLOOKUP Yi(strlit "ws_get_storage")=Some([(strlit "addr",One);(strlit "key",One)],(YuV,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&L&_);unfold lookup_code in L;rewrite Code,Decl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
set(e:=set_locals ls(dec_clock s))in*.
assert(Path:reached Ycy s YuV e)by(eapply reached_child;[apply reached_root|eapply bound_run;exact En]).
assert(Cut:lower<=clock z)by(exact(N.le_trans _ _ _ Time(YgH0 _ _ _ _ _ _ _ _ Path Run Get))).
assert(Fe:Y6d e ws lo hi).
{ apply(YcoO s e ws hp lo hi Forest H);[exists hp;exact(conj H(conj(N.le_refl _)(proj1(proj2 O))))|reflexivity|intros;reflexivity]. }
destruct(YiTV input ctxt s0 k sys e z lower hp fp sp lo hi ws nib empty code_hash item v D Sys(reached_trans _ _ _ _ _ _ At Path)U P Work(Yyt s e hp ws item eq_refl WC)A O Layout Fe(eq_trans Eq K)Room Default Hash Lo Hi EL EH Get Cut)as(top&next&Ptr&Ready&Away).
assert(Frame:Yj t=Yj z).
{ subst t;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
destruct(eval _ _)in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;reflexivity. }
exists top,next;split;[change(Yn(Yj t)top);rewrite Frame;exact Ptr|split;[exact(Yyt z t top ws next Frame Ready)|exact Away]].
Qed.
End QcUb.
Module QcUc.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Q1K QcD Qhe Qe5 QVT QbU0 QaF QeR Qba Qai Q6S QJ QbR Qd3 QcL1 Qn9 QN Qau Qat QG Qae QcUb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiTX input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in let tables:=(old++fresh)++warm in let X:=Yi2c bs tx msg kb tables in reached QG.entry_call start Yz sys ->reached Yz sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n ws<=w2n msg ->Yaj bs tx ->Yay s ws item ->YfZO ws item bs -> (forall b len,YoH ws item b len ->YU b len kb 32) ->Yhe s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm -> (forall r,List.In r tables ->Yau(YoH ws item)r) ->YgH8 s ws ->YuW bs tx msg item ->w2n ws<=w2n bs ->88<=w2n kb ->w2n kb+32<=w2n bs ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ycm s ws bs ->exists next,YoV t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ YuW bs tx msg next/\Yo7 hp item next.
Proof.
intros D start tables X Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time Place.
destruct(Yi2d input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret D Sys At U P Work Low Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time)as(_&next&Gap&Keep&Cache).
exists next;split;[exact(conj(Keep Place)Cache)|split;[exact Gap|]].
destruct Live as(h&H&_&_&Min&Ready).
pose proof(proj1 Lay)as Ptr;unfold Yn in H,Ptr;rewrite Ptr in H;injection H as<-.
destruct(YiTW input ctxt s0 fuel sys s t lower hp ws item ret D Sys At U P Work Ptr Ready Reader Run Time)as(top&other&Pt&New&Apart).
pose proof Cache as((hp' &Ptr' &Al&Max&_) &_).
unfold Yn in Pt,Ptr';rewrite Pt in Ptr';injection Ptr' as<-.
assert(Curr:Yay t ws other)by(exists top;exact(conj Pt(conj Al(conj Max(conj Min New))))).
destruct(live_cache_unique t ws next ws other(proj1 Cache)Curr)as(_& ->).
intros b len _ _ Bound;exact(Apart b len Bound).
Qed.
End QcUc.
Module QcUd.
Import QcTl QcP Qaa QZ.
Import Parameters.
Import HostMemory.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QblV QbTI QVT Qb9z Qb9l QbU0 Qci Qag QO1 Qaw Qb9a Qan Qvo QaF Qah QaE QhB QnT QQ Qba Qac Qai Q6S Qaq QJ QbR QcL6 Qd3 QcUc Qn9 QcL0 Qcw QY Qbh QN Qau Qat QG Qae QbZ QeR.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YiTY input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first ret prior kbuf address lo inner:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in reached QG.entry_call start Yz sys ->reached Yz sys Ycy s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n ws<=w2n bs ->Yaj bs tx ->88<=w2n kb ->w2n kb+32<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YoV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->YuW bs tx msg item ->YgH8 s ws ->YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo inner -> (forall c k,YV item c k ->YU log YP c k) -> (forall r,List.In r inner ->Yau(YV item)r) ->evaluate(Ycy,s)=(Some(panSem.Return ret),t) ->lower<=clock t -> (QcP.account_snapshot s t bs tx/\Ycb s t bs tx msg fence first/\YbN t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo inner) /\ exists next,YoV t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ YuW bs tx msg next/\forall hp,Yn s hp ->Yo7 hp item next.
Proof.
intros D start Sys At U P Work WS Order K88 KB Before After(Place&Live&Key&Kb&hp&old&fresh&warm&Lay&Sep)Loc Reader Rows Journal ClearInner Run Time.
pose proof Lay as(H&Align&Limit&BT&TF&FM&MF&FH&_).
split.
2:{ destruct(YiTX input ctxt s0 fuel sys s t lower ws item kb bs pl rows n bo arr tx log builder msg fence first hp old fresh warm ret D Sys At U P Work ltac:(lia)Order Live Key Kb Lay Sep Reader Loc WS K88 KB Run Time Place)as(next&Post&Gaps&Step).
exists next;split;[exact Post|split;[exact Gaps|]].
intros h0 P0;unfold Yn in H,P0;rewrite H in P0;injection P0 as<-;exact Step. }
destruct Live as(h&Ptr&_&_&Min&WC).
set(tables:=inner++(old++fresh)++warm)in*.
set(X:=Yi2w bs tx msg log tables)in*.
pose proof Rows as(_& (_&_&_&_&_&_&_&Ext&_) &_).
pose proof(proj1(Ext hp old fresh warm Lay))as Group.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Sponge&_&_&nib&K&Space).
pose proof(Y22 input ctxt s0 fuel sys Ycy s D Sys At)as Eq.
assert(Nib:FLOOKUP(globals s)(strlit "mpt_nib_scratch")=Some(ValWord nib))by exact(eq_trans Eq K).
assert(Fit:forall b len,X b len ->w2n bs<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Sg)]]]|(-> & ->)];try solve[lia].
2:{ change(YP)with 16777216;change(YP)with 16777216 in After;lia. }
pose proof(Yf32 s bs pl rows n bo arr tx log builder fence first hp tables r b len Group I Sg)as Start.
destruct(proj1 Group r I)as((Base&_&Stride&Ready) &_).
pose proof(YcE s hp _ _ _ _ Ready Base Stride b len Sg);lia. }
assert(Width:forall b len,X b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
{ intros b len I;specialize(Fit b len I);change(w2n YG)with 2701132496 in Sponge;lia. }
assert(Clear:Yau X item).
{ intros b len c k[[(-> & ->)|[(-> & ->)|[(-> & ->)|(r&I&Part)]]]|(-> & ->)]Seg.
- destruct(proj1(Loc c k Seg));destruct Order;unfold YU;lia.
- exact(proj1(proj2(Loc c k Seg))).
- exact(proj2(proj2(Loc c k Seg))).
- unfold tables in I;apply in_app_or in I as[I|I].
+destruct(ClearInner r I c k b len Seg Part);[right|left];assumption.
+destruct(Sep r I c k b len(or_intror Seg)Part);[right|left];assumption.
- exact(Journal c k Seg). }
destruct(Yi2b input ctxt s0 fuel sys s t lower hp ws item X ret D Sys At U P Work H WC Reader Clear Width Run Time)as(stop&next&Top&Ready&Away&Keep).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof(proj1 Ms)as Code.
assert(LowHp:sourceBase<=w2n hp)by lia.
assert(Range:YgZ s)by(exists hp;split;[exact H|exact(conj LowHp(conj Limit Align))]).
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base)(Ycy,s)Root eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Al).
unfold Yn in Top;rewrite Top in Ptr;injection Ptr as<-.
assert(Names:forall k,List.In k Yf3y ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name In;pose proof(ProofBatch0080.Qb9z.storage_witness_frame_keys)as All;apply List.forallb_forall with(x:=name)in All;[|exact In].
apply Bool.andb_true_iff in All as(Closed&AtKey);exact(Yao _ _ Closed(Ycy,s)(proj1 Ms)AtKey _ _ Run). }
pose proof(Names(strlit "bs") (or_introl eq_refl))as Bs.
pose proof(Names(strlit "ts") (or_intror(or_introl eq_refl)))as Ts.
destruct(Yie Ycy s t(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run)as(q&Q&Span).
unfold Yn in Q;rewrite Top in Q;injection Q as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Counters:forall k,List.In k[journal_key;strlit "journal";strlit "journal_cap"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros name I;apply Names;destruct I as[<-|[<-|[<-|[]]]];unfold Yf3y;cbn[List.In];tauto. }
assert(Cells:forall a,YgDc bs tx msg log tables a ->memory t a=memory s a).
{
assert(Frame:forall b len a,X b len ->YD b len a ->memory t a=memory s a).
{ intros b len a I Cell;specialize(Fit b len I).
refine(Keep b len a I Cell _ _);unfold YD in Cell;[lia|].
intros ptr Val;rewrite Nib in Val;injection Val as<-;lia. }
intros a[[C|[C|[C|(r&b&len&I&Sg&C)]]]|C].
+apply(Frame bs 80 a);[left;left;auto|exact C].
+apply(Frame tx 72 a);[left;right;left;auto|exact C].
+apply(Frame msg 176 a);[left;right;right;left;auto|exact C].
+apply(Frame b len a);[left;do 3 right;exists r;auto|exact C].
+apply(Frame log YP a);[right;auto|exact C].
}
assert(KeepLayout:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a A;apply Cells;left.
destruct A as[Part|[Part|[Part|(r&b&len&I&Sg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists r,b,len;split;[apply in_or_app;now right|exact(conj Sg Cell)]. }
split.
{ pose proof Lay as(_&_&_&_&_&_&_&_&_&_&Bl&_).
refine(YiRg s t bs tx hp old Dom Byte Bl _ _).
- intros i J;unfold Yl;apply KeepLayout;left.
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros row Member.
assert(InGroup:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;now left).
split;[exact(proj1(proj1 Group row(in_or_app _ _ _(or_intror InGroup))))|].
intros b len a Part Cell;apply KeepLayout;right;right;right;exists row,b,len;auto. }
split;[exact(Y3x s t bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm Lay Top Al Span Bs Ts Dom Byte KeepLayout)|].
exact(Ygtj s t stop bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo hp old fresh warm inner Rows Lay After Dom Byte Counters Bs Ts Cells Top Al Span).
Qed.
End QcUd.
Module QcUe.
Import QcTs QcP QgY.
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
Import QD4 Qju Qhe QyT QbTc QVT Q8D Qbhk Qbhf QFa QbFk QbOS QT QU Qvo QaF Qah QaE QQ Qba Qac Qai Q6S Qaf QJ QaU QbR Qab Qd3 QcKx QcKy QcUd Qn9 Qcw QaJ QN Qau Qat QG Qae QbZ QkM QaD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiTZ body input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in(body=Yh guestFn_get_storage_original \/body=YDz) ->reached QG.entry_call start Yz sys ->reached Yz sys body c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm c ws bs ->YuW bs tx msg item ->Yaj bs tx ->Yhw c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+32<=w2n bs ->YbN c bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner -> (forall u len,YV item u len ->YU log YP u len) -> (forall r,List.In r inner ->Yau(YV item)r) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->QcP.account_snapshot c t bs tx/\ Ycb c t bs tx msg fence first/\ YbN t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner/\ exists next,YoV t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ YuW bs tx msg next/\forall hp,Yn c hp ->Yo7 hp item next.
Proof.
intros D start Choice Sys At U P Work WS B L Cache Placed Loc Order Key Addr K88 KB Rows Log Sep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Sys)as Ms.
assert(PathCases:Yj t=Yj c \/exists en fin before last rv,reached Yz sys(Yh guestFn_record_pre_state_read)en/\Yj en=Yj c/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yj before=Yj fin/\Ya before(strlit "addr")addr/\ reached Yz sys Ycy before/\evaluate(Ycy,before)=(Some(panSem.Return v),last) /\Yj t=Yj last).
{ destruct Choice as[->| ->].
- exact(Y3O _ sys c t addr v At(YN _ _(proj1 Ms)_ _ At)Addr Run).
- exact(YfyQ _ sys c t addr v At(YN _ _(proj1 Ms)_ _ At)Addr Run). }
destruct PathCases as[E|(mark&marked&before&done_&val&AtMark&Entry&A&Write&Next&_&Path&Read&Exit)].
- split;[exact(Yej c c t bs tx E(Yjc c bs tx))|].
split;[exact(Ya0 c t bs tx msg fence first E)|].
split;[exact(Yc2 c t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L E Rows)|].
exists item;split;[exact(YoN c t ws item kb bs pl rows n bo arr tx log builder msg fence first E(conj Placed Cache))|].
split;[exact Loc|intros hp H q len _ _ _ Clear;exact Clear].
- pose proof(path_mapped _ _ _ _ Ms AtMark)as Mm.
pose proof(Yiy c mark bs addr Entry Key)as Rk.
pose proof(Y6l mark marked bs pl rows n bo arr tx log builder msg fence first ws item kb addr val(YcV c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)Rk Mm A Write)as Ck.
pose proof(YcV marked before ws item kb bs pl rows n bo arr tx log builder msg fence first Next Ck)as Cb.
destruct(Yi2T c mark marked before ws item kb bs pl rows n bo arr tx log builder msg fence first addr val Cache Placed Mm Entry A Write Next Cb)as(lo&hi&Minimum&Bound&Forest).
assert(Time:lower<=clock done_).
{ pose proof(YaP _ _ _ _ Path)as Time;rewrite Read in Time;exact(N.le_trans _ _ _ Cut Time). }
assert(Clock:lower<=clock before)by exact(N.le_trans _ _ _ Time(evaluate_clock _ _ _ _ Read)).
pose proof(Yi2V input ctxt s0 k sys before lower ws lo hi D Sys Path U P Work Clock Minimum Bound Forest)as Ready.
assert(RowsB:YbN before bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner).
{
apply(Yc2 marked before bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Next).
exact(proj2(Ygml mark marked bs pl rows n bo arr tx log builder msg fence first prior kbuf address low inner addr val Mm L Rk(Yc2 c mark bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Entry Rows)A Write)).
}
assert(Place:Ycm before ws bs).
{
apply(Yhg c before ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Placed).
assert(R:Yak mark bs pl rows n bo arr tx log builder msg fence first).
{ destruct(YcV c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(_&_&_&h0&o0&f0&w0&Lay0&_);exists h0,o0,f0,w0;exact Lay0. }
pose proof(Yi2S mark marked bs pl rows n bo arr tx log builder msg fence first addr val Mm R A Write)as Keep.
pose proof Work as(Sponge&_);change(2701132496<=w2n ws)in Sponge.
intros a La Ua;rewrite(f_equal(@memory 64 _)Next:memory before=memory marked),Keep by lia.
now rewrite(f_equal(@memory 64 _)Entry:memory mark=memory c).
}
destruct(YiTY input ctxt s0 k sys before done_ lower ws item kb bs pl rows n bo arr tx log builder msg fence first v prior kbuf address low inner D Sys Path U P Work WS Order K88 KB B L(conj Place Cb)Loc Ready RowsB Log Sep Read Time)as((AfterMark&Resume&Rt) &next&Pc&Gaps&Grow).
split.
{ pose proof Rows as(_& (_&_&_&_&_&RM0&_) &_).
refine(Yej c done_ t bs tx Exit _).
refine(Ych c before done_ bs tx _ AfterMark).
refine(Yej c marked before bs tx Next _).
refine(Ych c mark marked bs tx(Yej c c mark bs tx Entry(Yjc c bs tx))_).
refine(YiRw mark marked bs pl rows n bo arr tx log builder msg fence first addr val(Ycu c mark _ _ _ _ _ _ _ _ _ _ _ _ Entry RM0)_ Mm A Write).
destruct Rk as(h0&row&Hp0&Slot0&R0&Size0& [(Hi&Fit0)|Resident]).
- left;left;split;[exists h0,row;auto|rewrite Size0 in Fit0;auto].
- right;exists h0,row;auto 6. }
split.
{ refine(Yfr c mark t bs tx msg fence first(Ya0 c mark bs tx msg fence first Entry)_).
refine(Yfr mark marked t bs tx msg fence first _(Yfr marked before t bs tx msg fence first(Ya0 marked before bs tx msg fence first Next) (Yfr before done_ t bs tx msg fence first Resume(Ya0 done_ t bs tx msg fence first Exit)))).
destruct(YcV c mark ws item kb bs pl rows n bo arr tx log builder msg fence first Entry Cache)as(_&_&_&h0&o0&f0&w0&Lay0&_).
assert(Tables:Yak mark bs pl rows n bo arr tx log builder msg fence first)by(exists h0,o0,f0,w0;exact Lay0).
intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(Ow:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 mark bs tx msg fence first base X Tables RX)as Joined.
apply(Yen marked bs tx msg fence first Ow X(fun ptr len I=>or_intror I)).
exact(proj1(Ygmk mark marked bs tx msg fence first addr val Ow Mm Rk A Write Joined ltac:(left;left;left;left;split;reflexivity)ltac:(left;left;right;split;reflexivity)ltac:(left;right;split;reflexivity))). }
split;[exact(Yc2 done_ t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Exit Rt)|].
exists next;split;[exact(YoN done_ t ws next kb bs pl rows n bo arr tx log builder msg fence first Exit Pc)|].
split;[exact Gaps|].
intros hp H.
destruct(proj1 Cache)as(h0&Hp&_&Limit&_).
unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Init:Yn mark hp)by(change(Yn(Yj mark)hp);rewrite Entry;exact H).
destruct(Yie(Yh guestFn_record_pre_state_read)mark marked(w2n hp)val(proj1 Mm)eq_refl eq_refl eq_refl(ex_intro _ hp(conj Init(conj(N.le_refl _)Limit)))Write)as(top&Ptr&BoundTop).
assert(Top:Yn before top)by(change(Yn(Yj before)top);rewrite Next;exact Ptr).
intros u len Lo Sz Fit;exact(Grow top Top u len Lo Sz ltac:(lia)).
Qed.
End QcUe.
Module QcUf.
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
Import Qju Qhe QVT Q8D QFa QbFk QqS QU Qvo QaF Qah QaE QQ Qba Qac Qai QJ QbR Qd3 Qn9 QcUX QcUe QY QN Qau Qat SiteTracker QG Qaz Qbz Qae.
Import QbZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiTa input ctxt s0 k lower sys c t bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let body:=Ygf in reached QG.entry_call start Yz sys ->reached Yz sys body c ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n ws<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YbV c ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm c ws bs ->YuW bs tx msg item ->Yaj bs tx ->Yhw c bs addr ->Ya c(strlit "addr")addr ->88<=w2n kb ->w2n kb+128<=w2n bs ->w2n(YE bs)+64<=w2n log ->YgC c tx ->FLOOKUP(globals c)sk_key=Some(ValWord(YE bs)) ->YbN c bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner -> (forall u len,YV item u len ->YU log YP u len) -> (forall r,List.In r inner ->Yau(YV item)r) ->evaluate(body,c)=(Some(panSem.Return v),t) ->lower<=clock(snd(evaluate(Yz,sys))) ->QcP.account_snapshot c t bs tx/\ Ycb c t bs tx msg fence first/\ YbN t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner/\ exists next,YoV t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ YuW bs tx msg next/\forall hp,Yn c hp ->Yo7 hp item next.
Proof.
intros D start body Sys At U P Work WS B L Cache Placed Loc Order Key Addr K88 KB Gap Links Sk Rows Log Sep Run Cut.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Sys)At)as Mc.
assert(W88:88<=w2n ws)by(pose proof Work as(Sponge&_);change(2701132496<=w2n ws)in Sponge;lia).
destruct(storage_read_prefix c t bs pl rows n bo arr tx log builder msg fence first addr v ws item kb prior kbuf address low inner K88 KB Gap L Rows W88 Placed Mc Addr Sk Order Links Cache Key Run)as(mid&last&Lex&End&Exit&Arg&Readable&Prefix&Place&R&FromKey&Early&Grow).
destruct(YiTZ YDz input ctxt s0 k lower sys mid last bs pl rows n bo arr tx log builder msg fence first kb addr ws item v prior kbuf address low inner D(or_intror eq_refl)Sys(reached_trans _ _ _ _ _ _ At(Y8 _ _ _ _ Lex))U P Work WS B L Prefix Place Loc Order Readable Arg K88 ltac:(lia)R Log Sep End Cut)as(FromRead&Late&Last&post&Pc&Gaps&Step).
split;[exact(Yej c last t bs tx Exit(Ych c mid last bs tx FromKey FromRead))|].
split;[exact(Yfr c mid t bs tx msg fence first Early(Yfr mid last t bs tx msg fence first Late(Ya0 last t bs tx msg fence first Exit)))|].
split;[exact(Yc2 last t bs pl rows n bo arr tx prior log kbuf address builder msg fence first low inner B L Exit Last)|].
exists post;split;[exact(YoN last t ws post kb bs pl rows n bo arr tx log builder msg fence first Exit Pc)|].
split;[exact Gaps|].
intros hp H b len Low Sz Bound;destruct(Grow hp H)as(top&Ptr&Le).
exact(Step top Ptr b len Low Sz ltac:(lia)).
Qed.
End QcUf.
Module QcUg.
Import QaT QcP.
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
Import QI5 QVT Q8D QbO8 QbIr QbOJ QFa Qh0 QZ QT QaF Qap QaE QaV QdG Qj7 QdJ QQ Qba Qai QJ QbR Qd3 QcUV QcUT QcUf QY QN Qau Qat SiteTracker QG Qaz Qbz.
Import QbaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YiTb input ctxt s0 k lower sys h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o ws cache prior kbuf address lo items addr base cm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_op_sload)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya1 start ws ->w2n ws<=w2n bs ->lower<=clock(snd(evaluate(Yz,sys))) ->Yst ev cm kb ->Yl h ev 112=Word cm ->Yl h cm 32=Word addr -> (forall u len,YV cache u len ->YU log YP u len) -> (forall r,List.In r items ->Yau(YV cache)r) ->let P:=fun x=>YiTG x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items addr base in let Post:=fun x=>YiTJ x bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items base in w2n kb+32<=w2n ws ->88<=w2n ws ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YuW bs tx msg cache ->P h ->mapped h ->Ydk h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n bs -> (forall p u,reached(Yh guestFn_op_sload)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))) ->Yaj bs tx ->YQT h rec bs pl rows n bo arr tx log builder msg fence first ev ->qbb h ev rec h ->evaluate(Yh guestFn_op_sload,h)=(o,t) ->Yah o ->Post t/\QcP.account_snapshot h t bs tx.
Proof.
intros D start Sys At U Pair Work WS Cut Safe Ptr Cell Sep Inner P Post Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames Q Run Good.
refine(YiTK h t bs pl rows n bo arr tx log builder msg fence first ev rec kb a b o ws cache prior kbuf address lo items addr base Floor Low Before Buffer After Loc Init M Links Ev Fr Gap Kb Lo Hi All Order Frames _ Q Run Good).
intros x z site args body ls rt v Lex Here En Body _(Rows&Pl&Marks&Read&hp&H&Bound).
pose proof(proj2(Yfx0 h x(fun _=>True)site args(proj1 M)Logic.I ltac:(unfold YlE;intros;exact Logic.I)Lex Here))as ->.
pose proof(proj1 Links)as(top&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n top<=scratchStart)in Lim;lia).
pose proof(YgU1 h x ev cm addr kb M Fr Ev Kb Fit Safe Ptr Cell Lex)as Target.
destruct(YfxN x addr args body ls rt(Ydb _ _ _ _(proj1 M)Lex)Target Here En)as(-> &Arg).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeF _ _ _ _ _ _ _ _ _(Y8 _ _ _ _ Lex)Here En)as Hit.
destruct(YoN x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Pl)as(Place&Prefix).
destruct(YiTa input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first kb addr ws cache v prior kbuf address lo items D Sys(reached_trans _ _ _ _ _ _ At Hit)U Pair Work WS Before After Prefix Place Loc Order(Yiy x c bs addr eq_refl Read)Arg Lo Hi Buffer(proj2(YgX x c tx msg eq_refl)Marks) (All _ _(Y8 _ _ _ _ Lex)) (Yc2 x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rows)Sep Inner Body Cut)as(Snap&_&Rz&next&Pc&Gaps&Step).
split;[|exact(Ych x c z bs tx(Yej x x c bs tx eq_refl(Yjc x bs tx))Snap)].
split;[exact Rz|exists next;split;[exact Pc|split;[exact Gaps|]]].
intros p len Min Size End;exact(Step hp H p len Min Size ltac:(lia)).
Qed.
End QcUg.
Module QcUh.
Import QaT QcP.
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
Import QI5 QVT Q8D Qdl QFa QqS QZ QT Qag QhH Qsm QcKB QZl QeY QdM Qvo QaF Qap QbD Qah Qa6 Qzs Qyf QaE Qj7 Qs4 QcJy QdJ QQ Qac Qai Qdf QJ QbR Qab Qaj Qd3 QcUV QcUW QcUg QcLN QTe Qn9 QY QN Qau Qat QG Qaz Qbz Qae Qcp.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Local Example load_keeps_bs:keeps_key(strlit "bs")YdE Yz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YiTc input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first tail l a b ws cache kb prior kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->Yad s ev ->Yj1 s bs pl rows n bo arr tx log builder msg fence first ->Yav s ->YcA bs tx msg fence first s ev ->FLOOKUP(globals s)(strlit "evm_key_buf")=Some(ValWord kb) ->Ya1 start ws ->w2n ws<=w2n bs ->w2n kb+128<=w2n ws ->w2n bs+80<=w2n log ->w2n(YE bs)+64<=w2n log ->w2n log+YP<=w2n tx ->YoV s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->YbN s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items ->YuW bs tx msg cache -> (forall u len,YV cache u len ->YU log YP u len) -> (forall r,List.In r items ->Yau(YV cache)r) ->QcP.account_snapshot s t bs tx/\YbN t bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items/\ exists next,YoV t ws next kb bs pl rows n bo arr tx log builder msg fence first/\ YuW bs tx msg next/\forall base,Yn s base ->Yo7 base cache next.
Proof.
intros D start Site Fetch Run X Fr Gap L U P Time Buf Owner Links Target Kb Work WS Floor Before Buffer After Pl Rows Loc Sep Inner.
destruct(Yi3R input ctxt s0 k s ev rec bs pl rows n bo arr tx log builder msg fence first a b D Site L Owner)as(Head&_).
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 L)as(hp&old&fresh&warm&Hp&_&Lim&Fit&Thp&Fm&Size&First&Bs&Ts&_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb0&Lo&Al&B&Key&Space).
unfold QZl.YeE in Key;rewrite Kb in Key;injection Key as<-.
rename Kb into Key.
rewrite Bs in B;injection B as<-.
pose proof(YfT input ctxt s0 k s bs tx D Site Bs Ts Fit ltac:(lia))as Order.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YhzZ input ctxt s0 k s t ev rec lower D U P Site Run Time St Fr Head)as Cache.
pose proof(YhzY input ctxt s0 k s t ev rec lower D U P Site Run Time St Cache)as Frames.
assert(Sk:forall p u,reached Yz s p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs))).
{ intros p u R.
destruct(Ykt input ctxt s0 k s p u D Site R)as(block&B&K).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)load_keeps_bs R))in B.
rewrite Bs in B;injection B as<-;exact K. }
assert(LoK:88<=w2n kb)by(change sourceBase with 2701131776 in Lo;lia).
pose proof(Yu6 s bs pl rows n bo arr tx log builder msg fence first(proj1 L)Links ltac:(lia))as Ix.
destruct(YES s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia)Ix Target)as(cm&addr&Ptr&Cell&Safe&Read).
destruct(Links bs tx Bs Ts)as(_&Marks&_).
assert(Re:YgC s tx)by(split;apply Marks;cbn;tauto).
assert(Result:YiTJ t bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items hp/\QcP.account_snapshot s t bs tx).
2:{ destruct Result as((R&next&Pc&Gaps&Step) &Snap).
split;[exact Snap|].
split;[exact R|exists next;split;[exact Pc|split;[exact Gaps|]]].
intros base H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-;exact Step. }
refine(YiTL s t ev rec bs pl rows n bo arr tx log builder msg fence first ws cache kb prior kbuf address lo items hp Fetch Ms Fr Gap(YcS s ev rec St)Before After(proj2 Pl)_ Run).
intros g y r Hit E Act Flow.
pose proof(path_mapped _ _ _ _ Ms Hit)as Mg.
pose proof(Ynt s g _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E) (f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)L)as Rg.
assert(Q:qbb g ev rec g).
{ destruct(Yho s s g ev rec E(conj(conj St(fun _ _=>eq_refl))Buf))as((Sg&_) &Bg).
exact(conj(conj Sg(fun _ _=>eq_refl))Bg). }
assert(Kg:FLOOKUP(globals g)(strlit "evm_key_buf")=Some(ValWord kb))by(rewrite(f_equal(@globals _ _)E:globals g=globals s);exact Key).
assert(Sg:forall p u,reached(Yh guestFn_op_sload)g p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(intros p u At;exact(Sk p u(reached_trans _ _ _ _ _ _ Hit At))).
pose proof(Frames g Hit E _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rg)as Fg.
split.
- refine(YiTb input ctxt s0 k lower s g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r ws cache prior kbuf address lo items addr hp cm D Site Hit U P Work WS _ Safe _ _ Sep Inner ltac:(lia)ltac:(lia)Before Buffer After Loc _ Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order Fg Q Act Flow).
+rewrite Run;exact Time.
+change(Yl(Yj g)ev 112=Word cm);rewrite E;exact Ptr.
+change(Yl(Yj g)cm 32=Word addr);rewrite E;exact Cell.
+refine(conj(Yc2 s g bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After E Rows) (conj(YoN s g ws cache kb bs pl rows n bo arr tx log builder msg fence first E Pl) (conj(proj2(YgX s g tx msg E)Re)(conj(Yiy s g bs addr E Read)_)))).
exists hp;split;[change(Yn(Yj g)hp);now rewrite E|lia].
- refine(proj1(proj1(proj1(proj1(Yhyq(fun _=>True)g y bs pl rows n bo arr tx log builder msg fence first ev rec kb a b r Mg Rg(proj1(proj1(proj1(proj1 Q))))Fr Gap Kg LoK Space Sg Order Fg(fun _ _ _ _=>Logic.I)_(fun _ _ _ _ _ _=>Logic.I)Logic.I Q Act Flow))))).
intros site f args Stack Here x body ls rt o z At(Bank&_)En Body Good.
exact(conj(YX5 _ g g ev rec site f args Mg Fr Gap Stack Here x body ls rt o z At Bank En Body Good)Logic.I).
Qed.
End QcUh.
Module QcUi.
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
Import QgA Qlu Qdl Qas QhH QdM Qan QaF QbJ QaG QbD Qah QaE QQ Qbu Qai QJ Qab Qd3 QcUP QiV QcUh QjV QfJ Qim Qi4 Qtw Qey QaR QN QG Qcp Qmj Qk4 QIa QbZ Q8r.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiTd input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->Yj s=Yj x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yjv head msg owns ->Y7 x bs tx msg fence first owns ->YaC x ev rec tail ->Yo4 bs tx msg fence first x ->Yp2 head bs msg x ->Ym3 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yad s ev ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->YtB x msg ->Ytn x bs tx msg fence first ->Yav s ->lower<=clock t ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->Yfz s t bs tx msg fence first ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yf9 bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcF t p b len ->YcF s p b len) ->Yf9 bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yq8 s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets(e&rr&aa&ak&_&_&_&L)Buf Journal Stack(regions&Owned&All)Links Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(Order&ws&item&WS&Work&Floor&_&Place&Cache&_).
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
refine(YiTC s t bs pl rows n bo arr tx log buf msg fence first _ ws item kb Old _ After(conj Place Cache)Reserved0 _ Back _).
- change(2701132496<=w2n bs)in Sponge;lia.
- exists regions;split;[exact(Ya0 x s bs tx msg fence first Eq regions Owned)|].
intros p r I b len Item.
change(YcF(Yj s)p b len)in Item;rewrite Eq in Item.
exact(conj(All ev rec tail Chain p r I b len Item)(Stack ev rec tail Chain p r I b len Item)).
- intros address lo items Prev Loc Sep Inner.
exact(proj2(YiTc input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first tail l aa ak ws item kb first(n2w 0)address lo items D Site Fetch Run X Fr Gap(proj2 L)U P Time Buf(proj1 Old)Links T Key Work WS Floor Before GapKey After(conj Place Cache)Prev Loc Sep Inner)).
Qed.
End QcUi.
Module QcUj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qhr QcD QbTG QbTH Qag QdM Qco QaF QbBR QbD QQ Qbu Qbc Qac QJ Qab QN Qau QG Qae Qar.
Import QyT Qhe QI8 Qd3 QfJ Qju Qmj.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Local Opaque dispatcher.
Import ListNotations.
Theorem YiTe {F}(start s t:state 64 F)root stack ev rec tail l op bs pl rows n bo arr tx log builder msg fence first ws item kb:mapped start ->reached QG.entry_call start Yz s ->160<=op<=164 ->eval s Yar=Some(ValWord(n2w op)) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yad s ev ->YZ s ->YeD s ->Ykl s bs tx msg fence first ev ->Y3R msg s((ev,rec)::tail) ->w2n ws+40<=w2n bs ->YuW bs tx msg item ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm s ws bs ->evaluate(Yz,s)=(None,t) ->Ycm t ws bs/\Yay t ws item.
Proof.
intros M Site Range Fetch N X Buf Arena Ready Res Clear Room Loc Cache Place Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof X as(((E&_) &_) & (Act&_) &_&L88).
destruct(Ywc s ev Buf Arena(Ready ev E))as(H32&H64&Gas&Align&_).
pose proof Cache as(Live&_&_&hp&old&fresh&warm&Layout&_).
assert(Storage:YHI s ev l hp(fun a=>w2n a+8<=w2n bs \/exists base len,YoH ws item base len/\YD base len a)).
{ destruct(YgDY s ev rec l bs pl rows n bo arr tx log builder msg fence first hp old fresh warm Act L88 Res Layout)as(data&count&cap&H&Hi&Vec&Pos&Fit&Low&Top&Gap&_).
pose proof Layout as(_&_&_&F1&F2&F3&F4&F5&_).
exists data,count,cap;split;[exact H|split;[exact Hi|split;[exact Vec|]]].
refine(conj Pos(conj Fit(conj Low(conj Top(conj Gap _))))).
assert(Below:forall base len,YoH ws item base len ->w2n base+len<=w2n hp).
{ pose proof Live as(h&Hh&_&_&Ws&C).
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-.
intros b k I;exact(proj2(proj2(Yl7 s hp ws item Ws C b k I))). }
intros a A.
assert(FitA:w2n a+8<=w2n hp).
{ destruct A as[| (b&k&I&W)];[lia|specialize(Below b k I);unfold YD in W;lia]. }
split;[exact FitA|].
destruct(N.lt_ge_cases(w2n data)scratchStart)as[D|D];[|lia].
assert(Small:cap<dimword 64)by(pose proof(w2n_lt l);lia).
destruct(Res l data cap L88(proj1 Vec)(proj2(proj2 Vec))Small D)as(Above&_).
destruct A as[|(b&k&I&W)];[lia|].
unfold YD in W;destruct I as[(-> & ->)|Seg];[lia|].
destruct(proj2(proj2(Loc b k Seg)))as[High|End];[|lia].
assert(Alloc:YcF s ev data(8*cap)).
{ right;exists l,cap;exact(conj L88(conj(proj1 Vec)(conj(proj2(proj2 Vec))(conj Small(conj D eq_refl))))). }
specialize(Clear ws item Live ev rec(or_introl eq_refl)data(8*cap)Alloc b k Seg High).
unfold YU in Clear;lia. }
destruct(YgDR start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Ms N X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as(_&Bs&Ts&Keep&_&stop&Ptr&Al&Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&B&_).
split.
- refine(Yhg s t ws bs item kb pl rows n bo arr tx log builder msg fence first Cache Place _).
intros x _ Bound;apply Keep;now left.
- destruct Live as(h&H&_&_&Low&C).
pose proof(proj1 Layout)as H0;unfold Yn in H,H0;rewrite H0 in H;injection H as<-.
exists stop;split;[exact Ptr|split;[exact Al|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(Yjd s t hp stop ws item C(proj1 Bounds)_ D B _).
+exact(Yao _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Call).
+intros base len a R W;apply Keep;right;exists base,len;auto.
Qed.
End QcUj.
Module QcUk.
Import Qm4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdN BBCopy QbTG Qp2 Qbdk QbZ QI8 QZ Qgp QdM Qco QaF QbJ QbD QQ Qbu Qac Qhb QJ Qab Qaj QcKu Q5b Qk4 Qey Qmi QN QG Qae Qar.
Import Qe5 Qas QhH QaE Qd3 QfJ QcTb Qux QcUj QcS6 QbTI Qb56 QmW QaH Qau Qlu QbTF.
Import extra.
Import ListNotations.
Import QcE QfI Q8r.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiTf input ctxt s0 k(en u:S)root stack ev rec tail l op bs pl rows n bo arr tx log buf msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz en ->160<=op<=164 ->eval en Yar=Some(ValWord(n2w op)) ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->YaC en ev rec tail ->Ycx en bs tx msg fence first((ev,rec)::tail) ->Yad en ev ->YZ en ->YeD en ->Ykl en bs tx msg fence first ev ->Yu7 en ->w2n log+YP<=w2n tx ->evaluate(Yz,en)=(None,u) ->Yeu en u ev rec ->Yfz en u bs tx msg fence first ->Yf9 bs pl rows n bo arr tx log buf msg fence first en((ev,rec)::tail) ->Yf9 bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\Yq8 en u.
Proof.
intros D start M Site Range Fetch N X Chain C Buf Arena Ready Res Order After Call Obs Move Old.
pose proof(path_mapped _ _ _ _ M Site)as Men.
destruct(Yhm input ctxt s0 k en D Site)as(block&kb&Low&Al&B&Key&Hb).
destruct(Yje input ctxt s0 k en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as(_&ws&item&W&_&_&Loc&Place&Cache&Sep).
pose proof Cache as(Live&_&_&hp&old&fresh&warm&Lay&_).
pose proof Lay as(Ptr&_&Hi&_).
destruct(Yi27 en ev rec tail l Order Chain X)as(Tail&Big).
change(w2n hp<=scratchStart)in Hi.
pose proof X as(_&Pen&_&L).
destruct(Ywc en ev Buf Arena(Ready ev(proj1(proj1(proj1 X)))))as(H32&H64&Gas&Align&_).
assert(Origin:Ygc5 en u ev rec tail l hp).
{ refine(Ygc7 start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Ptr Hi _ M Site Range Fetch Men N X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
intros x more Eq Rtx Px.
assert(Top:Yn x hp)by(change(Yn(Yj x)hp);rewrite Eq;exact Ptr).
assert(Lx:Yl x ev 88=panSem.Word l)by(change(Yl(Yj x)ev 88=panSem.Word l);rewrite Eq;exact L).
assert(Tx:YXn x ev tail)by(change(YXn(Yj x)ev tail);rewrite Eq;exact Tail).
exact(YgDb x ev rec tail l bs tx msg fence first hp more Px Lx(Yta en x bs tx msg fence first ev Eq Res)Tx Rtx Top Hi). }
assert(Room:w2n ws+40<=w2n bs).
{ specialize(Sep ws 40(or_introl(conj eq_refl eq_refl)));unfold YU in Sep;lia. }
destruct(YiTe start en u root stack ev rec tail l op bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb M Site Range Fetch N X Buf Arena Ready Res(proj1(proj2(proj2 Old))C)Room Loc Cache Place Call)as(Pl&Li).
split.
2:{ refine(YiQs en u ws item item Live Li _).
intros base T b len _ _ _ Clear;exact Clear. }
refine(proj1(YiQp en u bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _)).
- intros w q Curr _ _.
destruct(live_cache_unique en ws item w q Live Curr)as(-> & ->).
exact(conj Li Pl).
- intros address lo items Rows Clear.
pose proof Rows as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
pose proof(YgDd en ev rec l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm items(proj1 Pen)L Res Lay After Ext(Clear C ev rec(or_introl eq_refl)))as Storage.
pose proof(YVB en u _ Men Fetch(YgDM op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(YgDe en u ev rec bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp old fresh warm items Rows Lay After Dom Byte J _).
exact(YgDR start en u root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Men N X Buf Arena(Ybx _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
- intros _ p r I b len Item.
pose proof Origin as(St&_&stop&Top&_).
pose proof(YiM4 en u ev rec tail l hp stop root stack _ Chain N X Obs Top Origin Big(YiNh en ev rec tail Chain))as More.
destruct(More ev rec tail(YiNi en u ev rec tail root stack Chain N(proj1(proj1 St))Obs)p r I b len Item)as[Prev|(Fresh&_)].
+left;exact(conj C Prev).
+right;intros base A;unfold Yn in A,Ptr;rewrite Ptr in A;injection A as<-;exact Fresh.
Qed.
Theorem YiTg input ctxt s0 k(x a u y:S)bs pl rows n bo arr tx log buf msg fence first(op:word 8):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start Yz a ->List.In(w2n op)Yoi ->eval a Yar=Some(ValWord(w2w op)) ->Yj a=Yj x ->Yj y=Yj u ->clock y<=clock x ->Yb4 start x ->YsA start bs pl rows n bo arr tx log buf msg fence first x ->YZ x ->YeD a ->w2n log+YP<=w2n tx ->evaluate(Yz,a)=(None,u) ->Yfz a u bs tx msg fence first ->Yim bs pl rows n bo arr tx log buf msg fence first y/\Yq8 x y.
Proof.
intros D start M Site Hit Fetch Begin End Time(ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_&Buf&_) (Full&Floor&Own&Order&Store)Arena Ready After Call Move.
pose proof(proj1 Exec)as(E&Cur&_).
assert(Chain:YaC x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Chain)as((l&X) &_).
pose proof(YfR x a root stack ev rec tail l Nest(f_equal(@Yx _)Begin)(f_equal(@memaddrs 64 _)Begin)X)as Xa.
assert(C:YaC a ev rec tail).
{ destruct Chain as(E1&R1&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E1,R1.
exact(conj E1(conj R1(Yhj x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Range:160<=w2n op<=164).
{ generalize Hit;generalize(w2n op);clear;intros v H;cbn in H;lia. }
destruct(Ygt start x bs tx msg fence first Full Floor Own)as(Res&Logs).
assert(R:Ycx a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&Rt&All).
exists owns;split;[exact(Ya0 x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(YeY(Yj x)p b len);rewrite<-Begin;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yj a)ev);rewrite Begin;exact Buf).
assert(Aa:YZ a)by(change(YZ(Yj a));rewrite Begin;exact Arena).
pose proof(YEJ x a Begin Order)as Oa.
destruct(Yi27 a ev rec tail l Oa C Xa)as(Tail&Big).
destruct(YiM6 start a u root stack ev rec tail l(w2n op)bs tx msg fence first M Site Range Fetch(path_mapped _ _ _ _ M Site)Nest Xa C R Ba Aa Ready(Yta x a bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))Tail Big(YzZ x a msg Begin Floor)(YDa x a bs tx msg fence first Begin Own)Oa Call)as(Xu&Obs&NewFloor&NewOwner&Ou).
enough(Post:Yf9 bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\Yq8 a u).
{ exact(conj(YiNk start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first Begin End Time Nest Spill Launch Xu Obs(proj1 Post))(YiQt x a u y Begin End(proj2 Post))). }
exact(YiTf input ctxt s0 k a u root stack ev rec tail l(w2n op)bs pl rows n bo arr tx log buf msg fence first D M Site Range Fetch Nest Xa C R Ba Aa Ready(Yta x a bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))Oa After Call Obs Move(Yf0 bs pl rows n bo arr tx log buf msg fence first x a _ Begin(Store ev rec tail Chain))).
Qed.
End QcUk.
Module QcUl.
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
Import Qjr Qbt QaB Qju Q26 QbWG Qhe QEb Qdl Q9M QFa QT QU Qbjg Qaw Qan Qvo QaF Qah QaE Qf8 QQ QbF Qda Qac Qai QbC QJ QbR Qab QcUG Qfv Qic Qnu QY QN Qu2 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation final_account:= (panLang.Return(Var Local(strlit "a"))).
Local Abbreviation empty_test:= (If YrW Yg7 panLang.Skip).
Local Lemma YiTh input ctxt s0 k lower s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout key ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=fun x=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout in mapped start ->reached QG.entry_call start(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->G s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n bs ->Yfp s tx 8 20 key ->Yfp s bs 72 20 key ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->G t.
Proof.
intros D start G Map Root U P Tables B After Sponge Phase Block Addr Run Time.
pose proof(path_mapped _ _ _ _ Map Root)as Ms.
assert(Same:forall a b,Yj b=Yj a ->G a ->G b).
{ intros a b E;exact(Yc2 a b bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout B After E). }
assert(Optional:forall en last v,reached(Yh guestFn_get_account)s(Yh guestFn_get_account_optional)en ->Yj en=Yj s -> (forall m,Ya s(strlit "addr")m ->Ya en(strlit "addr")m) ->G en ->evaluate(Yh guestFn_get_account_optional,en)=(Some(panSem.Return v),last) ->G last).
{ intros en last v At E Ad GE Get.
pose proof(YoZ s en tx 8 20 key E Phase)as Tx.
pose proof(YoZ s en bs 72 20 key E Block)as Bs.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Run Get)as Cut.
exact(YgZL input ctxt s0 k en last v lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout D(QY.reached_trans _ _ _ _ _ _ Root At)U P Get ltac:(lia)Sponge B After key Tx Bs(Ad _ Addr)GE). }
pose proof(reached_root(Yh guestFn_get_account)s)as Visit.
rewrite YxI in Visit,Run.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Visit Run)as(vs&body&ls&rt&value&mid&last&Args&Lookup&Read&Get&Post&Tail&Frame&_).
pose proof Lookup as Look0;rewrite(proj1 Ms)in Look0.
destruct(Yed _ _ _ _ _ _ _ _ optional_decl_k Look0)as(m0& -> &Lm& ->).
assert(Tm:G mid).
{ apply(Optional _ mid value Read eq_refl);[|exact(Same s(set_locals ls(dec_clock s))eq_refl Tables)|exact Get].
intros m Hm;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Hm;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Hm.
rewrite Hm in Args;injection Args as Em;subst m0;unfold Ya;cbn[set_locals locals];exact Lm. }
set(b:=set_var(strlit "a")value(set_locals(locals s)mid))in*.
assert(Tb:G b)by exact(Same mid b eq_refl Tm).
destruct(YaG empty_test final_account b last ret eq_refl Tail)as(u&Test&End).
apply(Same u t(eq_trans Frame(Ykz _ _ _ _ End))).
destruct(YrC _ _ _ _ Test)as[(bit&Cond&Nonzero&Empty)| ->];[|exact Tb].
assert(At:reached(Yh guestFn_get_account)s Yg7 b).
{ refine(reached_child _ _ empty_test b _ _(reached_child _ _ _ _ _ _ Post(seq_left_run _ _ _))_).
pose proof(branch_run YrW Yg7 panLang.Skip b bit Cond)as Edge.
destruct(bool_decide(bit=n2w 0))eqn:Zero;[apply bool_decide_spec in Zero;contradiction|exact Edge]. }
pose proof Tb as(_& (_&_&_&_&_& (hp&os&fs&ws&H&A&Hi&BT&TF&FM&MF&FH&_) &_) &_).
pose proof(QY.reached_trans _ _ _ _ _ _ Root At)as Site.
destruct(Ygqb start b u hp Map(Yaa _ _ _ D)Site H A Hi ltac:(lia)Empty)as(next&Alloc&Keys).
exact(YxN b u hp next bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo layout Tb Alloc(fun k I=>YgZi b u(path_mapped _ _ _ _ Map Site)Empty k ltac:(destruct I as[<-|[<-|[<-|[]]]];discriminate))B After).
Qed.
Theorem YiTi input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start Yz sys ->reached Yz sys(Yh guestFn_get_account)s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Ya1 start ws ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->forall key,Ycp bs tx msg fence first s key ->Ya s(strlit "addr")key ->let R:=fun x=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in R s ->YbV s ws item kb bs pl rows n bo arr tx log builder msg fence first ->Ycm s ws bs ->R t/\Ycm t ws bs/\YbV t ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys At U P Run Time Work Sponge Before After Ix key Key Addr R Rows Prefix Placed.
pose proof(QY.reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(YiSy input ctxt initial k sys s t ret lower ws item kb bs pl rows n bo arr tx log builder msg fence first D Sys At U P Run Time Work Sponge key)as Cache.
destruct(YwL bs tx msg fence first s key Key(proj2(proj2 Ix)))as[Sep|Resident].
- assert(Mode:Yet s bs tx key).
{ destruct Sep as[Lo|Hi];[exact(Yp0 s bs pl rows n bo arr tx log builder msg fence first key Ix Lo)|now left]. }
pose proof(Ygo s bs tx key(proj2(proj2 Ix))Mode)as Pair.
split;[|exact(Cache(or_introl Pair)Addr Prefix Placed)].
exact(YgKd input ctxt initial k s t ret lower bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items D Root U P Run Time Sponge Before After key(proj1 Pair)(proj2 Pair)Addr Rows).
- split;[|exact(Cache(or_intror Resident)Addr Prefix Placed)].
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst initial D)(Qah.YQ guestAst _ initial D)).
exact(YiTh input ctxt initial k lower s t bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items key ret D M Root U P Rows Before After Sponge(proj1 Resident)(proj2 Resident)Addr Run Time).
Qed.
End QcUl.
Module QcUm.
Import Qct QPD QcUF QJE QcP QaD.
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
Import QD4 QYN Qju Qhe QyT Qdl QbNd Q2r QbWD QFa QT QC0 QeY Qb1 QwK Qan Qvo QaF Qap QP6 QFc Qah QaE Qf8 QaV QrE QQ QbF Qbc Qac Qw7 QQH QWL Qai QJ QbR Qab Qaj QcUl QY QN Qkc QYd QG QMy Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiTj input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd5 a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->let R:=fun x=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in let C:=fun x=>YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first in R a ->Ycm a ws bs ->C a ->(R u/\Ycm u ws bs/\C u) /\ QcP.account_snapshot a u bs tx.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work R C Rows Placed Cache.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
pose proof(YcS a ev rec St)as Floor.
set(Inv:=fun x=>R x/\Ycm x ws bs/\C x/\YaE x ev rec/\QcP.account_snapshot a x bs tx).
assert(Same:forall x y,Yj y=Yj x ->Inv x ->Inv y).
{ intros x y F(Ry&Place&Cc&Stack&Snap).
split;[exact(Yc2 x y bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Before After F Ry)|].
split;[exact(Ypg x y ws bs F Place)|].
split;[exact(YcV x y ws item kb bs pl rows n bo arr tx log builder msg fence first F Cc)|].
split;[|exact(Yej a x y bs tx F Snap)].
exact(YeG x y ev rec(f_equal(@Yx _)F)Stack). }
assert(BodyStep:forall h t r,reached Yz a(Yh guestFn_op_selfbalance)h ->Yj h=Yj a ->evaluate(Yh guestFn_op_selfbalance,h)=(r,t) ->Yah r ->Inv t).
2:{ assert(Return:R u/\dispatch_snapshot a bs pl rows n bo arr tx log builder msg fence first u/\ Ya9 u ev rec).
{ refine(Yfvr _(YiSs a bs pl rows n bo arr tx log builder msg fence first)Yz a a u ev rec 71 bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items(or_introl eq_refl) (reached_root _ _)Fetch M Fr Gap Floor Before After _ Run).
intros h y r Hit E Body Good.
destruct(BodyStep h y r Hit E Body Good)as(H&_&_&X&Snap).
pose proof H as(_& (_&_&_&_&_&RM&_) &_).
exact(conj H(conj(conj RM Snap)(proj1 X))). }
split;[split;[exact(proj1 Return)|]|exact(proj2(proj1(proj2 Return)))].
refine(YgKX Yz a a u 71 ev rec ws item kb bs pl rows n bo arr tx log builder msg fence first(or_introl eq_refl) (reached_root _ _)Fetch M Fr Floor Gap _ Run).
intros h y r Hit E Body Good.
destruct(BodyStep h y r Hit E Body Good)as(_&L&H&X&_);exact(conj(proj1 X)(conj L H)). }
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Same a h E(conj Rows(conj Placed(conj Cache(conj St(Yjc a bs tx))))))as I.
destruct(Yfh bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(Ygm3 Yz a h t ev cm target r Inv At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1(proj2(proj2(proj2 Q))))))Same _ _ I Body Good).
- intros stmt x y o fuel Check Mx(Ry&Place&Cc&Stack&Snap)Call Flow.
pose proof(proj1 Stack)as Sx.
split;[exact(Yfex stmt x y ev rec fuel o bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items Check Mx Fr Sx Call Flow Before After Ry)|].
split.
{ apply(Yhg x y ws bs item kb pl rows n bo arr tx log builder msg fence first Cc Place).
destruct(Yt0 stmt x y ev rec fuel o Check Mx Fr Sx Call Flow)as(_&_&Keep).
pose proof Cc as(_&_&_&hp&old&fresh&warm& (_&_&Max&BT&TF&FM&MF&FH&_) &_).
intros q _ Bound;apply Keep;change(w2n Yy)with scratchStart in Max;lia. }
split;[exact(Yfvn ws item kb bs pl rows n bo arr tx log builder msg fence first stmt x y ev rec fuel o Check Mx Fr Sx Call Flow Cc)|].
split.
2:{ destruct(Yt0 stmt x y ev rec fuel o Check Mx Fr Sx Call Flow)as(_&_&Keep).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
pose proof Ry as(_& (_&_&_&_&_&RM&_) &_).
refine(Ych a x y bs tx Snap(Y5z x y bs pl rows n bo arr tx log builder msg fence first(YS bs pl rows n bo arr tx log builder fence first)RM(fun _ _ W=>W)Dom Byte _)).
intros addr _ End _ _;exact(Keep addr End). }
exact(Y3a stmt x y ev rec fuel o Check Mx Fr Sx(proj1(proj2 Stack))(proj2(proj2 Stack))Call Flow).
- intros en z v Site(mid&Fee&Eq)Arg(Ry&Place&Cc&Q&Snap)Get.
pose proof(Y62 h mid en ev Mh(proj1(proj1(proj1(proj2(proj2(proj2 I))))))Fr Fee Eq)as Outer.
pose proof(Y0p a h en ev(YNf a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1 Q))as Ae.
destruct(All)as(Dom&B&Keys&Words).
pose proof(YFQ ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as EnIx.
pose proof EnIx as(_&Live&_&Reads).
pose proof(proj2(YCl h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(Yfg a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(YwL bs tx msg fence first en target(Ymd bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YH4 true en tx target).
{ destruct Query as[[L|H]|[resident _]].
- left;right;exact(Yi4S en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact resident. }
destruct(Yft en ev rec Q)as(sp&Sp&Bound&Cap).
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)by(intros x X;exact(YKL input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yua en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(Yua en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(Yua en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yua en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YK9 en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YKu en z ev rec Fr Gap Gk High Q)as Stack.
destruct(YiTi input ctxt s0 k a en z v lower ws item kb bs pl rows n bo arr tx log builder msg fence first floor kbuf address lo items D Root Site U P Get ltac:(lia)Work Sponge Before After(proj2 EnIx)target(Ymd bs tx msg fence first h en target Pass Key)Arg Ry Cc Place)as(New&Pl&Ca).
refine(conj New(conj Pl(conj Ca(conj Stack(Ych a en z bs tx Snap _))))).
exact(YiRz input ctxt s0 k en z v lower bs pl rows n bo arr tx log builder msg fence first D Hit U P Get ltac:(lia)Sponge(proj2 EnIx)target(Ymd bs tx msg fence first h en target Pass Key)Arg).
Qed.
Theorem YiTk input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd5 a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ya1 start ws ->let R:=fun x=>YbN x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo items in let C:=fun x=>YbV x ws item kb bs pl rows n bo arr tx log builder msg fence first in R a ->Ycm a ws bs ->C a ->R u/\Ycm u ws bs/\C u.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work R C Rows Placed Cache.
exact(proj1(YiTj input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first ws item kb floor kbuf address lo items D U P Root Fetch Run Low St Fr Gap Ix T Sponge Before After Work Rows Placed Cache)).
Qed.
End QcUm.
Module QcUn.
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
Import Qlu QcD Qhe Qe5 Qdl Qas QhH QdM Qan Qvo QaF QbJ QaE Qbu Qai QJ Qab Qd3 QiV QTe QWi QjV QcUm QfJ Qim Qi4 Qey QaJ QaR QN QG Qcp Qmj Q8r.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem YiTl input ctxt s0 k lower head x s t ev rec bs pl rows n bo arr tx log buf msg fence first root stack tail l owns:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->Yj s=Yj x ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yjv head msg owns ->Y7 x bs tx msg fence first owns ->YaC x ev rec tail ->Yo4 bs tx msg fence first x ->Yp2 head bs msg x ->Yak s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->Yav s ->lower<=clock t ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->Yfz s t bs tx msg fence first ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yf9 bs pl rows n bo arr tx log buf msg fence first s((ev,rec)::tail) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcF t p b len ->YcF s p b len) ->Yf9 bs pl rows n bo arr tx log buf msg fence first t((ev,rec)::tail) /\Yq8 s t.
Proof.
intros D start U P Site Eq Sponge Before After Query Rt Chain Keys Targets R Links Time Fetch Run Move Nest X Reserved0 Old Back.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(Yhm input ctxt s0 k s D Site)as(block&kb&Low&Al&B&Key&Hi).
destruct(Yje input ctxt s0 k s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first kb D Site(proj1 Old)Key)as((_&Top) &ws&item&_&Work&_&_&Place&Cache&_).
pose proof(Yu6 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first R Links ltac:(lia))as Ix.
assert(Target:YiQ bs tx msg fence first x ev).
{ destruct(classic(YtC x ev rec tail))as[Saved|Missing].
- exact(Yuz x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuM head x bs tx msg fence first ev owns Query Rt(YuQ head bs msg x ev rec tail Targets Chain Missing)). }
pose proof(Yfh bs tx msg fence first x s ev Eq Target)as T.
assert(Step:forall address lo items,YbN s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items ->YbN t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo items/\ Ycm t ws bs/\Yay t ws item).
{ intros address lo items Prev.
destruct(YiTk input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws item kb first(n2w 0)address lo items D U P Site Fetch Run Time(proj1 X)Fr Gap Ix T Sponge Before After Work Prev Place Cache)as(Post&Pl&Live&_).
exact(conj Post(conj Pl Live)). }
refine(YiQu s t bs pl rows n bo arr tx log buf msg fence first _ _ Old _ Move _ _).
- intros w q Curr _ _.
destruct(live_cache_unique s ws item w q(proj1 Cache)Curr)as(-> & ->).
destruct Old as(_&_&_&address&lo&prior&_&Hist&Fl&_).
destruct(Y7F s bs pl rows n bo arr tx log buf address msg fence first lo prior Hist Fl)as(items&Prev&_).
destruct(Step address lo items Prev)as(_&Pl&Live);exact(conj Live Pl).
- intros address lo items Prev;exact(proj1(Step address lo items Prev)).
- intros _ p0 r I b len Part;split;[exact Reserved0|exists p0,r;exact(conj I(Back p0 r I b len Part))].
Qed.
End QcUn.
Module QcUo.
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
Import QdN BBCopy Qlu QcE Qgp QdM QaF Qaa Qa3 Qap QfB QbJ QbD Qbp QaP Qbu QwM QoY QJ Qab Qaj Qn6 Qk4 QfI QfJ Qey QN QG Qs7.
Import extra.
Import ListNotations.
Import Qmj QbSI QZ Q8r.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiTm(a out:S)ev rec:YH ev ->YcG a ev rec -> (forall x,YeP a ev x ->scratchStart<=w2n x ->memory out x=memory a x) ->forall b len,YcF out ev b len ->YcF a ev b len.
Proof.
intros(Pf&Roof&_)Act K.
change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct Act as(tab&keys&nodes&ord&max&size&stride&Name&_& (O&NN&KK&T&Room) & (v&d&n&m&Slot&_&Hv&Lv&_) &_).
assert(Off:forall u i,w2n u+i<dimword 64 ->w2n(u+n2w i)%w=w2n u+i)by(intros;apply Yq;lia).
intros b len[Del|(l&cap&S0&D&Size&Rest)].
2:{ assert(Keep88:Yl out ev 88=Yl a ev 88).
{ apply K;[left;exists tab;split;[exact Name|now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia]. }
rewrite Keep88,Slot in S0;injection S0 as<-.
assert(KeepV:forall i,List.In i[0;8;16] ->Yl out v i=Yl a v i).
{ intros i I;apply K;[right;exists v;split;[exact Slot|exists i;auto]|].
rewrite Off by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);lia. }
rewrite KeepV in D by(cbn;tauto);rewrite KeepV in Size by(cbn;tauto).
right;exists v,cap;auto. }
left.
refine(YDb a out ev tab b len Name _ _ Del).
- apply K;[left;exists tab;split;[exact Name|right;now left]|rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia].
- intros i I;assert(Sm:i<88)by(cbn in I;intuition lia).
apply K;[left;exists tab;split;[exact Name|right;right;left]|];rewrite Off by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YiTn(a u:S)root stack ev rec tail l:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Yeu a u ev rec -> (forall x,YeP a ev x ->scratchStart<=w2n x ->memory u x=memory a x) ->forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcF u p b len ->YcF a p b len.
Proof.
intros Nest Xa Obs Keep p r I b len Rs.
destruct(YaK _ _ _ Nest)as((Fe&Gap&_) &_).
destruct I as[Pair|I].
- injection Pair as<- <-;exact(YiTm a u ev rec Fe(proj1(proj1(proj2 Xa)))Keep b len Rs).
- pose proof(proj1(proj2 Xa))as Ps.
destruct(Ymh _ _ _ _ _ Nest p r I)as(Above&Fr).
pose proof Ps as(_&Tl&_).
refine(Y54 a u ev p r _ Fr Above(Tl p r I)b len Rs).
intros addr HighAddr;apply Obs;split;[right;exact HighAddr|].
intro Ex;subst addr;rewrite Yq in HighAddr by(pose proof(w2n_lt r);lia);lia.
Qed.
  Theorem YiTo(start head x y a u:S)lower bs pl rows n bo arr tx log buf msg fence first Live Covered(op:word 8):YiMB start head lower bs tx msg fence first Live Covered ->Qbp.driver_prefix head x ->Yam Yap x=true ->lower<=clock x ->Live x ->Yj a=Yj x ->Yj y=Yj u ->clock y<=clock x ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->Yfz a u bs tx msg fence first -> ((w2n op=60 \/List.In(w2n op)Yoi) ->YeD a) ->Covered(w2n op) ->Yb4 start x ->YsA start bs pl rows n bo arr tx log buf msg fence first x -> (forall root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) ->YaC x ev rec tail ->xinv ev rec tail l a ->Yad a ev ->Ycx a bs tx msg fence first((ev,rec)::tail) ->Yf9 bs pl rows n bo arr tx log buf msg fence first a((ev,rec)::tail) -> (forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcF u p b len ->YcF a p b len) ->Yf9 bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\Yq8 a u) ->Yim bs pl rows n bo arr tx log buf msg fence first y/\Yq8 x y.
Proof.
intros Step Past On Time Lx Entry End Le Visit Fetch Call Low Move Copy Byte(ev&rec&tail&root&stack&Exec&Nest&Spill&Launch&_&Buf&_) (Full&Old&Owned&Order&Store)Rule.
pose proof(proj1 Exec)as(E&Cur&_).
assert(Cx:YaC x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail Cx)as((l&X) &_).
pose proof(YfR x a root stack ev rec tail l Nest(f_equal(@Yx _)Entry)(f_equal(@memaddrs 64 _)Entry)X)as Xa.
pose proof(proj1(Ygt start x bs tx msg fence first Full Old Owned))as Res.
destruct(Step x Past On Time Lx a u op Entry Visit Fetch Call Low Move Copy root stack ev rec tail l Nest Cx Res Xa Buf Byte)as(Xu&Obs&Keep).
enough(Post:Yf9 bs pl rows n bo arr tx log buf msg fence first u((ev,rec)::tail) /\Yq8 a u).
{ exact(conj(YiNk start x a u y root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first Entry End Le Nest Spill Launch Xu Obs(proj1 Post))(YiQt x a u y Entry End(proj2 Post))). }
refine(Rule root stack ev rec tail l Nest Cx Xa _ _ _(YiTn a u root stack ev rec tail l Nest Xa Obs Keep)).
- change(Yad(Yj a)ev);now rewrite Entry.
- exact(Yib x a bs tx msg fence first _(f_equal(@memory 64 _)Entry) (f_equal(@globals 64 _)Entry)(f_equal(@memaddrs 64 _)Entry)(f_equal(@be 64 _)Entry)(proj2 Res ev rec tail Cx)).
- exact(Yf0 bs pl rows n bo arr tx log buf msg fence first x a _ Entry(Store ev rec tail Cx)).
Qed.
End QcUo.
Module QcUp.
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
Import Qdl Q2r QZ QC0 Qb1 QwK QaF Qaa Qap QP6 QFc Qah Qf8 Qfp QrE QQ QbF Qbc Qac Qw7 QQH QWL Qai QJ Qaj QcKm QY QN Qkc QYd QG Qkh Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiTp input ctxt s0 k lower(a u:S)ev rec l bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz a ->eval a Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,a)=(None,u) ->lower<=clock u ->YaE a ev rec ->YH ev ->w2n rec+104<=w2n ev ->Yd5 a bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first a ev ->placeP a ev rec l ->placeP u ev rec l.
Proof.
intros D start U P Root Fetch Run Low St Fr Gap Ix T Pl.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map Root)as M.
refine(Yi1j a u ev rec l 71(or_introl eq_refl)Fetch M Fr Gap _ Run).
intros h t r At E Body Good.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(placeP_data a h ev rec l(f_equal(@Yx _)E)Pl)as I.
destruct(Yfh bs tx msg fence first a h ev E T)as(cm&target&Ptr&Name&Key&Lim).
assert(Range:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Lim as[->|L];[left|now right].
pose proof(proj1 Ix)as(hp&_&_&_&_&_&Cap&_&_&_&Fit&Top&_).
change(w2n Yy)with scratchStart in Cap;lia. }
refine(Ygm3 Yz a h t ev cm target r(fun x=>placeP x ev rec l)At Mh Fr Range Ptr Name(fun x Q=>proj1(proj1(proj1 Q))) (fun x y Eq=>placeP_data x y ev rec l(f_equal(@Yx _)Eq))_ _ I Body Good).
- intros stmt x y o fuel Check Mx(X&Placement&Log)Step Flow.
exact(conj(Y3a stmt x y ev rec fuel o Check Mx Fr(proj1 X) (proj1(proj2 X)) (proj2(proj2 X))Step Flow) (Yf9X stmt x y ev rec l fuel o Check Mx Fr Gap X Placement Log Step Flow)).
- intros en z v Site(mid&Fee&Eq)Arg Q Get.
pose proof(Y62 h mid en ev Mh(proj1(proj1(proj1 I)))Fr Fee Eq)as Outer.
pose proof(Y0p a h en ev(YNf a h ev(f_equal Yx E)(f_equal memaddrs E)(f_equal be E))Outer)as All.
pose proof(proj1(proj1 St))as A;pose proof(proj1(proj1(proj1 Q)))as Ae.
destruct(All)as(Dom&B&Keys&Words).
destruct(YFQ ev bs pl rows n bo arr tx log builder msg fence first a en(conj A Ix)Keys(eq_trans Ae(eq_sym A))Dom B(fun q H=>Words q(or_introl H)))as(_&Live&_&Reads).
pose proof(proj2(YCl h en ev bs pl rows n bo arr tx log builder msg fence first(proj1(Yfg a h _ _ _ _ _ _ _ _ _ _ _ _ E Ix))Outer))as Pass.
pose proof(YwL bs tx msg fence first en target(Ymd bs tx msg fence first h en target Pass Key)Reads)as Query.
assert(Phase:YH4 true en tx target).
{ destruct Query as[[L|H]|[R _]].
- left;right;exact(Yi4S en bs pl rows n bo arr tx log builder msg fence first target Live Reads L).
- left;left;exact(conj(proj1 Reads)H).
- right;exact R. }
destruct(Yft en ev rec(proj1 Q))as(sp&Sp&Bound&Cap).
pose proof(Ya7 _ _ _ _ _ _ _ _ Site Run Get)as Time.
pose proof(reached_trans _ _ _ _ _ _ Root Site)as Hit.
pose proof(path_mapped _ _ _ _ Map Hit)as Men.
assert(High:forall x,w2n rec<=w2n x ->memory z x=memory en x)by(intros x X;exact(YKL input ctxt s0 k en z v x sp lower bs pl rows n bo arr tx log builder msg fence first D Hit Live target Phase Arg Sp ltac:(lia)ltac:(lia)U P Get ltac:(lia))).
assert(Gk:forall k0,List.In k0 frame_keys ->FLOOKUP(globals z)k0=FLOOKUP(globals en)k0).
{ intros k0 Ik;cbn[frame_keys List.map List.In]in Ik.
destruct Ik as[<-|[<-|[<-|[<-|[<-|[]]]]]].
+exact(Yua en z _(proj1 Men)Get _(or_introl eq_refl)).
+exact(Yua en z _(proj1 Men)Get _(or_intror(or_introl eq_refl))).
+exact(Yua en z _(proj1 Men)Get _(or_intror(or_intror(or_introl eq_refl)))).
+exact(Yua en z _(proj1 Men)Get _(or_intror(or_intror(or_intror eq_refl)))).
+pose proof(YK9 en z sp v Men Sp Get)as Sz;transitivity(Some(ValWord sp));[exact Sz|symmetry;exact Sp]. }
pose proof(YKu en z ev rec Fr Gap Gk High(proj1 Q))as Stack.
split;[exact Stack|].
assert(Same:forall i,i<=232 ->Yl z ev i=Yl en ev i).
{ intros i Small;unfold Yl;apply High.
pose proof Fr as(_&Top&_);change scratchEnd with 2965299200 in Top.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
+intros base cap B0 C0;rewrite Same in B0,C0 by lia;exact(proj1(proj2 Q)base cap B0 C0).
+rewrite Same by lia;exact(proj2(proj2 Q)).
Qed.
End QcUp.
Module QcUq.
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
Import Qlu QbYz Qc8L Qdl Qgp QdM QaF Qap QbD Qah Qf8 QQ Qbu Qbc QwM Qac Qai QJ QcPf QcUp Qey Qmi QN Qau QYd QG Qad Qan QP3.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Theorem YiTq input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->lower<=clock t ->xinv ev rec tail l s ->YH ev ->w2n rec+104<=w2n ev ->Yd5 s bs pl rows n bo arr tx log builder msg fence first ->YcA bs tx msg fence first s ev ->nested_frames root stack((ev,rec)::tail) ->Yad s ev ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yfz s t bs tx msg fence first ->w2n YG<=w2n bs ->xinv ev rec tail l t/\Yeu s t ev rec/\ (forall p,YeP s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
Proof.
intros D start U P Site Fetch Run Time X Fr Gap Ix T Nest Buf C Move Sponge.
pose proof X as(St&_&Place).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ _ _ _ D)]).
pose proof(proj1 Ix)as(hp&old&fresh&warm&Hp&_&Lim&_).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(YiTp input ctxt s0 k lower s t ev rec l bs pl rows n bo arr tx log builder msg fence first D U P Site Fetch Run Time St Fr Gap Ix T(conj St Place))as Post.
destruct(YiBY input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Fetch Run Time St Buf Fr Gap Ix T)as((_&Obs) &_).
assert(Keep:forall p,YeP s ev p ->scratchStart<=w2n p ->memory t p=memory s p).
{ intros addr A High.
destruct(YGF s root stack ev rec tail l hp Nest X Hp Lim addr A High)as(Clear&Hand&_&Above&Live).
exact(YiGP input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Fetch Run Time St Fr Gap Ix T addr Clear Hand Live(or_introl Above)). }
assert(Heap:(forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YeY s p b len ->forall x,YD b len x ->memory t x=memory s x)).
{ intros p r I b len Item addr Cell.
destruct C as(owns&R&O).
destruct(O p r I b len Item)as(Own&Big).
pose proof R as(hp0&_&_&_&_&_&Cap&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit b len Own)as(_&_&Top).
assert(LowWord:w2n addr+8<=scratchStart)by(unfold YD in Cell;change(w2n Yy)with scratchStart in Cap;lia).
destruct(YYo s ev rec addr Fr Gap St LowWord)as(Clear&Hand&Live).
refine(YiGP input ctxt s0 k lower s t ev rec bs pl rows n bo arr tx log builder msg fence first D U P Site Fetch Run Time St Fr Gap Ix T addr Clear Hand Live(or_intror(or_intror(conj Sponge _)))).
exists owns,b,len;exact(conj R(conj Own(conj Big Cell))). }
pose proof(YhYS s t root stack ev rec tail l bs tx msg fence first hp Ms Run Nest Hp X C Move Heap Post Obs Keep)as(New&_).
exact(conj New(conj Obs Keep)).
Qed.
End QcUq.
Module QcUr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbZ Qdv Qa3 QbD QaH Qbu QJ Qab Qn6 QcSG Qmi QaJ QN QcUq Qi4 QjV Qim QiV QTe Qcp QrE Qaz Qdl Qan QaR Qai.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiTr(start head:S)lower bs tx msg fence first Live(A B:N->Prop):YiMB start head lower bs tx msg fence first Live A ->YiMB start head lower bs tx msg fence first Live B ->YiMB start head lower bs tx msg fence first Live(fun v=>A v \/B v).
Proof.
intros Left Right x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf[Hit|Hit].
- exact(Left x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Hit).
- exact(Right x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Hit).
Qed.
Lemma YiTs input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor owns(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n(YE bs)+64<=w2n arr+128 ->YbW bs tx log bo arr floor ->w2n YG<=w2n bs ->Yjv head msg owns -> (forall x,Live x ->Y7 x bs tx msg fence first owns/\ Yak x bs pl rows n bo arr tx log builder msg fence first/\Yav x) ->YiMB start head lower bs tx msg fence first(fun x=>Live x/\Yo4 bs tx msg fence first x/\Yp2 head bs msg x) (fun v=>v=71).
Proof.
intros D start U P Bound(_&_&_&Limit&_)Sponge Query Tables x Prefix Enabled TimeX(LiveX&Keys&Targets)a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Tables x LiveX)as(Rt&R&Links).
pose proof(Yu6 x bs pl rows n bo arr tx log builder msg fence first R Links ltac:(lia))as Ix.
assert(Target:YiQ bs tx msg fence first x ev).
{ destruct(classic(YtC x ev rec tail))as[Saved|Missing].
- exact(Yuz x bs tx msg fence first ev rec tail Chain Keys Saved).
- exact(YuM head x bs tx msg fence first ev owns Query Rt(YuQ head bs msg x ev rec tail Targets Chain Missing)). }
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
unfold w2w in Fetch;rewrite Byte in Fetch.
refine(YiTq input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l D U P Site Fetch Run Time X Fr Gap(Yfg x a _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix) (Yfh bs tx msg fence first x a ev Eq Target)Nest _ _ Move Sponge).
- change(Yad(Yj a)ev);rewrite Eq;exact Buf.
- destruct(proj2 Res ev rec tail Chain)as(reservedRows&ResTables&All).
exists reservedRows;split;[exact(Ya0 x a bs tx msg fence first Eq reservedRows ResTables)|].
intros p r I b len Item;apply(All p r I b len).
change(YeY(Yj x)p b len);rewrite<-Eq;exact Item.
Qed.
End QcUr.
Module QcUs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbZ Qdv Qa3 QbD Qcj QaH Qbu QJ QgY Qab Qn6 QcSG Qmi QaJ QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiTt input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first floor(Live:S->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YbW bs tx log bo arr floor -> (forall x,reached driver head Yce x ->YbC x log) -> (forall x,Live x ->Yak x bs pl rows n bo arr tx log builder msg fence first) ->YiMB start head lower bs tx msg fence first Live(fun v=>v=93).
Proof.
intros D start(Before&Bo&Arr&Tx&_)Journal Tables x Prefix Enabled TimeX LiveX a u op Eq Site Fetch Run Time Move Copy root stack ev rec tail l Nest Chain Res X Buf Byte.
destruct(Journal x(Yck head x Prefix))as(J&Cap).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Gl:globals a=globals x)by exact(f_equal(@globals 64 _)Eq).
unfold w2w in Fetch;rewrite Byte in Fetch.
refine(YiMS input ctxt s0 k a u ev rec bs pl rows n bo arr tx log builder msg fence first root stack tail l D Site Fetch Run X Fr Gap(Ycu x a _ _ _ _ _ _ _ _ _ _ _ _ Eq(Tables x LiveX))Before ltac:(lia)ltac:(now rewrite Gl)ltac:(now rewrite Gl)Nest _ _ Move).
- change(Yad(Yj a)ev);rewrite Eq;exact Buf.
- destruct(proj2 Res ev rec tail Chain)as(owns&R&All).
exists owns;split;[exact(Ya0 x a bs tx msg fence first Eq owns R)|].
intros p r I b len Item;apply(All p r I b len).
change(YeY(Yj x)p b len);rewrite<-Eq;exact Item.
Qed.
End QcUs.
