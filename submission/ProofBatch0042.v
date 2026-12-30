From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0023 ProofBatch0025 ProofBatch0021 ProofBatch0026 ProofBatch0013 ProofBatch0002 ProofBatch0035 ProofBatch0003 ProofBatch0022 ProofBatch0036 ProofBatch0001 ProofBatch0006 ProofBatch0005 ProofBatch0029 ProofBatch0028 ProofBatch0014 ProofBatch0037 ProofBatch0032 ProofBatch0004 ProofBatch0018 ProofBatch0010 ProofBatch0011 ProofBatch0038 ProofBatch0041 ProofBatch0039 ProofBatch0024 ProofBatch0034 ProofBatch0040 ProofBatch0009 ProofBatch0020 ProofBatch0008 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.semantics Require ast.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
Module QaGL.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Lemma YbxT {F}(s t:state 64 F)ret:evaluate(Yi guestFn_ssz_fail,s)<>(Some(panSem.Return ret),t).
Proof.
intro E;change(evaluate(Seq(Raise(strlit "SszErr")(loc "code"))(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP(eshapes s)_),(eval s(loc "code"));try discriminate;destruct(_&&_)%bool;discriminate.
Qed.
Definition YbxU:prog 64:=If(Cmp Lower(loc "len")(panLang.Const(n2w 540)))(discard "ssz_fail"[panLang.Const(n2w 50)])panLang.Skip.
Lemma YbxV {F}(s t:state 64 F)ret n:code s=Yh ->Ya s(strlit "len")n ->evaluate(decoder,s)=(Some(panSem.Return ret),t) ->540<=w2n n.
Proof.
intros C Len Run;set(tail:=match decoder with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq YbxU tail,s)=(Some(panSem.Return ret),t))in Run.
destruct(YaD YbxU tail s t ret eq_refl Run)as(u&Gate&_).
unfold YbxU,loc in Gate;rewrite evaluate_eqn in Gate;cbn[evaluate_body eval]in Gate;rewrite Len in Gate;cbn[ValWord word_cmp]in Gate;rewrite word_lo_w2n in Gate;change(w2n(n2w 540:word 64))with 540 in Gate.
destruct(N.ltb_spec(w2n n)540)as[Low|Good]in Gate;[|lia].
change(evaluate(discard "ssz_fail"[panLang.Const(n2w 50)],s)=(None,u))in Gate.
destruct(YbE _ _ _ _ _ Gate Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Body&_).
assert(Fn:FLOOKUP Yh(strlit "ssz_fail")=Some([(strlit "code",One)],(Yi guestFn_ssz_fail,One)))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
exfalso;eapply YbxT;exact Body.
Qed.
Lemma YbxW {F}(s t:state 64 F)ret(raw n bound:word 64):code s=Yh ->Ya s(strlit "len")n ->evaluate(decoder,s)=(Some(panSem.Return ret),t) ->w2n raw+w2n n<=w2n bound ->w2n(raw+n2w 32)%w+27<=w2n bound.
Proof. intros C L E Fit;pose proof(YbxV s t ret n C L E);rewrite Yq by(pose proof(w2n_lt bound);lia);lia. Qed.
End QaGL.
Module QaGM.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX Qgy.
Import list.
Import option.
Definition YbxX(bits:N)(e:exp 64):=forall F(s:state 64 F)v,eval s e=Some v ->exists w,v=ValWord w/\w2n w<2^bits.
Lemma YbxY x y bits:0<bits ->x<2^bits ->y<2^bits ->N.lor x y<2^bits.
Proof.
intros B X Y;destruct(N.eq_dec x 0)as[->|Nx];[rewrite N.lor_0_l;exact Y|].
destruct(N.eq_dec y 0)as[->|Ny];[rewrite N.lor_0_r;exact X|].
destruct(N.eq_dec(N.lor x y)0)as[->|Nz];[lia|].
apply(proj2(N.log2_lt_pow2(N.lor x y)bits ltac:(lia)));rewrite N.log2_lor;apply N.max_lub_lt;[apply(proj1(N.log2_lt_pow2 x bits ltac:(lia))),X|apply(proj1(N.log2_lt_pow2 y bits ltac:(lia))),Y].
Qed.
Lemma YbxZ e:YbxX 8(LoadByte e).
Proof.
intros F s v V;cbn[eval]in V;destruct(eval s e)as[[[a]| | ]|]in V;try discriminate V.
destruct(mem_load_byte _ _ _ _)as[x|]in V;try discriminate V;injection V as<-.
exists(w2w x);split;[reflexivity|unfold w2w;rewrite w2n_n2w;pose proof(w2n_lt x)as X;change(w2n x<256)in X;rewrite N.mod_small;[exact X|change(w2n x<18446744073709551616);lia]].
Qed.
Lemma Ybxa e bits shift:shift<64 ->YbxX bits e ->YbxX(bits+shift)(panLang.Shift ast.Lsl e(panLang.Const(n2w shift))).
Proof.
intros Small Bound F s v V;cbn[eval]in V;destruct(eval s e)as[x|]eqn:First in V;try discriminate V.
destruct(Bound F s x First)as(w& -> &Fit);change(option.OPTION_MAP ValWord(wordLang.word_sh ast.Lsl w(w2n(n2w shift:word 64)))=Some v)in V;rewrite w2n_n2w,N.mod_small in V by(change(shift<18446744073709551616);lia).
unfold wordLang.word_sh in V;change(dimindex 64)with 64 in V;rewrite(proj2(N.leb_gt _ _)Small)in V;rewrite andb_false_r in V;injection V as<-.
exists(word_lsl w shift);split;[reflexivity|unfold word_lsl;change(dimindex 64-1)with 63;destruct(N.ltb_spec 63 shift);[lia|]].
rewrite w2n_n2w,N.pow_add_r;eapply N.le_lt_trans;[apply N.mod_le;discriminate|apply N.mul_lt_mono_pos_r;[pose proof(N.pow_nonzero 2 shift ltac:(discriminate));lia|exact Fit]].
Qed.
Lemma Ybxb small big e:small<=big ->YbxX small e ->YbxX big e.
Proof. intros Le B F s v V;destruct(B F s v V)as(w& -> &W);exists w;split;[reflexivity|eapply N.lt_le_trans;[exact W|apply N.pow_le_mono_r;lia]]. Qed.
Lemma Ybxc {F}(s:state 64 F)bits es:0<bits ->List.Forall(YbxX bits)es ->forall ws,extra.OPT_MMAP(eval s)es=Some ws ->exists words0,ws=map ValWord words0/\
w2n(FOLDR word_or(n2w 0)words0:word 64)<2^bits.
Proof.
intros B All;induction All as[|e es E Rest IH];intros ws V;cbn[extra.OPT_MMAP]in V.
- injection V as<-;exists[];split;[reflexivity|change(0<2^bits);pose proof(N.pow_nonzero 2 bits ltac:(discriminate));lia].
- destruct(eval s e)as[v|]eqn:Ev in V;try discriminate V;destruct(extra.OPT_MMAP(eval s)es)as[tail|]eqn:T in V;try discriminate V;injection V as<-.
destruct(E F s v Ev)as(w& -> &W);destruct(IH tail T)as(words0& -> &Fold).
exists(w::words0);split;[reflexivity|cbn[FOLDR];unfold word_or at 1;rewrite w2n_n2w;eapply N.le_lt_trans;[apply N.mod_le;discriminate|apply YbxY;assumption]].
Qed.
Lemma Ybxd es bits:0<bits ->List.Forall(YbxX bits)es ->YbxX bits(Op Or es).
Proof.
intros B All F s v V;cbn[eval]in V;destruct(extra.OPT_MMAP(eval s)es)as[ws|]eqn:E in V;try discriminate V.
destruct(Ybxc s bits es B All ws E)as(words0& -> &W).
destruct(EVERY _ _)in V;try discriminate V.
assert(Ids:MAP(fun x:panSem.v 64=>match x with Val(Word w)=>w|_=>ARB end)(map ValWord words0)=words0)by(clear -words0;induction words0 as[|w ws IH];[reflexivity|cbn[MAP map ValWord];f_equal;exact IH]).
rewrite Ids in V;injection V as<-;eexists;split;[reflexivity|exact W].
Qed.
End QaGM.
Module QZ0.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX Qgy.
Import list.
Import QaGM.
Definition Ybxe:=Yi guestFn_ssz_split_var_list.
Definition Ybxf:=match declaration_named(strlit "first")Ybxe with Some p=>p|_=>panLang.Skip end.
Definition Ybxg:=match Ybxf with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition Ybxh:=match Ybxf with Dec _ _ _ b=>b|_=>panLang.Skip end.
Example installed_split_first:YbxX 32 Ybxg.
Proof.
apply Ybxd;[reflexivity|].
constructor;[apply(Ybxb 8 32);[lia|apply YbxZ]|].
constructor;[apply(Ybxb(8+8)32);[lia|apply Ybxa;[reflexivity|apply YbxZ]]|].
constructor;[apply(Ybxb(8+16)32);[lia|apply Ybxa;[reflexivity|apply YbxZ]]|].
constructor;[apply(Ybxb(8+24)32);[lia|apply Ybxa;[reflexivity|apply YbxZ]]|constructor].
Qed.
Definition Ybxi:=match declaration_named(strlit "count")Ybxh with Some(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition Ybxj:=match find_binding(strlit "arr")Ybxi with Some p=>p|_=>panLang.Skip end.
Definition Ybxk(p:prog 64):=match p with DecCall k _ f[Panop Mul[Var Local n;panLang.Const stride]] (Dec i _ _(Dec prev _ _ _))=>bool_decide(k=strlit "arr")&&bool_decide(f=strlit "alloc")&&bool_decide(n=strlit "count")&&(w2n stride=?16)&&bool_decide(prev=strlit "prev")|_=>false end.
Lemma Ybxl:unique_route[declaration_tail;seq_second;declaration_tail;seq_second]Ybxk Ybxf Ybxj.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ybxm {F}(start last:state 64 F):code start=Yh ->reached QG.entry_call start Ybxj last ->exists count,Ya last(strlit "count")count/\w2n count<1073741824.
Proof.
intros C At;destruct(YeG _ _ _ _ _ _ Ybxl C At)as(s&Site&q1&u& [= <-] &D1&q2&v& [= <-] &Guard&q3&w& [= <-] &D2&q4&z& [= <-] &Lim&_& ->).
inversion D1;subst;inversion Guard;subst;inversion D2;subst;inversion Lim;subst.
lazymatch goal with V:eval s _=Some ?v|-_=>destruct(installed_split_first F s v V)as(first& -> &Small)end.
lazymatch goal with V:eval ?st(panLang.Shift _ _ _)=Some ?v|-_=>assert(I:Ya st(strlit "first")first)by(unfold Ya;lazymatch goal with G:evaluate(?guard,?u)=(None,st)|-_=>rewrite(QaO.Ybi(strlit "first")guard eq_refl u st _ G Logic.I);apply YaS end);cbn[eval]in V;rewrite I in V;injection V as<- end.
exists(word_lsr first 2);split.
- unfold Ya;lazymatch goal with E:evaluate(?guard,_)=(None,?st)|-FLOOKUP(locals ?st)_=_=>rewrite(QaO.Ybi(strlit "count")guard eq_refl _ _ _ E Logic.I);apply YaS end.
- rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in Small;lia.
Qed.
End QZ0.
Module QY7.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd.
Definition Ybxn(k:mlstring):exp 64:=Op Add[loc "arr";Panop Mul[Op Sub[Var Local k;panLang.Const(n2w 1)];panLang.Const(n2w 16)];panLang.Const(n2w 8)].
Lemma Ybxo {F}(s:state 64 F)k arr j:Ya s(strlit "arr")arr ->Ya s k(n2w j) ->eval s(Ybxn k)=Some(ValWord((arr-n2w 8)+n2w(j*16))%w).
Proof.
intros A I;cbn[Ybxn loc eval extra.OPT_MMAP];rewrite A,I.
change(Some(ValWord(arr+(((n2w j-n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((arr-n2w 8)+n2w(j*16))%w)).
rewrite<-word_mul_n2w;assert(W:(arr+(((n2w j-n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w=((arr-n2w 8)+n2w j*n2w 16)%w)by stack_removeProof.wring;rewrite W;reflexivity.
Qed.
Definition Ybxp {F}(s t:state 64 F) (arr:word 64):=forall a,w2n a+16<=w2n arr ->memory t a=memory s a.
Lemma Ybxq {F}(s t:state 64 F)k e arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s k(n2w j) ->8<=w2n arr<=w2n Yz ->j<1073741824 ->evaluate(panLang.Store(Ybxn k)e,s)=(None,t) ->Ybxp s t arr.
Proof.
intros M A I Range J Run;pose proof(Ybxo s k arr j A I)as Addr.
assert(P:w2n(arr-n2w 8)%w=w2n arr-8)by(rewrite word_sub_w2n by(apply WORD_LS;exact(proj1 Range));reflexivity).
intros a Low;apply(Yr6 s t(Ybxn k)e _(w2n arr-8)M Addr);[rewrite Yq by(change(w2n Yz)with 2952790016 in Range;change(dimword 64)with 18446744073709551616;lia);lia|exact Run|lia].
Qed.
Lemma Ybxr {F}(s t:state 64 F)e arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->w2n arr<=w2n Yz ->j<1073741824 ->evaluate(panLang.Store(indexed_address(strlit "arr")(strlit "i")16)e,s)=(None,t) ->Ybxp s t arr.
Proof.
intros M A I Fit J Run;intros a Low;apply(Yr6 s t(indexed_address(strlit "arr")(strlit "i")16)e _(w2n arr)M(YuA _ _ _ _ _ _ A I));[unfold Ygr;rewrite word_mul_n2w,Yq by(change(w2n Yz)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia);lia|exact Run|lia].
Qed.
End QY7.
Module QX3.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6.
Definition Ybxs:=match Ybxj with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition split_row:=match Ybxs with Dec _ _ _(Dec _ _ _(Seq(While _ row)_))=>row|_=>panLang.Skip end.
Definition YUu:=Cmp Less(loc "i")(loc "count"):exp 64.
Definition Ybxt:=panLang.Store(Ybxn(strlit "i"))(Op Sub[loc "o";loc "prev"]).
Definition Ybxu:prog 64:=If(Cmp Less(panLang.Const(n2w 0))(loc "i"))Ybxt panLang.Skip.
Definition Ybxv:=panLang.Store(indexed_address(strlit "arr")(strlit "i")16)(Op Add[loc "p";loc "o"]).
Definition Ybxw:=match split_row with Dec _ _ _(Seq g _)=>g|_=>panLang.Skip end.
Definition Ybxx:=match split_row with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Lemma Ybxy:split_row=Dec(strlit "o")One Ybxx(Seq Ybxw(Seq Ybxu(Seq Ybxv(Seq(panLang.Assign Local(strlit "prev")(loc "o"))(panLang.Assign Local(strlit "i")(increment(strlit "i")(n2w 1))))))).
Proof. reflexivity. Qed.
Lemma Ybxz {F}(s t:state 64 F)arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->8<=w2n arr<=w2n Yz ->j<1073741824 ->evaluate(Ybxu,s)=(None,t) ->Ybxp s t arr.
Proof.
intros M A I Fit J E;unfold Ybxu in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s(Cmp Less(panLang.Const(n2w 0))(loc "i")))as[[[w]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[exact(Ybxq s t _ _ arr j M A I Fit J E)|rewrite evaluate_eqn in E;injection E as<-;intros a _;reflexivity].
Qed.
Theorem Yby0 {F}(s t:state 64 F)arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->8<=w2n arr<=w2n Yz ->j<1073741824 ->evaluate(split_row,s)=(None,t) ->Ybxp s t arr/\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros M A I Fit J Run;pose proof Run as Orig;rewrite Ybxy in Run.
destruct(YdV _ _ _ _ _ _ Run)as(o&last&Ov&Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Ya3 _ _ _ _ Body)as(u&Check&Rest);destruct(Ya3 _ _ _ _ Rest)as(v&Maybe&R);destruct(Ya3 _ _ _ _ R)as(z&Put&Bumps).
assert(Me:mapped en)by exact M.
pose proof(Ydq _(Ytn 3)Ybxw eq_refl en u _(proj1 Me)Check)as Data.
assert(Ae:Ya en(strlit "arr")arr)by(apply Yat;[discriminate|exact A]);assert(Ie:Ya en(strlit "i")(n2w j))by(apply Yat;[discriminate|exact I]).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaO.Ybi _ Ybxw eq_refl _ _ _ Check Logic.I);exact Ae).
assert(Iu:Ya u(strlit "i")(n2w j))by(unfold Ya;rewrite(QaO.Ybi _ Ybxw eq_refl _ _ _ Check Logic.I);exact Ie).
assert(Av:Ya v(strlit "arr")arr)by(unfold Ya;rewrite(QaO.Ybi _ Ybxu eq_refl _ _ _ Maybe Logic.I);exact Au).
assert(Iv:Ya v(strlit "i")(n2w j))by(unfold Ya;rewrite(QaO.Ybi _ Ybxu eq_refl _ _ _ Maybe Logic.I);exact Iu).
pose proof(YQ _ _ _ _ Check Me)as Mu;pose proof(Ybxz u v arr j Mu Au Iu Fit J Maybe)as P.
pose proof(Ybxr v z _ arr j(YQ _ _ _ _ Maybe Mu)Av Iv(proj2 Fit)J Put)as W.
destruct(Ya3 _ _ _ _ Bumps)as(y&Prev&Next);destruct(YcY _ _ _ _ Prev)as(pv&Pv& ->);destruct(YcY _ _ _ _ Next)as(iv&Iv0& ->).
split.
- intros a Low;change(memory z a=memory s a);rewrite W,P by exact Low;pose proof(f_equal fst Data)as D;change(memory u=memory s)in D;rewrite D;reflexivity.
- pose proof(YhO(strlit "i")split_row 1 eq_refl s _ I)as N;rewrite Orig in N;rewrite word_add_n2w in N;exact N.
Qed.
End QX3.
Module Q1q.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds.
Lemma Yby1 {F}(s:state 64 F)j n:Ya s(strlit "i")(n2w j) ->Ya s(strlit "count")(n2w n) ->j<=n ->n<1073741824 ->eval s YUu=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I C Le Small;cbn[YUu loc eval];rewrite I,C;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem Yby2 {F} arr n:forall j(s t:state 64 F),mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "count")(n2w n) ->8<=w2n arr<=w2n Yz ->j<=n ->n<1073741824 ->evaluate(While YUu split_row,s)=(None,t) ->Ybxp s t arr.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t M A I C Fit J N Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Yby1 s j n I C J N)in Run.
destruct(N.ltb_spec j n)as[Lt|Done]in Run.
2:{ cbn in Run;injection Run as<-;intros a _;reflexivity. }
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_row,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfT split_row eq_refl _ _ _ Row)as Flow;destruct r;try discriminate;contradiction. }
destruct(Yby0(dec_clock s)u arr j M A I Fit ltac:(lia)Row)as(W&Id).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaO.Ybi(strlit "arr")split_row eq_refl _ _ _ Row Logic.I);exact A).
assert(Cu:Ya u(strlit "count")(n2w n))by(unfold Ya;rewrite(QaO.Ybi(strlit "count")split_row eq_refl _ _ _ Row Logic.I);exact C).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
pose proof(IH(clock u)ltac:(lia) (j+1)u eq_refl t(YQ _ _ _ _ Row M)Au Id Cu Fit ltac:(lia)N Run)as Rest.
intros a L;exact(eq_trans(Rest a L)(W a L)).
Qed.
End Q1q.
Module QaGN.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY.
Definition Yby3:=panLang.Store(Ybxn(strlit "count"))(Op Sub[loc "len";loc "prev"]).
Definition Yby4:=panLang.Return(panLang.RStruct[loc "arr";loc "count"]).
Lemma Yby5:Ybxs=Dec(strlit "i")One(panLang.Const(n2w 0))(Dec(strlit "prev")One(loc "first")(Seq(While YUu split_row)(Seq Yby3 Yby4))).
Proof. reflexivity. Qed.
Lemma Yby6 {F}(s t:state 64 F)ret arr n:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "count")(n2w n) ->8<=w2n arr<=w2n Yz ->n<1073741824 ->evaluate(Ybxs,s)=(Some(panSem.Return ret),t) ->Ybxp s t arr.
Proof.
intros M A C Fit N Run;rewrite Yby5 in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i&u& [= <-] &U& ->).
destruct(returned_decl _ _ _ _ _ _ _ U)as(prev&v&P&V& ->).
lazymatch type of V with evaluate(_,?st)=_=>set(en:=st)in V end.
assert(Ae:Ya en(strlit "arr")arr)by(apply Yat;[discriminate|apply Yat;[discriminate|exact A]]).
assert(Ce:Ya en(strlit "count")(n2w n))by(apply Yat;[discriminate|apply Yat;[discriminate|exact C]]).
assert(I:Ya en(strlit "i")(n2w 0))by(apply Yat;[discriminate|apply YaS]).
destruct(Qay.Ydv(While YUu split_row)_ _ _ _(fun st fin r E=>YfT(While YUu split_row)eq_refl st fin(Some(panSem.Return r))E)V)as(z&Loop&Finish).
pose proof(Yby2 arr n 0 en z M Ae I Ce Fit(N.le_0_l _)N Loop)as Keep.
assert(Az:Ya z(strlit "arr")arr)by(unfold Ya;rewrite(QaO.Ybi(strlit "arr") (While YUu split_row)eq_refl _ _ _ Loop Logic.I);exact Ae).
assert(Cz:Ya z(strlit "count")(n2w n))by(unfold Ya;rewrite(QaO.Ybi(strlit "count") (While YUu split_row)eq_refl _ _ _ Loop Logic.I);exact Ce).
destruct(YcO _ _ _ _ _ _ Finish)as(last&Put&End).
pose proof(Ybxq z last _ _ arr n(YQ _ _ _ _ Loop M)Az Cz Fit N Put)as W.
unfold Yby4 in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval last _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _<-|discriminate End];intros a L;change(memory last a=memory s a);exact(eq_trans(W a L)(Keep a L)).
Qed.
Theorem Yby7 {F}(s t:state 64 F)ret arr n:mapped s ->Yo s arr ->8<=w2n arr<=w2n Yz ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->evaluate(Ybxj,s)=(Some(panSem.Return ret),t) ->Ybxp s t arr.
Proof.
intros M H Fit Count N Run;destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&u&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Count in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdU st u _ val(proj1 M)eq_refl Call)as(h&Hp&_&_& -> &Mem&_)end.
change(Yo s h)in Hp;unfold Yo in Hp,H;rewrite H in Hp;injection Hp as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in Tail end.
assert(Ce:Ya en(strlit "count")(n2w n))by(apply Yat;[discriminate|exact Count]).
pose proof(Yby6 en last ret arr n(YQ _ _ _ _ Call M) (YaS _ _ _)Ce Fit N Tail)as W.
intros a L;change(memory last a=memory s a);rewrite W by exact L;exact(f_equal(fun mem=>mem a)Mem).
Qed.
End QaGN.
Module QaGO.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGN.
Definition Yby8:=match Ybxe with Seq g _=>g|_=>panLang.Skip end.
Definition Yby9:=match Ybxe with Seq _ p=>p|_=>panLang.Skip end.
Lemma YbyA:prefix_target Ybxk[]Yby9=Some Ybxj.
Proof. reflexivity. Qed.
Theorem YbyB {F}(start s t:state 64 F)ret arr:mapped start ->mapped s ->reached QG.entry_call start Ybxe s ->Yo s arr ->8<=w2n arr<=w2n Yz ->evaluate(Ybxe,s)=(Some(panSem.Return ret),t) ->Ybxp s t arr.
Proof.
intros Ms M Site H Fit Run;pose proof(proj1 Ms)as Cs;change(evaluate(Seq Yby8 Yby9,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yby8,s))as[r u]eqn:G in Run.
pose proof(Ydq _(Ytn 3)Yby8 eq_refl s u r(proj1 M)G)as MG.
destruct r as[r|]in G,MG,Run.
{ injection Run as _<-;intros a _;exact(f_equal(fun obs=>fst obs a)MG). }
assert(Su:reached QG.entry_call start Yby9 u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ G)]).
destruct(YgK _ _ _ _ YbyA _ _ _ _ _ Su Run)as(b&last&P&At&_&Body).
destruct(YfJ _ _ _ _ _ P)as(pre&Cut&Before).
pose proof(YQ _ _ _ _ G M)as Mu.
pose proof(Ydq _(Ytn 3) (before_mark Ybxk Yby9)eq_refl u pre _(proj1 Mu)Cut)as Clean.
assert(B:Yy b=Yy s)by(exact(eq_trans(eq_sym Before)(eq_trans Clean MG))).
assert(Hb:Yo b arr)by(unfold Yo;rewrite(f_equal snd B:globals b=globals s);exact H).
destruct(Ybxm start b Cs At)as(cnt&Count&Limit).
rewrite<-(n2w_w2n cnt)in Count.
assert(Mb:mapped b)by exact(path_mapped _ _ _ _ Ms At).
pose proof(Yby7 b last ret arr(w2n cnt)Mb Hb Fit Count Limit Body)as W.
destruct(YrC _ _ _ _ _ P _ _ Body)as(z&R&Out);rewrite Run in R;injection R as<-.
intros a L;rewrite(f_equal fst Out:memory t=memory last),W by exact L;exact(f_equal(fun obs=>fst obs a)B).
Qed.
End QaGO.
Module QaGP.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy.
Definition YbyC(p:prog 64):=match p with Seq(panLang.Store(Op Add[Var Local k;panLang.Const off])(Var Local src))_=>bool_decide(k=strlit "pl") &&(w2n off=?0)&&bool_decide(src=strlit "p")|_=>false end.
Definition YbyD:=marked_tail YbyC decoder.
End QaGP.
Module QYg.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Lemma YbyE {F}(s t:state 64 F)r b:code s=Yh ->Ya s(strlit "b")b ->b<>n2w 0 ->evaluate(Yi guestFn_udivmod,s)=(r,t) ->Yy t=Yy s.
Proof.
intros C B NZ E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yb4v,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb4v Yi guestFn_udivmod body evaluate_body eval];rewrite B.
cbn[word_cmp ValWord];rewrite(bool_decide_eq_false_2(b=n2w 0)NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(Yf7 no_reads Yhb(Seq Yb4w Yb4u)eq_refl s t r C E).
Qed.
Lemma YbyF {F}:@Y3U F(Yi guestFn_ssz_check_offsets).
Proof. apply(Ydq _(Ytn 3)_);vm_compute;reflexivity. Qed.
Definition YbyG:=match Yi guestFn_ssz_fixed_list_count with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Theorem YbyH {F}(s t:state 64 F)ret size:code s=Yh ->Ya s(strlit "sz")size ->size<>n2w 0 ->evaluate(Yi guestFn_ssz_fixed_list_count,s)=(Some(panSem.Return ret),t) ->Yy t=Yy s.
Proof.
intros C Size Nonzero E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Body&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args;destruct(FLOOKUP(locals s)(strlit "len"))as[v|]eqn:L in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of Body with evaluate(_,?entry)=_=>pose proof(YbyE entry z _ size C eq_refl Nonzero Body)as D end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(Ydq _(Ytn 3)YbyG eq_refl st last _(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)Tail)as Rem end.
exact(eq_trans Rem D).
Qed.
End QYg.
Module QaGQ.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGO QaGP QYg QiO Qgy.
Definition YbyI {F}(s:state 64 F)(keys:list mlstring):=forall k,List.In k keys ->forall v,FLOOKUP(locals s)k=Some v ->exists w,v=ValWord w.
Definition YbyJ keys(p:prog 64):=forall F(s t:state 64 F)pl scratch,mapped s ->Ya s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n pl ->w2n pl+136<dimword 64 ->YbyI s keys ->evaluate(p,s)=(None,t) ->globals t=globals s/\memory t pl=memory s pl.
Lemma payload_protects_upper keys off e:0<off<136 ->YbyJ keys(panLang.Store(increment(strlit "pl")(n2w off))e).
Proof.
intros O F s t pl scratch M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybl _ _ _ _ Put))|].
eapply(Yr6 s t(increment(strlit "pl")(n2w off))e _(w2n pl+1)M(Ybe _ _ _ _ Pl));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Definition YbyK(off:N):exp 64:=if off=?0 then Var Global(strlit "ssz_offs")else Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w off)].
Lemma payload_scratch_store keys off k:off<32 ->List.In k keys ->YbyJ keys(panLang.Store(YbyK off)(Var Local k)).
Proof.
intros Off InK F s t pl scratch M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybl _ _ _ _ Put))|].
destruct(YtR _ _ _ _ Put)as(v&V);destruct(Words k InK v V)as(w& ->).
assert(D:eval s(YbyK off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold YbyK;destruct(N.eqb_spec off 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn[eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
apply(Yabs _ _ _ _ _ _ D V Put);intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
Lemma payload_readonly keys p:arithmetic_read_only(arithmetic_reader 5)p=true ->YbyJ keys p.
Proof. intros H F s t pl scratch M _ _ _ _ _ E;pose proof(Ydq _(YbV 5)p H s t None(proj1 M)E)as Eq;split;[exact(f_equal snd Eq)|exact(f_equal(fun obs=>fst obs pl)Eq)]. Qed.
Lemma payload_prefix_seq keys x y:(forall k,QaO.framed k x=true) ->YbyJ keys x ->YbyJ keys y ->YbyJ keys(Seq x y).
Proof.
intros Frame X Y F s t pl scratch M P Sc Before Fit W E;destruct(Ya3 _ _ _ _ E)as(u&H&T).
destruct(X F s u pl scratch M P Sc Before Fit W H)as(G&Mem).
assert(L:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intro k;exact(QaO.Ybi k x(Frame k)_ _ _ H Logic.I)).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
assert(Wu:YbyI u keys)by(intros k K v;rewrite L;apply W,K).
destruct(Y F u t pl scratch(YQ _ _ _ _ H M)Pu ltac:(rewrite G;exact Sc)Before Fit Wu T)as(Gt&M2);split;congruence.
Qed.
Lemma payload_prefix_declare keys k sh op args body:k<>strlit "pl" ->YbyJ(k::keys)body ->YbyJ keys(Dec k sh(Op op args)body).
Proof.
intros Diff Inner F s t pl scratch M P Sc Below Fit W E;destruct(YdV _ _ _ _ _ _ E)as(v&u&Ev&Body& ->).
destruct(Yxh s op args v Ev)as(w& ->).
assert(Wb:YbyI(set_var k(ValWord w)s)(k::keys)).
{ intros nm[<-|InK]v V;cbn[locals set_var set_locals]in V;rewrite FLOOKUP_UPDATE in V.
- destruct(decide(k=k))in V;[injection V as<-;exists w;reflexivity|congruence].
- destruct(decide(k=nm))as[->|Ne];[injection V as<-;eauto|exact(W nm InK v V)]. }
exact(Inner F(set_var k(ValWord w)s)u pl scratch M(Yat _ _ _ _ _ Diff P)Sc Below Fit Wb Body).
Qed.
Definition YbyL:=Yfd "txs".
Definition YbyM:=before_mark YbyL YbyD.
Theorem YbyN:YbyJ[]YbyM.
Proof.
repeat first[apply payload_prefix_seq;[intro;reflexivity| |]|apply payload_prefix_declare;[discriminate|]|apply payload_protects_upper;lia|apply(payload_scratch_store _ 0);[lia|cbn;auto]|apply(payload_scratch_store _ 8);[lia|cbn;auto]|apply(payload_scratch_store _ 16);[lia|cbn;auto]|apply(payload_scratch_store _ 24);[lia|cbn;auto]|apply payload_readonly;vm_compute;reflexivity].
Qed.
End QaGQ.
Module QaGR.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGO QaGP QYg QiO Qgy.
Definition YbyO(p:prog 64):=forall F(s t:state 64 F)pl ret,mapped s ->Ya s(strlit "pl")pl ->w2n pl+136<dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\memory t pl=memory s pl.
Lemma payload_return_base:YbyO(panLang.Return(loc "pl")).
Proof. intros F s t pl ret M P Fit E;pose proof(Yt3 _ _ _ _ E)as V;change(FLOOKUP(locals s)(strlit "pl")=Some ret)in V;rewrite P in V;injection V as<-;apply YLk in E;subst;auto. Qed.
Lemma payload_upper_step {F} off e(s t:state 64 F)pl:mapped s ->Ya s(strlit "pl")pl ->0<off<136 ->w2n pl+136<dimword 64 ->evaluate(panLang.Store(increment(strlit "pl")(n2w off))e,s)=(None,t) ->Ya t(strlit "pl")pl/\memory t pl=memory s pl.
Proof.
intros M P O Fit Put;split;[unfold Ya;rewrite(proj1(Ybl _ _ _ _ Put));exact P|].
apply(Yr6 s t(increment(strlit "pl")(n2w off))e _(w2n pl+1)M(Ybe _ _ _ _ P));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Lemma payload_upper_cons off e p:0<off<136 ->YbyO p ->YbyO(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)p).
Proof.
intros Off Tail F s t pl ret M P Fit E;destruct(YcO _ _ _ _ _ _ E)as(u&Put&End).
destruct(payload_upper_step off e s u pl M P Off Fit Put)as(Pu&W).
destruct(Tail F u t pl ret(YQ _ _ _ _ Put M)Pu Fit End);split;congruence.
Qed.
Definition YbyP:=match find_binding(strlit "nwd")(Yi guestFn_decode_payload)with Some(DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Example installed_payload_upper:YbyO YbyP.
Proof. repeat first[apply payload_upper_cons;[lia|]|apply payload_return_base]. Qed.
Definition YbyQ:=match find_binding(strlit "txs")(Yi guestFn_decode_payload)with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Lemma YbyR:YbyO YbyQ.
Proof.
intros F s t pl ret M P Fit E;destruct(YcO _ _ _ _ _ _ E)as(u&Put&Rest);destruct(YcO _ _ _ _ _ _ Rest)as(v&Put2&Bind).
destruct(payload_upper_step 32 _ s u pl M P ltac:(lia)Fit Put)as(Pu&Wu);pose proof(YQ _ _ _ _ Put M)as Mu.
destruct(payload_upper_step 40 _ u v pl Mu Pu ltac:(lia)Fit Put2)as(Pv&Wv);pose proof(YQ _ _ _ _ Put2 Mu)as Mv.
destruct(Ybb _ _ _ _ _ _ _ _ Bind)as(vs&pc&ls&rt&val&z&last&Args&Look&Body&Tail& ->).
assert(Fn:FLOOKUP Yh(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yi guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP]in Args;let e:=match type of Args with context[eval v ?e]=>e end in destruct(eval v e)as[x|]eqn:X in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(YbyH st z val(n2w 44) (proj1 Mv)eq_refl ltac:(discriminate)Body)as MG end.
set(bound:=set_var(strlit "nwd")val(set_locals(locals v)z)).
change(evaluate(YbyP,bound)=(Some(panSem.Return ret),last))in Tail.
assert(Mb:mapped bound)by exact(YQ _ _ _ _ Body Mv).
assert(Pb:Ya bound(strlit "pl")pl)by(apply Yat;[discriminate|exact Pv]).
destruct(installed_payload_upper F bound last pl ret Mb Pb Fit Tail)as(Eq&W).
split;[exact Eq|change(memory last pl=memory s pl);rewrite W;change(memory z pl=memory s pl);rewrite(f_equal fst MG:memory z=memory v);congruence].
Qed.
End QaGR.
Module QaGS.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO.
Definition YbyS:=match find_binding(strlit "txs")(Yi guestFn_decode_payload)with Some p=>p|_=>panLang.Skip end.
Example payload_split_point:prefix_target YbyL[strlit "pl"]YbyD=Some YbyS.
Proof. reflexivity. Qed.
Theorem YbyT {F}(start s t:state 64 F)pl scratch hp ret:mapped start ->reached QG.entry_call start YbyD s ->Ya s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n pl ->Yo s hp ->w2n pl+136<=w2n hp ->w2n hp<=w2n Yz ->evaluate(YbyD,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\memory t pl=memory s pl.
Proof.
intros M Site Pl Sc Below H Room Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgK _ _ _ _ payload_split_point _ _ _ _ _ Site E)as(b&last&Path&R&Slots&Run).
destruct(YfJ _ _ _ _ _ Path)as(pre&Cut&Data).
assert(Small:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YbyN F s pre pl scratch Ms Pl Sc Below Small ltac:(intros k Bad;contradiction)Cut)as(G&W).
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl;change(memory pre=memory b)in Mem;change(globals pre=globals b)in Gl.
assert(Hb:Yo b hp)by(unfold Yo;rewrite<-Gl,G;exact H).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Pl).
pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(Yyx _ _ _ _ _ _ _ _ _ _ R Run)as(vs&pc&ls&rt&val&z&last2&Args&Look&Visit&Call&Rc&Body).
assert(Fn:FLOOKUP Yh(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(Ybxe,Comb[One;One])))by(vm_compute;reflexivity).
rewrite(proj1 Mb)in Look;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as Eq;subst pc.
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YbyB start st z val hp M Mb Visit Hb ltac:(lia)Call pl ltac:(lia))as Keep end.
lazymatch type of Body with evaluate(_,?bound)=_=>assert(P:Ya bound(strlit "pl")pl)by(apply Yat;[discriminate|exact Pb]);destruct(YbyR F bound last2 pl ret(path_mapped _ _ _ _ M Rc)P Small Body)as(Out&End)end.
destruct(YrC _ _ _ _ _ Path _ _ Run)as(final&Run2&D);rewrite E in Run2;injection Run2 as<-.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs2&pc2&ls2&rt2&v2&z2&last3&Args2&Look2&Call2&Body2& ->).
rewrite Args in Args2;injection Args2 as<-;rewrite(proj1 Mb),Look in Look2;injection Look2 as<- <- <-.
rewrite Call in Call2;injection Call2 as<- <-;rewrite Body in Body2;injection Body2 as<-.
split;[exact Out|pose proof(f_equal fst D)as Dt;change(memory t=memory last2)in Dt;rewrite Dt;rewrite End;change(memory z pl=memory s pl);rewrite Keep;change(memory b pl=memory s pl);rewrite<-Mem;exact W].
Qed.
End QaGS.
Module QaGT.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QYg QiO Qgy QaGS QaGP QaGO.
Theorem YbyU {F}(start s t:state 64 F)raw pl scratch ret:mapped start ->reached QG.entry_call start(Yi guestFn_decode_payload)s ->Ya s(strlit "p")raw ->Yo s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n pl ->w2n pl<=w2n Yz ->evaluate(Yi guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\memory t pl=panSem.Word raw.
Proof.
intros M Site P Hp Sc Below Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(tail:=match Yi guestFn_decode_payload with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq YbxU tail,s)=(Some(panSem.Return ret),t))in E.
destruct(YaD YbxU tail s t ret eq_refl E)as(a&Gate&Rest).
pose proof(Ydq _(Ytn 3)YbxU eq_refl s a _(proj1 Ms)Gate)as Data.
assert(Sa:reached QG.entry_call start tail a)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Gate)]).
destruct(Yyx _ _ _ _ _ _ _ _ _ _ Sa Rest)as(vs&pc&ls&rt&val&z&end_&Args&Look&Visit&Alloc&Bound&Stores).
injection Args as<-;pose proof(YQ _ _ _ _ Gate Ms)as Ma.
unfold lookup_code in Look;rewrite(proj1 Ma),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdU st z(n2w 136)val(proj1 Ma)eq_refl Alloc)as(h&Ptr&Room&Lim& -> &Mem&G)end.
change(Yo a h)in Ptr;unfold Yo in Ptr,Hp;rewrite(f_equal snd Data:globals a=globals s),Hp in Ptr;injection Ptr as<-.
specialize(Room Fit);change(w2n pl+136<=w2n(Yab pl(n2w 136)))in Room.
lazymatch type of Stores with evaluate(_,?st)=_=>set(b:=st)in Stores,Bound end.
assert(Pl:Ya b(strlit "pl")pl)by apply YaS.
assert(Raw:Ya b(strlit "p")raw)by(apply Yat;[discriminate|change(Ya a(strlit "p")raw);unfold Ya;rewrite(QaO.Ybi(strlit "p")YbxU eq_refl _ _ _ Gate Logic.I);exact P]).
destruct(YcO _ _ _ _ _ _ Stores)as(u&Put&End).
pose proof(Ybe b(strlit "pl")pl(n2w 0)Pl)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbK b u _(loc "p")pl raw Dest Raw Put)as(_&Cell&_).
destruct(Ybl _ _ _ _ Put)as(L&G2).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact Pl).
assert(Gu:globals u=globals s|+ (strlit "heap_ptr",ValWord(Yab pl(n2w 136))))by(rewrite G2;change(globals b)with(globals z);rewrite G;change(globals a|+ (strlit "heap_ptr",ValWord(Yab pl(n2w 136)))=globals s|+ (strlit "heap_ptr",ValWord(Yab pl(n2w 136))));rewrite(f_equal snd Data:globals a=globals s);reflexivity).
assert(Su:reached QG.entry_call start YbyD u)by(eapply reached_child;[exact Bound|exact(seq_right_run _ _ _ _ Put)]).
destruct(YbyT start u end_ pl scratch(Yab pl(n2w 136))ret M Su Pu ltac:(rewrite Gu,FLOOKUP_UPDATE;exact Sc)Below ltac:(unfold Yo;rewrite Gu,FLOOKUP_UPDATE;reflexivity)Room Lim End)as(Rv&W).
destruct(Ybb _ _ _ _ _ _ _ _ Rest)as(args2&body2&loc2&sh2&val2&end2&final&Args2&Look2&Call2&Tail2& ->).
injection Args2 as<-;unfold lookup_code in Look2;rewrite(proj1 Ma),Yew in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst body2 loc2 sh2|discriminate Look2].
rewrite Alloc in Call2;injection Call2 as<- <-;unfold b in Stores;rewrite Stores in Tail2;injection Tail2 as<-;split;[exact Rv|change(memory end_ pl=panSem.Word raw);rewrite W;exact Cell].
Qed.
End QaGT.
Module QaGU.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO Qa00 QRm.
Lemma YbyV {F}(s t:state 64 F)g err:code s=Yh ->evaluate(If g(discard "ssz_fail" [panLang.Const err])panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intros C G;rewrite evaluate_eqn in G;cbn[evaluate_body]in G.
destruct(eval s g)as[[[w]| | ]|]eqn:Test in G;try discriminate G.
destruct(decide(w=n2w 0))as[->|NZ];[exact Test|].
rewrite(bool_decide_eq_false_2 _ NZ)in G.
destruct(YbE _ _ _ _ _ G Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Body&_).
assert(Fn:FLOOKUP Yh(strlit "ssz_fail")=Some([(strlit "code",One)],(Yi guestFn_ssz_fail,One)))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
exfalso;eapply YbxT;exact Body.
Qed.
Lemma YbyW {F}(s t:state 64 F)offs fixed ret:code s=Yh ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->evaluate(Ya2b,s)=(Some(panSem.Return ret),t) ->memory s offs=panSem.Word fixed.
Proof.
intros C O Fv E.
set(g:=Cmp NotEqual(panLang.Load One(loc "offs"))(loc "fixed"):exp 64).
change(evaluate(Seq(If g(discard "ssz_fail"[panLang.Const(n2w 12)])panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaD(If g(discard "ssz_fail"[panLang.Const(n2w 12)])panLang.Skip)_ _ _ _ eq_refl E)as(u&Gate&_).
pose proof(YbyV _ _ _ _ C Gate)as Test.
destruct(eval s(panLang.Load One(loc "offs")))as[[[w]| | ]|]eqn:Read.
2-4:change(match eval s(panLang.Load One(loc "offs"))with Some(Val(Word w))=>match eval s(loc "fixed")with Some(Val(Word y))=>Some(ValWord(if word_cmp NotEqual w y then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(ValWord(n2w 0:word 64)))in Test;rewrite Read in Test;discriminate Test.
- pose proof(Yauh s _ _ _ Read Test)as Eq;change(Ya s(strlit "fixed")w)in Eq;unfold Ya in Eq,Fv;rewrite Fv in Eq;injection Eq as<-.
exact(Yme s(loc "offs")offs fixed O Read).
Qed.
Import Qir Qay.
Definition YbyX:=While(Cmp Less(loc "i")(loc "n"))Y51.
Theorem YbyY {F}(s t:state 64 F)offs fixed n ret:code s=Yh ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "n")n ->n<>n2w 0 ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->memory s offs=panSem.Word fixed.
Proof.
intros C O Fix N NZ E.
change(evaluate(Seq Ya2a(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YbyX Ya2b)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:evaluate(Ya2a,s)=(None,s)).
{ change(evaluate(If(Cmp Equal(loc "n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip,s)=(None,s));rewrite evaluate_eqn;cbn[evaluate_body eval loc];rewrite N;cbn[word_cmp ValWord];rewrite(bool_decide_eq_false_2 _ NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite G in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&Init&Run&_).
set(en:=set_var(strlit "i")v s)in Run.
assert(No:@YaMh F(fun _=>False)YbyX)by(apply YaMi;intros a b w R;exact(Yun Y51 eq_refl _ _ _ R)).
destruct(Ydv _ _ _ _ _ No Run)as(u&Loop&Tail).
assert(Cu:code u=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C)).
assert(Still:forall k,QaO.framed k YbyX=true ->FLOOKUP(locals u)k=FLOOKUP(locals en)k)by(intros k Q;exact(QaO.Ybi _ _ Q _ _ _ Loop Logic.I)).
assert(Ou:Ya u(strlit "offs")offs)by(unfold Ya;rewrite Still by reflexivity;apply Yat;[discriminate|exact O]).
assert(Fu:Ya u(strlit "fixed")fixed)by(unfold Ya;rewrite Still by reflexivity;apply Yat;[discriminate|exact Fix]).
pose proof(YbyW _ _ _ _ _ Cu Ou Fu Tail)as Cell.
pose proof(Ydq _(YbV 3)YbyX eq_refl en u _ C Loop)as Data.
rewrite(f_equal fst Data:memory u=memory s)in Cell;exact Cell.
Qed.
End QaGU.
Module QaGV.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO Qa00 QRm QaGU.
Definition YbyZ:exp 64:=Cmp NotEqual(panLang.Const(n2w 0))(Op Or[Cmp Lower(loc "o")(loc "fixed");Cmp Lower(loc "len")(loc "o")]).
Lemma Ybya {F}(s:state 64 F)o fixed len:Ya s(strlit "o")o ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->eval s YbyZ=Some(ValWord(n2w 0)) ->w2n fixed<=w2n o<=w2n len.
Proof.
intros O Fix L Test;cbn[YbyZ loc eval extra.OPT_MMAP]in Test;rewrite O,Fix,L in Test;cbn[ValWord word_cmp]in Test;rewrite !word_lo_w2n in Test.
destruct(N.ltb_spec(w2n o)(w2n fixed)),(N.ltb_spec(w2n len)(w2n o));try discriminate Test;lia.
Qed.
Definition Ybyb:=match Y51 with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem Ybyc {F}(s t:state 64 F)offs i fixed len:code s=Yh ->Ya s(strlit "offs")offs ->Ya s(strlit "i")i ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->evaluate(Y51,s)=(None,t) ->exists o,memory s(Ygr offs i 8)=panSem.Word o/\w2n fixed<=w2n o<=w2n len.
Proof.
intros C O I Fix L E.
change(evaluate(Dec(strlit "o")One(panLang.Load One(indexed_address(strlit "offs")(strlit "i")8))(Seq(If YbyZ(discard "ssz_fail"[panLang.Const(n2w 10)])panLang.Skip)Ybyb),s)=(None,t))in E.
destruct(YdV _ _ _ _ _ _ E)as(v&last&Read&Run&_).
destruct(Yg4 _ _ _ Read)as(o& ->);pose proof(YuA _ _ _ _ _ 8 O I)as Addr.
destruct(Ya3 _ _ _ _ Run)as(u&Gate&_).
set(en:=set_var(strlit "o")(ValWord o)s)in Gate.
pose proof(YbyV en u YbyZ(n2w 10)C Gate)as Good.
assert(Fen:Ya en(strlit "fixed")fixed)by(apply Yat;[discriminate|exact Fix]).
assert(Len:Ya en(strlit "len")len)by(apply Yat;[discriminate|exact L]).
exists o;split;[exact(Yme _ _ _ _ Addr Read)|exact(Ybya en o fixed len ltac:(apply YaS)Fen Len Good)].
Qed.
End QaGV.
Module QaGW.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO Qa00 QRm QaGU QaGV Qir Qay.
Lemma Ybyd {F}(s:state 64 F)j n:Ya s(strlit "i")(n2w j) ->Ya s(strlit "n")(n2w n) ->j<=n ->n<1073741824 ->eval s(Cmp Less(loc "i")(loc "n"))=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I C Le Small;cbn[loc eval];rewrite I,C;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Definition Ybye {F}(s:state 64 F) (offs fixed len:word 64)k:=exists o,memory s(Ygr offs(n2w k)8)=panSem.Word o/\w2n fixed<=w2n o<=w2n len.
Theorem Ybyf {F} offs fixed len n k:forall j(s t:state 64 F),code s=Yh ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w j) ->j<=k<n ->n<1073741824 ->evaluate(YbyX,s)=(None,t) ->Ybye s offs fixed len k.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t C O Fix L N I Bounds Small Run.
unfold YbyX in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybyd s j n I N ltac:(lia)Small),(proj2(N.ltb_lt j n)ltac:(lia))in Run.
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y51,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(Yun Y51 eq_refl _ _ _ Row)as Flow;destruct r;try discriminate Run;contradiction. }
destruct(N.eq_dec j k)as[->|Later];[exact(Ybyc(dec_clock s)u offs(n2w k)fixed len C O I Fix L Row)|].
assert(Stay:forall key,QaO.framed key Y51=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key)by(intros key Q;exact(QaO.Ybi _ _ Q _ _ _ Row Logic.I)).
assert(Id:Ya u(strlit "i")(n2w(j+1)))by(pose proof(YhO(strlit "i")Y51 1 eq_refl(dec_clock s)_ I)as Inc;rewrite Row,word_add_n2w in Inc;exact Inc).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
assert(Cu:code u=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)).
assert(Transfer:forall key w,QaO.framed key Y51=true ->Ya s key w ->Ya u key w)by(intros key w Frame;unfold Ya;rewrite(Stay key Frame);auto).
destruct(IH(clock u)ltac:(lia) (j+1)u eq_refl t Cu(Transfer(strlit "offs")_ eq_refl O) (Transfer(strlit "fixed")_ eq_refl Fix) (Transfer(strlit "len")_ eq_refl L) (Transfer(strlit "n")_ eq_refl N)Id ltac:(lia)Small Run)as(o&Read&Range).
pose proof(Ydq _(YbV 3)Y51 eq_refl(dec_clock s)u _ C Row)as D;exists o;split;[rewrite<-(f_equal fst D:memory u=memory s);exact Read|exact Range].
Qed.
End QaGW.
Module QaGX.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO Qa00 QRm QaGU QaGV Qir Qay QaGW.
Theorem Ybyg {F}(s t:state 64 F)offs fixed len n k ret:code s=Yh ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w n) ->k<n ->n<1073741824 ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->Ybye s offs fixed len k.
Proof.
intros C O Fix L N K Small E.
assert(NZ:(n2w n:word 64)<>n2w 0)by(intro Eq;apply(f_equal w2n)in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(n<18446744073709551616);lia);change(n=0)in Eq;lia).
change(evaluate(Seq Ya2a(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YbyX Ya2b)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:evaluate(Ya2a,s)=(None,s)).
{ change(evaluate(If(Cmp Equal(loc "n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip,s)=(None,s));rewrite evaluate_eqn;cbn[evaluate_body eval loc];rewrite N;cbn[word_cmp ValWord];rewrite(bool_decide_eq_false_2 _ NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite G in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&Init&Run&_).
set(en:=set_var(strlit "i")v s)in Run.
assert(No:@YaMh F(fun _=>False)YbyX)by(apply YaMi;intros a b w R;exact(Yun Y51 eq_refl _ _ _ R)).
destruct(Ydv _ _ _ _ _ No Run)as(u&Loop&Tail).
injection Init as<-.
assert(Pass:forall key w,key<>strlit "i" ->Ya s key w ->Ya(set_var(strlit "i")(ValWord(n2w 0))s)key w)by(intros key w Ne H;apply Yat;congruence).
exact(Ybyf offs fixed len n k 0 en u C(Pass(strlit "offs")offs ltac:(discriminate)O) (Pass(strlit "fixed")fixed ltac:(discriminate)Fix) (Pass(strlit "len")len ltac:(discriminate)L) (Pass(strlit "n") (n2w n)ltac:(discriminate)N)ltac:(apply YaS)ltac:(lia)Small Loop).
Qed.
Theorem Ybyh {F}(s t:state 64 F)offs fixed len n ret(base high:word 64):code s=Yh ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w n) ->1<n<1073741824 ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->w2n base+w2n len<=w2n high ->exists lo hi,memory s offs=panSem.Word lo/\memory s(offs+n2w 8)%w=panSem.Word hi/\lo=fixed/\
w2n(base+lo)%w+w2n(hi-lo)%w<=w2n high.
Proof.
intros C O Fix L N Count E Fit.
assert(NZ:(n2w n:word 64)<>n2w 0)by(intro Eq;apply(f_equal w2n)in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(n<18446744073709551616);lia);change(n=0)in Eq;lia).
pose proof(YbyY s t offs fixed(n2w n)ret C O Fix N NZ E)as First.
destruct(Ybyg s t offs fixed len n 1 ret C O Fix L N ltac:(lia)ltac:(lia)E)as(hi&Read&Range).
exists fixed,hi;split;[exact First|];split;[exact Read|];split;[reflexivity|].
rewrite word_sub_w2n by(apply WORD_LS;lia);unfold word_add;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt high);lia);lia.
Qed.
End QaGX.
Module QaGY.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO Qa00 QRm QaGU QaGV Qir Qay QaGW QaGX.
Theorem Ybyi {F}(s t:state 64 F)args offs fixed len n(base high:word 64):code s=Yh ->extra.OPT_MMAP(eval s)args=Some[ValWord offs;ValWord(n2w n);ValWord fixed;ValWord len] ->1<n<1073741824 ->evaluate(discard "ssz_check_offsets" args,s)=(None,t) ->w2n base+w2n len<=w2n high ->exists hi,memory t offs=panSem.Word fixed/\memory t(offs+n2w 8)%w=panSem.Word hi/\w2n(base+fixed)%w+w2n(hi-fixed)%w<=w2n high.
Proof.
intros C A Count Run Fit;destruct(YbE _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Call&_& ->).
rewrite A in Args;injection Args as<-;unfold lookup_code in Look;rewrite C,offsets_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls sh|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct(Ybyh en z offs fixed len n val base high C eq_refl eq_refl eq_refl eq_refl Count Call Fit)as(lo&hi&First&Second& -> &Bound).
pose proof(YbyF en z _ C Call)as Data;exists hi;change(memory z offs=panSem.Word fixed/\memory z(offs+n2w 8)%w=panSem.Word hi/\w2n(base+fixed)%w+w2n(hi-fixed)%w<=w2n high);rewrite(f_equal fst Data:memory z=memory en);tauto.
Qed.
End QaGY.
Module QaGZ.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT.
Definition Ybyj:list(exp 64):=[Op Add[loc "np";loc "o_pl"];Op Sub[loc "o_vh";loc "o_pl"]].
Definition Ybyk:=panLang.Store(increment(strlit "si")(n2w 0))(loc "pl").
Definition Ybyl:=match find_binding(strlit "pl")(Yi guestFn_decode_stateless_input)with Some(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition YWF:=DecCall(strlit "pl")One(strlit "decode_payload")Ybyj(Seq Ybyk Ybyl).
End QaGZ.
Module QaGa.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ.
Definition Ybym:=match prefix_target(fun p=>match p with Dec k _ _ _=>bool_decide(k=strlit "o_rq")|_=>false end) [] (Yi guestFn_decode_stateless_input)with Some(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition Ybyn:=before_mark(Yfd "pl")Ybym.
Definition Ybyo off key:=panLang.Store(YbyK off)(Var Local key).
Definition Ybyp:=discard "ssz_check_offsets"[Var Global(strlit "ssz_offs");panLang.Const(n2w 3);panLang.Const(n2w 44);loc "nlen"].
Lemma Ybyq:Ybyn=Seq(Ybyo 0(strlit "o_pl"))(Seq(Ybyo 8(strlit "o_vh"))(Seq(Ybyo 16(strlit "o_rq"))(Seq Ybyp panLang.Skip))).
Proof. reflexivity. Qed.
Lemma Ybyr {F}(s t:state 64 F)off key scratch w:FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s key w ->evaluate(Ybyo off key,s)=(None,t) ->locals t=locals s/\globals t=globals s/\memory t(scratch+n2w off)%w=panSem.Word w/\
(forall a,a<>(scratch+n2w off)%w ->memory t a=memory s a).
Proof.
intros Sc V Put;assert(A:eval s(YbyK off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold YbyK;destruct(N.eqb_spec off 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn[eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Ybl _ _ _ _ Put)as(L&G);destruct(YbK s t _(Var Local key)_ _ A V Put)as(_&Read&Other);tauto.
Qed.
Theorem Ybys {F}(s t:state 64 F)scratch lo hi rq n base(limit:word 64):code s=Yh ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "o_pl")lo ->Ya s(strlit "o_vh")hi ->Ya s(strlit "o_rq")rq ->Ya s(strlit "nlen")n ->w2n scratch+16<dimword 64 ->w2n base+w2n n<=w2n limit ->evaluate(Ybyn,s)=(None,t) ->lo=n2w 44/\w2n(base+lo)%w+w2n(hi-lo)%w<=w2n limit.
Proof.
intros C Sc Lo Hi Rq Len Room Fits E;rewrite Ybyq in E.
destruct(Ya3 _ _ _ _ E)as(a&S0&T0);destruct(Ya3 _ _ _ _ T0)as(b&S1&T1);destruct(Ya3 _ _ _ _ T1)as(c&S2&T2);destruct(Ya3 _ _ _ _ T2)as(d&Check&_).
destruct(Ybyr _ _ _ _ _ _ Sc Lo S0)as(La&Ga&Wa&_);rewrite(proj1 WORD_ADD_0)in Wa.
destruct(Ybyr a b 8(strlit "o_vh")scratch hi ltac:(rewrite Ga;exact Sc)ltac:(unfold Ya;rewrite La;exact Hi)S1)as(Lb&Gb&Wb&B).
destruct(Ybyr b c 16(strlit "o_rq")scratch rq ltac:(rewrite Gb,Ga;exact Sc)ltac:(unfold Ya;rewrite Lb,La;exact Rq)S2)as(Lc&Gc&Wc&D).
assert(A8:w2n(scratch+n2w 8)%w=w2n scratch+8)by(apply Yq;lia).
assert(A16:w2n(scratch+n2w 16)%w=w2n scratch+16)by(apply Yq;lia).
assert(R0:memory c scratch=panSem.Word lo)by(rewrite D,B by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Wa).
assert(R8:memory c(scratch+n2w 8)%w=panSem.Word hi)by(rewrite D by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Wb).
assert(Cc:code c=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ S2),(evaluate_code_invariant _ _ _ _ S1),(evaluate_code_invariant _ _ _ _ S0);exact C).
assert(Args:extra.OPT_MMAP(eval c)[Var Global(strlit "ssz_offs");panLang.Const(n2w 3);panLang.Const(n2w 44);loc "nlen"]=Some[ValWord scratch;ValWord(n2w 3);ValWord(n2w 44);ValWord n])by(cbn[extra.OPT_MMAP eval loc];rewrite Gc,Gb,Ga,Sc,Lc,Lb,La,Len;reflexivity).
destruct(Ybyi c d _ scratch(n2w 44)n 3 base limit Cc Args ltac:(lia)Check Fits)as(vh&X&Y&Bound).
pose proof(Ydq _(YbV 5)Ybyp eq_refl c d _ Cc Check)as Data.
rewrite(f_equal fst Data:memory d=memory c),R0 in X;injection X as ->;rewrite(f_equal fst Data:memory d=memory c),R8 in Y;injection Y as<-;auto.
Qed.
End QaGa.
Module QaGb.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa.
Definition request_keys:=map strlit["si";"np";"o_pl";"o_vh"].
Lemma Ybyt:prefix_target(Yfd "pl")request_keys Ybym=Some YWF.
Proof. reflexivity. Qed.
End QaGb.
Module QaGc.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb.
Definition Y34:=match prefix_target(fun p=>match p with Dec k _ _ _=>bool_decide(k=strlit "o_pl")|_=>false end) [] (Yi guestFn_decode_stateless_input)with Some p=>p|_=>panLang.Skip end.
End QaGc.
Module QaGd.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGc.
Definition Ybyu:=match prefix_target(fun p=>match p with Dec k _ _ _=>bool_decide(k=strlit "np")|_=>false end) [] (Yi guestFn_decode_stateless_input)with Some p=>p|_=>panLang.Skip end.
Definition Ybyv:=If(Cmp Lower(loc "nlen")(panLang.Const(n2w 44)))(discard "ssz_fail"[panLang.Const(n2w 81)])panLang.Skip.
End QaGd.
Module QaGe.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc.
Definition Ybyw:=match find_binding(strlit "si")(Yi guestFn_decode_stateless_input)with Some q=>q|_=>panLang.Skip end.
End QaGe.
Module QaGf.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe.
Definition Ybyx:=Yauk "ssz_check_offsets"(Yi guestFn_decode_stateless_input).
Definition Ybyy:=discard "ssz_check_offsets"[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"].
Definition Ybyz:=match Ybyx with Seq _ q=>q|_=>panLang.Skip end.
End QaGf.
Module QYD.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Local Definition Ybz0:=Yi guestFn_decode_stateless_input.
Fixpoint skip_input_prefix(j:nat)(p:prog 64):prog 64:=match j,p with S k,Seq _ q=>skip_input_prefix k q|_,_=>p end.
Definition YIO j:=skip_input_prefix j Ybz0.
Definition Ybz1 j:=match YIO j with Seq x _=>x|_=>panLang.Skip end.
Lemma YWX {F}(s t:state 64 F)g e:code s=Yh ->evaluate(If g(discard "ssz_fail"[panLang.Const e])panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)) /\t=s.
Proof.
intros C E;pose proof(YbyV s t g e C E)as G;split;[exact G|];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E;auto.
Qed.
End QYD.
Module QaGg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qa1h Qa0i Qa0m Qa01 Qa0l QU QaY Qay Qhm QfN Qad QT QN Qaw.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qia Qag Qqp QZ.
Lemma Ybz2 {F}(s t:state 64 F)ret key:code s=Yh ->evaluate(copy_tail,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C E;exact(Yar key(fun _=>false)(Yb2C key)(copy_tail,s)C eq_refl _ _ E). Qed.
Theorem Ybz3 input base(s t:state 64 HostMemory)ret:code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yz ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(blob,s)=(Some(panSem.Return ret),t) ->let next:=Yab base(n2w(LENGTH input)+n2w 8)%w in
ret=panSem.RStruct[ValWord base;ValWord(n2w(LENGTH input))] /\YzF input<=YaMq/\
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\
w2n base+YzF input+8<=w2n next/\w2n next<=w2n Yz/\
FLOOKUP(globals t)(strlit "ssz_offs")=FLOOKUP(globals s)(strlit "ssz_offs").
Proof.
intros C Hp BaseFit Align Oracle Host Domain E;cbv zeta.
destruct(YaMz input base s t ret C Hp Align Oracle Host Domain E)as(Result&Size&_).
split;[exact Result|];split;[exact Size|].
destruct(returned_decl _ _ _ _ _ _ _ E)as(len&fin& [= <-] &Main& ->).
lazymatch type of Main with evaluate(_,?a)=_=>set(start:=a)in*end.
destruct(Ydv _ _ start fin ret(YaMu _ _ _)Main)as(u&LengthRead&Guard).
assert(D:sh_memaddrs start(n2w(inputStart+8)))by(change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact YaMy).
destruct(YaC7 input Local(strlit "len")start Oracle Host D)as(read&Read& ->).
rewrite evaluate_eqn in LengthRead;cbn[evaluate_body eval lookup_kvar]in LengthRead.
assert(Z:Ya start(strlit "len")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z in LengthRead;change(sh_mem_load Local(strlit "len") (n2w(inputStart+8))0 start=(None,u))in LengthRead;rewrite Read in LengthRead;injection LengthRead as<-.
lazymatch type of Guard with evaluate(_,?a)=_=>set(after:=a)in*end.
apply Y2M in Guard;[destruct Guard as[_ Bind]|exact C].
destruct(Ybb _ _ _ _ _ _ _ _ Bind)as(vs&pc&ls&sh&val&mid&last&Args&L&Run&Tail& ->).
assert(Len:Ya after(strlit "len")(n2w(LENGTH input)))by(unfold after,Ya;cbn[set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(extra.OPT_MMAP(eval after)[increment(strlit "len")(n2w 8)]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite(Ybe after _ _(n2w 8)Len)in Args;injection Args as<-.
unfold lookup_code in L;rewrite(C:code after=Yh),Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a)in*end.
assert(Narg:Ya entry(strlit "n")(n2w(LENGTH input)+n2w 8)%w)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdU entry mid _ _ C Narg Run)as(p&At&Space&Ceiling& -> &_&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in At;rewrite Hp in At;injection At as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Cm:code cont=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)).
assert(Obs:forall key,FLOOKUP(globals last)key=FLOOKUP(globals mid)key)by(intro key;exact(Ybz2 cont last ret key Cm Tail)).
change(w2n(n2w(LENGTH input):word 64)<=134217712)in Size.
specialize(Space BaseFit);rewrite Yq in Space by(change(dimword 64)with 18446744073709551616;lia).
split;[change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord(Yab base(n2w(LENGTH input)+n2w 8)%w)));rewrite Obs,G,FLOOKUP_UPDATE;reflexivity|].
split;[unfold YzF;lia|];split;[exact Ceiling|].
change(FLOOKUP(globals last)(strlit "ssz_offs")=FLOOKUP(globals s)(strlit "ssz_offs"));rewrite Obs,G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QaGg.
Module QaGh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ QZ Qaw Qdd QaC QY QaY QaN QYg QaGR Qzy Q6p QcV Qak QaL Qbc Qaf Qa0.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Ybz4 key size(p:prog 64):=forall F(s t:state 64 F)ptr a ret,mapped s ->Ya s key ptr ->w2n ptr+size<dimword 64 ->w2n a<w2n ptr ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma Ybz5 key size e:Ybz4 key size(panLang.Return e).
Proof. intros F s t ptr a ret M P Fit Before E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as _<-;reflexivity. Qed.
Lemma Ybz6 key size off e q:off<size ->Ybz4 key size q ->Ybz4 key size(Seq(panLang.Store(increment key(n2w off))e)q).
Proof.
intros Off Tail F s t ptr a ret M P Fit Before E;destruct(YcO _ _ _ _ _ _ E)as(u&Put&Run).
assert(Pu:Ya u key ptr)by(unfold Ya;rewrite(proj1(Ybl _ _ _ _ Put));exact P).
rewrite(Tail F u t ptr a ret(YQ _ _ _ _ Put M)Pu Fit Before Run).
apply(Yr6 s u(increment key(n2w off))e _(w2n ptr)M(Ybe _ _ _ _ P));[rewrite Yq by lia;lia|exact Put|exact Before].
Qed.
Lemma Ybz7 key size k sh e q:k<>key ->Ybz4 key size q ->Ybz4 key size(Dec k sh e q).
Proof.
intros Diff Tail F s t ptr a ret M P Fit Before E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&u&_&Run& ->).
exact(Tail F(set_var k v s)u ptr a ret M(Yat _ _ _ _ _ Diff P)Fit Before Run).
Qed.
Lemma Ybz8 key size k e sz lim q:k<>key ->sz<>n2w 0 ->Ybz4 key size q ->Ybz4 key size(DecCall k One(strlit "ssz_fixed_list_count")[e;panLang.Const sz;panLang.Const lim]q).
Proof.
intros Diff NZ Tail F s t ptr a ret M P Fit Before E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(Fn:FLOOKUP Yh(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yi guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP]in Args;destruct(eval s e)as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YbyH st z val sz(proj1 M)eq_refl NZ Call)as Clean end.
lazymatch type of Run with evaluate(_,?st)=_=>pose proof(Tail F st last ptr a ret(YQ _ _ _ _ Call M) (Yat _ _ _ _ _ Diff P)Fit Before Run)as W end.
exact(eq_trans W(f_equal(fun obs=>fst obs a)Clean)).
Qed.
Definition Ybz9:=match find_binding(strlit "rq")(Yi guestFn_decode_requests)with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem YbzA:Ybz4(strlit "rq")80 Ybz9.
Proof. repeat first[apply Ybz7;[discriminate|]|apply Ybz8;[discriminate|discriminate|]|apply Ybz6;[lia|]|apply Ybz5]. Qed.
End QaGh.
Module QaGi.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Qgy QiO.
Definition scratch_index:exp 64:=Op Add[Var Global(strlit "ssz_offs");Panop Mul[loc "i";panLang.Const(n2w 8)]].
Definition scratch_row args:=Seq(panLang.Store scratch_index(Op Or args))(panLang.Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Lemma YbzB {F} args(s t:state 64 F)scratch a j:FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "i")(n2w j) ->w2n scratch+8*j<w2n a ->evaluate(scratch_row args,s)=(None,t) ->memory t a=memory s a/\globals t=globals s/\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros Sc I Before Run;destruct(Ya3 _ _ _ _ Run)as(u&Put&Assign).
assert(Addr:eval s scratch_index=Some(ValWord(scratch+n2w(j*8))%w)).
{ cbn[scratch_index loc eval extra.OPT_MMAP];rewrite Sc,I;change(Some(ValWord(scratch+(n2w j*n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w(j*8))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
destruct(YtR _ _ _ _ Put)as(v&V);destruct(Yxh _ _ _ _ V)as(w& ->).
assert(Diff:a<>(scratch+n2w(j*8))%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt a);lia);lia).
pose proof(Yabs s u _ _ _ _ Addr V Put a Diff)as Safe.
destruct(Ybl _ _ _ _ Put)as(L&G).
assert(Iu:Ya u(strlit "i")(n2w j))by(unfold Ya;rewrite L;exact I).
destruct(YcY _ _ _ _ Assign)as(v&V1& ->);rewrite(Ybe _ _ _ _ Iu),word_add_n2w in V1;injection V1 as<-.
split;[exact Safe|];split;[exact G|apply YaS].
Qed.
Lemma YbzC {F}(s:state 64 F)j n:Ya s(strlit "i")(n2w j) ->j<=n ->n<1073741824 ->eval s(Cmp Less(loc "i")(panLang.Const(n2w n)))=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I Le Small;cbn[loc eval];rewrite I;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem YbzD {F} args n scratch a:forall j(s t:state 64 F),FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "i")(n2w j) ->j<=n ->n<1073741824 ->w2n scratch+8*n<=w2n a ->evaluate(While(Cmp Less(loc "i")(panLang.Const(n2w n)))(scratch_row args),s)=(None,t) ->memory t a=memory s a/\globals t=globals s.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t Sc I J Small Fit Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(YbzC s j n I J Small)in Run.
destruct(N.ltb_spec j n)as[Next|Done]in Run;[|cbn in Run;injection Run as<-;auto].
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(scratch_row args,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfT(scratch_row args)eq_refl _ _ _ Row)as Flow;destruct r;try discriminate Run;contradiction. }
destruct(YbzB args(dec_clock s)u scratch a j Sc I ltac:(lia)Row)as(Mem&G&Iu).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
destruct(IH(clock u)ltac:(lia) (j+1)u eq_refl t ltac:(rewrite G;exact Sc)Iu ltac:(lia)Small Fit Run)as(Mt&Gt).
split;[exact(eq_trans Mt Mem)|exact(eq_trans Gt G)].
Qed.
End QaGi.
Module QaGj.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Qgy QiO.
Import list.
Definition YbzE {F}(s:state 64 F)(ctx:list(mlstring*shape)):=forall k sh,ALOOKUP ctx k=Some sh ->forall v,FLOOKUP(locals s)k=Some v ->shape_of v=sh.
Lemma YbzF {F}(s:state 64 F)ctx k v sh:YbzE s ctx ->shape_of v=sh ->YbzE(set_var k v s)((k,sh)::ctx).
Proof.
intros Prev Shape key expected Look val Read;cbn[ALOOKUP]in Look;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read.
destruct(decide(k=key))as[->|Apart].
- injection Read as<-;injection Look as<-;exact Shape.
- exact(Prev key expected Look val Read).
Qed.
Definition YbzG ctx(e:exp 64):=forall F(s:state 64 F)v,YbzE s ctx ->eval s e=Some v ->exists w,v=Val w.
Lemma YbzH ctx op args:YbzG ctx(Op op args).
Proof. intros F s v _ V;destruct(Yxh _ _ _ _ V)as(w& ->);eexists;reflexivity. Qed.
Lemma YbzI ctx k:ALOOKUP ctx k=Some One ->YbzG ctx(Var Local k).
Proof. intros K F s v T V;pose proof(T k One K v V)as S;destruct v;[eauto|discriminate S|discriminate S]. Qed.
Lemma YbzJ ctx k j:j<2 ->ALOOKUP ctx k=Some(Comb[One;One]) ->YbzG ctx(RField j(Var Local k)).
Proof.
intros J K F s v T V;cbn[eval]in V;destruct(FLOOKUP(locals s)k)as[x|]eqn:X in V;[|discriminate V].
pose proof(T k _ K x X)as Shape;destruct x as[w|vs|nm fs];try discriminate Shape.
destruct vs as[|v0[|v1 vs]];try discriminate Shape;destruct vs;try discriminate Shape;cbn[shape_of MAP]in Shape;injection Shape as S0 S1.
assert(J2:j=0 \/j=1)by lia;destruct J2 as[->| ->];injection V as<-.
- destruct v0;[eauto|discriminate S0|discriminate S0].
- destruct v1;[eauto|discriminate S1|discriminate S1].
Qed.
End QaGj.
Module QaGk.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO.
Definition YbzK name:=YMp name||preserves_key(strlit "heap_ptr")3 name.
Lemma YbzL {F} floor:@YsC(YaJ floor)F YbzK.
Proof.
intros f Test;apply Bool.orb_true_iff in Test as[Alloc|Frame];[exact(YbJD floor f Alloc)|].
intros vs p ls sh Look s t v M(hp&H&Limits)E;exists hp;split;[|exact Limits].
rewrite(Ybx(strlit "heap_ptr")3 f Frame vs p ls sh Look(set_locals ls s)t _(proj1 M)E);exact H.
Qed.
Definition YbzM:=map strlit["trap_with";"udivmod";"ssz_fail";"ssz_check_offsets";"ssz_fixed_list_count";"ssz_split_var_list";"decode_bytes_list";"decode_requests";"decode_payload"].
Definition YbzN:=fold_left Yqn YbzM YbzK.
Lemma decoder_heap_sound {F} floor:@YsC(YaJ floor)F YbzN.
Proof. exact(YoE Yqn(@YsC(YaJ floor)F)
(@YCP(YaJ floor)(YsP floor)F)YbzM YbzK(YbzL floor)). Qed.
End QaGk.
Module QaGl.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO.
Definition YbzO:=match Yi guestFn_decode_bytes_list with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
End QaGl.
Module QaGm.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QYg QiO Qgy QaGS QaGP QaGO QaGh QaGi QYD QaGU Qir Qay.
Definition YbzP:=Yi guestFn_decode_requests.
Definition YbzQ:=match YbzP with Seq g _=>g|_=>panLang.Skip end.
Definition Yh9:=match YbzP with Seq _ q=>q|_=>panLang.Skip end.
Definition request_loop:=match Yh9 with Dec _ _ _(Seq l _)=>l|_=>panLang.Skip end.
Definition YbzR:=match request_loop with While _(Seq(panLang.Store _(Op Or args))_)=>args|_=>[]end.
Definition YbzS:=match Yh9 with Dec _ _ _(Seq _(Seq c _))=>c|_=>panLang.Skip end.
Definition YbzT:=DecCall(strlit "rq")One(strlit "alloc")[panLang.Const(n2w 80)]Ybz9.
Lemma YbzU {F}(s t:state 64 F)ret a hp:mapped s ->Yo s hp ->w2n a<w2n hp ->w2n hp<=w2n Yz ->evaluate(YbzT,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Hp Earlier Fit E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Alloc&Tail& ->).
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z(n2w 80)val(proj1 M)eq_refl Alloc)as(p&Ptr&Room&Cap& -> &Mem&G);pose proof(YQ _ _ _ _ Alloc(M:mapped en))as Mz end.
change(Yo s p)in Ptr;unfold Yo in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-;specialize(Room Fit);change(w2n hp+80<=w2n(Yab hp(n2w 80)))in Room.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(YbzA F en last hp a ret Mz ltac:(apply YaS)ltac:(pose proof(w2n_lt(Yab hp(n2w 80)));lia)Earlier Tail)as W end.
change(memory last a=memory s a);rewrite W;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Theorem YbzV {F}(s t:state 64 F)scratch hp a ret:mapped s ->Yo s hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n a ->w2n a<w2n hp ->w2n hp<=w2n Yz ->evaluate(YbzP,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M H Sc Low Earlier Fit E;destruct(YaD YbzQ Yh9 s t ret eq_refl E)as(b&Gate&Rest).
destruct(YWX s b _ _(proj1 M)Gate)as(_& ->).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v&last&Init&Run& ->);injection Init as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in Run.
assert(No:@YaMh F(fun _=>False)request_loop)by(apply YaMi;intros x y v Run0;exact(Yun(scratch_row YbzR)eq_refl _ _ _ Run0)).
destruct(Ydv request_loop(Seq YbzS YbzT)en last ret No Run)as(u&Scan&Rest2).
destruct(YbzD YbzR 5 scratch a 0 en u Sc ltac:(apply YaS)ltac:(lia)ltac:(lia)Low Scan)as(W&Gu).
pose proof(YQ _ _ _ _ Scan(M:mapped en))as Mu.
destruct(YaD YbzS YbzT u last ret eq_refl Rest2)as(z&Check&Alloc).
pose proof(Ydq _(YbV 4)YbzS eq_refl u z _(proj1 Mu)Check)as Read.
assert(Hz:Yo z hp)by(unfold Yo;rewrite(f_equal snd Read:globals z=globals u),Gu;exact H).
pose proof(YbzU z last ret a hp(YQ _ _ _ _ Check Mu)Hz Earlier Fit Alloc)as Result.
change(memory last a=memory s a);rewrite Result,(f_equal fst Read:memory z=memory u);exact W.
Qed.
End QaGm.
Module QaGn.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QYg QiO Qgy QaGS QaGP QaGO QaGh QaGi QYD QaGU Qir Qay QaGj QaGk QaGl QaGm.
Definition YbzW {F}(s:state 64 F) (si a scratch:word 64)ctx:=Ya s(strlit "si")si/\YbzE s ctx/\
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) /\YaJ(w2n a+8)(globals s).
Definition YbzX first ctx(p:prog 64):=forall F(start s t:state 64 F)si a scratch ret,mapped start ->reached QG.entry_call start p s ->YbzW s si a scratch ctx ->w2n si+96<dimword 64 ->w2n scratch+40<=w2n a ->(w2n a<w2n si+first \/w2n si+96<=w2n a) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma YbzY first ctx e:YbzX first ctx(panLang.Return e).
Proof. intros F start s t si a scratch ret M R L Fit Low Sep E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as _<-;reflexivity. Qed.
Lemma YbzZ {F}(s:state 64 F)si a scratch ctx k v sh:k<>strlit "si" ->shape_of v=sh ->YbzW s si a scratch ctx ->YbzW(set_var k v s)si a scratch((k,sh)::ctx).
Proof. intros Ne Sh(Si&T&Sc&Floor);split;[apply Yat;assumption|];split;[exact(YbzF s ctx k v sh T Sh)|auto]. Qed.
Lemma Ybza first ctx k sh e q:k<>strlit "si" ->YbzX first((k,sh)::ctx)q ->YbzX first ctx(Dec k sh e q).
Proof.
intros Ne Rest F start s t si a scratch ret M R L Fit Low Sep E.
destruct(YDD _ _ _ _ _ _ _ _ _ R E)as(v&last&V&Sh&At&Body).
destruct(returned_decl _ _ _ _ _ _ _ E)as(v2&last2&V2&Body2& ->).
rewrite V in V2;injection V2 as<-;rewrite Body in Body2;injection Body2 as<-.
exact(Rest F start(set_var k v s)last si a scratch ret M At(YbzZ s si a scratch ctx k v sh Ne Sh L)Fit Low Sep Body).
Qed.
Lemma Ybzb {F}(s u:state 64 F)si a scratch ctx:locals u=locals s ->globals u=globals s ->YbzW s si a scratch ctx ->YbzW u si a scratch ctx.
Proof. intros L G;unfold YbzW,Ya,YbzE;rewrite L,G;auto. Qed.
Lemma Ybzc first ctx off e q:first<=off<96 ->YbzG ctx e ->YbzX first ctx q ->YbzX first ctx(Seq(panLang.Store(increment(strlit "si")(n2w off))e)q).
Proof.
intros Off Scalar Rest F start s t si a scratch ret M R L Fit Low Sep E;destruct(YcO _ _ _ _ _ _ E)as(u&Put&Body).
destruct(Ybl _ _ _ _ Put)as(Locs&Globs).
assert(At:reached QG.entry_call start q u)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Put)]).
rewrite(Rest F start u t si a scratch ret M At(Ybzb s u si a scratch ctx Locs Globs L)Fit Low Sep Body).
destruct(YtR _ _ _ _ Put)as(v&V);destruct(Scalar F s v(proj1(proj2 L))V)as(x& ->).
apply(Yabs s u _ _ _ x(Ybe _ _ _ _(proj1 L))V Put);intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
End QaGn.
Module QH2.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QYg QiO Qgy QaGS QaGP QaGO QaGh QaGi QYD QaGU Qir Qay QaGj QaGk QaGl QaGm QaGn.
Definition Ybzd f args:=forall F(start s:state 64 F)vs pc ls rt(z:state 64 F)val a scratch,mapped start ->mapped s ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->reached QG.entry_call start pc(set_locals ls(dec_clock s)) ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->YaJ(w2n a+8)(globals s) ->w2n scratch+40<=w2n a ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->memory z a=memory s a.
Lemma Yr7 {F} k sh f args q root(start s t:state 64 F)ret:reached root start(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh/\reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last) /\t=YcQ s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
assert(Entry:QJ.entry_call s f args b ls rt)by(exists vs;auto).
exists vs,b,ls,rt,v,z,last;split;[reflexivity|];split;[exact L|];split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[congruence|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|];auto.
Qed.
Lemma Ybze first ctx k sh f args q:k<>strlit "si" ->YbzN f=true ->preserves_key(strlit "ssz_offs")6 f=true ->Ybzd f args ->YbzX first((k,sh)::ctx)q ->YbzX first ctx(DecCall k sh f args q).
Proof.
intros Diff KeepsHeap KeepsScratch Preserve Rest F start s t si a scratch ret M R L Fit Low Sep E.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Shape&At&Body& ->).
pose proof(path_mapped _ _ _ _ M R)as Ms;destruct L as(Si&Types&Sc&Floor).
pose proof(Preserve F start s vs pc ls rt z val a scratch M Ms Args Look Visit Sc Floor Low Call)as W.
rewrite(proj1 Ms)in Look.
pose proof(decoder_heap_sound(w2n a+8)f KeepsHeap vs pc ls rt Look(dec_clock s)z val Ms Floor Call)as Fz.
pose proof(Ybx(strlit "ssz_offs")6 f KeepsScratch vs pc ls rt Look(set_locals ls(dec_clock s))z _(proj1 Ms)Call)as Sz.
assert(Base:YbzW(set_locals(locals s)z)si a scratch ctx)by(exact(conj Si(conj Types(conj(eq_trans Sz Sc)Fz)))).
lazymatch type of Body with evaluate(_,?st)=_=>exact(eq_trans(Rest F start st last si a scratch ret M At(YbzZ _ _ _ _ _ _ _ _ Diff Shape Base)Fit Low Sep Body)W)end.
Qed.
End QH2.
Module QaGo.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ QaC Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Ybzf {F}(s t:state 64 F)(arr:word 64):=forall a,w2n a<w2n arr ->memory t a=memory s a.
Lemma Ybzg {F}(s t:state 64 F)k e arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s k(n2w j) ->8<=w2n arr<=w2n Yz ->0<j<1073741824 ->evaluate(panLang.Store(Ybxn k)e,s)=(None,t) ->Ybzf s t arr.
Proof.
intros M A I Range J Run;pose proof(Ybxo s k arr j A I)as Addr.
assert(P:w2n(arr-n2w 8)%w=w2n arr-8)by(rewrite word_sub_w2n by(apply WORD_LS;exact(proj1 Range));reflexivity).
intros a Low;apply(Yr6 s t(Ybxn k)e _(w2n arr)M Addr);[rewrite Yq by(change(w2n Yz)with 2952790016 in Range;change(dimword 64)with 18446744073709551616;lia);lia|exact Run|exact Low].
Qed.
Lemma Ybzh {F}(s t:state 64 F)arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->8<=w2n arr<=w2n Yz ->j<1073741824 ->evaluate(Ybxu,s)=(None,t) ->Ybzf s t arr.
Proof.
intros M A I Fit J E;unfold Ybxu in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(N.eq_dec j 0)as[->|Pos].
- assert(Z:eval s(Cmp Less(panLang.Const(n2w 0))(loc "i"))=Some(ValWord(n2w 0)))by(cbn[eval loc];rewrite I;reflexivity).
rewrite Z in E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;intros a _;reflexivity.
- destruct(eval s(Cmp Less(panLang.Const(n2w 0))(loc "i")))as[[[w]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[exact(Ybzg s t _ _ arr j M A I Fit ltac:(lia)E)|rewrite evaluate_eqn in E;injection E as<-;intros a _;reflexivity].
Qed.
Lemma Ybzi {F}(s t:state 64 F)e arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->w2n arr<=w2n Yz ->j<1073741824 ->evaluate(panLang.Store(indexed_address(strlit "arr")(strlit "i")16)e,s)=(None,t) ->Ybzf s t arr.
Proof.
intros M A I Fit J Run;intros a Low;apply(Yr6 s t(indexed_address(strlit "arr")(strlit "i")16)e _(w2n arr)M(YuA _ _ _ _ _ _ A I));[unfold Ygr;rewrite word_mul_n2w,Yq by(change(w2n Yz)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia);lia|exact Run|exact Low].
Qed.
Theorem Ybzj {F}(s t:state 64 F)arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->8<=w2n arr<=w2n Yz ->j<1073741824 ->evaluate(split_row,s)=(None,t) ->Ybzf s t arr/\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros M A I Fit J Run;pose proof Run as Orig;rewrite Ybxy in Run.
destruct(YdV _ _ _ _ _ _ Run)as(o&last&Ov&Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Ya3 _ _ _ _ Body)as(u&Check&Rest);destruct(Ya3 _ _ _ _ Rest)as(v&Maybe&R);destruct(Ya3 _ _ _ _ R)as(z&Put&Bumps).
assert(Me:mapped en)by exact M.
pose proof(Ydq _(Ytn 3)Ybxw eq_refl en u _(proj1 Me)Check)as Data.
assert(Ae:Ya en(strlit "arr")arr)by(apply Yat;[discriminate|exact A]);assert(Ie:Ya en(strlit "i")(n2w j))by(apply Yat;[discriminate|exact I]).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaO.Ybi _ Ybxw eq_refl _ _ _ Check Logic.I);exact Ae).
assert(Iu:Ya u(strlit "i")(n2w j))by(unfold Ya;rewrite(QaO.Ybi _ Ybxw eq_refl _ _ _ Check Logic.I);exact Ie).
assert(Av:Ya v(strlit "arr")arr)by(unfold Ya;rewrite(QaO.Ybi _ Ybxu eq_refl _ _ _ Maybe Logic.I);exact Au).
assert(Iv:Ya v(strlit "i")(n2w j))by(unfold Ya;rewrite(QaO.Ybi _ Ybxu eq_refl _ _ _ Maybe Logic.I);exact Iu).
pose proof(YQ _ _ _ _ Check Me)as Mu;pose proof(Ybzh u v arr j Mu Au Iu Fit J Maybe)as P.
pose proof(Ybzi v z _ arr j(YQ _ _ _ _ Maybe Mu)Av Iv(proj2 Fit)J Put)as W.
destruct(Ya3 _ _ _ _ Bumps)as(y&Prev&Next);destruct(YcY _ _ _ _ Prev)as(pv&Pv& ->);destruct(YcY _ _ _ _ Next)as(iv&Iv0& ->).
split.
- intros a Low;change(memory z a=memory s a);rewrite W,P by exact Low;pose proof(f_equal fst Data)as D;change(memory u=memory s)in D;rewrite D;reflexivity.
- pose proof(YhO(strlit "i")split_row 1 eq_refl s _ I)as N;rewrite Orig in N;rewrite word_add_n2w in N;exact N.
Qed.
Theorem Ybzk {F} arr n:forall j(s t:state 64 F),mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "count")(n2w n) ->8<=w2n arr<=w2n Yz ->j<=n ->n<1073741824 ->evaluate(While YUu split_row,s)=(None,t) ->Ybzf s t arr.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t M A I C Fit J N Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Yby1 s j n I C J N)in Run.
destruct(N.ltb_spec j n)as[Lt|Done]in Run.
2:{ cbn in Run;injection Run as<-;intros a _;reflexivity. }
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_row,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfT split_row eq_refl _ _ _ Row)as Flow;destruct r;try discriminate;contradiction. }
destruct(Ybzj(dec_clock s)u arr j M A I Fit ltac:(lia)Row)as(W&Id).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaO.Ybi(strlit "arr")split_row eq_refl _ _ _ Row Logic.I);exact A).
assert(Cu:Ya u(strlit "count")(n2w n))by(unfold Ya;rewrite(QaO.Ybi(strlit "count")split_row eq_refl _ _ _ Row Logic.I);exact C).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
pose proof(IH(clock u)ltac:(lia) (j+1)u eq_refl t(YQ _ _ _ _ Row M)Au Id Cu Fit ltac:(lia)N Run)as Rest.
intros a L;exact(eq_trans(Rest a L)(W a L)).
Qed.
End QaGo.
Module QaGp.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition first_offset_test:=match Ybxh with Seq(If g _ _)_=>g|_=>panLang.Const(n2w 0)end.
Lemma Ybzl {F}(s:state 64 F)first:Ya s(strlit "first")first ->eval s first_offset_test=Some(ValWord(n2w 0)) ->0<w2n(word_lsr first 2).
Proof.
intros V G;rewrite w2n_lsr;change(0<w2n first/4).
destruct(N.lt_ge_cases(w2n first)4)as[Small|Enough];[|lia].
assert(Cases:first=n2w 0 \/first=n2w 1 \/first=n2w 2 \/first=n2w 3).
{ rewrite<-(n2w_w2n first)at 1 2 3 4;assert(w2n first=0 \/w2n first=1 \/w2n first=2 \/w2n first=3)by lia;intuition congruence. }
change(eval s(Cmp NotEqual(panLang.Const(n2w 0))(Op Or[Cmp Equal(loc "first")(panLang.Const(n2w 0));Cmp NotEqual(Op And[loc "first";panLang.Const(n2w 3)])(panLang.Const(n2w 0));Cmp Lower(loc "len")(loc "first")]))=Some(ValWord(n2w 0)))in G.
cbn[eval loc extra.OPT_MMAP]in G;rewrite V in G;destruct Cases as[->|[->|[->| ->]]];destruct(FLOOKUP(locals s)(strlit "len"))as[[[len]| | ]|]in G;cbn[ValWord word_cmp]in G;try lazymatch type of G with context[(?a<+ ?b)%w]=>destruct(a<+b)%w in G end;discriminate G.
Qed.
Theorem Ybzm {F}(start last:state 64 F):code start=Yh ->reached QG.entry_call start Ybxj last ->exists count,Ya last(strlit "count")count/\0<w2n count<1073741824.
Proof.
intros C At;destruct(YeG _ _ _ _ _ _ Ybxl C At)as(s&Site&q1&u& [= <-] &D1&q2&v& [= <-] &Guard&q3&w& [= <-] &D2&q4&z& [= <-] &Lim&_& ->).
inversion D1;subst;inversion Guard;subst;inversion D2;subst;inversion Lim;subst.
lazymatch goal with V:eval s _=Some ?v|-_=>destruct(installed_split_first F s v V)as(first& -> &Small)end.
assert(Positive:0<w2n(word_lsr first 2)).
{ set(st:=set_var(strlit "first")(ValWord first)s).
apply(Ybzl st first(YaS _ _ _)).
assert(Cs:code st=Yh)by(exact(eq_trans(Ylt _ _ _ _ Site)C)).
lazymatch goal with G:evaluate(_,set_var _(ValWord first)s)=(None,?u)|-_=>exact(proj1(YWX st u first_offset_test(n2w 21)Cs G))end. }
lazymatch goal with V:eval ?st(panLang.Shift _ _ _)=Some ?v|-_=>assert(I:Ya st(strlit "first")first)by(unfold Ya;lazymatch goal with G:evaluate(?guard,?u)=(None,st)|-_=>rewrite(QaO.Ybi(strlit "first")guard eq_refl u st _ G Logic.I);apply YaS end);cbn[eval]in V;rewrite I in V;injection V as<- end.
exists(word_lsr first 2);split.
- unfold Ya;lazymatch goal with E:evaluate(?guard,_)=(None,?st)|-FLOOKUP(locals ?st)_=_=>rewrite(QaO.Ybi(strlit "count")guard eq_refl _ _ _ E Logic.I);apply YaS end.
- split;[exact Positive|rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in Small;lia].
Qed.
End QaGp.
Module QaGq.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGo QaGp QaGN QaGO QaGl QaY Qay Qaw QaGP Qab Qad Qae QtQ Qbp Qcf Qe8 Qah QF0 Qbe QYg.
Lemma Ybzn {F}(s t:state 64 F)ret arr n:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "count")(n2w n) ->8<=w2n arr<=w2n Yz ->0<n<1073741824 ->evaluate(Ybxs,s)=(Some(panSem.Return ret),t) ->Ybzf s t arr.
Proof.
intros M A C Fit N Run;rewrite Yby5 in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i&u& [= <-] &U& ->).
destruct(returned_decl _ _ _ _ _ _ _ U)as(prev&v&P&V& ->).
lazymatch type of V with evaluate(_,?st)=_=>set(en:=st)in V end.
assert(Ae:Ya en(strlit "arr")arr)by(apply Yat;[discriminate|apply Yat;[discriminate|exact A]]).
assert(Ce:Ya en(strlit "count")(n2w n))by(apply Yat;[discriminate|apply Yat;[discriminate|exact C]]).
assert(I:Ya en(strlit "i")(n2w 0))by(apply Yat;[discriminate|apply YaS]).
destruct(Qay.Ydv(While YUu split_row)_ _ _ _(fun st fin r E=>YfT(While YUu split_row)eq_refl st fin(Some(panSem.Return r))E)V)as(z&Loop&Finish).
pose proof(Ybzk arr n 0 en z M Ae I Ce Fit(N.le_0_l _) (proj2 N)Loop)as Keep.
assert(Az:Ya z(strlit "arr")arr)by(unfold Ya;rewrite(QaO.Ybi(strlit "arr") (While YUu split_row)eq_refl _ _ _ Loop Logic.I);exact Ae).
assert(Cz:Ya z(strlit "count")(n2w n))by(unfold Ya;rewrite(QaO.Ybi(strlit "count") (While YUu split_row)eq_refl _ _ _ Loop Logic.I);exact Ce).
destruct(YcO _ _ _ _ _ _ Finish)as(last&Put&End).
pose proof(Ybzg z last _ _ arr n(YQ _ _ _ _ Loop M)Az Cz Fit N Put)as W.
unfold Yby4 in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval last _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _<-|discriminate End];intros a L;change(memory last a=memory s a);exact(eq_trans(W a L)(Keep a L)).
Qed.
Theorem Ybzo {F}(s t:state 64 F)ret arr n:mapped s ->Yo s arr ->8<=w2n arr<=w2n Yz ->Ya s(strlit "count")(n2w n) ->0<n<1073741824 ->evaluate(Ybxj,s)=(Some(panSem.Return ret),t) ->Ybzf s t arr.
Proof.
intros M H Fit Count N Run;destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&u&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Count in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdU st u _ val(proj1 M)eq_refl Call)as(h&Hp&_&_& -> &Mem&_)end.
change(Yo s h)in Hp;unfold Yo in Hp,H;rewrite H in Hp;injection Hp as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in Tail end.
assert(Ce:Ya en(strlit "count")(n2w n))by(apply Yat;[discriminate|exact Count]).
pose proof(Ybzn en last ret arr n(YQ _ _ _ _ Call M) (YaS _ _ _)Ce Fit N Tail)as W.
intros a L;change(memory last a=memory s a);rewrite W by exact L;exact(f_equal(fun mem=>mem a)Mem).
Qed.
Theorem Ybzp {F}(start s t:state 64 F)ret arr:mapped start ->mapped s ->reached QG.entry_call start Ybxe s ->Yo s arr ->8<=w2n arr<=w2n Yz ->evaluate(Ybxe,s)=(Some(panSem.Return ret),t) ->Ybzf s t arr.
Proof.
intros Ms M Site H Fit Run;pose proof(proj1 Ms)as Cs;change(evaluate(Seq Yby8 Yby9,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yby8,s))as[r u]eqn:G in Run.
pose proof(Ydq _(Ytn 3)Yby8 eq_refl s u r(proj1 M)G)as MG.
destruct r as[r|]in G,MG,Run.
{ injection Run as _<-;intros a _;exact(f_equal(fun obs=>fst obs a)MG). }
assert(Su:reached QG.entry_call start Yby9 u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ G)]).
destruct(YgK _ _ _ _ YbyA _ _ _ _ _ Su Run)as(b&last&P&At&_&Body).
destruct(YfJ _ _ _ _ _ P)as(pre&Cut&Before).
pose proof(YQ _ _ _ _ G M)as Mu.
pose proof(Ydq _(Ytn 3) (before_mark Ybxk Yby9)eq_refl u pre _(proj1 Mu)Cut)as Clean.
assert(B:Yy b=Yy s)by(exact(eq_trans(eq_sym Before)(eq_trans Clean MG))).
assert(Hb:Yo b arr)by(unfold Yo;rewrite(f_equal snd B:globals b=globals s);exact H).
destruct(Ybzm start b Cs At)as(cnt&Count&Limit).
rewrite<-(n2w_w2n cnt)in Count.
assert(Mb:mapped b)by exact(path_mapped _ _ _ _ Ms At).
pose proof(Ybzo b last ret arr(w2n cnt)Mb Hb Fit Count Limit Body)as W.
destruct(YrC _ _ _ _ _ P _ _ Body)as(z&R&Out);rewrite Run in R;injection R as<-.
intros a L;rewrite(f_equal fst Out:memory t=memory last),W by exact L;exact(f_equal(fun obs=>fst obs a)B).
Qed.
Theorem Ybzq {F}(start s t:state 64 F)ret arr:mapped start ->reached QG.entry_call start(Yi guestFn_decode_bytes_list)s ->Yo s arr ->8<=w2n arr<=w2n Yz ->evaluate(Yi guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->Ybzf s t arr.
Proof.
intros M R Hp Fit E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(Yyx _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Cont&Tail).
assert(Fn:FLOOKUP Yh(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(Ybxe,Comb[One;One])))by(vm_compute;reflexivity).
rewrite(proj1 Ms)in Look;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as Eq;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(Ybzp start entry z val arr M Ms Visit Hp Fit Call)as Keep end.
lazymatch type of Tail with evaluate(_,?bound)=_=>pose proof(Ydq _(YbV 3)YbzO eq_refl bound last _(proj1(path_mapped _ _ _ _ M Cont))Tail)as Clean end.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs2&pc2&ls2&rt2&v2&z2&last2&Args2&Look2&Call2&Tail2& ->).
rewrite Args in Args2;injection Args2 as<-;rewrite(proj1 Ms),Look in Look2;injection Look2 as<- <- <-.
rewrite Call in Call2;injection Call2 as<- <-;rewrite Tail in Tail2;injection Tail2 as<-.
intros a Earlier;change(memory last a=memory s a);rewrite(f_equal fst Clean:memory last=memory z);apply Keep,Earlier.
Qed.
End QaGq.
Module QaGr.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QYg QiO Qgy QaGS QaGP QaGO QaGh QaGi QYD QaGU Qir Qay QaGj QaGk QaGl QaGm QaGn QH2 QaGq.
Lemma Ybzr args:Ybzd(strlit "decode_requests")args.
Proof.
intros F start s vs pc ls rt z val a scratch M Ms A Look R Sc(hp&H&Earlier&Fit)Low E.
assert(Fn:FLOOKUP Yh(strlit "decode_requests")=Some([(strlit "p",One);(strlit "len",One)],(YbzP,One)))by(vm_compute;reflexivity).
rewrite(proj1 Ms)in Look;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
exact(YbzV(set_locals ls(dec_clock s))z scratch hp a val Ms H Sc Low ltac:(lia)Fit E).
Qed.
Lemma Ybzs args:Ybzd(strlit "decode_bytes_list")args.
Proof.
intros F start s vs pc ls rt z val a scratch M Ms A Look R Sc(hp&H&Earlier&Fit)Low E.
assert(Fn:FLOOKUP Yh(strlit "decode_bytes_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One);(strlit "maxb",One)],(Yi guestFn_decode_bytes_list,Comb[One;One])))by(vm_compute;reflexivity).
rewrite(proj1 Ms)in Look;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
exact(Ybzq start(set_locals ls(dec_clock s))z val hp M R H ltac:(lia)E a ltac:(lia)).
Qed.
Lemma Ybzt e sz lim:sz<>n2w 0 ->Ybzd(strlit "ssz_fixed_list_count")[e;panLang.Const sz;panLang.Const lim].
Proof.
intros NZ F start s vs pc ls rt z val a scratch M Ms A Look R Sc Floor Low E.
assert(Fn:FLOOKUP Yh(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yi guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP]in A;destruct(eval s e)as[v|]eqn:V in A;[injection A as<-|discriminate A].
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of E with evaluate(_,?st)=_=>exact(f_equal(fun obs=>fst obs a)(YbyH st z val sz(proj1 Ms)eq_refl NZ E))end.
Qed.
End QaGr.
Module QaGs.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QYg QiO Qgy QaGS QaGP QaGO QaGh QaGi QYD QaGU QaGj QaGk QaGl QaGm QaGn Qir Qay.
Lemma Ybzu first ctx p q:(forall k,QaO.framed k p=true) ->arithmetic_read_only(arithmetic_reader 5)p=true ->QcJ.falls_through p=true ->YbzX first ctx q ->YbzX first ctx(Seq p q).
Proof.
intros Frame Safe Fall Rest F start s t si a scratch ret M R(Si&Types&Sc&Floor)Fit Low Sep E.
destruct(YaD p q s t ret Fall E)as(u&Read&Body).
pose proof(Ydq _(YbV 5)p Safe s u _(proj1(path_mapped _ _ _ _ M R))Read)as Data.
assert(At:reached QG.entry_call start q u)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Read)]).
assert(K:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intro k;exact(QaO.Ybi k p(Frame k)_ _ _ Read Logic.I)).
assert(L:YbzW u si a scratch ctx).
{ split;[unfold Ya;rewrite K;exact Si|];split;[intros k sh A v;rewrite K;exact(Types k sh A v)|];rewrite(f_equal snd Data:globals u=globals s);auto. }
rewrite(Rest F start u t si a scratch ret M At L Fit Low Sep Body);exact(f_equal(fun obs=>fst obs a)Data).
Qed.
Definition witness_scan args:=While(Cmp Less(loc "i")(panLang.Const(n2w 3)))(scratch_row args).
Lemma Ybzv first ctx args q:ALOOKUP ctx(strlit "i")=None ->YbzX first ctx q ->YbzX first ctx(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(witness_scan args)q)).
Proof.
intros Fresh Rest F start s t si a scratch ret M R(Si&Types&Sc&Floor)Fit Low Sep E.
destruct(YDD _ _ _ _ _ _ _ _ _ R E)as(v&last&Init&_&Rb&Run);injection Init as<-.
set(b:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
assert(No:@YaMh F(fun _=>False)(witness_scan args))by(apply YaMi;intros x y w Bad;exact(Yun(scratch_row args)eq_refl _ _ _ Bad)).
destruct(Ydv(witness_scan args)q b last ret No Run)as(u&Loop&Body).
assert(Ru:reached QG.entry_call start q u)by(eapply reached_child;[exact Rb|exact(seq_right_run _ _ _ _ Loop)]).
destruct(YbzD args 3 scratch a 0 b u Sc ltac:(apply YaS)ltac:(lia)ltac:(lia)ltac:(lia)Loop)as(W&G).
assert(K:forall k,k<>strlit "i" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k Ne;assert(Frame:QaO.framed k(witness_scan args)=true)by(change(negb(bool_decide(k=strlit "i"))=true);rewrite bool_decide_eq_false_2 by exact Ne;reflexivity).
rewrite(QaO.Ybi k _ Frame _ _ _ Loop Logic.I);unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(L:YbzW u si a scratch ctx).
{ split;[unfold Ya;rewrite K by discriminate;exact Si|];split.
- intros k sh A v;rewrite K by(intro Eq;subst k;congruence);exact(Types k sh A v).
- rewrite G;auto. }
pose proof(Rest F start u last si a scratch ret M Ru L Fit Low Sep Body)as End.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v2&final&Init&Run2& ->);injection Init as<-;unfold b in Run;rewrite Run in Run2;injection Run2 as<-;exact(eq_trans End W).
Qed.
End QaGs.
Module QaGt.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QYg QiO Qgy QaGS QaGP QaGO QaGh QaGi QYD QaGU Qir Qay QaGj QaGk QaGl QaGm QaGn QH2 QaGr QaGs QaGZ.
Ltac verify_input_tail:=repeat first[apply Ybzc;[lia|first[apply YbzH|apply YbzI;reflexivity|apply YbzJ;[lia|reflexivity]]|]|apply Ybze;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity|first[apply Ybzr|apply Ybzs|apply Ybzt;discriminate]|]|apply Ybzv;[reflexivity|]|apply Ybza;[discriminate|]|apply Ybzu;[intro;reflexivity|vm_compute;reflexivity|reflexivity|]|apply YbzY].
Theorem Ybzw:YbzX 8[]Ybyl.
Proof. verify_input_tail. Qed.
Definition Ybzx:=match QcV.find_binding(strlit "rq")Ybyl with|Some(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Theorem Ybzy:YbzX 40[]Ybzx.
Proof. verify_input_tail. Qed.
End QaGt.
Module QaGu.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGk.
Theorem Ybzz {F}(s t:state 64 F)name sh body bytes hp ret:arena_check YbzN body=true ->mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(DecCall name sh(strlit "alloc")[panLang.Const bytes]body,s)=(Some(panSem.Return ret),t) ->YaJ(w2n hp+w2n bytes)(globals t).
Proof.
intros Safe M Hp Fit E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u&Args&Look&Alloc&Run& ->).
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z bytes v(proj1 M)eq_refl Alloc)as(p&H&Room&Cap& -> &_&G);pose proof(YQ _ _ _ _ Alloc(M:mapped en))as Mz end.
change(Yo s p)in H;unfold Yo in H,Hp;rewrite Hp in H;injection H as<-.
assert(Floor:YaJ(w2n hp+w2n bytes)(globals z))by(exists(Yab hp bytes);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|split;auto]).
lazymatch type of Run with evaluate(_,?en)=_=>exact(YpQ _(YsP _)_(decoder_heap_sound _)body Safe en u _ Mz Floor Run Logic.I)end.
Qed.
Definition payload_fields_body:=match Yi guestFn_decode_payload with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem Yc00 {F}(s t:state 64 F)pl ret:mapped s ->Yo s pl ->w2n pl<=w2n Yz ->evaluate(Yi guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->YaJ(w2n pl+136)(globals t).
Proof.
intros M H Fit E;destruct(YaD YbxU(DecCall(strlit "pl")One(strlit "alloc")[panLang.Const(n2w 136)]payload_fields_body)s t ret eq_refl E)as(a&Gate&Run).
pose proof(Ydq _(YbV 3)YbxU eq_refl s a _(proj1 M)Gate)as Clean.
exact(Ybzz a t _ _ payload_fields_body(n2w 136)pl ret eq_refl(YQ _ _ _ _ Gate M)ltac:(unfold Yo;rewrite(f_equal snd Clean:globals a=globals s);exact H)Fit Run).
Qed.
End QaGu.
Module QaGv.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGZ QaGt QH2 QaGn QaGu.
Lemma Yc01 {F}(start s t:state 64 F)si ret:reached QG.entry_call start Ybyl s ->Ya s(strlit "si")si ->evaluate(Ybyl,s)=(Some(panSem.Return ret),t) ->ret=ValWord si.
Proof.
intros R Si E;assert(Site:prefix_target return_mark[strlit "si"]Ybyl=Some(panLang.Return(loc "si")))by reflexivity.
destruct(checked_prefix _ _ _ _ Site _ _ _ _ _ R E)as(b&last&At&Slots&Run).
apply Yt3 in Run;change(FLOOKUP(locals b)(strlit "si")=Some ret)in Run;rewrite(Slots _(or_introl eq_refl)),Si in Run;congruence.
Qed.
Theorem Yc02 {F}(start s t:state 64 F)si pl scratch raw n ret:mapped start ->reached QG.entry_call start YWF s ->Ya s(strlit "si")si ->Yo s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yz ->extra.OPT_MMAP(eval s)Ybyj=Some[ValWord raw;ValWord n] ->evaluate(YWF,s)=(Some(panSem.Return ret),t) ->ret=ValWord si/\memory t si=panSem.Word pl/\memory t pl=panSem.Word raw/\
(forall bound:word 64,w2n raw+w2n n<=w2n bound ->w2n(raw+n2w 32)%w+27<=w2n bound).
Proof.
intros M Site Si Hp Sc Gap Order Fit A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Shape&Cont&Body& ->).
rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_decode_payload,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(P:Ya entry(strlit "p")raw)by reflexivity.
assert(L:Ya entry(strlit "len")n)by reflexivity.
destruct(YbyU start entry z raw pl scratch val M Visit P Hp Sc ltac:(lia)Fit Call)as(-> &Raw).
destruct(YcO _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(install:=b)in*end.
assert(SiB:Ya install(strlit "si")si)by(apply Yat;[discriminate|exact Si]).
assert(PlB:Ya install(strlit "pl")pl)by apply YaS.
pose proof(Ybe install(strlit "si")si(n2w 0)SiB)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbK install u _(loc "pl")si pl Dest PlB Put)as(_&W&Rest).
assert(At:reached QG.entry_call start Ybyl u)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
destruct(Ybl _ _ _ _ Put)as(Locs&G).
assert(Siu:Ya u(strlit "si")si)by(unfold Ya;rewrite Locs;exact SiB).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbI(strlit "ssz_offs")_(Ybx(strlit "ssz_offs")6) (Yi guestFn_decode_payload)eq_refl entry z _(proj1 Ms)Call);exact Sc. }
destruct(Yc00 entry z pl(ValWord pl)Ms Hp Fit Call)as(hp&Hz&Room&Cap).
assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact Hz).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sz).
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(a=si \/w2n si+96<=w2n a) ->memory last a=memory u a).
{ intros a Low Earlier Where;apply(Ybzw F start u last si a scratch ret M At);[|pose proof(w2n_lt pl);lia|exact Low|destruct Where as[->|];[left;lia|right;assumption]|exact Tail].
split;[exact Siu|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;auto]. }
split;[exact(Yc01 start u last si ret At Siu Tail)|].
split;[change(memory last si=panSem.Word pl);rewrite(Keep si Gap ltac:(lia) (or_introl eq_refl));exact W|];split.
- change(memory last pl=panSem.Word raw);rewrite(Keep pl ltac:(lia)ltac:(lia) (or_intror Order)),Rest by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Raw.
- intros bound Room0;exact(YbxW entry z _ raw n bound(proj1 Ms)L Call Room0).
Qed.
End QaGv.
Module QaGw.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGv.
Definition Yc03 {F}(t:state 64 F)ret si pl raw:=ret=ValWord si/\memory t si=panSem.Word pl/\memory t pl=panSem.Word raw.
Lemma Yc04 {F}(s t:state 64 F)ret si pl raw:memory t=memory s ->Yc03 s ret si pl raw ->Yc03 t ret si pl raw.
Proof. unfold Yc03;intros ->;auto. Qed.
Lemma Yc05 {F} k sh e q root(start s t:state 64 F)ret:reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->exists v u,eval s e=Some v/\reached root start q(set_var k v s) /\evaluate(q,set_var k v s)=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
intros At Run;destruct(YDD _ _ _ _ _ _ _ _ _ At Run)as(v&u&Ev&Sh&R&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v2&u2&Ev2&Tail2& ->);rewrite Ev in Ev2;injection Ev2 as<-;rewrite Tail in Tail2;injection Tail2 as<-;exists v,u;auto.
Qed.
Theorem Yc06 {F}(start s t:state 64 F)scratch lo hi rq n base(limit si pl:word 64)ret:mapped start ->reached QG.entry_call start Ybym s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yo s pl ->Ya s(strlit "si")si ->Ya s(strlit "np")base ->Ya s(strlit "o_pl")lo ->Ya s(strlit "o_vh")hi ->Ya s(strlit "o_rq")rq ->Ya s(strlit "nlen")n ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yz ->w2n base+w2n n<=w2n limit ->evaluate(Ybym,s)=(Some(panSem.Return ret),t) ->Yc03 t ret si pl(base+n2w 44)%w/\w2n((base+n2w 44)+n2w 32)%w+27<=w2n limit.
Proof.
intros M Site Sc Hp Si Np Lo Hi Rq Len Gap Order Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
destruct(YgK _ _ _ _ Ybyt _ _ _ _ _ Site E)as(b&last&Path&At&Slots&Run).
destruct(YfJ _ _ _ _ _ Path)as(pre&Cut&Data).
destruct(Ybys s pre scratch lo hi rq n base limit C Sc Lo Hi Rq Len ltac:(pose proof(w2n_lt pl);lia)Room Cut)as(-> &Bound).
assert(Keys:forall k,List.In k request_keys ->forall w,Ya s k w ->Ya b k w)by(intros k InK w Word;unfold Ya;rewrite(Slots k InK);exact Word).
assert(Globals:forall key,call_global_check key(preserves_key key 5)Ybyn=true ->FLOOKUP(globals b)key=FLOOKUP(globals s)key).
{ intros key Check;rewrite<-(f_equal snd Data:globals pre=globals b);exact(YbI _ _(Ybx _ 5)_ Check s pre None C Cut). }
assert(Args:extra.OPT_MMAP(eval b)Ybyj=Some[ValWord(base+n2w 44)%w;ValWord(hi-n2w 44)%w]).
{ cbn[Ybyj extra.OPT_MMAP loc eval].
rewrite(Keys(strlit "np")ltac:(cbn;auto)_ Np),(Keys(strlit "o_pl")ltac:(cbn;auto)_ Lo),(Keys(strlit "o_vh")ltac:(cbn;auto)_ Hi).
change(Some[ValWord(base+(n2w 44+n2w 0))%w;ValWord(hi-n2w 44)%w]=Some[ValWord(base+n2w 44)%w;ValWord(hi-n2w 44)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Yc02 start b last si pl scratch(base+n2w 44)%w(hi-n2w 44)%w ret M At(Keys(strlit "si")ltac:(cbn;auto)_ Si)ltac:(unfold Yo;rewrite Globals by reflexivity;exact Hp)ltac:(rewrite Globals by reflexivity;exact Sc)Gap Order Fit Args Run)as(Out&Obj&Raw&Range).
destruct(YrC _ _ _ _ _ Path _ _ Run)as(z&Run2&Data2);rewrite E in Run2;injection Run2 as<-.
split;[apply(Yc04 last t _ _ _ _(f_equal fst Data2));exact(conj Out(conj Obj Raw))|exact(Range limit Bound)].
Qed.
End QaGw.
Module QaGx.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGw QaGc QaGd.
Theorem Yc07 {F}(start s t:state 64 F)scratch n base(limit si pl:word 64)ret:mapped start ->reached QG.entry_call start Y34 s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yo s pl ->Ya s(strlit "si")si ->Ya s(strlit "np")base ->Ya s(strlit "nlen")n ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yz ->w2n base+w2n n<=w2n limit ->evaluate(Y34,s)=(Some(panSem.Return ret),t) ->Yc03 t ret si pl(base+n2w 44)%w/\w2n((base+n2w 44)+n2w 32)%w+27<=w2n limit.
Proof.
intros M Site Sc Hp Si Np Len Gap Order Fit Room E.
destruct(Yc05 _ _ _ _ _ _ _ _ _ Site E)as(v0&t0&Eval0&Site0&E0&Mem0).
destruct(Yxh _ _ _ _ Eval0)as(lo& ->).
destruct(Yc05 _ _ _ _ _ _ _ _ _ Site0 E0)as(v1&t1&Eval1&Site1&E1&Mem1).
destruct(Yxh _ _ _ _ Eval1)as(hi& ->).
destruct(Yc05 _ _ _ _ _ _ _ _ _ Site1 E1)as(v2&t2&Eval2&Site2&E2&Mem2).
destruct(Yxh _ _ _ _ Eval2)as(rq& ->).
lazymatch type of E2 with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Old:forall k w,k<>strlit "o_rq" ->k<>strlit "o_vh" ->k<>strlit "o_pl" ->Ya s k w ->Ya b k w).
{ intros k w X Y Z H;unfold b;apply Yat;[congruence|apply Yat;[congruence|apply Yat;congruence]]. }
assert(Lo:Ya b(strlit "o_pl")lo)by(unfold b;apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(Hi:Ya b(strlit "o_vh")hi)by(unfold b;apply Yat;[discriminate|apply YaS]).
destruct(Yc06 start b t2 scratch lo hi rq n base limit si pl ret M Site2 Sc Hp(Old(strlit "si")_ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Si)
(Old(strlit "np")_ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Np)Lo Hi ltac:(apply YaS) (Old(strlit "nlen")_ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Len)Gap Order Fit Room E2)as(Cells&Range);split;[eapply Yc04;[exact(eq_trans Mem0(eq_trans Mem1 Mem2))|exact Cells]|exact Range].
Qed.
Theorem Yc08 {F}(start s t:state 64 F)p wit si ret:reached QG.entry_call start Ybyu s ->code s=Yh ->Ya s(strlit "p")p ->Ya s(strlit "si")si ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->evaluate(Ybyu,s)=(Some(panSem.Return ret),t) ->exists u last,reached QG.entry_call start Y34 u/\
evaluate(Y34,u)=(Some(panSem.Return ret),last) /\memory t=memory last/\globals u=globals s/\
Ya u(strlit "si")si/\Ya u(strlit "np")(p+n2w 16)%w/\Ya u(strlit "nlen")(wit-n2w 16)%w.
Proof.
intros Site C P Si O W E;destruct(Yc05 _ _ _ _ _ _ _ _ _ Site E)as(v&last&A&R&Run&M1).
cbn[eval extra.OPT_MMAP]in A;rewrite P,O in A;change(Some(ValWord(p+(n2w 16+n2w 0))%w)=Some v)in A;rewrite(proj1 WORD_ADD_0)in A;injection A as<-.
destruct(Yc05 _ _ _ _ _ _ _ _ _ R Run)as(n&last2&B&R2&Run2&M2).
lazymatch type of B with eval ?st _=_=>set(en:=st)in*end.
assert(Oe:Ya en(strlit "o_npr")(n2w 16))by(apply Yat;[discriminate|exact O]).
assert(We:Ya en(strlit "o_wit")wit)by(apply Yat;[discriminate|exact W]).
cbn[eval extra.OPT_MMAP]in B;rewrite We,Oe in B;change(Some(ValWord(wit-n2w 16)%w)=Some n)in B;injection B as<-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(bound:=st)in*end.
destruct(YaD Ybyv Y34 bound last2 ret eq_refl Run2)as(u&Gate&Tail).
pose proof(Ydq _(YbV 3)Ybyv eq_refl bound u None C Gate)as D.
assert(K:forall key w,Ya bound key w ->Ya u key w)by(intros key w;unfold Ya;rewrite(QaO.Ybi key Ybyv eq_refl _ _ _ Gate Logic.I);auto).
exists u,last2;split;[eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ Gate)]|];split;[exact Tail|];split;[exact(eq_trans M1 M2)|];split;[exact(f_equal snd D)|].
repeat split;apply K;unfold bound,en;repeat first[apply YaS|apply Yat;[discriminate|]|assumption].
Qed.
End QaGx.
Module QaGy.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGw QaGx QaGe QH2.
Theorem Yc09 {F}(start s t:state 64 F)scratch p wit si(limit:word 64)ret:mapped start ->reached QG.entry_call start Ybyw s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yo s si ->Ya s(strlit "p")p ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->w2n scratch+40<=w2n si ->w2n si<=w2n Yz ->w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit ->evaluate(Ybyw,s)=(Some(panSem.Return ret),t) ->Yc03 t ret si(Yab si(n2w 96)) (p+n2w 60)%w/\w2n(p+n2w 92)%w+27<=w2n limit.
Proof.
intros M R Sc H P O W Low Fit Bound E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Alloc&_&Cont&Body& ->).
injection Args as<-;unfold lookup_code in Look;rewrite C,Yew in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z(n2w 96)val C eq_refl Alloc)as(h&Ptr&Room&Limit& -> &Mem&G)end.
change(Yo s h)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-;specialize(Room Fit).
change(w2n si+96<=w2n(Yab si(n2w 96)))in Room.
destruct(YcO _ _ _ _ _ _ Body)as(a&Put&Tail);destruct(Ybl _ _ _ _ Put)as(La&Ga).
assert(Ra:reached QG.entry_call start Ybyu a)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(Keep:forall key w,key<>strlit "si" ->Ya s key w ->Ya a key w)by(intros key w Ne V;unfold Ya;rewrite La;apply Yat;[congruence|exact V]).
assert(Si:Ya a(strlit "si")si)by(unfold Ya;rewrite La;apply YaS).
destruct(Yc08 start a last p wit si ret Ra(proj1(path_mapped _ _ _ _ M Ra))
(Keep(strlit "p")_ ltac:(discriminate)P)Si(Keep(strlit "o_npr")_ ltac:(discriminate)O) (Keep(strlit "o_wit")_ ltac:(discriminate)W)Tail)as(b&done_&Rb&Run&MemLast&Gb&Sb&Np&Len).
assert(Globals:globals b=globals s|+ (strlit "heap_ptr",ValWord(Yab si(n2w 96))))by(rewrite Gb,Ga;exact G).
destruct(Yc07 start b done_ scratch(wit-n2w 16)%w(p+n2w 16)%w limit si(Yab si(n2w 96))ret M Rb ltac:(rewrite Globals,FLOOKUP_UPDATE;exact Sc)ltac:(unfold Yo;rewrite Globals,FLOOKUP_UPDATE;reflexivity)Sb Np Len Low Room Limit Bound Run)as(Cells&Range).
rewrite<-WORD_ADD_ASSOC,word_add_n2w in Cells;rewrite<-WORD_ADD_ASSOC,word_add_n2w,<-WORD_ADD_ASSOC,word_add_n2w in Range.
split;[apply(Yc04 done_ _ _ _ _ _ MemLast);exact Cells|exact Range].
Qed.
End QaGy.
Module QaGz.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGy QaGw.
Theorem Yc0A {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:mapped start ->reached QG.entry_call start Ybyx s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yo s si ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n Yz ->w2n p+w2n n<=w2n limit ->evaluate(Ybyx,s)=(Some(panSem.Return ret),t) ->Yc03 t ret si(Yab si(n2w 96)) (p+n2w 60)%w/\w2n(p+n2w 92)%w+27<=w2n limit.
Proof.
intros M R Sc Hp P Len Low Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(YaD Ybyy Ybyz s t ret eq_refl E)as(a&Check&Run).
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord n])by(cbn[extra.OPT_MMAP eval loc];rewrite Sc,Len;reflexivity).
destruct(Ybyi s a _ scratch(n2w 16)n 2 p limit C Args ltac:(lia)Check Room)as(wit&F0&F1&Bound).
pose proof(Ydq _(YbV 5)Ybyy eq_refl s a _ C Check)as Data.
assert(G:globals a=globals s)by exact(f_equal snd Data).
assert(Sca:FLOOKUP(globals a)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sc).
assert(Pa:Ya a(strlit "p")p)by(unfold Ya;rewrite(QaO.Ybi(strlit "p")Ybyy eq_refl _ _ _ Check Logic.I);exact P).
assert(Ra:reached QG.entry_call start Ybyz a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Check)]).
destruct(Yc05 _ _ _ _ _ _ _ _ _ Ra Run)as(v&last&Read&R1&Run1&M1).
destruct(Yg4 _ _ _ Read)as(w& ->);pose proof(Yme a(Var Global(strlit "ssz_offs"))scratch w Sca Read)as First;rewrite F0 in First;injection First as<-.
destruct(Yc05 _ _ _ _ _ _ _ _ _ R1 Run1)as(val&last2&Read2&R2&Run2&M2).
lazymatch type of Read2 with eval ?st _=_=>set(b:=st)in*end.
destruct(Yg4 _ _ _ Read2)as(w& ->).
assert(Addr:eval b(YbyK 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval b(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn[eval extra.OPT_MMAP];rewrite(Sca:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Yme b _ _ _ Addr Read2)as Second;change(memory a(scratch+n2w 8)%w=panSem.Word w)in Second;rewrite F1 in Second;injection Second as<-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Pe:Ya en(strlit "p")p)by(unfold en,b;apply Yat;[discriminate|apply Yat;[discriminate|exact Pa]]).
assert(O:Ya en(strlit "o_npr")(n2w 16))by(unfold en,b;apply Yat;[discriminate|apply YaS]).
destruct(Yc09 start en last2 scratch p wit si limit ret M R2 Sca ltac:(change(Yo a si);unfold Yo;rewrite G;exact Hp)Pe O ltac:(apply YaS)Low Fit Bound Run2)as(Cells&Range);split;[exact(Yc04 last2 t _ _ _ _(eq_trans M1 M2)Cells)|exact Range].
Qed.
End QaGz.
Module QaH0.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU QYD QaGz QaGw.
Theorem Yc0B {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:mapped start ->reached QG.entry_call start(Yi guestFn_decode_stateless_input)s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yo s si ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n Yz ->w2n p+w2n n<=w2n limit ->evaluate((Yi guestFn_decode_stateless_input),s)=(Some(panSem.Return ret),t) ->Yc03 t ret si(Yab si(n2w 96)) (p+n2w 62)%w/\w2n(p+n2w 94)%w+27<=w2n limit.
Proof.
intros M R0 Sc Hp P Len Low Fit Room E0;pose proof(proj1(path_mapped _ _ _ _ M R0))as C.
destruct(YaD(Ybz1 0) (YIO 1)s t ret eq_refl E0)as(s1&H0&E1).
assert(R1:reached QG.entry_call start(YIO 1)s1)by(eapply reached_child;[exact R0|exact(seq_right_run _ _ _ _ H0)]).
destruct(YaD(Ybz1 1) (YIO 2)s1 t ret eq_refl E1)as(s2&H1&E2).
assert(R2:reached QG.entry_call start(YIO 2)s2)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ H1)]).
destruct(YaD(Ybz1 2) (YIO 3)s2 t ret eq_refl E2)as(s3&H2&E3).
assert(R3:reached QG.entry_call start(YIO 3)s3)by(eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ H2)]).
destruct(YaD(Ybz1 3) (YIO 4)s3 t ret eq_refl E3)as(s4&H3&E4).
assert(R4:reached QG.entry_call start(YIO 4)s4)by(eapply reached_child;[exact R3|exact(seq_right_run _ _ _ _ H3)]).
destruct(YaD(Ybz1 4) (YIO 5)s4 t ret eq_refl E4)as(s5&H4&E5).
assert(R5:reached QG.entry_call start(YIO 5)s5)by(eapply reached_child;[exact R4|exact(seq_right_run _ _ _ _ H4)]).
destruct(YaD(Ybz1 5) (YIO 6)s5 t ret eq_refl E5)as(s6&H5&E6).
assert(R6:reached QG.entry_call start(YIO 6)s6)by(eapply reached_child;[exact R5|exact(seq_right_run _ _ _ _ H5)]).
destruct(YaD(Ybz1 6) (YIO 7)s6 t ret eq_refl E6)as(s7&H6&E7).
assert(R7:reached QG.entry_call start(YIO 7)s7)by(eapply reached_child;[exact R6|exact(seq_right_run _ _ _ _ H6)]).
destruct(YWX _ _ _ _ C H0)as(G& ->);destruct(YWX _ _ _ _ C H1)as(_& ->).
assert(Big:2<=w2n n).
{ change(eval s(Cmp Lower(loc "len")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))in G;cbn[eval loc]in G;rewrite Len in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 2:word 64))with 2 in G;destruct(N.ltb_spec(w2n n)2);[discriminate G|lia]. }
destruct(YcY _ _ _ _ H2)as(v&V& ->);pose proof(Ybe s(strlit "p")p(n2w 2)P)as Val;change(eval s(increment(strlit "p")(n2w 2))=Some v)in V;rewrite Val in V;injection V as<-.
set(a:=set_var(strlit "p")(ValWord(p+n2w 2)%w)s)in*.
assert(La:Ya a(strlit "len")n)by(apply Yat;[discriminate|exact Len]).
destruct(YcY _ _ _ _ H3)as(v&V& ->);cbn[eval extra.OPT_MMAP]in V;rewrite La in V;change(Some(ValWord(n-n2w 2)%w)=Some v)in V;injection V as<-.
set(b:=set_var(strlit "len")(ValWord(n-n2w 2)%w)a)in*.
destruct(YWX b _ _ _ C H4)as(_& ->).
destruct(Ybl _ _ _ _ H5)as(L6&G6);destruct(Ybl _ _ _ _ H6)as(L7&G7).
assert(Lb:Ya s7(strlit "len")(n-n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply YaS).
assert(Pb:Ya s7(strlit "p")(p+n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply Yat;[discriminate|apply YaS]).
assert(Bound:w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit)by(rewrite Yq by(pose proof(w2n_lt limit);lia);rewrite word_sub_w2n by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64))with 2;lia).
destruct(Yc0A start s7 t scratch(p+n2w 2)%w(n-n2w 2)%w si limit ret M R7 ltac:(rewrite G7,G6;exact Sc)ltac:(unfold Yo;rewrite G7,G6;exact Hp)Pb Lb Low Fit Bound E7)as(Cells&Range).
rewrite<-WORD_ADD_ASSOC,word_add_n2w in Cells,Range;auto.
Qed.
End QaH0.
Module QaH1.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z.
Definition YZE:=match Yi guestFn_decode_host_input with Seq _ q=>q|_=>panLang.Skip end.
End QaH1.
Module QaH2.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2.
Lemma returning_tail_memory {F}(s t:state 64 F)f args ret:evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption||reflexivity.
Qed.
Theorem Yc0C input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start YZE s ->Yo s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yz ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YZE,s)=(Some(panSem.Return ret),t) ->let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in
Yc03 t ret si(Yab si(n2w 96)) (base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros M R Hp Sc Low Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&sh&val&z&last&Args&Look&Visit&Call&_&Cont&Body& ->).
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ybz3 input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&Hnew&Space&Limit&Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Cb:code b=Yh)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_memory _ _ _ _ _ Body)as(args&pc2&ls2&sh2&end_&Args2&Look2&Run&Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yh(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(Yc0B start entry end_ scratch base(n2w(LENGTH input)) (Yab base(n2w(LENGTH input)+n2w 8)%w) (Yab base(n2w(LENGTH input)+n2w 8)%w)ret M EndR(eq_trans Snew Sc)Hnew eq_refl eq_refl ltac:(lia)Limit ltac:(unfold YzF in Space;lia)Run)as(Cells&Range)end.
split;[exact(Yc04 end_ last _ _ _ _ Mem Cells)|exact Range].
Qed.
End QaH2.
Module QaH3.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QQ Qau Qik QbH.
Open Scope N_scope.
Local Opaque Yh evaluate.
Import ffi.
Import HostMemory.
Import SourceSemantics.
Import list.
Definition Yc0D host(st:ffi_state HostMemory):=ffi_state_oracle st=sourceOracle/\ffi_state_ffi_state st=host.
Lemma Yc0E host st config bytes next response:Yc0D host st ->call_FFI st(SharedMem MappedRead)config bytes=FFI_return next response ->Yc0D host next.
Proof.
intros(Oracle&Data)Read;unfold call_FFI in Read;rewrite Oracle,Data in Read;cbn[sourceOracle sharedOracle]in Read.
change(negb(bool_decide(SharedMem MappedRead=ExtCall(strlit[]))))with true in Read;cbn iota in Read.
destruct(readHost _ _)in Read;[|discriminate Read];destruct(_=?_)in Read;[injection Read as<- <-;split;reflexivity|discriminate Read].
Qed.
Lemma Yc0F host vk key addr nb(s t:state 64 HostMemory)r:Yc0D host(panSem.ffi s) ->sh_mem_load vk key addr nb s=(r,t) ->Yc0D host(panSem.ffi t).
Proof.
intros H E;unfold sh_mem_load in E;destruct(nb=?0)in E;destruct(classical_dec _)in E;try solve[injection E as<- <-;exact H].
all:destruct(call_FFI _ _ _ _)eqn:Read in E;injection E as<- <-;first[exact H|eapply Yc0E;[exact H|exact Read]].
Qed.
Definition Yc0G(initial:HostMemory)p:=forall(s t:state 64 HostMemory)r,mapped s ->Yc0D initial(panSem.ffi s) ->evaluate(p,s)=(r,t) ->successful r ->Yc0D initial(panSem.ffi t).
Definition Yc0H(initial:HostMemory)f:=forall(vs:list(panSem.v 64))p ls sh,lookup_code Yh f vs=Some(p,(ls,sh)) ->forall(s t:state 64 HostMemory)v,mapped s ->Yc0D initial(panSem.ffi s) ->evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) ->Yc0D initial(panSem.ffi t).
Definition read_env initial allow:=forall f,allow f=true ->Yc0H initial f.
Import finite_map.
Import string.
Definition Yc0I(p:prog 64) :=match p with|ShMemLoad _ _ _ _|Assign _ _ _|panLang.Skip|panLang.Primitive _ _ _|panLang.Store _ _|panLang.Store32 _ _|panLang.StoreByte _ _|panLang.Return _|Raise _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Fixpoint Yc0J(allow:mlstring->bool) (p:prog 64) :=match p with|Seq a b|If _ a b=>Yc0J allow a&&Yc0J allow b|Dec _ _ _ b|While _ b=>Yc0J allow b|DecCall _ _ f _ b=>allow f&&Yc0J allow b|panLang.Call(Some(None,None))f _|panLang.Call None f _=>allow f|panLang.Call(Some(Some(k,key),None))f _=>allow f|_=>Yc0I p end.
Lemma Yc0K initial p:Yc0I p=true ->Yc0G initial p.
Proof.
destruct p;cbn[Yc0I];try discriminate;intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;try solve[repeat match type of E with context[match eval _ _ with _=>_ end]=>destruct(eval _ _)as[[[addr]| | ]|]eqn:V in E;try solve[injection E as<- <-;exact A]end;destruct(lookup_kvar _ _ _)as[[[w]| | ]|]in E;try solve[injection E as<- <-;exact A];eapply Yc0F;[exact A|exact E]];repeat first[solve[injection E as<- <-;exact A]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
all:injection E as<- <-;destruct v;exact A.
Qed.
Lemma Yc0L initial g b:Yc0G initial b ->Yc0G initial(While g b).
Proof.
intros P s;remember(clock s)as fuel eqn:K;revert s K;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as<- <-;exact A].
destruct(bool_decide _);[injection E as<- <-;exact A|].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;exact A|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[dec_clock clock set_clock]in Le.
destruct o as[exit|];[destruct exit|];try solve[injection E as<- <-;eapply(P(dec_clock s)_ _ M A B);exact Ok||exact I];try solve[injection E as<- <-;contradiction].
all:exact(IH(clock u)ltac:(lia)u eq_refl t r(YQ _ _ _ _ B M) (P(dec_clock s)_ _ M A B I)E Ok).
Qed.
Lemma Yc0M initial allow:read_env initial allow ->forall p,Yc0J allow p=true ->Yc0G initial p.
Proof.
intros Env p;induction p;cbn[Yc0J];try apply Yc0K;try apply IHp;try(intros Check;apply Yc0L,IHp,Check).
all:intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as<- <-;exact A];destruct(bool_decide _);[|injection E as<- <-;exact A].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;match type of B with evaluate(_,?u0)=_=>exact(IHp Check u0 _ _ M A B Ok)end.
- apply Bool.andb_true_iff in Check as[CL CR];destruct(evaluate(p1,st))as[[r1|]u]eqn:B;[injection E as<- <-;exact(IHp1 CL _ _ _ M A B Ok)|].
exact(IHp2 CR _ _ _(YQ _ _ _ _ B M) (IHp1 CL _ _ _ M A B I)E Ok).
- apply Bool.andb_true_iff in Check as[CL CR];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;exact A].
destruct(negb _);[exact(IHp1 CL _ _ _ M A E Ok)|exact(IHp2 CR _ _ _ M A E Ok)].
- destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;exact A];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact A].
destruct(clock st=?0);[injection E as<- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as[[[[kind key]|] [handler|]]|];try destruct handler as[tag[slot handler]];cbn[Yc0I]in Check;try discriminate Check.
all:destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
all:pose proof(Env _ Check _ _ _ _ L(dec_clock st)u _ M A B)as Post;destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as<- <-;first[exact Post|destruct kind;exact Post].
- apply Bool.andb_true_iff in Check as[C1 C2];destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;exact A].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact A].
destruct(clock st=?0);[injection E as<- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact(IHp C2 tail_state _ _(YQ _ _ _ _ B M) (Env _ C1 _ _ _ _ L(dec_clock st)_ _ M A B)Tail Ok)end.
Qed.
Import finite_map.
Import string.
Definition Yc0N(allow:mlstring->bool)f:=match FLOOKUP Yh f with|Some(_,(p,_))=>if Yc0J allow p then fun name=>if decide(name=f)then true else allow name else allow|None=>allow end.
Lemma Yc0O initial allow f:read_env initial allow ->read_env initial(Yc0N allow f).
Proof.
intros Env;unfold Yc0N;destruct(FLOOKUP Yh f)as[[args[body sh]]|]eqn:Decl;[|exact Env].
destruct(Yc0J allow body)eqn:Check;[|exact Env].
intros name;destruct(decide(name=f))as[->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact(Yc0M initial allow Env body Check st t _ M A Run I)end.
Qed.
Definition Yc0P:=map strlit["ssz_fail";"ssz_check_offsets";"host_input_byte";"host_input_le32";"precheck_host_ssz_header"].
Definition Yc0Q:=fold_left Yc0N Yc0P(fun _=>false).
Lemma Yc0R host:read_env host Yc0Q.
Proof. apply(YoE Yc0N(read_env host) (Yc0O host));intros f Bad;discriminate Bad. Qed.
End QaH3.
Module QaH4.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH3 Qa39 Qag.
Definition Yc0S f:=existsb(fun k=>bool_decide(f=k))Yc0P.
Lemma Yc0T key:forallb(entry_ok key Yc0S)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc0U {F}(s t:state 64 F)key:code s=Yh ->evaluate(Y8f,s)=(None,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C E;exact(Yar key Yc0S(Yc0T key)(Y8f,s)C eq_refl _ _ E). Qed.
Theorem Yc0V host(s t:state 64 HostMemory):mapped s ->Yc0D host(panSem.ffi s) ->evaluate(Y8f,s)=(None,t) ->Yc0D host(panSem.ffi t).
Proof. intros M Matches E;exact(Yc0M host _(Yc0R host)Y8f eq_refl s t None M Matches E Logic.I). Qed.
End QaH4.
Module QaH5.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39.
Theorem Yc0W input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start(Yi guestFn_decode_host_input)s ->Yo s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yz ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate((Yi guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in
Yc03 t ret si(Yab si(n2w 96)) (base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros M R Hp Sc Gap Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaD Y8f YZE s t ret eq_refl E)as(a&Pre&Tail).
assert(Ra:reached QG.entry_call start YZE a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc0V(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa&Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
exact(Yc0C input start a t base scratch ret M Ra ltac:(unfold Yo;rewrite(Yc0U s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(Yc0U s a _(proj1 Ms)Pre);exact Sc)Gap Fit Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
End QaH5.
Module QaH6.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc.
Theorem Yc0X input(start s t:state 64 HostMemory)base scratch:mapped start ->reached QG.entry_call start Ygs s ->Yo s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yz ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Ygs,s)=(None,t) ->let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in
Ya t(strlit "si")si/\memory t si=panSem.Word(Yab si(n2w 96)) /\
memory t(Yab si(n2w 96))=panSem.Word(base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros M Site Hp Sc Gap Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Ygs in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Ybqr L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>destruct(Yc0W input start en u base scratch rv M At Hp Sc Gap Fit Al O H Dom Run)as((Eq&Obj&Raw) &Bound);subst rv end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
split;[apply YaS|exact(conj Obj(conj Raw Bound))].
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exfalso;eapply(Y7l Ya1Z);[reflexivity|exact E].
Qed.
End QaH6.
Module QaH7.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGk.
Definition Yc0Y {F}(s:state 64 F):=exists scratch,FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) /\YaJ(w2n scratch+32)(globals s).
Definition Yc0Z:=match Yi guestFn_ssz_init with Seq g _=>g|_=>panLang.Skip end.
Definition Yc0a:=match Yi guestFn_ssz_init with Seq _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Definition Yc0b f:=bool_decide(f=strlit "alloc" \/f=strlit "trap_with").
Lemma Yc0c:forallb(entry_ok(strlit "ssz_offs")Yc0b)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc0d {F}(s t:state 64 F)ret:mapped s ->Yc0Y s ->evaluate(Yi guestFn_ssz_init,s)=(Some(panSem.Return ret),t) ->Yc0Y t.
Proof.
intros M(old&S&hp&H&Gap&Fit)E.
change(evaluate(Seq Yc0Z(Seq(Yls(strlit "ssz_len_chunk")32)(Seq(Yls(strlit "ssz_offs")64)Yc0a)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yc0Z,s))as[r a]eqn:Guard in E.
pose proof(Ydq _(YbV 2)Yc0Z eq_refl s a r(proj1 M)Guard)as Data.
destruct r as[r|]in E,Guard,Data.
{ injection E as _<-;exists old;rewrite(f_equal snd Data:globals a=globals s);split;[exact S|exists hp;auto]. }
pose proof(YQ _ _ _ _ Guard M)as Ma;destruct(YaD(Yls(strlit "ssz_len_chunk")32)_ a t ret eq_refl E)as(b&First&E1).
destruct(YaD(Yls(strlit "ssz_offs")64)_ b t ret eq_refl E1)as(c&Second&Tail).
destruct(Ysx a b _ 32 hp(proj1 Ma)ltac:(rewrite(f_equal snd Data:globals a=globals s);exact H)Fit eq_refl First)as(Room1&Hi1&_&G1).
set(scratch:=Yab hp(n2w 32))in*;pose proof(YQ _ _ _ _ First Ma)as Mb.
destruct(Ysx b c _ 64 scratch(proj1 Mb)ltac:(rewrite G1,!FLOOKUP_UPDATE;reflexivity)Hi1 eq_refl Second)as(Room2&Hi2&_&G2).
pose proof(YQ _ _ _ _ Second Mb)as Mc.
assert(Floor:YaJ(w2n scratch+32)(globals c))by(exists(Yab scratch(n2w 64));split;[rewrite G2,!FLOOKUP_UPDATE;reflexivity|lia]).
exists scratch;split.
- rewrite(Yar _ _ Yc0c(Yc0a,c) (proj1 Mc)eq_refl _ _ Tail);change(FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch));rewrite G2,FLOOKUP_UPDATE;reflexivity.
- exact(YpQ _(YsP _)YMp(YbJD _)Yc0a eq_refl c t _ Mc Floor Tail Logic.I).
Qed.
End QaH7.
Module QaH8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Open Scope N_scope.
Fixpoint declared_literal key(prior:option(word 64))(ds:list(decl 64)):=match ds with|[]=>prior|panLang.Decl _ name e::tail=>declared_literal key(if decide(key=name)then match e with panLang.Const w=>Some w|_=>None end else prior)tail|_::tail=>declared_literal key prior tail end.
Lemma Yc0e {F} key ds(s t:state 64 F)prior:
(forall w,prior=Some w ->FLOOKUP(globals s)key=Some(ValWord w)) ->evaluate_decls s ds=Some t ->forall w,declared_literal key prior ds=Some w ->FLOOKUP(globals t)key=Some(ValWord w).
Proof.
revert s prior;induction ds as[|d ds IH];intros s prior Before E w Quote.
- injection E as<-;exact(Before w Quote).
- rewrite evaluate_decls_cons_cases in E;destruct d;cbn[declared_literal]in Quote;try solve[destruct(andb _ _)in E;[refine(IH _ _ _ E w Quote);exact Before|discriminate E]|exact(IH s prior Before E w Quote)].
destruct(eval _ _)as[v|]eqn:V in E;[|discriminate E];destruct(bool_decide _)in E;[|discriminate E].
refine(IH _ _ _ E w Quote);cbn[set_globals globals];intros x Lit;rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Same|Different].
+subst.
lazymatch type of V with eval _ ?e=_=>destruct e;try discriminate Lit end;injection Lit as<-;destruct(decide(m=m));[exact(eq_sym V)|congruence].
+destruct(decide _)as[Eq|Ne];[congruence|apply Before,Lit].
Qed.
Theorem Yc0f {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->FLOOKUP(globals t)(strlit "ssz_offs")=Some(ValWord(n2w 0)).
Proof. intro E;refine(Yc0e _ guestAst s t None _ E _ _);[intros w Bad;discriminate Bad|vm_compute;reflexivity]. Qed.
End QaH8.
Module QaH9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QaH7 QaH8 QfE Qdm QkK.
Definition Yc0g:prog 64:=discard "ssz_init" [].
Definition Yc0h:=match YEk with Seq _ tail=>tail|_=>panLang.Skip end.
Definition decode_mark:=invokes_name(strlit "decode_host_input").
Definition Yc0i f:=existsb(fun k=>bool_decide(f=k))(map strlit["mem_init";"sha256_init";"keccak_init";"alloc";"trap_with"]).
Definition Yc0j f:=bool_decide(f=strlit "ssz_init")||Yc0i f.
Definition Yc0k(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "ssz_init")).
Example workspace_path_checks:forallb(YaG decode_mark Yc0j)(functions guestAst)=true/\
forallb(entry_ok(strlit "ssz_offs")Yc0i)(functions guestAst)=true/\
forallb(entry_ok(strlit "ssz_offs")Yc0k)(functions guestAst)=true/\
keeps_key(strlit "ssz_offs")Yc0k Yc0h=true/\
forallb(YaG decode_mark QcG.writer_family)(functions guestAst)=true/\
excludes_site Yl1 Ymb Yc0h=true/\
YjY[]Yc0h=true/\Yhm Yc0h=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yc0l {F} a b(s dest:state 64 F)p:code s=Yh ->excludes_site decode_mark Yc0j a=true ->decode_mark p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C X Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 workspace_path_checks)_ _ _ _ C X Tail);congruence|eauto].
Qed.
Theorem Yc0m {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord(n2w 0)) ->decode_mark p=true ->reached QG.entry_call s p u ->Yc0Y u.
Proof.
intros M Base Initial Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(Yc0l Yf3 _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem)C)as Ca.
destruct(Yc0l Ymr _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha)Ca)as Cb.
destruct(Yc0l YmX _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)as Cc.
destruct(Yc0l Yc0g Yc0h c u p Cc eq_refl Mark T3)as(d&SSZ&T4).
destruct workspace_path_checks as(_&Pre&Post&PostSafe&Ex&NoInit&Marks&Pure).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord(n2w 0))).
{ pose proof(Yar _ _ Pre(YmX,b)Cb eq_refl _ _ Sponge)as Z3.
pose proof(Yar _ _ Pre(Ymr,a)Ca eq_refl _ _ Sha)as Z2.
pose proof(Yar _ _ Pre(Yf3,entry)C eq_refl _ _ Mem)as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(Ybwo entry a b c M Base Mem Sha Sponge)as(hp&Hp&Lo&Hi).
assert(Old:Yc0Y c)by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(32<=w2n hp<=w2n Yz);change(2701132496<=w2n hp)in Lo;lia]]).
destruct(YbE _ _ _ _ _ SSZ Logic.I)as(vs2&pc&ls2&sh2&rv&z&Args2&Look&Run&_& ->).
assert(Fn:FLOOKUP Yh(strlit "ssz_init")=Some([],(Yi guestFn_ssz_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cc Fn Look)as ->.
assert(Mc:mapped c)by(exact(YQ _ _ _ _ Sponge(YQ _ _ _ _ Sha(YQ _ _ _ _ Mem M)))).
destruct(Yc0d(set_locals ls2(dec_clock c))z rv Mc Old Run)as(scratch&Sc&Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc)as Cz.
set(d:=set_locals(locals c)z)in T4.
exists scratch;split;[rewrite(proj2(Yal _ _ Post Yc0h d p u Cz PostSafe T4));exact Sc|].
refine(Ynf Yc0h d(w2n scratch+32)Cz _ decode_mark Ex Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)Yc0h d q y Cz NoInit Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
End QaH9.
Module QaHA.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH9 QaFD QaFC QfE Qbj.
Definition Yc0n:=forallb(YaG decode_mark Ymb)(functions guestAst)=true.
Lemma Yc0o:Yc0n.
Proof. vm_compute;reflexivity. Qed.
Lemma decoder_excluded {F} p(s u:state 64 F):code s=Yh ->excludes_site decode_mark Ymb p=true ->reached p s Ygs u ->False.
Proof. intros C X R;pose proof(YaU _ _ Yc0o _ _ _ _ C X R)as Bad;discriminate Bad. Qed.
Definition Yc0p(p:prog 64):=forall F(s u:state 64 F),mapped s ->reached p s Ygs u ->panSem.ffi u=panSem.ffi s.
Lemma Yc0q p q:excludes_site decode_mark Ymb p=true ->host_check Ybr3 p=true ->Yc0p q ->Yc0p(Seq p q).
Proof.
intros X Safe Tail F s u M R;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(b&t&Edge&More)];[discriminate Bad|].
inversion Edge;subst;[exfalso;eapply decoder_excluded;[exact(proj1 M)|exact X|exact More]|].
match goal with Run:evaluate(p,s)=(None,?a) |- _=>exact(eq_trans(Tail F a u(YQ _ _ _ _ Run M)More)(Ybr0 _ _(Ybr4(panSem.ffi s))p Safe s a None M eq_refl Run Logic.I))end.
Qed.
Lemma Yc0r k sh e q:Yc0p q ->Yc0p(Dec k sh e q).
Proof.
intros Tail F s u M R;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(b&t&Edge&More)];[discriminate Bad|].
inversion Edge;subst;lazymatch type of More with reached _ ?st _ _=>exact(Tail F st u M More)end.
Qed.
Lemma Yc0s k sh args q:Yc0p q ->Yc0p(DecCall k sh(strlit "alloc")args q).
Proof.
intros Tail F s u M R;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(b&t&Edge&More)];[discriminate Bad|].
inversion Edge;subst.
- match goal with En:QJ.entry_call s _ _ _ _ _|- _=>exfalso;lazymatch type of More with reached ?body ?en _ _=>exact(decoder_excluded body en u(proj1 M) (Yer _ _ Yc0o _ _ _ _ _ _(proj1 M)En eq_refl)More)end end.
- lazymatch goal with En:QJ.entry_call s _ _ ?pc _ _|- _=>destruct En as(vs&Args&Look&_);rewrite(proj1 M)in Look;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Yew Look)as Eq;subst pc end.
lazymatch goal with Run:evaluate(Yi guestFn_alloc,?st)=(Some(panSem.Return ?v),?z) |- _=>lazymatch type of More with reached _ ?bound _ _=>exact(eq_trans(Tail F bound u(YQ _ _ _ _ Run M)More)(YaMx st z v(proj1 M)Run))end end.
Qed.
Lemma Yc0t:Yc0p Ygs.
Proof.
intros F s u M R;destruct(Ya2 _ _ _ _ R)as[(_& <-)|(p&t&Edge&More)];[reflexivity|].
inversion Edge;subst.
- match goal with En:QJ.entry_call s _ _ _ _ _|- _=>exfalso;lazymatch type of More with reached ?body ?en _ _=>exact(decoder_excluded body en u(proj1 M) (Yer _ _ Yc0o _ _ _ _ _ _(proj1 M)En eq_refl)More)end end.
- exfalso;eapply decoder_excluded;[|exact(eq_refl:excludes_site decode_mark Ymb Ya1Z=true)|exact More].
exact(YP _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root Ygs s)Edge)).
Qed.
Lemma Yc0u:Yc0p(Seq Ygs YnP).
Proof.
intros F s u M R;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(p&t&Edge&More)];[discriminate Bad|];inversion Edge;subst.
- exact(Yc0t F _ u M More).
- exfalso;eapply decoder_excluded;[|exact(eq_refl:excludes_site decode_mark Ymb YnP=true)|exact More].
exact(YP _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root(Seq Ygs YnP)s)Edge)).
Qed.
Theorem Yc0v:Yc0p(Yi guestFn_main).
Proof. repeat first[exact Yc0u|apply Yc0q;[reflexivity|vm_compute;reflexivity|]|apply Yc0s|apply Yc0r]. Qed.
End QaHA.
Module QaHB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import QaH9.
Example decoder_init_exclusion:forallb(YaG decode_mark Yjn)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_writer_exclusion:forallb(YaG decode_mark Qi3.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc0w {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->decode_mark p=true ->reached QG.entry_call s p u ->Ygg u.
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Yf3 YnL)x p u)in Tail end.
destruct(Ya2 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaU decode_mark Yjn decoder_init_exclusion Yf3(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Yf3,?st)=(None,?a) |- _=>pose proof(Yx1 st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:Ygg a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YUe YnL a 0)by(apply(Yb2I YnL a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbL3 YnL a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybcw YnL a 0 C B Rel decode_mark decoder_writer_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End QaHB.
Module Qft.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QGs.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(YaG transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->transaction_array_mark p=true ->exists d c,reached root start Ygs d/\evaluate(Ygs,d)=(None,c) /\reached YnP c p u.
Lemma crosses_sequence a b:excludes_site transaction_array_mark outside_array_callers a=true ->crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ array_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:transaction_array_mark(DecCall k sh(strlit "alloc")args b)=false ->crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaU _ _ array_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq Ygs YnP).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaU _ _ array_excluded_callers Ygs _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yi guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End Qft.
Module QaHC.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGa QaGy QaN Qgy Qay QaY QaC.
Lemma Y9F {F} k sh e q root(start s t:state 64 F)ret:reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->exists v u,eval s e=Some v/\reached root start q(set_var k v s) /\evaluate(q,set_var k v s)=(Some(panSem.Return ret),u) /\Yy t=Yy u.
Proof.
intros R Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Ev&Body& ->).
destruct(YDD _ _ _ _ _ _ _ _ _ R Run)as(v2&u2&Ev2&Sh&At&Body2).
rewrite Ev in Ev2;injection Ev2 as<-;exists v,u;auto.
Qed.
Lemma Yc0x {F}(start s t:state 64 F)si np len ret:reached QG.entry_call start Y34 s ->Ya s(strlit "si")si ->Ya s(strlit "np")np ->Ya s(strlit "nlen")len ->evaluate(Y34,s)=(Some(panSem.Return ret),t) ->exists u last lo vh rq,reached QG.entry_call start Ybym u/\evaluate(Ybym,u)=(Some(panSem.Return ret),last) /\
Yy t=Yy last/\globals u=globals s/\Ya u(strlit "si")si/\Ya u(strlit "np")np/\Ya u(strlit "nlen")len/\
Ya u(strlit "o_pl")lo/\Ya u(strlit "o_vh")vh/\Ya u(strlit "o_rq")rq.
Proof.
intros Site Si Np Len E;destruct(Y9F _ _ _ _ _ _ _ _ _ Site E)as(v0&t0&V0&R0&E0&D0);destruct(Yxh _ _ _ _ V0)as(lo& ->).
destruct(Y9F _ _ _ _ _ _ _ _ _ R0 E0)as(v1&t1&V1&R1&E1&D1);destruct(Yxh _ _ _ _ V1)as(vh& ->).
destruct(Y9F _ _ _ _ _ _ _ _ _ R1 E1)as(v2&t2&V2&R2&E2&D2);destruct(Yxh _ _ _ _ V2)as(rq& ->).
lazymatch type of E2 with evaluate(_,?u)=_=>exists u,t2,lo,vh,rq end.
split;[exact R2|];split;[exact E2|];split;[exact(eq_trans D0(eq_trans D1 D2))|];split;[reflexivity|].
repeat split;repeat first[apply YaS|apply Yat;[discriminate|]|assumption].
Qed.
End QaHC.
Module QaHD.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaHC QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD.
Definition Yc0y:=Yi guestFn_decode_stateless_input.
Theorem Yc0z {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:mapped start ->reached QG.entry_call start Yc0y s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yo s si ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n p+w2n n<=w2n limit ->evaluate(Yc0y,s)=(Some(panSem.Return ret),t) ->exists u,reached QG.entry_call start Ybyx u/\evaluate(Ybyx,u)=(Some(panSem.Return ret),t) /\globals u=globals s/\
Ya u(strlit "p")(p+n2w 2)%w/\Ya u(strlit "len")(n-n2w 2)%w/\w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit.
Proof.
intros M R0 Sc Hp P Len Room E0;pose proof(proj1(path_mapped _ _ _ _ M R0))as C.
destruct(YaD(Ybz1 0) (YIO 1)s t ret eq_refl E0)as(s1&H0&E1).
assert(R1:reached QG.entry_call start(YIO 1)s1)by(eapply reached_child;[exact R0|exact(seq_right_run _ _ _ _ H0)]).
destruct(YaD(Ybz1 1) (YIO 2)s1 t ret eq_refl E1)as(s2&H1&E2).
assert(R2:reached QG.entry_call start(YIO 2)s2)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ H1)]).
destruct(YaD(Ybz1 2) (YIO 3)s2 t ret eq_refl E2)as(s3&H2&E3).
assert(R3:reached QG.entry_call start(YIO 3)s3)by(eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ H2)]).
destruct(YaD(Ybz1 3) (YIO 4)s3 t ret eq_refl E3)as(s4&H3&E4).
assert(R4:reached QG.entry_call start(YIO 4)s4)by(eapply reached_child;[exact R3|exact(seq_right_run _ _ _ _ H3)]).
destruct(YaD(Ybz1 4) (YIO 5)s4 t ret eq_refl E4)as(s5&H4&E5).
assert(R5:reached QG.entry_call start(YIO 5)s5)by(eapply reached_child;[exact R4|exact(seq_right_run _ _ _ _ H4)]).
destruct(YaD(Ybz1 5) (YIO 6)s5 t ret eq_refl E5)as(s6&H5&E6).
assert(R6:reached QG.entry_call start(YIO 6)s6)by(eapply reached_child;[exact R5|exact(seq_right_run _ _ _ _ H5)]).
destruct(YaD(Ybz1 6) (YIO 7)s6 t ret eq_refl E6)as(s7&H6&E7).
assert(R7:reached QG.entry_call start(YIO 7)s7)by(eapply reached_child;[exact R6|exact(seq_right_run _ _ _ _ H6)]).
destruct(YWX _ _ _ _ C H0)as(G& ->);destruct(YWX _ _ _ _ C H1)as(_& ->).
assert(Big:2<=w2n n).
{ change(eval s(Cmp Lower(loc "len")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))in G;cbn[eval loc]in G;rewrite Len in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 2:word 64))with 2 in G;destruct(N.ltb_spec(w2n n)2);[discriminate G|lia]. }
destruct(YcY _ _ _ _ H2)as(v&V& ->);pose proof(Ybe s(strlit "p")p(n2w 2)P)as Val;change(eval s(increment(strlit "p")(n2w 2))=Some v)in V;rewrite Val in V;injection V as<-.
set(a:=set_var(strlit "p")(ValWord(p+n2w 2)%w)s)in*.
assert(La:Ya a(strlit "len")n)by(apply Yat;[discriminate|exact Len]).
destruct(YcY _ _ _ _ H3)as(v&V& ->);cbn[eval extra.OPT_MMAP]in V;rewrite La in V;change(Some(ValWord(n-n2w 2)%w)=Some v)in V;injection V as<-.
set(b:=set_var(strlit "len")(ValWord(n-n2w 2)%w)a)in*.
destruct(YWX b _ _ _ C H4)as(_& ->).
destruct(Ybl _ _ _ _ H5)as(L6&G6);destruct(Ybl _ _ _ _ H6)as(L7&G7).
assert(Lb:Ya s7(strlit "len")(n-n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply YaS).
assert(Pb:Ya s7(strlit "p")(p+n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply Yat;[discriminate|apply YaS]).
assert(Bound:w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit)by(rewrite Yq by(pose proof(w2n_lt limit);lia);rewrite word_sub_w2n by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64))with 2;lia).
exists s7;split;[exact R7|];split;[exact E7|];split;[rewrite G7,G6;reflexivity|];auto.
Qed.
End QaHD.
Module QaHE.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaHD Qjj.
Definition Yc10 input(start final:state 64 HostMemory)base scratch:=let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in
exists entry last ret,reached QG.entry_call start Yc0y entry/\
evaluate(Yc0y,entry)=(Some(panSem.Return ret),last) /\memory final=memory last/\
Ya entry(strlit "p")base/\Ya entry(strlit "len")(n2w(LENGTH input)) /\
FLOOKUP(globals entry)(strlit "ssz_offs")=Some(ValWord scratch) /\Yo entry si/\
YaC0 entry base input 0(YzF input) /\
w2n scratch+32<=w2n base/\w2n base+YzF input+8<=w2n si/\w2n si<=w2n Yz/\YzF input<=134217712.
Theorem Yc11 input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start YZE s ->Yo s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yz ->be s=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YZE,s)=(Some(panSem.Return ret),t) ->Yc10 input start t base scratch.
Proof.
intros M R Hp Sc Low Fit BE Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&sh&val&z&last&Args&Look&Visit&Call&_&Cont&Body& ->).
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(proj2(YaN0 input base en z val C Hp Al BE Oracle Host Dom Call))as Bytes;destruct(Ybz3 input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&Hnew&Space&Limit&Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Cb:code b=Yh)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_memory _ _ _ _ _ Body)as(args&pc2&ls2&sh2&end_&Args2&Look2&Run&Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yh(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>exists entry,end_,ret end.
split;[exact EndR|];split;[exact Run|];split;[exact Mem|];split;[reflexivity|];split;[reflexivity|].
split;[exact(eq_trans Snew Sc)|];split;[exact Hnew|];split;[exact Bytes|];repeat split;assumption.
Qed.
End QaHE.
Module QaHF.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaHC QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD Qjj Qjd Qak Qpb QaG.
Import GasLimit.
Theorem Yc12 {F} input(start s t:state 64 F)scratch p n(limit:word 64)ret:mapped start ->reached QG.entry_call start Yc0y s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+8<dimword 64 ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n p+w2n n<=w2n limit ->YaC0 s p input 0(w2n n) ->evaluate(Yc0y,s)=(Some(panSem.Return ret),t) ->Y35 input=18/\ exists u,reached QG.entry_call start Ybyx u/\ evaluate(Ybyx,u)=(Some(panSem.Return ret),t) /\
globals u=globals s/\Ya u(strlit "p")(p+n2w 2)%w/\Ya u(strlit "len")(n-n2w 2)%w/\
w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit/\
(forall a,a<>scratch ->a<>(scratch+n2w 8)%w ->memory u a=memory s a).
Proof.
intros M R0 Sc Scratch P Len Room Bytes E0;pose proof(proj1(path_mapped _ _ _ _ M R0))as C.
destruct(YaD(Ybz1 0) (YIO 1)s t ret eq_refl E0)as(s1&H0&E1).
assert(R1:reached QG.entry_call start(YIO 1)s1)by(eapply reached_child;[exact R0|exact(seq_right_run _ _ _ _ H0)]).
destruct(YaD(Ybz1 1) (YIO 2)s1 t ret eq_refl E1)as(s2&H1&E2).
assert(R2:reached QG.entry_call start(YIO 2)s2)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ H1)]).
destruct(YaD(Ybz1 2) (YIO 3)s2 t ret eq_refl E2)as(s3&H2&E3).
assert(R3:reached QG.entry_call start(YIO 3)s3)by(eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ H2)]).
destruct(YaD(Ybz1 3) (YIO 4)s3 t ret eq_refl E3)as(s4&H3&E4).
assert(R4:reached QG.entry_call start(YIO 4)s4)by(eapply reached_child;[exact R3|exact(seq_right_run _ _ _ _ H3)]).
destruct(YaD(Ybz1 4) (YIO 5)s4 t ret eq_refl E4)as(s5&H4&E5).
assert(R5:reached QG.entry_call start(YIO 5)s5)by(eapply reached_child;[exact R4|exact(seq_right_run _ _ _ _ H4)]).
destruct(YaD(Ybz1 5) (YIO 6)s5 t ret eq_refl E5)as(s6&H5&E6).
assert(R6:reached QG.entry_call start(YIO 6)s6)by(eapply reached_child;[exact R5|exact(seq_right_run _ _ _ _ H5)]).
destruct(YaD(Ybz1 6) (YIO 7)s6 t ret eq_refl E6)as(s7&H6&E7).
assert(R7:reached QG.entry_call start(YIO 7)s7)by(eapply reached_child;[exact R6|exact(seq_right_run _ _ _ _ H6)]).
destruct(YWX _ _ _ _ C H0)as(G& ->);destruct(YWX _ _ _ _ C H1)as(_& ->).
assert(Big:2<=w2n n).
{ change(eval s(Cmp Lower(loc "len")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))in G;cbn[eval loc]in G;rewrite Len in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 2:word 64))with 2 in G;destruct(N.ltb_spec(w2n n)2);[discriminate G|lia]. }
destruct(YcY _ _ _ _ H2)as(v&V& ->);pose proof(Ybe s(strlit "p")p(n2w 2)P)as Val;change(eval s(increment(strlit "p")(n2w 2))=Some v)in V;rewrite Val in V;injection V as<-.
set(a:=set_var(strlit "p")(ValWord(p+n2w 2)%w)s)in*.
assert(La:Ya a(strlit "len")n)by(apply Yat;[discriminate|exact Len]).
destruct(YcY _ _ _ _ H3)as(v&V& ->);cbn[eval extra.OPT_MMAP]in V;rewrite La in V;change(Some(ValWord(n-n2w 2)%w)=Some v)in V;injection V as<-.
set(b:=set_var(strlit "len")(ValWord(n-n2w 2)%w)a)in*.
destruct(YWX b _ _ _ C H4)as(Size& ->).
destruct(Ybl _ _ _ _ H5)as(L6&G6);destruct(Ybl _ _ _ _ H6)as(L7&G7).
assert(Lb:Ya s7(strlit "len")(n-n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply YaS).
assert(Pb:Ya s7(strlit "p")(p+n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply Yat;[discriminate|apply YaS]).
assert(Bound:w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit)by(rewrite Yq by(pose proof(w2n_lt limit);lia);rewrite word_sub_w2n by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64))with 2;lia).
assert(Nb:Ya b(strlit "len")(n-n2w 2)%w)by apply YaS.
destruct(YOy _ _ _ Size)as(short&fixed&Ns&Fixed&Enough).
change(Ya b(strlit "len")short)in Ns;unfold Ya in Nb,Ns;rewrite Nb in Ns;injection Ns as<-;injection Fixed as<-.
change(w2n(n2w 16:word 64))with 16 in Enough;rewrite word_sub_w2n in Enough by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64))with 2 in Enough.
assert(Bp:Ya b(strlit "p")(p+n2w 2)%w)by(unfold b,a;apply Yat;[discriminate|apply YaS]).
assert(Read:eval b(YaBz(strlit "p"))=Some(ValWord(n2w(le32 input 2))))by(apply(YaC1 b _ _ input 2 Bp);exact(YaC2 s p input 0(w2n n)2 4 Bytes ltac:(lia))).
destruct(YbK _ _ _ _ _ _(Sc:eval b(Var Global(strlit "ssz_offs"))=Some(ValWord scratch))Read H5)as(_&First&Miss).
assert(A8:eval s6(YbyK 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval s6(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn[eval extra.OPT_MMAP];rewrite G6,(Sc:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));(change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity). }
destruct(YtR _ _ _ _ H6)as(v&V);destruct(Yxh _ _ _ _ V)as(w& ->).
destruct(YbK _ _ _ _ _ _ A8 V H6)as(_&_&Other).
destruct(YaD Ybyy Ybyz s7 t ret eq_refl E7)as(u&Check&_).
assert(Args:extra.OPT_MMAP(eval s7)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord(n-n2w 2)%w])by(cbn[extra.OPT_MMAP eval loc];rewrite G7,G6,(Sc:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch)),Lb;reflexivity).
pose proof(proj1(path_mapped _ _ _ _ M R7))as C7.
destruct(Ybyi s7 u _ scratch(n2w 16) (n-n2w 2)%w 2(p+n2w 2)%w limit C7 Args ltac:(lia)Check Bound)as(_&F0&_).
pose proof(Ydq _(YbV 5)Ybyy eq_refl s7 u _ C7 Check)as Data.
assert(Ne:scratch<>(scratch+n2w 8)%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by exact Scratch;lia).
rewrite(f_equal fst Data:memory u=memory s7),Other,First in F0 by exact Ne.
injection F0 as Eq;rewrite N.mod_small in Eq by(pose proof(YaBt input 2);change(le32 input 2<18446744073709551616);lia).
split;[unfold Y35;change(16 mod dimword 64)with 16 in Eq;lia|].
exists s7;split;[exact R7|];split;[exact E7|];split;[rewrite G7,G6;reflexivity|];split;[exact Pb|];split;[exact Lb|];split;[exact Bound|].
intros addr Off0 Off8;rewrite Other,Miss by assumption;reflexivity.
Qed.
Theorem Yc13 {F} input(start s t:state 64 F)scratch p n(limit:word 64)ret:mapped start ->reached QG.entry_call start Yc0y s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+8<dimword 64 ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n p+w2n n<=w2n limit ->YaC0 s p input 0(w2n n) ->evaluate(Yc0y,s)=(Some(panSem.Return ret),t) ->Y35 input=18.
Proof. intros M At Sc Space P Len Room Bytes Run;exact(proj1(Yc12 input start s t scratch p n limit ret M At Sc Space P Len Room Bytes Run)). Qed.
End QaHF.
Module QQw.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHE QaHF QaHD Qjj.
Lemma reached_byte_order {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intros R;induction R;[reflexivity|];rewrite<-IHR;destruct H;try reflexivity;match goal with E:evaluate(_,?st)=(_,?z) |- _=>destruct(evaluate_invariants _ _ _ _ E)as(_&_&Endian&_);exact Endian end.
Qed.
Lemma Yc14 {F} ds(s t:state 64 F):evaluate_decls s ds=Some t ->be t=be s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as<-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
Theorem Yc15 input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start(Yi guestFn_decode_host_input)s ->Yo s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yz ->be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate((Yi guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->Yc10 input start t base scratch.
Proof.
intros M R Hp Sc Gap Fit BE Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaD Y8f YZE s t ret eq_refl E)as(a&Pre&Tail).
assert(Ra:reached QG.entry_call start YZE a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc0V(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa&Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
exact(Yc11 input start a t base scratch ret M Ra ltac:(unfold Yo;rewrite(Yc0U s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(Yc0U s a _(proj1 Ms)Pre);exact Sc)Gap Fit(eq_trans(reached_byte_order _ _ _ _ Ra)BE)Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem Yc16 input(start s t:state 64 HostMemory)base scratch:mapped start ->reached QG.entry_call start Ygs s ->Yo s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yz ->be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Ygs,s)=(None,t) ->Yc10 input start t base scratch.
Proof.
intros M Site Hp Sc Gap Fit BE Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Ygs in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Ybqr L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(Yc15 input start en u base scratch rv M At Hp Sc Gap Fit BE Al O H Dom Run)as Bytes end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
exact Bytes.
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exfalso;eapply(Y7l Ya1Z);[reflexivity|exact E].
Qed.
Theorem Yc17 input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ygs s ->evaluate(Ygs,s)=(None,t) ->exists base scratch,Yo s base/\ Yc10 input(set_clock k s0)t base scratch.
Proof.
intros D At Run;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.Yae _ _ _ D).
destruct(Yc0m start s Ygs M Base(Yc0f _ _ D)eq_refl At)as(scratch&Sc&base&Hp&Low&Fit).
destruct(Yc0w start s Ygs M Base eq_refl At)as(hp&Ptr&_&_&Align).
unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc0v HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(YbrC _ _ _ D))).
exists base,scratch;split;[exact Hp|].
exact(Yc16 input start s t base scratch M At Hp Sc Low Fit(Yc14 _ _ _ D)Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity)
(eq_trans(Yaj8 _ _ _ _ At)(Yalg guestAst _ s0 D))Run).
Qed.
Theorem Yc18 input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ygs s ->evaluate(Ygs,s)=(None,t) ->Y35 input=18.
Proof.
intros D At Run;destruct(Yc17 input ctxt s0 k s t D At Run)as(base&scratch&_&en&last&ret&Visit&Ev&Mem&P&Len&Sc&Hp&Bytes&Low&Room&Cap&Size).
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
exact(Yc13 input _ en last scratch base(n2w(LENGTH input))si ret M Visit Sc
ltac:(change(w2n Yz)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia)P Len ltac:(unfold YzF in Room;lia)Bytes Ev).
Qed.
Corollary Yc19 input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ygs s ->evaluate(Ygs,s)=(None,t) ->YzF input<=134217712.
Proof.
intros D At Run;destruct(Yc17 input ctxt s0 k s t D At Run)as(base&scratch&_&en&last&ret&Visit&Ev&Mem&P&Len&Sc&Hp&Bytes&Low&Room&Cap&Size);exact Size.
Qed.
End QQw.
Module QaHG.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qft QGs Qax Qaa QkK Qab QtQ Qbj Qbw.
Definition attempt_body:=Yi guestFn_run_attempt.
Definition forwards_attempt_input(q:prog 64):=forall F(s u:state 64 F)p si,code s=Yh ->Ya s(strlit "si")si ->reached q s p u ->transaction_array_mark p=true ->exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Lemma forwards_attempt_here:forwards_attempt_input attempt_body.
Proof. intros F s u p si C Si Path _;exists s;repeat split;assumption. Qed.
Lemma forwards_decl k sh e q:k<>strlit "si" ->forwards_attempt_input q ->forwards_attempt_input(Dec k sh e q).
Proof.
intros Ne Next F s u p si C Si Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C ltac:(apply Yat;assumption)Tail Mark)end.
Qed.
Lemma forwards_left q rest:excludes_site transaction_array_mark outside_array_callers rest=true ->forwards_attempt_input q ->forwards_attempt_input(Seq q rest).
Proof.
intros Ex Next F s u p si C Si Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
assert(Cz:code z=Yh)by(eapply Yfi;eassumption).
inversion Edge;subst;[eapply Next;eassumption|].
pose proof(YaU _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence.
Qed.
Lemma forwards_entry {F} f child sh(s u:state 64 F)si pc ls rt p:FLOOKUP Yh f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->code s=Yh ->Ya s(strlit "si")si ->QJ.entry_call s f[loc "si"]pc ls rt ->reached pc(set_locals ls(dec_clock s))p u ->transaction_array_mark p=true ->exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Proof.
intros Fn Next C Si(vs&Args&Look&_)Tail Mark;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body L S;subst pc ls rt|discriminate].
lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C eq_refl Tail Mark)end.
Qed.
Lemma forwards_handler dst tag key handler f child sh:FLOOKUP Yh f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->excludes_site transaction_array_mark outside_array_callers handler=true ->forwards_attempt_input(panLang.Call(Some(dst,Some(tag,(key,handler))))f[loc "si"]).
Proof.
intros Fn Next Ex F s u p si C Si Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
assert(Cz:code z=Yh)by(eapply Yfi;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaU _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
Lemma forwards_binding key sh f child rt q:FLOOKUP Yh f=Some([(strlit "si",One)],(child,rt)) ->forwards_attempt_input child ->transaction_array_mark(DecCall key sh f[loc "si"]q)=false ->excludes_site transaction_array_mark outside_array_callers q=true ->forwards_attempt_input(DecCall key sh f[loc "si"]q).
Proof.
intros Fn Next NotHere Ex F s u p si C Si Path Mark;destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[congruence|].
assert(Cz:code z=Yh)by(eapply Yfi;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaU _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
End QaHG.
Module QaHH.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qft QGs Qax Qaa QkK Qab QtQ Qbj Qbw QaHG QY QcX QRm QdS.
Definition attempt_validation:=match attempt_body with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Lemma attempt_validation_prefix:attempt_body=Dec(strlit "pl")One(Ykh(strlit "si")0)(Seq panLang.Skip attempt_validation).
Proof. reflexivity. Qed.
Lemma attempt_reads_payload {F}(s u:state 64 F)p si pl:reached attempt_body s p u ->transaction_array_mark p=true ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->let v:=set_var(strlit "pl")(ValWord pl)s in
reached attempt_validation v p u/\Ya v(strlit "pl")pl/\Ya v(strlit "si")si.
Proof.
intros Path Mark Si M v;rewrite attempt_validation_prefix in Path.
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with H:eval _ _=Some ?w|-_=>destruct(Yg4 _ _ _ H)as(ptr& ->);pose proof(Yme _ _ _ _(Ybe _ _ _(n2w 0)Si)H)as X;rewrite(proj1 WORD_ADD_0),M in X;injection X as<- end.
split;[|split;[apply YaS|apply Yat;[discriminate|exact Si]]].
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(a&t&Step&More)];[discriminate Mark|].
inversion Step;subst.
- destruct(Ya2 _ _ _ _ More)as[(<- &_)|(q&z&Impossible&_)];[discriminate Mark|inversion Impossible].
- match goal with H:evaluate(panLang.Skip,_)=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;injection H as<- end;exact More.
Qed.
End QaHH.
Module QaHI.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qft QGs Qax Qaa QkK Qab QtQ Qbj Qbw QaHG QY QcX QRm QdS QaHH Qpb.
Definition headers_body:=Yi guestFn_validate_headers.
Definition headers_result_shape:=Comb[One;One].
Definition headers_after:=match attempt_validation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example headers_prefix:attempt_validation=DecCall(strlit "vh")headers_result_shape(strlit "validate_headers")
[Ykh(strlit "si")72;Ykh(strlit "si")80]headers_after.
Proof. reflexivity. Qed.
Lemma returning_header_count {F}(s t:state 64 F)ret:evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->exists n,Ya s(strlit "n")n/\w2n n<=256.
Proof.
intro E;destruct(YMm _ _ _ _ _ _ _ E)as(Test&_).
destruct(YOy _ _ _ Test)as(x&n&X&N&Le).
cbn[eval]in X;injection X as<-;exists n;split;[exact N|exact Le].
Qed.
Lemma headers_source_lookup(arr n:word 64)pc ls rt:lookup_code Yh(strlit "validate_headers")[ValWord arr;ValWord n]=Some(pc,(ls,rt)) ->pc=headers_body/\ls=(FEMPTY|+ (strlit "arr",ValWord arr) |+ (strlit "n",ValWord n)) /\rt=headers_result_shape.
Proof.
unfold lookup_code;assert(H:FLOOKUP Yh(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,headers_result_shape)))by(vm_compute;reflexivity).
rewrite H;destruct(_&&_)%bool;[intros E;injection E as<- <- <-;repeat split;reflexivity|discriminate].
Qed.
Theorem attempt_passes_headers {F}(s u:state 64 F)p si:code s=Yh ->Ya s(strlit "si")si ->reached attempt_validation s p u ->transaction_array_mark p=true ->exists arr n en mid ret,Yj s si 72=panSem.Word arr/\Yj s si 80=panSem.Word n/\w2n n<=256/\
code en=code s/\memaddrs en=memaddrs s/\memory en=memory s/\globals en=globals s/\Ya en(strlit "arr")arr/\Ya en(strlit "n")n/\
evaluate(headers_body,en)=(Some(panSem.Return ret),mid) /\
reached headers_after(set_var(strlit "vh")ret(set_locals(locals s)mid))p u.
Proof.
intros C Si Path Mark;rewrite headers_prefix in Path.
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yer _ _ array_excluded_callers _ _ _ _ _ _ C E eq_refl)as X end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaU _ _ array_excluded_callers _ en p u C X Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&_)end.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(Ykh(strlit "si")72))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(Ykh(strlit "si")80))as[b|]eqn:B;[|discriminate Args].
destruct(Yg4 _ _ _ A)as(arr& ->);destruct(Yg4 _ _ _ B)as(n& ->);injection Args as<-.
rewrite C in Look;apply headers_source_lookup in Look as(-> & -> &Shape).
match goal with E:evaluate(headers_body,?en)=(Some(panSem.Return ?ret),?mid)|-_=>exists arr,n,en,mid,ret;destruct(returning_header_count _ _ _ E)as(v&V&Le);change(Some(ValWord n)=Some(ValWord v))in V;injection V as<- end.
split;[exact(Yme _ _ _ _(Ybe _ _ _ _ Si)A)|].
split;[exact(Yme _ _ _ _(Ybe _ _ _ _ Si)B)|].
repeat split;assumption||reflexivity.
Qed.
End QaHI.
Module QBA.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QoM Qdd QaG QZ QaL QT QU QQ.
Open Scope N_scope.
 
Fixpoint stores_at_offsets(key:mlstring) (limit:N) (p:prog 64) :bool:=match p with|Seq(Store addr _)tail=>match Yyo key addr with|Some off=> (off<=? limit) &&stores_at_offsets key limit tail|None=>false end|panLang.Return _=>true|_=>false end.
Theorem Yc1A {F} key limit p:stores_at_offsets key limit p=true ->forall(s t:state 64 F)base r,mapped s ->Ya s key base ->w2n base+limit<dimword 64 ->evaluate(p,s)=(r,t) ->forall a,w2n a<w2n base ->memory t a=memory s a.
Proof.
induction p;intros Q st t base r M K Room E a Low;try discriminate Q.
- destruct p1;try discriminate Q;cbn[stores_at_offsets]in Q.
destruct(Yyo key e)as[off|]eqn:Addr;[|discriminate Q].
apply andb_true_iff in Q as(Le&Tail);apply N.leb_le in Le.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Store e e0,st))as[res u]eqn:Store.
assert(Frame:locals u=locals st/\ memory u a=memory st a).
{ rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store.
rewrite(Yae5 _ _ _ _ _ Addr K)in Store.
destruct(eval st e0);[|injection Store as<- <-;auto].
cbn[ValWord]in Store;rewrite(proj2 M)in Store;destruct(mem_stores _ _ _ _)as[m|]eqn:W;
[|injection Store as<- <-;auto].
injection Store as<- <-;split;[reflexivity|].
assert(B:w2n base<=w2n(base+n2w off)%w)by(rewrite Yq by lia;lia).
exact(stores_above _ _ _ _ _ B W a Low).
}
destruct Frame as(Loc&Mem);destruct res;[injection E as<- <-;exact Mem|].
rewrite(IHp2 Tail u t base r(YQ _ _ _ _ Store M)ltac:(unfold Ya;rewrite Loc;exact K)Room E a Low);exact Mem.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;reflexivity.
Qed.
Definition Yc1B p:=p=Yi guestFn_ec_set_infinity \/p=Yi guestFn_ec_set_affine.
Corollary Yc1C {F} p(s t:state 64 F)pt r:Yc1B p ->mapped s ->Ya s(strlit "pt")pt ->w2n pt+96<=dimword 64 ->evaluate(p,s)=(r,t) ->forall a,w2n a<w2n pt ->memory t a=memory s a.
Proof.
intros Init M P Room;apply(Yc1A(strlit "pt")64 p);try assumption;[destruct Init as[->| ->];reflexivity|lia].
Qed.
End QBA.
Module QaHJ.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qft QGs Qax Qaa QkK Qab QtQ Qbj Qbw QaHG QY QcX QRm QdS QaHI Qaw Qae QoM Qdd QaG Qah Qbe QaO QQ QaL QBA.
Definition Yc1D key size p:=forall F(s t:state 64 F)r(base a:word 64),mapped s ->Ya s key base ->w2n base+size<=dimword 64 ->w2n a<w2n base ->evaluate(p,s)=(r,t) ->memory t a=memory s a/\globals t=globals s.
Lemma Yc1E key size p:arithmetic_read_only(arithmetic_reader 8)p=true ->Yc1D key size p.
Proof.
intros Q F s t r base a M H Fit Low E.
pose proof(Ydq _(YbV 8)p Q s t r(proj1 M)E)as D.
unfold Yy in D;injection D as Mem G;rewrite Mem;auto.
Qed.
Lemma record_store key size addr e off:Yyo key addr=Some off ->off<size ->Yc1D key size(panLang.Store addr e).
Proof.
intros A O F s t r base a M K Fit Low E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yae5 _ _ _ _ _ A K)in E.
destruct(eval s e);[|injection E as<- <-;auto];cbn[ValWord]in E;rewrite(proj2 M)in E.
destruct(mem_stores _ _ _ _)eqn:W;[|injection E as<- <-;auto].
injection E as<- <-;split;[|reflexivity];eapply stores_above;[|exact W|exact Low];rewrite Yq by lia;lia.
Qed.
End QaHJ.
Module QaHK.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qft QGs Qax Qaa QkK Qab QtQ Qbj Qbw QaHG QY QcX QRm QdS QaHI Qaw Qae QoM Qdd QaG Qah Qbe QaO QQ QaL QBA QaHJ QcV Qmw QrU Qau Qay QcD.
Ltac header_field_program callee:=first[apply YaF2;apply(Ydq _(YbV 5));vm_compute;reflexivity|apply YaF8;[first[exact callee|apply YaF3;apply(YbV 5);vm_compute;reflexivity]|header_field_program callee]
|apply YaF5;header_field_program callee|apply YaF6;header_field_program callee|apply YaF7;header_field_program callee|apply YaF9;header_field_program callee].
Lemma Yc1F {F}:@frame_call F(strlit "hdr_uint_field").
Proof.
apply(YaFB _[(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yi guestFn_hdr_uint_field) (Comb[One;One]));[vm_compute;reflexivity|].
unfold Yi;cbn[guestFn_hdr_uint_field body];header_field_program(@YXY F).
Qed.
Lemma Yc1G {F}:@frame_call F(strlit "hdr_bytes_field").
Proof.
apply(YaFB _[(strlit "arr",One);(strlit "i",One);(strlit "width",One)] (Yi guestFn_hdr_bytes_field) (One));[vm_compute;reflexivity|].
unfold Yi;cbn[guestFn_hdr_bytes_field body];header_field_program(@YXY F).
Qed.
Lemma Yc1H {F}:@frame_call F(strlit "hdr_raw_field").
Proof.
apply(YaFB _[(strlit "arr",One);(strlit "i",One)] (Yi guestFn_hdr_raw_field) (Comb[One;One]));[vm_compute;reflexivity|].
unfold Yi;cbn[guestFn_hdr_raw_field body];header_field_program(@YXY F).
Qed.
Lemma Yc1I {F}:@frame_call F(strlit "hdr_word_field").
Proof.
apply(YaFB _[(strlit "arr",One);(strlit "i",One)] (Yi guestFn_hdr_word_field) (One));[vm_compute;reflexivity|].
unfold Yi;cbn[guestFn_hdr_word_field body];header_field_program(@Yc1F F).
Qed.
Lemma Yc1J {F}:@frame_call F(strlit "hdr_u256_field").
Proof.
apply(YaFB _[(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yi guestFn_hdr_u256_field) (Comb[One;One;One;One]));[vm_compute;reflexivity|].
unfold Yi;cbn[guestFn_hdr_u256_field body];header_field_program(@Yc1F F).
Qed.
End QaHK.
Module QaHL.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qft QGs Qax Qaa QkK Qab QtQ Qbj Qbw QaHG QY QcX QRm QdS QaHI Qaw Qae QoM Qdd QaG Qah Qbe QaO QQ QaL QBA QaHJ QcV Qmw QrU Qau Qay QcD QaHK Qik QVZ.
Definition Yc1K key size p:=forall F(s t:state 64 F)r(base hp fp sp a:word 64),mapped s ->Ya s key base ->YaK s hp fp sp ->Ybz hp fp sp ->w2n base+size<=w2n hp ->w2n a<w2n base ->evaluate(p,s)=(r,t) ->successful r ->YaK t hp fp sp/\memory t a=memory s a.
Lemma Yc1L key size p:Yc1D key size p ->Yc1K key size p.
Proof.
intros Keep F s t r base hp fp sp a M K Ptr O Room Low E Ok.
destruct(Keep F s t r base a M K ltac:(pose proof(w2n_lt hp);lia)Low E)as(Mem&Gl).
split;[unfold YaK;rewrite Gl;exact Ptr|exact Mem].
Qed.
Lemma Yc1M {F} f(vs:list(panSem.v 64))pc ls rt(s t:state 64 F)ret hp fp sp:
@frame_call F f ->lookup_code Yh f vs=Some(pc,(ls,rt)) ->mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->evaluate(pc,s)=(Some(panSem.Return ret),t) ->YaK t hp fp sp/\forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Cal L M P O E;assert(Pre:QrU.framed s s hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Cal vs pc ls rt L s s t hp fp sp ret Pre E)as(_&_&Pt& (_&_&Below) &_).
split;[exact Pt|];intros a Low;apply Below;destruct O as(_&B&B' &_);lia.
Qed.
Lemma Yc1N key size dst f args:(forall F,@frame_call F f) ->Yc1K key size(panLang.Call(Some(Some(Local,dst),None))f args).
Proof.
intros Cal F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;contradiction];rewrite(proj1 M)in E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:C;[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(negb _)eqn:Sh;[injection E as<- <-;contradiction|];destruct(is_valid_value _ _ _ _);injection E as<- <-;try contradiction.
lazymatch type of C with evaluate(_,?en)=_=>destruct(Yc1M _ _ _ _ _ en z _ hp fp sp(Cal F)L M P O C)as(Pt&Below)end.
split;[exact Pt|apply Below;lia].
Qed.
Lemma Yc1O key size dst sh f args q:dst<>key ->(forall F,@frame_call F f) ->Yc1K key size q ->Yc1K key size(DecCall dst sh f args q).
Proof.
intros Ne Cal Rest F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;contradiction];rewrite(proj1 M)in E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:C;[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(q,_))as[o last]eqn:Body;injection E as<- <-.
lazymatch type of C with evaluate(_,?en)=_=>destruct(Yc1M _ _ _ _ _ en z _ hp fp sp(Cal F)L M P O C)as(Pz&Below);pose proof(YQ _ en _ _ C M)as Mz end.
lazymatch type of Body with evaluate(_,?b)=_=>destruct(Rest F b last o base hp fp sp a Mz(Yat _ _ _ _ _ Ne K)Pz O Room Low Body Ok)as(Pl&Mem)end.
split;[exact Pl|exact(eq_trans Mem(Below a ltac:(lia)))].
Qed.
Lemma Yc1P key size x y:QaO.framed key x=true ->Yc1K key size x ->Yc1K key size y ->Yc1K key size(Seq x y).
Proof.
intros Frame X Y F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(x,s))as[o z]eqn:A;destruct o;[injection E as<- <-;exact(X _ _ _ _ _ _ _ _ _ M K P O Room Low A Ok)|].
destruct(X _ _ _ _ _ _ _ _ _ M K P O Room Low A Logic.I)as(Pz&Mem).
assert(Kz:Ya z key base)by(unfold Ya;rewrite(QaO.Ybi _ _ Frame _ _ _ A Logic.I);exact K).
destruct(Y _ _ _ _ _ _ _ _ _(YQ _ _ _ _ A M)Kz Pz O Room Low E Ok)as(Pt&End);split;[exact Pt|exact(eq_trans End Mem)].
Qed.
Lemma Yc1Q key size g x y:Yc1K key size x ->Yc1K key size y ->Yc1K key size(If g x y).
Proof.
intros X Y F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[eapply X|eapply Y];eassumption.
Qed.
End QaHL.
Module QaHM.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qft QGs Qax Qaa QkK Qab QtQ Qbj Qbw QaHG QY QcX QRm QdS QaHI Qaw Qae QoM Qdd QaG Qah Qbe QaO QQ QaL QBA QaHJ QcV Qmw QrU Qau Qay QcD QaHK Qik QVZ QaHL.
Fixpoint arena_record_check key size(allow:mlstring->bool)(p:prog 64):=match p with|panLang.Store a _=>match Yyo key a with Some off=>off<?size|None=>false end|Seq x y=>QaO.framed key x&&arena_record_check key size allow x&&arena_record_check key size allow y|If _ x y=>arena_record_check key size allow x&&arena_record_check key size allow y|DecCall k _ f _ q=>bool_decide(k<>key) &&allow f&&arena_record_check key size allow q|panLang.Call(Some(Some(Local,_),None))f _=>allow f|_=>arithmetic_read_only(arithmetic_reader 8)p end.
Theorem Yc1R key size allow:
(forall f,allow f=true ->forall F,@frame_call F f) ->forall p,arena_record_check key size allow p=true ->Yc1K key size p.
Proof.
intros Env p;induction p;cbn[arena_record_check];intro Q;try solve[apply Yc1L,Yc1E;exact Q].
- destruct(Yyo key e)as[off|]eqn:A;[|discriminate Q];apply Yc1L;apply(record_store _ _ _ _ off A),N.ltb_lt,Q.
- apply andb_true_iff in Q as(Both&R);apply andb_true_iff in Both as(Frame&L);apply Yc1P;auto.
- apply andb_true_iff in Q as(L&R);apply Yc1Q;auto.
- destruct o as[[[[kind dst]|][h|]]|];try destruct kind;try solve[apply Yc1L,Yc1E;exact Q].
apply Yc1N,Env,Q.
- apply andb_true_iff in Q as(Both&Body);apply andb_true_iff in Both as(Ne&Read);apply bool_decide_spec in Ne;apply Yc1O;auto.
Qed.
Definition Yc1S(f:mlstring):=bool_decide(f=strlit "hdr_uint_field" \/f=strlit "hdr_bytes_field" \/f=strlit "hdr_raw_field" \/f=strlit "hdr_word_field" \/f=strlit "hdr_u256_field").
Lemma Yc1T f:Yc1S f=true ->forall F,@frame_call F f.
Proof.
unfold Yc1S;intro Q;apply bool_decide_spec in Q;destruct Q as[->|[->|[->|[->| ->]]]];intro F;first[apply Yc1F|apply Yc1G|apply Yc1H|apply Yc1I|apply Yc1J].
Qed.
Definition Yc1U:=match find_binding(strlit "h")(Yi guestFn_decode_header)with Some q=>q|_=>panLang.Skip end.
Definition Yc1V:=YbCz Yc1U.
Example actual_header_fields:Yc1U=DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 248)]Yc1V/\
arena_record_check(strlit "h")248 Yc1S Yc1V=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yc1W:Yc1K(strlit "h")248 Yc1V.
Proof. apply(Yc1R _ _ _ Yc1T), (proj2 actual_header_fields). Qed.
End QaHM.
Module QaHN.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qft QGs Qax Qaa QkK Qab QtQ Qbj Qbw QaHG QY QcX QRm QdS QaHI Qae QoM Qdd QaG Qah Qbe QaO QQ QaL QBA QaHJ QcV Qmw QrU Qay QcD QaHK Qik QVZ QaHL QaHM Qhi Qa7e Qa1C QaB QaY QcJ Qa0b Qau Qaw.
Import Parameters.
Definition Yc1X p:=forall F(s t:state 64 F)hp fp sp ret,mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists hp',w2n hp<=w2n hp' /\YaK t hp' fp sp/\Ybz hp' fp sp/\
forall a,w2n a<w2n hp ->memory t a=memory s a.
Lemma Yc1Y:Yc1X Yc1U.
Proof.
intros F s t hp fp sp ret M P O E;rewrite(proj1 actual_header_fields)in E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&A&L&Call&Body& ->).
injection A as<-;rewrite(proj1 M)in L.
destruct(YzZ(n2w 248)pc ls rt(dec_clock s)z hp fp sp val(proj1 M)P O L Call)as(-> &Room&Ptr&Ord&Mem).
set(hp':=Yab hp(n2w 248))in*;change(w2n hp+248<=w2n hp')in Room.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YQ _ en _ _ Call M)as Mz end.
lazymatch type of Body with evaluate(_,?b)=_=>pose proof(fun a Low=>Yc1W F b last _ hp hp' fp sp a Mz(YaS _ _ _)Ptr Ord Room Low Body Logic.I)as Keep end.
assert(Pos:0<w2n hp)by(destruct O as(H&_);change(2701131776<=w2n hp)in H;lia).
exists hp';split;[lia|];split;[exact(proj1(Keep(n2w 0)ltac:(change(0<w2n hp);lia)))|];split;[exact Ord|].
intros a Low;exact(eq_trans(proj2(Keep a Low))(f_equal(fun m=>m a)Mem)).
Qed.
Lemma Yc1Z k sh e q:Yc1X q ->Yc1X(Dec k sh e q).
Proof.
intros Q F s t hp fp sp r M P O E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&u&_&Body& ->).
exact(Q F(set_var k v s)u hp fp sp r M P O Body).
Qed.
Lemma Yc1a g q:ordinary_or_raise g=true ->arithmetic_read_only(arithmetic_reader 5)g=true ->Yc1X q ->Yc1X(Seq g q).
Proof.
intros Fall Read Q F s t hp fp sp r M P O E;destruct(Ydv _ _ _ _ _(fun a b v R=>Yun g Fall a b _ R)E)as(u&Guard&Body).
pose proof(Ydq _(YbV 5)_ Read _ _ _(proj1 M)Guard)as Eq.
unfold Yy in Eq;injection Eq as Mu Gu.
assert(Pu:YaK u hp fp sp)by(unfold YaK;rewrite Gu;exact P).
destruct(Q F u t hp fp sp r(YQ _ _ _ _ Guard M)Pu O Body)as(h&L&Pt&Ot&Frame).
exists h;split;[exact L|];split;[exact Pt|];split;[exact Ot|];intros a B;rewrite Frame,Mu by assumption;reflexivity.
Qed.
End QaHN.
Module QaHO.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qft QGs Qax Qaa QkK Qab QtQ Qbj Qbw QaHG QY QcX QRm QdS QaHI Qae QoM Qdd QaG Qah Qbe QaO QQ QaL QBA QaHJ QcV Qmw QrU Qay QcD QaHK Qik QVZ QaHL QaHM Qhi Qa7e Qa1C QaB QaY Qa0b Qau Qaw.
Import Parameters.
Import QaHN QZ Qam.
Definition Yc1b f:=forall(vs:list(panSem.v 64))pc ls rt,lookup_code Yh f vs=Some(pc,(ls,rt)) ->Yc1X pc.
Lemma Yc1c f:(forall F,@frame_call F f) ->Yc1b f.
Proof.
intros Fr vs pc ls rt L F s t hp fp sp ret M P O E.
destruct(Yc1M _ _ _ _ _ s t ret hp fp sp(Fr F)L M P O E)as(Pt&Mem).
exists hp;split;[lia|auto].
Qed.
Lemma Yc1d:Yc1b(strlit "rlp_list_to_slices").
Proof.
intros vs pc ls rt L F s t hp fp sp ret M P O E.
assert(Fn:FLOOKUP Yh(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
rewrite<-(proj1 M)in L;pose proof(Yaj s _ _ _ _ _ pc ls rt(proj1 M)Fn L)as BP;rewrite BP in E.
destruct(YbBF _ _ _ _ _ _ M P O E)as(n&_&_&Room&Pt&Ot& (_&_&Low) &_).
eexists;split;[|split;[exact Pt|auto]];eapply N.le_trans;[|exact Room];lia.
Qed.
Lemma Yc1e k sh f args q:Yc1b f ->Yc1X q ->Yc1X(DecCall k sh f args q).
Proof.
intros Fn Q F s t hp fp sp ret M P O E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&A&L&Run&Body& ->).
rewrite(proj1 M)in L.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Fn vs pc ls rt L F en mid hp fp sp val M P O Run)as(h&Room&Ph&Oh&Below);pose proof(YQ _ en _ _ Run M)as Mm end.
lazymatch type of Body with evaluate(_,?b)=_=>destruct(Q F b last h fp sp ret Mm Ph Oh Body)as(fin&Space&Pt&Ot&Saved)end.
exists fin;split;[lia|];split;[exact Pt|];split;[exact Ot|].
intros a Low;exact(eq_trans(Saved a ltac:(lia))(Below a Low)).
Qed.
Theorem Yc1f:Yc1X(Yi guestFn_decode_header).
Proof.
apply Yc1e;[apply Yc1c;intro;apply YaHV|].
apply Yc1a;[reflexivity|vm_compute;reflexivity|].
apply Yc1e;[exact Yc1d|].
do 3 apply Yc1Z.
apply Yc1a;[reflexivity|vm_compute;reflexivity|exact Yc1Y].
Qed.
End QaHO.
Module QaHP.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qft QGs Qax Qaa QkK Qab QtQ Qbj Qbw QaHG QY QcX QRm QdS QaHI Qaw QaL Qae Qah.
Definition Yc1g(stride:N):exp 64:=Op Add[Panop Mul[loc "n";panLang.Const(n2w stride)];panLang.Const(n2w stride)].
Lemma Yc1h {F}(s:state 64 F)n stride:Ya s(strlit "n")(n2w n) ->eval s(Yc1g stride)=Some(ValWord(n2w(n*stride+stride))).
Proof.
intro N;cbn[Yc1g loc eval extra.OPT_MMAP];rewrite N.
change(Some(ValWord(((n2w n*n2w stride)+(n2w stride+n2w 0))%w:word 64))=Some(ValWord(n2w(n*stride+stride)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma Yc1i {F}(s t:state 64 F)key q n stride hp ret:code s=Yh ->Ya s(strlit "n")(n2w n) ->Yo s hp ->w2n hp<=w2n Yz ->n*stride+stride<dimword 64 ->evaluate(DecCall key One(strlit "alloc")[Yc1g stride]q,s)=(Some(panSem.Return ret),t) ->let next:=Yab hp(n2w(n*stride+stride))in
exists(b last:state 64 F),evaluate(q,b)=(Some(panSem.Return ret),last) /\
code b=Yh/\memaddrs b=memaddrs s/\memory b=memory s/\globals b=globals s|+ (strlit "heap_ptr",ValWord next) /\
Ya b key hp/\(forall k w,k<>key ->Ya s k w ->Ya b k w) /\
w2n hp+(n*stride+stride)<=w2n next/\w2n next<=w2n Yz/\Yy t=Yy last.
Proof.
intros C N H Fit Size E next.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&Args&L&Call&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Yc1h _ _ _ N)in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en mid _ val C eq_refl Call)as(h&Ptr&Room&Cap& -> &Mem&Gl)end.
change(Yo s h)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Size.
lazymatch type of Body with evaluate(_,?b)=_=>exists b,last end.
split;[exact Body|];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Call))|];split;[exact Mem|];split;[exact Gl|];split;[apply YaS|].
split;[intros k w Ne Hw;apply Yat;[congruence|exact Hw]|].
auto.
Qed.
Definition Yc1j:=match headers_body with Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q))=>q|_=>panLang.Skip end.
Theorem Yc1k {F}(s t:state 64 F) (n hp:word 64)ret:code s=Yh ->Ya s(strlit "n")n ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->let count:=w2n n in let hashes:=Yab hp(n2w(count*8+8))in let end_:=Yab hashes(n2w(count*32+32))in
exists(b last:state 64 F),evaluate(Yc1j,b)=(Some(panSem.Return ret),last) /\memory b=memory s/\
Ya b(strlit "hs")hp/\Ya b(strlit "hashes")hashes/\Ya b(strlit "n")n/\
Yo b end_/\count<=256/\w2n hp+count*8+8<=w2n hashes/\w2n hashes+count*32+32<=w2n end_/\
w2n end_<=w2n Yz/\code b=Yh/\memaddrs b=memaddrs s/\
globals b=(globals s|+ (strlit "heap_ptr",ValWord hashes)) |+ (strlit "heap_ptr",ValWord end_) /\Yy t=Yy last.
Proof.
intros C N H Fit E count hashes end_.
destruct(returning_header_count _ _ _ E)as(v&V&Cap).
unfold Ya in V;rewrite N in V;injection V as<-.
destruct(YMm _ _ _ _ _ _ _ E)as(_&Body).
assert(Nc:Ya s(strlit "n")(n2w count))by(unfold count;rewrite n2w_w2n;exact N).
assert(Sz:count*8+8<dimword 64/\count*32+32<dimword 64)by(unfold count;change(dimword 64)with 18446744073709551616;lia).
destruct(Yc1i s t(strlit "hs")_ count 8 hp ret C Nc H Fit(proj1 Sz)Body)as(a&z&Tail&Ca&Da&Ma&Ga&Ha&Ka&Ra&Ba&Mz).
assert(Ptr:Yo a hashes)by(unfold Yo;rewrite Ga,FLOOKUP_UPDATE;reflexivity).
destruct(Yc1i a z(strlit "hashes")Yc1j count 32 hashes ret Ca(Ka(strlit "n") (n2w count)ltac:(discriminate)Nc)Ptr Ba(proj2 Sz)Tail)as(b&last&Run&Cb&Db&Mb&Gb&Hb&Kb&Rb&Bb&Ml).
exists b,last;split;[exact Run|];split;[exact(eq_trans Mb Ma)|];split;[apply Kb;[discriminate|exact Ha]|].
split;[exact Hb|];split;[apply Kb;[discriminate|apply Ka;[discriminate|exact N]]|].
split;[unfold Yo;rewrite Gb,FLOOKUP_UPDATE;reflexivity|].
fold hashes in Ra;fold end_ in Rb,Bb;fold hashes in Ga;fold end_ in Gb;repeat split;try lia;try assumption;congruence.
Qed.
End QaHP.
Module QaHQ.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qft QGs Qax Qaa QkK Qab QtQ Qbj Qbw QaHG QY QcX QRm QdS QaHI Qae QoM Qdd QaG Qah Qbe QaO QQ QaL QBA QaHJ QcV Qmw QrU Qay QcD QaHK Qik QVZ QaHL QaHM Qhi Qa7e Qa1C QaB QaY Qa0b Qau Qaw.
Import Parameters.
Import QaHN QZ.
Import Q4g QaHO QaHP Qc5 QfH QaB QfI Qa2 ProtectedGlobal QaO Qay QFV Qab QaZ Qam.
Import alignment.
Definition Yc1l:=match Yc1j with Dec _ _ _(Seq lp _)=>lp|_=>panLang.Skip end.
Definition Yc1m:=match Yc1l with While _ b=>b|_=>panLang.Skip end.
Definition Yc1n:=panLang.Load One(indexed_address(strlit "arr")(strlit "i")16).
Definition Yc1o:=Op Add[loc "arr";Panop Mul[loc "i";panLang.Const(n2w 16)];panLang.Const(n2w 8)]:exp 64.
Definition Yc1p:=panLang.Load One Yc1o.
Definition Yc1q:=indexed_address(strlit "hs")(strlit "i")8.
Definition Yc1r:=indexed_address(strlit "hashes")(strlit "i")32.
Definition Yc1s:=discard "keccak256"[Yc1n;Yc1p;Yc1r].
Definition Yc1t:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)):prog 64.
Definition header_writes:=Seq(panLang.Store Yc1q(loc "h"))(Seq Yc1s Yc1t).
Example header_iteration_shape:Yc1m=DecCall(strlit "h")One(strlit "decode_header")[Yc1n;Yc1p]header_writes.
Proof. reflexivity. Qed.
Definition Yc1u:=map strlit["keccak_st";"keccak_pad"].
Definition Yc1v:=map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr"].
Example header_global_checks:forallb(fun k=>call_global_check k(preserves_key k 12)Yc1m)Yc1u=true/\
forallb(fun k=>call_global_check k(preserves_key k 8)header_writes)Yc1v=true/\
forallb(fun k=>call_global_check k(preserves_key k 12)(Yi guestFn_decode_header))Yc1u=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yc1w {F} ks depth p(s t:state 64 F)r:forallb(fun k=>call_global_check k(preserves_key k depth)p)ks=true ->code s=Yh ->evaluate(p,s)=(r,t) ->forall k,In k ks ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof. intros Q C E k InK;rewrite forallb_forall in Q;exact(YbI k _(@Ybx F k depth)p(Q _ InK)s t r C E). Qed.
Lemma Yc1x ptr i stride:w2n ptr+i*stride<dimword 64 ->w2n(Ygr ptr(n2w i)stride)=w2n ptr+i*stride.
Proof. intro Fit;unfold Ygr;rewrite word_mul_n2w,Yq by lia;reflexivity. Qed.
Lemma Yc1y {F}(s t:state 64 F)st pad out a:code s=Yh ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s Yc1r=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n out ->w2n out+32<=dimword 64 ->evaluate(Yc1s,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D As Ap S P Sep Room E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&val&z&Args&_).
change(extra.OPT_MMAP(eval s)[Yc1n;Yc1p;Yc1r]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s Yc1n);[|discriminate Args];destruct(eval s Yc1p)as[w|]eqn:Len;[|discriminate Args].
destruct(Yg4 _ _ _ Len)as(n& ->).
exact(Ybmp s t Yc1n Yc1p Yc1r st pad out n a C St Pad D Len As Ap S P Sep Room E).
Qed.
Theorem Yc1z {F}(s t:state 64 F)hs hashes i st pad a:mapped s ->Ya s(strlit "hs")hs ->Ya s(strlit "hashes")hashes ->Ya s(strlit "i")(n2w i) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->w2n hs+i*8+8<=w2n hashes ->w2n hashes+i*32+32<=dimword 64 ->evaluate(header_writes,s)=(None,t) ->memory t a=memory s a/\Ya t(strlit "i")(n2w(i+1)).
Proof.
intros M Hs Hashes I St Pad As Ap S P Sep Hroom Droom E.
destruct(Ya3 _ _ _ _ E)as(v&Store&Rest);destruct(Ya3 _ _ _ _ Rest)as(z&Hash&Inc).
destruct(Ybl _ _ _ _ Store)as(Lv&Gv).
assert(Mem:memory v a=memory s a).
{ refine(Yr6 s v Yc1q(loc "h") (Ygr hs(n2w i)8) (w2n hs)M(YuA _ _ _ _ _ _ Hs I)_ Store a ltac:(lia)).
rewrite Yc1x by(pose proof(w2n_lt hashes);lia);lia. }
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite Lv;exact I).
assert(Hv:Ya v(strlit "hashes")hashes)by(unfold Ya;rewrite Lv;exact Hashes).
assert(Dpos:w2n(Ygr hashes(n2w i)32)=w2n hashes+i*32)by(apply Yc1x;lia).
pose proof(Yc1y v z st pad(Ygr hashes(n2w i)32)a(eq_trans(evaluate_code_invariant _ _ _ _ Store)(proj1 M))ltac:(rewrite Gv;exact St)ltac:(rewrite Gv;exact Pad)
(YuA _ _ _ _ _ _ Hv Iv)As Ap S P ltac:(lia)ltac:(lia)Hash)as Kept.
assert(Iz:Ya z(strlit "i")(n2w i))by(unfold Ya;rewrite(YhL _ _ _ _ Hash);exact Iv).
destruct(YcY _ _ _ _ Inc)as(w&V& ->);rewrite(Ybe _ _ _ _ Iz),word_add_n2w in V;injection V as<-.
split;[exact(eq_trans Kept Mem)|apply YaS].
Qed.
End QaHQ.
Module QaHR.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qft QGs Qax Qaa QkK Qab QtQ Qbj Qbw QaHG QY QcX QRm QdS QaHI Qae QoM Qdd QaG Qah Qbe QaO QQ QaL QBA QaHJ QcV Qmw QrU Qay QcD QaHK Qik QVZ QaHL QaHM Qhi Qa7e Qa1C QaB QaY Qa0b Qau Qaw.
Import Parameters.
Import QaHN QZ.
Import Q4g QaHO QaHP Qc5 QfH QaB QfI Qa2 ProtectedGlobal QaO Qay QFV Qab QaZ Qam.
Import alignment.
Import QaHQ QTA QaC.
Theorem Yc20 {F}(s t:state 64 F)hs hashes hp fp sp i st pad a:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "hs")hs ->Ya s(strlit "hashes")hashes ->Ya s(strlit "i")(n2w i) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->w2n hs+i*8+8<=w2n hashes ->w2n hashes+i*32+32<=w2n hp ->evaluate(Yc1m,s)=(None,t) ->exists end_,w2n hp<=w2n end_/\YaK t end_ fp sp/\Ybz end_ fp sp/\
memory t a=memory s a/\Ya t(strlit "i")(n2w(i+1)).
Proof.
intros M P O Hs Hashes I St Pad As Ap S B Low Room Fit E;rewrite header_iteration_shape in E.
destruct(Yhf _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&L&Call&Body& ->).
assert(Fn:FLOOKUP Yh(strlit "decode_header")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_decode_header,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yc1f F en z hp fp sp val M P O Call)as(end_&Grow&Pz&Oz&Kept);pose proof(YQ _ en _ _ Call M)as Mz;pose proof(Yc1w Yc1u 12 _ en z _(proj2(proj2 header_global_checks)) (proj1 M)Call)as Gl end.
lazymatch type of Body with evaluate(_,?b)=_=>set(bound:=b)in*end.
assert(K:forall key w,key<>strlit "h" ->Ya s key w ->Ya bound key w)by(intros key w Ne H;unfold bound;apply Yat;[congruence|exact H]).
assert(Stb:FLOOKUP(globals bound)(strlit "keccak_st")=Some(ValWord st))by(change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st));rewrite(Gl(strlit "keccak_st")ltac:(cbn;auto));exact St).
assert(Padb:FLOOKUP(globals bound)(strlit "keccak_pad")=Some(ValWord pad))by(change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad));rewrite(Gl(strlit "keccak_pad")ltac:(cbn;auto));exact Pad).
destruct(Yc1z bound last hs hashes i st pad a Mz(K(strlit "hs")_ ltac:(discriminate)Hs)
(K(strlit "hashes")_ ltac:(discriminate)Hashes) (K(strlit "i")_ ltac:(discriminate)I)Stb Padb As Ap S B Low Room ltac:(pose proof(w2n_lt hp);lia)Body)as(Saved&It).
pose proof(Yc1w Yc1v 8 header_writes bound last None(proj1(proj2 header_global_checks)) (proj1 Mz)Body)as Keys.
exists end_;split;[exact Grow|];split.
- change(YaK last end_ fp sp);unfold YaK in*;destruct Pz as(H&Fp&Sp);repeat split;rewrite Keys by(cbn;auto);assumption.
- split;[exact Oz|];split;[exact(eq_trans Saved(Kept a ltac:(lia)))|].
unfold Ya;rewrite Yb0c by discriminate;exact It.
Qed.
End QaHR.
Module QaHS.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qft QGs Qax Qaa QkK Qab QtQ Qbj Qbw QaHG QY QcX QRm QdS QaHI Qae QoM Qdd QaG Qah Qbe QaO QQ QaL QBA QaHJ QcV Qmw QrU Qay QcD QaHK Qik QVZ QaHL QaHM Qhi Qa7e Qa1C QaB QaY Qa0b Qau Qaw.
Import Parameters.
Import QaHN QZ.
Import Q4g QaHO QaHP Qc5 QfH QaB QfI Qa2 ProtectedGlobal QaO Qay QFV Qab QaZ Qam.
Import alignment.
Import QaHQ QTA QaHR Qsw Qdf.
Definition Yc21:exp 64:=Cmp Less(loc "i")(loc "n").
Lemma Yc22:Yc1l=While Yc21 Yc1m.
Proof. reflexivity. Qed.
Lemma Yc23 {F}(s:state 64 F)i n:i<=n ->n<=256 ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->eval s Yc21=Some(ValWord(if i<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I N;cbn[Yc21 loc eval];rewrite I,N;cbn[word_cmp ValWord];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N i)(Z.of_N n)),(N.ltb_spec i n);lia||reflexivity.
Qed.
Theorem Yc24 {F}(s t:state 64 F)hs hashes hp fp sp i n st pad a:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "hs")hs ->Ya s(strlit "hashes")hashes ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->i<=n ->n<=256 ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->w2n hs+n*8+8<=w2n hashes ->w2n hashes+n*32+32<=w2n hp ->evaluate(Yc1l,s)=(None,t) ->exists end_,w2n hp<=w2n end_/\YaK t end_ fp sp/\Ybz end_ fp sp/\
memory t a=memory s a/\Ya t(strlit "i")(n2w n).
Proof.
remember(n-i)as left eqn:Rank;revert s hp i Rank;induction left as[left IH]using(well_founded_induction N.lt_wf_0).
intros s hp i ->M P O H D I N Le Cap St Pad As Ap S B Sep Room Fit E;rewrite Yc22,evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Yc23 _ _ _ Le Cap I N)in E;destruct(N.ltb_spec i n)as[More|Done].
2:{ injection E as<-;replace n with i by lia;exists hp;split;[lia|auto]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yc1m,dec_clock s))as[[res|]z]eqn:Step.
{ pose proof(Yun Yc1m eq_refl _ _ _ Step)as Flow;destruct res;contradiction||discriminate E. }
destruct(Yc20(dec_clock s)z hs hashes hp fp sp i st pad a M P O H D I St Pad As Ap S B Sep ltac:(lia)ltac:(lia)Step)as(end_&Grow&Pz&Oz&Mem&Iz).
assert(K:forall key w,QaO.framed key Yc1m=true ->Ya s key w ->Ya z key w)by(intros key w Check Init;unfold Ya;rewrite(QaO.Ybi key Yc1m Check _ _ _ Step Logic.I);exact Init).
pose proof(Yc1w Yc1u 12 _(dec_clock s)z _(proj1 header_global_checks) (proj1 M)Step)as G.
destruct(IH(n-(i+1))ltac:(lia)z end_(i+1)eq_refl(YQ _(dec_clock s)_ _ Step M)Pz Oz(K(strlit "hs")hs eq_refl H) (K(strlit "hashes")hashes eq_refl D)Iz(K(strlit "n")_ eq_refl N)ltac:(lia)Cap
ltac:(rewrite G by(cbn;auto);exact St)ltac:(rewrite G by(cbn;auto);exact Pad)As Ap S B Sep Room ltac:(lia)E)as(fin&Bigger&Pf&Of&Saved&Ifin).
exists fin;split;[lia|];split;[exact Pf|];split;[exact Of|];split;[exact(eq_trans Saved Mem)|exact Ifin].
Qed.
End QaHS.
Module QaHT.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qft QGs Qax Qaa QkK Qab QtQ Qbj Qbw QaHG QY QcX QRm QdS QaHI Qae QoM Qdd QaG Qah Qbe QaO QQ QaL QBA QaHJ QcV Qmw QrU Qay QcD QaHK Qik QVZ QaHL QaHM Qhi Qa7e Qa1C QaB QaY Qa0b Qau Qaw.
Import Parameters.
Import QaHN QZ.
Import Q4g QaHO QaHP Qc5 QfH QaB QfI Qa2 ProtectedGlobal QaO Qay QFV Qab QaZ Qam.
Import alignment.
Import QaHQ QTA QaHR Qsw Qdf QaHS QaC Qah.
Definition Yc25:=match Yc1j with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Example header_passes:Yc1j=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yc1l Yc25) /\
ordinary_or_raise Yc1l=true/\arithmetic_read_only(arithmetic_reader 5)Yc25=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yc26 {F}(s t:state 64 F)hs hashes hp fp sp n st pad a ret:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ya s(strlit "hs")hs ->Ya s(strlit "hashes")hashes ->Ya s(strlit "n")(n2w n) ->n<=256 ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->w2n hs+n*8+8<=w2n hashes ->w2n hashes+n*32+32<=w2n hp ->evaluate(Yc1j,s)=(Some(panSem.Return ret),t) ->exists end_,w2n hp<=w2n end_/\YaK t end_ fp sp/\Ybz end_ fp sp/\memory t a=memory s a.
Proof.
intros M P O H D N Cap St Pad As Ap S B Sep Span Fit E.
destruct header_passes as(Shape&Ordinary&Read);rewrite Shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(val&last& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Ydv Yc1l Yc25 entry last ret(fun s t v R=>Yun _ Ordinary s t _ R)Body)as(z&Scan&Link).
assert(K:forall key w,key<>strlit "i" ->Ya s key w ->Ya entry key w)by(intros key w Ne V;apply Yat;[congruence|exact V]).
destruct(Yc24 entry z hs hashes hp fp sp 0 n st pad a M P O(K(strlit "hs")hs ltac:(discriminate)H) (K(strlit "hashes")hashes ltac:(discriminate)D) (YaS _ _ _)
(K(strlit "n")_ ltac:(discriminate)N)ltac:(lia)Cap St Pad As Ap S B Sep Span Fit Scan)as(end_&Room&Pz&Oz&Mem&_).
pose proof(Ydq _(YbV 5)_ Read _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Scan)(proj1 M))Link)as Eq.
unfold Yy in Eq;injection Eq as Ml Gl.
exists end_;split;[exact Room|];split;[change(YaK last end_ fp sp);unfold YaK;rewrite Gl;exact Pz|].
split;[exact Oz|exact(eq_trans(f_equal(fun m=>m a)Ml)Mem)].
Qed.
End QaHT.
Module QaHU.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qft QGs Qax Qaa QkK Qab QtQ Qbj Qbw QaHG QY QcX QRm QdS QaHI Qae QoM Qdd QaG Qah Qbe QaO QQ QaL QBA QaHJ QcV Qmw QrU Qay QcD QaHK Qik QVZ QaHL QaHM Qhi Qa7e Qa1C QaB QaY Qa0b Qau Qaw.
Import Parameters.
Import QaHN QZ.
Import Q4g QaHO QaHP Qc5 QfH QaB QfI Qa2 ProtectedGlobal QaO Qay QFV Qab QaZ Qam.
Import alignment.
Import QaHQ QTA QaHR Qsw Qdf QaHS QaC Qah QaHT Qa0U Qa0T Qa0J Qpb QeY Qfi QoA QqL QbM QbR Qat QaE QdP QZ QU.
Definition Yc27:=match FLOOKUP(Ya9H Ya9O)(strlit "rlp_item_total")with|Some ticks=>Ya9B((2+ticks)*18446744073709551616)|None=>FEMPTY end.
Lemma Yc28 {F}:@YMi F Yc27.
Proof.
destruct(Ya9J Ya9O)as(i&Q);unfold Yc27;rewrite Q.
apply(Ya9C _(Ya7n i(Ya9I _(@Ya9S F)_ _ Q)Ya8R)).
Qed.
Definition Yc29:=match Yc25 with Seq _(Seq(While _ b)_)=>b|_=>panLang.Skip end.
Definition Yc2A p:=YdL(YamK Yc27)p.
Definition Yc2B:=Eval vm_compute in match Yc2A Yc1m with Some n=>n|_=>0 end.
Definition Yc2C:=Eval vm_compute in match Yc2A Yc29 with Some n=>n|_=>0 end.
Example header_body_quotes:Yc2A Yc1m=Some Yc2B/\Yc2A Yc29=Some Yc2C.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yc2D {F} p price:Yc2A p=Some price ->@Yci F YI p price.
Proof. apply(Ye8 _(YamL _(@Yc28 F))). Qed.
Definition Yc2E p price n:=YI(While Yc21 p)+(YI(While Yc21 p)+price)*n.
Lemma Yc2F {F} p price:nested_stride(strlit "i")p=Some 1 ->nested_stride(strlit "n")p=Some 0 ->
@Yci F YI p price ->forall(s t:state 64 F)i n r k,mapped s ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->i<=257 ->n<=256 ->evaluate(While Yc21 p,s)=(r,t) ->r<>Some TimeOut ->source_work YI(While Yc21 p)s=Some k ->k<=Yc2E p price(n-i).
Proof.
intros Inc Const Price s t i n r k M I N Small Cap E Nt W.
refine(Ynt YI Yc21 p(fun st j=>mapped st/\Ya st(strlit "n")(n2w n) /\
exists x,x<=257/\Ya st(strlit "i")(n2w x) /\j=n-x)price _(n-i)s r t _ E Nt k W).
2:{ split;[exact M|];split;[exact N|exists i;auto]. }
intros st j w res u(Map&Count&x&Bnd&Ix& ->)G NZ Clock Body Ok;split;[intros h H;exact(Price(dec_clock st)res u h Map Body Ok H)|].
assert(Lt:x<n).
{ cbn[Yc21 loc eval]in G;rewrite Ix,Count in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G;unfold Zs in G.
rewrite !w2n_n2w,!N.mod_small in G by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808 in G;destruct(N.leb_spec 9223372036854775808 x);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N x)(Z.of_N n));[lia|injection G as<-;contradiction]. }
pose proof(YhO _ _ _ Inc(dec_clock st)_ Ix)as D.
pose proof(YhO _ _ _ Const(dec_clock st)_ Count)as Stay.
rewrite Body in D,Stay;destruct res as[rr|];[destruct rr|];try solve[lia|contradiction].
all:rewrite(proj1 WORD_ADD_0)in Stay;rewrite word_add_n2w in D;exists(n-(x+1));split;[lia|];split;[exact(YQ _(dec_clock st)_ _ Body Map)|];split;[exact Stay|exists(x+1);split;[lia|auto]].
Qed.
Example header_step_counters:nested_stride(strlit "i")Yc1m=Some 1/\nested_stride(strlit "n")Yc1m=Some 0/\
nested_stride(strlit "i")Yc29=Some 1/\nested_stride(strlit "n")Yc29=Some 0.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaHU.
Module QDv.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaE QcS Qat QcL QT QN QQ QbR QmB.
Open Scope N_scope.
Import Qau QcT QbM QyA.
Import Ast.
Import Qv8 QbH Qoe QcB QAb Qa0Y QoP.
Local Opaque Yh.
Import Qa3I QzH Qa3L QBJ QJ.
Lemma Yzq {F} p q(s:state 64 F)a b:YbM s p a -> (forall u,evaluate(p,s)=(None,u) ->YbM u q b) ->YbM s(Seq p q) (1+(a+b)).
Proof.
intros left right r t k E good W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?Ya7 in W;destruct(YaL YI p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(left _ _ _ L good J);injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(YaL YI q u)as[h H];rewrite H in W.
pose proof(left _ _ _ L ltac:(discriminate)J);pose proof(right _ eq_refl _ _ _ E good H).
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.
Lemma Yc2G {F} key e q(s:state 64 F)b:
(forall v,eval s e=Some v ->evaluate(Assign Local key e,s)=(None,set_var key v s) ->YbM(set_var key v s)q b) ->YbM s(Seq(Assign Local key e)q) (1+(YI(Assign Local key e)+b)).
Proof.
intros After;apply Yzq.
- intros r t j _ _ W;rewrite Ya7 in W;cbn[work_layer]in W;injection W as<-;rewrite N.add_0_r;reflexivity.
- intros u Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate];destruct(is_valid_value _ _ _ _);[|discriminate];injection E as<-;exact(After _ eq_refl Run).
Qed.
Lemma Y0e {F} root(start:state 64 F)key sh e p(s t:state 64 F)r k n:reached root start(Dec key sh e p)s -> (forall v,eval s e=Some v ->reached root start p(set_var key v s) ->forall u o h,evaluate(p,set_var key v s)=(o,u) ->o<>Some TimeOut ->source_work YI p(set_var key v s)=Some h ->h<=n) ->evaluate(Dec key sh e p,s)=(r,t) ->r<>Some TimeOut ->source_work YI(Dec key sh e p)s=Some k ->k<=(1+operand_steps e)+n.
Proof.
intros R step E ok W;rewrite Ya7 in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[destruct(bool_decide _)eqn:Sh|];try solve[injection W as<-;cbn[YI];lia].
destruct(YaL YI p(set_var key v s))as[h H].
rewrite<-Ya7 in W;change(Yji(YI(Dec key sh e p)) (source_work YI p(set_var key v s))=Some k)in W;rewrite H in W;destruct(evaluate(p,set_locals(locals s|+ (key,v))s))as[res u]eqn:B.
injection E as<- _;pose proof(step v eq_refl(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V(proj1(bool_decide_spec _)Sh)))_ _ _ B ok H);injection W as<-;apply N.add_le_mono_l;assumption.
all:injection W as<-;change((1+operand_steps e)+0<=(1+operand_steps e)+n);apply N.add_le_mono_l;lia.
Qed.
End QDv.
Module QaHV.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qft QGs Qax Qaa QkK Qab QtQ Qbj Qbw QaHG QY QcX QRm QdS QaHI Qae QoM Qdd QaG Qah Qbe QaO QQ QaL QBA QaHJ QcV Qmw QrU Qay QcD QaHK Qik QVZ QaHL QaHM Qhi Qa7e Qa1C QaB QaY Qa0b Qau Qaw.
Import Parameters.
Import QaHN QZ.
Import Q4g QaHO QaHP Qc5 QfH QaB QfI Qa2 ProtectedGlobal QaO Qay QFV Qab QaZ Qam.
Import alignment.
Import QaHQ QTA QaHR Qsw Qdf QaHS QaC Qah QaHT Qa0U Qa0T Qa0J Qpb QeY Qfi QoA QqL QbM QbR Qat QaE QdP QZ QU QaHU QcT Qv8 QDv QoP QJl QaHI QaHH Qaw.
Definition Yc2H:=Assign Local(strlit "i")(panLang.Const(n2w 1)):prog 64.
Definition Yc2I:=panLang.Return(panLang.RStruct[loc "hs";loc "hashes"]):prog 64.
Definition Yc2J:=While Yc21 Yc29.
Example header_links_exact:Yc25=Seq Yc2H(Seq Yc2J Yc2I).
Proof. reflexivity. Qed.
Definition small_quote:=YdL(fun _=>None).
Lemma Yc2K {F} p price:small_quote p=Some price ->@Yci F YI p price.
Proof. apply(Ye8(fun _=>None));intros f ps b sh n D H;discriminate H. Qed.
Definition Yc2L p:=match small_quote p with Some price=>price|_=>0 end.
Definition Yc2M:=1+(Yc2L Yc2H+(1+(Yc2E Yc29 Yc2C 255+Yc2L Yc2I))).
Definition Yc2N:=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(Yc2E Yc1m Yc2B 256+Yc2M)).
Lemma Yc2O {F}(s:state 64 F)n:mapped s ->Ya s(strlit "n")(n2w n) ->n<=256 ->QcT.YbM s Yc25 Yc2M.
Proof.
intros M N Cap;rewrite header_links_exact;unfold Yc2M;apply Yzq.
- exact(fun r t k=>@Yc2K F Yc2H(Yc2L Yc2H)eq_refl s r t k M).
- intros u Assigned;destruct(YcY _ _ _ _ Assigned)as(w&V& ->);injection V as<-.
eapply YHh;[exact M| |exact(@Yc2K F Yc2I(Yc2L Yc2I)eq_refl)].
intros r t k E Good W;destruct header_step_counters as(_&_&Inc&Stay).
eapply N.le_trans;[exact(Yc2F _ _ Inc Stay(@Yc2D F _ _(proj2 header_body_quotes))
(set_var(strlit "i")(ValWord(n2w 1))s)t 1 n r k M(YaS _ _ _) (Yat s(strlit "i")_(strlit "n")_ ltac:(discriminate)N)ltac:(lia)Cap E Good W)|].
unfold Yc2E;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
Lemma Yc2P {F}(s:state 64 F)n:mapped s ->Ya s(strlit "n")(n2w n) ->n<=256 ->QcT.YbM s Yc1j Yc2N.
Proof.
intros M N Cap;rewrite(proj1 header_passes);intros r t k E Nt W.
eapply Yq4;[|exact E|exact Nt|exact W];intros v V;injection V as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
assert(Nen:Ya en(strlit "n")(n2w n))by(apply Yat;[discriminate|exact N]).
intros z0 out0 j0 Run0 Good0 Work0;refine(Yzq Yc1l Yc25 en _ _ _ _ out0 z0 j0 Run0 Good0 Work0).
- intros out z j Run Good Work;rewrite Yc22 in Run,Work;destruct header_step_counters as(Inc&Stay&_).
eapply N.le_trans;[exact(Yc2F _ _ Inc Stay(@Yc2D F _ _(proj1 header_body_quotes))en z 0 n out j M(YaS _ _ _)Nen ltac:(lia)Cap Run Good Work)|].
unfold Yc2E;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
- intros z Pass;apply(Yc2O z n(YQ _ en _ _ Pass M));[|exact Cap].
unfold Ya;rewrite(QaO.Ybi(strlit "n")Yc1l eq_refl _ _ _ Pass Logic.I);exact Nen.
Qed.
End QaHV.
Module QaHW.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qft QGs Qax Qaa QkK Qab QtQ Qbj Qbw QaHG QY QcX QRm QdS QaHI Qae QoM Qdd QaG Qah Qbe QaO QQ QaL QBA QaHJ QcV Qmw QrU Qay QcD QaHK Qik QVZ QaHL QaHM Qhi Qa7e Qa1C QaB QaY Qa0b Qau Qaw.
Import Parameters.
Import QaHN QZ.
Import Q4g QaHO QaHP Qc5 QfH QaB QfI Qa2 ProtectedGlobal QaO Qay QFV Qab QaZ Qam.
Import alignment.
Import QaHQ QTA QaHR Qsw Qdf QaHS QaC Qah QaHT Qa0U Qa0T Qa0J Qpb QeY Qfi QoA QqL QbM QbR Qat QaE QdP QZ QU QaHU QcT Qv8 QDv QoP QJl QaHI QaHH Qaw QaHV.
Definition Yc2Q:=match headers_body with Seq g _=>g|_=>panLang.Skip end.
Definition header_allocation k stride q:=DecCall k One(strlit "alloc")[Yc1g stride]q.
Definition Yc2R:=header_allocation(strlit "hashes")32 Yc1j.
Definition Yc2S:=header_allocation(strlit "hs")8 Yc2R.
Definition Yc2T:=Eval vm_compute in match YamK Yc27(strlit "alloc")with Some x=>x|_=>0 end.
Example header_alloc_price:YamK Yc27(strlit "alloc")=Some Yc2T.
Proof. vm_compute;reflexivity. Qed.
Definition Yc2U k stride tail n:=YI(header_allocation k stride tail)+(Yc2T+n).
Lemma Yc2V {F}(s:state 64 F)key stride q grade n:key<>strlit "n" ->mapped s ->Ya s(strlit "n")(n2w n) ->
(forall u:state 64 F,mapped u ->Ya u(strlit "n")(n2w n) ->QcT.YbM u q grade) ->QcT.YbM s(header_allocation key stride q)(Yc2U key stride q grade).
Proof.
intros Ne M N Q;apply(Yahw _ _ _ _ _ _ _ s(fun _ _=>True));[exact M| |].
- intros ps b rt ls Decl;split;[|auto].
intros r t k;exact(YamL _(@Yc28 F)_ _ _ _ _ Decl header_alloc_price(set_locals ls(dec_clock s))r t k M).
- intros u v Mu _;apply Q;[exact Mu|apply Yat;[exact Ne|exact N]].
Qed.
Lemma Yc2W {F}(s u:state 64 F):evaluate(Yc2Q,s)=(None,u) ->exists n,u=s/\Ya s(strlit "n")(n2w n) /\n<=256.
Proof.
change(Yc2Q)with(If(Cmp Lower(panLang.Const(n2w 256))(loc "n"))(Raise(strlit "BlockErr")(panLang.Const(n2w 1)))panLang.Skip).
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(Cmp Lower(panLang.Const(n2w 256))(loc "n")))as[[[w]| |]|]eqn:G;try discriminate.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
- rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(FLOOKUP _ _);try discriminate;destruct(_&&_)%bool;discriminate.
- rewrite evaluate_eqn;cbn[evaluate_body];intros[= <-];apply Bool.negb_false_iff in Z;apply bool_decide_spec in Z;subst w.
destruct(YOy _ _ _ G)as(x&y&X&Y&Size);injection X as<-.
exists(w2n y);rewrite n2w_w2n;auto.
Qed.
Definition Yc2X:=1+(Yc2L Yc2Q+Yc2U(strlit "hs")8 Yc2R(Yc2U(strlit "hashes")32 Yc1j Yc2N)).
Theorem Yc2Y {F}:@Yci F YI headers_body Yc2X.
Proof.
intros s r t k M E Nt W;change headers_body with(Seq Yc2Q Yc2S)in E,W.
refine(Yzq Yc2Q Yc2S s _ _ _ _ r t k E Nt W).
- exact(fun r t k=>@Yc2K F Yc2Q(Yc2L Yc2Q)eq_refl s r t k M).
- intros u G;destruct(Yc2W _ _ G)as(n& -> &N&Cap).
apply(Yc2V _ _ _ _ _ n);[discriminate|exact M|exact N|].
intros a Ma Na;apply(Yc2V _ _ _ _ _ n);[discriminate|exact Ma|exact Na|].
intros b Mb Nb;exact(Yc2P b n Mb Nb Cap).
Qed.
End QaHW.
Module QaHX.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qfi Qa09 Qd1 QbR QQ Qat.
Lemma Yc2Z {F}:@YsY F YPx 64.
Proof.
intros s r t M E Nt;destruct(FLOOKUP(locals s)(strlit "cap"))as[[[cap]| | ]|]eqn:C.
1:exact(Ya4U Ya4Y(strlit "cap")64 s cap r t C ltac:(apply LSL_LIMIT;reflexivity)E Nt).
all:change(evaluate(While Ya4Y(Ya4R(strlit "cap")),s)=(r,t))in E;rewrite(evaluate_eqn(While _ _))in E;cbn[evaluate_body]in E;cbn[Ya4Y YPx Yi guestFn_nodedb_build body eval]in E;rewrite C in E;injection E as<- <-;lia.
Qed.
Definition Yc2a:=Ymm YPx 64.
Lemma Yc2b {F}:@Yci F YI YPx Yc2a.
Proof. exact(Yaj0 YPx 64 eq_refl Yc2Z). Qed.
End QaHX.
Module QaHY.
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
Import QT QU QN Qbc.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QqL Qa4y QRN Qat QbM Qa0B Qa09 Qfi Qh0 QaEi QaEj QaHX QbR QQ.
Definition Yc2c(g:exp 64)(b:prog 64):=match g with Cmp _(Var Local k)_=>Some(if bool_decide(k=strlit "cap")then Yc2a
else(YI(While g b)+row_work)*Yjt 16)|_=>None end.
Definition Yc2d f:=if bool_decide(f=strlit "htab_new")then Some 163065 else None.
Definition Yc2e:=normal_quote_using Yc2c Yc2d(Yi guestFn_nodedb_build).
Definition Yc2f:=Eval vm_compute in match Yc2e with Some n=>n|None=>0 end.
Lemma Yc2g {F}:@Ydt F Yc2d.
Proof.
intros f ps p sh n D;unfold Yc2d;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;subst f|discriminate].
intros[= <-];apply(YamQ _ _ _ _ _ D);vm_compute;reflexivity.
Qed.
Theorem Yc2h {F}:@Yci F YI(Yi guestFn_nodedb_build)Yc2f.
Proof.
apply(@YBq F Yc2c Yc2d Yc2g);
[|vm_compute;reflexivity].
unfold Yi;cbn[guestFn_nodedb_build body loop_obligations];split.
- intros extra[= <-]s r t k M E Nt W;pose proof(@Yc2b F s r t k M E Nt W)as Cost.
eapply N.le_trans;[exact Cost|apply N.le_add_l].
- split;[|exact Logic.I];intros extra[= <-];exact Ybmw.
Qed.
End QaHY.
Module QFh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QaZ QU QT QbM Qsz QcT Qat QQ QN QcL QcB Ql2 Qxs Qv8 QbR QlQ QkK QAk Qdf QmB QcS QaE.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import extra.
Import SourceSemantics Parameters.
Import QMg QJl QKj QyA QL1 QoQ QeP QoP QfK QLa Qfi Qoe QoA QLk.
Import list.
Import Qd1 Qsg QeY QfK QJ QqL QxI Qa4y QaHW QaHI Qa0B QaHY.
Definition Yc2i f:=if bool_decide(f=strlit "validate_headers")then Some Yc2X else if bool_decide(f=strlit "nodedb_build")then Some Yc2f else YamP f.
Lemma Yc2j {F}:@Ydt F Yc2i.
Proof.
intros f args p sh n D;unfold Yc2i;destruct(bool_decide(f=strlit "validate_headers"))eqn:B.
2:{ destruct(bool_decide(f=strlit "nodedb_build"))eqn:Db;[|exact(YamQ _ _ _ _ _ D)].
apply bool_decide_spec in Db;subst f;intros[= <-].
rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;apply Yc2h. }
apply bool_decide_spec in B;subst f;intros[= <-].
assert(L:FLOOKUP Yh(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;apply Yc2Y.
Qed.
Definition Yc2k si ph eb f:=if bool_decide(f=strlit "execute_block")then Some eb else
if bool_decide(f=strlit "payload_header")then Some ph else
if bool_decide(f=strlit "state_init")then Some si else if bool_decide(f=strlit "is_valid_versioned_hashes")then Some Yam5 else Yc2i f.
Definition Yc2l si ph eb:=YdL(Yc2k si ph eb) (Yi guestFn_run_attempt).
Definition Yc2m f:=if bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init")then Some(0,[f])else option_map Y2r(if bool_decide(f=strlit "is_valid_versioned_hashes")then Some Yam5 else Yc2i f).
Definition Yc2n:=Eval vm_compute in match fine_open_quote Yc2m(Yi guestFn_run_attempt)with|Some(n,_)=>n|None=>0 end.
Example capped_structure:fine_open_quote Yc2m(Yi guestFn_run_attempt)=Some(Yc2n,map strlit["state_init";"payload_header";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Lemma Yc2o si ph eb f:YT8(YamR si ph eb) (Yc2m f) (Yc2k si ph eb f).
Proof.
unfold Yc2m,Yc2k;destruct(bool_decide(f=strlit "execute_block"))eqn:E,
(bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply YamC;intros t[= <-];unfold open_value,YamR;rewrite ?E,?P;cbn[fst snd map fold_right];rewrite ?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem Yc2p si ph eb:Yc2l si ph eb=Some(Yc2n+si+ph+eb).
Proof.
pose proof(YamH _ _ _(Yc2o si ph eb)_ _ capped_structure)as Eq;unfold Yc2l.
rewrite Eq;change(Some(Yc2n+(si+(ph+(eb+0))))=Some(Yc2n+si+ph+eb));f_equal;lia.
Qed.
Local Opaque guestAst Yh Yc2n Yc2i.
Theorem Yc2q {F} root(start:state 64 F)si ph eb:Yb2 root start(Yi guestFn_state_init)si ->Yb2 root start(Yi guestFn_payload_header)ph ->Yb2 root start(Yi guestFn_execute_block)eb ->Yb2 root start(Yi guestFn_run_attempt) (Yc2n+si+ph+eb).
Proof.
intros Si Ph Eb;refine(YN6 root start _(Yc2k si ph eb)_ _ _(YTu _) (Yc2p si ph eb)).
intros f ps p sh n D;unfold Yc2k;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B3.
{ apply bool_decide_spec in B3;subst f;intros[= <-];rewrite V in D;injection D as _<- _;apply Ye1;exact(Yam4 _ versioned_scan_checked). }
intros Price;apply Ye1;exact(Yc2j _ _ _ _ _ D Price).
Qed.
End QFh.
Module QaHZ.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGa QaGy QaN Qgy Qay QaY QaC Qaw QaHC QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae.
Theorem Yc2r {F}(start s t:state 64 F)p wit si ret:reached QG.entry_call start Ybyu s ->code s=Yh ->Ya s(strlit "p")p ->Ya s(strlit "si")si ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->evaluate(Ybyu,s)=(Some(panSem.Return ret),t) ->exists u last,reached QG.entry_call start Y34 u/\
evaluate(Y34,u)=(Some(panSem.Return ret),last) /\Yy t=Yy last/\globals u=globals s/\
Ya u(strlit "si")si/\Ya u(strlit "np")(p+n2w 16)%w/\Ya u(strlit "nlen")(wit-n2w 16)%w.
Proof.
intros Site C P Si O W E;destruct(Y9F _ _ _ _ _ _ _ _ _ Site E)as(v&last&A&R&Run&M1).
cbn[eval extra.OPT_MMAP]in A;rewrite P,O in A;change(Some(ValWord(p+(n2w 16+n2w 0))%w)=Some v)in A;rewrite(proj1 WORD_ADD_0)in A;injection A as<-.
destruct(Y9F _ _ _ _ _ _ _ _ _ R Run)as(n&last2&B&R2&Run2&M2).
lazymatch type of B with eval ?st _=_=>set(en:=st)in*end.
assert(Oe:Ya en(strlit "o_npr")(n2w 16))by(apply Yat;[discriminate|exact O]).
assert(We:Ya en(strlit "o_wit")wit)by(apply Yat;[discriminate|exact W]).
cbn[eval extra.OPT_MMAP]in B;rewrite We,Oe in B;change(Some(ValWord(wit-n2w 16)%w)=Some n)in B;injection B as<-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(bound:=st)in*end.
destruct(YaD Ybyv Y34 bound last2 ret eq_refl Run2)as(u&Gate&Tail).
pose proof(Ydq _(YbV 3)Ybyv eq_refl bound u None C Gate)as D.
assert(K:forall key w,Ya bound key w ->Ya u key w)by(intros key w;unfold Ya;rewrite(QaO.Ybi key Ybyv eq_refl _ _ _ Gate Logic.I);auto).
exists u,last2;split;[eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ Gate)]|];split;[exact Tail|];split;[exact(eq_trans M1 M2)|];split;[exact(f_equal snd D)|].
repeat split;apply K;unfold bound,en;repeat first[apply YaS|apply Yat;[discriminate|]|assumption].
Qed.
Theorem Yc2s {F}(start s t:state 64 F)scratch p wit si ret:mapped start ->reached QG.entry_call start Ybyw s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yo s si ->Ya s(strlit "p")p ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->w2n scratch+40<=w2n si ->w2n si<=w2n Yz ->evaluate(Ybyw,s)=(Some(panSem.Return ret),t) ->exists b last,reached QG.entry_call start Y34 b/\evaluate(Y34,b)=(Some(panSem.Return ret),last) /\
Yy t=Yy last/\globals b=globals s|+ (strlit "heap_ptr",ValWord(Yab si(n2w 96))) /\
w2n si+96<=w2n(Yab si(n2w 96)) /\w2n(Yab si(n2w 96))<=w2n Yz/\Ya b(strlit "si")si/\
Ya b(strlit "np")(p+n2w 16)%w/\Ya b(strlit "nlen")(wit-n2w 16)%w.
Proof.
intros M R Sc H P O W Low Fit E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Alloc&_&Cont&Body& ->).
injection Args as<-;unfold lookup_code in Look;rewrite C,Yew in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z(n2w 96)val C eq_refl Alloc)as(h&Ptr&Room&Limit& -> &Mem&G)end.
change(Yo s h)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-;specialize(Room Fit).
change(w2n si+96<=w2n(Yab si(n2w 96)))in Room.
destruct(YcO _ _ _ _ _ _ Body)as(a&Put&Tail);destruct(Ybl _ _ _ _ Put)as(La&Ga).
assert(Ra:reached QG.entry_call start Ybyu a)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(Keep:forall key w,key<>strlit "si" ->Ya s key w ->Ya a key w)by(intros key w Ne V;unfold Ya;rewrite La;apply Yat;[congruence|exact V]).
assert(Si:Ya a(strlit "si")si)by(unfold Ya;rewrite La;apply YaS).
destruct(Yc2r start a last p wit si ret Ra(proj1(path_mapped _ _ _ _ M Ra))
(Keep(strlit "p")_ ltac:(discriminate)P)Si(Keep(strlit "o_npr")_ ltac:(discriminate)O) (Keep(strlit "o_wit")_ ltac:(discriminate)W)Tail)as(b&done_&Rb&Run&MemLast&Gb&Sb&Np&Len).
assert(Globals:globals b=globals s|+ (strlit "heap_ptr",ValWord(Yab si(n2w 96))))by(rewrite Gb,Ga;exact G).
exists b,done_;split;[exact Rb|];split;[exact Run|];split;[exact MemLast|];split;[exact Globals|];auto.
Qed.
End QaHZ.
Module QaHa.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaHC QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QaHZ QaG.
Theorem Yc2t {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:mapped start ->reached QG.entry_call start Ybyx s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yo s si ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n Yz ->w2n p+w2n n<=w2n limit ->evaluate(Ybyx,s)=(Some(panSem.Return ret),t) ->exists u last wit,reached QG.entry_call start Ybyw u/\evaluate(Ybyw,u)=(Some(panSem.Return ret),last) /\
Yy t=Yy last/\globals u=globals s/\Ya u(strlit "p")p/\Ya u(strlit "o_npr")(n2w 16) /\
Ya u(strlit "o_wit")wit/\w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit/\memory u=memory s.
Proof.
intros M R Sc Hp P Len Low Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(YaD Ybyy Ybyz s t ret eq_refl E)as(a&Check&Run).
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord n])by(cbn[extra.OPT_MMAP eval loc];rewrite Sc,Len;reflexivity).
destruct(Ybyi s a _ scratch(n2w 16)n 2 p limit C Args ltac:(lia)Check Room)as(wit&F0&F1&Bound).
pose proof(Ydq _(YbV 5)Ybyy eq_refl s a _ C Check)as Data.
assert(G:globals a=globals s)by exact(f_equal snd Data).
assert(Sca:FLOOKUP(globals a)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sc).
assert(Pa:Ya a(strlit "p")p)by(unfold Ya;rewrite(QaO.Ybi(strlit "p")Ybyy eq_refl _ _ _ Check Logic.I);exact P).
assert(Ra:reached QG.entry_call start Ybyz a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Check)]).
destruct(Y9F _ _ _ _ _ _ _ _ _ Ra Run)as(v&last&Read&R1&Run1&M1).
destruct(Yg4 _ _ _ Read)as(w& ->);pose proof(Yme a(Var Global(strlit "ssz_offs"))scratch w Sca Read)as First;rewrite F0 in First;injection First as<-.
destruct(Y9F _ _ _ _ _ _ _ _ _ R1 Run1)as(val&last2&Read2&R2&Run2&M2).
lazymatch type of Read2 with eval ?st _=_=>set(b:=st)in*end.
destruct(Yg4 _ _ _ Read2)as(w& ->).
assert(Addr:eval b(YbyK 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval b(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn[eval extra.OPT_MMAP];rewrite(Sca:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Yme b _ _ _ Addr Read2)as Second;change(memory a(scratch+n2w 8)%w=panSem.Word w)in Second;rewrite F1 in Second;injection Second as<-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Pe:Ya en(strlit "p")p)by(unfold en,b;apply Yat;[discriminate|apply Yat;[discriminate|exact Pa]]).
assert(O:Ya en(strlit "o_npr")(n2w 16))by(unfold en,b;apply Yat;[discriminate|apply YaS]).
exists en,last2,wit;split;[exact R2|];split;[exact Run2|];split;[exact(eq_trans M1 M2)|];split;[exact G|].
split;[exact Pe|];split;[exact O|];split;[apply YaS|split;[exact Bound|exact(f_equal fst Data)]].
Qed.
Import Qpb QYD Qak QaG.
Theorem Yc2u {F}(start s t:state 64 F)p wit si ret:reached QG.entry_call start Ybyu s ->code s=Yh ->Ya s(strlit "p")p ->Ya s(strlit "si")si ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->evaluate(Ybyu,s)=(Some(panSem.Return ret),t) ->exists u last,reached QG.entry_call start Y34 u/\
evaluate(Y34,u)=(Some(panSem.Return ret),last) /\Yy t=Yy last/\globals u=globals s/\
Ya u(strlit "si")si/\Ya u(strlit "np")(p+n2w 16)%w/\Ya u(strlit "nlen")(wit-n2w 16)%w/\memory u=memory s/\44<=w2n(wit-n2w 16)%w.
Proof.
intros Site C P Si O W E;destruct(Y9F _ _ _ _ _ _ _ _ _ Site E)as(v&last&A&R&Run&M1).
cbn[eval extra.OPT_MMAP]in A;rewrite P,O in A;change(Some(ValWord(p+(n2w 16+n2w 0))%w)=Some v)in A;rewrite(proj1 WORD_ADD_0)in A;injection A as<-.
destruct(Y9F _ _ _ _ _ _ _ _ _ R Run)as(n&last2&B&R2&Run2&M2).
lazymatch type of B with eval ?st _=_=>set(en:=st)in*end.
assert(Oe:Ya en(strlit "o_npr")(n2w 16))by(apply Yat;[discriminate|exact O]).
assert(We:Ya en(strlit "o_wit")wit)by(apply Yat;[discriminate|exact W]).
cbn[eval extra.OPT_MMAP]in B;rewrite We,Oe in B;change(Some(ValWord(wit-n2w 16)%w)=Some n)in B;injection B as<-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(bound:=st)in*end.
destruct(YaD Ybyv Y34 bound last2 ret eq_refl Run2)as(u&Gate&Tail).
pose proof(Ydq _(YbV 3)Ybyv eq_refl bound u None C Gate)as D.
assert(K:forall key w,Ya bound key w ->Ya u key w)by(intros key w;unfold Ya;rewrite(QaO.Ybi key Ybyv eq_refl _ _ _ Gate Logic.I);auto).
exists u,last2;split;[eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ Gate)]|];split;[exact Tail|];split;[exact(eq_trans M1 M2)|];split;[exact(f_equal snd D)|].
assert(EnLen:Ya bound(strlit "nlen")(wit-n2w 16)%w)by apply YaS.
destruct(YWX bound u _ _ C Gate)as(Test&Same).
destruct(YOy _ _ _ Test)as(x&y&X&Y&Enough).
change(Ya bound(strlit "nlen")x)in X;unfold Ya in X,EnLen;rewrite EnLen in X;injection X as<-;injection Y as<-.
split;[|split;[|split;[|split;[exact(f_equal fst D)|exact Enough]]]];apply K;unfold bound,en;repeat first[apply YaS|apply Yat;[discriminate|]|assumption].
Qed.
Theorem Yc2v {F}(start s t:state 64 F)scratch p wit si ret:mapped start ->reached QG.entry_call start Ybyw s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yo s si ->Ya s(strlit "p")p ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->w2n scratch+40<=w2n si ->w2n si<=w2n Yz ->evaluate(Ybyw,s)=(Some(panSem.Return ret),t) ->exists b last,reached QG.entry_call start Y34 b/\evaluate(Y34,b)=(Some(panSem.Return ret),last) /\
Yy t=Yy last/\globals b=globals s|+ (strlit "heap_ptr",ValWord(Yab si(n2w 96))) /\
w2n si+96<=w2n(Yab si(n2w 96)) /\w2n(Yab si(n2w 96))<=w2n Yz/\Ya b(strlit "si")si/\
Ya b(strlit "np")(p+n2w 16)%w/\Ya b(strlit "nlen")(wit-n2w 16)%w/\44<=w2n(wit-n2w 16)%w/\
(forall addr,w2n addr<w2n si ->memory b addr=memory s addr).
Proof.
intros M R Sc H P O W Low Fit E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Alloc&_&Cont&Body& ->).
injection Args as<-;unfold lookup_code in Look;rewrite C,Yew in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z(n2w 96)val C eq_refl Alloc)as(h&Ptr&Room&Limit& -> &Mem&G)end.
change(Yo s h)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-;specialize(Room Fit).
change(w2n si+96<=w2n(Yab si(n2w 96)))in Room.
destruct(YcO _ _ _ _ _ _ Body)as(a&Put&Tail);destruct(Ybl _ _ _ _ Put)as(La&Ga).
assert(Ra:reached QG.entry_call start Ybyu a)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(Keep:forall key w,key<>strlit "si" ->Ya s key w ->Ya a key w)by(intros key w Ne V;unfold Ya;rewrite La;apply Yat;[congruence|exact V]).
assert(Si:Ya a(strlit "si")si)by(unfold Ya;rewrite La;apply YaS).
destruct(Yc2u start a last p wit si ret Ra(proj1(path_mapped _ _ _ _ M Ra))
(Keep(strlit "p")_ ltac:(discriminate)P)Si(Keep(strlit "o_npr")_ ltac:(discriminate)O) (Keep(strlit "o_wit")_ ltac:(discriminate)W)Tail)as(b&done_&Rb&Run&MemLast&Gb&Sb&Np&Len&Same&Min).
assert(Globals:globals b=globals s|+ (strlit "heap_ptr",ValWord(Yab si(n2w 96))))by(rewrite Gb,Ga;exact G).
exists b,done_;split;[exact Rb|];split;[exact Run|];split;[exact MemLast|];split;[exact Globals|];split;[exact Room|];split;[exact Limit|];split;[exact Sb|];split;[exact Np|];split;[exact Len|];split;[exact Min|].
lazymatch type of Put with evaluate(_,?bound)=_=>pose proof(Ybe bound(strlit "si")si(n2w 88)ltac:(apply YaS))as Dest;destruct(YtR _ _ _ _ Put)as(v&Read);destruct(Yxh _ _ _ _ Read)as(word& ->);destruct(YbK bound a _ _ _ _ Dest Read Put)as(_&_&Other)end.
intros addr Small;rewrite Same,Other by(intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(w2n Yz)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia);lia);exact(f_equal(fun m=>m addr)Mem).
Qed.
End QaHa.
Module QaHb.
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
Import QN QT QU QZ Qdd QaN Qc5 Qbc QaO Qak QJ QQ Qad Qbe QfI QZ0 QY7 QX3 Q1q QY6 QdP Qds QbJ Qa0 Qg5 Qir QaX Qa4 QYD QG.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaGc Qah QaGx QaGw QaGy QaN Qgy Qay QaY QaC Qaw QaHC QaGd QaGe Qab QaB QfI QH2 Qad QaL Qae QcX QY QaGf QaGa QaGY Qaf QZ Qde QaGQ QYg QbJ QYD QaHD Qjj Qjd Qak Qpb QaG.
Import GasLimit.
Import Qcf QaGb QaGZ QYg.
Theorem Yc2w {F} input(start s t:state 64 F)scratch np len(limit:word 64)ret:mapped start ->reached QG.entry_call start Y34 s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "np")np ->Ya s(strlit "nlen")len ->w2n scratch+16<dimword 64 ->w2n np+w2n len<=w2n limit ->YaC0 s np input(Y35 input)4 ->evaluate(Y34,s)=(Some(panSem.Return ret),t) ->YSG input=Y35 input+44.
Proof.
intros M Site Sc Np Len Gap Room Bytes E.
destruct(Y9F _ _ _ _ _ _ _ _ _ Site E)as(v0&t0&V0&R0&E0&_).
pose proof(YaC1 s(strlit "np")np input(Y35 input)Np Bytes)as First.
change(eval s(YaBz(strlit "np"))=Some v0)in V0;rewrite First in V0;injection V0 as<-.
destruct(Y9F _ _ _ _ _ _ _ _ _ R0 E0)as(v1&t1&V1&R1&E1&_);destruct(Yxh _ _ _ _ V1)as(hi& ->).
destruct(Y9F _ _ _ _ _ _ _ _ _ R1 E1)as(v2&t2&V2&R2&E2&_);destruct(Yxh _ _ _ _ V2)as(rq& ->).
lazymatch type of E2 with evaluate(_,?en)=_=>set(b:=en)in*end.
destruct(YgK _ _ _ _ Ybyt _ _ _ _ _ R2 E2)as(after&last&Path&At&Slots&Run).
destruct(YfJ _ _ _ _ _ Path)as(pre&Cut&Data).
pose proof(proj1(path_mapped _ _ _ _ M R2))as C.
destruct(Ybys b pre scratch(n2w(le32 input(Y35 input)))hi rq len np limit C Sc
ltac:(unfold b;apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]])ltac:(unfold b;apply Yat;[discriminate|apply YaS])ltac:(apply YaS)ltac:(unfold b;repeat(apply Yat;[discriminate|]);exact Len)Gap Room Cut)as(Eq&_).
apply(f_equal w2n)in Eq;rewrite w2n_n2w,N.mod_small in Eq by(pose proof(YaBt input(Y35 input));change(le32 input(Y35 input)<18446744073709551616);lia).
change(w2n(n2w 44:word 64))with 44 in Eq;rewrite YaC3,Eq;reflexivity.
Qed.
End QaHb.
Module QaHc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QZ Qaw Qdd QaC QaN Qgy QaL Qc5 QaG Qbc QaO QiO Qak QaGR QaGj.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition Yc2x low(p:prog 64):=forall F(s t:state 64 F)pl wd ret,Ya s(strlit "pl")pl ->Ya s(strlit "nwd")wd ->w2n pl+136<dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\globals t=globals s/\
forall a,w2n a<w2n pl+low \/w2n pl+136<=w2n a ->memory t a=memory s a.
Lemma Yc2y low:Yc2x low(panLang.Return(loc "pl")).
Proof. intros F s t pl wd ret P W Fit E;rewrite evaluate_eqn in E;cbn[loc evaluate_body eval]in E;rewrite P in E;destruct(_<=?_)in E;[injection E as<- <-;auto|discriminate]. Qed.
Definition Yc2z(e:exp 64):=forall F(s:state 64 F)wd v,Ya s(strlit "nwd")wd ->eval s e=Some v ->exists w,v=Val w.
Lemma Yc30 op args:Yc2z(Op op args).
Proof. intros F s wd v W V;destruct(Yxh _ _ _ _ V)as(w& ->);eexists;reflexivity. Qed.
Lemma Yc31:Yc2z(loc "nwd").
Proof. intros F s wd v W V;change(FLOOKUP(locals s)(strlit "nwd")=Some v)in V;rewrite W in V;injection V as<-;eexists;reflexivity. Qed.
Lemma Yc32 low off e q:low<=off<136 ->Yc2z e ->Yc2x low q ->Yc2x low(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)q).
Proof.
intros Range Scalar Tail F s t pl wd ret P W Fit E;destruct(YcO _ _ _ _ _ _ E)as(u&Put&Run).
destruct(Ybl _ _ _ _ Put)as(Loc&Gl);destruct(YtR _ _ _ _ Put)as(v&V);destruct(Scalar F s wd v W V)as(x& ->).
destruct(Tail F u t pl wd ret ltac:(unfold Ya;rewrite Loc;exact P)ltac:(unfold Ya;rewrite Loc;exact W)Fit Run)as(Out&G&Keep).
split;[exact Out|];split;[congruence|];intros a Apart;rewrite Keep by exact Apart.
apply(Yabs s u _ _ _ x(Ybe _ _ _ _ P)V Put);intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
Definition Yc33:=match YbyP with Seq _(Seq _(Seq _(Seq _ q)))=>q|_=>panLang.Skip end.
Theorem Yc34:Yc2x 80 Yc33.
Proof. repeat first[apply Yc32;[lia|apply Yc30|]|apply Yc2y]. Qed.
Theorem Yc35:Yc2x 48 YbyP.
Proof. repeat first[apply Yc32;[lia|first[apply Yc30|apply Yc31]|]|apply Yc2y]. Qed.
End QaHc.
Module QaHd.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj.
Theorem Yc36 input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ygs s ->evaluate(Ygs,s)=(None,t) ->exists base,Yo s base/\
let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in
Ya t(strlit "si")si/\memory t si=panSem.Word(Yab si(n2w 96)) /\
memory t(Yab si(n2w 96))=panSem.Word(base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros D At Run;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.Yae _ _ _ D).
destruct(Yc0m start s Ygs M Base(Yc0f _ _ D)eq_refl At)as(scratch&Sc&base&Hp&Low&Fit).
destruct(Yc0w start s Ygs M Base eq_refl At)as(hp&Ptr&_&_&Align).
unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc0v HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(YbrC _ _ _ D))).
exists base;split;[exact Hp|].
exact(Yc0X input start s t base scratch M At Hp Sc Low Fit Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity)
(eq_trans(Yaj8 _ _ _ _ At)(Yalg guestAst _ s0 D))Run).
Qed.
End QaHd.
Module QaHe.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGZ QaGt QH2 QaGn QaGe QaGk QaGu.
Definition Yc37(floor:word 64->N)(p:prog 64):=forall F(s t:state 64 F)hp ret,mapped s ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaJ(floor hp)(globals t).
Lemma Yc38 mark p target floor:prefix_target mark[]p=Some target ->call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")5)(before_mark mark p)=true ->Yc37 floor target ->Yc37 floor p.
Proof.
intros Found Clean Quot F s t hp ret M H Fit E;destruct(YgK _ _ _ _ Found _ _ _ _ _(reached_root p s)E)as(b&last&Path&At&_&Run).
destruct(YfJ _ _ _ _ _ Path)as(u&Cut&Data).
assert(Hb:Yo b hp)by(unfold Yo;rewrite<-(f_equal snd Data:globals u=globals b),(YbI _ _(Ybx _ 5)_ Clean s u _(proj1 M)Cut);exact H).
pose proof(Quot F b last hp ret(path_mapped _ _ _ _ M At)Hb Fit Run)as Floor.
destruct(YrC _ _ _ _ _ Path _ _ Run)as(v&Run2&Out);rewrite E in Run2;injection Run2 as<-;rewrite(f_equal snd Out:globals t=globals last);exact Floor.
Qed.
Definition Yc39:=match Ybyw with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Yc3A:Yc37(fun hp=>w2n hp+136)YWF.
Proof.
intros F s t hp ret M H Fit E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&last&Args&Look&Call&Tail& ->).
assert(Fn:FLOOKUP Yh(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_decode_payload,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yc00 en z hp val M H Fit Call)as Floor;pose proof(YQ _ _ _ _ Call(M:mapped en))as Mz end.
lazymatch type of Tail with evaluate(_,?en)=_=>exact(YpQ _(YsP _)_(decoder_heap_sound _) (Seq Ybyk Ybyl)eq_refl en last _ Mz Floor Tail Logic.I)end.
Qed.
Lemma Yc3B:Yc37(fun hp=>w2n hp+136)Yc39.
Proof. eapply(Yc38(Yfd "pl")Yc39 YWF);[reflexivity|vm_compute;reflexivity|exact Yc3A]. Qed.
Definition Yc3C(hp:word 64):=w2n(Yab hp(n2w 96))+136.
Lemma Yc3D:Yc37 Yc3C Ybyw.
Proof.
intros F s t hp ret M H Fit E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&last&Args&Look&Call&Tail& ->).
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls sh|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w 96)val(proj1 M)eq_refl Call)as(p&Ptr&_&Cap& -> &_&G);pose proof(YQ _ _ _ _ Call(M:mapped en))as Mz end.
change(Yo s p)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Hz:Yo z(Yab hp(n2w 96)))by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(_,?en)=_=>exact(Yc3B F en last(Yab hp(n2w 96))ret Mz Hz Cap Tail)end.
Qed.
Theorem Yc3E:Yc37 Yc3C(Yi guestFn_decode_stateless_input).
Proof. apply(Yc38(Yfd "si")_ Ybyw);[reflexivity|vm_compute;reflexivity|exact Yc3D]. Qed.
End QaHe.
Module QaHf.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaHe QaGk Qzy.
Lemma Yc3F {F}(s t:state 64 F)f args ret:evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\globals t=globals u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption||reflexivity.
Qed.
Import Qa1B.
Definition Yc3G(si:word 64):=N.max(w2n si+96) (Yc3C si).
Theorem Yc3H input(start s t:state 64 HostMemory)base ret:mapped start ->reached QG.entry_call start YZE s ->Yo s base ->w2n base<=w2n Yz ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YZE,s)=(Some(panSem.Return ret),t) ->let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in
YaJ(Yc3G si)(globals t).
Proof.
intros M R Hp Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yr7 _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&sh&val&z&last&Args&Look&Visit&Call&_&Cont&Body& ->).
injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ybz3 input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&Hnew&Space&Limit&Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Cb:code b=Yh)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(Yc3F _ _ _ _ _ Body)as(args&pc2&ls2&sh2&end_&Args2&Look2&Run&Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yh(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yi guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
change(YaJ(Yc3G(Yab base(n2w(LENGTH input)+n2w 8)%w)) (globals last));rewrite Mem.
lazymatch type of Run with evaluate(_,?entry)=_=>pose proof(Yc3E HostMemory entry end_ _ ret(path_mapped _ _ _ _ M EndR)Hnew Limit Run)as Floor end.
set(si:=Yab base(n2w(LENGTH input)+n2w 8)%w)in*.
destruct Floor as(hp&Ptr&Lo&Hi);exists hp;split;[exact Ptr|];split;[|exact Hi].
unfold Yc3G;apply N.max_lub;[|exact Lo].
pose proof(YaHT si 96 ltac:(change(w2n si<=2952790016)in Limit;change(dimword 64)with 18446744073709551616;lia))as Room.
unfold Yc3C in Lo;lia.
Qed.
End QaHf.
Module QaHg.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHf QaHe QaGk Qzy.
Theorem Yc3I input(start s t:state 64 HostMemory)base ret:mapped start ->reached QG.entry_call start(Yi guestFn_decode_host_input)s ->Yo s base ->w2n base<=w2n Yz ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate((Yi guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->YaJ(Yc3G(Yab base(n2w(LENGTH input)+n2w 8)%w))(globals t).
Proof.
intros M R Hp Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaD Y8f YZE s t ret eq_refl E)as(a&Pre&Tail).
assert(Ra:reached QG.entry_call start YZE a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc0V(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa&Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
exact(Yc3H input start a t base ret M Ra ltac:(unfold Yo;rewrite(Yc0U s a _(proj1 Ms)Pre);exact Hp)Fit Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem Yc3J input(start s t:state 64 HostMemory)base:mapped start ->reached QG.entry_call start Ygs s ->Yo s base ->w2n base<=w2n Yz ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Ygs,s)=(None,t) ->YaJ(Yc3G(Yab base(n2w(LENGTH input)+n2w 8)%w))(globals t).
Proof.
intros M Site Hp Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Ygs in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Ybqr L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(Yc3I input start en u base rv M At Hp Fit Al O H Dom Run)as Floor end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
exact Floor.
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exfalso;eapply(Y7l Ya1Z);[reflexivity|exact E].
Qed.
Theorem Yc3K input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ygs s ->evaluate(Ygs,s)=(None,t) ->exists base,Yo s base/\
YaJ(Yc3G(Yab base(n2w(LENGTH input)+n2w 8)%w))(globals t).
Proof.
intros D At Run;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qav.Yae _ _ _ D).
destruct(Yc0m start s Ygs M Base(Yc0f _ _ D)eq_refl At)as(scratch&Sc&base&Hp&Low&Fit).
destruct(Yc0w start s Ygs M Base eq_refl At)as(hp&Ptr&_&_&Align).
unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc0v HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(YbrC _ _ _ D))).
exists base;split;[exact Hp|].
exact(Yc3J input start s t base M At Hp Fit Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity)
(eq_trans(Yaj8 _ _ _ _ At)(Yalg guestAst _ s0 D))Run).
Qed.
End QaHg.
Module QaHh.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGk QaH7 QaH8.
Definition Yc3L {F}(s:state 64 F):=exists scratch,FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\YaJ(w2n scratch+32)(globals s).
Lemma Yc3M:forallb(entry_ok(strlit "ssz_len_chunk")Yc0b)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yc3N {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->FLOOKUP(globals t)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)).
Proof. intro E;refine(Yc0e _ guestAst s t None _ E _ _);[intros w Bad;discriminate Bad|vm_compute;reflexivity]. Qed.
Theorem Yc3O {F}(s t:state 64 F)ret:mapped s ->Yc3L s ->evaluate(Yi guestFn_ssz_init,s)=(Some(panSem.Return ret),t) ->Yc3L t.
Proof.
intros M(old&S&hp&H&Gap&Fit)E.
change(evaluate(Seq Yc0Z(Seq(Yls(strlit "ssz_len_chunk")32)(Seq(Yls(strlit "ssz_offs")64)Yc0a)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yc0Z,s))as[r a]eqn:Guard in E.
pose proof(Ydq _(YbV 2)Yc0Z eq_refl s a r(proj1 M)Guard)as Data.
destruct r as[r|]in E,Guard,Data.
{ injection E as _<-;exists old;rewrite(f_equal snd Data:globals a=globals s);split;[exact S|exists hp;auto]. }
pose proof(YQ _ _ _ _ Guard M)as Ma;destruct(YaD(Yls(strlit "ssz_len_chunk")32)_ a t ret eq_refl E)as(b&First&E1).
destruct(Ysx a b _ 32 hp(proj1 Ma)ltac:(rewrite(f_equal snd Data:globals a=globals s);exact H)Fit eq_refl First)as(Room1&Hi1&_&G1).
pose proof(YQ _ _ _ _ First Ma)as Mb.
set(tail:=Seq(Yls(strlit "ssz_offs")64)Yc0a)in E1.
assert(Floor:YaJ(w2n hp+32)(globals b))by(exists(Yab hp(n2w 32));split;[rewrite G1,!FLOOKUP_UPDATE;reflexivity|lia]).
exists hp;split.
- rewrite(Yar _ _ Yc3M(tail,b) (proj1 Mb)eq_refl _ _ E1);change(FLOOKUP(globals b)(strlit "ssz_len_chunk")=Some(ValWord hp));rewrite G1,FLOOKUP_UPDATE;reflexivity.
- exact(YpQ _(YsP _)YMp(YbJD _)tail eq_refl b t _ Mb Floor E1 Logic.I).
Qed.
End QaHh.
Module QaHi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR.
Local Opaque evaluate.
Import Qir Qay QeD.
Import Ast.
Import QdU Qhm Qm7.
Import lemmas.
Import QaO.
Import alist.
Import panProps.
Import QbJ Qk8 QoE Qng QaL QfT Qdf.
Import asm.
Import QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8.
Import Parameters.
Import Qok Qp0 QpZ QqH Qp1 Qqc.
Local Opaque Yh.
Import Qpx Qp4 QjP Qqr.
Local Opaque Yh.
Import Qpk Qmx Qfz Qa2 Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qau Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qax Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qao QaM Qcs Qco QfX QfR QsC Qbr.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag Qcs.
Import Parameters.
Import Qco Qqp QaM Qow QqO Qao QbL Qld Qll Qax Qaa Qae Qad Qv6 QMQ QiU Qfl Qy8 Qrj.
Import alignment.
Import Qqs Qan Qkc QcU QGs Qam QaS Qcd Qmd Qc4 QaH7 QaH8 QfE Qdm QkK QaH9 QaHh.
Example length_path_checks:forallb(entry_ok(strlit "ssz_len_chunk")Yc0i)(functions guestAst)=true/\
forallb(entry_ok(strlit "ssz_len_chunk")Yc0k)(functions guestAst)=true/\
keeps_key(strlit "ssz_len_chunk")Yc0k Yc0h=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yc3P {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)) ->decode_mark p=true ->reached QG.entry_call s p u ->Yc3L u.
Proof.
intros M Base Initial Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(Yc0l Yf3 _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem)C)as Ca.
destruct(Yc0l Ymr _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha)Ca)as Cb.
destruct(Yc0l YmX _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)as Cc.
destruct(Yc0l Yc0g Yc0h c u p Cc eq_refl Mark T3)as(d&SSZ&T4).
destruct workspace_path_checks as(_&_&_&_&Ex&NoInit&Marks&Pure);destruct length_path_checks as(Pre&Post&PostSafe).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0))).
{ pose proof(Yar _ _ Pre(YmX,b)Cb eq_refl _ _ Sponge)as Z3.
pose proof(Yar _ _ Pre(Ymr,a)Ca eq_refl _ _ Sha)as Z2.
pose proof(Yar _ _ Pre(Yf3,entry)C eq_refl _ _ Mem)as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(Ybwo entry a b c M Base Mem Sha Sponge)as(hp&Hp&Lo&Hi).
assert(Old:Yc3L c)by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(32<=w2n hp<=w2n Yz);change(2701132496<=w2n hp)in Lo;lia]]).
destruct(YbE _ _ _ _ _ SSZ Logic.I)as(vs2&pc&ls2&sh2&rv&z&Args2&Look&Run&_& ->).
assert(Fn:FLOOKUP Yh(strlit "ssz_init")=Some([],(Yi guestFn_ssz_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cc Fn Look)as ->.
assert(Mc:mapped c)by(exact(YQ _ _ _ _ Sponge(YQ _ _ _ _ Sha(YQ _ _ _ _ Mem M)))).
destruct(Yc3O(set_locals ls2(dec_clock c))z rv Mc Old Run)as(scratch&Sc&Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc)as Cz.
set(d:=set_locals(locals c)z)in T4.
exists scratch;split;[rewrite(proj2(Yal _ _ Post Yc0h d p u Cz PostSafe T4));exact Sc|].
refine(Ynf Yc0h d(w2n scratch+32)Cz _ decode_mark Ex Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)Yc0h d q y Cz NoInit Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
End QaHi.
Module QaHj.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Definition Yc3Q(len:exp 64):prog 64:=Seq(discard "memzero"[loc "out";panLang.Const(n2w 32)])
(Seq(discard "memcpy"[loc "out";loc "p";len])(panLang.Return(panLang.Const(n2w 0)))).
Lemma Yc3R {F}(s t:state 64 F)len n dst ret:code s=Yh ->Ya s(strlit "out")dst ->n<=32 ->w2n dst+32<=dimword 64 ->
(forall u:state 64 F,locals u=locals s ->eval u len=Some(ValWord(n2w n))) ->evaluate(Yc3Q len,s)=(Some(panSem.Return ret),t) ->YdH s t(w2n dst)32.
Proof.
intros C Out Small Fit Len E;unfold Yc3Q in E.
destruct(YaD(discard "memzero"[loc "out";panLang.Const(n2w 32)])_ _ _ _ eq_refl E)as(u&Clear&Tail).
destruct(YaD(discard "memcpy"[loc "out";loc "p";len])_ _ _ _ eq_refl Tail)as(z&Copy&Ret).
rewrite(Ypj _ _ _ Ret).
destruct(YPC s u(loc "out") (panLang.Const(n2w 32))dst 32 C Out eq_refl ltac:(vm_compute;reflexivity)Fit Clear)as(L&_&W).
assert(O:Ya u(strlit "out")dst)by(unfold Ya;rewrite L;exact Out).
pose proof(QeA.copy_call_range u z(loc "out") (loc "p")len dst n(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)O(Len u L)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as W2.
intros a Sep;change(memory z a=memory s a);rewrite(W2 a)by lia;exact(W a Sep).
Qed.
Theorem Yc3S {F}(s t:state 64 F)dst ret:code s=Yh ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(Yi guestFn_htr_u64_at,s)=(Some(panSem.Return ret),t) ->YdH s t(w2n dst)32.
Proof. intros C O Fit E;exact(Yc3R s t(panLang.Const(n2w 8))8 dst ret C O ltac:(lia)Fit(fun _ _=>eq_refl)E). Qed.
End QaHj.
Module QaHk.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Fixpoint byte_output_check key width(p:prog 64):bool:=match p with|Dec k _ _ b=>bool_decide(k<>key) &&byte_output_check key width b|Assign Local k _=>bool_decide(k<>key)
|Seq a b=>byte_output_check key width a&&byte_output_check key width b|StoreByte a _=>match Yyo key a with Some off=>off<? width|None=>false end|panLang.Return _=>true|_=>false end.
Lemma Yc3T {F} key width p:byte_output_check key width p=true ->forall(s t:state 64 F)out r a,Ya s key out ->w2n out+width<=dimword 64 ->
(w2n a+8<=w2n out \/w2n out+width<=w2n a) ->evaluate(p,s)=(r,t) ->memory t a=memory s a/\(r=None ->Ya t key out).
Proof.
induction p;cbn[byte_output_check];intro Ch;try discriminate Ch;intros st t out r a K Room Sep E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- apply andb_true_iff in Ch as(D&Ch);apply bool_decide_spec in D.
destruct(eval st e)as[val|]eqn:V;[|injection E as<- <-;auto];destruct(bool_decide _)eqn:Sh;[|injection E as<- <-;auto].
destruct(evaluate(p,_))as[o u]eqn:Run;injection E as<- <-.
assert(B:Ya(set_var m val st)key out)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact K).
destruct(IHp Ch _ _ out o a B Room Sep Run)as(M&W).
split;[exact M|intro Normal;specialize(W Normal);change(FLOOKUP(res_var(locals u)(m,FLOOKUP(locals st)m))key=Some(ValWord out));rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence||exact W].
- destruct v;try discriminate Ch;apply bool_decide_spec in Ch.
destruct(eval st e)as[val|];[destruct(is_valid_value _ _ _ _)|];injection E as<- <-;split;try reflexivity;try solve[auto];intro Done.
unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact K.
- destruct(Yyo key e)as[off|]eqn:A;[|discriminate Ch];apply N.ltb_lt in Ch.
rewrite(Yae5 _ _ _ _ _ A K)in E;destruct(eval st e0)as[[[w]| | ]|];try solve[injection E as<- <-;auto].
cbn[ValWord]in E;unfold mem_store_byte in E;destruct(memory st(byte_align _));destruct(classical_dec _);injection E as<- <-;split;try solve[auto];try reflexivity.
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|];[|reflexivity].
exfalso;subst a;unfold byte_align in Sep;rewrite w2n_align,Yq in Sep by lia;change((w2n out+off)/8*8+8<=w2n out \/w2n out+width<=(w2n out+off)/8*8)in Sep;lia.
- apply andb_true_iff in Ch as(A&B);destruct(evaluate(p1,st))as[o u]eqn:P.
destruct(IHp1 A _ _ _ o a K Room Sep P)as(M&W);destruct o;[injection E as<- <-;auto|].
destruct(IHp2 B _ _ _ r a(W eq_refl)Room Sep E)as(N&H);split;[congruence|exact H].
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;split;try reflexivity;congruence.
Qed.
Example sha_pair_output_check:byte_output_check(strlit "out")32(Yi guestFn_sha256_pair)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc3U {F}(s t:state 64 F)out r:Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Yi guestFn_sha256_pair,s)=(r,t) ->YdH s t(w2n out)32.
Proof. intros O Room E a Sep;exact(proj1(Yc3T _ _ _ sha_pair_output_check s t out r a O Room Sep E)). Qed.
End QaHk.
Module QaHl.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Import QaHj QaHk.
Definition chunk_guard:=Cmp NotLower(panLang.Const(n2w 32))(loc "n").
Definition Yc3V:=match Yi guestFn_htr_bytes_vector with Seq _ q=>q|_=>panLang.Skip end.
Lemma Yc3W {F}(s t:state 64 F)n out ret:code s=Yh ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=32 ->w2n out+32<=dimword 64 ->evaluate(Yi guestFn_htr_bytes_vector,s)=(Some(panSem.Return ret),t) ->YdH s t(w2n out)32.
Proof.
intros C O Nw Small Room E.
change(evaluate(Seq(If chunk_guard(Yc3Q(loc "n"))panLang.Skip)Yc3V,s)=(Some(panSem.Return ret),t))in E.
assert(Test:eval s chunk_guard=Some(ValWord(n2w 1))).
{ cbn[chunk_guard eval loc];rewrite Nw;cbn[ValWord word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 32:word 64))with 32;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
assert(B:(32<? n)=false)by(apply N.ltb_ge;lia);rewrite B;reflexivity. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite Test in E;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(evaluate(Yc3Q(loc "n"),s))as[[r|]u]eqn:P;[injection E as -> <-|exfalso;exact(Y7l(Yc3Q(loc "n"))eq_refl s u P)].
refine(Yc3R s u(loc "n")n out ret C O Small Room _ P).
intros x L;change(Ya x(strlit "n")(n2w n));unfold Ya;rewrite L;exact Nw.
Qed.
Lemma Yc3X {F}(s t:state 64 F)lhs rhs dst out:code s=Yh ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->evaluate(discard "sha256_pair"[lhs;rhs;dst],s)=(None,t) ->YdH s t(w2n out)32.
Proof.
intros C O Room E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O in Args;destruct(eval s lhs), (eval s rhs);try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "sha256_pair")=Some([(strlit "input_a",One);(strlit "input_b",One);(strlit "out",One)],(Yi guestFn_sha256_pair,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>refine(Yc3U st z out _ _ Room Run)end.
unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QaHl.
Module QaHm.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Import asm.
Import QaHj QaHk.
Definition Yc3Y f dst value:prog 64:=panLang.Call(Some(None,None))f[dst;value].
Definition Yc3Z(key:mlstring)(width:N)(p:prog 64):=forall F(s t:state 64 F)dst ret,code s=Yh ->Ya s key dst ->w2n dst+width<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YdH s t(w2n dst)width.
Lemma Yc3a f key param width body:FLOOKUP Yh f=Some([(key,One);(param,One)],(body,One)) ->key<>param ->Yc3Z key width body ->forall F(s t:state 64 F)dst value base,code s=Yh ->eval s dst=Some(ValWord base) ->w2n base+width<=dimword 64 ->evaluate(Yc3Y f dst value,s)=(None,t) ->locals t=locals s/\YdH s t(w2n base)width.
Proof.
intros Fn Dist Writer F s t dst value base C D Room E.
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&ret&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args;destruct(eval s value);[injection Args as<-|discriminate Args].
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
split;[reflexivity|];lazymatch type of Run with evaluate(_,?en)=_=>refine(Writer F en z base ret C _ Room Run)end.
unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn[List.rev List.app ALOOKUP];destruct(decide _);[congruence|];destruct(decide _);congruence.
Qed.
Lemma Yc3b:Yc3Z(strlit "p")4(Yi guestFn_st_le32).
Proof.
intros F s t base ret C D Room E a Sep;apply(proj1(Yc3T(strlit "p")4(Yi guestFn_st_le32)ltac:(vm_compute;reflexivity)s t base _ a D Room Sep E)).
Qed.
Definition Yc3c dst value:=Yc3Y(strlit "st_le32")dst value.
Example little_word_decl:FLOOKUP Yh(strlit "st_le32")=Some([(strlit "p",One);(strlit "v",One)],(Yi guestFn_st_le32,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yc3d:Yc3Z(strlit "p")8(Yi guestFn_st_le64).
Proof.
intros F s t base ret C D Room E.
lazymatch type of E with evaluate(_,s)=_=>change(evaluate(Seq(Yc3c(loc "p")(loc "v"))
(Seq(Yc3c(increment(strlit "p")(n2w 4))(panLang.Shift ast.Lsr(loc "v")(panLang.Const(n2w 32))))
(panLang.Return(panLang.Const(n2w 0)))),s)=(Some(panSem.Return ret),t))in E end.
destruct(YaD(Yc3c _ _)_ _ _ _ eq_refl E)as(u&Lo&Tail).
destruct(YaD(Yc3c _ _)_ _ _ _ eq_refl Tail)as(z&Hi&Ret).
pose proof(Yc3a _ _ _ _ _ little_word_decl ltac:(discriminate)Yc3b)as W.
destruct(W F s u(loc "p")_ base C D ltac:(lia)Lo)as(L&Low).
assert(P:Ya u(strlit "p")base)by(unfold Ya;rewrite L;exact D).
assert(Plus:w2n(base+n2w 4)%w=w2n base+4)by(apply Yq;lia).
destruct(W F u z(increment(strlit "p")(n2w 4))_(base+n2w 4)%w(eq_trans(evaluate_code_invariant _ _ _ _ Lo)C) (Ybe _ _ _ _ P)ltac:(rewrite Plus;lia)Hi)as(_&High).
rewrite(Ypj _ _ _ Ret);intros a Sep;change(memory z a=memory s a);rewrite(High a)by(rewrite Plus;lia);apply Low;lia.
Qed.
End QaHm.
Module QaHn.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Import QaHj QaHk QaHl QaHm.
Definition Yc3e:exp 64:=Var Global(strlit "ssz_len_chunk").
Definition Yc3f:=YFt Yc3e(panLang.Const(n2w 32)).
Definition store_length:=Yc3Y(strlit "st_le64")Yc3e(loc "len").
Definition Yc3g:=discard "sha256_pair"[loc "root";Yc3e;loc "out"].
Theorem Yc3h {F}(s t:state 64 F)scratch out ret:code s=Yh ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->Ya s(strlit "out")out ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yi guestFn_mix_in_length,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C Sc O Fit Room E;change(evaluate(Seq Yc3f(Seq store_length(Seq Yc3g(panLang.Return(panLang.Const(n2w 0))))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaD Yc3f _ _ _ _ eq_refl E)as(u&Clear&Tail).
destruct(YaD store_length _ _ _ _ eq_refl Tail)as(v&Store&Last).
destruct(YaD Yc3g _ _ _ _ eq_refl Last)as(z&Hash&Ret).
destruct(YPC s u Yc3e(panLang.Const(n2w 32))scratch 32 C Sc eq_refl ltac:(vm_compute;reflexivity)Fit Clear)as(Lu&Gu&Wu).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)as Cu.
assert(Fn:FLOOKUP Yh(strlit "st_le64")=Some([(strlit "p",One);(strlit "v",One)],(Yi guestFn_st_le64,One)))by(vm_compute;reflexivity).
assert(Su:eval u Yc3e=Some(ValWord scratch))by(change(FLOOKUP(globals u)(strlit "ssz_len_chunk")=Some(ValWord scratch));rewrite Gu;exact Sc).
destruct(Yc3a _ _ _ _ _ Fn ltac:(discriminate)Yc3d F u v Yc3e(loc "len")scratch Cu Su ltac:(lia)Store)as(Lv&Wv).
assert(Ov:Ya v(strlit "out")out)by(unfold Ya;rewrite Lv,Lu;exact O).
pose proof(Yc3X v z(loc "root")Yc3e(loc "out")out(eq_trans(evaluate_code_invariant _ _ _ _ Store)Cu)Ov Room Hash)as Wz.
rewrite(Ypj _ _ _ Ret);intros a S D;change(memory z a=memory s a);rewrite(Wz a D),(Wv a)by lia;exact(Wu a S).
Qed.
End QaHn.
Module QaHo.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Import QaHj QaHk QaHl QaFJ Qa6E Qk8.
Lemma Yc3i {F}(P:state 64 F->Prop)g body:ordinary_with_bytes body=true ->
(forall s t w,P s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->evaluate(body,dec_clock s)=(None,t) ->P t) ->forall s t,P s ->evaluate(While g body,s)=(None,t) ->P t.
Proof.
intros Safe Step s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t Inv E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Inv].
assert(Nz:w<>n2w 0)by(intro Eq;subst;discriminate On).
destruct(clock s=?0)eqn:T;[discriminate E|apply N.eqb_neq in T].
destruct(evaluate(body,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfT body Safe _ _ _ B)as Bad;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ B)as Time;change(clock u<=clock s-1)in Time.
exact(IH(clock u)ltac:(lia)u eq_refl t(Step s u w Inv G Nz B)E).
Qed.
Definition Yc3j k:=indexed_address(strlit "buf")(strlit "j")k.
Definition Yc3k:=Op Add[loc "buf";Panop Mul[loc "j";panLang.Const(n2w 64)];panLang.Const(n2w 32)].
Definition Yc3l:=discard "sha256_pair"[Yc3j 64;Yc3k;Yc3j 32].
Definition Yc3m:prog 64:=Assign Local(strlit "j")(increment(strlit "j")(n2w 1)).
Definition Yc3n:=While(Cmp Less(loc "j")(loc "half"))(Seq Yc3l Yc3m).
Theorem Yc3o {F}(s t:state 64 F)buf half size:code s=Yh ->Ya s(strlit "buf")buf ->Ya s(strlit "j")(n2w 0) ->Ya s(strlit "half")(n2w half) ->half<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->evaluate(Yc3n,s)=(None,t) ->YdH s t(w2n buf)(size*32).
Proof.
intros C Buf J Half Small Cap Room E a Sep.
set(P:=fun u:state 64 F=>code u=Yh/\Ya u(strlit "buf")buf/\Ya u(strlit "half")(n2w half) /\
memory u a=memory s a/\exists i,i<=half/\Ya u(strlit "j")(n2w i)).
assert(Init:P s)by(unfold P;split;[exact C|];split;[exact Buf|];split;[exact Half|];split;[reflexivity|exists 0;split;[lia|exact J]]).
assert(R:P t).
{ refine(Yc3i P(Cmp Less(loc "j")(loc "half")) (Seq Yc3l Yc3m)eq_refl _ s t Init E).
intros st u w(Code&B&H&Cell&i&I&Ji)G Nz Step.
assert(Bi:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia]).
assert(Bh:w2n(n2w half:word 64)=half)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia]).
pose proof(Ybrg st _ _ _ _ _ Ji H ltac:(rewrite Bi;change(INT_MIN 64)with 9223372036854775808;change(2^58)with 288230376151711744 in Cap;lia)ltac:(rewrite Bh;change(INT_MIN 64)with 9223372036854775808;change(2^58)with 288230376151711744 in Cap;lia)G Nz)as Less;rewrite Bi,Bh in Less.
destruct(Ya3 _ _ _ _ Step)as(z&Hash&Inc).
assert(D:eval(dec_clock st)(Yc3j 32)=Some(ValWord(buf+n2w(i*32))%w)).
{ unfold Yc3j;rewrite(YuA(dec_clock st)_ _ _ _ 32 B Ji);unfold Ygr;rewrite word_mul_n2w;reflexivity. }
assert(Offset:w2n(buf+n2w(i*32))%w=w2n buf+i*32)by(apply Yq;lia).
pose proof(Yc3X(dec_clock st)z _ _ _ _ Code D ltac:(rewrite Offset;lia)Hash)as W.
destruct(YbE _ _ _ _ _ Hash Logic.I)as(vs&pc&ls&sh&ret&mid&Args&Look&Run&_&Eq).
assert(L:locals z=locals st)by(rewrite Eq;reflexivity).
assert(Jz:Ya z(strlit "j")(n2w i))by(unfold Ya;rewrite L;exact Ji).
rewrite evaluate_eqn in Inc;cbn[Yc3m evaluate_body]in Inc;rewrite(Ybe z _ _(n2w 1)Jz),word_add_n2w in Inc.
destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-|discriminate Inc].
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Code)|];split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact B|].
split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact H|].
split;[exact(eq_trans(W a ltac:(rewrite Offset;lia))Cell)|exists(i+1);split;[lia|unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]. }
exact(proj1(proj2(proj2(proj2 R)))).
Qed.
End QaHo.
Module QaHp.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Import QaHj QaHk QaHl QaFJ Qa6E Qk8 QaHo.
Definition Yc3p:exp 64:=panLang.Shift ast.Lsr(loc "cur")(panLang.Const(n2w 1)).
Definition Yc3q:prog 64:=Assign Local(strlit "cur")(loc "half").
Definition Yc3r:=Dec(strlit "half")One Yc3p(Dec(strlit "j")One(panLang.Const(n2w 0))(Seq Yc3n Yc3q)).
Definition Yc3s:=While(Cmp Less(panLang.Const(n2w 1))(loc "cur"))Yc3r.
Lemma Yc3t {F}(s:state 64 F)n:Ya s(strlit "cur")(n2w n) ->n<dimword 64 ->eval s Yc3p=Some(ValWord(n2w(n/2))).
Proof.
intros Nw Small;cbn[Yc3p eval loc];rewrite Nw.
change(Some(ValWord(word_lsr(n2w n:word 64)1))=Some(ValWord(n2w(n/2)))).
rewrite word_lsr_n2w_div,w2n_n2w,N.mod_small by exact Small;reflexivity.
Qed.
Lemma Yc3u {F}(s t:state 64 F)buf n size:code s=Yh ->Ya s(strlit "buf")buf ->Ya s(strlit "cur")(n2w n) ->n<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->evaluate(Yc3r,s)=(None,t) ->Ya t(strlit "cur")(n2w(n/2)) /\YdH s t(w2n buf)(size*32).
Proof.
intros C Buf Nw Small Cap Room E;destruct(YdV _ _ _ _ _ _ E)as(val&fin&V&Body& ->).
rewrite(Yc3t s n Nw ltac:(change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia))in V;injection V as<-.
destruct(YdV _ _ _ _ _ _ Body)as(val&z& [= <-] &SeqRun& ->).
destruct(Ya3 _ _ _ _ SeqRun)as(mid&Inner&Inc).
lazymatch type of Inner with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Half:Ya b(strlit "half")(n2w(n/2)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(B:Ya b(strlit "buf")buf)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf).
assert(J:Ya b(strlit "j")(n2w 0))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yc3o b mid buf(n/2)size C B J Half ltac:(lia)Cap Room Inner)as Mem.
assert(Hm:Ya mid(strlit "half")(n2w(n/2)))by(unfold Ya;rewrite(Ybi(strlit "half")Yc3n eq_refl _ _ _ Inner Logic.I);exact Half).
rewrite evaluate_eqn in Inc;cbn[Yc3q evaluate_body eval loc]in Inc;rewrite Hm in Inc;destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-|discriminate Inc].
split;[apply YcI;[discriminate|];apply YcI;[discriminate|];apply YaS|exact Mem].
Qed.
Theorem Yc3v {F}(s t:state 64 F)buf n size:code s=Yh ->Ya s(strlit "buf")buf ->Ya s(strlit "cur")(n2w n) ->n<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->evaluate(Yc3s,s)=(None,t) ->YdH s t(w2n buf)(size*32).
Proof.
intros C Buf Nw Small Cap Room E a Sep.
set(P:=fun x:state 64 F=>code x=Yh/\Ya x(strlit "buf")buf/\ memory x a=memory s a/\
exists i,i<=size/\Ya x(strlit "cur")(n2w i)).
assert(Init:P s)by(unfold P;repeat split;try assumption;exists n;auto).
assert(End:P t).
{ refine(Yc3i P _ Yc3r eq_refl _ s t Init E).
intros x z w(Code&B&Mem&i&I&Curr)_ _ Run.
destruct(Yc3u(dec_clock x)z buf i size Code B Curr I Cap Room Run)as(K&W).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)|].
split;[unfold Ya;rewrite(Ybi(strlit "buf")Yc3r eq_refl _ _ _ Run Logic.I);exact B|].
split;[exact(eq_trans(W a Sep)Mem)|exists(i/2);split;[lia|exact K]]. }
exact(proj1(proj2(proj2 End))).
Qed.
End QaHp.
Module QaHq.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Import QaHj QaHk QaHl QaFJ Qa6E Qk8 QaHo.
Definition Yc3w:exp 64:=Op Add[Var Global(strlit "zero_hashes");Panop Mul[loc "d";panLang.Const(n2w 32)]].
Definition Yc3x:=discard "sha256_pair"[loc "buf";Yc3w;loc "buf"].
Definition Yc3y:prog 64:=Assign Local(strlit "d")(increment(strlit "d")(n2w 1)).
Definition extend_loop:=While(Cmp Less(loc "d")(loc "target"))(Seq Yc3x Yc3y).
Lemma Yc3z {F}(s t:state 64 F)buf:code s=Yh ->Ya s(strlit "buf")buf ->w2n buf+32<=dimword 64 ->evaluate(extend_loop,s)=(None,t) ->YdH s t(w2n buf)32.
Proof.
intros C Buf Fit E a Sep;set(P:=fun x:state 64 F=>code x=Yh/\Ya x(strlit "buf")buf/\memory x a=memory s a).
assert(R:P t).
{ refine(Yc3i P _(Seq Yc3x Yc3y)eq_refl _ s t(conj C(conj Buf eq_refl))E).
intros x u w(Code&B&M)_ _ Run;destruct(Ya3 _ _ _ _ Run)as(z&Hash&D).
pose proof(Yc3X(dec_clock x)z(loc "buf")Yc3w(loc "buf")buf Code B Fit Hash)as W.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)|].
split;[unfold Ya;rewrite(Ybi(strlit "buf") (Seq Yc3x Yc3y)eq_refl _ _ _ Run Logic.I);exact B|].
rewrite evaluate_eqn in D;cbn[Yc3y evaluate_body]in D;destruct(eval z _);[destruct(is_valid_value _ _ _ _)|];try discriminate D;injection D as<-.
exact(eq_trans(W a Sep)M). }
exact(proj2(proj2 R)).
Qed.
Definition Yc40:=discard "memcpy"[loc "out";loc "buf";panLang.Const(n2w 32)].
Definition Yc41:=discard "heap_release"[loc "mark"].
Definition Yc42:=Seq extend_loop(Seq Yc40(Seq Yc41(panLang.Return(panLang.Const(n2w 0))))).
Theorem Yc43 {F}(s t:state 64 F)buf out ret:code s=Yh ->Ya s(strlit "buf")buf ->Ya s(strlit "out")out ->w2n buf+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yc42,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n buf \/w2n buf+32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B O Fit Room E;destruct(Ydv extend_loop _ _ _ _(fun x z v X=>YfT extend_loop eq_refl x z _ X)E)as(u&Loop&Body).
destruct(YaD Yc40 _ _ _ _ eq_refl Body)as(v&Copy&Rest).
destruct(YaD Yc41 _ _ _ _ eq_refl Rest)as(z&Rel&R).
pose proof(Yc3z s u buf C B Fit Loop)as W.
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite(Ybi(strlit "out")extend_loop eq_refl _ _ _ Loop Logic.I);exact O).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C)as Cu.
pose proof(QeA.copy_call_range u v(loc "out")(loc "buf")(panLang.Const(n2w 32))out 32 Cu Ou eq_refl ltac:(vm_compute;reflexivity)Room Copy)as V.
destruct(YbE _ _ _ _ _ Rel Logic.I)as(vs&pc&ls&sh&rv&mid&Args&L&Run&_& ->).
assert(Fn:FLOOKUP Yh(strlit "heap_release")=Some([(strlit "m",One)],(Yi guestFn_heap_release,One)))by(vm_compute;reflexivity).
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu)in L;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn L)as ->.
destruct(YaD(Assign Global(strlit "heap_ptr")(loc "m"))_ _ _ _ eq_refl Run)as(last&StorePtr&End).
rewrite(Ypj _ _ _ End)in R;rewrite(Ypj _ _ _ R).
rewrite evaluate_eqn in StorePtr;cbn[evaluate_body]in StorePtr;destruct(eval _ _)in StorePtr;[destruct(is_valid_value _ _ _ _)in StorePtr|];try discriminate StorePtr;injection StorePtr as<-.
intros a S D;change(memory v a=memory s a);rewrite(V a D);exact(W a S).
Qed.
End QaHq.
Module QaHr.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Import QaHj QaHk Qk8.
Definition Yc44:exp 64:=panLang.Shift ast.Lsr(increment(strlit "n")(n2w 31))(panLang.Const(n2w 5)).
Definition Yc45:exp 64:=Panop Mul[loc "count";panLang.Const(n2w 32)].
Definition Yc46:=discard "memcpy"[loc "buf";loc "p";loc "n"].
Definition Yc47:=YFt(Op Add[loc "buf";loc "n"])(Op Sub[Yc45;loc "n"]).
Definition Yc48:prog 64:=panLang.Return(panLang.RStruct[loc "buf";loc "count"]).
Lemma Yc49 {F}(s:state 64 F)n:Ya s(strlit "n")(n2w n) ->n+31<dimword 64 ->eval s Yc44=Some(ValWord(n2w((n+31)/32))).
Proof.
intros Nw Fit;cbn[Yc44 eval increment extra.OPT_MMAP];rewrite Nw.
change(Some(ValWord(word_lsr((n2w n:word 64)+n2w 31)%w 5))=Some(ValWord(n2w((n+31)/32)))).
rewrite word_add_n2w,word_lsr_n2w_div,w2n_n2w,N.mod_small by lia;reflexivity.
Qed.
Lemma Yc4A {F}(s:state 64 F)count:Ya s(strlit "count")(n2w count) ->eval s Yc45=Some(ValWord(n2w(count*32))).
Proof. intro Count;cbn[Yc45 eval loc extra.OPT_MMAP];rewrite Count;change(Some(ValWord((n2w count:word 64)*n2w 32)%w)=Some(ValWord(n2w(count*32))));rewrite word_mul_n2w;reflexivity. Qed.
Definition Yc4B:=Seq Yc46(Seq Yc47 Yc48).
Lemma Yc4C {F}(s t:state 64 F)buf n count ret:code s=Yh ->Ya s(strlit "buf")buf ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "count")(n2w count) ->n<=count*32 ->count*32+32<dimword 64 ->w2n buf+count*32<dimword 64 ->evaluate(Yc4B,s)=(Some(panSem.Return ret),t) ->ret=panSem.RStruct[ValWord buf;ValWord(n2w count)] /\YdH s t(w2n buf)(count*32).
Proof.
intros C Buf Nw Count Low Fit Room E;destruct(YaD Yc46 _ _ _ _ eq_refl E)as(u&Copy&Rest).
destruct(YaD Yc47 _ _ _ _ eq_refl Rest)as(z&Pad&R).
pose proof(QeA.copy_call_range s u(loc "buf")(loc "p")(loc "n")buf n C Buf Nw ltac:(lia)ltac:(lia)Copy)as W.
destruct(YbE _ _ _ _ _ Copy Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Run&_&Eq).
assert(L:locals u=locals s)by(rewrite Eq;reflexivity).
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite L;exact Buf).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold Ya;rewrite L;exact Nw).
assert(Ku:Ya u(strlit "count")(n2w count))by(unfold Ya;rewrite L;exact Count).
assert(Addr:eval u(Op Add[loc "buf";loc "n"])=Some(ValWord(buf+n2w n)%w))by(exact(Y2H u "buf" "n" buf(n2w n)Bu Nu)).
assert(Size:eval u(Op Sub[Yc45;loc "n"])=Some(ValWord(n2w(count*32-n)))).
{ cbn[eval extra.OPT_MMAP loc];rewrite(Yc4A u count Ku),Nu;rewrite n2w_sub by exact Low;reflexivity. }
assert(End:w2n(buf+n2w n)%w=w2n buf+n)by(apply Yq;lia).
destruct(YPC u z _ _(buf+n2w n)%w(count*32-n) (eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)Addr Size
ltac:(lia)ltac:(rewrite End;lia)Pad)as(Lz&_&P).
assert(Bz:Ya z(strlit "buf")buf)by(unfold Ya;rewrite Lz;exact Bu).
assert(Kz:Ya z(strlit "count")(n2w count))by(unfold Ya;rewrite Lz;exact Ku).
rewrite evaluate_eqn in R;cbn[Yc48 evaluate_body eval loc extra.OPT_MMAP]in R;rewrite Bz,Kz in R.
injection R as<- <-.
split;[reflexivity|];intros a Sep;change(memory z a=memory s a);rewrite(P a)by(rewrite End;lia);apply W;lia.
Qed.
Theorem Yc4D {F}(s t:state 64 F)hp n ret:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "n")(n2w n) ->n+63<dimword 64 ->evaluate(Yi guestFn_pack_bytes,s)=(Some(panSem.Return ret),t) ->let count:=(n+31)/32 in ret=panSem.RStruct[ValWord hp;ValWord(n2w count)] /\
w2n hp+count*32<=w2n(Yab hp(n2w(count*32))) /\w2n(Yab hp(n2w(count*32)))<=w2n Yz/\
YdH s t(w2n hp)(count*32).
Proof.
intros C H Fit Nw Small E;set(count:=(n+31)/32);cbv zeta;fold count.
change(evaluate(Dec(strlit "count")One Yc44(DecCall(strlit "buf")One(strlit "alloc")[Yc45]Yc4B),s)=(Some(panSem.Return ret),t))in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin&V&Body& ->).
rewrite(Yc49 s n Nw ltac:(lia))in V;injection V as<-;fold count in Body|-*.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Count:Ya b(strlit "count")(n2w count))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&z&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Yc4A b count Count)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(C:code b=Yh),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w(count*32))val C eq_refl Call)as(p&Hp&Room&Ceiling& -> &Mem&_)end.
change(Yo s p)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Round:n<=count*32<=n+31)by(unfold count;lia).
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x)in*end.
assert(Bu:Ya u(strlit "buf")hp)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nw).
assert(Ku:Ya u(strlit "count")(n2w count))by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(w2n_lt(Yab hp(n2w(count*32))))as Limit.
destruct(Yc4C u last hp n count ret(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Bu Nu Ku ltac:(lia)ltac:(lia)ltac:(lia)Tail)as(R&W).
split;[exact R|];split;[exact Room|];split;[exact Ceiling|];intros a Sep;change(memory last a=memory s a);rewrite(W a Sep);exact(f_equal(fun m=>m a)Mem).
Qed.
End QaHr.
Module QaHs.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Import QaHj QaHk QaHl QaFJ Qa6E Qk8 QaHo QaHp QaHq QaHr.
Definition Yc4E:=Dec(strlit "d")One(loc "dn")Yc42.
Definition Yc4F:=Dec(strlit "cur")One(loc "size")(Seq Yc3s Yc4E).
Lemma Yc4G {F}(s t:state 64 F)buf out size ret:code s=Yh ->Ya s(strlit "buf")buf ->Ya s(strlit "size")(n2w size) ->Ya s(strlit "out")out ->1<=size<=2^58 ->w2n buf+size*32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yc4F,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n buf \/w2n buf+size*32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B Sz O Cap Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&fin&Val&Both& ->).
change(FLOOKUP(locals s)(strlit "size")=Some val)in Val;unfold Ya in Sz;rewrite Sz in Val;injection Val as<-.
destruct(Ydv Yc3s _ _ _ _(fun x z v X=>YfT Yc3s eq_refl x z _ X)Both)as(u&Loop&Finish).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Bb:Ya b(strlit "buf")buf)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact B).
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(Cur:Ya b(strlit "cur")(n2w size))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yc3v b u buf size size C Bb Cur ltac:(lia)ltac:(lia)Fit Loop)as W.
destruct(returned_decl _ _ _ _ _ _ _ Finish)as(depth&z&_&Tail& ->).
lazymatch type of Tail with evaluate(_,?x)=_=>set(e:=x)in*end.
assert(Be:Ya e(strlit "buf")buf)by(unfold e,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Ybi(strlit "buf")Yc3s eq_refl _ _ _ Loop Logic.I);exact Bb).
assert(Oe:Ya e(strlit "out")out)by(unfold e,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Ybi(strlit "out")Yc3s eq_refl _ _ _ Loop Logic.I);exact Ob).
pose proof(Yc43 e z buf out ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C)Be Oe ltac:(lia)Room Tail)as Done.
intros a S D;change(memory z a=memory s a);exact(eq_trans(Done a ltac:(lia)D)(W a S)).
Qed.
Definition Yc4H(x:exp 64):=Panop Mul[x;panLang.Const(n2w 32)].
Lemma Yc4I {F}(s:state 64 F)x n:eval s x=Some(ValWord(n2w n)) ->eval s(Yc4H x)=Some(ValWord(n2w(n*32))).
Proof. intro X;cbn[Yc4H eval extra.OPT_MMAP];rewrite X;change(Some(ValWord((n2w n:word 64)*n2w 32)%w)=Some(ValWord(n2w(n*32))));rewrite word_mul_n2w;reflexivity. Qed.
Definition Yc4J:=discard "memcpy"[loc "buf";loc "p";Yc4H(loc "n")].
Definition zero_tail:=YFt(Op Add[loc "buf";Yc4H(loc "n")])(Yc4H(Op Sub[loc "size";loc "n"])).
Definition Yc4K:=Seq Yc4J(Seq zero_tail Yc4F).
Lemma Yc4L {F}(s t:state 64 F)buf out n size ret:code s=Yh ->Ya s(strlit "buf")buf ->Ya s(strlit "size")(n2w size) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "out")out ->1<=size<=2^58 ->n<=size ->w2n buf+size*32<dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yc4K,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n buf \/w2n buf+size*32<=w2n a) ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B Sz Nw O Cap Small Fit Room E;destruct(YaD Yc4J _ _ _ _ eq_refl E)as(u&Copy&Rest).
destruct(YaD zero_tail _ _ _ _ eq_refl Rest)as(z&Clear&Tail).
assert(Width:size*32+32<dimword 64)by(change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia).
pose proof(QeA.copy_call_range s u(loc "buf")(loc "p")(Yc4H(loc "n"))buf(n*32)C B(Yc4I s(loc "n")n Nw)ltac:(lia)ltac:(lia)Copy)as W.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)as Cu.
destruct(YbE _ _ _ _ _ Copy Logic.I)as(vs&pc&ls&sh&rv&mid&Args&L&Run&_&Eq).
assert(Lu:locals u=locals s)by(rewrite Eq;reflexivity).
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite Lu;exact B).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold Ya;rewrite Lu;exact Nw).
assert(Su:Ya u(strlit "size")(n2w size))by(unfold Ya;rewrite Lu;exact Sz).
assert(A:eval u(Op Add[loc "buf";Yc4H(loc "n")])=Some(ValWord(buf+n2w(n*32))%w)).
{ change(eval u(indexed_address(strlit "buf")(strlit "n")32)=Some(ValWord(buf+n2w(n*32))%w));rewrite(YuA u _ _ _ _ 32 Bu Nu);unfold Ygr;rewrite word_mul_n2w;reflexivity. }
assert(Z:eval u(Yc4H(Op Sub[loc "size";loc "n"]))=Some(ValWord(n2w((size-n)*32)))).
{ apply Yc4I;cbn[eval loc extra.OPT_MMAP];rewrite Su,Nu,n2w_sub by lia;reflexivity. }
assert(Off:w2n(buf+n2w(n*32))%w=w2n buf+n*32)by(apply Yq;lia).
destruct(YPC u z _ _(buf+n2w(n*32))%w((size-n)*32)Cu A Z ltac:(lia)ltac:(rewrite Off;lia)Clear)as(Lz&_&V).
assert(Bz:Ya z(strlit "buf")buf)by(unfold Ya;rewrite Lz,Lu;exact B).
assert(Oz:Ya z(strlit "out")out)by(unfold Ya;rewrite Lz,Lu;exact O).
assert(SzZ:Ya z(strlit "size")(n2w size))by(unfold Ya;rewrite Lz,Lu;exact Sz).
pose proof(Yc4G z t buf out size ret(eq_trans(evaluate_code_invariant _ _ _ _ Clear)Cu)Bz SzZ Oz Cap ltac:(lia)Room Tail)as Done.
intros a S D;rewrite(Done a S D),(V a)by(rewrite Off;lia);apply W;lia.
Qed.
End QaHs.
Module QaHt.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Definition Yc4M:exp 64:=panLang.Shift ast.Lsl(panLang.Const(n2w 1))(loc "d").
Definition Yc4N:=Cmp Lower Yc4M(loc "n").
Definition tree_step:prog 64:=Assign Local(strlit "d")(increment(strlit "d")(n2w 1)).
Definition Yc4O:=While Yc4N tree_step.
Lemma Yc4P {F}(s:state 64 F)i:Ya s(strlit "d")(n2w i) ->i<64 ->eval s Yc4M=Some(ValWord(n2w(2^i))).
Proof.
intros D Fit;cbn[Yc4M loc eval];rewrite D.
change(option.OPTION_MAP ValWord(wordLang.word_sh ast.Lsl(n2w 1:word 64)(w2n(n2w i:word 64)))=Some(ValWord(n2w(2^i)))).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
unfold wordLang.word_sh;assert(B:(dimindex 64<=?i)=false)by(apply N.leb_gt;exact Fit).
rewrite B,Bool.andb_false_r;unfold word_lsl;assert(S:(dimindex 64-1<? i)=false)by(apply N.ltb_ge;change(i<=63);lia);rewrite S;change(Some(ValWord(n2w(1*2^i):word 64))=Some(ValWord(n2w(2^i))));rewrite N.mul_1_l;reflexivity.
Qed.
Lemma Yc4Q {F}(s:state 64 F)n i:n<=2^58 ->i<=58 ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "d")(n2w i) ->eval s Yc4N=Some(ValWord(if 2^i<? n then n2w 1 else n2w 0)).
Proof.
intros Bound I Nw D;cbn[Yc4N eval loc];rewrite(Yc4P s i D ltac:(lia)),Nw.
cbn[ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w.
assert(P:2^i<=2^58)by(apply N.pow_le_mono_r;lia).
rewrite !N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in*;lia);reflexivity.
Qed.
Lemma Yc4R {F}(s t:state 64 F)n i:n<=2^58 ->i<=58 ->(i=0 \/2^(i-1)<n) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "d")(n2w i) ->evaluate(Yc4O,s)=(None,t) ->exists d,Ya t(strlit "d")(n2w d) /\d<=58/\n<=2^d/\(d=0 \/2^(d-1)<n).
Proof.
intros Bound;remember(clock s)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i ->I Min Nw D E;rewrite evaluate_eqn in E;cbn[Yc4O evaluate_body]in E;rewrite(Yc4Q s n i Bound I Nw D)in E.
destruct(N.ltb_spec(2^i)n)as[Less|Done].
2:{ change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E;injection E as<-;exists i;auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E;destruct(clock s=?0)eqn:T;[discriminate E|apply N.eqb_neq in T];rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn tree_step)in E;cbn[tree_step evaluate_body]in E;rewrite(Ybe(dec_clock s)_ _(n2w 1)D),word_add_n2w in E.
destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
change(evaluate(Yc4O,set_kvar Local(strlit "d")(ValWord(n2w(i+1)))(dec_clock s))=(None,t))in E.
lazymatch type of E with evaluate(_,?x)=_=>set(u:=x)in*end.
apply(IH(clock u)ltac:(change(clock s-1<clock s);lia)u t(i+1)eq_refl);[destruct(N.eq_dec i 58);subst;lia|right;replace(i+1-1)with i by lia;exact Less| | |exact E].
- unfold u,Ya;cbn[set_kvar set_var set_locals set_clock dec_clock locals];rewrite FLOOKUP_UPDATE;exact Nw.
- unfold u,Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yc4S {F}(s t:state 64 F)n ret:n<=2^58 ->Ya s(strlit "n")(n2w n) ->evaluate(Yi guestFn_ceil_log2,s)=(Some(panSem.Return ret),t) ->exists d,ret=ValWord(n2w d) /\d<=58/\n<=2^d/\(d=0 \/2^(d-1)<n).
Proof.
intros Fit Nw E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&fin& [= <-] &Body& ->).
destruct(Ydv Yc4O _ _ _ _(fun a b v X=>YfT Yc4O eq_refl a b _ X)Body)as(u&Loop&R).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Db:Ya b(strlit "d")(n2w 0))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yc4R b u n 0 Fit ltac:(lia) (or_introl eq_refl)Nb Db Loop)as(d&Du&Top&Size&Min).
rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R;rewrite Du in R;destruct(_<=?_)in R;[injection R as<- _|discriminate R].
exists d;auto.
Qed.
End QaHt.
Module QaHu.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Import QaHj QaHk QaHl QaFJ Qa6E Qk8 QaHo QaHs QaHt QaHr.
Definition Yc4T:exp 64:=panLang.Shift ast.Lsl(panLang.Const(n2w 1))(loc "dn").
Definition Yc4U:=DecCall(strlit "buf")One(strlit "alloc")[Yc4H(loc "size")]Yc4K.
Definition Yc4V:=Dec(strlit "size")One Yc4T Yc4U.
Definition Yc4W {F}(s t:state 64 F)(hp out:word 64):=forall a,w2n a+8<=w2n hp ->
(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Lemma Yc4X {F}(s t:state 64 F)hp out n d ret:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "dn")(n2w d) ->n<=2^d ->d<=58 ->w2n out+32<=dimword 64 ->evaluate(Yc4V,s)=(Some(panSem.Return ret),t) ->Yc4W s t hp out.
Proof.
intros C H Fit O Nw D Nfit Top Room E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin&Size&Body& ->).
assert(Pow:eval s Yc4T=Some(ValWord(n2w(2^d)))).
{ cbn[Yc4T eval loc];rewrite D.
change(option.OPTION_MAP ValWord(wordLang.word_sh ast.Lsl(n2w 1:word 64)(w2n(n2w d:word 64)))=Some(ValWord(n2w(2^d)))).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
unfold wordLang.word_sh;assert(B:(dimindex 64<=?d)=false)by(apply N.leb_gt;change(d<64);lia).
rewrite B,Bool.andb_false_r,WORD_MUL_LSL,word_mul_n2w,N.mul_1_r;reflexivity. }
rewrite Pow in Size;injection Size as<-;set(size:=2^d)in*.
assert(Cap:1<=size<=2^58)by(unfold size;split;[pose proof(N.pow_nonzero 2 d ltac:(discriminate));lia|apply N.pow_le_mono_r;lia]).
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Sz:Ya b(strlit "size")(n2w size))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybb _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&z&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Yc4I b(loc "size")size Sz)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(C:code b=Yh),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w(size*32))val C eq_refl Call)as(base&Ptr&Space&Limit& -> &Mem&_)end.
change(Yo s base)in Ptr;unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by(change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia).
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x)in*end.
assert(Bu:Ya u(strlit "buf")hp)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Su:Ya u(strlit "size")(n2w size))by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ou:Ya u(strlit "out")out)by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nw).
pose proof(w2n_lt(Yab hp(n2w(size*32))))as Dim.
pose proof(Yc4L u last hp out n size ret(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Bu Su Nu Ou Cap Nfit ltac:(lia)Room Tail)as Kept.
intros a P Q;change(memory last a=memory s a);rewrite(Kept a(or_introl P)Q);exact(f_equal(fun m=>m a)Mem).
Qed.
End QaHu.
Module QaHv.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Import QaHj QaHk QaHl QaFJ Qa6E Qk8 QaHo QaHs QaHt QaHr QaHu.
Lemma Yc4Y {F}(s t:state 64 F)k f args tail ret(post:panSem.v 64->Prop):code s=Yh ->arithmetic_reader 2 f=true ->
(forall vs pc ls sh result z,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code Yh f vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) ->post result) ->evaluate(DecCall k One f args tail,s)=(Some(panSem.Return ret),t) ->exists val(b fin:state 64 F),post val/\code b=Yh/\locals b=locals s|+(k,val) /\
Yy b=Yy s/\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros C Read CallSpec E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&L&Call&Tail& ->).
rewrite C in L;pose proof(CallSpec vs pc ls sh val z Args L Call)as P.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YbV 2 f Read vs pc ls sh L en z _ C Call)as Data end.
lazymatch type of Tail with evaluate(_,?b)=_=>exists val,b,fin end.
split;[exact P|];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)|];split;[reflexivity|];split;[exact Data|];split;[exact Tail|reflexivity].
Qed.
Definition Yc4Z:=Cmp Equal(loc "n")(panLang.Const(n2w 0)).
Definition Yc4a:=discard "memcpy"[loc "out";Op Add[Var Global(strlit "zero_hashes");Yc4H(loc "target")];panLang.Const(n2w 32)].
Definition Yc4b:=Seq Yc4a(panLang.Return(panLang.Const(n2w 0))).
Definition Yc4c:=DecCall(strlit "mark")One(strlit "heap_mark")[]Yc4V.
Definition Yc4d:=Seq(If Yc4Z Yc4b panLang.Skip)Yc4c.
Lemma Yc4e {F}(s t:state 64 F)hp out n d ret:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "dn")(n2w d) ->n<=2^d ->d<=58 ->w2n out+32<=dimword 64 ->evaluate(Yc4d,s)=(Some(panSem.Return ret),t) ->Yc4W s t hp out.
Proof.
intros C H Fit O Nw D Nfit Top Room E;destruct(Y38 _ Yc4b _ s t ret eq_refl E)as[Copy|Mark].
- destruct(YaD Yc4a _ _ _ _ eq_refl Copy)as(u&W&R).
rewrite(Ypj _ _ _ R);intros a _ Outside;refine(QeA.copy_call_range s u(loc "out")_(panLang.Const(n2w 32))out 32 C O eq_refl ltac:(vm_compute;reflexivity)Room W a Outside).
- destruct(Yc4Y s t(strlit "mark")(strlit "heap_mark")[]Yc4V ret(fun _=>True)C
ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I)Mark)as(v&b&fin&_&Cb&L&Data&Tail&End).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:Ya b(strlit "out")out)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:Ya b(strlit "dn")(n2w d))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact D).
pose proof(Yc4X b fin hp out n d ret Cb Hb Fit Ob Nb Db Nfit Top Room Tail)as W.
intros a Gap Outside;rewrite End,(W a Gap Outside),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
End QaHv.
Module QaHw.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Import QaHj QaHk QaHl QaFJ Qa6E Qk8 QaHo QaHs QaHt QaHr QaHu QaHv.
Definition Yc4f:=DecCall(strlit "target")One(strlit "max")[loc "dl";loc "dn"]Yc4d.
Definition Yc4g:=DecCall(strlit "dn")One(strlit "ceil_log2")[loc "n"]Yc4f.
Definition Yc4h n(v:panSem.v 64):=exists d,v=ValWord(n2w d) /\d<=58/\n<=2^d.
Lemma depth_call {F}(s:state 64 F)n vs pc ls sh ret z:code s=Yh ->Ya s(strlit "n")(n2w n) ->n<=2^58 ->extra.OPT_MMAP(eval s)[loc "n"]=Some vs ->lookup_code Yh(strlit "ceil_log2")vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) ->Yc4h n ret.
Proof.
intros C Nw Cap Args L Run;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Nw in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "ceil_log2")=Some([(strlit "n",One)],(Yi guestFn_ceil_log2,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Yc4S en z n ret Cap eq_refl Run)as(d&Val&Size&Low&_)end.
exists d;auto.
Qed.
Lemma Yc4i {F}(s t:state 64 F)hp out n d ret:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "dn")(n2w d) ->n<=2^d ->d<=58 ->w2n out+32<=dimword 64 ->evaluate(Yc4f,s)=(Some(panSem.Return ret),t) ->Yc4W s t hp out.
Proof.
intros C H Fit O Nw D Low Top Room E.
destruct(Yc4Y s t(strlit "target")(strlit "max")[loc "dl";loc "dn"]Yc4d ret(fun _=>True)C
ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I)E)as(v&b&fin&_&Cb&L&Data&Tail&End).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:Ya b(strlit "out")out)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:Ya b(strlit "dn")(n2w d))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact D).
pose proof(Yc4e b fin hp out n d ret Cb Hb Fit Ob Nb Db Low Top Room Tail)as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
Lemma Yc4j {F}(s t:state 64 F)hp out n ret:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^58 ->w2n out+32<=dimword 64 ->evaluate(Yc4g,s)=(Some(panSem.Return ret),t) ->Yc4W s t hp out.
Proof.
intros C H Fit O Nw Bound Room E.
destruct(Yc4Y s t(strlit "dn")(strlit "ceil_log2")[loc "n"]Yc4f ret(Yc4h n)C
ltac:(vm_compute;reflexivity) (fun vs pc ls sh v z=>depth_call s n vs pc ls sh v z C Nw Bound)E)as(v&b&fin& (d& -> &Top&Low) &Cb&L&Data&Tail&End).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:Ya b(strlit "out")out)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:Ya b(strlit "dn")(n2w d))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(Yc4i b fin hp out n d ret Cb Hb Fit Ob Nb Db Low Top Room Tail)as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
Theorem Yc4k {F}(s t:state 64 F)hp out n ret:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^58 ->w2n out+32<=dimword 64 ->evaluate(Yi guestFn_merkleize,s)=(Some(panSem.Return ret),t) ->Yc4W s t hp out.
Proof.
intros C H Fit O Nw Bound Room E.
destruct(Yc4Y s t(strlit "dl")(strlit "ceil_log2")[loc "limit"]Yc4g ret(fun _=>True)C
ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I)E)as(v&b&fin&_&Cb&L&Data&Tail&End).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:Ya b(strlit "out")out)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
pose proof(Yc4j b fin hp out n ret Cb Hb Fit Ob Nb Bound Room Tail)as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
End QaHw.
Module QaHx.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL.
Example post_decoder_floor_checks:excludes_site Yl1 Ymb YnP=true/\
YjY[]YnP=true/\Yhm YnP=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma post_decoder_reservation {F}(c u:state 64 F)p low:code c=Yh ->YaJ low(globals c) ->reached YnP c p u ->transaction_array_mark p=true ->YaJ low(globals u).
Proof.
intros C Floor Path Mark;destruct post_decoder_floor_checks as(NoInit&Marks&Pure).
refine(Ynf YnP c low C _ transaction_array_mark array_writers_exclusion Marks Pure Floor p u Path Mark).
intros q y args Visit Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)YnP c q y C NoInit Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
Theorem array_decoded_storage input ctxt s0 k p u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yo u array ->exists d c base,reached QG.entry_call(set_clock k s0)Ygs d/\evaluate(Ygs,d)=(None,c) /\
reached YnP c p u/\ Yo d base/\ let si:=Yab base(n2w(LENGTH input)+n2w 8)%w in
Ya c(strlit "si")si/\memory c si=panSem.Word(Yab si(n2w 96)) /\
memory c(Yab si(n2w 96))=panSem.Word(base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n array/\
w2n si+96<=w2n array/\w2n(Yab si(n2w 96))+136<=w2n array.
Proof.
intros D Path Mark Arr;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YR _ _ _ D)]).
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&en&Edge&Tail)];[discriminate Mark|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(main_crosses_decoder HostMemory _ start _ u p M Site Tail Mark)as(d&c&At&Run&Suffix).
destruct(Yc36 input ctxt s0 k d c D At Run)as(base&Ptr&Local&Obj&Raw&Gap).
destruct(Yc3K input ctxt s0 k d c D At Run)as(other&Ptr2&Floor).
unfold Yo in Ptr2,Ptr;rewrite Ptr in Ptr2;injection Ptr2 as<-.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1(path_mapped _ _ _ _ M At)))as C.
destruct(post_decoder_reservation c u p _ C Floor Suffix Mark)as(hp&H&Bound&_).
unfold Yo in Arr;rewrite Arr in H;injection H as<-.
unfold Yc3G in Bound;apply N.max_lub_iff in Bound as(B1&B2);unfold Yc3C in B2.
exists d,c,base;repeat split;assumption||lia.
Qed.
End QaHx.
Module QaHy.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE Qfl Qco Qld Qll QbL QaHi QaHh QaH9 Qa1B QaHn QaHw QaHu QfR QcG Qdm QaHx.
Definition Yc4l:=invokes_name(strlit "merkleize").
Example merkle_outside_heap_writers:forallb(YaG Yc4l QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yc4m {F}(s t:state 64 F)data count limit dest hp out n:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->n<=2^58 ->w2n out+32<=dimword 64 ->evaluate(discard "merkleize"[data;count;limit;dest],s)=(None,t) ->Yc4W s t hp out.
Proof.
intros C H Fit O Nw Bound Room E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s data),(eval s limit);try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "merkleize")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit",One);(strlit "out",One)],(Yi guestFn_merkleize,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc4k en z hp out n rv C H Fit _ _ Bound Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
End QaHy.
Module QaHz.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1k.
Lemma transaction_runs_payload_hash {F}(c u:state 64 F)p si low:mapped c ->Ya c(strlit "si")si ->YaJ low(globals c) ->reached YnP c p u ->transaction_array_mark p=true ->exists h t root,Ya h(strlit "si")si/\Ya h(strlit "root")root/\memory h=memory c/\
low<=w2n root/\Yo h(Yab root(n2w 32)) /\w2n root+32<=w2n(Yab root(n2w 32)) /\
w2n(Yab root(n2w 32))<=w2n Yz/\reached YnP c payload_hash_call h/\
evaluate(payload_hash_call,h)=(None,t) /\reached Ya1k t p u.
Proof.
intros M Si(root&Ptr&Low&Fit)Path Mark;pose proof(proj1 M)as C.
destruct(Ya2 _ _ _ _ Path)as[(<- &_)|(q&en&Edge&Tail)];[discriminate Mark|].
unfold YnP in Edge;inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yer _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as X end.
lazymatch type of Tail with reached ?body ?st _ _=>pose proof(YaU _ _ array_excluded_callers body st p u C X Tail);congruence end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&Tick)end.
injection Args as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as B S T;rewrite<- B,<- S in*|discriminate L].
lazymatch goal with Run:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>destruct(YdU st z(n2w 32)v C eq_refl Run)as(r&Hp&Room&Ceiling& -> &Mem&G)end.
change(FLOOKUP(globals c)(strlit "heap_ptr")=Some(ValWord r))in Hp;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Fit);change(w2n root+32<=w2n(Yab root(n2w 32)))in Room.
lazymatch type of Tail with reached _ ?st _ _=>set(h:=st)in*end.
assert(Here:reached YnP c hash_then_verify h)by(eapply reached_child;[apply reached_root|exact Edge]).
change(reached hash_then_verify h p u)in Tail.
assert(Ch:code h=Yh)by exact(YP _ _ C _ _ Here).
destruct(Ya2 _ _ _ _ Tail)as[(<- &_)|(q&v&Step&More)];[discriminate Mark|].
unfold hash_then_verify in Step;inversion Step;subst.
+lazymatch type of More with reached ?body ?st _ _=>pose proof(YaU _ _ array_excluded_callers payload_hash_call st p u Ch eq_refl More);congruence end.
+exists h,v,root;split;[unfold h,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|].
split;[apply YaS|];split;[exact Mem|];split;[exact Low|];split.
*unfold h,Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
*split;[exact Room|];split;[exact Ceiling|];split;[eapply reached_child;[exact Here|apply seq_left_run]|];split;eassumption.
Qed.
End QaHz.
Module QaI0.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Import QaHj QaHk QaHl QaFJ Qa6E Qa0 Qa06 QaHo Qk8.
Definition Yc4n {F}(s:state 64 F)base n k x:=fields s base(n2w k)(n2w(4^k)) /\Ya s off(n2w x) /\Ya s(strlit "n")(n2w n) /\
4^k=3*x+1/\ k<=17/\ x<=4*n+1.
Lemma Yc4o n k x:n<=2^32 ->4^k=3*x+1 ->x<n ->k<17.
Proof.
intros Cap Eq X;destruct(N.lt_ge_cases k 17)as[L|H];[exact L|].
assert(P:4^17<=4^k)by(apply N.pow_le_mono_r;lia).
change(4^17)with 17179869184 in P;change(2^32)with 4294967296 in Cap;lia.
Qed.
Lemma Yc4p {F}(s t:state 64 F)base n k x:n<=2^32 ->x<n ->Yc4n s base n k x ->evaluate(bump,s)=(None,t) ->Yc4n t base n(k+1)(x+4^k).
Proof.
intros Cap Inside(Fields&Off&Nw&Rel&Top&Bound)E;pose proof(Ya3r s t _ _ _ Fields E)as New.
assert(K:k<17)by(exact(Yc4o n k x Cap Rel Inside)).
destruct Fields as(B&Key&Size).
assert(Sh:word_lsl(n2w(4^k):word 64)2=n2w(4^(k+1))).
{ rewrite WORD_MUL_LSL,word_mul_n2w,N.pow_add_r;change(2^2)with 4;change(4^1)with 4;rewrite N.mul_comm;reflexivity. }
rewrite word_add_n2w,Sh in New.
change(evaluate(Seq(Assign Local off(Op Add[Var Local off;Var Local szname]))(Seq(Assign Local szname(panLang.Shift ast.Lsl(Var Local szname)(panLang.Const(n2w 2))))(Assign Local kname(increment kname(n2w 1)))),s)=(None,t))in E.
destruct(Ya3 _ _ _ _ E)as(a&First&Tail);destruct(Ya3q _ _ _ _ First)as(val&V&L).
change(eval s(Y4Q "off" "size")=Some val)in V;rewrite(Y2H s "off" "size" (n2w x)(n2w(4^k))Off Size),word_add_n2w in V;injection V as<-.
split;[exact New|];split.
- unfold Ya;lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(Ybi off p eq_refl _ _ _ Tail Logic.I)end;rewrite L,FLOOKUP_UPDATE;reflexivity.
- split;[unfold Ya;lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(Ybi(strlit "n")p eq_refl _ _ _ Tail Logic.I)end;rewrite L,FLOOKUP_UPDATE;exact Nw|].
rewrite N.pow_add_r;change(4^1)with 4;repeat split;lia.
Qed.
Lemma Yc4q {F}(s t:state 64 F)base n k x:
(forall key,key<>cnt ->FLOOKUP(locals t)key=FLOOKUP(locals s)key) ->Yc4n s base n k x ->Yc4n t base n k x.
Proof.
intros L(Fs&X&Nw&Rest);split;[exact(Ya3t _ _ _ _ _ L Fs)|];unfold Ya;rewrite !L by discriminate;auto.
Qed.
Lemma Yc4r {F}(s t:state 64 F)width rem:Ya s szname(n2w width) ->Ya s cnt(n2w rem) ->width<dimword 64 ->rem<dimword 64 ->evaluate(count_guard,s)=(None,t) ->exists take,Ya t cnt(n2w take) /\take<=rem.
Proof.
intros S C Fit Small E;change(evaluate(If(Cmp Lower(Var Local szname)(Var Local cnt))(Assign Local cnt(Var Local szname))panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite S,C in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n,!w2n_n2w,!N.mod_small in E by lia.
destruct(N.ltb_spec width rem)as[L|H].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(Ya3q _ _ _ _ E)as(v&V&Bind);change(Ya s szname(n2w width))in S.
change(FLOOKUP(locals s)szname=Some v)in V;unfold Ya in S;rewrite S in V;injection V as<-.
exists width;split;[unfold Ya;rewrite Bind,FLOOKUP_UPDATE;reflexivity|lia].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E;rewrite evaluate_eqn in E;injection E as<-;exists rem;split;[exact C|lia].
Qed.
End QaI0.
Module QaI1.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE Qfl Qco Qld Qll QbL QaHi QaHh QaH9 Qa1B QaHn QaHw QaHu QfR QcG Qdm QaHx QaHy QaHz QaI0 Qa06.
Lemma Yc4s {F}(s u:state 64 F)low:code s=Yh ->YaJ low(globals s) ->reached YLH s subtree u ->YaJ low(globals u).
Proof.
intros C Floor Path;refine(Ynf YLH s low C _ Yc4l merkle_outside_heap_writers eq_refl eq_refl Floor subtree u Path eq_refl).
intros q z args Site Here;pose proof(YaU _ _(proj1 permanent_sponge_checks)YLH s q z C eq_refl Site)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
Qed.
Lemma Yc4t {F}(origin s t:state 64 F)rootsbuf n k x a:mapped origin ->YaJ(w2n a+8)(globals origin) ->reached YLH origin YRU s ->n<=2^32 ->x<n ->Yc4n s rootsbuf n k x ->w2n a+8<=w2n rootsbuf ->w2n rootsbuf+768<=dimword 64 ->evaluate(YRU,s)=(None,t) ->Yc4n t rootsbuf n(k+1)(x+4^k) /\memory t a=memory s a.
Proof.
intros M Floor Site Cap Inside Pos Old Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct Pos as(Fs&X&Nw&Rel&Top&Bound);pose proof(Yc4o n k x Cap Rel Inside)as Active.
assert(NatFit:n<dimword 64/\x<dimword 64/\4^k<dimword 64)by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia).
rewrite build_shape in E,Site;destruct(YdV _ _ _ _ _ _ E)as(count&fin&Val&Run& ->).
assert(cntval:count=ValWord(n2w(n-x))).
{ change(eval s(Op Sub[loc "n";loc "off"])=Some count)in Val;cbn[eval loc extra.OPT_MMAP]in Val;unfold off in X;rewrite Nw,X in Val.
change(Some(ValWord((n2w n:word 64)-n2w x)%w)=Some count)in Val;rewrite<-n2w_sub in Val by lia;congruence. }
subst count;set(b:=set_var cnt(ValWord(n2w(n-x)))s)in*.
assert(At:reached YLH origin(Seq count_guard(Seq subtree bump))b)by(eapply reached_child;[exact Site|apply dec_run;[exact Val|reflexivity]]).
destruct(Ya3 _ _ _ _ Run)as(u&Guard&Pair);destruct(Ya3 _ _ _ _ Pair)as(v&Merkle&Bump).
assert(Bpos:Yc4n b rootsbuf n k x).
{ apply(Yc4q s);[intros key Ne;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Fs(conj X(conj Nw(conj Rel(conj Top Bound)))))]. }
assert(Kc:Ya b cnt(n2w(n-x)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya3s b u Guard)as(sz&_&Keep&_);pose proof(Yc4q b u _ _ _ _ Keep Bpos)as Upos.
destruct(Yc4r b u(4^k)(n-x) (proj2(proj2(proj1 Bpos)))Kc ltac:(lia)ltac:(lia)Guard)as(take&Take&Fits).
assert(Here:reached YLH origin subtree u)by(eapply reached_child;[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Guard)]|apply seq_left_run]).
destruct(Yc4s origin u _(proj1 M)Floor Here)as(hp&Heap&Low&High).
assert(Addr:eval u slot_expr=Some(ValWord(rootsbuf+n2w(k*32))%w)).
{ change(eval u(indexed_address roots kname 32)=Some(ValWord(rootsbuf+n2w(k*32))%w));rewrite(YuA u _ _ _ _ 32(proj1(proj1 Upos))(proj1(proj2(proj1 Upos))));unfold Ygr;rewrite word_mul_n2w;reflexivity. }
assert(Slot:w2n(rootsbuf+n2w(k*32))%w=w2n rootsbuf+k*32)by(apply Yq;lia).
pose proof(Yc4m u v Ya3p(Var Local cnt)(Var Local szname)slot_expr hp(rootsbuf+n2w(k*32))%w take(YP _ _(proj1 M)_ _ Here)Heap High Addr Take ltac:(change(2^58)with 288230376151711744;change(2^32)with 4294967296 in Cap;lia)ltac:(rewrite Slot;lia)Merkle)as MerkleFrame.
pose proof(proj1(YxZ _ _ _ _ Merkle))as Lu.
assert(Vpos:Yc4n v rootsbuf n k x)by(apply(Yc4q u);[intros;rewrite Lu;reflexivity|exact Upos]).
pose proof(Yc4p v fin rootsbuf n k x Cap Inside Vpos Bump)as Final.
split.
- eapply(Yc4q fin);[intros key Ne;apply Yb0c;congruence|exact Final].
- change(memory fin a=memory s a).
pose proof(Ydq _(YbV 2)bump eq_refl v fin _(eq_trans(evaluate_code_invariant _ _ _ _ Merkle)(YP _ _(proj1 M)_ _ Here))Bump)as Db.
pose proof(Ydq _(YbV 2)count_guard eq_refl b u _(proj1 Ms)Guard)as Dg.
assert(Below:w2n a+8<=w2n(rootsbuf+n2w(k*32))%w)by(rewrite Slot;lia).
rewrite(f_equal fst Db:memory fin=memory v),(MerkleFrame a Low(or_introl Below)),(f_equal fst Dg:memory u=memory b);reflexivity.
Qed.
End QaI1.
Module QaI2.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE Qfl Qco Qld Qll QbL QaHi QaHh QaH9 Qa1B QaHn QaHw QaHu QfR QcG Qdm QaHx QaHy QaHz QaI0 Qa06 QaI1.
Theorem Yc4u {F}(s t:state 64 F)rootsbuf n a:mapped s ->YaJ(w2n a+8)(globals s) ->n<=2^32 ->Yc4n s rootsbuf n 0 0 ->w2n a+8<=w2n rootsbuf ->w2n rootsbuf+768<=dimword 64 ->evaluate(YLH,s)=(None,t) ->memory t a=memory s a/\exists k x,Yc4n t rootsbuf n k x.
Proof.
intros M Floor Bound Init Old Room Run.
assert(A:forall fuel st k x,clock st=fuel ->reached YLH s YLH st ->Yc4n st rootsbuf n k x ->evaluate(YLH,st)=(None,t) ->memory t a=memory st a/\exists k2 x2,Yc4n t rootsbuf n k2 x2).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st k x<- Site Inv E.
change(evaluate(While outer_guard YRU,st)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st outer_guard)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:On.
2:{ injection E as<-;split;[reflexivity|exists k,x;exact Inv]. }
assert(Nz:w<>n2w 0)by(intro Eq;subst;discriminate On).
destruct(clock st=?0)eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
destruct(evaluate(YRU,dec_clock st))as[[r|]z]eqn:Step in E.
- pose proof(YfT YRU eq_refl _ _ _ Step)as Dec;destruct r;try discriminate;contradiction.
- destruct(lower_true st off(loc "n")w G Nz)as(i&hi&X&Nw&Less).
destruct Inv as(Fs&Ix&Nn&Equation&K&B).
unfold Ya in X,Ix;rewrite Ix in X;injection X as<-.
change(FLOOKUP(locals st)(strlit "n")=Some(ValWord hi))in Nw;unfold Ya in Nn;rewrite Nn in Nw;injection Nw as<-.
rewrite !w2n_n2w,!N.mod_small in Less by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia).
assert(BodyAt:reached YLH s YRU(dec_clock st))by(eapply reached_child;[exact Site|apply(while_body_run outer_guard YRU st w G Nz Time)]).
assert(Pos:Yc4n(dec_clock st)rootsbuf n k x)by(exact(conj Fs(conj Ix(conj Nn(conj Equation(conj K B)))))).
destruct(Yc4t s(dec_clock st)z rootsbuf n k x a M Floor BodyAt Bound Less Pos Old Room Step)as(Next&Cell).
assert(Back:reached YLH s YLH z)by(eapply reached_child;[exact Site|apply(while_next_run outer_guard YRU st w None z G Nz Time Step(or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock st-1)in Spent.
destruct(IH(clock z)ltac:(lia)z(k+1)(x+4^k)eq_refl Back Next E)as(End&Final);split;[exact(eq_trans End Cell)|exact Final]. }
exact(A(clock s)s 0 0 eq_refl(reached_root _ _)Init Run).
Qed.
End QaI2.
Module QaI3.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE Qfl Qco Qld Qll QbL QaHi QaHh QaH9 Qa1B QaHn QaHw QaHu QfR QcG Qdm QaHx QaHy QaHz.
Definition Yc4v:=discard "merkleize"[loc "ch";panLang.Const(n2w 4);panLang.Const(n2w 4);loc "out"].
Definition Yc4w:=discard "heap_release"[loc "mark"].
Definition Yc4x:=Seq Yc4v(Seq Yc4w(panLang.Return(panLang.Const(n2w 0)))).
Lemma Yc4y {F}(s t:state 64 F):code s=Yh ->evaluate(Yc4w,s)=(None,t) ->memory t=memory s.
Proof.
intros C E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
assert(Fn:FLOOKUP Yh(strlit "heap_release")=Some([(strlit "m",One)],(Yi guestFn_heap_release,One)))by(vm_compute;reflexivity).
rewrite C in L;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn L)as ->.
destruct(YaD(Assign Global(strlit "heap_ptr")(loc "m"))_ _ _ _ eq_refl Run)as(u&Store&Ret).
rewrite(Ypj _ _ _ Ret);rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;destruct(eval _ _)in Store;[destruct(is_valid_value _ _ _ _)in Store|];try discriminate Store;injection Store as<-;reflexivity.
Qed.
End QaI3.
Module QaI4.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Import QaHj QaHk QaFJ Qa6E Qk8.
Import QaHs QaHt QaHr QaHu Qyo Qa06 QaHl QaHo QaI3.
Definition Yc4z:=discard "sha256_pair"[slot_expr;loc "acc";loc "acc"].
Definition Yc50:=YFt(loc "acc")(panLang.Const(n2w 32)).
Definition Yc51:=discard "memcpy"[loc "out";loc "acc";panLang.Const(n2w 32)].
Lemma Yc52 {F}(s t:state 64 F)acc:code s=Yh ->Ya s(strlit "acc")acc ->w2n acc+32<=dimword 64 ->evaluate(Ya4B,s)=(None,t) ->YdH s t(w2n acc)32.
Proof.
intros Code Ac Room E a Sep;set(P:=fun x:state 64 F=>code x=Yh/\Ya x(strlit "acc")acc/\memory x a=memory s a).
assert(R:P t).
{ refine(Yc3i P Ya4D(Seq(Yw3 kname)Yc4z)eq_refl _ s t(conj Code(conj Ac eq_refl))E).
intros x u w(C&A&M)_ _ Run;destruct(Ya3 _ _ _ _ Run)as(z&Dec&Hash).
assert(Az:Ya z(strlit "acc")acc)by(unfold Ya;rewrite(Ybi(strlit "acc")(Yw3 kname)eq_refl _ _ _ Dec Logic.I);exact A).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Dec)C)as Cz.
pose proof(Yc3X z u slot_expr(loc "acc")(loc "acc")acc Cz Az Room Hash)as W.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cz)|].
split;[unfold Ya;rewrite(proj1(YxZ _ _ _ _ Hash));exact Az|].
rewrite(W a Sep);pose proof(Ydq _(YbV 2)(Yw3 kname)eq_refl(dec_clock x)z None C Dec)as Data;exact(eq_trans(f_equal(fun m=>m a)(f_equal fst Data))M). }
exact(proj2(proj2 R)).
Qed.
Theorem Yc53 {F}(s t:state 64 F)acc out ret:code s=Yh ->Ya s(strlit "acc")acc ->Ya s(strlit "out")out ->w2n acc+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Ya49,s)=(Some(panSem.Return ret),t) ->forall a,
(w2n a+8<=w2n acc \/w2n acc+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C A O Fit Room E.
destruct(YaD Yc50 _ _ _ _ eq_refl E)as(u&Clear&R1).
destruct(Ydv Ya4B _ _ _ _(fun x z v X=>YfT Ya4B eq_refl x z _ X)R1)as(v&Fold&R2).
destruct(YaD Yc51 _ _ _ _ eq_refl R2)as(z&Copy&R3).
destruct(YaD Yc4w _ _ _ _ eq_refl R3)as(end_&Rel&R).
destruct(YPC s u(loc "acc")(panLang.Const(n2w 32))acc 32 C A eq_refl ltac:(vm_compute;reflexivity)Fit Clear)as(L&_&W1).
assert(Au:Ya u(strlit "acc")acc)by(unfold Ya;rewrite L;exact A).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Fold)Cu)as Cv.
pose proof(Yc52 u v acc Cu Au Fit Fold)as W2.
assert(Ov:Ya v(strlit "out")out)by(unfold Ya;rewrite(Ybi(strlit "out")Ya4B eq_refl _ _ _ Fold Logic.I),L;exact O).
pose proof(QeA.copy_call_range v z(loc "out")(loc "acc")(panLang.Const(n2w 32))out 32 Cv Ov eq_refl ltac:(vm_compute;reflexivity)Room Copy)as W3.
intros a S D;rewrite(Ypj _ _ _ R);change(memory end_ a=memory s a);rewrite(Yc4y z end_(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cv)Rel),(W3 a D),(W2 a S);exact(W1 a S).
Qed.
End QaI4.
Module QaI5.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Import QaHj QaHk QaHl QaFJ Qa6E Qk8 QaHo QaHs QaHt QaHr QaHu.
Lemma Yc54 {F}(s t:state 64 F)key e tail n hp ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\
Yo b(Yab hp(n2w n)) /\w2n hp+n<=w2n(Yab hp(n2w n)) /\w2n(Yab hp(n2w n))<=w2n Yz/\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small V E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yew in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w n)val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yo s p)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(YQ _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yo;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body eq_refl))).
Qed.
Lemma Yc55 {F}(s t:state 64 F)tail hp ret:mapped s ->Yo s hp ->evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),mapped b/\locals b=locals s|+(strlit "mark",ValWord hp) /\Yy b=Yy s/\
evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H E;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
injection Args as<-;assert(Fn:FLOOKUP Yh(strlit "heap_mark")=Some([],(Yi guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YQ _ _ _ _ Call M)as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z))in Call.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Call;unfold Yo in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as<- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|reflexivity].
Qed.
End QaI5.
Module QaI6.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE Qfl Qco Qld Qll QbL QaHi QaHh QaH9 Qa1B QaHn QaHw QfR QcG Qdm QaHx QaHy QaHz QaI0 Qa06 QaI2 QaI4 QaI5 QaHu.
Definition Yc56:=Dec kname One(panLang.Const(n2w 0))(Dec off One(panLang.Const(n2w 0))
(Dec szname One(panLang.Const(n2w 1))(Seq YLH Ya49))).
Lemma Yc57 {F}(s t:state 64 F)rootsbuf acc out hp n ret:mapped s ->Ya s roots rootsbuf ->Ya s(strlit "acc")acc ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->Yo s hp ->w2n hp<=w2n Yz ->n<=2^32 ->w2n rootsbuf+768<=w2n acc ->w2n acc+32<=w2n hp ->w2n out+32<=dimword 64 ->evaluate(Yc56,s)=(Some(panSem.Return ret),t) ->Yc4W s t rootsbuf out.
Proof.
intros M B A O Nw Heap Limit Cap Roots Acc Room E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v1&f1& [= <-] &R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(v2&f2& [= <-] &R2& ->).
destruct(returned_decl _ _ _ _ _ _ _ R2)as(v3&f3& [= <-] &R3& ->).
destruct(Ydv YLH _ _ _ _(fun x z v X=>YfT YLH eq_refl x z _ X)R3)as(u&Loop&Finish).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Init:Yc4n b rootsbuf n 0 0).
{ unfold Yc4n,fields;repeat split;try lia;unfold b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact B||exact Nw||reflexivity. }
assert(Au:Ya u(strlit "acc")acc)by(unfold Ya;rewrite(Ybi(strlit "acc")YLH eq_refl _ _ _ Loop Logic.I);unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact A).
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite(Ybi(strlit "out")YLH eq_refl _ _ _ Loop Logic.I);unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O).
pose proof(w2n_lt hp)as Dim.
pose proof(Yc53 u f3 acc out ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)(proj1 M))Au Ou ltac:(lia)Room Finish)as Done.
intros a Old Outside.
assert(Floor:YaJ(w2n a+8)(globals b))by(exists hp;split;[exact Heap|lia]).
destruct(Yc4u b u rootsbuf n a M Floor Cap Init Old ltac:(lia)Loop)as(Keep&_).
assert(Below:w2n a+8<=w2n acc)by lia;change(memory f3 a=memory s a);rewrite(Done a(or_introl Below)Outside);exact Keep.
Qed.
Definition Yc58:=DecCall(strlit "acc")One(strlit "alloc")[panLang.Const(n2w 32)]Yc56.
Definition Yc59:exp 64:=Panop Mul[panLang.Const(n2w 24);panLang.Const(n2w 32)].
Definition Yc5A:=DecCall roots One(strlit "alloc")[Yc59]Yc58.
Theorem Yc5B {F}(s t:state 64 F)hp out n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(Yi guestFn_merkleize_progressive,s)=(Some(panSem.Return ret),t) ->Yc4W s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(Yc55 s t Yc5A hp ret M H E)as(b&fin&Mb&Lb&Db&B&End).
assert(Hb:Yo b hp)by(unfold Yo;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(Yc54 b fin roots Yc59 Yc58 768 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity)eq_refl B)as(c&f&Mc&Lc&MemC&Hc&Size&Lim&Body&EndC).
set(acc:=Yab hp(n2w 768))in*.
destruct(Yc54 c f(strlit "acc")(panLang.Const(n2w 32))Yc56 32 acc ret Mc Hc Lim ltac:(vm_compute;reflexivity)eq_refl Body)as(d&last&Md&Ld&MemD&Hd&AcRoom&Hi&Tail&EndD).
assert(Rd:Ya d roots hp)by(unfold Ya;rewrite Ld,Lc,!FLOOKUP_UPDATE;reflexivity).
assert(Ad:Ya d(strlit "acc")acc)by(unfold Ya;rewrite Ld,FLOOKUP_UPDATE;reflexivity).
assert(Od:Ya d(strlit "out")out)by(unfold Ya;rewrite Ld,Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Nd:Ya d(strlit "n")(n2w n))by(unfold Ya;rewrite Ld,Lc,Lb,!FLOOKUP_UPDATE;exact Nw).
pose proof(Yc57 d last hp acc out(Yab acc(n2w 32))n ret Md Rd Ad Od Nd Hd Hi Cap Size AcRoom Room Tail)as W.
intros a Old Outside;rewrite End,EndC,EndD,(W a Old Outside),MemD,MemC,(f_equal fst Db:memory b=memory s);reflexivity.
Qed.
End QaI6.
Module QaI7.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE Qfl Qco Qld Qll QbL Qa1B QaHn QaHw QaHu QfR QcG Qdm QaHx QaHy QaHz QaI0 Qa06 QaHr QaGk QaHh QaHi QaH9.
Definition Yc5C tail:=DecCall(strlit "pk")(Comb[One;One])(strlit "pack_bytes")[loc "p";loc "n"]tail.
Lemma Yc5D {F}(s t:state 64 F)tail hp n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->evaluate(Yc5C tail,s)=(Some(panSem.Return ret),t) ->let count:=(n+31)/32 in exists(b fin:state 64 F),mapped b/\
locals b=locals s|+(strlit "pk",panSem.RStruct[ValWord hp;ValWord(n2w count)]) /\
YaJ(w2n hp)(globals b) /\FLOOKUP(globals b)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk") /\
YdH s b(w2n hp)(count*32) /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Nw Cap E;cbv zeta;destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&L&Run&Tail& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "n")=Some(ValWord(n2w n)))in Nw;rewrite Nw in Args;destruct(eval s(loc "p"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "pack_bytes")=Some([(strlit "p",One);(strlit "n",One)],(Yi guestFn_pack_bytes,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ne:Ya en(strlit "n")(n2w n))by(unfold en,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yc4D en z hp n val(proj1 M)H Fit Ne ltac:(change(2^32)with 4294967296 in Cap;change(dimword 64)with 18446744073709551616;lia)Run)as(-> &_&_&W).
lazymatch type of Tail with evaluate(_,?x)=_=>exists x,fin end;split;[exact(YQ _ _ _ _ Run M)|];split;[reflexivity|];split.
- refine(YpQ _(YsP _)YbzK(YbzL _) (Yi guestFn_pack_bytes)ltac:(vm_compute;reflexivity)en z _ M _ Run Logic.I).
exists hp;split;[exact H|lia].
- split;[|exact(conj W(conj Tail eq_refl))].
destruct length_path_checks as(_&Entries&_);exact(Yar _ _ Entries(Yi guestFn_pack_bytes,en)(proj1 M)eq_refl _ _ Run).
Qed.
End QaI7.
Module QaI8.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE Qfl Qco Qld Qll QbL Qa1B QaHn QaHw QaHu QfR QcG Qdm QaHx QaHy QaHz QaI0 Qa06 QaHr QaGk QaHh QaHi QaH9 QaI7 QaI5.
Definition Yc5E tail:=DecCall(strlit "mark")One(strlit "heap_mark")[](Yc5C tail).
Definition Yc5F i:exp 64:=RField i(loc "pk").
Lemma Yc5G {F}(s t:state 64 F)tail hp out n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "out")out ->n<=2^32 ->evaluate(Yc5E tail,s)=(Some(panSem.Return ret),t) ->let count:=(n+31)/32 in exists(b fin:state 64 F)next,mapped b/\w2n hp<=w2n next<=w2n Yz/\Yo b next/\
eval b(Yc5F 1)=Some(ValWord(n2w count)) /\Ya b(strlit "out")out/\Ya b(strlit "n")(n2w n) /\
FLOOKUP(globals b)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk") /\
YdH s b(w2n hp)(count*32) /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Nw O Cap E;cbv zeta.
destruct(Yc55 s t(Yc5C tail)hp ret M H E)as(c&last&Mc&L&Data&Pack&End).
assert(Hc:Yo c hp)by(unfold Yo;rewrite(f_equal snd Data:globals c=globals s);exact H).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
destruct(Yc5D c last tail hp n ret Mc Hc Fit Nc Cap Pack)as(b&fin&Mb&Lb& (next&Hn&Size) &Sc&W&Body&End2).
exists b,fin,next;split;[exact Mb|];split;[exact Size|];split;[exact Hn|];split.
- cbn[Yc5F eval loc];rewrite Lb,FLOOKUP_UPDATE;reflexivity.
- split;[unfold Ya;rewrite Lb,L,!FLOOKUP_UPDATE;exact O|];split;[unfold Ya;rewrite Lb,FLOOKUP_UPDATE;exact Nc|].
split;[rewrite Sc,(f_equal snd Data:globals c=globals s);reflexivity|];split;[intros a Sep;rewrite(W a Sep),(f_equal fst Data:memory c=memory s);reflexivity|].
exact(conj Body(eq_trans End End2)).
Qed.
End QaI8.
Module QaI9.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE Qfl Qco Qld Qll QbL QaHh QaH9 Qa1B QaHw QfR QcG Qdm QaHx QaHy QaHz QaI0 Qa06 QaI6 QaHu QaHn QaHi QaHj QaI8 QaI7 QaHl QaI3.
Definition Yc5H limit:=discard "merkleize"[Yc5F 0;Yc5F 1;limit;loc "out"].
Definition release_return:=Seq Yc4w(panLang.Return(panLang.Const(n2w 0))).
Lemma Yc5I {F}(s t:state 64 F)limit tail hp out n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(Yc5E(Seq(Yc5H limit)tail),s)=(Some(panSem.Return ret),t) ->exists(u fin:state 64 F),mapped u/\Ya u(strlit "out")out/\Ya u(strlit "n")(n2w n) /\
FLOOKUP(globals u)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk") /\
Yc4W s u hp out/\evaluate(tail,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit O Nw Cap Room E;destruct(Yc5G s t _ hp out n ret M H Fit Nw O Cap E)as(b&fin&next&Mb&Range&Hn&Count&Ob&Nb&Sc&Tmp&Body&End).
destruct(YaD(Yc5H limit)_ _ _ _ eq_refl Body)as(u&Merge&Tail).
pose proof(Yc4m b u(Yc5F 0)(Yc5F 1)limit(loc "out")next out((n+31)/32)
(proj1 Mb)Hn(proj2 Range)Ob Count ltac:(change(2^32)with 4294967296 in Cap;change(2^58)with 288230376151711744;lia)Room Merge)as W.
pose proof(proj1(YxZ _ _ _ _ Merge))as L.
exists u,fin;split;[exact(YQ _ _ _ _ Merge Mb)|];split;[unfold Ya;rewrite L;exact Ob|];split;[unfold Ya;rewrite L;exact Nb|].
split;[destruct length_path_checks as(_&Entries&_);rewrite(Yar _ _ Entries(Yc5H limit,b)(proj1 Mb)eq_refl _ _ Merge);exact Sc|].
split;[intros a Old Outside;rewrite(W a ltac:(lia)Outside);apply Tmp;left;exact Old|exact(conj Tail End)].
Qed.
Theorem Yc5J {F}(s t:state 64 F)hp out n ret:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(Yi guestFn_htr_bytes_vector,s)=(Some(panSem.Return ret),t) ->Yc4W s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(N.le_gt_cases n 32)as[Small|Large].
- intros a _ Outside;exact(Yc3W s t n out ret(proj1 M)O Nw Small Room E a Outside).
- change(evaluate(Seq(If chunk_guard(Yc3Q(loc "n"))panLang.Skip)Yc3V,s)=(Some(panSem.Return ret),t))in E.
assert(Test:eval s chunk_guard=Some(ValWord(n2w 0))).
{ cbn[chunk_guard eval loc];rewrite Nw;cbn[ValWord word_cmp];rewrite word_lo_w2n;change(w2n(n2w 32:word 64))with 32.
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia).
assert(B:(32<? n)=true)by(apply N.ltb_lt;lia);rewrite B;reflexivity. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite Test in E;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
destruct(Yc5I s t(Yc5F 1)release_return hp out n ret M H Fit O Nw Cap Room E)as(u&fin&Mu&_&_&_&W&Tail&End).
destruct(YaD Yc4w _ _ _ _ eq_refl Tail)as(z&Rel&R).
intros a Old Outside;rewrite End,(Ypj _ _ _ R);change(memory z a=memory s a);rewrite(Yc4y u z(proj1 Mu)Rel);exact(W a Old Outside).
Qed.
End QaI9.
Module QaIA.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE Qfl Qco Qld Qll QbL QaHh QaH9 Qa1B QaHw QfR QcG Qdm QaHx QaHy QaHz QaI0 Qa06 QaI6 QaHn QaHi QoM QaHj QaI9 QaHl QaHu.
Lemma Yc5K {F}(s t:state 64 F)src dest out:code s=Yh ->eval s dest=Some(ValWord out) ->w2n out+32<=dimword 64 ->evaluate(discard "htr_u64_at"[src;dest],s)=(None,t) ->YdH s t(w2n out)32.
Proof.
intros C O Room E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O in Args;destruct(eval s src);[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "htr_u64_at")=Some([(strlit "p",One);(strlit "out",One)],(Yi guestFn_htr_u64_at,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc3S en z out rv C _ Room Run)end.
unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Yc5L {F}(s t:state 64 F)src Yc5M dest hp out n:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->eval s dest=Some(ValWord out) ->eval s Yc5M=Some(ValWord(n2w n)) ->n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(discard "htr_bytes_vector"[src;Yc5M;dest],s)=(None,t) ->Yc4W s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s src);[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yh(strlit "htr_bytes_vector")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_htr_bytes_vector,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc5J en z hp out n rv M H Fit _ _ Cap Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition Yc5N(width:N)(dst:exp 64):=match Yyo(strlit "ch")dst with Some off=>off+32<=?width|None=>false end.
Lemma Yc5O {F}(s:state 64 F) (ptr a:word 64)width e:Ya s(strlit "ch")ptr ->w2n ptr+width<=dimword 64 ->w2n a+8<=w2n ptr ->Yc5N width e=true ->exists dst,eval s e=Some(ValWord dst) /\w2n a+8<=w2n dst/\w2n dst+32<=dimword 64.
Proof.
intros Ch Room Old;unfold Yc5N;destruct(Yyo _ _)as[k|]eqn:K;[|discriminate];intro Test;apply N.leb_le in Test.
exists(ptr+n2w k)%w;split;[exact(Yae5 _ _ _ _ _ K Ch)|rewrite Yq by lia;lia].
Qed.
End QaIA.
Module QaIB.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE Qfl Qco Qld Qll QbL QaHh QaH9 Qa1B QaHw QfR QcG Qdm QaHx QaHz QaI0 Qa06 QaI6 QaHn QaHi QoM QaHj QaHl QaHu QaIA QaI3 QaI5 QaHy QaI9.
Inductive hash_field:=WordField(src dst:exp 64)|VectorField(src:exp 64)(len:word 64)(dst:exp 64)|CopyField(src dst:exp 64).
Definition Yc5P op:=match op with|WordField src dst=>discard "htr_u64_at"[src;dst]
|VectorField src len dst=>discard "htr_bytes_vector"[src;panLang.Const len;dst]
|CopyField src dst=>discard "memcpy"[dst;src;panLang.Const(n2w 32)]end.
Definition field_fits width op:=match op with|WordField _ dst|CopyField _ dst=>Yc5N width dst|VectorField _ len dst=>(w2n len<=?2^32) &&Yc5N width dst end.
Definition Yc5Q p:=invokes_name(strlit "htr_u64_at")p||invokes_name(strlit "htr_bytes_vector")p||invokes_name(strlit "memcpy")p||Yc4l p.
Example field_writers_excluded:forallb(YaG Yc5Q QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example field_observed op:Yc5Q(Yc5P op)=true.
Proof. destruct op;reflexivity. Qed.
Lemma field_frame {F}(s t:state 64 F)hp ch a width op:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n a+8<=w2n hp ->Ya s(strlit "ch")ch ->w2n ch+width<=dimword 64 ->w2n a+8<=w2n ch ->field_fits width op=true ->evaluate(Yc5P op,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M H Limit Heap Ch Room Old;destruct op as[src dst|src len dst|src dst];cbn[field_fits];intros Good E.
- destruct(Yc5O s ch a width dst Ch Room Old Good)as(p&D&Below&Fit);exact(Yc5K s t src dst p(proj1 M)D Fit E a(or_introl Below)).
- apply andb_true_iff in Good as(Cap&Offset);apply N.leb_le in Cap;destruct(Yc5O s ch a width dst Ch Room Old Offset)as(p&D&Below&Fit).
exact(Yc5L s t src(panLang.Const len)dst hp p(w2n len)M H Limit D ltac:(rewrite n2w_w2n;reflexivity)Cap Fit E a Heap(or_introl Below)).
- destruct(Yc5O s ch a width dst Ch Room Old Good)as(p&D&Below&Fit).
exact(QeA.copy_call_range s t dst src(panLang.Const(n2w 32))p 32(proj1 M)D eq_refl ltac:(vm_compute;reflexivity)Fit E a(or_introl Below)).
Qed.
Definition Yc5R slots:=discard "merkleize"[loc "ch";panLang.Const(n2w slots);panLang.Const(n2w slots);loc "out"].
Fixpoint emit_fields slots(ops:list hash_field):prog 64:=match ops with|[]=>Seq(Yc5R slots)release_return|op::xs=>Seq(Yc5P op)(emit_fields slots xs)end.
Fixpoint quote_fields(p:prog 64):list hash_field:=match p with|Seq(panLang.Call _ f args)q=>if bool_decide(f=strlit "htr_u64_at")then match args with[src;dst]=>WordField src dst::quote_fields q|_=>[]end else
if bool_decide(f=strlit "htr_bytes_vector")then match args with[src;panLang.Const len;dst]=>VectorField src len dst::quote_fields q|_=>[]end else
if bool_decide(f=strlit "memcpy")then match args with[dst;src;_]=>CopyField src dst::quote_fields q|_=>[]end else[]
|_=>[]end.
Definition Yc5S slots ops:=DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w slots);panLang.Const(n2w 32)]](emit_fields slots ops)).
Definition Yc5T(p:prog 64):=match p with DecCall _ _ _ _(DecCall _ _ _ _ q)=>quote_fields q|_=>[]end.
Definition Yc5U slots p:=let ops:=Yc5T p in
p=Yc5S slots ops/\forallb(field_fits(slots*32))ops=true/\
YjY[]p=true/\Yhm p=true/\excludes_site Yl1 Ymb p=true.
End QaIB.
Module QaIC.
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
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT Qdr QdU QaL QiV Qdg QaG Qdd QeG QmS QkR Qfs QqM QpN QlM QdA Qfu QiY Qe8 QaB Qdk QaS Qa2 Qf4 QbH QaY QEi Qg2 QzH Qik QrU Qpc Qbp Qcf QF0 Qbf QAc QBJ Qzp Qd9 Qbw QDG QB7 Qfn QbX Qbt QEx QzF Qmt QcH QEt Qaa Qbz Qbc Qay QcQ Qgj QhS QqE Qp5 QBM QeW QfU Qg8 Qly Qdi Qae QyO Qx0 Qs6 QaH.
Import alignment.
Import Qtq Qag QbU QfF QwP Qdf.
Local Opaque Yh guestAst evaluate.
Import Qrj Qds QfN Qv6 Q2K Q2U QhS Qp5 Qy8 QYM QaS Q6F Qg5 Q3V QiU QlD Q6G QUr Q6o Q6U Q8F Q4K Qab Q6V Qxx Q84 Q8S Q8T Q7m QaP Qcd QeA QfH QpB QZw QiO Q7O QaZ Qa0 Q2J Qhm Q9U Q9a QGs Qan QqD QgA QZ QU QbJ.
Import asm.
Import QaGD QxG QaC QTA Q1c Q4P Q6p QeY QaGE QaGF QaGH QaGI Q0N QFg QOb QtQ QaB Qdd QaGJ QdS QaGK QcX.
Local Definition decoder:=Yi guestFn_decode_payload.
Import QaGL Qzy QfI Qbe QcD Qa6k Qa6n Ql4.
Import Qg5 QZ Qdd QdP QZ0 QY7 QY6 QX3 Qds Q1q QaY QaGP QYg QiO Qgy QaGQ QaGR QaGO QaGT QaGY QaGZ QaGa QaGb QaGd QaGc QaGe QaGf QaGU.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QYD QaGg Qia Qa01 Qa2Z QaH0 QaGw QaH1 QH2 QaH2 QaH4 QaH3 Qa39 QaH5 QaFB QkK QfK QlQ Qpc QaH6 QaHA QaHB QaH9 QaH7 QaH8 Qaj Qav QyN QrO Qyt Qbj QaHd QaHg Qft QaHe QaHf Qmd Qc4 QfE QfR Qfl Qco Qld Qll QbL QoM QeA.
Import alignment.
Import QaHj QaHk QaHl QaFJ Qa6E Qk8 QaHo QaHs QaHt QaHr QaHu.
Definition Yc5V key(size:exp 64)(tail:prog 64):=DecCall(strlit "mark")One(strlit "heap_mark")[]
(DecCall key One(strlit "alloc")[size]tail).
Lemma Yc5W {F}(s t:state 64 F)key size tail hp out bytes ret:key<>strlit "out" ->mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "out")out ->bytes<dimword 64 ->
(forall b:state 64 F,eval b size=Some(ValWord(n2w bytes))) ->evaluate(Yc5V key size tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),reached(Yc5V key size tail)s tail b/\Ya b key hp/\Ya b(strlit "out")out/\
w2n hp+bytes<=dimword 64/\memory b=memory s/\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros Ne M H Fit O Small Size E;set(p:=Yc5V key size tail).
destruct(Yr7 _ _ _ _ _ p s s t ret(reached_root p s)E)as(vs&pc&ls&sh&val&z&f1&Args&Look&_&Mark&_&At&Body& ->).
injection Args as<-;assert(Fn:FLOOKUP Yh(strlit "heap_mark")=Some([],(Yi guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(QtQ.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(Ydq _(YbV 2)(Yi guestFn_heap_mark)eq_refl(set_locals ls(dec_clock s))z _(proj1 M)Mark)as Data.
lazymatch type of Body with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(C:code c=Yh)by(exact(YP p s(proj1 M)_ _ At)).
destruct(Yr7 _ _ _ _ _ p s c f1 ret At Body)as(args&pc2&ls2&sh2&r&y&fin&A&L&_&Call&_&Here&Tail& ->).
cbn[extra.OPT_MMAP]in A;rewrite(Size c)in A;injection A as<-.
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en y(n2w bytes)r C eq_refl Call)as(base&Ptr&Room&Limit& -> &Mem&_)end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite(f_equal snd Data:globals z=globals s)in Ptr;unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small;pose proof(w2n_lt(Yab hp(n2w bytes)))as Dim.
lazymatch type of Tail with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[apply YaS|];split.
- unfold c,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(decide _);congruence||exact O.
- split;[lia|];split;[change(memory y=memory s);exact(eq_trans Mem(f_equal fst Data))|exact(conj Tail eq_refl)].
Qed.
End QaIC.
