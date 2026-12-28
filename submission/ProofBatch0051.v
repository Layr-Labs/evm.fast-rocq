From Candidate Require Import ProofBatch0000 ProofBatch0012 ProofBatch0005 ProofBatch0014 ProofBatch0004 ProofBatch0046 ProofBatch0006 ProofBatch0050 ProofBatch0039 ProofBatch0034 ProofBatch0028 ProofBatch0007 ProofBatch0023 ProofBatch0018 ProofBatch0024 ProofBatch0013 ProofBatch0001 ProofBatch0040 ProofBatch0016 ProofBatch0015 ProofBatch0022 ProofBatch0030 ProofBatch0031 ProofBatch0047 ProofBatch0049 ProofBatch0035 ProofBatch0009 ProofBatch0038 ProofBatch0045 ProofBatch0042 ProofBatch0029 ProofBatch0011 ProofBatch0021 ProofBatch0032 ProofBatch0043 ProofBatch0044 ProofBatch0019 ProofBatch0008 ProofBatch0026 ProofBatch0003 ProofBatch0037 ProofBatch0033 ProofBatch0036 ProofBatch0025 ProofBatch0010 ProofBatch0017.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.compiler.encoders.asm Require asm.
From InitE.Guest Require Ast HostMemory GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.InitE Require SourceSemantics Parameters.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.
From Galette.cakeml.semantics.ffi Require ffi.

Module QdkZ.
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
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qat QaM QJ QaX.
Import QbmQ Qak QaJ QaF QcN.
Import Qcqv QbkS QbkT QEE QcfR Qb1J Qa1H Qa1I QaS QdK Qaw QbP QQ QG Qab Qa2 Qah QZ.
Import QcC1 QahB Qci Qe7 Qbu.
Import QcUP Qace.
Theorem YkIG {F}(start s t:state 64 F)name off si scratch ret:
(name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->
mapped start ->reached QG.entry_call start Y1X s ->Ya s(strlit "si")si ->
w2n si+96<dimword 64 ->w2n scratch+40<=w2n si+off+8 ->
Ycwf(w2n si+off+16)scratch(globals s) ->
evaluate(Y1X,s)=(Some(panSem.Return ret),t) ->
exists n,memory t(si+n2w(off+8))%w=panSem.Word(n2w n) /\n<1073741824.
Proof.
intros Choice;apply(YlQf start s t Y1X name off si scratch ret Choice);
destruct Choice as[(-> & ->)|(-> & ->)];vm_compute;reflexivity.
Qed.
End QdkZ.

Module QboR.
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
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qat QaM QJ QaX.
Import QbmQ Qak QaJ QaF QcN.
Import Qcqv QbkS QbkT QEE QcfR Qb1J Qa1H Qa1I QaS QdK Qaw QbP QQ QG Qab Qa2 Qah QZ.
Import QcC1 QahB Qci Qe7 Qbu.
Import list.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qad Qaj QdkZ QcUP QNI QbFB Qace QaeY Qae QQ QkY QhZ QakL QAT Qtk Qaku.
Theorem YlPd input start final base scratch name off:
(name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->
mapped start ->YdRU input start final base scratch ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
exists n,memory final(si+n2w(off+8))%w=panSem.Word(n2w n) /\n<1073741824.
Proof.
intros Choice M(b & z & len & ret & At & E & Last & Np & Len & Si & Sc & H & Room & Away & Sep & Fit & Bytes)si.
fold si in At,E,Last,Np,Len,Si,Sc,H,Room,Away,Sep,Fit,Bytes;set(pl:=Yaa si(n2w 96))in H,Sep,Fit;rewrite Last.
apply(YkIG start b z name off si scratch ret Choice M).
- exact At.
- exact Si.
- change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia.
- destruct Choice as[(_ & ->)|(_ & ->)];lia.
- split;[exists pl;split;[exact H|destruct Choice as[(_ & ->)|(_ & ->)];lia]|exact Sc].
- exact E.
Qed.
Local Opaque guestAst evaluate_decls.
Theorem YajX input ctxt s0 k s t base name off:
(name=strlit "st0" /\off=40) \/ (name=strlit "cd" /\off=56) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygc s ->evaluate(Ygc,s)=(None,t) ->Yo s base ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
exists n,memory t(si+n2w(off+8))%w=panSem.Word(n2w n) /\n<1073741824.
Proof.
intros Choice D At E Hp;destruct(Yb1F input ctxt s0 k s t D At E)as(b & scratch & Hb & Bytes).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as <-.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YdqU input(set_clock k s0)t base scratch M Bytes)as(_ & View).
exact(YlPd input _ t base scratch name off Choice M View).
Qed.
End QboR.

Module QcC2.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import QeF Qfr Qbti Qbav Qa49 QaF QaJ.
Lemma Yf9l {F}(s t:state 64 F)arr h n:w2n arr+16*n<=dimword 64 ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+16*n ->memory t a=memory s a) ->
Ybi1 s arr h n ->Ybi1 t arr h n.
Proof.
intros Fit Keep Values j J;destruct(Values j J)as(p & l & A & B & V).
assert(X:w2n(arr+n2w(16*j))%w=w2n arr+16*j)by(apply Yq;lia).
assert(Y:w2n(YpN arr j)=w2n arr+(16*j+8))by(unfold YpN;apply Yq;lia).
exists p,l;split;[rewrite Keep;[exact A|lia|lia]|split;[rewrite Keep;[exact B|lia|lia]|exact V]].
Qed.
Theorem YgCb {F}(s t:state 64 F)pl arr h n out:Ya s(strlit "pl")pl ->
FLOOKUP(locals s)(strlit "txs")=Some(Y9e arr n) ->w2n pl+136<dimword 64 ->
(0<n ->w2n pl+136<=w2n arr) ->w2n arr+16*n<=dimword 64 ->Ybi1 s arr h n ->
evaluate(Yb58,s)=(Some(panSem.Return out),t) ->
exists u,memory u(pl+n2w 32)%w=panSem.Word arr /\memory u(pl+n2w 40)%w=panSem.Word(n2w n) /\Ybi1 u arr h n /\
(forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a) /\locals u=locals s /\globals u=globals s /\
evaluate(Yc1v,u)=(Some(panSem.Return out),t).
Proof.
intros P Tx Fit Apart Span Sizes E.
destruct(YcM _ _ _ _ _ _ E)as(b & Put & Rest).
destruct(YcM _ _ _ _ _ _ Rest)as(u & Save & End).
destruct(Ybi _ _ _ _ Put)as(Lb & Gb);destruct(Ybi _ _ _ _ Save)as(Lu & Gu).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Lb;exact P).
assert(F0:eval s(panLang.RField 0(loc "txs"))=Some(ValWord arr))by(cbn[eval loc];rewrite Tx;reflexivity).
assert(F1:eval b(panLang.RField 1(loc "txs"))=Some(ValWord(n2w n)))by(cbn[eval loc];rewrite Lb,Tx;reflexivity).
destruct(YbE s b _ _ _ _(Ybc s(strlit "pl")pl(n2w 32)P)F0 Put)as(_ & W0 & R0).
destruct(YbE b u _ _ _ _(Ybc b(strlit "pl")pl(n2w 40)Pb)F1 Save)as(_ & W1 & R1).
assert(Frame:forall a,a<>(pl+n2w 32)%w ->a<>(pl+n2w 40)%w ->memory u a=memory s a)by(intros;rewrite R1,R0;auto).
exists u;split;[rewrite R1;[exact W0|intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia]|];split;[exact W1|].
split;[|split;[exact Frame|split;[congruence|split;[congruence|exact End]]]].
destruct(N.eq_dec n 0)as[->|Nonzero];[intros j J;lia|].
apply(Yf9l s u arr h n Span);[|exact Sizes].
intros a Low High;apply Frame;intro Eq;subst a;rewrite Yq in Low by lia;specialize(Apart ltac:(lia));lia.
Qed.
End QcC2.

Module QcC3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Qa2J QVt Qa49 QeF QcCR QbV7 QWk QaeF QaS QJ Qad Qbti.
Theorem Yj7k {F}(s t:state 64 F)hp p lo hi out:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "p")p ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")hi ->
w2n lo<=w2n hi ->w2n hi<=2^32 ->w2n YF<=w2n p ->w2n p+w2n hi+8<=w2n hp ->
evaluate(YakA,s)=(Some(panSem.Return out),t) ->
exists arr n(b last:state 64 F),n<1073741824 /\Ybi1 b arr hp n /\(0<n ->arr=hp) /\
YaG(w2n arr+16*n)(globals b) /\FLOOKUP(locals b)(strlit "txs")=Some(Y9e arr n) /\
(forall k,k<>strlit "txs" ->FLOOKUP(locals b)k=FLOOKUP(locals s)k) /\mapped b /\
(forall start,mapped start ->reached QG.entry_call start YakA s ->8<=w2n hp ->
YaFF s b hp) /\
evaluate(Yb58,b)=(Some(panSem.Return out),last) /\memory last=memory t /\globals last=globals t.
Proof.
intros M H Fit P L U Ord Cap LowRaw UpperRaw E;rewrite payload_split_instruction in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:QJ.entry_call s(strlit "ssz_split_var_list") [Yb6c;Yb6b;panLang.Const(n2w 9223372036854775807)]pc ls rt)by(exists vs;split;[exact Args|];split;[exact Look|];intro Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Zero in E;discriminate E).
cbn[extra.OPT_MMAP Yb6c Yb6b loc eval]in Args;rewrite P,L,U in Args;injection Args as <-.
rewrite(proj1 M)in Look;destruct(YdLy _ _ _ _ _ _ Look)as[-> ->].
assert(B:w2n(hi-lo)%w<=2^32)by(rewrite(word_sub_w2n hi lo ltac:(apply WORD_LS;exact Ord));lia).
assert(Addr:w2n(p+(lo+n2w 0))%w=w2n p+w2n lo)by(rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n lo)at 1;apply Yq;pose proof(w2n_lt hp);lia).
assert(Size:w2n(hi-lo)%w=w2n hi-w2n lo)by(apply word_sub_w2n,WORD_LS;exact Ord).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ygcq en z hp(p+(lo+n2w 0))%w(hi-lo)%w val M H Fit ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)B ltac:(lia)ltac:(lia)Call)as(arr & n & -> & Small & Sizes & Where & Heap)end.

lazymatch type of Run with evaluate(_,?b)=_=>exists arr,n,b,last end.
split;[exact Small|];split;[exact Sizes|];split;[exact Where|];split;[exact Heap|].
split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|];split;[intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact(YP _ _ _ _ Call M)|].
split;[|auto].
intros start Ms At Low;rewrite payload_split_instruction in At.
lazymatch type of Call with evaluate(_,?st)=_=>assert(R:reached QG.entry_call start YahT st)by(eapply reached_child;[exact At|eapply bound_run;exact Entry]);
exact(YcpQ start st z _ hp Ms M R H ltac:(lia)Call)end.
Qed.
End QcC3.

Module QcUQ.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import QcC2 QeF QcC3 Qa49 Qa2J Qbav Qb1O Qfr Qad QaS Qbti.
Theorem YkOQ {F}(s t:state 64 F)pl hp base lo wd bal len out:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n pl+136<=w2n hp ->w2n YF<=w2n base ->w2n base+w2n wd+8<=w2n hp ->
Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->
Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=2^32 ->
evaluate(YakA,s)=(Some(panSem.Return out),t) ->
out=ValWord pl /\exists arr n top,memory t(pl+n2w 32)%w=Word arr /\memory t(pl+n2w 40)%w=Word(n2w n) /\
n<1073741824 /\(0<n ->arr=hp) /\Yo t top /\w2n arr+16*n<=w2n top<=w2n Yy /\Ybi1 t arr hp n.
Proof.
intros M H Fit Room Low Top P Base Lo W B L O Cap Run.
destruct(Yj7k s t hp base lo wd out M H Fit Base Lo W O Cap Low Top Run)
as(arr & n & b & last & Small & Values & Where & (top & Htop & Span) & Tx & Local & Mb & _ & Body & Mem & Gl).
assert(Dim:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Sep:0<n ->w2n pl+136<=w2n arr)by(intro Pos;rewrite Where by exact Pos;exact Room).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Local by discriminate;exact P).
destruct(YgCb b last pl arr hp n out Pb Tx Dim Sep ltac:(pose proof(w2n_lt top);lia)Values Body)
as(u & Ptr & Cnt & V & _ & Lu & Gu & End).
assert(Inherit:forall k w,k<>strlit "txs" ->Ya s k w ->Ya u k w)by(intros k w Ne;unfold Ya;rewrite Lu,Local by exact Ne;auto).
pose proof(evaluate_code_invariant _ _ _ _ End)as C1;pose proof(evaluate_code_invariant _ _ _ _ Body)as C2.
assert(C:code u=Yi)by(rewrite <-C1,C2;exact(proj1 Mb)).
destruct(Yc1w u last pl len bal wd out C(Inherit(strlit "pl")pl ltac:(discriminate)P)(Inherit(strlit "len")len ltac:(discriminate)L)
(Inherit(strlit "o_bal")bal ltac:(discriminate)B)(Inherit(strlit "o_wd")wd ltac:(discriminate)W)Dim End)as(Out & G & _ & _ & Keep).
split;[exact Out|exists arr,n,top;rewrite <-Mem].
split;[rewrite Keep;[exact Ptr|left;rewrite Yq by lia;lia]|split;[rewrite Keep;[exact Cnt|left;rewrite Yq by lia;lia]|]].
split;[exact Small|split;[exact Where|split;[unfold Yo;rewrite <-Gl,G,Gu;exact Htop|split;[exact Span|]]]].
destruct(N.eq_dec n 0)as[->|Pos];[intros j J;lia|].
apply(Yf9l u t arr hp n ltac:(pose proof(w2n_lt top);lia));[|exact V].
intros a A Z;rewrite <-Mem,Keep;[reflexivity|right;specialize(Sep ltac:(lia));lia].
Qed.
End QcUQ.

Module QcUR.
Import QcfW.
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
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q7A Qbtq QbmM Qbtr QbmI QlL Q38 QJ Qbl Qa8 QZ QcE QaY.
Import Qbts QboE QbvU Qae QaP.
Import QbyC Qayh Qbk0 Qbhq QaC QbN Qex Qbqz Qat.
Import QbB4.
Import QbFF Ql6 Qakt Qgk Qav QaX QaaJ QaB QnG QpN Qag.
Import QdB QbIX Q2I QMr QcJ.
Import QaUl Qlt.
Lemma Yf1Z {F} cmd lo hi a:@YbC9 F cmd lo hi ->a+hi+56<dimword 64 ->
@YNK F cmd a(a+hi).
Proof.
intros H Room s t base top p M P Pos Hp Range E;set(off:=w2n p-w2n base).
assert(Sum:w2n base+off=w2n p)by(unfold off;lia).
assert(Ptr:(base+n2w off)%w=p)by(rewrite <-(n2w_w2n base)at 1;rewrite word_add_n2w,Sum,n2w_w2n;reflexivity).
assert(Inputs:YduZ s base top off)by(split;[apply M|split;[rewrite Ptr;exact P|auto]]).
destruct(H s t base top off Inputs ltac:(lia)E)as(j & Bound & Q & G & Mem).
exists(base+n2w j)%w;split;[exact Q|rewrite Yq by lia;split;[lia|auto]].
Qed.
Lemma YhCo {F} a:a+21+56<dimword 64 ->@YNK F(Seq YeUM cursor_advance)a(a+21).
Proof.
intro Room;apply(Yf1Z _ 1);[|exact Room].
intros s t base top offset I Fit E;destruct(Ya3 _ _ _ _ E)as(u & C & A);exact(Ykzy _ _ _ _ _ _ I Fit C A).
Qed.
Lemma YhCk {F}:@YNK F(Seq YgJa cursor_advance)(w2n Yy+181)(heapEnd+31).
Proof.
apply YcHt;intros s t p M P Fit E;destruct(Ya3 _ _ _ _ E)as(u & Call & Advance).
destruct(YapK _ _ _ _ Call)as(vs & pc & ls & sh & val & z & Args & Look & Run & ->).
cbn[OPT_MMAP]in Args;change(eval s(loc "p")=Some(ValWord p))in P;rewrite P in Args.
destruct(eval s(YGR 192))as[src|]in Args;[|discriminate Args];destruct(eval s(YGR 200))as[num|]eqn:Nn in Args;[injection Args as <-|discriminate Args].
destruct(Yhm _ _ _ Nn)as(len & ->).
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(YLl,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(D:Ya entry(strlit "dst")p)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Nn':Ya entry(strlit "n")len)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Room:w2n Yy+512<heapEnd /\heapEnd+512<dimword 64)by(split;vm_compute;reflexivity).
destruct(YbWu entry z p len val M D Nn' ltac:(lia)Run)as(k & Bound & End & -> & G & Mem).
destruct(YaS8 _ _ _ _ k P Advance)as(Q & G' & Mc).
unfold YabJ in End;exists(p+n2w k)%w;split;[exact Q|rewrite Yq by lia;split;[lia|split;[exact(eq_trans G' G)|intros addr H;rewrite Mc;apply Mem;left;exact H]]].
Qed.
Definition YhAm:=match Ycl4 with Dec _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _ q)))=>q|_=>Skip end.
Theorem YiBf {F}:@Ybek F YhAm(w2n Yy+10).
Proof.
apply(Yb6P YhYs _ _(w2n Yy+19));[reflexivity|reflexivity|apply YcfC;[lia|apply YcHu;vm_compute;reflexivity]|].
apply(Yc2p(YaDe _)_ _(w2n Yy+52));[reflexivity|reflexivity|apply YbCc;vm_compute;reflexivity|].
apply(Yb6P fee_fields _ _(w2n Yy+118));[reflexivity|reflexivity|apply(Yf1Z _ 1 66(w2n Yy+52)YiJb);vm_compute;reflexivity|].
apply(Yc2p YiVb _ _(w2n Yy+127));[reflexivity|reflexivity|apply YcHu;vm_compute;reflexivity|].
apply(Yc2p YeUM _ _(w2n Yy+148));[reflexivity|reflexivity|apply YhCo;vm_compute;reflexivity|].
apply(Yc2p(YaDe _)_ _(w2n Yy+181));[reflexivity|reflexivity|apply YbCc;vm_compute;reflexivity|].
apply(Yc2p YgJa _ _(heapEnd+31));[reflexivity|reflexivity|apply YhCk|apply YiBc].
Qed.

Theorem YfTF {F} (s t:state 64 F)base top ret:
mapped s ->Ya s(strlit "buf")base ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->
w2n base<=w2n top<=w2n Yy ->evaluate(Ycl4,s)=(Some(panSem.Return ret),t) ->
(256<=w2n base ->Ycl0 base ret) /\
(globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr).
Proof.
intros M Buf Hp Range E;destruct(returned_decl _ _ _ _ _ _ _ E)as(body & u & B & R1 & ->).
change(eval s(increment(strlit "buf")(n2w 10))=Some body)in B;rewrite(Ybc _ _ _ _ Buf)in B;injection B as <-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(ptr & v & V & R2 & ->);cbn[eval set_var set_locals locals]in V;rewrite FLOOKUP_UPDATE in V;injection V as <-.
destruct(returned_decl _ _ _ _ _ _ _ R2)as(tag & z & _ & R3 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R3)as(w & last & _ & Tail & ->).
lazymatch type of Tail with evaluate(_,?st)=_=>set(first:=st)in * end.
assert(B:Ya first(strlit "body")(base+n2w 10)%w /\Ya first(strlit "p")(base+n2w 10)%w)by
(unfold first,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;reflexivity).
assert(Room:w2n Yy+10<dimword 64)by(vm_compute;reflexivity).
destruct(YiBf first last base top _ ret M(proj1 B)(proj2 B)ltac:(rewrite Yq by lia;lia)Hp Range Tail)as[Result Frame].
split;[intros Low;apply Result;[exact Low|rewrite Yq by lia;lia]|exact Frame].
Qed.

Theorem YiBs {F} (s t:state 64 F)base top ret:
mapped s ->Ya s(strlit "buf")base ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord top) ->
w2n base<=w2n top<=w2n Yy ->evaluate(Ycl4,s)=(Some(panSem.Return ret),t) ->
globals t=globals s /\forall addr,w2n addr+8<=w2n base ->memory t addr=memory s addr.
Proof. intros M B H Range E;exact(proj2(YfTF s t base top ret M B H Range E)). Qed.
End QcUR.

Module Qcqw.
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
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q7A Qbtq QbmM Qbtr QbmI QlL Q38 QJ Qbl Qa8 QZ QcE QaY.
Import Qbts QboE QbvU Qae QaP.
Import QbyC Qayh Qbk0 Qbhq QaC QbN Qex Qbqz Qat.
Import QbB4.
Import QbFF Ql6 Qakt Qgk Qav QaX QaaJ QaB QnG QpN Qag.
Import QdB QbIX Q2I QMr QcJ.
Import QaUl Qlt.
Import QcUR QhD Qabb Qaw Qmb QbP QaM Qam Qaa.
Import Qad QbL.
Theorem YiVv {F} (s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(YaNH,s)=(Some(panSem.Return ret),t) ->
exists next,globals t=globals s |+ (strlit "heap_ptr",ValWord next) /\w2n hp<=w2n next<=w2n Yy /\
forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof.
intros M Ptr Ok E;rewrite YfTy in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & v & mid & last & Args & L & Bound & Run & ->).
assert(Fn:FLOOKUP Yi(strlit "tx_encode_bound")=Some([(strlit "tx",One)],(Yh guestFn_tx_encode_bound,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
pose proof(YfTB(set_locals ls(dec_clock s))mid _(proj1 M)Bound)as MG.
lazymatch type of Run with evaluate(_,?st)=_=>set(staged:=st)in * end.
assert(P:Yo staged hp)by(unfold Yo;unfold staged;cbn[set_var set_locals globals];rewrite(f_equal snd MG:globals mid=globals s);exact Ptr).
assert(Ms:mapped staged)by exact(YP _(set_locals ls(dec_clock s))_ _ Bound M).
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & fn & params & shape & value & z & end_ & A & Look & Alloc & Body & ->).
rewrite(proj1 Ms)in Look;destruct(YdY _ _ _ _ _ _ _ _ Yet Look)as(size & V & Arg & ->).
destruct(YdK(set_locals params(dec_clock staged))z size value(proj1 Ms)Arg Alloc)
as(base & At & Room & Limit & -> & Mem & Glob).
change(FLOOKUP(globals staged)(strlit "heap_ptr")=Some(ValWord base))in At;unfold Yo in P;rewrite P in At;injection At as <-.
specialize(Room Ok).
lazymatch type of Body with evaluate(_,?st)=_=>set(buf:=st)in * end.
assert(Buf:Ya buf(strlit "buf")hp)by(unfold buf,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mb:mapped buf)by exact(YP _ _ _ _ Alloc Ms).
assert(Pz:Yo buf(Yaa hp size))by(unfold Yo;change(globals buf)with(globals z);rewrite Glob,FLOOKUP_UPDATE;reflexivity).
destruct(YiBs buf end_ hp(Yaa hp size)ret Mb Buf Pz ltac:(lia)Body)as(G & Keep).
exists(Yaa hp size);split;[change(globals end_=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp size)));rewrite G;change(globals buf)with(globals z);rewrite Glob;change(globals(set_locals params(dec_clock staged)))with(globals mid);rewrite(f_equal snd MG:globals mid=globals s);reflexivity|split;[lia|]].
intros addr Low;change(memory end_ addr=memory s addr);rewrite Keep by exact Low;change(memory z addr=memory s addr);rewrite Mem;exact(f_equal(fun mg=>fst mg addr)MG).
Qed.
Theorem YlAM {F} (s t:state 64 F)hp ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
evaluate(Yh guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->
exists next,globals t=globals s |+ (strlit "heap_ptr",ValWord next) /\w2n hp<=w2n next<=w2n Yy /\
forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof.
intros M Ptr Ok E;rewrite evaluate_eqn in E;cbn[Yh guestFn_encode_transaction body evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in E;[|discriminate E].
assert(Fn:FLOOKUP Yi(strlit "tx_encode_generic")=Some([(strlit "tx",One);(strlit "mode",One);(strlit "chain_id",One)],(YaNH,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaNH,set_locals ls(dec_clock s)))as[[r|]u]eqn:Run in E;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as -> <-].
exact(YiVv(set_locals ls(dec_clock s))u hp ret M Ptr Ok Run).
Qed.
End Qcqw.

Module Qb11.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QY QdR QaO QaT Qad Qae Qak QaF QZ QQ Qcqw QT QN.
Open Scope N_scope.

Import alignment.
Lemma YgPp {F}(s t:state 64 F)base lo hi rows:
memaddrs t=memaddrs s ->w2n base<=w2n lo ->
(forall r,List.In r rows ->w2n base+record_offset r+8<=w2n hi) ->
(forall a,w2n base<=w2n a ->w2n a+8<=w2n hi ->memory t a=memory s a) ->
records_in_order s base lo hi rows ->records_in_order t base lo hi rows.
Proof.
intros Dom;revert lo;induction rows as[|r rs IH];intros lo Lo Fields Cells Rows;[exact Rows|].
destruct Rows as(tab & stop & Begin & [Slot[Range Layout]] & End & Tail).
exists tab,stop;split;[exact Begin|split;[|split;[exact End|apply(IH stop);[lia|intros f InF;apply Fields;now right|exact Cells|exact Tail]]]].
split;[destruct Slot as[D C];split;[rewrite Dom;exact D|unfold Yj;rewrite Cells;[exact C|pose proof(Fields r(or_introl eq_refl));rewrite Yq by(pose proof(w2n_lt hi);lia);lia|pose proof(Fields r(or_introl eq_refl));rewrite Yq by(pose proof(w2n_lt hi);lia);lia]]|split;[exact Range|]].
apply(YMd s t stop stop tab _ _ _ Layout(N.le_refl _)Dom);intros off H;unfold Yj;apply Cells;rewrite Yq by(pose proof(w2n_lt stop);lia);lia.
Qed.

Definition YbIq {F}(s:state 64 F)base stop hp:=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord base) /\Yo s hp /\
w2n base+72<=w2n stop /\w2n stop<=w2n hp<=w2n Yy /\
records_in_order s base(Yaa base(n2w 72))stop tx_rows.

Lemma Yga3 {F}(s t:state 64 F)base stop hp next:
YbIq s base stop hp ->memaddrs t=memaddrs s ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
Yo t next ->w2n hp<=w2n next<=w2n Yy ->
(forall a,w2n base<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YbIq t base stop next.
Proof.
intros(Ts & Hp & Begin & R & Rows)Dom G Next Limit Keep.
split;[rewrite G;exact Ts|split;[exact Next|split;[exact Begin|split;[lia|]]]].
apply(YgPp s t _ _ _ _ Dom);[| |intros a Lo L;apply Keep;lia|exact Rows].
{ unfold Yaa;rewrite w2n_align;change(w2n base<=w2n((base+n2w 79)%w)/8*8);rewrite Yq by(change(dimword 64)with 18446744073709551616;change(w2n Yy)with 2952790016 in R;lia);lia. }
intros r InR;assert(B:record_offset r+8<=72).
{ unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;vm_compute;discriminate. }
lia.
Qed.
Theorem YiBb {F}(s t:state 64 F)base stop hp ret:
mapped s ->YbIq s base stop hp ->
evaluate(Yh guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->
exists next,YbIq t base stop next.
Proof.
intros M R Run;pose proof R as(_ & Ptr & _ & Limit & _).
destruct(YlAM s t hp ret M Ptr(proj2 Limit)Run)as(next & G & Range & Keep).
exists next;apply(Yga3 s t _ _ hp _ R(proj1(evaluate_invariants _ _ _ _ Run)));[rewrite G,FLOOKUP_UPDATE;reflexivity|unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Range|intros a _ L;exact(Keep a L)].
Qed.
End Qb11.

Module Qoa.
Import QcfW.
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
Import QN QT QU Qc2 QQ Qfk QSK QSJ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters SourceSemantics.
Import Q7A Qbtq QbmM Qbtr QbmI QlL Q38 QJ Qbl Qa8 QZ QcE QaY.
Import Qbts QboE QbvU Qae QaP.
Import QbyC Qayh Qbk0 Qbhq QaC QbN Qex Qbqz Qat.
Import QbB4.
Import QbFF Ql6 Qakt Qgk Qav QaX QaaJ QaB QnG QpN Qag.
Import QdB QbIX Q2I QMr QcJ.
Import QaUl Qlt.
Import QcUR QhD Qabb Qaw Qmb QbP QaM Qam Qaa.
Theorem Yf29 {F} (s t:state 64 F)hp fp sp ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
evaluate(YaNH,s)=(Some(panSem.Return ret),t) ->
(256<=w2n hp ->Ycl0 hp ret) /\
(exists next,YaL t next fp sp /\YbK next fp sp /\w2n hp<=w2n next /\
forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
intros M Ptr Ok E;rewrite YfTy in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & v & mid & last & Args & L & Bound & Run & ->).
assert(Fn:FLOOKUP Yi(strlit "tx_encode_bound")=Some([(strlit "tx",One)],(Yh guestFn_tx_encode_bound,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
pose proof(YfTB(set_locals ls(dec_clock s))mid _(proj1 M)Bound)as MG.
lazymatch type of Run with evaluate(_,?st)=_=>set(staged:=st)in * end.
assert(P:YaL staged hp fp sp)by(unfold YaL;unfold staged;cbn[set_var set_locals globals];rewrite(f_equal snd MG:globals mid=globals s);exact Ptr).
assert(Ms:mapped staged)by exact(YP _(set_locals ls(dec_clock s))_ _ Bound M).
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & fn & params & shape & value & z & end_ & A & Look & Alloc & Body & ->).
rewrite(proj1 Ms)in Look;pose proof Look as K;unfold lookup_code in K;rewrite Yet in K.
destruct(_ && _)%bool eqn:B in K;[|discriminate K];apply Bool.andb_true_iff in B as[_ Types];apply bool_decide_spec in Types.
inversion Types as[|? a ? rest Shape Tail];subst;clear Types;inversion Tail;subst;clear Tail.
destruct a as[[size]| |];try discriminate Shape.
destruct(YAB _ _ _ _(dec_clock staged)z hp fp sp value(proj1 Ms)P Ok Look Alloc)as(-> & Fit & Pz & Oz & Mem).
lazymatch type of Body with evaluate(_,?st)=_=>set(buf:=st)in * end.
assert(Buf:Ya buf(strlit "buf")hp)by(unfold buf,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Mb:mapped buf)by exact(YP _ _ _ _ Alloc Ms).
destruct(YfTF buf end_ hp(Yaa hp size)ret Mb Buf(proj1 Pz)ltac:(pose proof(proj1(proj2 Oz));split;[lia|assumption])Body)as(Result & G & Keep);split;[exact Result|].
exists(Yaa hp size);split;[change(YaL end_(Yaa hp size)fp sp);unfold YaL;rewrite G;exact Pz|split;[exact Oz|split;[lia|]]].
intros addr Low;change(memory end_ addr=memory s addr);rewrite Keep by exact Low;change(memory z addr=memory s addr);rewrite Mem;exact(f_equal(fun mg=>fst mg addr)MG).
Qed.
Theorem YiVw {F} (s t:state 64 F)hp fp sp ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
evaluate(YaNH,s)=(Some(panSem.Return ret),t) ->
exists next,YaL t next fp sp /\YbK next fp sp /\w2n hp<=w2n next /\
forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof. intros M Ptr Ok E;exact(proj2(Yf29 s t hp fp sp ret M Ptr Ok E)). Qed.
Theorem Ydfy {F} (s t:state 64 F)hp fp sp ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
evaluate(Yh guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->
(256<=w2n hp ->Ycl0 hp ret) /\
(exists next,YaL t next fp sp /\YbK next fp sp /\w2n hp<=w2n next /\
forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr).
Proof.
intros M Ptr Ok E;rewrite evaluate_eqn in E;cbn[Yh guestFn_encode_transaction body evaluate_body]in E.
destruct(OPT_MMAP _ _)as[vs|]eqn:A in E;[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in E;[|discriminate E].
assert(Fn:FLOOKUP Yi(strlit "tx_encode_generic")=Some([(strlit "tx",One);(strlit "mode",One);(strlit "chain_id",One)],(YaNH,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(YaNH,set_locals ls(dec_clock s)))as[[r|]u]eqn:Run in E;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|injection E as -> <-].
exact(Yf29(set_locals ls(dec_clock s))u hp fp sp ret M Ptr Ok Run).
Qed.
Theorem Yhr2 {F} (s t:state 64 F)hp fp sp ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
evaluate(Yh guestFn_encode_transaction,s)=(Some(panSem.Return ret),t) ->
exists next,YaL t next fp sp /\YbK next fp sp /\w2n hp<=w2n next /\
forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr.
Proof. intros M Ptr Ok E;exact(proj2(Ydfy s t hp fp sp ret M Ptr Ok E)). Qed.

Definition Y7e:=match Yam0 with DecCall _ _ _ _ q=>q|_=>Skip end.
Import QbD.
Import ProtectedGlobal Qa2.
Lemma YeqO {F}:@global_frame(strlit "bo")F(Yh guestFn_encode_transaction).
Proof. apply(YbD _ _(Ybw _ 16));vm_compute;reflexivity. Qed.
End Qoa.

Module QqT.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Qdu QlL.
Definition Yen9 := Yfl(strlit "bo")24.
Definition YcOe:list(exp 64) := [panLang.Load One Yen9;Panop Mul[Var Local(strlit "index");Const(n2w 16)]].
Definition YXn(second:bool) : prog 64 :=
Store(Op asm.Add(if second then YcOe++[Const(n2w 8)]else YcOe))
(RField(if second then 1 else 0) (Var Local(strlit "enc"))).
Definition YsE := match Yam0 with DecCall _ _ _ _(Seq _(Seq _ tail))=>tail|_=>Skip end.





Lemma Yclb {F} (s:state 64 F)bo array idx(second:bool) :
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->
Yj s bo 24=panSem.Word array ->Ya s(strlit "index")idx ->
eval s(Op asm.Add(if second then YcOe++[Const(n2w 8)]else YcOe))=
Some(ValWord(if second then(Yom array idx+n2w 8)%w else Yom array idx)).
Proof.
intros B Dom Cell Ix;pose proof(YNt s Yen9 _ _(Ydy _ _ _ _ B)Dom Cell)as Read.
unfold YcOe;remember(panLang.Load One Yen9)as ptr in *.
destruct second;cbn[List.app eval OPT_MMAP];rewrite Read,Ix.
- change(Some(ValWord(array+((idx*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((array+idx*n2w 16)+n2w 8)%w)).
rewrite(proj1 WORD_ADD_0),WORD_ADD_ASSOC;reflexivity.
- change(Some(ValWord(array+((idx*n2w 16)+n2w 0))%w)=Some(ValWord(array+idx*n2w 16)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.




Import Qoa.
End QqT.

Module QOu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Quu QaJ Qb11 QqT Qoa QlL QaZ QJ QG QU QZ Qad QY Qae QhD QaX QaF Qabb Qab QQ QN QT.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.








Lemma Yeof {F}(s u v:state 64 F)bo array i bytes len:
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->memaddrs s(bo+n2w 24)%w ->
Yj s bo 24=Word array ->Ya s(strlit "index")(n2w i) ->
(bo+n2w 24)%w<>Yom array(n2w i) ->
FLOOKUP(locals s)(strlit "enc")=Some(panSem.RStruct[ValWord bytes;ValWord len]) ->
evaluate(YXn false,s)=(None,u) ->evaluate(YXn true,u)=(None,v) ->
globals v=globals s /\memaddrs v=memaddrs s /\be v=be s /\
forall a,a<>Yom array(n2w i) ->a<>(Yom array(n2w i)+n2w 8)%w ->
memory v a=memory s a.
Proof.
intros Bo D Cell Id Sep Enc First Second.
pose proof(Yclb s bo array(n2w i)false Bo D Cell Id)as Addr.
assert(V0:eval s(RField 0(Var Local(strlit "enc")))=Some(ValWord bytes))by(cbn[eval];rewrite Enc;reflexivity).
destruct(YbE _ _ _ _ _ _ Addr V0 First)as(_ & _ & Keep).
destruct(Ybi _ _ _ _ First)as(Lu & Gu).
assert(Bu:FLOOKUP(globals u)(strlit "bo")=Some(ValWord bo))by(rewrite Gu;exact Bo).
assert(Du:memaddrs u(bo+n2w 24)%w)by(rewrite(proj1(evaluate_invariants _ _ _ _ First));exact D).
assert(Cu:Yj u bo 24=panSem.Word array)by(unfold Yj;rewrite Keep by exact Sep;exact Cell).
assert(Iu:Ya u(strlit "index")(n2w i))by(unfold Ya;rewrite Lu;exact Id).
pose proof(Yclb u bo array(n2w i)true Bu Du Cu Iu)as Addr2.
assert(V1:eval u(RField 1(Var Local(strlit "enc")))=Some(ValWord len))by(cbn[eval];rewrite Lu,Enc;reflexivity).
destruct(YbE _ _ _ _ _ _ Addr2 V1 Second)as(_ & _ & Keep2).
destruct(Ybi _ _ _ _ Second)as(Lv & Gv).
destruct(evaluate_invariants _ _ _ _ First)as(Du' & _ & Bu' & _).
destruct(evaluate_invariants _ _ _ _ Second)as(Dv' & _ & Bv' & _).
split;[exact(eq_trans Gv Gu)|split;[exact(eq_trans Dv' Du')|split;[exact(eq_trans Bv' Bu')|]]].
intros a A B;rewrite Keep2,Keep by assumption;reflexivity.
Qed.
End QOu.

Module QbWt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 Qmb QaZ Qbz.
Import lemmas.
Import asm.
Import QaM Qc2 QbqJ QVt Qfr QZ.
Definition YapA(mem:word 64->word_lab 64)(arr p:word 64)limit n :=
forall j,j<n ->exists lo hi,lo<=hi<=limit /\
mem(arr+n2w(16*j))%w=panSem.Word(p+n2w lo)%w /\mem(YpN arr j)=panSem.Word(n2w(hi-lo)).
Lemma YfEH {F}(s t:state 64 F)key high low arr p j hi lo limit:
Ya s(strlit "arr")arr ->Ya s key(n2w(j+1)) ->Ya s(strlit high)hi ->Ya s(strlit low)lo ->
w2n lo<=w2n hi<=limit ->w2n arr+16*(j+1)<=dimword 64 ->
YapA(memory s)arr p limit j ->
memory s(arr+n2w(16*j))%w=panSem.Word(p+lo)%w ->
evaluate(panLang.Store(YaYp key)(Op Sub[loc high;loc low]),s)=(None,t) ->
YapA(memory t)arr p limit(j+1).
Proof.
intros A J H L R Fit Old Open Run.
destruct(YdfA s t key high low arr j hi lo A J H L(proj1 R)Run)as(W & Frame).
intros k Bound;assert(Pointer:(arr+n2w(16*k))%w<>YpN arr j).
{ intro Eq;apply(f_equal w2n)in Eq;unfold YpN in Eq;rewrite !Yq in Eq by lia;lia. }
rewrite Frame by exact Pointer.
destruct(N.eq_dec k j)as[->|Different].
- exists(w2n lo),(w2n hi);rewrite n2w_w2n;auto.
- destruct(Old k ltac:(lia))as(a & b & Size & P & Len);exists a,b;split;[exact Size|split;[exact P|]].
rewrite Frame;[exact Len|];intro Eq;apply(f_equal w2n)in Eq;unfold YpN in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
End QbWt.

Module QcC4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import Qae Qak QY Qad QN QT QU QQ Qab QG QJ QlL Qam Qav QaX Qaw QkP QOu Quu.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qb0 Qmb QaZ Qbz.
Import lemmas.
Import asm.
Import QaM Qc2 QbqJ QVt Qfr QZ.
Import QbWt.
Lemma YlBp {F}(s:state 64 F)arr p limit n k(h:word 64):
YapA(memory s)arr p limit n ->k<n ->w2n p+limit<=w2n h ->
exists ptr len,memory s(arr+n2w(16*k))%w=panSem.Word ptr /\
memory s(YpN arr k)=panSem.Word len /\w2n p<=w2n ptr /\w2n ptr+w2n len<=w2n p+limit.
Proof.
intros Rows K Fit;destruct(Rows k K)as(a & b & Bounds & P & L).
exists(p+n2w a)%w,(n2w(b-a));split;[exact P|split;[exact L|]].
pose proof(w2n_lt h);rewrite Yq by lia;rewrite w2n_n2w,N.mod_small by lia;lia.
Qed.
Lemma YlBq {F}(s t:state 64 F)arr p limit n:
w2n arr+16*n<=dimword 64 ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+16*n ->memory t a=memory s a) ->
YapA(memory s)arr p limit n ->YapA(memory t)arr p limit n.
Proof.
intros Room Keep Old k K;destruct(Old k K)as(a & b & Size & P & L);exists a,b;split;[exact Size|].
unfold YpN in *;rewrite !Keep by(rewrite Yq by lia;lia);auto.
Qed.
End QcC4.

Module QcUS.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qa0 QaY Qae.
Import QapT Qabq Qdf.
Import QaJ QaC Qkk Qgk QbMV QbqJ QUp Qfr Qbd QaP Qg1 QaF.
Import QbWt.
Lemma YiYV {F}(s t:state 64 F)arr p len prev curr j:
Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "o")curr ->Ya s(strlit "prev")prev ->
w2n prev<=w2n curr<=len ->j<1073741824 ->w2n arr+16*j<=dimword 64 ->
YapA(memory s)arr p len(j-1) ->(0<j ->memory s(arr+n2w(16*(j-1)))%w=Word(p+prev)%w) ->
evaluate(YajS,s)=(None,t) ->YapA(memory t)arr p len j.
Proof.
intros A I O P Mono Small Fit Old Open E;destruct(N.eq_dec j 0)as[->|Pos];[intros k Lt;lia|].
set(k:=j-1);assert(J:j=k+1)by(unfold k;lia);rewrite J in I.
unfold YajS in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ye76 s k ltac:(lia)I)in E.
rewrite J;apply(YfEH s t(strlit "i") "o" "prev" arr p k curr prev len);try assumption;try lia;apply Open;lia.
Qed.
Theorem Ylhl {F}(s t:state 64 F)arr p len first prev j:
code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
Ya s(strlit "first")first ->Ya s(strlit "prev")prev ->Ya s(strlit "i")(n2w j) ->
w2n len<=2^32 ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->YapA(memory s)arr p(w2n len)(j-1) ->(0<j ->memory s(arr+n2w(16*(j-1)))%w=Word(p+prev)%w) ->
evaluate(split_row,s)=(None,t) ->YapA(memory t)arr p(w2n len)j /\exists curr,Ya t(strlit "prev")curr /\w2n curr<=w2n len /\memory t(arr+n2w(16*j))%w=Word(p+curr)%w.
Proof.
intros C A P L Fst Pr I Cap Limit Room Old Open E;rewrite YcB5 in E.
destruct(YdH _ _ _ _ _ _ E)as(v & last & Read & Body & ->);destruct(Yxb _ _ _ _ Read)as(curr & ->).
set(b:=set_var(strlit "o")(ValWord curr)s)in *.
assert(O:Ya b(strlit "o")curr)by apply YaS.
assert(K:forall key w,key<>strlit "o" ->Ya s key w ->Ya b key w)by(intros;apply Yav;congruence).
destruct(Ya3 _ _ _ _ Body)as(u & Check & Next).
destruct(Ye9C b u curr first len prev C O(K(strlit "first")_ ltac:(discriminate)Fst) (K(strlit "len")_ ltac:(discriminate)L)
(K(strlit "prev")_ ltac:(discriminate)Pr)Check)as(Range & Same);subst u.
destruct(Ya3 _ _ _ _ Next)as(z & Maybe & Rest).
pose proof(YiYV b z arr p(w2n len)prev curr j(K(strlit "arr")_ ltac:(discriminate)A) (K(strlit "i")_ ltac:(discriminate)I)O
(K(strlit "prev")_ ltac:(discriminate)Pr)Range Limit ltac:(lia)Old Open Maybe)as Prior.
assert(Kept:forall key w,QaP.framed key YajS=true ->Ya b key w ->Ya z key w)
by(intros key w Test V;unfold Ya;rewrite(QaP.Ybl _ _ Test _ _ _ Maybe Logic.I);exact V).
destruct(Ya3 _ _ _ _ Rest)as(y & Ptr & Bumps).
assert(Oz:Ya z(strlit "o")curr)by(exact(Kept _ _ eq_refl O)).
assert(Pz:Ya z(strlit "p")p)by(exact(Kept _ _ eq_refl(K(strlit "p")_ ltac:(discriminate)P))).
pose proof(Yud z(strlit "arr")(strlit "i")arr(n2w j)16
(Kept _ _ eq_refl(K(strlit "arr")_ ltac:(discriminate)A)) (Kept _ _ eq_refl(K(strlit "i")_ ltac:(discriminate)I)))as Addr.
destruct(YbE _ _ _ _ _ _ Addr(Y0D z "p" "o" p curr Pz Oz)Ptr)as(_ & Written & Frame).
destruct(Ya3 _ _ _ _ Bumps)as(f & Prev & Inc);destruct(YcU _ _ _ _ Prev)as(pv & V & ->).
change(eval y(loc "o")=Some pv)in V;assert(Oy:Ya y(strlit "o")curr)by(unfold Ya;rewrite(proj1(Ybi _ _ _ _ Ptr));exact Oz).
change(eval y(loc "o")=Some(ValWord curr))in Oy;rewrite Oy in V;injection V as <-.
destruct(YcU _ _ _ _ Inc)as(iv & _ & ->);split.
- intros k B;destruct(Prior k B)as(a & d & Range0 & Pk & Lk);exists a,d;split;[exact Range0|].
unfold Ygh in Frame;rewrite word_mul_n2w in Frame.
change(memory y(arr+n2w(16*k))%w=Word(p+n2w a)%w /\memory y(YpN arr k)=Word(n2w(d-a))).
split;rewrite Frame;try assumption;intro Eq;apply(f_equal w2n)in Eq;unfold YpN in Eq;rewrite !Yq in Eq by lia;lia.
- exists curr;split;[apply YcI;[discriminate|apply Yav;[discriminate|apply YaS]]|split;[lia|]].
unfold Ygh in Written;rewrite word_mul_n2w in Written;replace(16*j)with(j*16)by lia;exact Written.
Qed.
End QcUS.

Module Qdk0.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qa0 QaY Qae.
Import QapT Qabq Qdf.
Import QaJ QaC Qkk Qgk QbMV QbqJ QUp Qfr Qbd QaP Qg1 QaF.
Import QbWt.
Import QbFA QcUS Qdz Qd3.
Theorem Ylg4 {F} arr p len first n:forall(s t:state 64 F)j prev,
code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->Ya s(strlit "first")first ->
Ya s(strlit "count")(n2w n) ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "prev")prev ->
j<=n ->n<1073741824 ->w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->(0<j ->w2n prev<=w2n len) ->YapA(memory s)arr p(w2n len)(j-1) ->(0<j ->memory s(arr+n2w(16*(j-1)))%w=Word(p+prev)%w) ->
evaluate(While YSG split_row,s)=(None,t) ->YapA(memory t)arr p(w2n len)(n-1) /\exists last,Ya t(strlit "prev")last /\(0<n ->w2n last<=w2n len) /\(0<n ->memory t(arr+n2w(16*(n-1)))%w=Word(p+last)%w).
Proof.
intros s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t j prev C A P L Fst Count I Pr Le Small Cap Fit Bound Old Open E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ye9z s j n I Count Le Small)in E.
destruct(N.ltb_spec j n)as[Next|Stop].
2:{ injection E as <-;replace n with j by lia;split;[exact Old|exists prev;auto]. }
cbn[ValWord negb]in E;change(bool_decide((n2w 1:word 64)=n2w 0))with false in E;cbn[negb]in E.
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(split_row,dec_clock s))as[[r|]u]eqn:Row.
- pose proof(YfQ split_row eq_refl _ _ _ Row)as Bad;destruct r;try discriminate E;contradiction.
- destruct(Ylhl(dec_clock s)u arr p len first prev j C A P L Fst Pr I Cap ltac:(lia)ltac:(lia)Old Open Row)as(Sizes & last & Prev & Last & OpenNext).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
assert(K:forall key w,QaP.framed key split_row=true ->Ya s key w ->Ya u key w)
by(intros key w Good V;unfold Ya;rewrite(QaP.Ybl _ _ Good _ _ _ Row Logic.I);exact V).
pose proof(YhS(strlit "i")split_row 1 eq_refl(dec_clock s)(n2w j)I)as Inc;rewrite Row,word_add_n2w in Inc.
exact(IH(clock u)ltac:(lia)u eq_refl t(j+1)last(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)
(K(strlit "arr")_ eq_refl A)(K(strlit "p")_ eq_refl P)(K(strlit "len")_ eq_refl L)(K(strlit "first")_ eq_refl Fst)(K(strlit "count")_ eq_refl Count)Inc Prev ltac:(lia)Small Cap Fit
(fun _=>Last)ltac:(replace(j+1-1)with j by lia;exact Sizes)ltac:(intros _;replace(j+1-1)with j by lia;exact OpenNext)E).
Qed.
End Qdk0.

Module Qdk1.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qa0 QaY Qae.
Import QapT Qabq Qdf.
Import QaJ QaC Qkk Qgk QbMV QbqJ QUp Qfr Qbd QaP Qg1 QaF.
Import QbWt.
Import QbFA QcUS Qdz Qd3.
Import Qak QaX Qdk0 Qbti Qbyy Qav.
Theorem Ylhu {F}(s t:state 64 F)arr p len first n ret:
code s=Yi ->Ya s(strlit "arr")arr ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->
w2n len<=2^32 ->w2n arr+16*n<=dimword 64 ->evaluate(Ya9R,s)=(Some(panSem.Return ret),t) ->
ret=Y9e arr n /\YapA(memory t)arr p(w2n len)n.
Proof.
intros C A P L Fst Count Small Cap Fit E;rewrite YcBZ in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(i & z & [= <-] & Init & ->).
destruct(returned_decl _ _ _ _ _ _ _ Init)as(v & fin & Read & Body & ->).
assert(V:eval(set_var(strlit "i")(ValWord(n2w 0))s)(loc "first")=Some(ValWord first))by(apply Yav;[discriminate|exact Fst]).
rewrite V in Read;injection Read as <-;lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in * end.
assert(K:forall key w,key<>strlit "i" ->key<>strlit "prev" ->Ya s key w ->Ya b key w)
by(intros;unfold b;apply Yav;[congruence|apply Yav;congruence]).
destruct(Qav.Ydl(While YSG split_row)_ _ _ _(fun st fin r X=>YfQ(While YSG split_row)eq_refl st fin _ X)Body)as(u & Loop & Tail).
assert(Ib:Ya b(strlit "i")(n2w 0))by(apply Yav;[discriminate|apply YaS]).
assert(Ab:Ya b(strlit "arr")arr)by(apply K;congruence || discriminate).
assert(Lb:Ya b(strlit "len")len)by(apply K;congruence || discriminate).
assert(Nb:Ya b(strlit "count")(n2w n))by(apply K;congruence || discriminate).
destruct(Ylg4 arr p len first n b u 0 first C Ab(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)
Lb(K(strlit "first")_ ltac:(discriminate)ltac:(discriminate)Fst)Nb Ib ltac:(apply YaS)
ltac:(lia)Small Cap Fit ltac:(lia)ltac:(intros j B;lia)ltac:(lia)Loop)as(Sizes & last & Prev & Bound & Open).
assert(Ku:forall key w,QaP.framed key(While YSG split_row)=true ->Ya b key w ->Ya u key w)
by(intros key w Good H;unfold Ya;rewrite(QaP.Ybl _ _ Good _ _ _ Loop Logic.I);exact H).
pose proof(Ku(strlit "arr")_ eq_refl Ab)as Au;pose proof(Ku(strlit "count")_ eq_refl Nb)as Nu;pose proof(Ku(strlit "len")_ eq_refl Lb)as Lu.
destruct(YcM _ _ _ _ _ _ Tail)as(y & Put & End).
pose proof(proj1(Ybi _ _ _ _ Put))as Ly.
assert(Ay:Ya y(strlit "arr")arr)by(unfold Ya;rewrite Ly;exact Au).
assert(Ny:Ya y(strlit "count")(n2w n))by(unfold Ya;rewrite Ly;exact Nu).
rewrite evaluate_eqn in End;cbn[Ycbs evaluate_body eval loc extra.OPT_MMAP]in End;rewrite Ay,Ny in End;cbn[option.OPTION_BIND option_map]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
split;[reflexivity|];change(YapA(memory y)arr p(w2n len)n);destruct(N.eq_dec n 0)as[->|Pos];[intros j B;lia|].
set(k:=n-1);assert(Eq:n=k+1)by(unfold k;lia);rewrite Eq in Nu.
rewrite Eq;apply(YfEH u y(strlit "count") "len" "prev" arr p k len last(w2n len));try assumption;try lia;try(apply Open;lia).
Qed.
End Qdk1.

Module Qdk2.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import QWk QaeF QU3 QbV7 QcUC Qcgt Qbti QbqJ QbFA Qbyy Qad Qbd QaS ProtectedGlobal QaX QUp QaC.
Import ast.
Import Qdk1 QbWt.
Theorem YhBs {F}(s t:state 64 F)hp p len first n ret:mapped s ->
Yo s hp ->w2n hp<=w2n Yy ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->w2n len<=2^32 ->
evaluate(YaEn,s)=(Some(panSem.Return ret),t) ->
ret=Y9e hp n /\YapA(memory t)hp p(w2n len)n /\YaG(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Fst Nw Small Cap E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & fin & Args & Look & Run & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nw in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(YdK en z _ val(proj1 M)eq_refl Run)as(arr & Ptr & Room & Limit & -> & _ & Gl)end.
change(Yo s arr)in Ptr;unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-;specialize(Room Hi).
change(w2n hp+w2n(n2w n*n2w 16:word 64)%w<=w2n(Yaa hp(n2w n*n2w 16)%w))in Room;rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by(change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Tail with evaluate(_,?st)=_=>set(b:=st)in * end;pose proof(YP _ _ _ _ Run M)as Mb.
assert(C:code b=Yi)by exact(proj1 Mb).
assert(K:forall k w,k<>strlit "arr" ->Ya s k w ->Ya b k w)by(intros k w Ne V;unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact V).
pose proof(w2n_lt(Yaa hp(n2w n*n2w 16)%w))as Dim;rewrite word_mul_n2w in Dim,Limit.
destruct(Ylhu b fin hp p len first n ret C(YaS _ _ _) (K(strlit "p")_ ltac:(discriminate)P)
(K(strlit "len")_ ltac:(discriminate)L)(K(strlit "first")_ ltac:(discriminate)Fst)(K(strlit "count")_ ltac:(discriminate)Nw)Small Cap ltac:(lia)Tail)as(Answer & Sizes).
split;[exact Answer|split;[exact Sizes|]].
exists(Yaa hp(n2w n*n2w 16)%w);split;[|rewrite word_mul_n2w;lia].
change(FLOOKUP(globals fin)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w n*n2w 16)%w))).
rewrite(ProtectedGlobal.globals_check_sound(strlit "heap_ptr")_(@Yvk F(strlit "heap_ptr")4)Ya9R eq_refl b fin _ C Tail).
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yaa hp(n2w n*n2w 16)%w)));rewrite Gl,FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma Ylg7 {F}(s t:state 64 F)hp p len ret:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->
evaluate(YabC,s)=(Some(panSem.Return ret),t) ->
exists n,n<1073741824 /\ret=Y9e hp n /\YapA(memory t)hp p(w2n len)n /\YaG(w2n hp+16*n)(globals t).
Proof.
intros M H Hi P L Cap E.
destruct(YaB(Ybzn YabC)YcB2 _ _ _ eq_refl E)as(u & Low & Decl).
destruct(YUU s u _(n2w 20)(proj1 M)Low)as(_ & ->).
destruct(returned_decl(strlit "first")One YdYw YbQA _ _ _ Decl)as(v & z & R & Body & ->).
destruct(installed_split_first F s v R)as(first & -> & FirstFit);set(b:=set_var(strlit "first")(ValWord first)s)in *.
destruct(YaB(Ybzn YbQA) (Dec(strlit "count")One YcB6 Ycbm)_ _ _ eq_refl Body)as(w & Checked & Counted).
destruct(YUU b w _(n2w 21)(proj1 M)Checked)as(_ & ->).
destruct(returned_decl _ _ _ _ _ _ _ Counted)as(v & fin & Count & More & ->).
assert(Fb:Ya b(strlit "first")first)by apply YaS.
cbn[YcB6 loc eval]in Count;rewrite Fb in Count;injection Count as <-.
set(cnt:=word_lsr first 2);set(c:=set_var(strlit "count")(ValWord cnt)b)in *.
destruct(YaB(Ybzn Ycbm)YaEn _ _ _ eq_refl More)as(y & Lim & Alloc).
destruct(YUU c y _(n2w 22)(proj1 M)Lim)as(_ & ->).
assert(Small:w2n cnt<1073741824)by(unfold cnt;rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in FirstFit;lia).
assert(K:forall k w,k<>strlit "count" ->k<>strlit "first" ->Ya s k w ->Ya c k w)by(intros;unfold c,b;apply Yav;[congruence|apply Yav;congruence]).
exists(w2n cnt);split;[exact Small|];exact(YhBs c fin hp p len first(w2n cnt)ret M H Hi
(K(strlit "p")_ ltac:(discriminate)ltac:(discriminate)P)(K(strlit "len")_ ltac:(discriminate)ltac:(discriminate)L)
ltac:(apply Yav;[discriminate|exact Fb])ltac:(rewrite n2w_w2n;apply YaS)Small Cap Alloc).
Qed.
Theorem Yjhx {F}(s t:state 64 F)hp p len ret:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n len<=2^32 ->
evaluate(YahT,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=Y9e arr n /\n<1073741824 /\YapA(memory t)arr p(w2n len)n /\(0<n ->arr=hp) /\YaG(w2n arr+16*n)(globals t).
Proof.
intros M H Hi P L Cap E;change(evaluate(Seq YaEo YabC,s)=(Some(panSem.Return ret),t))in E;
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:eval s(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(len=n2w 0)then n2w 1 else n2w 0)))by(cbn[loc eval];rewrite L;reflexivity).
rewrite(evaluate_eqn YaEo s)in E;change YaEo with(If(Cmp asm.Equal(loc "len")(panLang.Const(n2w 0)))
(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]))panLang.Skip)in E;cbn[evaluate_body]in E;rewrite G in E.
destruct(bool_decide(len=n2w 0)).
- change(match evaluate(panLang.Return(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0)]),s)with
|(None,u)=>evaluate(YabC,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval extra.OPT_MMAP option.OPTION_BIND option_map]in E;destruct(_<=?_)in E;[injection E as <- <-|discriminate].
exists(n2w 0),0;split;[reflexivity|];split;[lia|];split;[intros k B;lia|];split;[lia|exists hp;split;[exact H|change(0<=w2n hp<=w2n Yy);lia]].
- change(match evaluate(panLang.Skip,s)with |(None,u)=>evaluate(YabC,u)|(Some _ as r,u)=>(r,u)end=(Some(panSem.Return ret),t))in E.
rewrite(evaluate_eqn panLang.Skip s)in E;destruct(Ylg7 s t hp p len ret M H Hi P L Cap E)as(n & Small & Answer & Sizes & Heap).
exists hp,n;auto.
Qed.
End Qdk2.

Module Qdk3.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import Qa2J QVt Qa49 QeF QcCR QbV7 QWk QaeF QaS QJ Qad Qbti.
Import Qdk2 QbWt.
Lemma YlgN a b n m: n<1073741824 ->m<1073741824 ->Y9e a n=Y9e b m -> a=b /\n=m.
Proof. intros N M E;unfold Y9e in E;injection E as A B;rewrite !N.mod_small in B by(change(dimword 64)with 18446744073709551616;lia);auto. Qed.
Theorem Yj7l {F}(s t:state 64 F)hp p lo hi out:mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
Ya s(strlit "p")p ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")hi ->
w2n lo<=w2n hi ->w2n hi<=2^32 ->w2n YF<=w2n p ->w2n p+w2n hi+8<=w2n hp ->
evaluate(YakA,s)=(Some(panSem.Return out),t) ->
exists arr n(b last:state 64 F),n<1073741824 /\(Ybi1 b arr hp n /\YapA(memory b)arr(p+lo)%w(w2n hi-w2n lo)n) /\(0<n ->arr=hp) /\
YaG(w2n arr+16*n)(globals b) /\FLOOKUP(locals b)(strlit "txs")=Some(Y9e arr n) /\
(forall k,k<>strlit "txs" ->FLOOKUP(locals b)k=FLOOKUP(locals s)k) /\mapped b /\
(forall start,mapped start ->reached QG.entry_call start YakA s ->8<=w2n hp ->
YaFF s b hp) /\
evaluate(Yb58,b)=(Some(panSem.Return out),last) /\memory last=memory t /\globals last=globals t.
Proof.
intros M H Fit P L U Ord Cap LowRaw UpperRaw E;rewrite payload_split_instruction in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:QJ.entry_call s(strlit "ssz_split_var_list") [Yb6c;Yb6b;panLang.Const(n2w 9223372036854775807)]pc ls rt)by(exists vs;split;[exact Args|];split;[exact Look|];intro Zero;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Zero in E;discriminate E).
cbn[extra.OPT_MMAP Yb6c Yb6b loc eval]in Args;rewrite P,L,U in Args;injection Args as <-.
rewrite(proj1 M)in Look;destruct(YdLy _ _ _ _ _ _ Look)as[-> ->].
assert(B:w2n(hi-lo)%w<=2^32)by(rewrite(word_sub_w2n hi lo ltac:(apply WORD_LS;exact Ord));lia).
assert(Addr:w2n(p+(lo+n2w 0))%w=w2n p+w2n lo)by(rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n lo)at 1;apply Yq;pose proof(w2n_lt hp);lia).
assert(Size:w2n(hi-lo)%w=w2n hi-w2n lo)by(apply word_sub_w2n,WORD_LS;exact Ord).
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ygcq en z hp(p+(lo+n2w 0))%w(hi-lo)%w val M H Fit ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)B ltac:(lia)ltac:(lia)Call)as(arr & n & Ans & Small & Sizes & Where & Heap)end.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yjhx en z hp(p+(lo+n2w 0))%w(hi-lo)%w val M H Fit ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)ltac:(unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)B Call)as(arr2 & n2 & Ans2 & Sm2 & Spans & _)end.
destruct(YlgN _ _ _ _ Small Sm2(eq_trans(eq_sym Ans)Ans2))as[<- <-];subst val;rewrite(proj1 WORD_ADD_0),Size in Spans.

lazymatch type of Run with evaluate(_,?b)=_=>exists arr,n,b,last end.
split;[exact Small|];split;[exact(conj Sizes Spans)|];split;[exact Where|];split;[exact Heap|].
split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|];split;[intros k Ne;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|].
split;[exact(YP _ _ _ _ Call M)|].
split;[|auto].
intros start Ms At Low;rewrite payload_split_instruction in At.
lazymatch type of Call with evaluate(_,?st)=_=>assert(R:reached QG.entry_call start YahT st)by(eapply reached_child;[exact At|eapply bound_run;exact Entry]);
exact(YcpQ start st z _ hp Ms M R H ltac:(lia)Call)end.
Qed.
End Qdk3.

Module Qdk4.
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
Import Qak Qaa.
Import QN QT QU QaB QQ Qbc QSJ QSK QXD Qfk QCs Qat Qmo QZ Qc2 QbN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanw Qal2 Qaoz QxL Qx4 Qan QY QcJ Qg1 Qa0 QaY Qae.
Import QapT Qabq Qdf QaP.
Import QcC2 QeF QcC3 Qa49 Qa2J Qbav Qb1O Qfr Qad QaS Qbti.
Import QbWt Qdk3 QcC4.
Theorem YkOR {F}(s t:state 64 F)pl hp base lo wd bal len out:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->w2n pl+136<=w2n hp ->w2n YF<=w2n base ->w2n base+w2n wd+8<=w2n hp ->
Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->
Ya s(strlit "o_bal")bal ->Ya s(strlit "len")len ->w2n lo<=w2n wd ->w2n wd<=2^32 ->
evaluate(YakA,s)=(Some(panSem.Return out),t) ->
out=ValWord pl /\exists arr n top,memory t(pl+n2w 32)%w=Word arr /\memory t(pl+n2w 40)%w=Word(n2w n) /\
n<1073741824 /\(0<n ->arr=hp) /\Yo t top /\w2n arr+16*n<=w2n top<=w2n Yy /\YapA(memory t)arr(base+lo)%w(w2n wd-w2n lo)n.
Proof.
intros M H Fit Room Low Top P Base Lo W B L O Cap Run.
destruct(Yj7l s t hp base lo wd out M H Fit Base Lo W O Cap Low Top Run)
as(arr & n & b & last & Small & (Values & Spans) & Where & (top & Htop & Span) & Tx & Local & Mb & _ & Body & Mem & Gl).
assert(Dim:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Sep:0<n ->w2n pl+136<=w2n arr)by(intro Pos;rewrite Where by exact Pos;exact Room).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Local by discriminate;exact P).
destruct(YgCb b last pl arr hp n out Pb Tx Dim Sep ltac:(pose proof(w2n_lt top);lia)Values Body)
as(u & Ptr & Cnt & V & Pub & Lu & Gu & End).
assert(Inherit:forall k w,k<>strlit "txs" ->Ya s k w ->Ya u k w)by(intros k w Ne;unfold Ya;rewrite Lu,Local by exact Ne;auto).
pose proof(evaluate_code_invariant _ _ _ _ End)as C1;pose proof(evaluate_code_invariant _ _ _ _ Body)as C2.
assert(C:code u=Yi)by(rewrite <-C1,C2;exact(proj1 Mb)).
destruct(Yc1w u last pl len bal wd out C(Inherit(strlit "pl")pl ltac:(discriminate)P)(Inherit(strlit "len")len ltac:(discriminate)L)
(Inherit(strlit "o_bal")bal ltac:(discriminate)B)(Inherit(strlit "o_wd")wd ltac:(discriminate)W)Dim End)as(Out & G & _ & _ & Keep).
split;[exact Out|exists arr,n,top;rewrite <-Mem].
split;[rewrite Keep;[exact Ptr|left;rewrite Yq by lia;lia]|split;[rewrite Keep;[exact Cnt|left;rewrite Yq by lia;lia]|]].
split;[exact Small|split;[exact Where|split;[unfold Yo;rewrite <-Gl,G,Gu;exact Htop|split;[exact Span|]]]].
destruct(N.eq_dec n 0)as[->|Pos];[intros j J;lia|].
apply(YlBq b last arr(base+lo)%w(w2n wd-w2n lo)n ltac:(pose proof(w2n_lt top);lia));[|exact Spans].
intros a A Z;rewrite Keep;[apply Pub;intro Eq;subst a;rewrite Yq in A by lia;specialize(Sep ltac:(lia));lia|right;specialize(Sep ltac:(lia));lia].
Qed.
End Qdk4.

Module QaKv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat Qc7 QaC QaM Qgk QaJ Qc2 QaF Qbd QaP Qid Qak QacT Qa1H.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbbL QaHl QVk Qbav Qa49.
Import QaX Qav Qcl.
Import QaJD QaIF Qg1 QaBP Q8l.
Import Qabo Qbtj QaNN QJ Qaa.
Import QbqK QaB Qbe QfI Qag QQ.
Import QbB7 QbB8 Qad Qae QawY QU3 Qkk Qa2J QG.
Import lemmas.
Import Qfr Qan QbB9 QcUQ QeF Qgc.
Import QbWt QcC4 Qdk4.
Definition Yajp {F}(s:state 64 F)arr n(pl:word 64):=forall j,j<n ->exists ptr len,
memory s(arr+n2w(16*j))%w=Word ptr /\memory s(YpN arr j)=Word len /\
w2n YF<=w2n ptr /\w2n ptr+w2n len+8<=w2n pl.
Definition YJI {F}(s:state 64 F)pl(hp:word 64):=w2n pl+136<=w2n hp /\exists arr n,
memory s(pl+n2w 32)%w=Word arr /\memory s(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\
(0<n ->w2n pl+136<=w2n arr) /\w2n arr+16*n<=w2n hp /\Yajp s arr n pl.
Lemma YWY {F}(s t:state 64 F)pl hp next:
YJI s pl hp ->w2n hp<=w2n next ->
(forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->YJI t pl next.
Proof.
intros(Room & arr & n & P & L & Bound & After & Size & V)Grow W;split;[lia|exists arr,n].
rewrite !W by(rewrite Yq;pose proof(w2n_lt hp);lia);split;[exact P|split;[exact L|split;[exact Bound|split;[exact After|split;[lia|]]]]].
intros j J;destruct(V j J)as(ptr & len & A & B & Good);exists ptr,len;specialize(After ltac:(lia));unfold YpN in *.
rewrite !W by(rewrite Yq;pose proof(w2n_lt hp);lia);exact(conj A(conj B Good)).
Qed.
Definition Yim1 {F}(t:state 64 F)pl out:=exists top,Yo t top /\w2n top<=w2n Yy /\out=ValWord pl /\YJI t pl top.
Theorem Yh0v {F}(start s t:state 64 F)hp pl base extra lo wd bal len out:
mapped start ->mapped s ->reached QG.entry_call start YaJc s ->Yo s hp ->w2n hp<=w2n Yy ->
w2n YF<=w2n base ->w2n base+w2n len+8<=w2n pl ->w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->
Ya s(strlit "o_extra")extra ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->
Ya s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->
evaluate(YaJc,s)=(Some(panSem.Return out),t) ->Yim1 t pl out.
Proof.
intros Ms M Site H Hi Low Upper Room P Base X Lo W B L A C D Cap E.
destruct(YaB YdmH _ _ _ _ eq_refl E)as(u & Check & Stores).
destruct(YUU s u _(n2w 51)(proj1 M)Check)as(_ & ->).
destruct(YcM _ _ _ _ _ _ Stores)as(b & Ptr & Next).
destruct(YcM _ _ _ _ _ _ Next)as(z & Count & Run).
destruct(Ybi _ _ _ _ Ptr)as(Lb & Gb);destruct(Ybi _ _ _ _ Count)as(Lz & Gz).
assert(T:forall k w,Ya s k w ->Ya z k w)by(intros k w;unfold Ya;rewrite Lz,Lb;auto).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Lb;exact P).
assert(V:eval b(Op Sub[loc "o_txs";loc "o_extra"])=Some(ValWord(lo-extra)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Lb,Lo,X;reflexivity).
destruct(YbE b z _ _ _ _(Ybc b _ _(n2w 24)Pb)V Count)as(_ & Written & _).
assert(R:reached QG.entry_call start YakA z).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Check)]|exact(seq_right_run _ _ _ _ Ptr)]|exact(seq_right_run _ _ _ _ Count)]. }
destruct(YkOR z t pl hp base lo wd bal len out(YP _ _ _ _ Count(YP _ _ _ _ Ptr M))ltac:(unfold Yo;rewrite Gz,Gb;exact H)Hi Room Low ltac:(lia) (T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L)C ltac:(lia)Run)as(Out & arr & n & top & Pa & Nn & Bound & Where & Ht & Span & Values).
assert(Grow:w2n hp<=w2n top).
{ pose proof(Ye9D(w2n hp)z t _(YP _ _ _ _ Count(YP _ _ _ _ Ptr M))ltac:(exists hp;split;[unfold Yo;rewrite Gz,Gb;exact H|lia])Run Logic.I)as(fin & Hf & FitF).
unfold Yo in Ht;rewrite Ht in Hf;injection Hf as <-;lia. }
exists top;split;[exact Ht|split;[lia|split;[exact Out|split;[lia|exists arr,n]]]].
split;[exact Pa|split;[exact Nn|split;[exact Bound|split;[intros Pos;rewrite Where by exact Pos;lia|split;[lia|]]]]].
assert(Start:w2n(base+lo)%w=w2n base+w2n lo)by(rewrite <-(n2w_w2n lo)at 1;apply Yq;pose proof(w2n_lt pl);lia).
intros j J;destruct(YlBp t arr(base+lo)%w(w2n wd-w2n lo)n j pl Values J ltac:(rewrite Start;lia))as(ptr & bytes & PtrCell & LenCell & Bounds).
exists ptr,bytes;split;[exact PtrCell|split;[exact LenCell|]];rewrite Start in Bounds;lia.
Qed.
End QaKv.

Module Qa6E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat Qc7 QaC QaM Qgk QaJ Qc2 QaF Qbd QaP Qid Qak QacT Qa1H.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbbL QaHl QVk Qbav Qa49.
Import QaX Qav Qcl.
Import QaJD QaIF Qg1 QaBP Q8l.
Import Qabo Qbtj QaNN QJ Qaa.
Import QbqK QaB Qbe QfI Qag QQ.
Import QbB7 QbB8 Qad Qae QawY QU3 Qkk Qa2J QG.
Import lemmas.
Import Qfr Qan QbB9 QcUQ QeF Qgc.
Import QaKv.
Definition Yj7r(mem:word 64->word_lab 64)arr hp n:=forall j,j<n ->exists ptr len,
mem(arr+n2w(16*j))%w=Word ptr /\mem(YpN arr j)=Word len /\Qfh.YuY hp ptr len.
Record payload_row_evidence(mem:word 64->word_lab 64)arr hp n(pl:word 64) : Prop := {
payload_row_values :> Yj7r mem arr hp n;
payload_row_bounds : forall j,j<n ->exists ptr len,mem(arr+n2w(16*j))%w=Word ptr /\mem(YpN arr j)=Word len /\w2n YF<=w2n ptr /\w2n ptr+w2n len+8<=w2n pl
}.
Definition Y7B {F}(s:state 64 F)pl hp:=w2n pl+136<=w2n hp /\exists arr n,
memory s(pl+n2w 32)%w=Word arr /\memory s(pl+n2w 40)%w=Word(n2w n) /\n<1073741824 /\
(0<n ->w2n pl+136<=w2n arr) /\w2n arr+16*n<=w2n hp /\payload_row_evidence(memory s)arr hp n pl.
Lemma Yay5 {F}(s t:state 64 F)pl hp next:
Y7B s pl hp ->w2n hp<=w2n next ->
(forall a,w2n pl<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Y7B t pl next.
Proof.
intros(Room & arr & n & P & L & Bound & After & Size & V)Grow W;split;[lia|exists arr,n].
rewrite !W by(rewrite Yq;pose proof(w2n_lt hp);lia);split;[exact P|split;[exact L|split;[exact Bound|split;[exact After|split;[lia|]]]]].
destruct V as[V Ranges];constructor.
2:{ intros j J;destruct(Ranges j J)as(ptr & len & A & B & Good);exists ptr,len;specialize(After ltac:(lia));unfold YpN in *;rewrite !W by(rewrite Yq;pose proof(w2n_lt hp);lia);auto. }
intros j J;destruct(V j J)as(ptr & len & A & B & Good);exists ptr,len;specialize(After ltac:(lia));unfold YpN in *.
rewrite !W by(rewrite Yq;pose proof(w2n_lt hp);lia);exact(conj A(conj B(YbsR hp next ptr len Grow Good))).
Qed.
Definition YemO {F}(t:state 64 F)pl out:=exists top,Yo t top /\w2n top<=w2n Yy /\out=ValWord pl /\Y7B t pl top.
Theorem YhZz {F}(start s t:state 64 F)hp pl base extra lo wd bal len out:
mapped start ->mapped s ->reached QG.entry_call start YaJc s ->Yo s hp ->w2n hp<=w2n Yy ->
w2n YF<=w2n base ->w2n base+w2n len+8<=w2n pl ->w2n pl+136<=w2n hp ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->
Ya s(strlit "o_extra")extra ->Ya s(strlit "o_txs")lo ->Ya s(strlit "o_wd")wd ->Ya s(strlit "o_bal")bal ->
Ya s(strlit "len")len ->w2n extra<=w2n lo ->w2n lo<=w2n wd ->w2n wd<=w2n bal<=w2n len ->w2n len<=2^32 ->
evaluate(YaJc,s)=(Some(panSem.Return out),t) ->YemO t pl out.
Proof.
intros Ms M Site H Hi Low Upper Room P Base X Lo W B L A C D Cap E.
destruct(YaB YdmH _ _ _ _ eq_refl E)as(u & Check & Stores).
destruct(YUU s u _(n2w 51)(proj1 M)Check)as(_ & ->).
destruct(YcM _ _ _ _ _ _ Stores)as(b & Ptr & Next).
destruct(YcM _ _ _ _ _ _ Next)as(z & Count & Run).
destruct(Ybi _ _ _ _ Ptr)as(Lb & Gb);destruct(Ybi _ _ _ _ Count)as(Lz & Gz).
assert(T:forall k w,Ya s k w ->Ya z k w)by(intros k w;unfold Ya;rewrite Lz,Lb;auto).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite Lb;exact P).
assert(V:eval b(Op Sub[loc "o_txs";loc "o_extra"])=Some(ValWord(lo-extra)%w))by(cbn[eval loc extra.OPT_MMAP];rewrite Lb,Lo,X;reflexivity).
destruct(YbE b z _ _ _ _(Ybc b _ _(n2w 24)Pb)V Count)as(_ & Written & _).
assert(R:reached QG.entry_call start YakA z).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Check)]|exact(seq_right_run _ _ _ _ Ptr)]|exact(seq_right_run _ _ _ _ Count)]. }
destruct(YkOQ z t pl hp base lo wd bal len out(YP _ _ _ _ Count(YP _ _ _ _ Ptr M))ltac:(unfold Yo;rewrite Gz,Gb;exact H)Hi Room Low ltac:(lia) (T _ _ P)(T _ _ Base)(T _ _ Lo)(T _ _ W)(T _ _ B)(T _ _ L)C ltac:(lia)Run)as(Out & arr & n & top & Pa & Nn & Bound & Where & Ht & Span & Values).
assert(Grow:w2n hp<=w2n top).
{ pose proof(Ye9D(w2n hp)z t _(YP _ _ _ _ Count(YP _ _ _ _ Ptr M))ltac:(exists hp;split;[unfold Yo;rewrite Gz,Gb;exact H|lia])Run Logic.I)as(fin & Hf & FitF).
unfold Yo in Ht;rewrite Ht in Hf;injection Hf as <-;lia. }
exists top;split;[exact Ht|split;[lia|split;[exact Out|split;[lia|exists arr,n]]]].
split;[exact Pa|split;[exact Nn|split;[exact Bound|split;[intros Pos;rewrite Where by exact Pos;lia|split;[lia|]]]]].
constructor.
2:{ destruct(Yh0v start s t hp pl base extra lo wd bal len out Ms M Site H Hi Low Upper Room P Base X Lo W B L A C D Cap E)as(top2 & H2 & _ & _ & _ & arr2 & n2 & P2 & N2 & B2 & _ & _ & Ranges).
rewrite Pa in P2;injection P2 as <-;rewrite Nn in N2;injection N2 as Eq;rewrite !N.mod_small in Eq by(change(dimword 64)with 18446744073709551616;lia);subst n2;exact Ranges. }
intros j J;destruct(Values j J)as(ptr & vl & A0 & L0 & V0);exists ptr,vl;exact(conj A0(conj L0(YbsR hp top ptr vl Grow V0))).
Qed.
End Qa6E.

Module Qdk5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat Qc7 QaC QaM Qgk QaJ Qc2 QaF Qbd QaP Qid Qak QacT Qa1H.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbbL QaHl QVk Qbav Qa49.
Import QaX Qav Qcl.
Import QaJD QaIF Qg1 QaBP Q8l.
Import Qabo Qbtj QaNN QJ Qaa.
Import QbqK QaB Qbe QfI Qag QQ.
Import QbB7 QbB8 Qad Qae QawY QU3 Qkk Qa2J QG.
Import lemmas.
Import QbB9.
Import QbM0 QeK.
Import QbWe Qa6E Qan.
Definition YbXM keys(p:prog 64):=forall F(start s t:state 64 F)hp scratch pl base len out,
mapped start ->mapped s ->reached QG.entry_call start p s ->Yo s hp ->w2n hp<=w2n Yy ->
w2n YF<=w2n base ->w2n base+w2n len+8<=w2n pl ->w2n pl+136<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<dimword 64 ->Ya s(strlit "pl")pl ->Ya s(strlit "p")base ->Ya s(strlit "len")len ->
w2n len<=2^32 ->Yb4I s keys ->evaluate(p,s)=(Some(panSem.Return out),t) ->YemO t pl out.
Lemma Yir4:YbXM YaXX Yb57.
Proof.
intros F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap Vars E.
set(v:=payload_word s);pose proof(YeXk s YaXX Vars)as Ready.
destruct(YeWe start s t _ scratch len v out M Site Sc L Ready Fit E)
as(u & R & Mu & Loc & Gl & A & B & C & D & Run).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
refine(YhZz start u t hp pl base(v "o_extra")(v "o_txs")(v "o_wd")(v "o_bal")len out Ms Mu R
ltac:(unfold Yo;rewrite Gl;exact H)Hi Low Bound Room(T _ _ P)(T _ _ Base)_ _ _ _(T _ _ L)A B(conj C D)Cap Run);
apply T,Ready;cbn;auto.
Qed.
Lemma Yimb keys key op args p:
strlit key<>strlit "pl" ->strlit key<>strlit "p" ->strlit key<>strlit "len" ->
YbXM(key::keys)p ->YbXM keys(Dec(strlit key)One(Op op args)p).
Proof.
intros Npl Np Nlen Inner F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap Vars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v & last & V & Tail & ->);destruct(Yxb _ _ _ _ V)as(w & ->).
set(b:=set_var(strlit key)(ValWord w)s)in *.
assert(R:reached QG.entry_call start p b)by(eapply reached_child;[exact Site|eapply dec_run;[exact V|reflexivity]]).
assert(New:Yb4I b(key::keys)).
{ intros nm[<-|K];[exists w;apply YaS|];destruct(decide(key=nm))as[->|Ne];[exists w;apply YaS|].
destruct(Vars nm K)as(old & W);exists old;apply Yav;[intro Eq;injection Eq;congruence|exact W]. }
exact(Inner F start b last hp scratch pl base len out Ms M R H Hi Low Bound Room Sc Fit
(Yav _ _ _ _ _ Npl P)(Yav _ _ _ _ _ Np Base)(Yav _ _ _ _ _ Nlen L)Cap New Tail).
Qed.
Theorem YhNV:YbXM[]YeQB.
Proof.
do 4(apply Yimb;[discriminate|discriminate|discriminate|]).
intros F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap Vars E.
apply(Yir4 F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap);[|exact E].
intros k K;apply Vars;cbn[YaXX List.In]in *;tauto.
Qed.
Lemma YfOQ a e p:YbXM[]p ->YbXM[](Seq(panLang.Store a e)p).
Proof.
intros Inner F start s t hp scratch pl base len out Ms M Site H Hi Low Bound Room Sc Fit P Base L Cap _ E.
destruct(YcM _ _ _ _ _ _ E)as(u & Put & Run);destruct(Ybi _ _ _ _ Put)as(Loc & Gl).
assert(R:reached QG.entry_call start p u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Put)]).
assert(T:forall k w,Ya s k w ->Ya u k w)by(intros k w;unfold Ya;rewrite Loc;auto).
exact(Inner F start u t hp scratch pl base len out Ms(YP _ _ _ _ Put M)R ltac:(unfold Yo;rewrite Gl;exact H)
Hi Low Bound Room ltac:(rewrite Gl;exact Sc)Fit(T _ _ P)(T _ _ Base)(T _ _ L)Cap ltac:(intros k Bad;contradiction)Run).
Qed.
Lemma Yir6:YbXM[]Ycvp.
Proof. apply YfOQ,YfOQ,YhNV. Qed.
Theorem Yjhg {F}(start s t:state 64 F)hp scratch base len out:
mapped start ->mapped s ->reached QG.entry_call start YaCX s ->Yo s hp ->w2n hp<=w2n Yy ->
w2n YF<=w2n base ->w2n base+w2n len+8<=w2n hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<dimword 64 ->
Ya s(strlit "p")base ->Ya s(strlit "len")len ->w2n len<=2^32 ->
evaluate(YaCX,s)=(Some(panSem.Return out),t) ->YemO t hp out.
Proof.
intros Ms M Site H Hi Low Bound Sc Fit P L Cap E.
destruct(YaB YeQy Yb54 _ _ _ eq_refl E)as(u & Guard & Alloc).
destruct(YUU s u _(n2w 50)(proj1 M)Guard)as(_ & ->).
assert(R:reached QG.entry_call start Yb54 s)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Guard)]).
destruct(Ya8 _ _ _ _ _ _ _ _ Alloc)as(vs & pc & ls & rt & val & z & last & Args & Look & Call & Run & ->).
assert(Entry:QJ.entry_call s(strlit "alloc")[panLang.Const(n2w 136)]pc ls rt).
{ exists vs;split;[exact Args|];split;[exact Look|];exact(YaoT _ _ _ _ _ _ _ _ Alloc). }
injection Args as <-;unfold lookup_code in Look;rewrite(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as Pc Ls Rt;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdK en z(n2w 136)val(proj1 M)eq_refl Call)as(ptr & Hp & Room & Limit & -> & _ & Gl)end.
change(Yo s ptr)in Hp;unfold Yo in H,Hp;rewrite H in Hp;injection Hp as <-.
set(top:=Yaa hp(n2w 136));set(b:=set_var(strlit "pl")(ValWord hp)(set_locals(locals s)z)).
assert(Rb:reached QG.entry_call start Ycvp b)by(eapply reached_child;[exact R|eapply continuation_run;[exact Entry|exact Call|reflexivity|reflexivity]]).
assert(G:globals b=globals s |+ (strlit "heap_ptr",ValWord top))by exact Gl.
apply(Yir6 F start b last top scratch hp base len out Ms(YP _ _ _ _ Call M)Rb);
[unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity|exact Limit|exact Low|exact Bound|exact(Room Hi)|rewrite G,FLOOKUP_UPDATE;exact Sc|exact Fit|
apply YaS|apply Yav;[discriminate|exact P]|apply Yav;[discriminate|exact L]|exact Cap|intros k Bad;contradiction|exact Run].
Qed.
End Qdk5.

Module Qdk6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat Qc7 QaC QaM Qgk QaJ Qc2 QaF Qbd QaP Qid Qak QacT Qa1H.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbbL QaHl QVk Qbav Qa49.
Import QaX Qav Qcl.
Import QaJD QaIF Qg1 QaBP Q8l.
Import Qabo Qbtj QaNN QJ Qaa.
Import QbqK QaB Qbe QfI Qag QQ.
Import QbB7 QbB8 Qad Qae QawY QU3 Qkk Qa2J QG.
Import lemmas.
Import QbB9.
Import QbM0 QeK.
Import QbWe QbWf QahB QEE QbIU Qab Qa2 Qah ProtectedGlobal.
Import Qb1P Qdk5 Qa6E Qan.
Theorem Yjfg {F}(start s t:state 64 F)si pl scratch raw n ret:
mapped start ->reached QG.entry_call start YUI s ->
Ya s(strlit "si")si ->Yo s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->w2n YF<=w2n raw ->w2n raw+w2n n+8<=w2n pl ->
extra.OPT_MMAP(eval s)YadM=Some[ValWord raw;ValWord n] ->evaluate(YUI,s)=(Some(panSem.Return ret),t) ->
exists u last hp,reached QG.entry_call start Yagf u /\evaluate(Yagf,u)=(Some(panSem.Return ret),last) /\
memory t=memory last /\globals t=globals last /\Yo u hp /\w2n hp<=w2n Yy /\Ya u(strlit "si")si /\
FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch) /\memory u si=panSem.Word pl /\Y7B u pl hp /\
(forall k,k<>strlit "pl" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
Proof.
intros M Site Si H Sc Low Room Hi Cap Raw FitRaw A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yry _ _ _ _ _ _ _ _ _ _ Site E)as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Sh & Cont & Body & ->).
rewrite A in Args;injection Args as <-.
rewrite(proj1 Ms)in Look;destruct(YcUr _ _ _ _ _ Look)as[-> ->].
assert(Before:w2n(Yal9 pl)+32=w2n pl)by(apply YbUv;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(Yjhg start entry z pl scratch raw n val M Ms Visit H Hi Raw FitRaw Sc
ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap Call)as(hp & Hz & Bound & -> & Layout).
destruct(YcM _ _ _ _ _ _ Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b)in * end.
assert(Sib:Ya inst(strlit "si")si)by(apply Yav;[discriminate|exact Si]).
pose proof(Ybc inst(strlit "si")si(n2w 0)Sib)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbE inst u _(loc "pl")si pl Dest(YaS _ _ _)Put)as(_ & W & Rest).
destruct(Ybi _ _ _ _ Put)as(Loc & G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbD(strlit "ssz_offs")_(Ybw(strlit "ssz_offs")6)YaCX eq_refl entry z _(proj1 Ms)Call);exact Sc. }
exists u,last,hp;split;[eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]|];split;[exact Tail|].
split;[reflexivity|];split;[reflexivity|];split;[unfold Yo;rewrite G;exact Hz|];split;[exact Bound|].
split;[unfold Ya;rewrite Loc;exact Sib|];split;[rewrite G;exact Sz|];split;[exact W|].
split;[apply(Yay5 z u pl hp hp Layout ltac:(lia));intros a Above _;apply Rest;intro Eq;apply(f_equal w2n)in Eq;lia|].
intros k Diff;rewrite Loc;unfold inst;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.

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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Import QaX Qad Qae Qfr QawY QbWf Qb1P QahB QbIU QbkT QbkS QaS QbP Qa1I QdK Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YkOl {F}(start s t:state 64 F)si pl scratch raw n ret:
mapped start ->reached QG.entry_call start YUI s ->
Ya s(strlit "si")si ->Yo s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->w2n YF<=w2n raw ->w2n raw+w2n n+8<=w2n pl ->
extra.OPT_MMAP(eval s)YadM=Some[ValWord raw;ValWord n] ->evaluate(YUI,s)=(Some(panSem.Return ret),t) ->
exists fin,Yo t fin /\w2n fin<=w2n Yy /\ret=ValWord si /\memory t si=panSem.Word pl /\Y7B t pl fin.
Proof.
intros M Site Si H Sc Low Room Hi Cap Raw FitRaw A E.
destruct(Yjfg start s t si pl scratch raw n ret M Site Si H Sc Low Room Hi Cap Raw FitRaw A E)
as(u & last & hp & At & Run & Mem & Gl & Hu & Bound & Siu & Su & Word & Layout & _).
pose proof(path_mapped _ _ _ _ M At)as Mu.
assert(Floor:YaG(w2n hp)(globals last)).
{ exact(Yp8 _(Ytr(w2n hp))_(decoder_heap_sound(w2n hp))Yagf ltac:(vm_compute;reflexivity)
u last _ Mu ltac:(exists hp;split;[exact Hu|lia])Run Logic.I). }
destruct Floor as(fin & Hfin & Order).
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(a=si \/w2n si+96<=w2n a) ->memory last a=memory u a).
{ intros a Lo Fit Where;apply(YcpG F start u last si a scratch ret M At);[|pose proof(w2n_lt pl);lia|exact Lo|destruct Where as[->|];[left;lia|right;assumption]|exact Run].
split;[exact Siu|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;auto]. }
pose proof(proj1 Layout)as PlRoom.
exists fin;split;[unfold Yo;rewrite Gl;exact Hfin|];split;[lia|];split;[exact(YeA8 start u last si ret At Siu Run)|].
split;[rewrite Mem,Keep;[exact Word|exact Low|lia|left;reflexivity]|].
apply(Yay5 u t pl hp fin Layout ltac:(lia)).
intros a Above Fit;rewrite Mem;apply Keep;[lia|exact Fit|right;lia].
Qed.
End Qdk6.

Module Qdk7.
Import QahB Qabq.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import Qdk6 Qa6E QZ Qan.
Theorem Ylkn {F}(start s t:state 64 F)scratch si p len(limit:word 64)ret:
mapped start ->reached QG.entry_call start YayG s ->Yo s si ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n YF<=w2n p ->w2n limit<=w2n si ->w2n si<=w2n Yy ->
Ya s(strlit "p")p ->Ya s(strlit "len")len ->w2n p+w2n len<=w2n limit ->w2n limit<=2^32 ->
evaluate(YayG,s)=(Some(panSem.Return ret),t) ->
exists fin,Yo t fin /\w2n fin<=w2n Yy /\ret=ValWord si /\memory t si=Word(Yaa si(n2w 96)) /\Y7B t(Yaa si(n2w 96))fin.
Proof.
intros M Site H Sc Gap Low Lim Hi P L Fit Cap E.
destruct(YeNK start s t scratch p len si limit ret M Site Sc H P L Fit E)
as(u & R1 & E1 & G1 & P1 & L1 & Fit1).
destruct(Ygwx start u t scratch(p+n2w 2)%w(len-n2w 2)%w si limit ret M R1 ltac:(rewrite G1;exact Sc)
ltac:(unfold Yo;rewrite G1;exact H)P1 L1 Gap Hi Fit1 E1)
as(a & t2 & wit & R2 & E2 & D2 & G2 & Pa & O & W & Fit2).
destruct(YfpT start a t2 scratch(p+n2w 2)%w wit si ret M R2 ltac:(rewrite G2,G1;exact Sc)
ltac:(unfold Yo;rewrite G2,G1;exact H)Pa O W Gap Hi E2)
as(b & t3 & R3 & E3 & D3 & G3 & Room & Top & Sib & Np & NL).
destruct(YgB3 start b t3 si((p+n2w 2)+n2w 16)%w(wit-n2w 16)%w ret R3 Sib Np NL E3)
as(o & t4 & lo & vh & rq & R4 & E4 & D4 & G4 & Sio & Npo & NLo & Lo & Vh & Rq).
assert(So:FLOOKUP(globals o)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G4,G3,FLOOKUP_UPDATE,G2,G1;exact Sc).
destruct(YfCv start o t4 scratch lo vh rq(wit-n2w 16)%w ret M R4 So
ltac:(pose proof(w2n_lt si);lia)Lo Vh Rq NLo E4)as(c & R5 & E5 & L5 & G5 & A & B & C).
assert(K:forall k w,Ya o k w ->Ya c k w)by(intros k w;unfold Ya;rewrite L5;auto).
set(pl:=Yaa si(n2w 96))in *.
set(np:=((p+n2w 2)+n2w 16)%w)in *;set(raw:=(np+lo)%w);set(bytes:=(vh-lo)%w).
assert(Wnp:w2n np=w2n p+18).
{ unfold np;rewrite !Yq;change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia. }
assert(Wraw:w2n raw=w2n np+w2n lo).
{ unfold raw;rewrite <-(n2w_w2n lo)at 1;apply Yq;pose proof(w2n_lt limit);lia. }
assert(Wlen:w2n bytes=w2n vh-w2n lo)by(unfold bytes;rewrite word_sub_w2n by(apply WORD_LS;lia);reflexivity).
assert(Args:extra.OPT_MMAP(eval c)YadM=Some[ValWord raw;ValWord bytes]).
{ cbn[YadM extra.OPT_MMAP loc eval];rewrite(K _ _ Npo),(K _ _ Lo),(K _ _ Vh);unfold raw,bytes;change(Some[ValWord(np+(lo+n2w 0))%w;ValWord(vh-lo)%w]=Some[ValWord(np+lo)%w;ValWord(vh-lo)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YkOl start c t4 si pl scratch raw bytes ret M R5(K _ _ Sio)
ltac:(unfold Yo;rewrite G5,G4,G3,FLOOKUP_UPDATE;reflexivity)ltac:(rewrite G5;exact So)Gap Room Top ltac:(lia)ltac:(lia)ltac:(lia)Args E5)as(fin & Hp & CapF & Out & Ptr & Layout).
pose proof(eq_trans D2(eq_trans D3 D4))as Final;assert(Mem:memory t=memory t4)by exact(f_equal fst Final).
exists fin;split;[unfold Yo;rewrite(f_equal snd Final:globals t=globals t4);exact Hp|split;[exact CapF|split;[exact Out|split;[rewrite Mem;exact Ptr|]]]].
apply(Yay5 t4 t pl fin fin Layout(N.le_refl _));intros;rewrite Mem;reflexivity.
Qed.
End Qdk7.

Module Qdk8.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qdk7 Qa6E Qan.
Theorem Yi67 input(start s t:state 64 HostMemory)base scratch ret:
mapped start ->reached QG.entry_call start YXM s ->Yo s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n YF<=w2n base ->w2n base<=w2n Yy ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(YXM,s)=(Some(panSem.Return ret),t) ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
exists fin,Yo t fin /\w2n fin<=w2n Yy /\ret=ValWord si /\memory t si=Word(Yaa si(n2w 96)) /\Y7B t(Yaa si(n2w 96))fin.
Proof.
intros M R Hp Sc Low Frontier Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yry _ _ _ _ _ _ _ _ _ _ R E)as(vs & pc & ls & sh & val & z & last & Args & Look & Visit & Call & _ & Cont & Body & ->).
injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yb1r input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> & Size & Hnew & Space & Limit & Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in * end.
assert(Cb:code b=Yi)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(YaDP _ _ _ _ _ Body)as(args & pc2 & ls2 & sh2 & end_ & Args2 & Look2 & Run & Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Ylkn start en end_ scratch si base(n2w(LENGTH input))si ret M EndR Hnew
(eq_trans Snew Sc)ltac:(lia)Frontier(N.le_refl _)Limit eq_refl eq_refl ltac:(unfold Yyj in Space;lia)ltac:(change(w2n Yy)with 2952790016 in Limit;lia)Run)
as(fin & HpFin & Bound & Out & Obj & Layout)end.
exists fin;split;[change(Yo last fin);unfold Yo;rewrite(f_equal snd Mem:globals last=globals end_);exact HpFin|].
assert(W:memory last=memory end_)by exact(f_equal fst Mem).
split;[exact Bound|split;[exact Out|split;[change(memory last si=Word(Yaa si(n2w 96)));rewrite W;exact Obj|]]].
apply(Yay5 end_ last(Yaa si(n2w 96))fin fin Layout(N.le_refl _));intros;rewrite W;reflexivity.
Qed.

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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Theorem YiY4 input(start s t:state 64 HostMemory)base scratch ret:
mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yo s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n YF<=w2n base ->w2n base<=w2n Yy ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
exists fin,Yo t fin /\w2n fin<=w2n Yy /\ret=ValWord si /\(memory t si=Word(Yaa si(n2w 96)) /\Y7B t(Yaa si(n2w 96))fin).
Proof.
intros M R Hp Sc Gap Low Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaB Y6e YXM s t ret eq_refl E)as(a & Pre & Tail).
assert(Ra:reached QG.entry_call start YXM a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yb0V(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa & Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_ & Shared & _).
exact(Yi67 input start a t base scratch ret M Ra ltac:(unfold Yo;rewrite(YaOB s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(YaOB s a _(proj1 Ms)Pre);exact Sc)Gap Low Fit Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem YjBd input(start s t:state 64 HostMemory)base scratch:
mapped start ->reached QG.entry_call start Ygc s ->Yo s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n YF<=w2n base ->w2n base<=w2n Yy ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(Ygc,s)=(None,t) ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
exists fin,Yo t fin /\w2n fin<=w2n Yy /\Ya t(strlit "si")si /\(memory t si=Word(Yaa si(n2w 96)) /\Y7B t(Yaa si(n2w 96))fin).
Proof.
intros M Site Hp Sc Gap Low Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold Ygc in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption || reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Ybsz L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>destruct(YiY4 input start en u base scratch rv M At Hp Sc Gap Low Fit Al O H Dom Run)as(fin & Hz & Bound & Eq & Layout);subst rv end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as <-|discriminate E].
exists fin;split;[exact Hz|];split;[exact Bound|];split;[apply YaS|exact Layout].
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
exfalso;eapply(Y5r YaGx);[reflexivity|exact E].
Qed.
End Qdk8.

Module Qcgw.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import Qdj QDv Qan QbY.
Import Qf1 QyT QkR Qpw.
Import QbIY.
Import QbWp QahC.
Example input_key_checks:
List.forallb(YaE YL9 YFF)(functions guestAst)=true /\
List.forallb(YaE YL9 writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YbbF {F} a b(s u:state 64 F)p:code s=Yi ->excludes_site YL9 YFF a=true ->
YL9 p=true ->reached(Seq a b)s p u ->exists t,evaluate(a,s)=(None,t) /\reached b t p u.
Proof.
intros C A Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaT _ _(proj1 input_key_checks)_ _ _ _ C A Rest);congruence|eauto].
Qed.
Theorem Yjfk {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->YL9 p=true ->reached QG.entry_call start p u ->
exists out,w2n YF<=w2n out /\FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord out) /\
FLOOKUP(globals u)(strlit "mpt_key_scratch")=Some(ValWord out) /\ YaG(w2n out+16)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YbbF Yf2 _ entry u p(proj1 M0)eq_refl Mark Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(YbbF Ymg _ a u p(proj1 Ma)eq_refl Mark T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YbbF YmB _ b u p(proj1 Mb)eq_refl Mark T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(YbbF mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d & SSZ & T4).
pose proof(YP _ _ _ _ SSZ Mc)as Md.
destruct(YbbF YBP _ d u p(proj1 Md)eq_refl Mark T4)as(e & Mpt & T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yye ph=true ->mapped x ->Y7 x ->evaluate(ph,x)=(None,y) ->Y7 y).
{ intros ph x y Q Map A Run;exact(YvL _ YHz ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymg a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmB b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp & fp & sp & (Ptr & _) & _ & Hi & _).
destruct(Yc7B d e hp(proj1 Md)Ptr Hi Mpt)as(out & HpOut & Stable).
destruct(Stable YL9(proj2 input_key_checks)p u T5 Mark)as(Val & Span).
destruct(Yg9M c d _ Mc(Y8z entry a b c M0 Base Mem Sha Sponge)SSZ)as(cur & Cursor & Bound & _).
unfold Yo in Cursor;rewrite Ptr in Cursor;injection Cursor as <-.
exists out;split;[lia|split;[|exact(conj Val Span)]].
unfold YcA;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;cbn[snd].
destruct mpt_index_checks as(Closed & Safe & _).
rewrite <-(proj2(Yam _ _ Closed _ _ _ _(proj1(YP _ _ _ _ Mpt Md))Safe T5));exact Val.
Qed.
End Qcgw.

Module QboS.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Local Opaque guestAst evaluate_decls.
Import Qdk8 Qcgw Qdj Qa6E Qan.
Theorem Ybtb input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygc s ->evaluate(Ygc,s)=(None,t) ->
exists base key fin,Yo s base /\FLOOKUP(globals(YcA(set_clock k s0)))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YF<=w2n key /\w2n key+16<=w2n base /\Yo t fin /\w2n fin<=w2n Yy /\
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in Ya t(strlit "si")si /\memory t si=Word(Yaa si(n2w 96)) /\Y7B t(Yaa si(n2w 96))fin.
Proof.
intros D At Run;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
destruct(YckH start s Ygc M Base(Yb1c _ _ D)eq_refl At)as(scratch & Sc & base & Hp & Low & Fit).
destruct(YbQt start s Ygc M Base eq_refl At)as(hp & Ptr & _ & _ & Align).
unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yb3n HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(Ybq5 _ _ _ D))).
destruct(Yjfk start s Ygc M Base eq_refl At)as(key & Above & Startup & _ & high & Hp1 & Span).
unfold Yo in Hp;rewrite Hp in Hp1;injection Hp1 as <-.
destruct(YjBd input start s t base scratch M At Hp Sc Low ltac:(lia)Fit Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity)
(eq_trans(Ybi8 _ _ _ _ At)(YaU9 guestAst _ s0 D))Run)as(fin & Ht & Hcap & Si & Obj & Layout).
exists base,key,fin;cbn zeta;split;[exact Hp|split;[exact Startup|split;[exact Above|split;[lia|split;[exact Ht|split;[exact Hcap|exact(conj Si(conj Obj Layout))]]]]]].
Qed.
End QboS.

Module Qa31.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import QFQ.
Import Qbk Qe8 QayH.
Example setup_excluded_callers:forallb(YaE Yd6 outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YbPT(q:prog 64):=forall F root(start s u:state 64 F)p,
mapped start ->reached root start q s ->reached q s p u ->Yd6 p=true ->
exists d c,reached root start Ygc d /\evaluate(Ygc,d)=(None,c) /\reached Yns c p u.
Lemma Yk9R a b:Yd6(Seq a b)=false ->excludes_site Yd6 outside_array_callers a=true ->
YbPT b ->YbPT(Seq a b).
Proof.
intros Off X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(YaT _ _ setup_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma Yk9P k sh e b:YbPT b ->YbPT(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma Yk9O k sh args b:Yd6(DecCall k sh(strlit "alloc")args b)=false ->
YbPT b ->YbPT(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>pose proof(Yeh _ _ setup_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ setup_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma Yk9Q:YbPT(Seq Ygc Yns).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & t & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaT _ _ setup_excluded_callers Ygc _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem YaIp:YbPT(Yh guestFn_main).
Proof. repeat first[exact Yk9Q|apply Yk9R;[reflexivity|reflexivity|]|apply Yk9O;[reflexivity|]|apply Yk9P]. Qed.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QakM Qak3 Qak2 Qai7.
Import Qal1 QakL QkY QhZ Qmq QpH.
Import Qaui QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi.
Import Qapx Qaq4 Qe8 QaqH Qark Qlb QcI Qf1 Qf9 QfC Qcu QkR Qk0 QbO.


Lemma Yby1 {F}(c u:state 64 F)p si low:
mapped c ->Ya c(strlit "si")si ->YaG low(globals c) ->
reached Yns c p u ->Yd6 p=true ->
exists h t root,Ya h(strlit "si")si /\Ya h(strlit "root")root /\memory h=memory c /\
low<=w2n root /\Yo h(Yaa root(n2w 32)) /\w2n root+32<=w2n(Yaa root(n2w 32)) /\
w2n(Yaa root(n2w 32))<=w2n Yy /\reached Yns c payload_hash_call h /\
evaluate(payload_hash_call,h)=(None,t) /\reached Yazi t p u.
Proof.
intros M Si(root & Ptr & Low & Fit)Path Mark;pose proof(proj1 M)as C.
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & en & Edge & Tail)];[discriminate Mark|].
unfold Yns in Edge;inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>
pose proof(Yeh _ _ setup_excluded_callers _ _ _ _ _ _ C En eq_refl)as X end.
lazymatch type of Tail with reached ?body ?st _ _=>pose proof(YaT _ _ setup_excluded_callers body st p u C X Tail);congruence end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _ |- _=>destruct En as(vs & Args & L & Tick)end.
injection Args as <-;unfold lookup_code in L;rewrite C,Yet in L;destruct(_ && _)%bool in L;[injection L as B S T;rewrite <- B,<- S in *|discriminate L].
lazymatch goal with Run:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>
destruct(YdK st z(n2w 32)v C eq_refl Run)as(r & Hp & Room & Ceiling & -> & Mem & G)end.
change(FLOOKUP(globals c)(strlit "heap_ptr")=Some(ValWord r))in Hp;rewrite Ptr in Hp;injection Hp as <-.
specialize(Room Fit);change(w2n root+32<=w2n(Yaa root(n2w 32)))in Room.
lazymatch type of Tail with reached _ ?st _ _=>set(h:=st)in * end.
assert(Here:reached Yns c hash_then_verify h)by(eapply reached_child;[apply reached_root|exact Edge]).
change(reached hash_then_verify h p u)in Tail.
assert(Ch:code h=Yi)by exact(YN _ _ C _ _ Here).
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(q & v & Step & More)];[discriminate Mark|].
unfold hash_then_verify in Step;inversion Step;subst.
+ lazymatch type of More with reached ?body ?st _ _=>pose proof(YaT _ _ setup_excluded_callers payload_hash_call st p u Ch eq_refl More);congruence end.
+ exists h,v,root;split;[unfold h,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|].
split;[apply YaS|];split;[exact Mem|];split;[exact Low|];split.
* unfold h,Yo;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
* split;[exact Room|];split;[exact Ceiling|];split;[eapply reached_child;[exact Here|apply seq_left_run]|];split;eassumption.
Qed.
End Qa31.

Module QboT.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import Qbk QaPJ Qa31.
Definition Yalm(q:prog 64):=forall F(s u:state 64 F)p si,code s=Yi ->Ya s(strlit "si")si ->
reached q s p u ->Yd6 p=true ->
exists b,reached attempt_body b p u /\Ya b(strlit "si")si /\memory b=memory s /\globals b=globals s /\code b=code s /\ memaddrs b=memaddrs s.
Lemma Yk9V:Yalm attempt_body.
Proof. intros F s u p si C Si Path _;exists s;repeat split;assumption. Qed.
Lemma YbPU k sh e q:k<>strlit "si" ->Yalm q ->Yalm(Dec k sh e q).
Proof.
intros Ne Next F s u p si C Si Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(x & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C ltac:(apply Yav;assumption)Tail Mark)end.
Qed.
Lemma YbPW q rest:Yd6(Seq q rest)=false ->excludes_site Yd6 outside_array_callers rest=true ->
Yalm q ->Yalm(Seq q rest).
Proof.
intros Off Ex Next F s u p si C Si Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(x & z & Edge & Tail)];[congruence|].
assert(Cz:code z=Yi)by(eapply Ye5;eassumption).
inversion Edge;subst;[eapply Next;eassumption|].
pose proof(YaT _ _ setup_excluded_callers _ _ _ _ Cz Ex Tail);congruence.
Qed.
Lemma Yg5N {F} f child sh(s u:state 64 F)si pc ls rt p:
FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->Yalm child ->
code s=Yi ->Ya s(strlit "si")si ->QJ.entry_call s f[loc "si"]pc ls rt ->
reached pc(set_locals ls(dec_clock s))p u ->Yd6 p=true ->
exists b,reached attempt_body b p u /\Ya b(strlit "si")si /\memory b=memory s /\globals b=globals s /\code b=code s /\ memaddrs b=memaddrs s.
Proof.
intros Fn Next C Si(vs & Args & Look & _)Tail Mark;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as Body L S;subst pc ls rt|discriminate].
lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C eq_refl Tail Mark)end.
Qed.
Lemma YbPV dst tag key handler f child sh:
FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->Yalm child ->
excludes_site Yd6 outside_array_callers handler=true ->
Yalm(panLang.Call(Some(dst,Some(tag,(key,handler))))f[loc "si"]).
Proof.
intros Fn Next Ex F s u p si C Si Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(x & z & Edge & Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply Ye5;eassumption).
inversion Edge;subst;[eapply Yg5N;eassumption|pose proof(YaT _ _ setup_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
Lemma Yk93 key sh f child rt q:
FLOOKUP Yi f=Some([(strlit "si",One)],(child,rt)) ->Yalm child ->
Yd6(DecCall key sh f[loc "si"]q)=false ->excludes_site Yd6 outside_array_callers q=true ->
Yalm(DecCall key sh f[loc "si"]q).
Proof.
intros Fn Next NotHere Ex F s u p si C Si Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(x & z & Edge & Tail)];[congruence|].
assert(Cz:code z=Yi)by(eapply Ye5;eassumption).
inversion Edge;subst;[eapply Yg5N;eassumption|pose proof(YaT _ _ setup_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.

Lemma Yk9W:Yalm(Yh guestFn_attempt_l1).
Proof.
apply YbPU;[discriminate|].
apply YbPW;[reflexivity|reflexivity|].
eapply YbPV with(child:=Yh guestFn_run_attempt)(sh:=One);[vm_compute;reflexivity|exact Yk9V|reflexivity].
Qed.
Lemma Yk9X:Yalm(Yh guestFn_attempt_l2).
Proof.
apply YbPU;[discriminate|].
apply YbPW;[reflexivity|reflexivity|].
eapply YbPV with(child:=Yh guestFn_attempt_l1)(sh:=One);[vm_compute;reflexivity|exact Yk9W|reflexivity].
Qed.
Lemma Yk9Y:Yalm(Yh guestFn_attempt_l3).
Proof.
apply YbPU;[discriminate|].
apply YbPW;[reflexivity|reflexivity|].
eapply YbPV with(child:=Yh guestFn_attempt_l2)(sh:=One);[vm_compute;reflexivity|exact Yk9X|reflexivity].
Qed.
Lemma Yk9Z:Yalm(Yh guestFn_attempt_l4).
Proof.
apply YbPU;[discriminate|].
apply YbPW;[reflexivity|reflexivity|].
eapply YbPV with(child:=Yh guestFn_attempt_l3)(sh:=One);[vm_compute;reflexivity|exact Yk9Y|reflexivity].
Qed.
Lemma Yk90:Yalm(Yh guestFn_attempt_l5).
Proof.
apply YbPU;[discriminate|].
apply YbPW;[reflexivity|reflexivity|].
eapply YbPV with(child:=Yh guestFn_attempt_l4)(sh:=One);[vm_compute;reflexivity|exact Yk9Z|reflexivity].
Qed.
Lemma Yk91:Yalm(Yh guestFn_attempt_l6).
Proof.
apply YbPU;[discriminate|].
apply YbPW;[reflexivity|reflexivity|].
eapply YbPV with(child:=Yh guestFn_attempt_l5)(sh:=One);[vm_compute;reflexivity|exact Yk90|reflexivity].
Qed.
Lemma Yk92:Yalm(Yh guestFn_attempt_l7).
Proof.
apply YbPU;[discriminate|].
apply YbPW;[reflexivity|reflexivity|].
eapply YbPV with(child:=Yh guestFn_attempt_l6)(sh:=One);[vm_compute;reflexivity|exact Yk91|reflexivity].
Qed.
Lemma Yk94:Yalm(Yh guestFn_verify_stateless_new_payload).
Proof.
do 2(apply YbPU;[discriminate|]).
apply YbPW;[reflexivity|reflexivity|].
eapply YbPV with(child:=Yh guestFn_attempt_l7)(sh:=One);[vm_compute;reflexivity|exact Yk92|reflexivity].
Qed.
Lemma YbyY:Yalm Yazi.
Proof.
eapply Yk93 with(child:=Yh guestFn_verify_stateless_new_payload)(rt:=One);
[vm_compute;reflexivity|exact Yk94|reflexivity|reflexivity].
Qed.
End QboT.

Module QcC5.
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
Import Q8l QaJD QaIF QUp QN QT QU Qbd QaY QZ Qc2 Qam Qbe Qag Qa0 QaBP Qav.

Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YfjI:prog 64:=discard "ssz_check_offsets"
[Var Global(strlit "ssz_offs");Const(n2w 3);Const(n2w 12);loc "wlen"].

Lemma Yh0G {F}(s t:state 64 F)scratch len:
code s=Yi ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
Ya s(strlit "wlen")len ->
evaluate(YfjI,s)=(None,t) ->
exists w1 w2,memory t scratch=panSem.Word(n2w 12) /\
memory t(scratch+n2w 8)%w=panSem.Word w1 /\
memory t(scratch+n2w 16)%w=panSem.Word w2 /\
12<=w2n w1 /\w2n w1<=w2n w2 /\w2n w2<=w2n len /\
locals t=locals s /\globals t=globals s.
Proof.
intros C Sc Len Run.
destruct(YbI _ _ _ _ _ Run Logic.I)
as(args & pc & ls & rt & val & u & Args & Look & Call & _ & ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite Sc,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "ssz_check_offsets")=Some
([(strlit "offs",One);(strlit "n",One);(strlit "fixed",One);(strlit "len",One)],(offsets,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;
[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(YfCa entry u scratch(n2w 12)(n2w 3)val C
eq_refl eq_refl eq_refl ltac:(discriminate)Call)as First.
destruct(YcpR entry u scratch(n2w 12)len 3 0 val C
eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Call)as(w0 & w1 & W0 & W1 & FirstOrder).
destruct(YcpR entry u scratch(n2w 12)len 3 1 val C
eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Call)as(a & w2 & A & W2 & NextOrder).
destruct(Yb1H entry u scratch(n2w 12)len 3 2 val C
eq_refl eq_refl eq_refl eq_refl ltac:(lia)ltac:(lia)Call)as(b & B & Last).
change(memory s scratch=panSem.Word(n2w 12))in First.
change(memory s(scratch+n2w 0)%w=panSem.Word w0)in W0.
rewrite(proj1 WORD_ADD_0),First in W0;injection W0 as <-.
change(memory s(scratch+n2w 8)%w=panSem.Word w1)in W1.
change(memory s(scratch+n2w 8)%w=panSem.Word a)in A.
rewrite W1 in A;injection A as <-.
change(memory s(scratch+n2w 16)%w=panSem.Word w2)in W2.
change(memory s(scratch+n2w 16)%w=panSem.Word b)in B.
rewrite W2 in B;injection B as <-.
pose proof(Ydf _(YbP 4)offsets eq_refl entry u _ C Call)as Frame.
pose proof(f_equal fst Frame)as Mem;change(memory u=memory s)in Mem.
pose proof(f_equal snd Frame)as G;change(globals u=globals s)in G.
exists w1,w2;cbn[memory globals locals set_locals];rewrite Mem.
exact(conj First(conj W1(conj W2(conj FirstOrder(conj NextOrder(conj(proj2 Last)(conj eq_refl G))))))).
Qed.

Lemma Yhrd(base width start stop:word 64)lo hi:
lo<=w2n base ->w2n base+w2n width<=hi ->hi<dimword 64 ->
w2n start<=w2n stop ->w2n stop<=w2n width ->
lo<=w2n(base+start)%w /\w2n(base+start)%w+w2n(stop-start)%w<=hi.
Proof.
intros L H Fit Order Bound.
assert(Sum:w2n(base+start)%w=w2n base+w2n start).
{ rewrite <-(n2w_w2n start)at 1;apply Yq;lia. }
rewrite Sum,word_sub_w2n by(apply WORD_LS;exact Order);lia.
Qed.
End QcC5.

Module QcUT.
Import Base.
Import words.
Import extra.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import QcC5 QbkT QcN QN QT QU Qbd QaY QZ Qc2 Qa0 QaBP QaX QaB QcJ QY Qb1J QaTA QUp Qat QJ.

Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YbBh:=match find_binding(strlit "st0")YaOK with
|Some p=>p|None=>panLang.Skip end.

Definition YcFW(off:N):exp 64:=
if off=?0 then Var Global(strlit "ssz_offs")
else Op asm.Add[Var Global(strlit "ssz_offs");Const(n2w off)].

Definition YhqU:prog 64:=
Dec(strlit "w0")One(panLang.Load One(YcFW 0))
(Dec(strlit "w1")One(panLang.Load One(YcFW 8))
(Dec(strlit "w2")One(panLang.Load One(YcFW 16))YbBh)).

Definition Yde7:=Seq YfjI YhqU.

Local Lemma YeGs {F}(s:state 64 F)scratch off v w:
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
memory s(scratch+n2w off)%w=panSem.Word w ->
eval s(panLang.Load One(YcFW off))=Some v ->
v=ValWord w.
Proof.
intros Sc Cell Run.
assert(A:eval s(YcFW off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold YcFW;destruct(N.eqb_spec off 0)as[->|NZ].
- cbn[eval];rewrite Sc,(proj1 WORD_ADD_0);reflexivity.
- cbn[eval extra.OPT_MMAP];rewrite Sc.
change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Yhm _ _ _ Run)as(x & ->).
pose proof(Ym5 _ _ _ _ A Run)as E;rewrite Cell in E;injection E as <-;reflexivity.
Qed.

Theorem YkPz {F}(s t:state 64 F)scratch len ret:
code s=Yi ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
Ya s(strlit "wlen")len ->
evaluate(Yde7,s)=(Some(panSem.Return ret),t) ->
exists w1 w2(entry final:state 64 F),
Ya entry(strlit "w0")(n2w 12) /\Ya entry(strlit "w1")w1 /\
Ya entry(strlit "w2")w2 /\12<=w2n w1 /\w2n w1<=w2n w2 /\w2n w2<=w2n len /\
(forall key w,key<>strlit "w0" ->key<>strlit "w1" ->key<>strlit "w2" ->
Ya s key w ->Ya entry key w) /\
globals entry=globals s /\code entry=Yi /\
evaluate(YbBh,entry)=(Some(panSem.Return ret),final) /\
memory final=memory t /\globals final=globals t /\
(forall root start,reached root start Yde7 s ->
reached root start YbBh entry).
Proof.
intros C Sc Len Run.
unfold Yde7 in Run.
destruct(YaB YfjI _ _ _ _ eq_refl Run)as(u & Check & Read).
destruct(Yh0G s u scratch len C Sc Len Check)
as(w1 & w2 & Z & A & B & L & M & R & Local & G).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sc).
unfold YhqU in Read.
destruct(returned_decl _ _ _ _ _ _ _ Read)as(v0 & u0 & V0 & Read0 & ->).
rewrite <-(proj1 WORD_ADD_0 scratch)in Z.
pose proof(YeGs u scratch 0 v0(n2w 12)Su Z V0)as ->.
set(enter0:=set_var(strlit "w0")(ValWord(n2w 12))u)in *.
destruct(returned_decl _ _ _ _ _ _ _ Read0)as(v1 & u1 & V1 & Read1 & ->).
pose proof(YeGs enter0 scratch 8 v1 w1 Su A V1)as ->.
set(enter1:=set_var(strlit "w1")(ValWord w1)enter0)in *.
destruct(returned_decl _ _ _ _ _ _ _ Read1)as(v2 & last & V2 & Rest & ->).
pose proof(YeGs enter1 scratch 16 v2 w2 Su B V2)as ->.
set(entry:=set_var(strlit "w2")(ValWord w2)enter1)in *.
exists w1,w2,entry,last.
split;[apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]]|].
split;[apply Yav;[discriminate|apply YaS]|].
split;[apply YaS|].
split;[exact L|split;[exact M|split;[exact R|]]].
split.
{ intros key w W0 W1 W2 Old;apply Yav;[congruence|apply Yav;[congruence|]].
apply Yav;[congruence|unfold Ya;rewrite Local;exact Old]. }
split;[exact G|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Check)C)|]].
split;[exact Rest|split;[reflexivity|split;[reflexivity|]]].
intros root start At.
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ V2 eq_refl)].
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ V1 eq_refl)].
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ V0 eq_refl)].
eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Check)].
Qed.
End QcUT.

Module Qdk9.
Import Base.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import QcUT QcC5 QbkT QaTA Q8l Qb1J QaB QaNg QN QT QU Qbd QaY QZ Qc2 Qa0 QaBP QaX QaP Qav Qdf Qh2 Qhj QJ.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition YcAC := match YaOK with
|Dec _ _ _(Dec _ _ _(Seq _(Dec _ _ _(Seq(While _(Seq(Store _(Op _ args))_))_))))=>args
|_=>[]end.

Local Lemma YhqC:YaOK=
Dec(strlit "wp")One(Op Add[loc "p";loc "o_wit"])
(Dec(strlit "wlen")One(Op Sub[loc "len";loc "o_wit"])
(Seq(If(Cmp Lower(loc "wlen")(Const(n2w 12)))(discard "ssz_fail"[Const(n2w 82)])panLang.Skip)
(Dec(strlit "i")One(Const(n2w 0))(Seq(witness_scan YcAC)Yde7)))).
Proof. reflexivity. Qed.

Theorem YkR5 {F}(s t:state 64 F) (data bytes offset scratch hp:word 64)lo hi ret:
code s=Yi ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+24<=w2n hp ->
lo<=w2n data ->w2n data+w2n bytes<=hi ->hi<dimword 64 ->
w2n offset<=w2n bytes ->
Ya s(strlit "p")data ->Ya s(strlit "len")bytes ->
Ya s(strlit "o_wit")offset ->
evaluate(YaOK,s)=(Some(panSem.Return ret),t) ->
exists wp wlen w1 w2(entry final:state 64 F),
Ya entry(strlit "wp")wp /\Ya entry(strlit "wlen")wlen /\
Ya entry(strlit "w0")(n2w 12) /\Ya entry(strlit "w1")w1 /\
Ya entry(strlit "w2")w2 /\12<=w2n w1 /\w2n w1<=w2n w2 /\w2n w2<=w2n wlen /\
lo<=w2n wp /\w2n wp+w2n wlen<=hi /\
(forall key w,key<>strlit "wp" ->key<>strlit "wlen" ->key<>strlit "i" ->
key<>strlit "w0" ->key<>strlit "w1" ->key<>strlit "w2" ->
Ya s key w ->Ya entry key w) /\
globals entry=globals s /\code entry=Yi /\
evaluate(YbBh,entry)=(Some(panSem.Return ret),final) /\
memory final=memory t /\globals final=globals t /\
(forall root start,reached root start YaOK s ->
reached root start YbBh entry).
Proof.
intros C Sc Gap L R Fit Bound P Len Offset Run;rewrite YhqC in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(vp & up & VP & RP & ->).
pose proof VP as VPtr.
cbn[loc eval extra.OPT_MMAP]in VP;rewrite P,Offset in VP.
change(Some(ValWord(data+(offset+n2w 0))%w)=Some vp)in VP.
rewrite(proj1 WORD_ADD_0)in VP;injection VP as <-.
set(p_entry:=set_var(strlit "wp")(ValWord(data+offset)%w)s)in *.
destruct(returned_decl _ _ _ _ _ _ _ RP)as(vl & ul & VL & RL & ->).
assert(P_Local:forall k w,k<>strlit "wp" ->Ya s k w ->Ya p_entry k w)
by(intros k w Different W;apply Yav;[congruence|exact W]).
pose proof VL as VLen.
cbn[loc eval extra.OPT_MMAP]in VL.
rewrite(P_Local(strlit "len")bytes ltac:(discriminate)Len),
(P_Local(strlit "o_wit")offset ltac:(discriminate)Offset)in VL.
change(Some(ValWord(bytes-offset)%w)=Some vl)in VL;injection VL as <-.
set(l_entry:=set_var(strlit "wlen")(ValWord(bytes-offset)%w)p_entry)in *.
destruct(YaB(If(Cmp Lower(loc "wlen")(Const(n2w 12)))
(discard "ssz_fail"[Const(n2w 82)])panLang.Skip)_ l_entry ul ret eq_refl RL)
as(checked & Guard & Scan).
pose proof Guard as Passed.
pose proof(YbKE l_entry checked _ _ C Guard)as Zero.
rewrite(YTj _ _ _ _ Zero),evaluate_eqn in Guard;injection Guard as <-.
destruct(returned_decl _ _ _ _ _ _ _ Scan)as(v & whole & [= <-] & LoopTail & ->).
set(init:=set_var(strlit "i")(ValWord(n2w 0))l_entry)in *.
assert(No:@Yabt F(fun _=>False)(witness_scan YcAC)).
{ apply YaSJ;intros x y w Bad.
exact(Ywh(scratch_row YcAC)eq_refl _ _ _ Bad). }
destruct(Ydl _ _ _ _ _ No LoopTail)as(checked & Loop & Tail).
destruct(YdVJ YcAC 3 scratch hp 0 init checked Sc
ltac:(apply YaS)ltac:(lia)ltac:(lia)Gap Loop)as(_ & G).
assert(Frame:forall k w,k<>strlit "i" ->Ya l_entry k w ->Ya checked k w).
{ intros k w Ne W.
assert(Q:QaP.framed k(witness_scan YcAC)=true).
{ change(negb(bool_decide(k=strlit "i"))=true);rewrite bool_decide_eq_false_2 by exact Ne;reflexivity. }
unfold Ya;rewrite(QaP.Ybl k _ Q _ _ _ Loop Logic.I).
apply Yav;[congruence|exact W]. }
assert(Wp:Ya checked(strlit "wp")(data+offset)%w)
by(apply Frame;[discriminate|apply Yav;[discriminate|apply YaS]]).
assert(Wl:Ya checked(strlit "wlen")(bytes-offset)%w)
by(apply Frame;[discriminate|apply YaS]).
assert(ScG:FLOOKUP(globals checked)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sc).
destruct(YkPz checked whole scratch(bytes-offset)%w ret
(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C)ScG Wl Tail)
as(w1 & w2 & entry & final & W0 & W1 & W2 & E1 & E2 & E3 & Keeps & G' & C' & Site & Mem & GEnd & Reaches).
exists(data+offset)%w,(bytes-offset)%w,w1,w2,entry,final.
split;[apply Keeps;[discriminate|discriminate|discriminate|exact Wp]|].
split;[apply Keeps;[discriminate|discriminate|discriminate|exact Wl]|].
split;[exact W0|split;[exact W1|split;[exact W2|split;[exact E1|split;[exact E2|split;[exact E3|]]]]]].
destruct(Yhrd data bytes offset bytes lo hi L R Fit Bound(N.le_refl _))as(Left & Right).
split;[exact Left|split;[exact Right|]].
split.
{ intros k w WP WL I O0 O1 O2 W;apply Keeps;[exact O0|exact O1|exact O2|].
apply Frame;[exact I|apply Yav;[congruence|exact(P_Local k w WP W)]]. }
split;[exact(eq_trans G' G)|split;[exact C'|split;[exact Site|split;[exact Mem|split;[exact GEnd|]]]]].
intros root start At;apply Reaches.
rewrite YhqC in At.
eapply reached_child;[|exact(seq_right_run _ _ _ _ Loop)].
eapply reached_child;[|exact(dec_run(strlit "i")One(Const(n2w 0))
(Seq(witness_scan YcAC)Yde7)l_entry(ValWord(n2w 0))eq_refl eq_refl)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Passed)].
eapply reached_child;[|exact(dec_run _ _ _ _ _ _ VLen eq_refl)].
eapply reached_child;[exact At|exact(dec_run _ _ _ _ _ _ VPtr eq_refl)].
Qed.
End Qdk9.

Module QbaI.
Import Base.
Import words.
Import lemmas.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat QU QY QaF Qou QcJ QJ6 QT QN QcQ QbD QJ Qam Qac.

Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yaez:=Yh guestFn_ws_storage_root_of.
Definition YJZ:=Yh guestFn_ws_get_account_optional.
Definition Yd7O:exp 64:=Op Add[Var Local(strlit "a");Const(n2w 40)].
Definition YcbY:prog 64:=
Seq(If(Cmp Equal(Var Local(strlit "a"))(Const(n2w 1)))
(panLang.Return(Var Global(strlit "empty_trie_root")))Skip)
(panLang.Return(panLang.Load One Yd7O)).

Local Example storage_root_binding:Yaez=
DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")]YcbY.
Proof. reflexivity. Qed.

Local Lemma Yg1d {F}(s t:state 64 F)e ret:
evaluate(panLang.Return e,s)=(Some(panSem.Return ret),t) ->eval s e=Some ret.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e)as[v|];[destruct(_<=?_)|];intro E;try discriminate E;congruence.
Qed.

Lemma YkRc {F}(s t:state 64 F)a out:
Ya s(strlit "a")a ->
evaluate(YcbY,s)=(Some(panSem.Return out),t) ->
memory t=memory s /\
(a=n2w 1 /\eval s(Var Global(strlit "empty_trie_root"))=Some out \/
a<>n2w 1 /\exists root,out=ValWord root /\Yj s a 40=panSem.Word root).
Proof.
intros Account E.
assert(G:eval s(Cmp Equal(Var Local(strlit "a"))(Const(n2w 1)))=
Some(ValWord(if bool_decide(a=n2w 1)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite Account;reflexivity. }
unfold YcbY in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite fix_clock_evaluate in E;rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite G in E.
destruct(bool_decide(a=n2w 1))eqn:C;cbn[ValWord]in E.
- apply bool_decide_spec in C.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in E;cbn[negb]in E.
destruct(evaluate(panLang.Return(Var Global(strlit "empty_trie_root")),s))as[[r|]u]eqn:R.
+ rewrite E in R.
pose proof(f_equal(@memory _ _) (YaDL _ _ _ _ R))as Mem.
exact(conj Mem(or_introl(conj C(Yg1d _ _ _ _ R)))).
+ rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
destruct(eval s(Var Global(strlit "empty_trie_root")));try destruct(_<=?_);discriminate R.
- rewrite(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E;rewrite(evaluate_eqn Skip)in E.
pose proof(Yg1d _ _ _ _ E)as Value.
destruct(Yhm _ _ _ Value)as(root & ->).
destruct(YarT _ _ _ Value)as(addr & Addr & _ & Word).
assert(At:eval s Yd7O=Some(ValWord(a+n2w 40)%w)).
{ unfold Yd7O;cbn[eval extra.OPT_MMAP];rewrite Account.
change(Some(ValWord(a+(n2w 40+n2w 0))%w)=Some(ValWord(a+n2w 40)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite At in Addr;injection Addr as <-.
split;[exact(f_equal(@memory _ _) (YaDL _ _ _ _ E))|right].
split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|].
exists root;exact(conj eq_refl Word).
Qed.

Local Transparent Yi.
Local Example optional_account_lookup:
FLOOKUP Yi(strlit "ws_get_account_optional")=
Some([(strlit "addr",One)],(YJZ,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.

Theorem YkOU {F}(s t:state 64 F)out:
code s=Yi ->
evaluate(Yaez,s)=(Some(panSem.Return out),t) ->
exists(entry done:state 64 F)a,
Yl entry=Yl s /\
evaluate(YJZ,entry)=(Some(panSem.Return(ValWord a)),done) /\
memory t=memory done /\
(a=n2w 1 /\FLOOKUP(globals done)(strlit "empty_trie_root")=Some out \/
a<>n2w 1 /\exists root,out=ValWord root /\Yj done a 40=panSem.Word root).
Proof.
intros C E;rewrite storage_root_binding in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)
as(args & body & ls & rt & val & done & last & Args & Look & Exec & Next & ->).
destruct(Ye4 val(Yox _ _ _ _ _ _ _ _ _ _ _ _ _ E Args Look Exec))as(a & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C optional_account_lookup Look)as ->.
set(in_tail:=set_var(strlit "a")(ValWord a)(set_locals(locals s)done))in Next.
assert(A:Ya in_tail(strlit "a")a)
by(unfold in_tail,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YkRc in_tail last a out A Next)as(Mem & Choice).
exists(set_locals ls(dec_clock s)),done,a;exact(conj eq_refl(conj Exec(conj Mem Choice))).
Qed.
End QbaI.

Module Qa0T.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbaI QvL Qww QajP QJ6 Qat QU Qdr Qae Qam QbD Qfk QT QN Qac.

Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YW1 present ptr len:panSem.v 64:=
panSem.RStruct[ValWord present;ValWord ptr;ValWord len].
Definition YeJX:exp 64:=Cmp Equal(RField 0(Var Local(strlit "leaf")))(Const(n2w 0)).
Definition YeMM:prog 64:=Seq(If YeJX(panLang.Return(Const(n2w 1)))Skip)YbFi.
Local Example optional_account_binding:YJZ=
DecCall(strlit "leaf")(Comb[One;One;One])(strlit "ws_account_leaf")[Var Local(strlit "addr")]YeMM.
Proof. reflexivity. Qed.

Local Lemma YhuJ {F}(s t z:state 64 F)out args p ls rt rv:
evaluate(YJZ,s)=(Some(panSem.Return out),t) ->
OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some args ->
lookup_code(code s)(strlit "ws_account_leaf")args=Some(p,(ls,rt)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->
exists present ptr len,rv=YW1 present ptr len.
Proof.
intros Run Args Look Exec;rewrite optional_account_binding,evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite Args,Look in Run;destruct(clock s=?0);[discriminate|].
rewrite fix_clock_evaluate,Exec in Run.
destruct(_&&_)%bool eqn:Shape in Run;[|discriminate Run].
apply Bool.andb_true_iff in Shape as(Typed & _);apply bool_decide_spec in Typed.
destruct rv as[scalar|fields|tag fields];try discriminate Typed.
destruct fields as[|a[|b[|c[|d more]]]];try discriminate Typed.
cbn[shape_of]in Typed;injection Typed as X Y Z.
destruct(Ye4 a X)as(present & ->);destruct(Ye4 b Y)as(ptr & ->);destruct(Ye4 c Z)as(len & ->).
exists present,ptr,len;reflexivity.
Qed.

Local Lemma YjSs {F}(s t:state 64 F)present ptr len out:
FLOOKUP(locals s)(strlit "leaf")=Some(YW1 present ptr len) ->
evaluate(YeMM,s)=(Some(panSem.Return out),t) ->
present=n2w 0 /\out=ValWord(n2w 1) /\memory t=memory s \/
present<>n2w 0 /\evaluate(YbFi,s)=(Some(panSem.Return out),t).
Proof.
intros Leaf E.
assert(G:eval s YeJX=Some(ValWord(if bool_decide(present=n2w 0)then n2w 1 else n2w 0))).
{ unfold YeJX;cbn[eval];rewrite Leaf;reflexivity. }
unfold YeMM in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite fix_clock_evaluate in E;rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite G in E;destruct(bool_decide(present=n2w 0))eqn:C;cbn[ValWord]in E.
- apply bool_decide_spec in C.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in E;cbn[negb]in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
destruct(_<=?_)in E;[|discriminate E].
injection E as <- <-;left;exact(conj C(conj eq_refl eq_refl)).
- rewrite(proj2(bool_decide_spec _)eq_refl)in E;cbn[negb]in E;rewrite(evaluate_eqn Skip)in E.
right;split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|exact E].
Qed.

Local Transparent Yi.
Local Example account_leaf_lookup:FLOOKUP Yi(strlit "ws_account_leaf")=
Some([(strlit "addr",One)],(YaH7,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.

Theorem YkOk {F}(s t:state 64 F)out:
code s=Yi ->
evaluate(YJZ,s)=(Some(panSem.Return out),t) ->
exists(entry done:state 64 F)present ptr len,
Yl entry=Yl s /\
evaluate(YaH7,entry)=(Some(panSem.Return(YW1 present ptr len)),done) /\
(present=n2w 0 /\out=ValWord(n2w 1) /\memory t=memory done \/
present<>n2w 0 /\exists(cut last:state 64 F),
FLOOKUP(locals cut)(strlit "leaf")=Some(YW1 present ptr len) /\
Yl cut=Yl done /\
evaluate(YbFi,cut)=(Some(panSem.Return out),last) /\memory t=memory last).
Proof.
intros C E;pose proof E as Run;rewrite optional_account_binding in E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)
as(args & body & ls & rt & val & done & last & Args & Look & Exec & Next & ->).
destruct(YhuJ s _ done out args body ls rt val Run Args Look Exec)as(present & ptr & len & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C account_leaf_lookup Look)as ->.
set(cut:=set_var(strlit "leaf")(YW1 present ptr len)(set_locals(locals s)done))in Next.
assert(L:FLOOKUP(locals cut)(strlit "leaf")=Some(YW1 present ptr len))
by(unfold cut;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YjSs cut last present ptr len out L Next)as[Missing|(Present & Rest)].
- exists(set_locals ls(dec_clock s)),done,present,ptr,len;exact(conj eq_refl(conj Exec(or_introl Missing))).
- exists(set_locals ls(dec_clock s)),done,present,ptr,len;split;[reflexivity|split;[exact Exec|right;split;[exact Present|]]].
exists cut,last;exact(conj L(conj eq_refl(conj Rest eq_refl))).
Qed.

Theorem YkPL {F}(s t:state 64 F)present ptr len out:
code s=Yi ->
FLOOKUP(locals s)(strlit "leaf")=Some(YW1 present ptr len) ->
evaluate(YbFi,s)=(Some(panSem.Return out),t) ->
exists(entry done:state 64 F)dst value,
out=ValWord dst /\FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord dst) /\
globals entry=globals s |+ (strlit "heap_ptr",ValWord(Yaa dst(n2w 56))) /\
memory entry=memory s /\code entry=Yi /\memaddrs entry=memaddrs s /\
(w2n dst<=w2n Yy ->w2n dst+56<=w2n(Yaa dst(n2w 56))) /\
w2n(Yaa dst(n2w 56))<=w2n Yy /\
Ya entry(strlit "p")ptr /\Ya entry(strlit "n")len /\Ya entry YIe dst /\
evaluate(decoder_body,entry)=(Some(panSem.Return value),done) /\memory t=memory done.
Proof.
intros C Leaf Bind;unfold YbFi in Bind.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)
as(args & body & ls & rt & val & after & last & Args & Look & Alloc & Next & ->).
change(Some[ValWord(n2w 56:word 64)]=Some args)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Yet in Look.
destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?u)=_=>set(allocate_entry:=u)in Alloc end.
destruct(YdK allocate_entry after(n2w 56)val C eq_refl Alloc)as(dst & Hp & Room & Limit & -> & Mem & G).
set(at_call:=set_var(strlit "a")(ValWord dst)(set_locals(locals s)after))in Next.
assert(Ca:code at_call=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C).
assert(A:Ya at_call(strlit "a")dst)
by(unfold at_call,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(L:FLOOKUP(locals at_call)(strlit "leaf")=Some(YW1 present ptr len))
by(unfold at_call;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
unfold YbdD,Yvd in Next.
destruct(Yp5 _ _ _ _ _ _ Next)
as(vals & dec & env & sh & value & done & Vals & Lookup & Run & Return).
unfold decode_args in Vals;cbn[extra.OPT_MMAP eval]in Vals;rewrite L,A in Vals;
change(Some[ValWord ptr;ValWord len;ValWord dst]=Some vals)in Vals;injection Vals as <-.
unfold lookup_code in Lookup;rewrite Ca,decoder_code in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
assert(Keep:Ya(set_locals(locals at_call)done)(strlit "a")dst)by exact A.
destruct(Yly _ _(Var Local(strlit "a"))dst out Keep Return)as(-> & ->).
lazymatch type of Run with evaluate(_,?u)=_=>set(entry:=u)in * end.
set(fields:=FEMPTY |+ (strlit "p",ValWord ptr) |+ (strlit "n",ValWord len)
|+ (YIe,ValWord dst)).
assert(Env:locals entry=fields)by reflexivity.
assert(P:Ya entry(strlit "p")ptr)
by(unfold Ya;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;reflexivity).
assert(N:Ya entry(strlit "n")len)
by(unfold Ya;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;reflexivity).
assert(D:Ya entry YIe dst)
by(unfold Ya;rewrite Env;unfold fields;rewrite FLOOKUP_UPDATE;reflexivity).
assert(Domain:memaddrs entry=memaddrs s)
by exact(proj1(evaluate_invariants _ _ _ _ Alloc)).
exists entry,done,dst,value.
exact(conj eq_refl(conj Hp(conj G(conj Mem(conj Ca(conj Domain(conj Room(conj Limit(conj P(conj N(conj D(conj Run eq_refl)))))))))))).
Qed.
End Qa0T.

Module QaGS.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qfh QwB QaL Qou QcJ QaU Qa0T QT QN QU.

Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YaEN lo hi off(ptr len:word 64):Prop:=
off=160 /\len=n2w 0 \/lo<=w2n ptr /\w2n ptr+w2n len<=hi.

Definition YKm(lo hi:N)(kinds:word 64->trie_block_kind)(live:word 64->Prop):heap_assertion.
Proof.
refine {|cells:=YbRW kinds live;
holds:=fun m=>forall n off,live n ->YRi(kinds n)=Some off ->
YaEN lo hi off(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' Keep H n off In At.
rewrite(Keep(n+n2w off)%w),(Keep(n+n2w(off+8))%w).
- exact(H n off In At).
- exists n,off;exact(conj In(conj At(or_intror eq_refl))).
- exists n,off;exact(conj In(conj At(or_introl eq_refl))).
Defined.

Definition Yddn off:exp 64:=Op Add[Var Local(strlit "node");Const(n2w off)].
Definition Yaud off:=panLang.Load One(Yddn off).
Definition YlC3:exp 64:=panLang.RStruct[Const(n2w 1);Yaud 48;Yaud 56].
Definition YlC0:exp 64:=panLang.RStruct[Const(n2w 1);Yaud 160;Var Local(strlit "vl")].
Definition Yddm:exp 64:=panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)].


Definition Ya01:=Yh guestFn_trie_walk.




Local Lemma YgrX {F}(s:state 64 F)n off w:
Ya s(strlit "node")n ->
eval s(Yaud off)=Some(ValWord w) ->
memory s(n+n2w off)%w=panSem.Word w.
Proof.
intros LocalNode Read;destruct(YarT _ _ _ Read)as(addr & Value & _ & Word).
assert(A:eval s(Yddn off)=Some(ValWord(n+n2w off)%w)).
{ unfold Yddn;cbn[eval extra.OPT_MMAP];rewrite LocalNode.
change(Some(ValWord(n+(n2w off+n2w 0))%w)=Some(ValWord(n+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
rewrite A in Value;injection Value as <-;exact Word.
Qed.

Lemma Yhkm {F}(s:state 64 F)lo hi kinds live n off ptr len:
holds(YKm lo hi kinds live)(memory s) ->
live n ->YRi(kinds n)=Some off ->Ya s(strlit "node")n ->
eval s(Yaud off)=Some(ValWord ptr) ->
eval s(Yaud(off+8))=Some(ValWord len) ->
(off<>160 \/len<>n2w 0) ->
lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros Own L At N Key Len Nonempty;pose proof(Own n off L At)as Span.
change(YaEN lo hi off(theWord(memory s(n+n2w off)%w))
(theWord(memory s(n+n2w(off+8))%w)))in Span.
rewrite(YgrX s n off ptr N Key),(YgrX s n(off+8)len N Len)in Span.
cbn[theWord]in Span.
destruct Span as[(Bad & Zero)|Fit];[tauto|exact Fit].
Qed.

Lemma Ydt6 {F}(s:state 64 F)x y present ptr len:
eval s(panLang.RStruct[Const(n2w 1);x;y])=Some(YW1 present ptr len) ->
present=n2w 1 /\eval s x=Some(ValWord ptr) /\eval s y=Some(ValWord len).
Proof.
intro E;cbn[eval extra.OPT_MMAP]in E.
destruct(eval s x)as[a|]eqn:X;[|discriminate E].
destruct(eval s y)as[b|]eqn:Y;[|discriminate E].
change(Some(panSem.RStruct[ValWord(n2w 1);a;b])=Some(YW1 present ptr len))in E.
injection E as Tag P N;subst;repeat split;reflexivity.
Qed.

Theorem YkO1 {F}(s:state 64 F)lo hi kinds live n present ptr len:
holds(YKm lo hi kinds live)(memory s) ->
live n ->kinds n=leaf_block ->Ya s(strlit "node")n ->
eval s YlC3=Some(YW1 present ptr len) ->
present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros Own L Kind N Read.
destruct(Ydt6 s(Yaud 48) (Yaud 56)present ptr len Read)
as(Tag & Ptr & Len).
assert(Offset:YRi(kinds n)=Some 48)by(rewrite Kind;reflexivity).
assert(Nonempty:48<>160 \/len<>n2w 0)by(left;discriminate).
split;[exact Tag|].
exact(Yhkm s lo hi kinds live n 48 ptr len Own L Offset N Ptr Len Nonempty).
Qed.

Theorem YkO0 {F}(s:state 64 F)lo hi kinds live n present ptr len:
holds(YKm lo hi kinds live)(memory s) ->
live n ->kinds n=branch_block ->Ya s(strlit "node")n ->
eval s(Yaud 168)=eval s(Var Local(strlit "vl")) ->len<>n2w 0 ->
eval s YlC0=Some(YW1 present ptr len) ->
present=n2w 1 /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros Own L Kind N LenCell Nonzero Read.
destruct(Ydt6 s(Yaud 160) (Var Local(strlit "vl"))present ptr len Read)
as(Tag & Ptr & Len).
assert(Offset:YRi(kinds n)=Some 160)by(rewrite Kind;reflexivity).
split;[exact Tag|].
exact(Yhkm s lo hi kinds live n 160 ptr len Own L Offset N Ptr
(eq_trans LenCell Len) (or_intror Nonzero)).
Qed.
End QaGS.

Module Qcgx.
Import Base.
Import words.
Import extra.
Import panLang.
Import panSem panProps.
Import QJ Qbw Qaa.

Open Scope N_scope.
Local Opaque evaluate.

Fixpoint records_lexical_returns(p:prog 64):bool:=
match p with
| Seq x y|If _ x y=>records_lexical_returns x&&records_lexical_returns y
| While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>records_lexical_returns q
| Skip|Assign _ _ _|Store _ _|panLang.Return _|Call(Some(None,None))_ _=>true
| _=>false
end.

Fixpoint lexical_returns(p:prog 64):list(exp 64):=
match p with
| Seq x y|If _ x y=>lexical_returns x++lexical_returns y
| While _ q|Dec _ _ _ q|DecCall _ _ _ _ q=>lexical_returns q
| panLang.Return e=>[e]
| _=>[]
end.

Theorem YdPf {F}(p:prog 64)(s t:state 64 F)out:
records_lexical_returns p=true ->
evaluate(p,s)=(Some(panSem.Return out),t) ->
exists e current,List.In e(lexical_returns p) /\
reached p s(panLang.Return e)current /\eval current e=Some out.
Proof.
revert t out;change(forall t out,records_lexical_returns(fst(p,s))=true ->
evaluate(p,s)=(Some(panSem.Return out),t) ->
exists e current,List.In e(lexical_returns(fst(p,s))) /\
reached(fst(p,s))(snd(p,s))(panLang.Return e)current /\eval current e=Some out).
pattern(p,s);apply(well_founded_induction eval_lt_wf).
clear p s;intros[p s]IH t out Check Run;cbn[fst snd]in *.
assert(Desc:forall q en,child_run p s q en ->records_lexical_returns q=true ->
(forall e,List.In e(lexical_returns q) ->List.In e(lexical_returns p)) ->
forall last,evaluate(q,en)=(Some(panSem.Return out),last) ->
exists e current,List.In e(lexical_returns p) /\
reached p s(panLang.Return e)current /\eval current e=Some out).
{ intros q en Step C In last E.
destruct(IH(q,en)(YLd _ _ _ _ Step)last out C E)as(e & current & Member & At & Value).
exists e,current;split;[exact(In e Member)|split;[|exact Value]].
eapply Yn;[exact(reached_child _ _ _ _ _ _(reached_root p s)Step)|exact At]. }
clear IH;destruct p;cbn[records_lexical_returns]in Check;try discriminate Check.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite ?fix_clock_evaluate in Run.
- discriminate Run.
- destruct(eval s e)as[val|]eqn:V;[|discriminate Run].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate Run].
lazymatch type of Run with context[evaluate(p,?u)]=>set(entry:=u)in Run end.
destruct(evaluate(p,entry))as[r u]eqn:Tail;injection Run as Code _.
rewrite Code in Tail.
eapply Desc;[exact(dec_run _ _ _ _ _ _ V S)|exact Check|simpl;auto|exact Tail].
- destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];discriminate Run.
- destruct(eval s e)as[[[w]| |]|],(eval s e0)as[value|];try discriminate Run.
destruct(mem_stores _ _ _ _);discriminate Run.
- apply Bool.andb_true_iff in Check as[A B].
destruct(evaluate(p1,s))as[[code|]u]eqn:L.
+ injection Run as Code _;rewrite Code in L.
eapply Desc;[exact(seq_left_run p1 p2 s)|exact A|cbn[lexical_returns];intros;apply List.in_or_app;left;eassumption|exact L].
+ eapply Desc;[exact(seq_right_run _ _ _ _ L)|exact B|cbn[lexical_returns];intros;apply List.in_or_app;right;eassumption|exact Run].
- apply Bool.andb_true_iff in Check as[A B].
destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate Run.
pose proof(branch_run e p1 p2 s w V)as Step.
destruct(negb _).
+ eapply Desc;[exact Step|exact A|cbn[lexical_returns];intros;apply List.in_or_app;left;eassumption|exact Run].
+ eapply Desc;[exact Step|exact B|cbn[lexical_returns];intros;apply List.in_or_app;right;eassumption|exact Run].
- destruct(eval s e)as[[[w]| |]|]eqn:V;try discriminate Run.
destruct(negb _)eqn:Z;[|discriminate Run].
apply Bool.negb_true_iff in Z.
assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock s=?0)eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock].
destruct(evaluate(p,dec_clock s))as[[code|]u]eqn:B.
+ destruct code;try discriminate Run.
* eapply Desc;[eapply while_next_run;[exact V|exact Nz|exact Clock|exact B|auto]|exact Check|auto|exact Run].
* injection Run as <- _.
eapply Desc;[exact(while_body_run _ _ _ _ V Nz Clock)|exact Check|simpl;auto|exact B].
+ eapply Desc;[eapply while_next_run;[exact V|exact Nz|exact Clock|exact B|auto]|exact Check|auto|exact Run].
- destruct o as[[[dest|][handler|]]|];try discriminate Check.
destruct(OPT_MMAP _ _);[|discriminate Run].
destruct(lookup_code _ _ _)as[[body[ls sh]]|];[|discriminate Run].
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,_))as[[code|]u];[destruct code|];try discriminate Run.
destruct(negb _)in Run;discriminate Run.
- destruct(OPT_MMAP _ _)as[args|]eqn:A;[|discriminate Run].
destruct(lookup_code _ _ _)as[[body[ls sh]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Clock;[discriminate Run|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(body,_))as[[code|]u]eqn:B;[destruct code|];try discriminate Run.
destruct(_&&_)%bool eqn:S;[|discriminate Run].
apply Bool.andb_true_iff in S as[X Y];apply bool_decide_spec in X,Y.
destruct(evaluate(p,_))as[o next]eqn:Tail;injection Run as -> _.
eapply Desc;[eapply continuation_run;[exists args;eauto|exact B|exact X|exact Y]|exact Check|simpl;auto|exact Tail].
- destruct(eval s e)as[val|]eqn:E;[|discriminate Run].
destruct(_<=?_)in Run;[|discriminate Run];injection Run as <- <-.
exists e,s;split;[simpl;auto|split;[apply reached_root|exact E]].
Qed.
End Qcgx.

Module QaZK.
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
Import QN QT QU Qat QpH Quu Qou QaGS Qa0T Qs5 QFe Qac.

Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YFG {F}(s:state 64 F)arr(count lo hi:N):Prop:=
forall i,i<count ->exists ptr len,descriptor s arr(n2w i)ptr len /\
lo<=w2n ptr /\w2n ptr+w2n len<=hi.

Definition YcdY {F}(s:state 64 F)db arr count lo hi :=
Ywi s db(fun row=>exists i,i<count /\row=Yom arr(n2w i)) /\
YFG s arr count lo hi.

Local Lemma Ye1e {F}(s t:state 64 F)e out:
evaluate(panLang.Return e,s)=(Some(panSem.Return out),t) ->eval s e=Some out.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s e)as[v|]eqn:E;[|discriminate].
destruct(_<=?_);[intros[= <- _];reflexivity|discriminate].
Qed.

Local Example database_get_decl:
FLOOKUP Yi(strlit "htab_get")=
Some([(strlit "t",One);(strlit "key",One)],
(Yh guestFn_htab_get,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem YgWl {F}(s t:state 64 F)db hash arr count lo hi ptr len:
code s=Yi ->Ya s(strlit "db")db ->Ya s(strlit "hash")hash ->
YcdY s db arr count lo hi ->
evaluate(Yh guestFn_nodedb_lookup,s)=
(Some(panSem.Return(YW1(n2w 1)ptr len)),t) ->
exists i,i<count /\descriptor s arr(n2w i)ptr len /\lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros C DB Hash[Values Rows]Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(args & body & ls & shape & result & found & final & Args & Code & Get & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite DB,Hash in Args;injection Args as <-.
unfold lookup_code in Code;rewrite C,database_get_decl in Code.
destruct(_ && _)%bool;[injection Code as <- <- <-|discriminate Code].
lazymatch type of Get with evaluate(_,?st)=_=>set(entry:=st)in * end.
pose proof(YAJ entry found result C Get)as Frame.
destruct(YOj entry found result Get)
as[Miss|(at_hit & value & _ & _ & Hit)].
{ subst result.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval set_var set_locals locals]in Tail.
rewrite FLOOKUP_UPDATE in Tail.
change(evaluate(panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)]),
set_var(strlit "r")(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])(set_locals(locals s)found))=
(Some(panSem.Return(YW1(n2w 1)ptr len)),final))in Tail.
pose proof(Ye1e _ _ _ _ Tail)as Read;discriminate Read. }
subst result.
apply Y12 in Tail;[|reflexivity];destruct Tail as[NoneFound|Yes].
{ pose proof(Ye1e _ _ _ _ NoneFound)as Read;discriminate Read. }
lazymatch type of Yes with evaluate(_,?st)=_=>set(current:=st)in * end.
pose proof(Ye1e _ _ _ _ Yes)as Read.
destruct(Ydt6 current _ _ _ _ _ Read)as(_ & P & N).
destruct(YarT _ _ _ P)as(row & Address & _ & WordP).
assert(Binding:FLOOKUP(locals current)(strlit "r")=
Some(panSem.RStruct[ValWord(n2w 1);value]))by
(unfold current;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in Address;rewrite Binding in Address;injection Address as Pointer;subst value.
destruct(YarT _ _ _ N)as(pos & AddrN & _ & WordN).
cbn[eval extra.OPT_MMAP]in AddrN;rewrite Binding in AddrN.
change(Some(ValWord(row+(n2w 8+n2w 0))%w)=Some(ValWord pos))in AddrN.
rewrite(proj1 WORD_ADD_0)in AddrN;injection AddrN as LenCell;subst pos.
assert(Own:Ywi entry db(fun address=>exists i,i<count /\address=Yom arr(n2w i)))by exact Values.
destruct(YQM entry found db hash row _ C eq_refl eq_refl Own Get)as(i & I & ->).
destruct(Rows i I)as(p0 & n0 & [P0 N0] & Low & High).
change(memory(Yl found)(Yom arr(n2w i))=panSem.Word ptr)in WordP.
change(memory(Yl found)(Yom arr(n2w i)+n2w 8)%w=panSem.Word len)in WordN.
rewrite Frame in WordP,WordN.
change(memory s(Yom arr(n2w i))=panSem.Word ptr)in WordP.
change(memory s(Yom arr(n2w i)+n2w 8)%w=panSem.Word len)in WordN.
change(memory s(Yom arr(n2w i))=panSem.Word p0)in P0.
change(memory s(Yom arr(n2w i)+n2w 8)%w=panSem.Word n0)in N0.
rewrite WordP in P0;rewrite WordN in N0;injection P0 as <-;injection N0 as <-.
exists i;repeat split;assumption.
Qed.

Import Qcgx.
Local Definition YilD:exp 64:=panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)].
Local Definition YfL3:exp 64:=panLang.RStruct[Const(n2w 1);
panLang.Load One(RField 1(Var Local(strlit "r")));
panLang.Load One(Op asm.Add[RField 1(Var Local(strlit "r"));Const(n2w 8)])].

Lemma Yhqu {F}(s t:state 64 F)out:
evaluate(Yh guestFn_nodedb_lookup,s)=(Some(panSem.Return out),t) ->
out=YW1(n2w 0)(n2w 0)(n2w 0) \/
exists p n,out=panSem.RStruct[ValWord(n2w 1);p;n].
Proof.
intro Run.
destruct(YdPf(Yh guestFn_nodedb_lookup)s t out eq_refl Run)
as(e & entry & In & _ & Value).
change(List.In e[YilD;YfL3])in In.
destruct In as[<-|[<-|[]]].
- left;injection Value as <-;reflexivity.
- right;unfold YfL3 in Value.
lazymatch type of Value with eval _(panLang.RStruct[_;?p;?n])=_=>
remember p as ptr_expr in Value;remember n as len_expr in Value end.
cbn[eval extra.OPT_MMAP]in Value.
destruct(eval entry ptr_expr)as[p|],(eval entry len_expr)as[n|];try discriminate Value.
exists p,n;injection Value as <-;reflexivity.
Qed.
End QaZK.

Module QcUU.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaZK Quu QZ.

Open Scope N_scope.

Local Lemma YfOF {F}(s t:state 64 F)arr count lo hi slot:
w2n arr+16*count<=w2n slot ->
YFG s arr count lo hi ->
(forall a,a<>slot ->memory t a=memory s a) ->
YFG t arr count lo hi.
Proof.
intros Fits Rows Keep i I;destruct(Rows i I)as(p & n & Cell & Span).
exists p,n;split;[|exact Span].
unfold descriptor in *;rewrite !Keep;[exact Cell| |].
- intro E;apply(f_equal w2n)in E.
rewrite(proj2(Yzr arr i 8)),Yq in E by(pose proof(w2n_lt slot);lia);lia.
- intro E;apply(f_equal w2n)in E.
rewrite(proj1(Yzr arr i 8)),Yq in E by(pose proof(w2n_lt slot);lia);lia.
Qed.

Lemma Ylif {F}(s t:state 64 F)arr i lo hi:
w2n arr+16*(i+1)<=dimword 64 ->
YFG s arr i lo hi ->
(forall a,a<>Yom arr(n2w i) ->memory t a=memory s a) ->
YFG t arr i lo hi.
Proof.
intros Fit Rows Keep;apply(YfOF s t arr i lo hi(Yom arr(n2w i)));
[|exact Rows|exact Keep].
rewrite(proj1(Yzr arr i 8)),Yq by lia;lia.
Qed.

Theorem Ylib {F}(s t:state 64 F)arr p i begin finish lo hi:
w2n arr+16*(i+1)<=dimword 64 ->hi<dimword 64 ->
lo<=w2n p ->begin<=finish ->w2n p+finish<=hi ->
YFG s arr i lo hi ->
memory s(Yom arr(n2w i))=panSem.Word(p+n2w begin)%w ->
memory t(Yom arr(n2w i)+n2w 8)%w=panSem.Word(n2w(finish-begin)) ->
(forall a,a<>(Yom arr(n2w i)+n2w 8)%w ->memory t a=memory s a) ->
YFG t arr(i+1)lo hi.
Proof.
intros Fit Limit L Sorted R Rows Pending Length Keep.
assert(LengthAddress:w2n(Yom arr(n2w i)+n2w 8)%w=w2n arr+i*16+8).
{ rewrite(proj2(Yzr arr i 8)),Yq by lia;lia. }
assert(Older:YFG t arr i lo hi)
by(apply(YfOF s t arr i lo hi(Yom arr(n2w i)+n2w 8)%w);
[rewrite LengthAddress;lia|exact Rows|exact Keep]).
intros j J;destruct(N.eq_dec j i)as[->|Different];[|apply Older;lia].
exists(p+n2w begin)%w,(n2w(finish-begin));split.
- unfold descriptor;split;[rewrite Keep;[exact Pending|]|exact Length].
intro E;apply(f_equal w2n)in E;rewrite LengthAddress in E.
rewrite(proj1(Yzr arr i 8)),Yq in E by lia;lia.
- rewrite Yq,w2n_n2w,N.mod_small by lia;lia.
Qed.

Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.

Import QU QaF QVt Qg1 QUp Qbyy Qc2.

Definition YlSF i finish:prog 64:=
Store(YaYp(strlit i))(Op asm.Sub[loc finish;loc "prev"]).




Theorem YfGe {F}(s t:state 64 F)i_key finish_key arr i data previous limit lo hi:
0<i ->w2n arr+16*i<=dimword 64 ->hi<dimword 64 ->
lo<=w2n data ->w2n previous<=w2n limit ->w2n data+w2n limit<=hi ->
Ya s(strlit "arr")arr ->Ya s(strlit i_key)(n2w i) ->
Ya s(strlit finish_key)limit ->Ya s(strlit "prev")previous ->
YFG s arr(i-1)lo hi ->
memory s(Yom arr(n2w(i-1)))=panSem.Word(data+previous)%w ->
evaluate(YlSF i_key finish_key,s)=(None,t) ->
YFG t arr i lo hi /\
forall a,a<>(Yom arr(n2w(i-1))+n2w 8)%w ->memory t a=memory s a.
Proof.
intros Positive Fit Limit L Sorted R A I Fin Prev Rows Pending Run.
assert(Addr:eval s(YaYp(strlit i_key))=
Some(ValWord(Yom arr(n2w(i-1))+n2w 8)%w)).
{ rewrite(YdNu s _ _ _ A I),(proj2(Yzr arr(i-1)8)).
assert(Shift:i*16=(i-1)*16+16)by lia.
rewrite Shift,<-!word_add_n2w.
f_equal;f_equal;stack_removeProof.wring. }
assert(Val:eval s(Op asm.Sub[loc finish_key;loc "prev"])=
Some(ValWord(n2w(w2n limit-w2n previous)))).
{ unfold loc;cbn[eval extra.OPT_MMAP];rewrite Fin,Prev.
change(Some(ValWord(limit-previous)%w)=Some(ValWord(n2w(w2n limit-w2n previous)))).
rewrite <-(n2w_w2n(limit-previous)%w)at 1;rewrite word_sub_w2n by(apply WORD_LS;exact Sorted);reflexivity. }
destruct(YbE s t _ _ _ _ Addr Val Run)as(_ & Written & Keep).
split;[|exact Keep].
assert(Width:w2n arr+16*(i-1+1)<=dimword 64)by lia.
pose proof(Ylib s t arr data(i-1)(w2n previous)(w2n limit)lo hi
Width Limit L Sorted R Rows ltac:(rewrite n2w_w2n;exact Pending)Written Keep)as After.
replace(i-1+1)with i in After by lia;exact After.
Qed.

Theorem Ylie {F}(s t:state 64 F)arr i data offset lo hi:
w2n arr+16*(i+1)<=dimword 64 ->
Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w i) ->
Ya s(strlit "p")data ->Ya s(strlit "o")offset ->
YFG s arr i lo hi ->
evaluate(YgJf,s)=(None,t) ->
YFG t arr i lo hi /\
memory t(Yom arr(n2w i))=panSem.Word(data+offset)%w.
Proof.
intros Fit A I P Off Rows Run.
assert(Addr:eval s(indexed_address(strlit "arr")(strlit "i")16)=
Some(ValWord(Yom arr(n2w i))))by exact(Yud _ _ _ _ _ _ A I).
assert(Val:eval s(Op asm.Add[loc "p";loc "o"])=Some(ValWord(data+offset)%w)).
{ unfold loc;cbn[eval extra.OPT_MMAP];rewrite P,Off.
change(Some(ValWord(data+(offset+n2w 0))%w)=Some(ValWord(data+offset)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YbE s t _ _ _ _ Addr Val Run)as(_ & Ptr & Keep).
exact(conj(Ylif s t arr i lo hi Fit Rows Keep)Ptr).
Qed.
End QcUU.

Module Qdla.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.
Import panSem panProps.
Import QUp QXB Q8l QcUU QaZK Quu QN QT QU QaC Qbd QaY QaF QbN Q75 QZ QaJ QaNg Qc2 Qa0 Qgk Qd3.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition Yg9N:exp 64:=
Cmp asm.NotEqual(Const(n2w 0))
(Op asm.Or[Cmp asm.Lower(loc "o")(loc "first");Cmp asm.Lower(loc "len")(loc "o");
Cmp asm.Lower(loc "o")(loc "prev")]).

Local Lemma Yh0x {F}(s t:state 64 F)first last next len:
code s=Yi ->Ya s(strlit "first")first ->
Ya s(strlit "prev")last ->Ya s(strlit "o")next ->Ya s(strlit "len")len ->
evaluate(Ybzl,s)=(None,t) ->
t=s /\w2n first<=w2n next /\w2n next<=w2n len /\w2n last<=w2n next.
Proof.
intros C Fst Prev Next Len Run.
change(evaluate(If Yg9N(discard "ssz_fail"[Const(n2w 23)])panLang.Skip,s)=(None,t))in Run.
pose proof(YbKE s t _ _ C Run)as Guard.
rewrite(YTj _ _ _ _ Guard),evaluate_eqn in Run;injection Run as <-.
split;[reflexivity|].
unfold Yg9N,loc in Guard;cbn[eval extra.OPT_MMAP]in Guard;rewrite Fst,Prev,Next,Len in Guard.
cbn[ValWord asm.word_cmp]in Guard;rewrite !word_lo_w2n in Guard.
destruct(N.ltb_spec(w2n next)(w2n first)),(N.ltb_spec(w2n len)(w2n next)),
(N.ltb_spec(w2n next)(w2n last));try discriminate Guard;lia.
Qed.

Local Lemma Ylig {F}(s:state 64 F)i:
i<1073741824 ->Ya s(strlit "i")(n2w i) ->
eval s(Cmp asm.Less(Const(n2w 0))(loc "i"))=Some(ValWord(if 0<?i then n2w 1 else n2w 0)).
Proof.
intros Small I;cbn[loc eval];rewrite I;cbn[ValWord asm.word_cmp];rewrite word_lt_Zs.
unfold Zs;change(INT_MIN 64)with 9223372036854775808.
rewrite word_0_n2w,w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 i);[lia|].
change((9223372036854775808<=?0)%N)with false.
assert(Same:((Z.of_N 0<?Z.of_N i)%Z)=(0<?i)%N).
{ destruct(Z.ltb_spec(Z.of_N 0)(Z.of_N i)),(N.ltb_spec 0 i);try lia;reflexivity. }
change(Some(ValWord(if(Z.of_N 0 <? Z.of_N i)%Z then(n2w 1:word 64)else n2w 0)) =
Some(ValWord(if(0 <? i)%N then(n2w 1:word 64)else n2w 0))).
rewrite Same;reflexivity.
Qed.

Definition YdLf {F}(s:state 64 F)arr data i previous lo hi:Prop:=
YFG s arr(i-1)lo hi /\
(i=0 \/memory s(Yom arr(n2w(i-1)))=panSem.Word(data+previous)%w).

Theorem Yh0w {F}(s t:state 64 F)arr data len first j previous lo hi:
code s=Yi ->j<1073741824 ->w2n arr+16*(j+1)<=dimword 64 ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->
Ya s(strlit "arr")arr ->Ya s(strlit "p")data ->Ya s(strlit "len")len ->
Ya s(strlit "first")first ->Ya s(strlit "i")(n2w j) ->
Ya s(strlit "prev")previous ->YdLf s arr data j previous lo hi ->
evaluate(split_row,s)=(None,t) ->
exists next,Ya t(strlit "i")(n2w(j+1)) /\Ya t(strlit "prev")next /\
w2n next<=w2n len /\YdLf t arr data(j+1)next lo hi.
Proof.
intros C Small Fit L R Limit A P Len First I Prev[Rows Pending]Run.
pose proof Run as Whole.
rewrite YcB5 in Run.
destruct(YdH _ _ _ _ _ _ Run)as(v & final & Value & Body & ->).
destruct(Yxb _ _ _ _ Value)as(next & ->).
set(entry:=set_var(strlit "o")(ValWord next)s)in *.
assert(LoadLocal:forall k w,k<>strlit "o" ->Ya s k w ->Ya entry k w)
by(intros k w Different W;apply Yav;[congruence|exact W]).
assert(Ae:Ya entry(strlit "arr")arr)by(apply LoadLocal;[discriminate|exact A]).
assert(Pe:Ya entry(strlit "p")data)by(apply LoadLocal;[discriminate|exact P]).
assert(Ie:Ya entry(strlit "i")(n2w j))by(apply LoadLocal;[discriminate|exact I]).
assert(Oe:Ya entry(strlit "o")next)by apply YaS.
destruct(Ya3 _ _ _ _ Body)as(checked & Check & Tail).
destruct(Yh0x entry checked first previous next len C
(LoadLocal(strlit "first")first ltac:(discriminate)First)
(LoadLocal(strlit "prev")previous ltac:(discriminate)Prev)Oe
(LoadLocal(strlit "len")len ltac:(discriminate)Len)Check)as(-> & Starts & Bounds & Increasing).
destruct(Ya3 _ _ _ _ Tail)as(mid & Maybe & Rest).
assert(BeforePointer:YFG mid arr j lo hi /\locals mid=locals entry).
{ unfold YajS in Maybe;rewrite(evaluate_eqn(If _ _ _))in Maybe;cbn[evaluate_body]in Maybe.
rewrite(Ylig _ _ Small Ie)in Maybe.
destruct(N.ltb_spec 0 j)as[Pos|Zero]in Maybe.
- change(evaluate(YdNg,entry)=(None,mid))in Maybe.
split.
+ apply(proj1(YfGe entry mid "i" "o" arr j data previous next lo hi
Pos ltac:(lia)Limit L Increasing ltac:(lia)Ae Ie Oe
(LoadLocal(strlit "prev")previous ltac:(discriminate)Prev)Rows ltac:(destruct Pending;[lia|assumption])Maybe)).
+ exact(proj1(Ybi _ _ _ _ Maybe)).
- change(evaluate(panLang.Skip,entry)=(None,mid))in Maybe;rewrite evaluate_eqn in Maybe.
injection Maybe as <-;split;[intros i Earlier;lia|reflexivity]. }
destruct BeforePointer as(PreviousRows & Loc).
destruct(Ya3 _ _ _ _ Rest)as(u & Put & Advance).
assert(Fixed:forall k w,Ya entry k w ->Ya mid k w)
by(intros k w W;unfold Ya;rewrite Loc;exact W).
destruct(Ylie mid u arr j data next lo hi Fit(Fixed _ _ Ae)
(Fixed _ _ Ie)(Fixed _ _ Pe)(Fixed _ _ Oe)PreviousRows Put)as(Completed & Pointer).
destruct(Ya3 _ _ _ _ Advance)as(moved & MovePrev & Bump).
destruct(YcU _ _ _ _ MovePrev)as(o & Read & ->).
cbn[loc eval]in Read;rewrite(proj1(Ybi _ _ _ _ Put)),Loc,Oe in Read;injection Read as <-.
destruct(YcU _ _ _ _ Bump)as(idx & _ & ->).
exists next;split.
- pose proof(YhS(strlit "i")split_row 1 eq_refl s _ I)as Step.
rewrite Whole,word_add_n2w in Step;exact Step.
- split.
+ apply YcI;[discriminate|apply Yav;[discriminate|apply YaS]].
+ split;[exact Bounds|split;rewrite N.add_sub;[exact Completed|right;exact Pointer]].
Qed.
End Qdla.

Module Qdlb.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QUp QXB Qbyy QcUU Qdla QaZK Quu QN QT QU Qbd QaY QaF QaJ Qak QaX Qav Qdf QaP Qc2.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma Ylg0 k:
List.In k(List.map strlit["arr";"p";"len";"first";"count"]) ->
QaP.framed k split_row=true.
Proof. intros[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity. Qed.

Theorem Yh0y {F}(s t:state 64 F)arr data len first n i prev lo hi:
code s=Yi ->n<1073741824 ->i<=n ->w2n arr+16*n<=dimword 64 ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->
Ya s(strlit "arr")arr ->Ya s(strlit "p")data ->Ya s(strlit "len")len ->
Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->
Ya s(strlit "i")(n2w i) ->Ya s(strlit "prev")prev ->w2n prev<=w2n len ->
YdLf s arr data i prev lo hi ->
evaluate(While YSG split_row,s)=(None,t) ->
exists last,Ya t(strlit "prev")last /\w2n last<=w2n len /\YdLf t arr data n last lo hi.
Proof.
intros C Small Le Fits L R Limit A P Len First Count I Prev PrevLen Rows Run.
revert C i Le A P Len First Count I prev Prev PrevLen Rows Run.
remember(clock s)as fuel eqn:Fuel;revert s Fuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s Fuel Code i Le Arr Data Len First Count I prev Prev PrevLen Rows Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ye9A s i n I Count Le Small)in Run.
destruct(N.ltb_spec i n)as[More|Done]in Run.
2:{ injection Run as <-;assert(Same:i=n)by lia;subst i;exists prev;auto. }
cbn[ValWord negb]in Run.
change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_row,dec_clock s))as[[ret|]u]eqn:E in Run.
{ pose proof(YfQ split_row eq_refl _ _ _ E)as Flow.
destruct ret;try exact(ltac:(contradiction)).
all:discriminate Run. }
destruct(Yh0w(dec_clock s)u arr data len first i prev lo hi Code
ltac:(lia)ltac:(lia)L R Limit Arr Data Len First I Prev Rows E)as(next & Ix & Previous & NextLen & Filled).
assert(Keep:forall k w,List.In k(List.map strlit["arr";"p";"len";"first";"count"]) ->
Ya s k w ->Ya u k w).
{ intros k w Member Old;unfold Ya;rewrite(QaP.Ybl k split_row
(Ylg0 k Member)(dec_clock s)u None E Logic.I);exact Old. }
pose proof(panSem.evaluate_clock _ _ _ _ E)as Bound;change(clock u<=clock s-1)in Bound.
refine(IH(clock u)ltac:(lia)u eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ E)Code)
(i+1)_ _ _ _ _ _ Ix next Previous NextLen Filled Run).
- lia.
- exact(Keep(strlit "arr")arr ltac:(cbn;auto)Arr).
- exact(Keep(strlit "p")data ltac:(cbn;auto)Data).
- exact(Keep(strlit "len")len ltac:(cbn;auto)Len).
- exact(Keep(strlit "first")first ltac:(cbn;auto)First).
- exact(Keep(strlit "count") (n2w n)ltac:(cbn;auto 8)Count).
Qed.

Theorem YkQ7 {F}(s t:state 64 F)arr data len first n lo hi ret:
code s=Yi ->0<n<1073741824 ->w2n arr+16*n<=dimword 64 ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->w2n first<=w2n len ->
Ya s(strlit "arr")arr ->Ya s(strlit "p")data ->Ya s(strlit "len")len ->
Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->
evaluate(Ya9R,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord arr;ValWord(n2w n)] /\YFG t arr n lo hi.
Proof.
intros C CountFit Fits L R Limit Range A P Len Fst Count Run.
rewrite YcBZ in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i & u & [= <-] & Body & ->).
set(init:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(value & z & V & Tail & ->).
assert(F0:Ya init(strlit "first")first)by(apply Yav;[discriminate|exact Fst]).
cbn[loc eval]in V;rewrite F0 in V;injection V as <-.
set(entry:=set_var(strlit "prev")(ValWord first)init)in *.
destruct(Qav.Ydl(While YSG split_row)_ _ _ _
(fun st fin r E=>YfQ(While YSG split_row)eq_refl st fin(Some(panSem.Return r))E)
Tail)as(loop_end & Loop & Finish).
assert(Fixed:forall k w,k<>strlit "i" ->k<>strlit "prev" ->Ya s k w ->Ya entry k w).
{ intros k w I Prev W;apply Yav;[congruence|apply Yav;[congruence|exact W]]. }
assert(Ae:Ya entry(strlit "arr")arr)by(apply Fixed;[discriminate|discriminate|exact A]).
assert(Le:Ya entry(strlit "len")len)by(apply Fixed;[discriminate|discriminate|exact Len]).
assert(Ce:Ya entry(strlit "count")(n2w n))by(apply Fixed;[discriminate|discriminate|exact Count]).
destruct(Yh0y entry loop_end arr data len first n 0 first lo hi C
(proj2 CountFit)ltac:(lia)Fits L R Limit Ae
ltac:(apply Fixed;[discriminate|discriminate|exact P])Le
ltac:(apply Fixed;[discriminate|discriminate|exact Fst])Ce
ltac:(apply Yav;[discriminate|apply YaS])ltac:(apply YaS)Range
ltac:(split;[intros j J;lia|auto])Loop)as(last_offset & Saved & Below & [Rows Pending]).
assert(AtEnd:forall key w,QaP.framed key(While YSG split_row)=true ->
Ya entry key w ->Ya loop_end key w).
{ intros key w Checked Old;unfold Ya;rewrite(QaP.Ybl key(While YSG split_row)
Checked entry loop_end None Loop Logic.I);exact Old. }
assert(Az:Ya loop_end(strlit "arr")arr)by exact(AtEnd(strlit "arr")arr eq_refl Ae).
assert(Nz:Ya loop_end(strlit "count")(n2w n))by exact(AtEnd(strlit "count") (n2w n)eq_refl Ce).
destruct(YcM _ _ _ _ _ _ Finish)as(closed & Store & Exit).
destruct(YfGe loop_end closed "count" "len" arr n data last_offset len lo hi
(proj1 CountFit)Fits Limit L Below R Az Nz(AtEnd(strlit "len")len eq_refl Le)Saved Rows
ltac:(destruct Pending;[lia|assumption])Store)as(AllRows & _).
destruct(Ybi _ _ _ _ Store)as(Loc & _).
unfold Ycbs in Exit;rewrite evaluate_eqn in Exit;cbn[evaluate_body eval extra.OPT_MMAP loc]in Exit.
rewrite Loc,Az,Nz in Exit;cbn[option.OPTION_BIND]in Exit.
destruct(_<=?_)in Exit;[injection Exit as <- <-|discriminate Exit].
exact(conj eq_refl AllRows).
Qed.
End Qdlb.

Module Qdlc.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.

Import panLang.
Import Ast.
Import panSem panProps.
Import QWk QcCm QUp Q8l Qbyy Qdlb QVt QQ QaZK Quu QN QT QU Qat Qbd QaNg QaB QpH Qc2 Qa0 Qad Qae QaX.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma Ye1b {F}(s t:state 64 F)g error next ret:
code s=Yi ->
evaluate(Seq(If g(discard "ssz_fail"[Const error])panLang.Skip)next,s)=
(Some(panSem.Return ret),t) ->
eval s g=Some(ValWord(n2w 0)) /\evaluate(next,s)=(Some(panSem.Return ret),t).
Proof.
intros C Run.
destruct(YaB(If g(discard "ssz_fail"[Const error])panLang.Skip)next s t ret eq_refl Run)
as(u & Guard & Rest).
pose proof(YbKE s u g error C Guard)as No.
rewrite(YTj _ _ _ _ No),evaluate_eqn in Guard;injection Guard as <-.
exact(conj No Rest).
Qed.

Local Definition first_offset_test:exp 64:=
Cmp asm.NotEqual(Const(n2w 0))
(Op asm.Or[Cmp asm.Equal(loc "first")(Const(n2w 0));
Cmp asm.NotEqual(Op asm.And[loc "first";Const(n2w 3)])(Const(n2w 0));
Cmp asm.Lower(loc "len")(loc "first")]).

Lemma YhZL {F}(s:state 64 F)first len:
Ya s(strlit "first")first ->Ya s(strlit "len")len ->
eval s first_offset_test=Some(ValWord(n2w 0)) ->
4<=w2n first /\w2n first<=w2n len.
Proof.
intros First Len Check.
unfold first_offset_test,loc in Check;cbn[eval extra.OPT_MMAP]in Check;rewrite First,Len in Check.
cbn[ValWord asm.word_cmp]in Check;rewrite word_lo_w2n in Check.
assert(MaskWord:(first && (n2w 3 && word_1comp(n2w 0)))%w=(first && n2w 3)%w).
{ apply(f_equal(fun x=>word_and first x));vm_compute;reflexivity. }
change(Some(ValWord(if negb(bool_decide((n2w 0:word 64)=
((if bool_decide(first=n2w 0)then n2w 1 else n2w 0) ||
((if negb(bool_decide((first && (n2w 3 && word_1comp(n2w 0)))%w=(n2w 0:word 64)))then n2w 1 else n2w 0) ||
((if w2n len<?w2n first then n2w 1 else n2w 0) || n2w 0)))%w))
then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)))in Check.
rewrite MaskWord in Check.
destruct(bool_decide(first=n2w 0))eqn:Zero,
(bool_decide((first && n2w 3)%w=(n2w 0:word 64)))eqn:Aligned,
(N.ltb_spec(w2n len)(w2n first))as[Large|Fit];try discriminate Check.
assert(Nonzero:first<>n2w 0).
{ intro H;pose proof(proj2(bool_decide_spec _)H)as Eq;congruence. }
apply bool_decide_spec in Aligned.
assert(A:aligned 2 first).
{ apply aligned_bitwise_and;change((first && n2w 3)%w=n2w 0);exact Aligned. }
apply aligned_iff in A;change(w2n first mod 4=0)in A.
split;[|exact Fit].
destruct(N.lt_ge_cases(w2n first)4)as[H|H];[|exact H].
rewrite N.mod_small in A by exact H.
exfalso;apply Nonzero;exact(proj1(w2n_11 first(n2w 0))A).
Qed.

Local Lemma YlQx {F}(s t:state 64 F)data len first n lo hi base ret:
mapped s ->Yo s base ->8<=w2n base<=w2n Yy ->
0<n<1073741824 ->lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->
w2n first<=w2n len ->
Ya s(strlit "p")data ->Ya s(strlit "len")len ->
Ya s(strlit "first")first ->Ya s(strlit "count")(n2w n) ->
evaluate(YaEn,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord base;ValWord(n2w n)] /\
YFG t base n lo hi /\YaFF s t base.
Proof.
intros M Hp Base CountFit L R Limit FirstBound P Len First Count Run.
pose proof(Yg9c s t ret base n M Hp Base Count(proj2 CountFit)Run)as Keep.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(args & pc & ls & rt & val & u & final & Args & Look & Call & Rest & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Count in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Yet in Look.
destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdK st u _ val(proj1 M)
eq_refl Call)as(arr & H & Fit & Frontier & -> & Mem & G)end.
change(Yo s arr)in H;unfold Yo in Hp,H;rewrite Hp in H;injection H as <-.
assert(Extent:w2n base+16*n<=dimword 64).
{ specialize(Fit(proj2 Base)).
change(w2n base+w2n((n2w n:word 64)*n2w 16)%w<=
w2n(Yaa base((n2w n:word 64)*n2w 16)%w))in Fit.
assert(Bytes:w2n((n2w n:word 64)*n2w 16)%w=16*n).
{ rewrite word_mul_n2w,w2n_n2w,N.mod_small by
(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Bytes in Fit.
pose proof(w2n_lt(Yaa base((n2w n:word 64)*n2w 16)%w));lia. }
lazymatch type of Rest with evaluate(_,?st)=_=>set(entry:=st)in Rest end.
assert(Context:forall key w,key<>strlit "arr" ->Ya s key w ->Ya entry key w).
{ intros key w Different W;apply Yav;[congruence|exact W]. }
destruct(YkQ7 entry final base data len first n lo hi ret
(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))CountFit Extent L R Limit FirstBound
(YaS _ _ _)
(Context(strlit "p")data ltac:(discriminate)P)
(Context(strlit "len")len ltac:(discriminate)Len)
(Context(strlit "first")first ltac:(discriminate)First)
(Context(strlit "count") (n2w n)ltac:(discriminate)Count)Rest)as(Result & Rows).
exact(conj Result(conj Rows Keep)).
Qed.

Theorem YkR4 {F}(s t:state 64 F)data len lo hi base ret:
mapped s ->Yo s base ->8<=w2n base<=w2n Yy ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->
Ya s(strlit "p")data ->Ya s(strlit "len")len ->
evaluate(Ydff,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=panSem.RStruct[ValWord arr;ValWord(n2w n)] /\
n<1073741824 /\YFG t arr n lo hi /\YaFF s t base.
Proof.
intros M Hp Base L R Limit P Len Run.
change(evaluate(Seq(If(Cmp asm.Equal(loc "len")(Const(n2w 0)))
(panLang.Return(panLang.RStruct[Const(n2w 0);Const(n2w 0)]))panLang.Skip)YbKC,s)=
(Some(panSem.Return ret),t))in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run.
rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval loc]in Run.
rewrite Len in Run;cbn[ValWord asm.word_cmp]in Run.
destruct(bool_decide(len=n2w 0))eqn:Empty in Run.
{ cbn[ValWord negb]in Run.
change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval extra.OPT_MMAP option_map option.OPTION_BIND]in Run.
destruct(_<=?_)in Run;[injection Run as <- <-|discriminate Run].
exists(n2w 0),0;split;[reflexivity|split;[lia|split;[intros i Below;lia|intros a _;reflexivity]]]. }
cbn[ValWord negb]in Run.
change(bool_decide((n2w 0:word 64)=n2w 0))with true in Run;cbn[negb]in Run.
rewrite(evaluate_eqn panLang.Skip)in Run.
change(evaluate(Seq(If(Cmp asm.Lower(loc "len")(Const(n2w 4)))
(discard "ssz_fail"[Const(n2w 20)])panLang.Skip)YdIl,s)=
(Some(panSem.Return ret),t))in Run.
destruct(Ye1b s t _ _ _ _(proj1 M)Run)as(_ & Offset).
destruct(returned_decl(strlit "first")One YeMb YeMc s t ret Offset)
as(raw & after_first & Raw & Body & ->).
destruct(installed_split_first F s raw Raw)as(first & -> & Width).
set(first_entry:=set_var(strlit "first")(ValWord first)s)in *.
change(evaluate(Seq(If first_offset_test(discard "ssz_fail"[Const(n2w 21)])panLang.Skip)
count_binding,first_entry)=(Some(panSem.Return ret),after_first))in Body.
destruct(Ye1b first_entry after_first _ _ _ _(proj1 M)Body)as(Check & BindCount).
assert(LenFirst:Ya first_entry(strlit "len")len)by(apply Yav;[discriminate|exact Len]).
destruct(YhZL first_entry first len(YaS _ _ _)LenFirst Check)
as(FirstMin & FirstBound).
destruct(returned_decl(strlit "count")One YdoO count_body first_entry after_first ret BindCount)
as(count & Yce3 & Read & Tail & ->).
cbn[YdoO count_binding YbKC Ydff Yh guestFn_ssz_split_var_list
panLang.body eval]in Read.
unfold first_entry in Read.
rewrite(YaS s(strlit "first")first)in Read;injection Read as <-.
set(n:=w2n first/4)in *.
assert(CountFit:0<n<1073741824).
{ change(w2n first<4294967296)in Width;unfold n;lia. }
assert(CountWord:word_lsr first 2=n2w n).
{ apply w2n_11;rewrite w2n_lsr,w2n_n2w,N.mod_small by
(change(dimword 64)with 18446744073709551616;lia);reflexivity. }
change(evaluate(count_body,set_var(strlit "count")(ValWord(word_lsr first 2))first_entry)=
(Some(panSem.Return ret),Yce3))in Tail.
rewrite CountWord in Tail.
set(entry:=set_var(strlit "count")(ValWord(n2w n))first_entry)in *.
change(evaluate(Seq(If(Cmp asm.Lower(loc "lim")(loc "count"))
(discard "ssz_fail"[Const(n2w 22)])panLang.Skip)YaEn,entry)=
(Some(panSem.Return ret),Yce3))in Tail.
destruct(Ye1b entry Yce3 _ _ _ _(proj1 M)Tail)as(_ & Alloc).
assert(Context:forall key w,key<>strlit "count" ->key<>strlit "first" ->
Ya s key w ->Ya entry key w).
{ intros key w Count First W;apply Yav;[congruence|apply Yav;[congruence|exact W]]. }
destruct(YlQx entry Yce3 data len first n lo hi base ret
M Hp Base CountFit L R Limit FirstBound
(Context(strlit "p")data ltac:(discriminate)ltac:(discriminate)P)
(Context(strlit "len")len ltac:(discriminate)ltac:(discriminate)Len)
ltac:(apply Yav;[discriminate|apply YaS]) (YaS _ _ _)Alloc)
as(Result & Rows & Keep).
exists base,n;exact(conj Result(conj(proj2 CountFit)(conj Rows Keep))).
Qed.
End Qdlc.

Module Qdld.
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
Import Qdlc QbmQ QaZK Qad QVt QcCm QQ QN QT QU Qbd Qat Qa49 Qbe Qag QUp Qae Qc2 QbV7 Qbti QaS Quu.

Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YkRX {F}(s t:state 64 F)data len lim lo hi base ret:
mapped s ->Yo s base ->8<=w2n base<=w2n Yy ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<dimword 64 ->w2n len<=2^32 ->
Ya s(strlit "p")data ->Ya s(strlit "len")len ->Ya s(strlit "lim")lim ->
evaluate(Yh guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->
exists arr n,ret=panSem.RStruct[ValWord arr;ValWord(n2w n)] /\
n<1073741824 /\YFG t arr n lo hi /\(0<n ->arr=base) /\
YaG(w2n arr+16*n)(globals t) /\YaFF s t base.
Proof.
intros M Hp Base L R Limit Width P Len Lim Run.
change(evaluate(DecCall(strlit "r")(Comb[One;One])(strlit "ssz_split_var_list")
[loc "p";loc "len";loc "lim"]YcKd,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(args & pc & ls & rt & val & u & final & Args & Look & Call & Rest & ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite P,Len,Lim in Args;injection Args as <-.
rewrite(proj1 M)in Look;destruct(YdLy _ _ _ _ _ _ Look)as[-> ->].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Pe:Ya entry(strlit "p")data)
by(unfold Ya,entry;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Le:Ya entry(strlit "len")len)
by(unfold Ya,entry;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YkR4 entry u data len lo hi base val M Hp Base L R Limit Pe Le Call)
as(arr & n & Result & Count & Rows & Keep).
lazymatch type of Rest with evaluate(_,?st)=_=>set(YaSe:=st)in Rest end.
assert(Val:FLOOKUP(locals YaSe)(strlit "r")=Some val)
by(unfold YaSe;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yfyu YaSe final val ret Val Rest)as ->.
destruct(YeBB entry u base data len val M Hp(proj2 Base)Pe Le Width Call)
as(a & cnt & Answer & CntFit & _ & Origin & Allocated).
unfold Y9e in Answer;rewrite Result in Answer.
injection Answer as PtrEq CountEq;subst a.
rewrite !N.mod_small in CountEq by(change(dimword 64)with 18446744073709551616;lia).
subst cnt.
assert(C:code YaSe=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
pose proof(Ydf _(YbP 3)
YcKd eq_refl YaSe final _ C Rest)as Frame.
pose proof(f_equal fst Frame)as Mem;change(memory final=memory u)in Mem.
pose proof(f_equal snd Frame)as Global;change(globals final=globals u)in Global.
exists arr,n;split;[exact Result|split;[exact Count|split]].
- change(YFG final arr n lo hi);intros i Below.
destruct(Rows i Below)as(q & sz & Ptr & Size & Bounds).
exists q,sz;unfold descriptor;rewrite Mem;exact(conj Ptr(conj Size Bounds)).
- split;[exact Origin|split].
+ change(YaG(w2n arr+16*n)(globals final));rewrite Global;exact Allocated.
+ intros a Before;change(memory final a=memory s a);rewrite Mem;exact(Keep a Before).
Qed.
End Qdld.

Module Qdle.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcUT QcC5 Qdld QaZK QbkT QbkS QEE Qa1H Qa1I Qa2 QaS QQ QG QJ Qad Qab QN QT QU Qbd QaY QZ Qc2 Qak QaF QaJ QbN Quu Qae QUp QdK QbP.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition Yd5J:=match YbBh with
|DecCall _ _ _ _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.

Local Definition Ycd0 off index:prog 64:=
panLang.Store(increment(strlit "si")(n2w off))(RField index(loc "st0")).

Local Definition Yhrc:prog 64:=
Seq(Ycd0 40 0)(Seq(Ycd0 48 1)Yd5J).

Local Definition Yhqw:=Op Add[loc "wp";loc "w0"].
Local Definition Yhqx:=Op Sub[loc "w1";loc "w0"].

Local Lemma YlQB:YbBh=
DecCall(strlit "st0")(Comb[One;One])(strlit "decode_bytes_list")
[Yhqw;Yhqx;Const(n2w 9223372036854775807);Const(n2w 1024)]
Yhrc.
Proof. reflexivity. Qed.

Local Lemma YlPS:Yawi 56[]Yd5J.
Proof. verify_input_tail. Qed.

Local Lemma Yllv(data len:word 64)pc ls rt:
lookup_code Yi(strlit "decode_bytes_list")
[ValWord data;ValWord len;ValWord(n2w 9223372036854775807);ValWord(n2w 1024)]=Some(pc,(ls,rt)) ->
pc=Yh guestFn_decode_bytes_list /\
ls=(FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord len)
|+ (strlit "lim",ValWord(n2w 9223372036854775807)) |+ (strlit "maxb",ValWord(n2w 1024))).
Proof.
assert(Fn:FLOOKUP Yi(strlit "decode_bytes_list")=Some
([(strlit "p",One);(strlit "len",One);(strlit "lim",One);(strlit "maxb",One)],
(Yh guestFn_decode_bytes_list,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;destruct(_ && _)%bool;[intros[= <- <- <-];auto|discriminate].
Qed.

Local Lemma YlTk {F}(s t:state 64 F)si arr n:
w2n si+96<dimword 64 ->Ya s(strlit "si")si ->
FLOOKUP(locals s)(strlit "st0")=Some(panSem.RStruct[ValWord arr;ValWord(n2w n)]) ->
evaluate(Seq(Ycd0 40 0)(Ycd0 48 1),s)=(None,t) ->
memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\
locals t=locals s /\globals t=globals s /\
(forall a,a<>(si+n2w 40)%w ->a<>(si+n2w 48)%w ->memory t a=memory s a).
Proof.
intros Fit Si Pair Run;destruct(Ya3 _ _ _ _ Run)as(u & Put40 & Put48).
destruct(Ybi _ _ _ _ Put40)as(L & G).
destruct(Ybi _ _ _ _ Put48)as(L' & G').
assert(V40:eval s(RField 0(loc "st0"))=Some(ValWord arr))
by(cbn[eval loc];rewrite Pair;reflexivity).
assert(V48:eval u(RField 1(loc "st0"))=Some(ValWord(n2w n)))
by(cbn[eval loc];rewrite L,Pair;reflexivity).
assert(Siu:Ya u(strlit "si")si)by(unfold Ya;rewrite L;exact Si).
destruct(YbE s u _ _ _ _(Ybc _ _ _ _ Si)V40 Put40)as(_ & A & Frame1).
destruct(YbE u t _ _ _ _(Ybc _ _ _ _ Siu)V48 Put48)as(_ & B & Frame2).
split.
{ rewrite Frame2;[exact A|].
intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
split;[exact B|split;[congruence|split;[congruence|]]].
intros a N1 N2;rewrite Frame2,Frame1 by assumption;reflexivity.
Qed.

Theorem YkO7 {F}(start s t:state 64 F) (wp wlen w1 si hp scratch:word 64)lo hi ret:
mapped start ->reached QG.entry_call start YbBh s ->
Yo s hp ->w2n scratch+40<=w2n si ->w2n si+96<=w2n hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
lo<=w2n wp ->w2n wp+w2n wlen<=hi ->hi<=2^32 ->12<=w2n w1<=w2n wlen ->
Ya s(strlit "wp")wp ->Ya s(strlit "w0")(n2w 12) ->Ya s(strlit "w1")w1 ->
Ya s(strlit "si")si ->
evaluate(YbBh,s)=(Some(panSem.Return ret),t) ->
exists arr n,n<1073741824 /\memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\YFG t arr n lo hi /\
(0<n ->arr=hp) /\YaG(w2n arr+16*n)(globals t).
Proof.
intros M At Hp ScSi SiHp Heap Sc L R Limit Order Wp W0 W1 Si Run.
rewrite YlQB in At,Run.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At Run)
as(args & pc & ls & rt & val & u & final & Args & Look & _ & Call & _ & StoresAt & Stores & ->).
set(p:=(wp+n2w 12)%w);set(len:=(w1-n2w 12)%w).
cbn[extra.OPT_MMAP Yhqw Yhqx loc eval]in Args;rewrite Wp,W0,W1 in Args.
change(Some[ValWord(wp+(n2w 12+n2w 0))%w;ValWord len;
ValWord(n2w 9223372036854775807);ValWord(n2w 1024)]=Some args)in Args.
rewrite(proj1 WORD_ADD_0)in Args;change(wp+n2w 12)%w with p in Args;injection Args as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
rewrite(proj1 Ms)in Look.
destruct(Yllv _ _ _ _ _ Look)as[-> ->].
assert(Limit64:hi<dimword 64)by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Limit;lia).
destruct(Yhrd wp wlen(n2w 12)w1 lo hi L R Limit64(proj1 Order)(proj2 Order))as(Plo & Phi).
change(lo<=w2n p)in Plo;change(w2n p+w2n len<=hi)in Phi.
assert(LenFit:w2n len<=2^32)by(pose proof(N.le_0_l(w2n p));lia).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YkRX entry u p len(n2w 9223372036854775807)lo hi hp val
Ms Hp ltac:(lia)Plo Phi Limit64 LenFit ltac:(reflexivity)ltac:(reflexivity)ltac:(reflexivity)Call)
as(arr & n & -> & Count & Rows & Origin & Allocated & _).
assert(HPu:YaG(w2n hp)(globals u)).
{ exact(Qa1I.decoder_heap_sound(w2n hp)(strlit "decode_bytes_list")eq_refl
_ _ _ _ Look(dec_clock s)u _ Ms ltac:(exists hp;split;[exact Hp|lia])Call). }
pose proof(Ybw(strlit "ssz_offs")6(strlit "decode_bytes_list")eq_refl
_ _ _ _ Look entry u _(proj1 Ms)Call)as Scu.
lazymatch type of Stores with evaluate(_,?st)=_=>set(put_entry:=st)in * end.
assert(Sie:Ya put_entry(strlit "si")si)by(apply Yav;[discriminate|exact Si]).
assert(Pair:FLOOKUP(locals put_entry)(strlit "st0")=
Some(panSem.RStruct[ValWord arr;ValWord(n2w n)]))
by(unfold put_entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold Yhrc in Stores,StoresAt.
destruct(YcM _ _ _ _ _ _ Stores)as(half & S40 & Rest).
destruct(YcM _ _ _ _ _ _ Rest)as(done & S48 & Tail).
assert(Both:evaluate(Seq(Ycd0 40 0)(Ycd0 48 1),put_entry)=(None,done))
by(unfold Ycd0;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,S40;exact S48).
destruct(YlTk put_entry done si arr n ltac:(pose proof(w2n_lt hp);lia)Sie Pair Both)as(A & B & Loc & G & Keep).
assert(Done:reached QG.entry_call start Yd5J done).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ S48)].
eapply reached_child;[exact StoresAt|exact(seq_right_run _ _ _ _ S40)]. }
assert(Frame:forall a,w2n scratch+40<=w2n a ->
(w2n a<w2n si+56 \/w2n si+96<=w2n a) ->
YaG(w2n a+8)(globals u) ->memory final a=memory done a).
{ intros a Low Sep H.
apply(YlPS F start done final si a scratch ret M Done);[|pose proof(w2n_lt hp);lia|exact Low|exact Sep|exact Tail].
split;[unfold Ya;rewrite Loc;exact Sie|split;[intros k sh Bad;discriminate Bad|]].
rewrite G;split;[exact(eq_trans Scu Sc)|exact H]. }
assert(Fields:forall off,40<=off<=48 ->memory final(si+n2w off)%w=memory done(si+n2w off)%w).
{ intros off Bound;apply Frame;rewrite Yq by(pose proof(w2n_lt hp);lia).
- lia.
- left;lia.
- destruct HPu as(h & H & Range);exists h;split;[exact H|lia]. }
exists arr,n;split;[exact Count|split].
- change(memory final(si+n2w 40)%w=panSem.Word arr);rewrite Fields by lia;exact A.
- split.
+ change(memory final(si+n2w 48)%w=panSem.Word(n2w n));rewrite Fields by lia;exact B.
+ split;[|split;[exact Origin|]].
2:{ change(YaG(w2n arr+16*n)(globals final)).
exact(Yp8 _(Ytr(w2n arr+16*n))_
(Qa1I.decoder_heap_sound(w2n arr+16*n))Yd5J
ltac:(vm_compute;reflexivity)done final _(path_mapped _ _ _ _ M Done)
ltac:(rewrite G;exact Allocated)Tail Logic.I). }
change(YFG final arr n lo hi).
intros i Below;destruct(Rows i Below)as(q & sz & (Cell & Size) & Lower & Upper).
specialize(Origin ltac:(lia));subst arr.
destruct Allocated as(frontier & HFront & Range).
assert(CellFrame:forall k,k+8<=16 ->
memory final(hp+n2w(i*16+k))%w=memory u(hp+n2w(i*16+k))%w).
{ intros k K;rewrite Frame.
- apply Keep;intro Eq;apply(f_equal w2n)in Eq;
rewrite !Yq in Eq by(pose proof(w2n_lt frontier);pose proof(w2n_lt hp);lia);lia.
- rewrite Yq by(pose proof(w2n_lt frontier);lia);lia.
- right;rewrite Yq by(pose proof(w2n_lt frontier);lia);lia.
- exists frontier;split;[exact HFront|rewrite Yq by(pose proof(w2n_lt frontier);lia);lia]. }
exists q,sz;split;[|auto].
unfold descriptor;rewrite(proj2(Yzr hp i 8)),(proj1(Yzr hp i 8)).
replace(i*16)with(i*16+0)at 1 by lia.
rewrite !CellFrame by lia.
rewrite N.add_0_r;rewrite(proj1(Yzr hp i 8))in Cell.
rewrite(proj2(Yzr hp i 8))in Size;exact(conj Cell Size).
Qed.
End Qdle.

Module Qdlf.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qdk9 Qdle QaZK QbkT Qad QaS QQ QG QJ QN QT QU Qbd QaY QZ Qc2 Qab Qae Quu.

Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YimN {F}(start s t:state 64 F)data bytes offset si hp scratch lo hi ret:
mapped start ->reached QG.entry_call start YaOK s ->
Yo s hp ->w2n scratch+40<=w2n si ->w2n si+96<=w2n hp ->w2n hp<=w2n Yy ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
lo<=w2n data ->w2n data+w2n bytes<=hi ->hi<=2^32 ->w2n offset<=w2n bytes ->
Ya s(strlit "p")data ->Ya s(strlit "len")bytes ->
Ya s(strlit "o_wit")offset ->Ya s(strlit "si")si ->
evaluate(YaOK,s)=(Some(panSem.Return ret),t) ->
exists arr n,n<1073741824 /\memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\YFG t arr n lo hi /\
(0<n ->arr=hp) /\YaG(w2n arr+16*n)(globals t).
Proof.
intros M At Hp ScSi SiHp Heap Sc L R Limit Offset P Len Wit Rec Run.
assert(Fit:hi<dimword 64).
{ change(2^32)with 4294967296 in Limit;change(dimword 64)with 18446744073709551616;lia. }
destruct(YkR5 s t data bytes offset scratch hp lo hi ret
(proj1(path_mapped _ _ _ _ M At))Sc ltac:(lia)L R Fit Offset P Len Wit Run)
as(wp & wlen & w1 & w2 & entry & final & Wp & Wlen & W0 & W1 & W2 & O1 & O2 & O3 &
Lo & Hi & Keeps & G & C & Call & Mem & GEnd & Reaches).
assert(Si:Ya entry(strlit "si")si).
{ apply Keeps;[discriminate|discriminate|discriminate|discriminate|discriminate|discriminate|exact Rec]. }
destruct(YkO7 start entry final wp wlen w1 si hp scratch lo hi ret M
(Reaches _ _ At)ltac:(unfold Yo;rewrite G;exact Hp)ScSi SiHp Heap
ltac:(rewrite G;exact Sc)Lo Hi Limit ltac:(lia)Wp W0 W1 Si Call)
as(arr & n & Count & A & B & Rows & Origin & Extent).
exists arr,n;rewrite <-Mem,<-GEnd;split;[exact Count|split;[exact A|split;[exact B|]]].
split;[unfold YFG,Quu.descriptor in *;rewrite <-Mem;exact Rows|auto].
Qed.
End Qdlf.

Module Qdlg.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaQj QcTH Qaem Qads QbkT Qdlf QaZK Quu QG QU3 QZ Qab Qad QaM Qe7 Qci Qbu QN QT QU Qbd QaY QaF Qc2 QQ Qa1I QdK QaS QbP Qa2 Qae Qat QEE Qag QJ Qyj QdQ.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition YcpI:=match Yanu with
|DecCall _ _ _ _ q=>q|_=>panLang.Skip end.

Local Definition Yfjw(p:prog 64):bool:=match p with
|Dec k _ _ _=>bool_decide(k=strlit "wp")|_=>false end.

Local Definition YhqK:=List.map strlit["p";"len";"o_wit";"si"].

Local Lemma YhBy {F}(start s t:state 64 F)
(data bytes offset si scratch:word 64)lo hi ret:
mapped start ->reached QG.entry_call start Yanu s ->
Yo s si ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
lo<=w2n data ->w2n data+w2n bytes<=hi ->hi<=2^32 ->w2n offset<=w2n bytes ->
Ya s(strlit "p")data ->Ya s(strlit "len")bytes ->Ya s(strlit "o_wit")offset ->
evaluate(Yanu,s)=(Some(panSem.Return ret),t) ->
ret=ValWord si /\exists arr n,n<1073741824 /\memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\YFG t arr n lo hi /\
(0<n ->w2n si+96<=w2n arr) /\YaG(w2n arr+16*n)(globals t).
Proof.
intros M At Hp ScSi Heap Sc L R Limit Offset P Len Wit Run.
change(reached QG.entry_call start
(DecCall(strlit "si")One(strlit "alloc")[Const(n2w 96)]YcpI)s)in At.
change(evaluate(DecCall(strlit "si")One(strlit "alloc")[Const(n2w 96)]YcpI,s)=
(Some(panSem.Return ret),t))in Run.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At Run)
as(args & pc & ls & rt & val & u & final & Args & Look & _ & Alloc & _ & BodyAt & Body & ->).
injection Args as <-.
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold lookup_code in Look;rewrite(proj1 Ms),Yet in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdK st u(n2w 96)val
(proj1 Ms)eq_refl Alloc)as(ptr & H & Room & Top & -> & _ & G)end.
change(Yo s ptr)in H;unfold Yo in H,Hp;rewrite Hp in H;injection H as <-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Si:Ya entry(strlit "si")si)by apply YaS.
assert(Initial:forall key w,key<>strlit "si" ->Ya s key w ->Ya entry key w)
by(intros k w Different W;apply Yav;[congruence|exact W]).
assert(Site:prefix_target Yfjw YhqK YcpI=Some YaOK)
by reflexivity.
destruct(YgP _ _ _ _ Site _ _ _ _ _ BodyAt Body)
as(witness_entry & witness_exit & Path & WitnessAt & Slots & Witness).
assert(Keep:forall k w,List.In k YhqK ->Ya entry k w ->
Ya witness_entry k w)by(intros k w K W;unfold Ya;rewrite(Slots k K);exact W).
destruct(YfW _ _ _ _ _ Path)as(cut & Cut & CutState).
pose proof(f_equal snd CutState)as CutGlobals.
assert(Floor:YaG(w2n si+96)(globals entry)).
{ exists(Yaa si(n2w 96));change(globals entry)with(globals u);rewrite G,FLOOKUP_UPDATE.
split;[reflexivity|exact(conj(Room Heap)Top)]. }
assert(Mentry:mapped entry)by exact(path_mapped _ _ _ _ M BodyAt).
assert(Extent:YaG(w2n si+96)(globals witness_entry)).
{ change(globals cut=globals witness_entry)in CutGlobals;rewrite <-CutGlobals.
exact(Yp8 _(Ytr(w2n si+96))_
(Qa1I.decoder_heap_sound(w2n si+96)) (before_mark Yfjw YcpI)
ltac:(vm_compute;reflexivity)entry cut _ Mentry Floor Cut Logic.I). }
assert(ScEnd:FLOOKUP(globals witness_entry)(strlit "ssz_offs")=Some(ValWord scratch)).
{ change(globals cut=globals witness_entry)in CutGlobals;rewrite <-CutGlobals.
rewrite(YbD(strlit "ssz_offs")_(Ybw(strlit "ssz_offs")6)
(before_mark Yfjw YcpI)eq_refl entry cut _(proj1 Mentry)Cut).
change(FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch)).
rewrite G,FLOOKUP_UPDATE;exact Sc. }
destruct Extent as(base & Base & Bounds).
destruct(YimN start witness_entry witness_exit data bytes offset si base scratch lo hi ret
M WitnessAt Base ScSi(proj1 Bounds)(proj2 Bounds)ScEnd L R Limit Offset
(Keep(strlit "p")data ltac:(cbn;auto) (Initial(strlit "p")data ltac:(discriminate)P))
(Keep(strlit "len")bytes ltac:(cbn;auto) (Initial(strlit "len")bytes ltac:(discriminate)Len))
(Keep(strlit "o_wit")offset ltac:(cbn;auto 8) (Initial(strlit "o_wit")offset ltac:(discriminate)Wit))
(Keep(strlit "si")si ltac:(cbn;auto 8)Si)Witness)
as(arr & n & Count & A & B & Rows & Origin & Allocated).
assert(Answer:ret=ValWord si).
{ assert(Last:prefix_target return_mark[strlit "si"]YcpI=Some(panLang.Return(loc "si")))
by reflexivity.
destruct(checked_prefix _ _ _ _ Last _ _ _ _ _ BodyAt Body)as(last & r & _ & RSlots & Return).
apply Yuw in Return;change(FLOOKUP(locals last)(strlit "si")=Some ret)in Return.
rewrite(RSlots _(or_introl eq_refl)),Si in Return;congruence. }
destruct(YrI _ _ _ _ _ Path _ _ Witness)as(exit & Return & Data).
rewrite Body in Return;injection Return as <-.
pose proof(f_equal fst Data)as Mem;change(memory final=memory witness_exit)in Mem.
pose proof(f_equal snd Data)as Gl;change(globals final=globals witness_exit)in Gl.
split;[exact Answer|exists arr,n;split;[exact Count|split]].
- change(memory final(si+n2w 40)%w=panSem.Word arr);rewrite Mem;exact A.
- split.
+ change(memory final(si+n2w 48)%w=panSem.Word(n2w n));rewrite Mem;exact B.
+ split.
* change(YFG final arr n lo hi);unfold YFG,descriptor in *.
rewrite Mem;exact Rows.
* split;[intros Positive;rewrite(Origin Positive);exact(proj1 Bounds)|].
change(YaG(w2n arr+16*n)(globals final));rewrite Gl;exact Allocated.
Qed.

Theorem Yim2 {F}(start s t:state 64 F)
(data bytes si scratch limit:word 64)lo ret:
mapped start ->reached QG.entry_call start YayG s ->
Yo s si ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
lo<=w2n data ->w2n data+w2n bytes<=w2n limit ->w2n limit<=2^32 ->
Ya s(strlit "p")data ->Ya s(strlit "len")bytes ->
evaluate(YayG,s)=(Some(panSem.Return ret),t) ->
ret=ValWord si /\exists arr n,n<1073741824 /\memory t(si+n2w 40)%w=panSem.Word arr /\
memory t(si+n2w 48)%w=panSem.Word(n2w n) /\YFG t arr n lo(w2n limit) /\
(0<n ->w2n si+96<=w2n arr) /\YaG(w2n arr+16*n)(globals t).
Proof.
intros M At Hp Gap Heap Sc Lower Range Limit P Len Run.
destruct(YeNK start s t scratch data bytes si limit ret M At Sc Hp P Len Range Run)
as(mid & Mid & Tail & G & Ptr & Length & Fit).
destruct(YgwH start mid t scratch(data+n2w 2)%w(bytes-n2w 2)%w si limit ret
M Mid ltac:(rewrite G;exact Sc)ltac:(unfold Yo;rewrite G;exact Hp)
Ptr Length Gap Heap Fit Tail)
as(u & last & offset & U & Rest & E & GU & P' & _ & O & _ & L' & Upper).
assert(Base:lo<=w2n(data+n2w 2)%w).
{ rewrite Yq;[lia|change(2^32)with 4294967296 in Limit;
change(dimword 64)with 18446744073709551616;lia]. }
destruct(YhBy start u last(data+n2w 2)%w(bytes-n2w 2)%w
offset si scratch lo(w2n limit)ret M U ltac:(unfold Yo;rewrite GU,G;exact Hp)
Gap Heap ltac:(rewrite GU,G;exact Sc)Base Fit Limit Upper P' L' O Rest)
as(Out & arr & n & Count & A & B & Rows & Older & Extent).
pose proof(f_equal fst E)as Mem;change(memory t=memory last)in Mem.
pose proof(f_equal snd E)as Gl;change(globals t=globals last)in Gl.
split;[exact Out|exists arr,n;rewrite Mem,Gl;split;[exact Count|split;[exact A|split;[exact B|]]]].
split;[unfold YFG,descriptor;rewrite Mem;exact Rows|auto].
Qed.
End Qdlg.

Module Qdlh.
Import Base Classical.
Import words byte alignment.
Import rich_list.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import ffi.
Import HostMemory GasLimit.
Import Parameters SourceSemantics.
Import Qd3 QaeY QU QcSC Qb7R Qcfo Qa7 Qkq Qkx.
Open Scope N_scope.

Import QbRk QZ.
Theorem Yh7y input base len addr(s t:state 64 HostMemory) :
w2n addr+8<=w2n base -> w2n base+len+8<=dimword 64 -> inputStart+16+len<=inputEnd ->
forall k old,k mod 8=0 -> k<=len+7 ->
Ya s(strlit "i") (n2w k) -> Ya s(strlit "len") (n2w len) ->
Ya s(strlit "p")base -> Ya s(strlit "w")old ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->
evaluate(While copy_guard copy_step,s)=(None,t) ->
memory t addr=memory s addr.
Proof.
intros Below Limit Cap;change(1073741840+len<=1207959552)in Cap;revert s t.
enough(Loop:forall rem k,rem=len+7-k -> forall(s t:state 64 HostMemory)old,
k mod 8=0 -> k<=len+7 ->
Ya s(strlit "i") (n2w k) -> Ya s(strlit "len") (n2w len) ->
Ya s(strlit "p")base -> Ya s(strlit "w")old ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->
evaluate(While copy_guard copy_step,s)=(None,t) -> memory t addr=memory s addr)
by(intros s t k old;exact(Loop _ k eq_refl s t old)).
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0).
intros k -> s t old K Range I L P W Oracle Host Shared Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
assert(Small:k+8<dimword 64)by(change(k+8<18446744073709551616);lia).
rewrite(YejF s k len I L ltac:(lia)ltac:(change(len<18446744073709551616);lia))in Run.
destruct(N.ltb_spec k len)as[More|Done].
2:{ change(negb(bool_decide(n2w 0=(n2w 0:word 64))))with false in Run.
injection Run as <-;reflexivity. }
change(negb(bool_decide(n2w 1=(n2w 0:word 64))))with true in Run.
destruct(clock s=?0);[discriminate Run|].
destruct(evaluate(copy_step,dec_clock s))as[[r|]mid]eqn:Step.
- destruct r;try discriminate Run.
+ exfalso;exact(YejK _ _ Step).
+ exfalso;pose proof(Yor(strlit "i")copy_step 8 eq_refl(dec_clock s)_ I)as Post.
rewrite Step in Post;exact Post.
- assert(Room:inputStart+16+k+8<=inputEnd)by(change(1073741840+k+8<=1207959552);lia).
assert(Mapped:sh_memaddrs s(n2w(inputStart+16+k))).
{ rewrite Shared;split.
- apply MOD_0_aligned;change((1073741840+k)mod 8=0);lia.
- left;rewrite w2n_n2w,N.mod_small;change(1073741824<=1073741840+k<1207959552) ||
change(1073741840+k<18446744073709551616);lia. }
destruct(YgbA input k base old(dec_clock s)mid I P W Oracle Host Mapped Room Step)
as(Written & Others & Valid & Host' & Loc).
destruct(evaluate_invariants _ _ _ _ Step)as(Dom & Sh & _ & _ & _ & _ & _ & Oracle').
transitivity(memory mid addr);[|apply Others;intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia].
eapply(IH(len+7-(k+8))ltac:(lia) (k+8)eq_refl mid t
(word_of_bytes false(n2w 0) (YaBE input k(rich_list.COUNT_LIST 8)))).
+ lia.
+ lia.
+ unfold Ya;rewrite Loc,FLOOKUP_UPDATE;reflexivity.
+ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;exact L.
+ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;exact P.
+ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;reflexivity.
+ rewrite Oracle';exact Oracle.
+ exact Host'.
+ rewrite Sh;exact Shared.
+ exact Run.
Qed.
End Qdlh.

Module QcUV.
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
Import Qb1m QbMy QbRk QaeY Qb7R QU QaX Qav Qhj Qf2 Qae QT QN Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qdlh Qi1.
Lemma Yjfy input base addr(s t:state 64 HostMemory)ret:
w2n base<=w2n Yy -> w2n addr+8<=w2n base -> aligned 3 base=true ->
Ya s(strlit "len")(n2w(LENGTH input)) ->Ya s(strlit "p")base ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(copy_tail,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros Base Below Al Len Ptr Oracle Host Domain E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(i & ti & [= <-] & Ei & ->).
destruct(returned_decl _ _ _ _ _ _ _ Ei)as(w & tw & [= <-] & Ew & ->).
lazymatch type of Ew with evaluate(_,?a)=_=>set(entry:=a)in * end.
assert(No:@Yabt HostMemory(fun _=>False) (While copy_guard copy_step))by(apply YaSJ;exact YfHp).
destruct(Ydl(While copy_guard copy_step)copy_ret entry tw ret No Ew)as(z & Loop & End).
assert(I:Ya entry(strlit "i")(n2w 0) /\Ya entry(strlit "w")(n2w 0) /\
Ya entry(strlit "len")(n2w(LENGTH input)) /\Ya entry(strlit "p")base).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto. }
destruct I as(I & W & L & P).
pose proof(YfF6 entry z _ Domain L I Loop)as Fit.
assert(Cap:inputStart+16+Yyj input<=inputEnd)by(change(Yyj input<=134217712)in Fit;change(1073741840+Yyj input<=1207959552);lia).
assert(Length:Ya entry(strlit "len")(n2w(Yyj input)))by(unfold Yyj;rewrite n2w_w2n;exact L).
destruct(YfF7 input base _ entry z Al Cap 0 _ eq_refl ltac:(lia)I Length P W Oracle Host Domain ltac:(intros j _ J;lia)Loop)as(Pz & Lz & Copy).
assert(Limit:w2n base+Yyj input+8<=dimword 64)by(change(w2n base<=2952790016)in Base;change(1073741840+Yyj input<=1207959552)in Cap;change(w2n base+Yyj input+8<=18446744073709551616);lia).
pose proof(Yh7y input base _ addr entry z Below Limit Cap 0 _ eq_refl ltac:(lia)I Length P W Oracle Host Domain Loop)as Keep.
rewrite evaluate_eqn in End;cbn[evaluate_body copy_ret copy_tail blob Yh guestFn_input_blob body eval extra.OPT_MMAP]in End.
unfold Yyj in Lz;rewrite n2w_w2n in Lz;rewrite Pz,Lz in End;cbn[option.OPTION_BIND Basics.compose]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate End].
exact Keep.
Qed.
Theorem YkNC input base addr(s t:state 64 HostMemory)ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n Yy -> w2n addr+8<=w2n base -> aligned 3 base=true ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(blob,s)=(Some(panSem.Return ret),t) ->
memory t addr=memory s addr.
Proof.
intros C Hp B Below Align Oracle Host Domain E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(len & fin & [= <-] & Main & ->).
lazymatch type of Main with evaluate(_,?a)=_=>set(start:=a)in * end.
destruct(Ydl _ _ start fin ret(Yc9u _ _ _)Main)as(u & LengthRead & Guard).
assert(D:sh_memaddrs start(n2w(inputStart+8)))by(change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact YcV4).
destruct(YcTH input Local(strlit "len")start Oracle Host D)as(read & Read & ->).
rewrite evaluate_eqn in LengthRead;cbn[evaluate_body eval lookup_kvar]in LengthRead.
assert(Z:Ya start(strlit "len")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z in LengthRead;change(sh_mem_load Local(strlit "len") (n2w(inputStart+8))0 start=(None,u))in LengthRead;rewrite Read in LengthRead;injection LengthRead as <-.
lazymatch type of Guard with evaluate(_,?a)=_=>set(after:=a)in * end.
apply Y0H in Guard;[destruct Guard as[_ Bind]|exact C].
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs & pc & ls & sh & val & mid & last & Args & L & Run & Tail & ->).
assert(Len:Ya after(strlit "len")(n2w(LENGTH input)))by(unfold after,Ya;cbn[set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(extra.OPT_MMAP(eval after)[increment(strlit "len")(n2w 8)]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite(Ybc after _ _(n2w 8)Len)in Args;injection Args as <-.
unfold lookup_code in L;rewrite(C:code after=Yi),Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a)in * end.
assert(Narg:Ya entry(strlit "n")(n2w(LENGTH input)+n2w 8)%w)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK entry mid _ _ C Narg Run)as(p & At & _ & _ & -> & Mem & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in At;rewrite Hp in At;injection At as <-.
pose proof(YdhH entry mid _ C Run)as Ffi.
destruct(evaluate_invariants _ _ _ _ Run)as(_ & Shared & _).
lazymatch type of Tail with evaluate(_,?a)=_=>set(cont:=a)in * end.
change(memory last addr=memory s addr);transitivity(memory cont addr);[|change(memory mid addr=memory s addr);rewrite Mem;reflexivity].
refine(Yjfy input base addr cont last ret B Below Align _ _ _ _ _ Tail).
- unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Len.
- unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
- change(panSem.ffi cont)with(panSem.ffi mid);rewrite Ffi;reflexivity.
- change(panSem.ffi cont)with(panSem.ffi mid);rewrite Ffi;reflexivity.
- change(sh_memaddrs cont)with(sh_memaddrs mid);rewrite Shared;exact Domain.
Qed.
End QcUV.

Module QbWu.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qbi QaY QaP QaM QaC Qdf.
Open Scope N_scope.
Local Opaque evaluate.
Section Stores.
Context {F:Type}.
Definition Yapo(p:prog 64)(P Q Safe:state 64 F->Prop):=
(forall s t,P s ->evaluate(p,s)=(None,t) ->Q t) /\
(forall s u a e,P s ->reached p s(Store a e)u ->Safe u).
Lemma YbCo p(P Q S P' Q':state 64 F->Prop):
(forall s,P' s ->P s) ->(forall s,Q s ->Q' s) ->Yapo p P Q S ->Yapo p P' Q' S.
Proof. intros A B(Post & Obs);split;intros;eauto. Qed.
Lemma YhEW a b P I Q S:Yapo a P I S ->Yapo b I Q S ->Yapo(Seq a b)P Q S.
Proof.
intros(A & SA)(B & SB);split.
- intros s t H E;destruct(Ya3 _ _ _ _ E)as(u & First & End);eauto.
- intros s u addr e H R;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst;eauto.
Qed.
Definition Yfxh(g:exp 64)(on:bool)(P:state 64 F->Prop)(s:state 64 F):=
P s /\exists w,eval s g=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=on.
Lemma YhEV g a b P Q S:Yapo a(Yfxh g true P)Q S ->
Yapo b(Yfxh g false P)Q S ->Yapo(If g a b)P Q S.
Proof.
intros(A & SA)(B & SB);split.
- intros s t H E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E;destruct(negb _)eqn:On.
+ apply(A s t);[split;[exact H|exists w;auto]|exact E].
+ apply(B s t);[split;[exact H|exists w;auto]|exact E].
- intros s u addr e H R;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst;destruct(negb _)eqn:On in Tail.
+ eapply SA;[split;[exact H|eexists;split;eassumption]|exact Tail].
+ eapply SB;[split;[exact H|eexists;split;eassumption]|exact Tail].
Qed.
Lemma YfrI g b(P T Safe:state 64 F->Prop):
(forall s w,P s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->T(dec_clock s)) ->
ordinary_with_bytes b=true ->Yapo b T P Safe ->Yapo(While g b)P P Safe.
Proof.
intros Enter Ordinary(Post & Obs).
assert(All:forall fuel(s:state 64 F),clock s=fuel ->P s ->
(forall t,evaluate(While g b,s)=(None,t) ->P t) /\(forall u a e,reached(While g b)s(Store a e)u ->Safe u)).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s <- H;split.
- intros t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E;destruct(negb _)eqn:On;[|injection E as <-;exact H].
destruct(clock s=?0)eqn:Cl;[discriminate E|apply N.eqb_neq in Cl].
assert(T0:T(dec_clock s))by(eapply Enter;[exact H|exact G|intro Eq;subst;discriminate On]).
destruct(evaluate(b,dec_clock s))as[[res|]v]eqn:Body;[pose proof(YfQ b Ordinary _ _ _ Body)as Fw;destruct res;try contradiction;discriminate E|].
apply(proj1(IH(clock v)ltac:(pose proof(evaluate_clock _ _ _ _ Body);cbn[clock dec_clock set_clock]in *;lia)v eq_refl(Post _ _ T0 Body))t E).
- intros u a e R;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(q & t & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
+ eapply Obs;[eapply Enter;eassumption|exact Tail].
+ match goal with D:_=None \/_=Some panSem.Continue|-_=>destruct D as[->| ->]end.
* match goal with B:evaluate(b,dec_clock s)=(None,?z)|-_=>eapply(proj2(IH(clock z)ltac:(pose proof(evaluate_clock _ _ _ _ B);cbn[clock dec_clock set_clock]in *;lia)z eq_refl(Post _ _(Enter _ _ H ltac:(eassumption)ltac:(eassumption))B)));exact Tail end.
* match goal with B:evaluate(b,_)=_|-_=>exact(False_rect _(YfQ b Ordinary _ _ _ B))end. }
split;intros;eapply(proj1(All _ _ eq_refl ltac:(eassumption))) || eapply(proj2(All _ _ eq_refl ltac:(eassumption)));eassumption.
Qed.
End Stores.
End QbWu.

Module QbWv.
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
Import QU.
Open Scope N_scope.

Import QbBS.
Import QbWu Qax QN QT QJ Qbz QaP QaC Qbi.
Definition Ycd8(p:prog 64):=match p with Store _ _=>true|_=>false end.
Definition YbqK(f:mlstring):=bool_decide(f=strlit "nlz32" \/f=strlit "div64by32").
Example divider_reads_closed:forallb(YaE Ycd8 YbqK)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Bind.
Context {F:Type}.
Lemma YfrH p(P Q S:state 64 F->Prop):excludes_site Ycd8 YbqK p=true ->
(forall s,P s ->code s=Yi) ->(forall s t,P s ->evaluate(p,s)=(None,t) ->Q t) ->Yapo p P Q S.
Proof.
intros Ex C H;split;[exact H|intros s t a e Init R;pose proof(YaT _ _ divider_reads_closed _ _ _ _(C s Init)Ex R);discriminate].
Qed.
Lemma YhEX a e(P Q S:state 64 F->Prop):
(forall s,P s ->S s) ->(forall s t,P s ->evaluate(Store a e,s)=(None,t) ->Q t) ->Yapo(Store a e)P Q S.
Proof.
intros Good Post;split;[exact Post|intros s t x y Init R;destruct(Ya5 _ _ _ _ R)as[(_ & ->)|(b & u & Edge & _)];[apply Good;exact Init|inversion Edge]].
Qed.
Lemma YfrG key sh e b(P T U Q S:state 64 F->Prop):
(forall s v,P s ->eval s e=Some v ->T(set_var key v s)) ->Yapo b T U S ->
(forall s t,P s ->U t ->Q(YcP s t key)) ->Yapo(Dec key sh e b)P Q S.
Proof.
intros Enter(Post & Obs)Leave;split.
- intros s t H E;destruct(YdH _ _ _ _ _ _ E)as(v & u & A & Run & ->);eauto.
- intros s t a rhs H R;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst;eauto.
Qed.
Lemma YhEU key sh f args b(P T U Q S:state 64 F->Prop):YbqK f=true ->
(forall s,P s ->code s=Yi) ->
(forall s vs pc ls rt v z,P s ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->T(set_var key v(set_locals(locals s)z))) ->
Yapo b T U S ->(forall s t,P s ->U t ->Q(YcP s t key)) ->Yapo(DecCall key sh f args b)P Q S.
Proof.
intros Leaf C Enter(Post & Obs)Leave;split.
- intros s t H E;destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & val & z & u & Args & Look & Call & Run & ->).
apply(Leave s u H);apply(Post _ _(Enter _ _ _ _ _ _ _ H Look Call)Run).
- intros s t a rhs H R;destruct(Ya5 _ _ _ _ R)as[(Bad & _)|(p & u & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
+ match goal with A:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yeh _ _ divider_reads_closed _ _ _ _ _ _(C s H)A Leaf)as Ex end.
pose proof(YaT _ _ divider_reads_closed _ _ _ _(Ye5 _ _ _ _(C s H)Edge)Ex Tail);discriminate.
+ match goal with A:QJ.entry_call _ _ _ _ _ _|-_=>destruct A as(vs & _ & Look & _)end.
eapply Obs;[eapply Enter;eassumption|exact Tail].
Qed.
End Bind.
End QbWv.

Module QcC6.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import Qdj Qcs Qde Qbt QcG Qdg QcI Qaf.
Import Qf1 Qan QU QhV Qez Qdb Qdy QeA.
Import Qc1.
Import Qef QBu.
Import QpX.
Import Qbw QZ Qak3 Qak2 Qai7 QRT Qoe QbWv QasH Qak.
Definition YeSk f:=YdMO f && negb(bool_decide(f=strlit "precheck_host_ssz_header")).
Definition YdVL(a:exp 64):option(word 64):=match a with
|Var Global k=>if bool_decide(k=strlit "ssz_offs")then Some(n2w 0)else None
|Op Add[Var Global k;Const n]=>if bool_decide(k=strlit "ssz_offs")then Some n else None
|_=>None end.
Lemma Yk36 {F}(u:state 64 F)a dst base off:YdVL a=Some off ->
FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord base) ->eval u a=Some(ValWord dst) ->dst=(base+off)%w.
Proof.
intros K P A;unfold YdVL in K;
repeat first[discriminate K|match type of K with context[if bool_decide ?X then _ else _]=>destruct(bool_decide X)eqn:X0 in K;[apply bool_decide_spec in X0;subst|discriminate K]end|
match type of K with context[match ?x with _=>_ end]=>destruct x end];
injection K as <-;cbn[eval lookup_kvar extra.OPT_MMAP]in A;rewrite P in A;cbn[ValWord]in A;injection A as <-;try reflexivity;rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Definition Yfsk(p:prog 64):=match p with
|Store a _=>match YdVL a with Some n=>negb(existsb(fun off=>bool_decide(n=n2w off))[0;8;16;24])|None=>true end|StoreByte _ _=>true|_=>false end.
Example precheck_store_checks:
forallb(YaE Ycd8 YeSk)(functions guestAst)=true /\
scalar_store_scope Ycd8 YeSk FEMPTY Ybwb=true /\
forallb(YaE Yfsk YdMO)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ykc6 {F}(s t:state 64 F)scratch addr r:
code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n addr ->evaluate(Ybwb,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros C S Low Run;destruct precheck_store_checks as(W & Typed & Safe).
refine(YgH Ybwb s addr C _(Ybwb,s)(reached_root _ _)eq_refl r t Run).
split.
- intros a rhs u dst val At A V.
destruct(YKT Ycd8 YeSk W Ybwb FEMPTY Typed s u a rhs C ltac:(intros k sh Bad;discriminate Bad)At eq_refl val V)as(w & ->).
pose proof(YaT _ _ Safe Ybwb s(Store a rhs)u C eq_refl At)as Good.
cbn[Yfsk]in Good;destruct(YdVL a)as[n|]eqn:Slot;[|discriminate];apply Bool.negb_false_iff in Good;apply existsb_exists in Good as(off & In & Same);apply bool_decide_spec in Same;subst n.
pose proof(proj2(Yam _ _(YdMP(strlit "ssz_offs"))Ybwb s _ u C eq_refl At))as G.
assert(P:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact S).
assert(D:dst=(scratch+n2w off)%w).
{ exact(Yk36 u a dst scratch _ Slot P A). }
subst dst;cbn[flatten misses_words];split;[|exact I];intro Eq;apply(f_equal w2n)in Eq;assert(off<=24)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia);rewrite Yq in Eq by(pose proof(w2n_lt addr);lia);lia.
- intros a rhs u dst At;pose proof(YaT _ _ Safe Ybwb s(StoreByte a rhs)u C eq_refl At);discriminate.
Qed.

Import QaX QbRm Qi1 QaBP Qac.
Theorem Yi7h {F}(s t:state 64 F)scratch addr:
code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n addr ->evaluate(Y6e,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C S Low Run;destruct(YbI _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & ret & u & Args & L & Body & _ & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C precheck_lookup L)as ->.
rewrite pre_shape in Body;destruct(returned_decl _ _ _ _ _ _ _ Body)as(v & fin & [= <-] & Main & ->).
lazymatch type of Main with evaluate(_,?en)=_=>set(entry:=en)in * end.
destruct(Ydl _ _ entry fin ret(Yc9u _ _ _)Main)as(after & Read & Tail).
pose proof(YcBj _ _ _ _ _ _ _ Read)as Mem.
pose proof(Yao _ _(YdMP(strlit "ssz_offs"))(Yaqd,entry)C eq_refl _ _ Read)as G.
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)C)).
assert(P:FLOOKUP(globals after)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact S).
change(memory fin addr=memory s addr);transitivity(memory after addr);[|rewrite Mem;reflexivity].
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(pre_guard,after))as[o z]eqn:Guard.
pose proof(YBX(@memory 64 F) (fun _=>false)ltac:(intros f Bad;discriminate Bad)pre_guard eq_refl _ _ _ Ca Guard)as Mz.
pose proof(Yao _ _(YdMP(strlit "ssz_offs"))(pre_guard,after)Ca eq_refl _ _ Guard)as Gz.
change(memory z=memory after)in Mz;destruct o;[injection Tail as _ <-;now rewrite Mz|].
rewrite(Ykc6 z fin scratch addr _(eq_trans(evaluate_code_invariant _ _ _ _ Guard)Ca) (eq_trans Gz P)Low Tail),Mz;reflexivity.
Qed.
End QcC6.

Module QcUW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import Qabo QVk Qid Qgk.
Import Q76 QacT QaeF.
Import QanO.
Import Qacd QahB.
Import Qabp.
Import Qam7.
Import Qacf Qace.
Import Qads.
Import Qaem Q8l.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import QU3 Qai9 Qi1 QaeY Q9g.
Import Qass Qaen QajB QEE.
Import QaqH Qa1I Qyj.
Import QcUV QcC6 Qaq4 Qak3 Qai7.
Lemma returning_tail_memory {F}(s t:state 64 F)f args ret:
evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption || reflexivity.
Qed.
End QcUW.

Module Qcgy.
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
Import QaSX Qapy Qmx QlE Q5m Qs5 QfJ QBA Qds Qc9 QcD QaI QQ Qae QN QT QU Qbd Qea Qfu QkX Qad Qdk Qat.

Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Yau8 {F}(s:state 64 F)tab keys nodes order cap rows owns :=
Y53 s tab keys nodes order cap rows /\
(rows=0 \/YgQ s tab(n2w 256)owns).

Lemma YdqE {F}(s:state 64 F)tab keys nodes order cap pos next:
YxL s tab keys nodes order 32 32 cap pos next ->
Yaj s tab 40 nodes /\Yaj s tab 64 next.
Proof.
intros((Layout & Header) & _).
destruct Layout as(_ & _ & _ & _ & _ & _ & _ & _ & N & _ & _).
split;[exact N|apply Header;auto].
Qed.

Lemma YdqF {F}(s:state 64 F)tab keys nodes order cap pos next owns:
YxL s tab keys nodes order 32 32 cap pos next ->
YgQ s tab(n2w 256)owns ->
Ys5 s nodes(n2w 256)next owns.
Proof.
intros Ready(got_nodes & got_next & N & V & Own).
destruct(YdqE _ _ _ _ _ _ _ _ Ready)as(OldNodes & OldNext).
destruct N as[_ EqN];rewrite(proj2 OldNodes)in EqN;injection EqN as <-.
destruct V as[_ EqV];rewrite(proj2 OldNext)in EqV;injection EqV as <-.
exact Own.
Qed.

Theorem YilF {F}(s:state 64 F)tab keys nodes order cap rows owns:
Yau8 s tab keys nodes order cap rows owns ->
Ywi s tab owns.
Proof.
intros[EmptyOrReady Registered];destruct EmptyOrReady as[(_ & Empty & _)|(pos & next & Ready & Count & _)].
- left;exact Empty.
- right;destruct Registered as[->|Registered];[lia|].
exact(Ye3h s tab keys nodes order 32 32 cap pos next owns Ready
(YdqF s tab keys nodes order cap pos next owns Ready Registered)).
Qed.

Theorem YilJ {F}(s t:state 64 F)
tab hp keys nodes order cap rows total key value ret owns:
Yau8 s tab keys nodes order cap rows owns ->
rows<total ->2*total+2<=cap ->cap<dimword 64 ->
YHk tab order cap key 32 ->w2n key+32<=dimword 64 ->
Yo s hp ->w2n hp<=w2n Yy ->sourceBase<=w2n keys ->
aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n hp ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->
Ya s(strlit "value")value ->owns value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yau8 t tab keys nodes order cap(rows+1)owns /\
forall cell,Y1C tab order cap cell ->memory t cell=memory s cell.
Proof.
intros[Index Registered]Row Cap Fit SeparatedRanges KeyFit Hp End Low Al Ao Arrays M T K V New Run.
destruct(YgrU s t tab keys nodes order cap rows total key(panSem.Word value)ret
Index Row Cap Fit SeparatedRanges KeyFit M T V K Run)as(After & Keep).
split;[split;[exact After|right]|exact Keep].
destruct Index as[(Zero & Empty & Layout)|(pos & next & Ready & Count & Frontier)].
- subst rows.
destruct After as[(Impossible & _)|(pos & next & Ready & P & Next)];[discriminate Impossible|].
destruct(YdqE t tab keys nodes order cap pos next Ready)as(Nodes & Frontier).
exists nodes,next;split;[exact Nodes|split;[exact Frontier|]].
pose proof(Ydtz s t tab(n2w 1)32 32 keys nodes order(n2w 0)cap
(panSem.Word value)ret M T V Empty(proj2 Layout)
ltac:(change(1<=cap);lia)ltac:(change(0<cap);lia)(proj1 Layout)Run)as Stored.
intros i v Bound _ Value.
assert(Id:i=n2w 1).
{ rewrite <-(n2w_w2n i);f_equal;lia. }
unfold Yfa in Value;rewrite Id,Stored in Value;injection Value as <-;exact New.
- destruct Registered as[->|Registered];[lia|].
exact(Ye6L s t tab hp keys nodes order pos 32 32 cap next value key ret owns
Ready ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Hp End Low Al Ao Arrays M T V K
(or_intror eq_refl) (YdqF s tab keys nodes order cap pos next owns Ready Registered)
New Run).
Qed.
End Qcgy.

Module Qcqx.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qcgy QaSX Qbaw QcCc Qmx QlE QaI QfJ Qea QZ QY QkX Qad Qfu QQ Qae QT QU Qav QN Qa0 QaoU QhU QaS QdK.

Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem YilE {F}(s t:state 64 F)tab keys nodes order cap rows owns:
Yau8 s tab keys nodes order cap rows owns ->
2*rows<=cap ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->memory t a=memory s a) ->
Yau8 t tab keys nodes order cap rows owns.
Proof.
intros[Index Registered]Count D B Keep.
split;[exact(Ybp6 s t tab keys nodes order cap rows Index D B Keep)|].
destruct Index as[(Zero & _ & _)|(pos & next & Ready & P & Next)];[left;exact Zero|].
destruct Registered as[->|Registered];[lia|right].
pose proof(proj1(proj1(proj1 Ready)))as(Head & Array & Tail).
assert(Slots:forall i w,i<88 ->Yaj s tab i w ->Yaj t tab i w).
{ intros i w Low[Domain Cell];split;[rewrite D;exact Domain|].
unfold Yj in *;rewrite Keep;[exact Cell|].
rewrite Yq by(pose proof(w2n_lt order);lia);lia. }
destruct(YdqE s tab keys nodes order cap pos next Ready)as(OldNodes & OldNext).
exists nodes,next;split;[apply Slots;[lia|exact OldNodes]|split;[apply Slots;[lia|exact OldNext]|]].
apply(Ycjv s t nodes nodes _ next _
(YdqF s tab keys nodes order cap pos next owns Ready Registered)).
intros i lane Bound Lane;apply Keep.
assert(G:w2n(nodes:word 64)+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
rewrite(YqO nodes i(n2w(8*lane))cap G)by
(try lia;destruct Lane as[->| ->];vm_compute;reflexivity).
lia.
Qed.

Theorem YkDb {F}(s t:state 64 F)tab hp keys nodes order cap rows total
key value tab_expr key_expr val_expr owns:
Yau8 s tab keys nodes order cap rows owns ->
rows<total ->2*total+2<=cap ->cap<dimword 64 ->
YHk tab order cap key 32 ->w2n key+32<=dimword 64 ->
Yo s hp ->w2n hp<=w2n Yy ->sourceBase<=w2n keys ->
aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n hp ->
mapped s ->eval s tab_expr=Some(ValWord tab) ->
eval s key_expr=Some(ValWord key) ->eval s val_expr=Some(ValWord value) ->owns value ->
evaluate(discard "htab_set"[tab_expr;key_expr;val_expr],s)=(None,t) ->
Yau8 t tab keys nodes order cap(rows+1)owns /\
YaG(w2n order+(cap+1)*8)(globals t) /\
(forall a,Y1C tab order cap a ->memory t a=memory s a).
Proof.
intros Index Row Room Cap Sep Fits Hp Limit Low Al Ao Arrays M T K V New Run.
destruct(YbI _ _ _ _ _ Run I)
as(args & body & ls & shape & ret & u & Args & Lookup & E & _ & ->).
cbn[extra.OPT_MMAP]in Args;rewrite T,K,V in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M),(proj1(proj2 database_declarations))in Lookup.
destruct(_ && _)%bool;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(YilJ entry u tab hp keys nodes order cap rows total key value ret owns
Index Row Room Cap Sep Fits Hp Limit Low Al Ao Arrays M eq_refl eq_refl eq_refl New E)as(After & Keep).
split;[exact After|split;[|exact Keep]].
exact(YF6(w2n order+(cap+1)*8)entry u _ M
(ex_intro _ hp(conj Hp(conj Arrays Limit)))E I).
Qed.

Import QcTB QaTB Qg1 QcJ Qah Qa2 QbN QaY Quu.

Definition YbFg arr count(addr:word 64):Prop :=
exists i,i<count /\addr=Yom arr(n2w i).

Theorem YkDa {F}(s t:state 64 F)
tab keys nodes order cap rows total arr st pad out:
Yau8 s tab keys nodes order cap rows(YbFg arr total) ->
rows<total -> 2*total+2<=cap ->cap<dimword 64 ->
YaG(w2n order+(cap+1)*8)(globals s) ->
sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")arr ->Ya s(strlit "i")(n2w rows) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+39<=w2n tab ->
evaluate(snd YFf,s)=(None,t) ->
Yau8 t tab keys nodes order cap(rows+1)(YbFg arr total) /\
YaG(w2n order+(cap+1)*8)(globals t) /\
forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->
w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros Index Row Room Cap(hp & Hp & Before & End)Low An Ao M T Arr I St Pad Out As Ap S P O Run.
rewrite db_row_shape in Run.
destruct(Ya3 _ _ _ _ Run)as(mid & Hash & Rest).
destruct(Ya3 _ _ _ _ Rest)as(u & Put & Advance).
destruct(YbI _ _ _ _ _ Hash Logic.I)
as(args & body & ls & shape & rv & hashed & Args & _ & _ & _ & Eq).
change(extra.OPT_MMAP(eval s)[db_src;db_len;db_key]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s db_src);[|discriminate Args].
destruct(eval s db_len)as[len_value|]eqn:L;[|discriminate Args].
destruct(Yhm _ _ _ L)as(n & ->).
destruct(evaluate_invariants _ _ _ _ Hash)as(D & _ & B & _).
assert(HashOwned:Yau8 mid tab keys nodes order cap rows(YbFg arr total)).
{ apply(YilE s mid tab keys nodes order cap rows _ Index ltac:(lia)D B).
intros a Above;exact(YdqD s mid db_src db_len db_key st pad out n a
(proj1 M)St Pad Out L As Ap ltac:(lia)ltac:(lia)ltac:(lia)Hash). }
pose proof(f_equal(@locals 64 F)Eq)as LocalsSame;change(locals mid=locals s)in LocalsSame.
assert(Key:eval mid db_key=Some(ValWord out)).
{ change(FLOOKUP(globals mid)(strlit "mpt_hash_scratch")=Some(ValWord out)).
rewrite(YbD(strlit "mpt_hash_scratch")_(Ybw(strlit "mpt_hash_scratch")6)
YdqJ eq_refl s mid _(proj1 M)Hash);exact Out. }
assert(Heap:Yo mid hp).
{ unfold Yo;rewrite(YbD(strlit "heap_ptr")_(Ybw(strlit "heap_ptr")6)
YdqJ eq_refl s mid _(proj1 M)Hash);exact Hp. }
assert(RowValue:eval mid YcNq=Some(ValWord(Yom arr(n2w rows)))).
{ apply Yud;unfold Ya;rewrite LocalsSame;assumption. }
assert(Own:YbFg arr total(Yom arr(n2w rows)))by(exists rows;auto).
pose proof(w2n_lt tab)as Limit.
destruct(YkDb mid u tab hp keys nodes order cap rows total out
(Yom arr(n2w rows))(Var Local(strlit "t"))db_key YcNq _
HashOwned Row Room Cap ltac:(right;lia)ltac:(lia)Heap End Low An Ao Before
(YP _ _ _ _ Hash M)ltac:(cbn[eval];rewrite LocalsSame;exact T)Key RowValue Own Put)
as(New & HeapU & Outside).
destruct(YcU _ _ _ _ Advance)as(updated & _ & ->).
split;[exact New|split;[exact HeapU|]].
intros a S0 P0 O0 A;change(memory u a=memory s a);rewrite(Outside a(or_introl A)).
exact(YdqD s mid db_src db_len db_key st pad out n a
(proj1 M)St Pad Out L As Ap S0 P0 O0 Hash).
Qed.
End Qcqx.

Module QaML.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Qcgy Qcqx QaZK QaSX QaS QBA QfJ QbWc Qc9 QaI QZ Qad QcD QY Qs5 Qbc Q0N Qapy Qmx QwW Qea.

Open Scope N_scope.

Definition YvW {F}(s:state 64 F)tab arr n lo hi:Prop:=
exists keys nodes order cap,
Yau8 s tab keys nodes order cap n(YbFg arr n) /\
2*n<=cap /\YaG(w2n order+(cap+1)*8)(globals s) /\
YFG s arr n lo hi.

Lemma YaI0 {F}(s:state 64 F)tab arr n lo hi:
YvW s tab arr n lo hi ->YcdY s tab arr n lo hi.
Proof.
intros(keys & nodes & order & cap & Index & _ & _ & Rows).
split;[exact(YilF s tab keys nodes order cap n _ Index)|exact Rows].
Qed.

Local Lemma YkxM {F}(s t:state 64 F)tab keys nodes order cap pos next(bound:word 64):
YxL s tab keys nodes order 32 32 cap pos next ->
w2n order+(cap+1)*8<=w2n bound ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->
YxL t tab keys nodes order 32 32 cap pos next.
Proof.
intros Ready Hi Dom Endian Keep.
set(bridge:=set_memory(fun a=>if w2n a+8<=?w2n bound then memory s a else memory t a)s).
assert(First:YdA s bridge(w2n bound)(dimword 64-w2n bound)).
{ intros a[Below|Above];unfold bridge;cbn[set_memory memory].
- rewrite(proj2(N.leb_le _ _)Below);reflexivity.
- pose proof(w2n_lt a);pose proof(w2n_lt bound);lia. }
assert(R:YxL bridge tab keys nodes order 32 32 cap pos next).
{ exact(YkxA s bridge tab keys nodes order 32 32 cap pos next
bound(dimword 64-w2n bound)Ready Hi First eq_refl eq_refl). }
apply(YeXc bridge t tab keys nodes order 32 32 cap pos next(n2w 0)(w2n tab)R).
- right;change(0+w2n tab<=w2n tab);lia.
- intros a[Impossible|Above];[change(w2n a+8<=0)in Impossible;lia|].
unfold bridge;cbn[set_memory memory].
destruct(N.leb_spec(w2n a+8)(w2n bound))as[Below|];[apply Keep;[exact Above|exact Below]|reflexivity].
- exact Dom.
- exact Endian.
Qed.

Theorem YfL5 {F}(s t:state 64 F)tab keys nodes order cap n owns(bound:word 64):
Yau8 s tab keys nodes order cap n owns ->
w2n order+(cap+1)*8<=w2n bound ->2*n<=cap ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->
Yau8 t tab keys nodes order cap n owns.
Proof.
intros[Index Registered]Hi Count Dom Endian Keep.
destruct Index as[(Zero & Empty & Layout)|(pos & next & Ready & Sized)].
- split;[left|left;exact Zero].
destruct(proj1(proj1 Layout))as(Head & Node & Tail).
assert(Header:forall off,off<88 ->Yj t tab off=Yj s tab off).
{ intros off Small;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt bound);lia);lia. }
split;[exact Zero|split;[unfold Yd5;rewrite Header by lia;exact Empty|]].
apply(YbRU s t tab keys nodes order(n2w 0)32 32 cap(n2w 1));[|exact Layout].
intros off w Small _(D & V);split;[rewrite Dom;exact D|rewrite(Header off Small);exact V].
- split.
+ right;exists pos,next;split;[eapply YkxM;eassumption|exact Sized].
+ destruct Registered as[->|Registered];[left;reflexivity|right].
pose proof(proj1(proj1(proj1 Ready)))as(Head & Node & Tail).
assert(Slots:forall i w,i<88 ->Yaj s tab i w ->Yaj t tab i w).
{ intros i w Low[Domain Cell];split;[rewrite Dom;exact Domain|].
unfold Yj in *;rewrite Keep;[exact Cell| |];
rewrite Yq by(pose proof(w2n_lt bound);lia);lia. }
destruct(YdqE s tab keys nodes order cap pos next Ready)as(OldNodes & OldNext).
exists nodes,next;split;[apply Slots;[lia|exact OldNodes]|split;[apply Slots;[lia|exact OldNext]|]].
apply(Ycjv s t nodes nodes _ next _
(YdqF s tab keys nodes order cap pos next owns Ready Registered)).
intros i lane Bound Lane.
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt bound);lia).
assert(IndexBound:w2n i<=cap)by lia.
apply Keep;destruct Lane as[->| ->];rewrite(YqO _ _ _ _ Fit IndexBound)by reflexivity.
all:change(8*1)with 8;change(8*3)with 24.
all:change(w2n(n2w 8:word 64))with 8;change(w2n(n2w 24:word 64))with 24.
all:lia.
Qed.

Theorem Ya6Z {F}(s t:state 64 F)tab arr n lo hi(bound:word 64):
YvW s tab arr n lo hi ->Yo s bound ->
YaG(w2n bound)(globals t) ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n tab<=w2n a ->w2n a+8<=w2n bound ->memory t a=memory s a) ->
YFG t arr n lo hi ->YvW t tab arr n lo hi.
Proof.
intros(keys & nodes & order & cap & Index & Count & (old & Old & Extent) & _)
Hp(frontier & Frontier & Next)Dom Endian Keep Rows.
unfold Yo in Hp;rewrite Hp in Old;injection Old as <-.
exists keys,nodes,order,cap;split.
- exact(YfL5 s t tab keys nodes order cap n _ bound
Index(proj1 Extent)Count Dom Endian Keep).
- split;[exact Count|split;[|exact Rows]].
exists frontier;split;[exact Frontier|lia].
Qed.
End QaML.

Module QbhD.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qcgy Qcqx QaZK QaXG QaTB Quu QZ QU Qdz QQ QN QT QaS Qah Qa2 Qdf Qd3 Q75 QnN QaML.

Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma YaAO {F}(s t:state 64 F) (arr tab:word 64)count lo hi:
w2n arr+16*count<=w2n tab ->YFG s arr count lo hi ->
(forall a,w2n arr<=w2n a ->w2n a+8<=w2n tab ->memory t a=memory s a) ->
YFG t arr count lo hi.
Proof.
intros Fits Rows Keep i I;destruct(Rows i I)as(p & n & Cell & Span).
exists p,n;split;[|exact Span].
destruct(Cell)as[P N];unfold descriptor.
assert(Range0:w2n(Yom arr(n2w i))=w2n arr+i*16).
{ rewrite(proj1(Yzr arr i 8));apply Yq;pose proof(w2n_lt tab);lia. }
assert(Range8:w2n(Yom arr(n2w i)+n2w 8)%w=w2n arr+i*16+8).
{ rewrite(proj2(Yzr arr i 8)),Yq by(pose proof(w2n_lt tab);lia);lia. }
split.
- rewrite Keep;[exact P|rewrite Range0;lia|rewrite Range0;lia].
- rewrite Keep;[exact N|rewrite Range8;lia|rewrite Range8;lia].
Qed.

Theorem YkO8 {F}(s t:state 64 F)
tab keys nodes order cap count arr st pad out lo hi:
mapped s ->Yau8 s tab keys nodes order cap 0(YbFg arr(w2n count)) ->
YaG(w2n order+(cap+1)*8)(globals s) ->
sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->
Ya s(strlit "i")(n2w 0) ->Ya s(strlit "n")count ->
Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")arr ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<w2n count ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
w2n arr+16*w2n count<=w2n tab ->2*w2n count+2<=cap ->cap<dimword 64 ->
YFG s arr(w2n count)lo hi ->
evaluate(row_loop,s)=(None,t) ->
YvW t tab arr(w2n count)lo hi.
Proof.
intros M Index Heap Low An Ao Zero N T Arr St Pad Out As Ap SeparatedRanges KeyFit Fits Room Cap Rows Run.
set(owns:=YbFg arr(w2n count))in *.
set(Inv:=fun(z:state 64 F)i=>
mapped z /\Yau8 z tab keys nodes order cap i owns /\
YaG(w2n order+(cap+1)*8)(globals z) /\
Ya z(strlit "i")(n2w i) /\Ya z(strlit "n")count /\
Ya z(strlit "t")tab /\Ya z(strlit "slice_arr")arr /\
FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st) /\
FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad) /\
FLOOKUP(globals z)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
YFG z arr(w2n count)lo hi).
assert(Start:Inv s 0)by(unfold Inv;repeat first[assumption|split]).
assert(Loop:forall z u i,Inv z i ->i<=w2n count ->evaluate(row_loop,z)=(None,u) ->
YvW u tab arr(w2n count)lo hi).
{ intros z;remember(clock z)as fuel;revert z Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros z -> u i(Map & Idx & H & Ix & Nn & Tz & Az & Ks & Kp & Ko & Descs)Li E.
unfold row_loop in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval z(fst YFf))as[[[v]| |]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E.
- destruct(clock z=?0)eqn:Clock in E;[discriminate|apply N.eqb_neq in Clock].
rewrite fix_clock_evaluate in E;destruct(evaluate(snd YFf,dec_clock z))as[[r|]mid]eqn:R in E.
{ pose proof(YfQ(snd YFf)eq_refl _ _ _ R)as Flow;destruct r;try discriminate;contradiction. }
assert(Lt:i<w2n count).
{ destruct(lower_true z(strlit "i")(Var Local(strlit "n"))v G ltac:(intro Q;subst v;discriminate On))
as(j & n & J & W & Hlt).
unfold Ya in Ix,J,Nn;change(FLOOKUP(locals z)(strlit "n")=Some(ValWord n))in W.
rewrite Ix in J;rewrite Nn in W;injection J as <-;injection W as <-.
rewrite w2n_n2w,N.mod_small in Hlt by(pose proof(w2n_lt count);lia);exact Hlt. }
destruct(SeparatedRanges ltac:(lia))as(S & P & O).
destruct(YkDa(dec_clock z)mid tab keys nodes order cap i(w2n count)arr st pad out
Idx Lt Room Cap H Low An Ao Map Tz Az Ix Ks Kp Ko As Ap ltac:(lia)ltac:(lia)KeyFit R)as(Next & HeapMid & Keep).
pose proof(evaluate_clock _ _ _ _ R)as ClockBound;change(clock mid<=clock z-1)in ClockBound.
apply(IH(clock mid)ltac:(lia)mid eq_refl u(i+1));[|lia|exact E].
unfold Inv;refine(conj _(conj Next(conj HeapMid(conj _(conj _(conj _(conj _(conj _(conj _(conj _ _)))))))))).
+ exact(YP _ _ _ _ R Map).
+ pose proof(YhS(strlit "i")(snd YFf)1 eq_refl(dec_clock z)_ Ix)as Step.
rewrite R,word_add_n2w in Step;exact Step.
+ pose proof(YhS(strlit "n")(snd YFf)0 eq_refl(dec_clock z)_ Nn)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
+ pose proof(YhS(strlit "t")(snd YFf)0 eq_refl(dec_clock z)_ Tz)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
+ pose proof(YhS(strlit "slice_arr")(snd YFf)0 eq_refl(dec_clock z)_ Az)as Step.
rewrite R,(proj1 WORD_ADD_0)in Step;exact Step.
+ rewrite(YbD _ _(Ybw(strlit "keccak_st")6)(snd YFf)eq_refl
(dec_clock z)mid None(proj1 Map)R);exact Ks.
+ rewrite(YbD _ _(Ybw(strlit "keccak_pad")6)(snd YFf)eq_refl
(dec_clock z)mid None(proj1 Map)R);exact Kp.
+ rewrite(YbD _ _(Ybw(strlit "mpt_hash_scratch")6)(snd YFf)eq_refl
(dec_clock z)mid None(proj1 Map)R);exact Ko.
+ apply(YaAO z mid arr tab(w2n count)lo hi Fits Descs).
intros a A Before;apply Keep;lia.
- injection E as <-.
assert(Finished:i=w2n count).
{ apply Bool.negb_false_iff in On;apply bool_decide_spec in On;subst v.
destruct(YMW z(Var Local(strlit "i"))(Var Local(strlit "n"))G)as(x & y & X & Y & Ge).
change(FLOOKUP(locals z)(strlit "i")=Some(ValWord x))in X.
change(FLOOKUP(locals z)(strlit "n")=Some(ValWord y))in Y.
rewrite Ix in X;rewrite Nn in Y;injection X as <-;injection Y as <-.
rewrite w2n_n2w,N.mod_small in Ge by(pose proof(w2n_lt count);lia);lia. }
subst i;exists keys,nodes,order,cap;split;[exact Idx|split;[lia|exact(conj H Descs)]]. }
exact(Loop s t 0 Start ltac:(lia)Run).
Qed.
End QbhD.

Module QbI6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import list.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qdlg Qai9 Qi1 QaeY QcUW QbFu QEE Qak3 Qak2 QNI QamF QamQ QahC QalB Qau QrR QkY QakL Qbi QJ QaB QaY QZ QaS QaML QaZK Qae Qad QU QN QT QQ QG QajB Qai7 Qtk Qab Qaku Qaj QAT QBz QpH Qmq Qaa Qc2 QbhD QaJ.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst evaluate_decls.

Definition YbSa {F}(s:state 64 F)(si arr:word 64)count lo:Prop:=
count<1073741824 /\
memory s(si+n2w 40)%w=panSem.Word arr /\
memory s(si+n2w 48)%w=panSem.Word(n2w count) /\
YFG s arr count lo(w2n si) /\
(0<count ->w2n si+96<=w2n arr).

Definition YdBo {F}(s:state 64 F)(si:word 64)lo:Prop:=
exists arr count,YbSa s si arr count lo /\
YaG(w2n arr+16*count)(globals s).

Lemma YbAJ {F}(s t:state 64 F)(si arr fin:word 64)count lo:
w2n si+56<=w2n fin ->w2n arr+16*count<=w2n fin ->
(forall a,w2n si<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory s a) ->
YbSa s si arr count lo ->YbSa t si arr count lo.
Proof.
intros Span Extent Keep(Small & A & N & Rows & Lower).
unfold YbSa.
assert(Offset:forall off,off<=48 ->w2n(si+n2w off)%w=w2n si+off)
by(intros;apply Yq;pose proof(w2n_lt fin);lia).
rewrite !Keep by(rewrite Offset by lia;lia).
repeat split;try assumption.
destruct(N.eq_dec count 0)as[->|Positive];[intros i I;lia|].
apply(YaAO s t arr fin count lo(w2n si)Extent Rows).
intros a At Fit;apply Keep;[specialize(Lower ltac:(lia));lia|exact Fit].
Qed.

Local Lemma YkOW {F}(s t:state 64 F)fn args ret:
evaluate(panLang.Call None fn args,s)=(Some(panSem.Return ret),t) ->
exists vs body ls sh u,extra.OPT_MMAP(eval s)args=Some vs /\
lookup_code(code s)fn vs=Some(body,(ls,sh)) /\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\t=empty_locals u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as -> <-.
exists vs,b,ls,rt,u;repeat split;assumption || reflexivity.
Qed.

Local Theorem Yi69 input(start s t:state 64 HostMemory)base scratch ret:
mapped start ->reached QG.entry_call start YXM s ->Yo s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->
aligned 3 base=true ->
ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->
sh_memaddrs s=sharedDomain ->evaluate(YXM,s)=(Some(panSem.Return ret),t) ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
ret=ValWord si /\YdBo t si(w2n base).
Proof.
intros M At Hp Sc Low Fit Al Oracle Host Dom Run;cbv zeta.
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
destruct(Yry _ _ _ _ _ _ _ _ _ _ At Run)
as(args & body & ls & shape & val & z & last & [= <-] & Look & _ & Call & _ & Cont & Tail & ->).
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))
by(vm_compute;reflexivity).
rewrite C in Look.
pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>
destruct(Yb1r input base en z val C Hp Fit Al Oracle Host Dom Call)
as(-> & Size & NewHeap & Bytes & Ceiling & NewScratch)
end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after_read:=st)in * end.
pose proof(proj1(path_mapped _ _ _ _ M Cont))as Code.
destruct(YkOW _ _ _ _ _ Tail)
as(vs & body' & ls' & sh' & finish & Args & Lookup & Read & ->).
assert(Actual:vs=[ValWord base;ValWord(n2w(LENGTH input))])
by(exact(f_equal(fun x=>match x with Some v=>v|None=>[]end)(eq_sym Args))).
subst vs.
assert(CallEntry:QJ.entry_call after_read(strlit "decode_stateless_input")
[RField 0(loc "inp");RField 1(loc "inp")]body' ls' sh').
{ eexists;split;[exact Args|split;[exact Lookup|]].
intro Zero;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail.
rewrite Args,Lookup,Zero in Tail;discriminate Tail. }
assert(Visit:reached QG.entry_call start body' (set_locals ls'(dec_clock after_read))).
{ eapply reached_child;[exact Cont|eapply called_run;exact CallEntry]. }
assert(Decoder:FLOOKUP Yi(strlit "decode_stateless_input")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Decoder in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as BP LS RT;subst body' ls' sh'|discriminate Lookup].
lazymatch type of Read with evaluate(_,?st)=_=>set(entry:=st)in * end.
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *.
change(Yyj input)with(w2n(n2w(LENGTH input):word 64))in Bytes.
assert(P:Ya entry(strlit "p")base)by reflexivity.
assert(N:Ya entry(strlit "len")(n2w(LENGTH input)))by reflexivity.
change(w2n si<=2952790016)in Ceiling.
destruct(Yim2 start entry finish base(n2w(LENGTH input))si scratch si(w2n base)ret
M Visit NewHeap ltac:(lia)Ceiling ltac:(change(FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch));rewrite NewScratch;exact Sc)
(N.le_refl _)ltac:(lia)ltac:(change(w2n si<=4294967296);lia)P N Read)
as(Out & arr & count & Small & A & B & Rows & Older & Alloc).
split;[exact Out|exists arr,count].
exact(conj(conj Small(conj A(conj B(conj Rows Older))))Alloc).
Qed.

Local Theorem Yi7d input(start s t:state 64 HostMemory)base scratch ret:
mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->
Yo s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->
evaluate(Yh guestFn_decode_host_input,s)=(Some(panSem.Return ret),t) ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
ret=ValWord si /\YdBo t si(w2n base).
Proof.
intros M At Hp Sc Low Fit Al Oracle Host Dom Run.
pose proof(path_mapped _ _ _ _ M At)as Map.
destruct(YaB Y6e YXM s t ret eq_refl Run)as(u & Pre & Tail).
assert(Visit:reached QG.entry_call start YXM u)
by(eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yb0V(guestHostMemory input)s u Map(conj Oracle Host)Pre)as(O & H).
pose proof(YaOB s u(strlit "heap_ptr") (proj1 Map)Pre)as Heap.
pose proof(YaOB s u(strlit "ssz_offs") (proj1 Map)Pre)as Scratch.
destruct(evaluate_invariants _ _ _ _ Pre)as(_ & Shared & _).
exact(Yi69 input start u t base scratch ret M Visit
ltac:(unfold Yo;rewrite Heap;exact Hp)ltac:(rewrite Scratch;exact Sc)
Low Fit Al O H(eq_trans Shared Dom)Tail).
Qed.

Local Theorem YkQw input(start s t:state 64 HostMemory)base scratch:
mapped start ->reached QG.entry_call start Ygc s ->Yo s base ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->
aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->
ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->
evaluate(Ygc,s)=(None,t) ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
Ya t(strlit "si")si /\YdBo t si(w2n base).
Proof.
intros M At Hp Sc Low Fit Al Oracle Host Dom Run;cbv zeta.
pose proof(proj1(path_mapped _ _ _ _ M At))as C.
unfold Ygc in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code _ _ _)as[[pc[ls shape]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Call;[destruct exit|];
try lazymatch type of Run with(Some _,_)=(None,_)=>discriminate Run end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input")[]pc ls shape)
by(exists[];repeat split;assumption || reflexivity).
lazymatch type of Call with evaluate(_,?en)=_=>
assert(Visit:reached QG.entry_call start pc en)
by(eapply reached_child;[exact At|eapply called_run;exact Entry])
end.
rewrite C in L;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Ybsz L)as ->.
lazymatch type of Call with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>
destruct(Yi7d input start en u base scratch rv M Visit
Hp Sc Low Fit Al Oracle Host Dom Call)as(-> & Descs)
end.
destruct(negb _)in Run;[discriminate Run|].
destruct(is_valid_value _ _ _ _)in Run;[injection Run as <-|discriminate Run].
split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact Descs].
- destruct(bool_decide _)in Run;[|discriminate Run].
destruct(FLOOKUP _ _)in Run;[|discriminate Run].
destruct(_ && _)%bool in Run;[|discriminate Run].
exfalso;eapply(Y5r YaGx);[reflexivity|exact Run].
Qed.

Theorem YdBl input ctxt s0 k s t:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygc s ->
evaluate(Ygc,s)=(None,t) ->
exists base,Yo s base /\
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
Ya t(strlit "si")si /\YdBo t si(w2n base).
Proof.
intros D At Run;set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
destruct(YckH start s Ygc M Base(Yb1c _ _ D)eq_refl At)
as(scratch & Sc & base & Hp & Low & Fit).
destruct(YbQt start s Ygc M Base eq_refl At)as(hp & Ptr & _ & _ & Align).
unfold Yo in Hp;rewrite Hp in Ptr;injection Ptr as <-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya5 _ _ _ _ At)as[(Bad & _)|(p & a & Edge & Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>
destruct E as(vs & Args & L & _);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yb3n HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by exact(eq_trans Ffi(Ybq5 _ _ _ D)).
exists base;split;[exact Hp|].
exact(YkQw input start s t base scratch M At Hp Sc Low Fit Align
ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity)
(eq_trans(Ybi8 _ _ _ _ At)(YaU9 guestAst _ s0 D))Run).
Qed.
End QbI6.

Module Qats.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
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
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QaN QcA Qcu.
Import QfE Qf9 Qrv Qbt.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah QcA.
Import Parameters.
Import Qcu Qpw QaN Qn3 Qp3.
Import Qao QbO QkR Qk0 Qax.
Import Qaa Qad Qae QvB QMi QiE QfC QzE Qq3.
Import alignment.
Import Qpq Qan Qjr QcS.
Import QFQ Qam QaS QbY Qlb QcI.
Import Qf1 Qef.
Import QBu Qba QiM Qdq.
Example block_digit_init_exclusion:
forallb(YaE YGY Ydm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yecz {F} a b(s dest:state 64 F)p:
code s=Yi ->YGY(Seq a b)=false ->excludes_site YGY Ydm a=true ->YGY p=true ->
reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q & t & Edge & Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaT _ _ block_digit_init_exclusion _ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem YhLP {F}(s u:state 64 F)p:
mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)Yg3=Some(ValWord(n2w 0)) ->
YGY p=true ->reached QG.entry_call s p u ->
exists ws,FLOOKUP(globals u)Yg3=Some(ValWord ws) /\YaG(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & L & _);
unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YbnV Yf2 _ entry u p C eq_refl eq_refl Mark Tail)as(a & Mem & T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YbnV Ymg _ a u p Ca eq_refl eq_refl Mark T1)as(b & Sha & T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YbnV YmB _ b u p Cb eq_refl eq_refl Mark T2)as(c & Sponge & T3).
rewrite workspace_path in T3.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct(Yecz(discard "ssz_init" [])_ c u p Cc eq_refl eq_refl Mark T3)as(d & Ssz & T4).
pose proof(evaluate_code_invariant _ _ _ _ Ssz)as CodeAtCall;rewrite Cc in CodeAtCall.
destruct(Yecz(discard "mpt_init" [])_ d u p CodeAtCall eq_refl eq_refl Mark T4)as(e & Mpt & T5).
pose proof(evaluate_code_invariant _ _ _ _ Mpt)as Ce;rewrite CodeAtCall in Ce.
destruct(Yecz Yab2 _ e u p Ce eq_refl eq_refl Mark T5)as(f & Init & T6).
assert(Before:evaluate(YW8,a)=(None,e))by(unfold YW8;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
pose proof(YP _ _ _ _ Mem M)as Ma.
destruct(YbnZ _ _ None Ma(Yyi entry a M Base Mem)Before Logic.I)
as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)Yg3=Some(ValWord(n2w 0))).
{ rewrite(Yapk YW8 _ _(proj1 Ma)eq_refl Before),
(Yapk Yf2 entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybta e f ws Ce H Hi Ze Init)as(Lo & Fit & Hp & Stable).
exists ws;split;[exact(Stable p u T6)|].
pose proof(evaluate_code_invariant _ _ _ _ Init)as Cf;rewrite Ce in Cf.
destruct permanent_sponge_checks as(Closed & _).
refine(Ym0 after_workspace f(w2n ws+640)Cf _ YGY(proj2 block_record_floor_checks)
ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(exists(Yaa ws(n2w 640));auto)p u T6 Mark).
intros q y args Visit Here;pose proof(YaT _ _ Closed after_workspace f _ _ Cf ltac:(vm_compute;reflexivity)Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End Qats.

Module QbCj.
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
Import QT QN Qad Qae QbY QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaJE Qa2 Qa0.
Import list.
Import QaUm QJ Qah Qjr Qax Qlb Qct Qcu Qpw QcA QaS QbO Qdw Qao Qam ProtectedGlobal QbU QaM Qav.
Import extra.
Import Parameters.
Import QiO Qjv Ql9 QbP Qaw Qs0 Qbi QG Qa0 QkY Qam.
Import Qdj QDv Qan QbY.
Import Qf1 QyT QkR Qpw.
Import QbIY.
Import QbWp QahC.
Import Qcgw QiM Qdq Qats.
Import Qba.
Example workspace_excludes_decoder:
List.forallb(YaE YL9 Ydm)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhIS {F} b(s u:state 64 F)p:code s=Yi ->YL9 p=true ->
reached(Seq Yab2 b)s p u ->exists t,evaluate(Yab2,s)=(None,t) /\reached b t p u.
Proof.
intros C K Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Rest)];[discriminate|].
inversion Edge;subst;[pose proof(YaT _ _ workspace_excludes_decoder Yab2 _ _ _ C eq_refl Rest);congruence|eauto].
Qed.
Theorem Ybs4 {F}(start u:state 64 F)p:
mapped start ->base_addr start=n2w sourceBase ->FLOOKUP(globals start)Yg3=Some(ValWord(n2w 0)) ->
YL9 p=true ->reached QG.entry_call start p u ->
exists ws,Yo(YcA start)ws /\FLOOKUP(globals u)Yg3=Some(ValWord ws) /\YaG(w2n ws+640)(globals u).
Proof.
intros M Base Zero Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q & t & Edge & Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _ |- _=>destruct E as(vs & Args & Look & Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf2(Seq Ymg(Seq YmB(Seq mpt_ssz_start(Seq YBP YDO)))))entry p u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YbbF Yf2 _ entry u p(proj1 M0)eq_refl Mark Tail)as(a & Mem & T1).
pose proof(YP _ _ _ _ Mem M0)as Ma;pose proof(Yyi entry a M0 Base Mem)as Aa.
destruct(YbbF Ymg _ a u p(proj1 Ma)eq_refl Mark T1)as(b & Sha & T2).
pose proof(YP _ _ _ _ Sha Ma)as Mb.
destruct(YbbF YmB _ b u p(proj1 Mb)eq_refl Mark T2)as(c & Sponge & T3).
pose proof(YP _ _ _ _ Sponge Mb)as Mc.
destruct(YbbF mpt_ssz_start _ c u p(proj1 Mc)eq_refl Mark T3)as(d & SSZ & T4).
pose proof(YP _ _ _ _ SSZ Mc)as Md.
destruct(YbbF YBP _ d u p(proj1 Md)eq_refl Mark T4)as(e & Mpt & T5).
pose proof(YP _ _ _ _ Mpt Md)as Me.
change(reached(Seq Yab2 after_workspace)e p u)in T5.
destruct(YhIS _ e u p(proj1 Me)Mark T5)as(f & Init & T6).
assert(Before:evaluate(YW8,a)=(None,e))by(unfold YW8;eapply normal_sequence;[exact Sha|];eapply normal_sequence;[exact Sponge|];eapply normal_sequence;eassumption).
destruct(YbnZ _ _ None Ma Aa Before Logic.I)as(ws & fp & sp & (H & _) & _ & Hi & _).
assert(Ze:FLOOKUP(globals e)Yg3=Some(ValWord(n2w 0))).
{ rewrite(Yapk YW8 _ _(proj1 Ma)eq_refl Before),(Yapk Yf2 entry a(proj1 M)eq_refl Mem);exact Zero. }
destruct(Ybta e f ws(proj1 Me)H Hi Ze Init)as(Lo & Fit & Hp & Stable).
exists ws;split.
- unfold YcA;cbn[List.fold_left];fold entry;rewrite Mem;cbn[snd];rewrite Sha;cbn[snd];rewrite Sponge;cbn[snd];rewrite SSZ;cbn[snd];rewrite Mpt;exact H.
- split;[exact(Stable p u T6)|].
pose proof(YP _ _ _ _ Init Me)as Mf.
refine(Ym0 after_workspace f(w2n ws+640)(proj1 Mf)_ YL9(proj2 input_key_checks)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(exists(Yaa ws(n2w 640));auto)p u T6 Mark).
intros z y args Visit Here;pose proof(YaT _ _(proj1 permanent_sponge_checks)after_workspace f _ _(proj1 Mf)ltac:(vm_compute;reflexivity)Visit)as Ex.
destruct z;cbn[YJ]in Here;try contradiction;destruct Here as[-> _];discriminate Ex.
Qed.
End QbCj.

Module QbNg.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QayH QFQ QaJF QawY Qat5 QaAb QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Import QboR QiO Qah QaB.
Import QboS Qa6E Qa31 QboT Qbk Qdj QaPJ QbI6 QbCj QiM.
Theorem Yg5F input ctxt s0 k d c p u:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Ygc d ->evaluate(Ygc,d)=(None,c) ->reached Yns c p u ->Yd6 p=true ->
exists si pl fin key b,reached attempt_body b p u /\mapped b /\YaG(w2n fin)(globals b) /\
Ya b(strlit "si")si /\memory b si=Word pl /\w2n si+96<=w2n pl /\
FLOOKUP(globals(YcA start))(strlit "mpt_key_scratch")=Some(ValWord key) /\
w2n YF<=w2n key /\w2n key+16<=w2n si /\Y7B b pl fin /\Y7 b /\YbY b Yc3 Yc2 YF /\
(exists out,FLOOKUP(globals b)(strlit "mpt_hash_scratch")=Some(ValWord out) /\
FLOOKUP(globals(YcA start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\w2n out+40<=w2n si) /\
(exists n m,Yj b si 48=Word(n2w n) /\n<1073741824 /\Yj b si 64=Word(n2w m) /\m<1073741824) /\
w2n si+96<=w2n fin /\
(forall digits,Yo(YcA start)digits ->w2n digits+640<=w2n si) /\
(exists lo arr count,sourceBase<=lo /\YbSa b si arr count lo /\w2n arr+16*count<=w2n fin).
Proof.
intros D start At Dec Path Mark.

assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YP _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(Ybtb input ctxt s0 k d c D At Dec)as(base & key & endp & Hp & Key & Front & KBase & HpD & Dc & Hsi & Obj & Desc).
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=Yaa si(n2w 96))in *.
destruct(YaWh input ctxt s0 k d c D At Dec)as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
unfold Yo in HpD,Hfin;rewrite Hfin in HpD;injection HpD as <-.
assert(Floor:YaG(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(Yby1 c u p si(w2n fin)Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(Yam _ _ Post Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(Ya6a h t si root(Yaa root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(Yaa root(n2w 32)));lia)ltac:(rewrite Mem;apply(YaZb _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(YaOP input ctxt s0 k d c D At Dec)as(base' & Hb' & hp' & G' & Span & _).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(Yo c hp')in G';unfold Yo in G';rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaG(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(Yaf8 h t _ Mh);[exists(Yaa root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
destruct(Ya3A start d c h t base M Base At Dec Rh Hash Hp)as(AtArena & Sponge & FrontSi & BaseCap).
destruct(YaOO input ctxt s0 k d c D At Dec)as(bb & PtrB & _ & _ & _ & Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si+96<=w2n pl).
{ unfold pl;pose proof(YaOp si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;
change(w2n si+96<=w2n(Yaa si(n2w 96)))in Space;lia. }
assert(HsiT:Ya t(strlit "si")si)by(unfold Ya;rewrite(proj1(YxW _ _ _ _ Hash));exact Sih).
pose proof(YP _ _ _ _ Hash Mh)as Mt.
destruct(YbyY _ t u p si(proj1 Mt)HsiT Rt Mark)as(b & Reach & Sb & MemB & Gb & Cb & Db).
exists si,pl,fin,key,b;split;[exact Reach|split;[split;[rewrite Cb;exact(proj1 Mt)|rewrite Db;exact(proj2 Mt)]|split]].
- rewrite Gb;apply(Yaf8 h t _ Mh);[exists(Yaa root(n2w 32));split;[exact Heap|lia]|exact Hash].
- split;[exact Sb|split;[rewrite MemB,Saved by lia;exact Obj|split;[exact PlGap|split;[exact Key|split;[exact Front|split;[lia|]]]]]].
split;[apply(Yay5 c b pl fin fin Desc(N.le_refl _));intros;rewrite MemB;apply Saved;lia|].
split;[unfold Y7,YaL in *;rewrite Gb;exact AtArena|split;[unfold YbY in *;rewrite Gb;exact Sponge|split]].
+ destruct(Ya5o start d Ygc M Base eq_refl At)as(out & Init & DOut & hp0 & H0 & R0).
rewrite Hp in H0;injection H0 as <-.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(Ygc,d)(proj1(path_mapped _ _ _ _ M At))eq_refl _ _ Dec)as DcOut.
pose proof(proj2(Yam _ _(proj1 mpt_scratch_checks)Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as OutH.
pose proof(Yao _ _(proj1 mpt_scratch_checks)(payload_hash_call,h)(proj1 Mh)eq_refl _ _ Hash)as OutT.
exists out;split;[rewrite Gb;transitivity(FLOOKUP(globals h)(strlit "mpt_hash_scratch"));[exact OutT|];transitivity(FLOOKUP(globals c)(strlit "mpt_hash_scratch"));[exact OutH|];transitivity(FLOOKUP(globals d)(strlit "mpt_hash_scratch"));[exact DcOut|exact DOut]|].
split;[exact Init|lia].
+ split.
* destruct(YajX input ctxt s0 k d c base(strlit "st0")40(or_introl(conj eq_refl eq_refl))D At Dec Hp)as(ns & N & Bn).
destruct(YajX input ctxt s0 k d c base(strlit "cd")56(or_intror(conj eq_refl eq_refl))D At Dec Hp)as(m & MM & Bm).
exists ns,m;unfold Yj in *;fold si in N,MM;rewrite MemB,!Saved by(rewrite Yq;pose proof(w2n_lt fin);lia);auto.
* split;[lia|split].
{ intros digits Before.
destruct(Ybs4 start d Ygc M Base(YGk _ _ D)eq_refl At)
as(w & Startup & _ & limit & DigitHeap & Fits & _).
unfold Yo in Before,Startup;rewrite Before in Startup;injection Startup as <-.
rewrite Hp in DigitHeap;injection DigitHeap as <-;lia. }
destruct(YdBl input ctxt s0 k d c D At Dec)
as(original & Origin & _ & arr & count & Rows & top & Top & Fit).
unfold Yo in Origin;rewrite Hp in Origin;injection Origin as <-.
rewrite Hfin in Top;injection Top as <-;fold si in Rows.
exists(w2n base),arr,count;split.
{ assert(FloorBase:sourceBase<=w2n YF)by(vm_compute;discriminate || reflexivity);lia. }
split;[|lia].
apply(YbAJ c b si arr fin count(w2n base)ltac:(lia)ltac:(lia));[|exact Rows].
intros a Below Until;rewrite MemB;apply Saved;lia.

Qed.
End QbNg.

Module Qcqy.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY Qad.
Import QnH Qc7 QaF Qag Qbe QaP QQ QaJ Qzq.
Import QagT QcN Qmb.
Import QsL Qav Qcv.
Import Qbtg QiZ QSS.
Import QbvO.
Import Qa89 QhD Q9L QaK0 QaB QaX QaCw Qaw Qat.
Import Parameters.
Import QbB0 QZ.
Import Q3z QbFv QbbI Qc2 Qff QaB QfI Qa2 ProtectedGlobal QaP Qav QD7 Qab Qa0 Qam.
Import alignment.
Import QbcX QSh.
Import QbMT QtJ Qdz.
Import Qbfz QaC Qag.
Import Qbhw.
Theorem Yd3P {F}(s t:state 64 F)hp fp sp st pad a ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hp ->
evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->
exists end_,w2n hp<=w2n end_ /\YaL t end_ fp sp /\YbK end_ fp sp /\memory t a=memory s a.
Proof.
intros M P O St Pad As Ap S B Low E;destruct(returning_header_count _ _ _ E)as(n & N & Cap).
destruct(YhA6 s t n hp ret(proj1 M)N(proj1 P) (proj1(proj2 O))E)
as(b & last & Body & Mem & Hs & Hashes & Nb & Ph & _ & Hroom & Droom & Limit & Cb & Db & Gb & End).
set(hashes:=Yaa hp(n2w(w2n n*8+8)))in *;set(top:=Yaa hashes(n2w(w2n n*32+32)))in *.
assert(Mb:mapped b)by(split;[exact Cb|rewrite Db;exact(proj2 M)]).
assert(Keep:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals b)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Gb,!FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Pb:YaL b top fp sp).
{ split;[exact Ph|];split;rewrite Keep by discriminate;apply P. }
assert(Ob:YbK top fp sp).
{ destruct O as(Base & Hi & Fp & Sp & Hsp & Ah & Af & Asp);change(w2n top<=scratchStart)in Limit.
repeat split;try assumption;try lia;apply aligned_align. }
assert(Nc:Ya b(strlit "n")(n2w(w2n n)))by(rewrite n2w_w2n;exact Nb).
destruct(Yj57 b last hp hashes top fp sp(w2n n)st pad a ret Mb Pb Ob Hs Hashes Nc Cap
ltac:(rewrite Keep by discriminate;exact St)ltac:(rewrite Keep by discriminate;exact Pad)As Ap S B Low Hroom Droom Body)
as(fin & Grow & Pf & Of & Saved).
unfold Yx in End;injection End as Mt Gt.
exists fin;split;[lia|];split;[unfold YaL;rewrite Gt;exact Pf|];split;[exact Of|rewrite Mt,Saved,Mem;reflexivity].
Qed.
End Qcqy.

Module Qcgz.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY Qad.
Import QnH Qc7 QaF Qag Qbe QaP QQ QaJ Qzq.
Import QagT QcN Qmb.
Import QsL Qav Qcv.
Import Qbtg QiZ QSS.
Import QbvO.
Import Qa89 QhD Q9L QaK0 QaB QaX QaCw Qaw Qat.
Import Parameters.
Import QbB0 QZ.
Import Q3z QbFv QbbI Qc2 Qff QaB QfI Qa2 ProtectedGlobal QaP Qav QD7 Qab Qa0 Qam.
Import alignment.
Import QbcX QSh.
Import QbMT QtJ Qdz.
Import Qbfz QaC Qag.
Import Qbhw.
Import Qa45 QaOY Qcqy QZ QaS.
Import Qan Qjr Qah QbY.
Local Opaque guestAst evaluate functions.
Example headers_scratch_keys :
keeps_key(strlit "keccak_st")YRw headers_body &&
keeps_key(strlit "keccak_pad")YRw headers_body = true.
Proof. vm_compute;reflexivity. Qed.
Theorem header_continuation_input {F}(s u:state 64 F)p si pl raw st pad:
mapped s ->Y7 s ->YaG(N.max(w2n si+96)(w2n pl+136))(globals s) ->
Ya s(strlit "si")si ->Ya s(strlit "pl")pl ->memory s si=panSem.Word pl ->memory s pl=panSem.Word raw ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si<=w2n pl ->
reached Qa45.attempt_validation s p u ->transaction_array_mark p=true ->
exists v,reached headers_after v p u /\mapped v /\Y7 v /\
Ya v(strlit "si")si /\Ya v(strlit "pl")pl /\memory v si=panSem.Word pl /\memory v pl=panSem.Word raw /\
YaG(N.max(w2n si+96)(w2n pl+136))(globals v) /\
FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord st) /\ FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord pad) /\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory v a=memory s a).
Proof.
intros M(hp & fp & sp & P & O) (other & Ptr & Floor & Cap)Si Pl Obj Raw St Pad As Ap S B Order Path Mark.
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(attempt_passes_headers s u p si(proj1 M)Si Path Mark)as(arr & n & en & mid & ret & A & N & Count & C & D & Mem & G & Ae & Ne & Run & Suffix).
assert(Me:mapped en)by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:YaL en hp fp sp)by(unfold YaL;rewrite G;exact P).
pose proof(fun a L R Top=>Yd3P en mid hp fp sp st pad a ret Me Pe O
ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)As Ap L R Top Run)as Keep.
destruct(Keep si S B ltac:(lia))as(fin & Grow & Pf & Of & SiMem).
destruct(Keep pl ltac:(lia)ltac:(lia)ltac:(lia))as(_ & _ & _ & _ & PlMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(YP _ en _ _ Run Me)|].
split;[exists fin,fp,sp;auto|];split;[apply Yav;[discriminate|exact Si]|];split;[apply Yav;[discriminate|exact Pl]|].
split;[change(memory mid si=panSem.Word pl);rewrite SiMem,Mem;exact Obj|];split;[change(memory mid pl=panSem.Word raw);rewrite PlMem,Mem;exact Raw|].
split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_ & Bound & _);change(w2n fin<=scratchStart)in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _)headers_scratch_keys)as(Ks & Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Ts & Tp).
assert(EnSt:FLOOKUP(globals en)(strlit "keccak_st")=Some(ValWord st))by(rewrite G;exact St).
assert(EnPad:FLOOKUP(globals en)(strlit "keccak_pad")=Some(ValWord pad))by(rewrite G;exact Pad).
split;[exact(eq_trans(Yao _ _ Ts(headers_body,en) (proj1 Me)Ks _ _ Run)EnSt)|
split;[exact(eq_trans(Yao _ _ Tp(headers_body,en) (proj1 Me)Kp _ _ Run)EnPad)|]].
intros a Low High;destruct(Keep a ltac:(lia)ltac:(lia)ltac:(lia))as(_ & _ & _ & _ & Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End Qcgz.

Module QbtC.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import Qa45 QnN.
Definition headers_body:=Yh guestFn_validate_headers.
Definition headers_result_shape:=Comb[One;One].
Definition headers_after:=match attempt_validation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example headers_prefix:attempt_validation=DecCall(strlit "vh")headers_result_shape(strlit "validate_headers")
[YkL(strlit "si")72;YkL(strlit "si")80]headers_after.
Proof. reflexivity. Qed.
Import Qa31 Qbk QaOY Qa45.
Lemma YaRJ {F}(s u:state 64 F)p si pl:
reached attempt_body s p u ->Yd6 p=true ->
Ya s(strlit "si")si ->memory s si=panSem.Word pl ->
let v:=set_var(strlit "pl")(ValWord pl)s in
reached attempt_validation v p u /\Ya v(strlit "pl")pl /\Ya v(strlit "si")si.
Proof.
intros Path Mark Si M v;rewrite attempt_validation_prefix in Path.
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with H:eval _ _=Some ?w|-_=>
destruct(Yhm _ _ _ H)as(ptr & ->);
pose proof(Ym5 _ _ _ _(Ybc _ _ _(n2w 0)Si)H)as X;
rewrite(proj1 WORD_ADD_0),M in X;injection X as <- end.
split;[|split;[apply YaS|apply Yav;[discriminate|exact Si]]].
destruct(Ya5 _ _ _ _ Tail)as[(<- & _)|(a & t & Step & More)];[discriminate Mark|].
inversion Step;subst.
- destruct(Ya5 _ _ _ _ More)as[(<- & _)|(q & z & Impossible & _)];[discriminate Mark|inversion Impossible].
- match goal with H:evaluate(panLang.Skip,_)=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;injection H as <- end;exact More.
Qed.
Theorem Yg5Z {F}(s u:state 64 F)p si:
code s=Yi ->Ya s(strlit "si")si ->
reached attempt_validation s p u ->Yd6 p=true ->
exists arr n en mid ret,
Yj s si 72=panSem.Word arr /\Yj s si 80=panSem.Word n /\w2n n<=256 /\
code en=code s /\memaddrs en=memaddrs s /\memory en=memory s /\globals en=globals s /\Ya en(strlit "arr")arr /\Ya en(strlit "n")n /\
evaluate(headers_body,en)=(Some(panSem.Return ret),mid) /\
reached headers_after(set_var(strlit "vh")ret(set_locals(locals s)mid))p u.
Proof.
intros C Si Path Mark;rewrite headers_prefix in Path.
destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>
pose proof(Yeh _ _ setup_excluded_callers _ _ _ _ _ _ C E eq_refl)as X end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ setup_excluded_callers _ en p u C X Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & _)end.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(YkL(strlit "si")72))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(YkL(strlit "si")80))as[b|]eqn:B;[|discriminate Args].
destruct(Yhm _ _ _ A)as(arr & ->);destruct(Yhm _ _ _ B)as(n & ->);injection Args as <-.
rewrite C in Look;apply headers_source_lookup in Look as(-> & -> & Shape).
match goal with E:evaluate(headers_body,?en)=(Some(panSem.Return ?ret),?mid)|-_=>exists arr,n,en,mid,ret;
destruct(returning_header_count _ _ _ E)as(v & V & Le);
change(Some(ValWord n)=Some(ValWord v))in V;injection V as <- end.
split;[exact(Ym5 _ _ _ _(Ybc _ _ _ _ Si)A)|].
split;[exact(Ym5 _ _ _ _(Ybc _ _ _ _ Si)B)|].
repeat split;assumption || reflexivity.
Qed.
End QbtC.

Module Qbv0.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY Qad.
Import QnH Qc7 QaF Qag Qbe QaP QQ QaJ Qzq.
Import QagT QcN Qmb.
Import QsL Qav Qcv.
Import Qbtg QiZ QSS.
Import QbvO.
Import Qa89 QhD Q9L QaK0 QaB QaX QaCw Qaw Qat.
Import Parameters.
Import QbB0 QZ.
Import Q3z QbFv QbbI Qc2 Qff QaB QfI Qa2 ProtectedGlobal QaP Qav QD7 Qab Qa0 Qam.
Import alignment.
Import QbcX QSh.
Import QbMT QtJ Qdz.
Import Qbfz QaC Qag.
Import Qbhw.
Import Qa45 QaOY Qcqy QZ QaS.
Import Qan Qjr Qah QbY.
Local Opaque guestAst evaluate functions.
Import Qcgz QiO QbtC Qbk Qa6A.
Theorem Ya9v {F}(s u:state 64 F)p si pl high st pad out:
mapped s ->YtY s high st pad out ->Ya s(strlit "si")si ->Ya s(strlit "pl")pl ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n si+8<=high ->
reached Qa45.attempt_validation s p u ->Yd6 p=true ->
exists v,reached QaOY.headers_after v p u /\mapped v /\YtY v high st pad out /\
Ya v(strlit "si")si /\Ya v(strlit "pl")pl /\
forall a,w2n si<=w2n a ->w2n a+8<=high ->memory v a=memory s a.
Proof.
intros M((hp & fp & sp & P & O) & (other & Ptr & Floor & Cap) & St & Pad & Out)Si Pl As Ap S B Size Path Mark.
rewrite(proj1 P)in Ptr;injection Ptr as <-.
destruct(Yg5Z s u p si(proj1 M)Si Path Mark)as(arr & n & en & mid & ret & A & N & Count & C & D & Mem & G & Ae & Ne & Run & Suffix).
assert(Me:mapped en)by(split;[rewrite C;apply M|rewrite D;apply M]).
assert(Pe:YaL en hp fp sp)by(unfold YaL;rewrite G;exact P).
pose proof(fun a L R Top=>Yd3P en mid hp fp sp st pad a ret Me Pe O
ltac:(rewrite G;exact St)ltac:(rewrite G;exact Pad)As Ap L R Top Run)as Keep.
destruct(Keep si S B ltac:(lia))as(fin & Grow & Pf & Of & SiMem).
lazymatch type of Suffix with reached _ ?v _ _=>exists v end.
split;[exact Suffix|];split;[exact(YP _ en _ _ Run Me)|].
split.
{ split;[exists fin,fp,sp;auto|];split.
- exists fin;split;[exact(proj1 Pf)|];destruct Of as(_ & Bound & _);change(w2n fin<=scratchStart)in Bound;split;[lia|exact Bound].
- destruct(proj1(andb_true_iff _ _)headers_scratch_keys)as(Ks & Kp).
destruct(proj1(andb_true_iff _ _)checked_scratch_keys)as(Ts & Tp).
split;[etransitivity;[exact(Yao _ _ Ts(_,en) (proj1 Me)Ks _ _ Run)|cbn[snd];rewrite G;exact St]|].
split;[etransitivity;[exact(Yao _ _ Tp(_,en) (proj1 Me)Kp _ _ Run)|cbn[snd];rewrite G;exact Pad]|].
etransitivity;[exact(Yao _ _(proj1 mpt_scratch_checks)(headers_body,en)(proj1 Me)eq_refl _ _ Run)|cbn[snd];rewrite G;exact Out]. }
split;[apply Yav;[discriminate|exact Si]|];split;[apply Yav;[discriminate|exact Pl]|].
intros a Low High;destruct(Keep a ltac:(lia)ltac:(lia)ltac:(lia))as(_ & _ & _ & _ & Saved).
change(memory mid a=memory s a);rewrite Saved,Mem;reflexivity.
Qed.
End Qbv0.

Module QcC7.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QayH QFQ QaJF QawY Qat5 QaAb QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Theorem verify_inherits_input_layout input ctxt s0 k d c p u base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygc d ->evaluate(Ygc,d)=(None,c) ->
reached Yns c p u ->transaction_array_mark p=true ->Yo d base ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yaa si(n2w 96)in
memory c si=panSem.Word pl ->memory c pl=panSem.Word(base+n2w 62)%w ->
exists t,reached Yazi t p u /\mapped t /\Y7 t /\YbY t Yc3 Yc2 YF /\w2n YF<=w2n si /\w2n si<=w2n pl /\YaG(N.max(w2n si+96)(w2n pl+136))(globals t) /\Ya t(strlit "si")si /\memory t si=panSem.Word pl /\memory t pl=panSem.Word(base+n2w 62)%w /\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory t a=memory c a).
Proof.
intros D At Dec Path Mark Hp si pl Obj Raw.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(YP _ _ _ _ Dec(path_mapped _ _ _ _ M At))as Mc.
destruct(YaWh input ctxt s0 k d c D At Dec)as(other & scratch & fin & Hb & Low & Sc & Hfin & Cap & Si & Layout).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as <-;fold si in Si,Layout.
assert(Floor:YaG(w2n fin)(globals c))by(exists fin;split;[exact Hfin|lia]).
destruct(transaction_runs_payload_hash c u p si(w2n fin)Mc Si Floor Path Mark)
as(h & t & root & Sih & Rth & Mem & Above & Heap & Room & Hi & Rh & Hash & Rt).
pose proof(path_mapped _ _ _ _ Mc Rh)as Mh.
destruct length_path_checks as(_ & Post & _);pose proof(proj2(Yam _ _ Post Yns c payload_hash_call h(proj1 Mc)eq_refl Rh))as Sh.
pose proof(Ya6a h t si root(Yaa root(n2w 32))scratch Mh Heap Hi Sih Rth(eq_trans Sh Sc)
ltac:(pose proof(w2n_lt(Yaa root(n2w 32)));lia)ltac:(rewrite Mem;apply(YaZb _ _ fin);[lia|exact Layout])Hash)as Keep.
destruct Layout as(Ss & SiRoom & pl' & rq & n & P & _ & _ & _ & _ & _ & _ & Input).
rewrite(proj1 WORD_ADD_0),Obj in P;injection P as <-.
destruct Input as(Sp & PlRoom & _).
assert(Saved:forall a,w2n scratch+32<=w2n a ->w2n a+8<=w2n fin ->memory t a=memory c a).
{ intros a A B;rewrite <-Mem;apply Keep;[lia|right;exact A|left;lia]. }
destruct(YaOP input ctxt s0 k d c D At Dec)as(base' & Hb' & hp' & G' & Span & _).
unfold Yo in Hb';rewrite Hp in Hb';injection Hb' as <-.
change(Yo c hp')in G';unfold Yo in G',Hfin;rewrite Hfin in G';injection G' as <-.
change(N.max(w2n si+96)(w2n pl+136)<=w2n fin)in Span.
assert(A:YaG(N.max(w2n si+96)(w2n pl+136))(globals t)).
{ apply(Yaf8 h t _ Mh);[exists(Yaa root(n2w 32));split;[exact Heap|lia]|exact Hash]. }
assert(Base:base_addr start=n2w sourceBase)by exact(Qau.Yad _ _ _ D).
destruct(Ya3A start d c h t base M Base At Dec Rh Hash Hp)as(AtArena & Sponge & Front & BaseCap).
destruct(YaOO input ctxt s0 k d c D At Dec)as(bb & PtrB & _ & _ & _ & Gap).
unfold Yo in PtrB;rewrite Hp in PtrB;injection PtrB as <-;fold si in Gap.
rewrite Yq in Gap by(change(w2n Yy)with 2952790016 in BaseCap;change(dimword 64)with 18446744073709551616;lia).
assert(SiFit:w2n si+96<=w2n Yy)by lia.
assert(PlGap:w2n si<=w2n pl).
{ unfold pl;pose proof(YaOp si(n2w 96)ltac:(lia)ltac:(rewrite word_sub_w2n;[change(96<=w2n Yy-w2n si);lia|apply WORD_LS;lia]))as Space;
change(w2n si+96<=w2n(Yaa si(n2w 96)))in Space;lia. }
exists t;split;[exact Rt|];split;[exact(YP _ _ _ _ Hash Mh)|];split;[exact AtArena|];split;[exact Sponge|];split;[lia|];split;[exact PlGap|];split;[exact A|];split;[unfold Ya;rewrite(proj1(YxW _ _ _ _ Hash));exact Sih|].
split;[rewrite Saved by lia;exact Obj|];split;[rewrite Saved by lia;exact Raw|].
intros a AboveSi Inside;apply Saved;lia.
Qed.
End QcC7.

Module QcC8.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ.
Local Transparent Yi.
Lemma forwards_attempt_l1:forwards_attempt_input(Yh guestFn_attempt_l1).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_run_attempt)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_here|reflexivity].
Qed.
Lemma forwards_attempt_l2:forwards_attempt_input(Yh guestFn_attempt_l2).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l1)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l1|reflexivity].
Qed.
Lemma forwards_attempt_l3:forwards_attempt_input(Yh guestFn_attempt_l3).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l2)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l2|reflexivity].
Qed.
Lemma forwards_attempt_l4:forwards_attempt_input(Yh guestFn_attempt_l4).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l3)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l3|reflexivity].
Qed.
Lemma forwards_attempt_l5:forwards_attempt_input(Yh guestFn_attempt_l5).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l4)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l4|reflexivity].
Qed.
Lemma forwards_attempt_l6:forwards_attempt_input(Yh guestFn_attempt_l6).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l5)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l5|reflexivity].
Qed.
Lemma forwards_attempt_l7:forwards_attempt_input(Yh guestFn_attempt_l7).
Proof.
apply forwards_decl;[discriminate|].
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l6)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l6|reflexivity].
Qed.
Lemma forwards_verify_stateless_new_payload:forwards_attempt_input(Yh guestFn_verify_stateless_new_payload).
Proof.
do 2(apply forwards_decl;[discriminate|]).
apply forwards_left;[reflexivity|].
eapply forwards_handler with(child:=Yh guestFn_attempt_l7)(sh:=One);[vm_compute;reflexivity|exact forwards_attempt_l7|reflexivity].
Qed.
Lemma forwards_verify_call:forwards_attempt_input Yazi.
Proof.
eapply forwards_binding with(child:=Yh guestFn_verify_stateless_new_payload)(rt:=One);
[vm_compute;reflexivity|exact forwards_verify_stateless_new_payload|reflexivity|reflexivity].
Qed.
End QcC8.

Module QcUX.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QayH QFQ QaJF QawY Qat5 QaAb QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Import QcC7 QaPJ QcC8 Qa45 QaOY Qcgz.
Theorem installed_after_headers input ctxt s0 k p u array:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yo u array ->
exists base v,let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in let pl:=Yaa si(n2w 96)in
reached headers_after v p u /\mapped v /\Y7 v /\Ya v(strlit "si")si /\Ya v(strlit "pl")pl /\
memory v si=panSem.Word pl /\memory v pl=panSem.Word(base+n2w 62)%w /\YaG(N.max(w2n si+96)(w2n pl+136))(globals v) /\
FLOOKUP(globals v)(strlit "keccak_st")=Some(ValWord Yc3) /\
FLOOKUP(globals v)(strlit "keccak_pad")=Some(ValWord Yc2) /\ w2n YF<=w2n si<=w2n pl /\
exists d c,reached QG.entry_call(set_clock k s0)Ygc d /\evaluate(Ygc,d)=(None,c) /\Yo d base /\
(forall a,w2n si<=w2n a ->w2n a+8<=N.max(w2n si+96)(w2n pl+136) ->memory v a=memory c a).
Proof.
intros D Path Mark Arr.
destruct(array_decoded_storage input ctxt s0 k p u array D Path Mark Arr)as(d & c & base & At & Dec & Suffix & Hp & _ & Obj & Raw & _).
destruct(verify_inherits_input_layout input ctxt s0 k d c p u base D At Dec Suffix Mark Hp Obj Raw)
as(t & Rt & Mt & Arena & (St & Pad & As & Ap & Pads & Top) & Front & Order & Floor & Si & O & R & Before).
set(si:=Yaa base(n2w(LENGTH input)+n2w 8)%w)in *;set(pl:=Yaa si(n2w 96))in *.
destruct(forwards_verify_call _ t u p si(proj1 Mt)Si Rt Mark)as(b & Rb & Sib & Mem & Gl & Cb & Db).
assert(Mb:mapped b)by(split;[rewrite Cb;apply Mt|rewrite Db;apply Mt]).
assert(Ab:Y7 b)by(destruct Arena as(h & fp & sp & P & Or);exists h,fp,sp;split;[unfold YaL;rewrite Gl;exact P|exact Or]).
assert(Ob:memory b si=panSem.Word pl)by(rewrite Mem;exact O).
destruct(attempt_reads_payload b u p si pl Rb Mark Sib Ob)as(V & Plb & Siv).
lazymatch type of V with reached _ ?en _ _=>set(entry:=en)in * end.
assert(Fb:YaG(N.max(w2n si+96)(w2n pl+136))(globals b))by(rewrite Gl;exact Floor).
destruct(header_continuation_input entry u p si pl(base+n2w 62)%w Yc3 Yc2 Mb Ab Fb Siv Plb Ob
ltac:(change(memory b pl=panSem.Word(base+n2w 62)%w);rewrite Mem;exact R)
ltac:(change(FLOOKUP(globals b)(strlit "keccak_st")=Some(ValWord Yc3));rewrite Gl;exact St)
ltac:(change(FLOOKUP(globals b)(strlit "keccak_pad")=Some(ValWord Yc2));rewrite Gl;exact Pad)
As Ap ltac:(lia)ltac:(lia)Order V Mark)as(v & Tail & Mv & Av & Sv & Pv & ObjV & RawV & Fv & Stv & Padv & After).
exists base,v;cbn zeta;repeat first[assumption|split].
exists d,c;split;[exact At|];split;[exact Dec|];split;[exact Hp|].
intros a Low High;rewrite(After a Low High);change(memory b a=memory c a);rewrite Mem;exact(Before a Low High).
Qed.
End QcUX.

Module Qdli.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat Qc7 QaC QaM Qgk QaJ Qc2 QaF Qbd QaP Qid Qak QacT Qa1H.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbbL QaHl QVk Qbav Qa49.
Import QaX Qav Qcl.
Import QaJD QaIF Qg1 QaBP Q8l.
Import Qabo Qbtj QaNN QJ Qaa.
Import QbqK.
Lemma Ylov {F} keys:forall off tail(s t:state 64 F)scratch(v:string->word 64)ret,
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
(forall k,In k keys ->Ya s(strlit k)(v k)) ->
w2n scratch+off+8*N.of_nat(List.length keys)<dimword 64 ->
evaluate(store_payload_offsets off keys tail,s)=(Some(panSem.Return ret),t) ->
exists u,locals u=locals s /\globals u=globals s /\scratch_values(memory u)scratch off(map v keys) /\
(forall a,w2n a<w2n scratch+off \/ w2n scratch+off+8*N.of_nat(List.length keys)<=w2n a ->memory u a=memory s a) /\
(forall root start,reached root start(store_payload_offsets off keys tail)s ->reached root start tail u) /\
evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
induction keys as[|k ks IH];intros off tail s t scratch v ret G L Fit E.
- exists s;repeat split;auto.
- destruct(YcM _ _ _ _ _ _ E)as(b & Put & Run).
destruct(YbE s b _(loc k)_(v k) (Ye5m s scratch off G)(L k(or_introl eq_refl))Put)as(_ & W & Other).
destruct(Ybi _ _ _ _ Put)as(Loc & Gl).
cbn[List.length]in Fit;rewrite Nat2N.inj_succ in Fit.
destruct(IH(off+8)tail b t scratch v ret ltac:(rewrite Gl;exact G)ltac:(intros key K;unfold Ya;rewrite Loc;apply L;right;exact K)ltac:(lia)Run)
as(u & Lu & Gu & Fields & Prev & Site & Body).
assert(Addr:w2n(scratch+n2w off)%w=w2n scratch+off)by(apply Yq;lia).
exists u;split;[congruence|];split;[congruence|];split;[split;[rewrite Prev by(left;lia);exact W|exact Fields]|].
split;[|split;[intros root start At;apply Site;eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Put)]|exact Body]].
intros a B;cbn[List.length]in B;rewrite Nat2N.inj_succ in B;rewrite Prev by lia;apply Other;intro Eq;apply(f_equal w2n)in Eq;lia.
Qed.
End Qdli.

Module Qb8z.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbqK QcTk Qabp QahB QaB QfI Qbe Qag Qab Qav.
Import QaRG Qdli.
Theorem Yeht {F}(start s t:state 64 F)scratch lo vh rq len ret:
mapped start ->reached QG.entry_call start Ya7d s ->
FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+24<dimword 64 ->
Ya s(strlit "o_pl")lo ->Ya s(strlit "o_vh")vh ->Ya s(strlit "o_rq")rq ->Ya s(strlit "nlen")len ->
evaluate(Ya7d,s)=(Some(panSem.Return ret),t) ->
exists b,reached QG.entry_call start YUI b /\evaluate(YUI,b)=(Some(panSem.Return ret),t) /\
locals b=locals s /\globals b=globals s /\w2n lo<=w2n vh /\w2n vh<=w2n rq /\w2n rq<=w2n len /\(forall addr,w2n scratch+24<=w2n addr ->memory b addr=memory s addr).
Proof.
intros M Site Sc Fit Lo Vh Rq Len E;rewrite YgTv in E,Site.
set(v:=fun k:string=>if bool_decide(k="o_pl")then lo else if bool_decide(k="o_vh")then vh else rq).
assert(V:forall k,In k YcYM ->Ya s(strlit k)(v k))by(intros k[<-|[<-|[<-|[]]]];[exact Lo|exact Vh|exact Rq]).
destruct(Ylov YcYM 0 _ s t scratch v ret Sc V ltac:(change(w2n scratch+0+8*3<dimword 64);lia)E)
as(c & Lc & Gc & (E0 & E1 & E2 & _) & Keep & Path & Run).
destruct(YaB YbDY YUI _ _ _ eq_refl Run)as(b & Check & Body).
pose proof(Path _ _ Site)as Rc;pose proof(proj1(path_mapped _ _ _ _ M Rc))as C.
assert(R:reached QG.entry_call start YUI b)by(eapply reached_child;[exact Rc|exact(seq_right_run _ _ _ _ Check)]).
destruct(YgTs c b scratch lo vh rq len C ltac:(rewrite Gc;exact Sc)ltac:(unfold Ya;rewrite Lc;exact Len)E0 E1 E2 Check)as(A & B & D).
pose proof(Ydf _(YbP 5)YbDY eq_refl c b _ C Check)as Clean.
assert(Lb:locals b=locals c)by(destruct(YbI _ _ _ _ _ Check Logic.I)as(? & ? & ? & ? & ? & ? & _ & _ & _ & _ & ->);reflexivity).
exists b;split;[exact R|];split;[exact Body|];split;[congruence|];split;[exact(eq_trans(f_equal snd Clean)Gc)|];split;[exact A|];split;[exact B|];split;[exact D|].
intros addr High;rewrite(f_equal fst Clean:memory b=memory c);apply Keep;right;change(w2n scratch+0+24<=w2n addr);lia.
Qed.
End Qb8z.

Module QcgA.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast GasLimit.
Import Qkq QdB Qkx QcJ QPi Qe7 QaM QJ Qc2 QdQ QN QT Qgk QaF QaJ Qak QU QY Qag Qfb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition decoder:=Yh guestFn_decode_payload.
Definition gas_store:=Store(increment(strlit "pl")(n2w 88))YevZ.
Definition field_mark(p:prog 64):=match p with Seq(Store(Op Add[Var Local k;panLang.Const off])_)_=>
bool_decide(k=strlit "pl" /\ off=n2w 88)|_=>false end.
Definition after_gas:=marked_tail field_mark decoder.


Fixpoint protects_field(key:mlstring) (slot:word 64) (p:prog 64):bool:=
match p with
| Seq(Store(Op Add[Var Local k;panLang.Const off])(Op _ _))q=>
bool_decide(k=key /\ off<>slot) && protects_field key slot q
| panLang.Return(Var Local k)=>bool_decide(k=key)
| _=>false end.
Lemma Ykjv {F} key slot p:protects_field key slot p=true ->
forall(s t:state 64 F)ptr ret,Ya s key ptr ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
ret=ValWord ptr /\memory t(ptr+slot)%w=memory s(ptr+slot)%w.
Proof.
induction p;intros Check entry end_ ptr ret Ptr E;cbn[protects_field]in Check;try discriminate Check.
- destruct p1;try discriminate Check;destruct e;try discriminate Check;destruct b;try discriminate Check;
destruct l as[|x[|y[|z zs]]];try discriminate Check;destruct x;try discriminate Check;destruct v;try discriminate Check;
destruct y;try discriminate Check;destruct e0;try discriminate Check.
apply Bool.andb_true_iff in Check as[Good Q];apply bool_decide_spec in Good as[-> Sep].
destruct(YcM _ _ _ _ _ _ E)as(u & W & Tail).
pose proof(proj1(Ybi _ _ _ _ W))as Loc.
assert(P:Ya u key ptr)by(unfold Ya;rewrite Loc;exact Ptr).
destruct(IHp2 Q u end_ ptr ret P Tail)as(Ret & Mem);split;[exact Ret|rewrite Mem].
destruct(Yuk _ _ _ _ W)as(value & V);destruct(Yxb _ _ _ _ V)as(written & ->).
destruct(YbE _ _ _ _ _ _(Ybc _ _ _ _ Ptr)V W)as(_ & _ & Frame).
apply Frame;intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;congruence.
- destruct e;try discriminate Check;destruct v;try discriminate Check;apply bool_decide_spec in Check;subst.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Ptr in E.
destruct(_<=?_)in E;try discriminate E;injection E as Eq State;subst;auto.
Qed.
Example remaining_fields:protects_field(strlit "pl")(n2w 88)after_gas=true.
Proof. reflexivity. Qed.
End QcgA.

Module QcC9.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat QaME Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qkx Qkq Qak QnN QaF.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QbvN Qaj QkY Qtk.
Import QNI QbFu Qi1 QbFw QbV6 QaRG QaJ Qae.
Import QbFB Qb8z QahB QaM QacS Qak Qci Qam7 Qgk QaME Qaf Qa8 Qab.
Local Opaque guestAst evaluate_decls.
Import QcgA QbbL QacT Qabo QaF QY QdB Qbe QVk Qcl.
Definition Yc1t(q:prog 64):=forall F input(s t:state 64 F)raw pl ret,
mapped s ->Ya s(strlit "p")raw ->Ya s(strlit "pl")pl ->
w2n raw+420<=w2n pl ->w2n pl+136<dimword 64 ->
YaVn s raw input(YPD input) ->
evaluate(q,s)=(Some(panSem.Return ret),t) ->
ret=ValWord pl /\Yj t pl 88=panSem.Word(n2w(declaredGasLimit input)).
Lemma YeSO {F} input(s t:state 64 F)raw hi:
memaddrs t=memaddrs s ->be t=be s ->w2n raw+420<=hi ->hi<dimword 64 ->
(forall addr,w2n addr<hi ->memory t addr=memory s addr) ->
YaVn s raw input(YPD input) ->YaVn t raw input(YPD input).
Proof.
intros D E Bound Fit Keep Bytes j J;unfold mem_load_byte;rewrite D,E,Keep;[apply Bytes;exact J|].
unfold byte_align;rewrite w2n_align,Yq by lia;change((w2n raw+j)/8*8<hi);lia.
Qed.
Lemma YevW off e q:off<136 ->Yc1t q ->
Yc1t(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)q).
Proof.
intros Off Tail F input s t raw pl ret M P Pl Bound Fit Bytes E;destruct(YcM _ _ _ _ _ _ E)as(u & Put & Run).
destruct(Ybi _ _ _ _ Put)as(L & G).
destruct(evaluate_invariants _ _ _ _ Put)as(D & _ & BE & _).
assert(K:forall addr,w2n addr<w2n pl ->memory u addr=memory s addr).
{ eapply(Ysh s u _ _ _(w2n pl)M(Ybc s(strlit "pl")pl(n2w off)Pl));[rewrite Yq by lia;lia|exact Put]. }
exact(Tail F input u t raw pl ret(YP _ _ _ _ Put M)
ltac:(unfold Ya;rewrite L;exact P)ltac:(unfold Ya;rewrite L;exact Pl)Bound Fit
(YeSO input s u raw(w2n pl)D BE Bound ltac:(lia)K Bytes)Run).
Qed.
Lemma Yj65:Yc1t(Seq gas_store after_gas).
Proof.
intros F input s t raw pl ret M P Pl Bound Fit Bytes E;destruct(YcM _ _ _ _ _ _ E)as(u & Put & Tail).
pose proof(Yimn s raw input P Bytes)as Value.
destruct(YbE _ _ _ _ _ _(Ybc _ _ _(n2w 88)Pl)Value Put)as(_ & Cell & _).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite(proj1(Ybi _ _ _ _ Put));exact Pl).
destruct(Ykjv _ _ _ remaining_fields _ _ _ _ Pu Tail)as(Out & Saved).
split;[exact Out|unfold Yj;rewrite Saved;exact Cell].
Qed.
Theorem YiNK:Yc1t YaTa.
Proof.
repeat first[exact Yj65|apply YevW;[lia|]].
Qed.
Theorem YlgY:Yc1t YeQs.
Proof.
apply(YevW 32);[lia|];apply(YevW 40);[lia|].
intros F input s t raw pl ret M P Pl Bound Fit Bytes E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & last & Args & Look & Body & Tail & ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP]in Args;let e:=match type of Args with context[eval s ?e]=>e end in destruct(eval s e)as[x|]eqn:X in Args;[|discriminate Args];injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YbZe en z v(n2w 44) (proj1 M)eq_refl ltac:(discriminate)Body)as MG;destruct(evaluate_invariants _ _ _ _ Body)as(D & _ & BE & _)end.
set(bound:=set_var(strlit "nwd")v(set_locals(locals s)z))in *.
assert(Mb:mapped bound)by exact(YP _ _ _ _ Body M).
assert(Bb:YaVn bound raw input(YPD input)).
{ apply(YeSO input s bound raw(w2n pl)D BE Bound ltac:(lia));[intros a _;exact(f_equal(fun f=>f a)(f_equal fst MG))|exact Bytes]. }
exact(YiNK F input bound last raw pl ret Mb ltac:(apply Yav;[discriminate|exact P])ltac:(apply Yav;[discriminate|exact Pl])Bound Fit Bb Tail).
Qed.
End QcC9.

Module Qdlj.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import QaeF Qabo QVk Qid Qgk.
Import Q76.
Definition Ybwv keys(p:prog 64):=forall F(s t:state 64 F)pl scratch(cell:word 64),
mapped s ->Ya s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n cell<=w2n pl ->w2n pl+136<dimword 64 ->YbBa s keys ->
evaluate(p,s)=(None,t) ->globals t=globals s /\memory t cell=memory s cell.
Lemma Ykqr keys off e:0<off<136 ->Ybwv keys(panLang.Store(increment(strlit "pl")(n2w off))e).
Proof.
intros O F s t pl scratch cell M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybi _ _ _ _ Put))|].
eapply(Ysh s t(increment(strlit "pl")(n2w off))e _(w2n pl+1)M(Ybc _ _ _ _ Pl));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Lemma YdOP keys off k:off<32 ->List.In k keys ->Ybwv keys(panLang.Store(Yaw1 off)(Var Local k)).
Proof.
intros Off InK F s t pl scratch cell M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybi _ _ _ _ Put))|].
destruct(Yuk _ _ _ _ Put)as(v & V);destruct(Words k InK v V)as(w & ->).
assert(D:eval s(Yaw1 off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold Yaw1;destruct(N.eqb_spec off 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn[eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
apply(YaeB _ _ _ _ _ _ D V Put);intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.
Lemma Ykqt keys p:arithmetic_read_only(arithmetic_reader 5)p=true ->Ybwv keys p.
Proof. intros H F s t pl scratch cell M _ _ _ _ _ E;pose proof(Ydf _(YbP 5)p H s t None(proj1 M)E)as Eq;split;[exact(f_equal snd Eq)|exact(f_equal(fun obs=>fst obs cell)Eq)]. Qed.
Lemma Ykqu keys x y:(forall k,QaP.framed k x=true) ->Ybwv keys x ->Ybwv keys y ->Ybwv keys(Seq x y).
Proof.
intros Frame X Y F s t pl scratch cell M P Sc Before Fit W E;destruct(Ya3 _ _ _ _ E)as(u & H & T).
destruct(X F s u pl scratch cell M P Sc Before Fit W H)as(G & Mem).
assert(L:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intro k;exact(QaP.Ybl k x(Frame k)_ _ _ H Logic.I)).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
assert(Wu:YbBa u keys)by(intros k K v;rewrite L;apply W,K).
destruct(Y F u t pl scratch cell(YP _ _ _ _ H M)Pu ltac:(rewrite G;exact Sc)Before Fit Wu T)as(Gt & M2);split;congruence.
Qed.
Lemma Ykqs keys k sh op args body:k<>strlit "pl" ->Ybwv(k::keys)body ->
Ybwv keys(Dec k sh(Op op args)body).
Proof.
intros Diff Inner F s t pl scratch cell M P Sc Below Fit W E;destruct(YdH _ _ _ _ _ _ E)as(v & u & Ev & Body & ->).
destruct(Yxb s op args v Ev)as(w & ->).
assert(Wb:YbBa(set_var k(ValWord w)s)(k::keys)).
{ intros nm[<-|InK]v V;cbn[locals set_var set_locals]in V;rewrite FLOOKUP_UPDATE in V.
- destruct(decide(k=k))in V;[injection V as <-;exists w;reflexivity|congruence].
- destruct(decide(k=nm))as[->|Ne];[injection V as <-;eauto|exact(W nm InK v V)]. }
exact(Inner F(set_var k(ValWord w)s)u pl scratch cell M(Yav _ _ _ _ _ Diff P)Sc Below Fit Wb Body).
Qed.
Theorem Ykqq:Ybwv[]YeVE.
Proof.
repeat first[apply Ykqu;[intro;reflexivity| |]|apply Ykqs;[discriminate|]|
apply Ykqr;lia|
apply(YdOP _ 0);[lia|cbn;auto]|apply(YdOP _ 8);[lia|cbn;auto]|
apply(YdOP _ 16);[lia|cbn;auto]|apply(YdOP _ 24);[lia|cbn;auto]|
apply Ykqt;vm_compute;reflexivity].
Qed.
End Qdlj.

Module QcUY.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat QaME Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qkx Qkq Qak QnN QaF.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QbvN Qaj QkY Qtk.
Import QNI QbFu Qi1 QbFw QbV6 QaRG QaJ Qae.
Import QbFB Qb8z QahB QaM QacS Qak Qci Qam7 Qgk QaME Qaf Qa8 Qab.
Local Opaque guestAst evaluate_decls.
Import QcgA QbbL Qabo QaF QY QdB Qbe QVk Qcl.
Import QcC9 Qa2J Qdlj Q76 QWk QXB QaeF Qci Qe7 QacT Qab QrR.
Example split_keeps_input_locals:prefix_target YeQG[strlit "pl";strlit "p"]YaFh=Some YakA.
Proof. reflexivity. Qed.
Theorem Yj7j {F} input(start s t:state 64 F)raw pl scratch hp ret:mapped start ->
reached QG.entry_call start YaFh s ->Ya s(strlit "pl")pl ->Ya s(strlit "p")raw ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n raw ->w2n raw+420<=w2n pl ->Yo s hp ->w2n pl+136<=w2n hp ->w2n hp<=w2n Yy ->
YaVn s raw input(YPD input) ->
evaluate(YaFh,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\Yj t pl 88=panSem.Word(n2w(declaredGasLimit input)).
Proof.
intros M Site Pl P Sc Below Gap H Room Fit Bytes E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgP _ _ _ _ split_keeps_input_locals _ _ _ _ _ Site E)as(b & last & Path & R & Slots & Run).
destruct(YfW _ _ _ _ _ Path)as(pre & Cut & Data).
assert(Small:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(fun cell Inside=>Ykqq F s pre pl scratch cell Ms Pl Sc Inside Small ltac:(intros k Bad;contradiction)Cut)as Frame.
pose proof(proj1(Frame pl ltac:(lia)))as G.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl;change(memory pre=memory b)in Mem;change(globals pre=globals b)in Gl.
assert(Hb:Yo b hp)by(unfold Yo;rewrite <-Gl,G;exact H).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Pl).
assert(RawB:Ya b(strlit "p")raw)by(unfold Ya;rewrite(Slots _(or_intror(or_introl eq_refl)));exact P).
pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(YAU _ _ _ _ _ _ _ _ _ _ R Run)as(vs & pc & ls & rt & val & z & last2 & Args & Look & Visit & Call & Rc & Body).
assert(Fn:FLOOKUP Yi(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(YahT,Comb[One;One])))by(vm_compute;reflexivity).
rewrite(proj1 Mb)in Look;pose proof(QrR.lookup_body _ _ _ _ _ _ _ _ Fn Look)as Eq;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(YcpQ start entry z val hp M Mb Visit Hb ltac:(lia)Call)as Keep end.
lazymatch type of Body with evaluate(_,?st)=_=>set(bound:=st)in * end.
assert(Mc:mapped bound)by exact(path_mapped _ _ _ _ M Rc).
assert(Bc:YaVn bound raw input(YPD input)).
{ intros j J;pose proof(Bytes j J)as Byte;unfold mem_load_byte in *.
set(addr:=byte_align(raw+n2w j)%w)in *.
assert(Bounds:w2n scratch+32<=w2n addr<=w2n pl)by(unfold addr,byte_align;rewrite w2n_align,Yq by lia;change(w2n scratch+32<=(w2n raw+j)/8*8<=w2n pl);lia).
assert(Dom:memaddrs bound=memaddrs s)by exact(eq_trans(proj2 Mc)(eq_sym(proj2 Ms))).
assert(BE:be bound=be s)by exact(eq_trans(reached_byte_order _ _ _ _ Rc)(eq_sym(reached_byte_order _ _ _ _ Site))).
change(memory bound)with(memory z);rewrite Dom,BE,(Keep addr ltac:(lia));change(memory(set_locals ls(dec_clock b)))with(memory b);rewrite <-Mem,(proj2(Frame addr Bounds));exact Byte. }
destruct(YlgY F input bound last2 raw pl ret Mc
ltac:(apply Yav;[discriminate|exact RawB])ltac:(apply Yav;[discriminate|exact Pb])Gap Small Bc Body)as(Out & End).
destruct(YrI _ _ _ _ _ Path _ _ Run)as(final & Run2 & D);rewrite E in Run2;injection Run2 as <-.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs2 & pc2 & ls2 & rt2 & v2 & z2 & last3 & Args2 & Look2 & Call2 & Body2 & ->).
rewrite Args in Args2;injection Args2 as <-;rewrite(proj1 Mb),Look in Look2;injection Look2 as <- <- <-.
rewrite Call in Call2;injection Call2 as <- <-;unfold bound in Body;rewrite Body in Body2;injection Body2 as <-.
split;[exact Out|pose proof(f_equal fst D)as Dt;change(memory t=memory last2)in Dt;unfold Yj;rewrite Dt;exact End].
Qed.
End QcUY.

Module QcDa.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qch Qcl QaQ Qeh QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcR QhL Qaf QU.
Import QhG QaU QfD Qc2 QaM.
Import QcQ QmU QcN Qa8.
Import Qdy QaZ.
Import QaP QY Qbh Qat Qa7 Qf0 Qaw Qae QhD Qag Qne QpF Qak QZ Qbc QQ QpQ Qbt QbD.
Import Parameters.
Import lemmas.
Import Qnc Qdr QdQ.
Import QaJ Qi9 Qdb QaF Qc7 QeA Qm6 QkP Qfw.
Import QrY.
Import Qq2.
Import QlM Qdw Qfk Qi3 Qe7 QaB QdK QaS Qa2 Qhp QbP.
Import QaX QJ6 QhJ QDr QiZ QsL QpH.
Import Qbu Qci QLM Qbl QCd QG1 QBh Qd5 Qbz.
Import QLm QKQ Qf0 QbU Qbw QJX QBH Qmj QcQ.
Import QLB Qaa.
Import QbH.
Import Qbd Qav QcD Qf4 QhT QpO Qpn QBA QeQ QfJ Qhg QkX Qc9 Qad QxJ QwX Qr4 QaI.
Import alignment.
Import Qse Qah QbV Qfu QvE Qdz.
Local Opaque Yi guestAst evaluate.
Import Qq3 Qdf Qf2.
Import QvB.
Import QhT Qpn.
Import QzE QaS Qg1.
Import Q5a QiE Qlm.


Import Q4g Qab.
Import Qwl Q8S.
Import Q9a Q55 QaL QbY Qee Qff QnW QZW Qid.
Import Q7C Qa0 QaY Q6M Qhj.
Import QFQ Qan.
Import QpN QfZ QZ QU QbN.
Import asm.
Import Q9i Qvy QaC QSh Q0m.
Import Q4h.
Import Q56 Qfb.
Import Qaac.
Import QZX QEz QOb QrR.
Import QaB Qc7.
Import QabV.
Import QdB.
Import QabG QcJ.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QacS Qyj.
Import QfI Qbe Qcv Q8R Qaaq Qlu.

Import Qg1 QZ Qc7.
Import Qd3 QWk QVt QVE.
Import QUp Qdf.
Import QXB QaX.
Import QVk Qid Qgk.
Import Qa2J Qabo QaeF.
Import QcUY QcC9 Qkq QY QNI QcgA.
Import GasLimit.
Theorem YkNO {F} input(start s t:state 64 F)raw pl scratch ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_payload)s ->
Ya s(strlit "p")raw ->Yo s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+32<=w2n raw ->w2n raw+420<=w2n pl ->w2n pl<=w2n Yy ->YaVn s raw input(YPD input) ->
evaluate(Yh guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl /\Yj t pl 88=panSem.Word(n2w(declaredGasLimit input)).
Proof.
intros M Site P Hp Sc Below Gap Fit Bytes E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(tail:=match Yh guestFn_decode_payload with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq Yasr tail,s)=(Some(panSem.Return ret),t))in E.
destruct(YaB Yasr tail s t ret eq_refl E)as(a & Gate & Rest).
pose proof(Ydf _(YsA 3)Yasr eq_refl s a _(proj1 Ms)Gate)as Data.
assert(Sa:reached QG.entry_call start tail a)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Gate)]).
destruct(YAU _ _ _ _ _ _ _ _ _ _ Sa Rest)as(vs & pc & ls & rt & val & z & end_ & Args & Look & Visit & Alloc & Bound & Stores).
injection Args as <-;pose proof(YP _ _ _ _ Gate Ms)as Ma.
unfold lookup_code in Look;rewrite(proj1 Ma),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdK st z(n2w 136)val(proj1 Ma)eq_refl Alloc)as(h & Ptr & Room & Lim & -> & Mem & G)end.
change(Yo a h)in Ptr;unfold Yo in Ptr,Hp;rewrite(f_equal snd Data:globals a=globals s),Hp in Ptr;injection Ptr as <-.
specialize(Room Fit);change(w2n pl+136<=w2n(Yaa pl(n2w 136)))in Room.
lazymatch type of Stores with evaluate(_,?st)=_=>set(b:=st)in Stores,Bound end.
assert(Pl:Ya b(strlit "pl")pl)by apply YaS.
assert(Raw:Ya b(strlit "p")raw)by(apply Yav;[discriminate|change(Ya a(strlit "p")raw);unfold Ya;rewrite(QaP.Ybl(strlit "p")Yasr eq_refl _ _ _ Gate Logic.I);exact P]).
destruct(YcM _ _ _ _ _ _ Stores)as(u & Put & End).
pose proof(Ybc b(strlit "pl")pl(n2w 0)Pl)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbE b u _(loc "p")pl raw Dest Raw Put)as(_ & Cell & Other).
destruct(Ybi _ _ _ _ Put)as(L & G2).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact Pl).
assert(Gu:globals u=globals s |+ (strlit "heap_ptr",ValWord(Yaa pl(n2w 136))))by(rewrite G2;change(globals b)with(globals z);rewrite G;change(globals a |+ (strlit "heap_ptr",ValWord(Yaa pl(n2w 136)))=globals s |+ (strlit "heap_ptr",ValWord(Yaa pl(n2w 136))));rewrite(f_equal snd Data:globals a=globals s);reflexivity).
assert(Su:reached QG.entry_call start YaFh u)by(eapply reached_child;[exact Bound|exact(seq_right_run _ _ _ _ Put)]).
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M Su).
assert(Ru:Ya u(strlit "p")raw)by(unfold Ya;rewrite L;exact Raw).
assert(Bu:YaVn u raw input(YPD input)).
{ apply(YeSO input s u raw(w2n pl) (eq_trans(proj2 Mu)(eq_sym(proj2 Ms)))
(eq_trans(reached_byte_order _ _ _ _ Su)(eq_sym(reached_byte_order _ _ _ _ Site)))Gap(w2n_lt pl));[|exact Bytes].
intros a0 Low;rewrite Other by(intro Eq;subst a0;lia).
change(memory z a0=memory s a0);rewrite Mem;exact(f_equal(fun m=>m a0)(f_equal fst Data:memory a=memory s)). }
destruct(Yj7j input start u end_ raw pl scratch(Yaa pl(n2w 136))ret M Su Pu Ru ltac:(rewrite Gu,FLOOKUP_UPDATE;exact Sc)Below Gap ltac:(unfold Yo;rewrite Gu,FLOOKUP_UPDATE;reflexivity)Room Lim Bu End)as(Rv & W).
destruct(Ya8 _ _ _ _ _ _ _ _ Rest)as(args2 & body2 & loc2 & sh2 & val2 & end2 & final & Args2 & Look2 & Call2 & Tail2 & ->).
injection Args2 as <-;unfold lookup_code in Look2;rewrite(proj1 Ma),Yet in Look2;destruct(_ && _)%bool in Look2;[injection Look2 as BP LS RT;subst body2 loc2 sh2|discriminate Look2].
rewrite Alloc in Call2;injection Call2 as <- <-;unfold b in Stores;rewrite Stores in Tail2;injection Tail2 as <-;split;[exact Rv|exact W].
Qed.
End QcDa.

Module QcDb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QN QT QU QZ Qat Qc7 QaC QaM Qgk QaJ Qc2 QaF Qbd QaP Qid Qak QacT Qa1H.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbbL QaHl QVk Qbav Qa49.
Import QaX Qav Qcl.
Import QaJD QaIF Qg1 QaBP Q8l.
Import Qabo Qbtj QaNN QJ Qaa.
Import QbqK QaB Qbe QfI Qag QQ.
Import QbB7 QbB8 Qad Qae QawY QU3 Qkk Qa2J QG.
Import lemmas.
Import QbB9.
Import QbM0 QeK.
Import QbWe QbWf QahB QEE QbIU Qab Qa2 Qah ProtectedGlobal.
Import GasLimit.
Import Qb1P QcDa QbkS QbkT QbIU Qkq QY.
Theorem YhJZ {F} input(start s t:state 64 F)si pl scratch raw n ret:
mapped start ->reached QG.entry_call start YUI s ->
Ya s(strlit "si")si ->Yo s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->
w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n n<=2^32 ->
w2n scratch+32<=w2n raw ->w2n raw+420<=w2n pl ->YaVn s raw input(YPD input) ->
extra.OPT_MMAP(eval s)YadM=Some[ValWord raw;ValWord n] ->evaluate(YUI,s)=(Some(panSem.Return ret),t) ->
Yj t pl 88=panSem.Word(n2w(declaredGasLimit input)).
Proof.
intros M Site Si H Sc Low Room Hi Cap RawLow RawHi Bytes A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yry _ _ _ _ _ _ _ _ _ _ Site E)as(vs & pc & ls & rt & val & z & last & Args & Look & Visit & Call & Sh & Cont & Body & ->).
rewrite A in Args;injection Args as <-.
rewrite(proj1 Ms)in Look;destruct(YcUr _ _ _ _ _ Look)as[-> ->].
assert(Before:w2n(Yal9 pl)+32=w2n pl)by(apply YbUv;lia).
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in * end.
pose proof(YkNO input start entry z raw pl scratch val M Visit eq_refl H Sc RawLow RawHi Hi Bytes Call)as(_ & Written).
destruct(YdBn start entry z pl(Yal9 pl)scratch raw n val M Ms Visit H Hi ltac:(lia)Sc
ltac:(pose proof(w2n_lt pl);lia)eq_refl eq_refl Cap Call)as(hp & Hz & Bound & -> & Layout).
destruct(YcM _ _ _ _ _ _ Body)as(u & Put & Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(inst:=b)in * end.
assert(Sib:Ya inst(strlit "si")si)by(apply Yav;[discriminate|exact Si]).
pose proof(Ybc inst(strlit "si")si(n2w 0)Sib)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbE inst u _(loc "pl")si pl Dest(YaS _ _ _)Put)as(_ & W & Rest).
destruct(Ybi _ _ _ _ Put)as(Loc & G).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbD(strlit "ssz_offs")_(Ybw(strlit "ssz_offs")6)YaCX eq_refl entry z _(proj1 Ms)Call);exact Sc. }
assert(Ru:reached QG.entry_call start Yagf u)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(U:Ya u(strlit "si")si)by(unfold Ya;rewrite Loc;exact Sib).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sz).
assert(Hu:Yo u hp)by(unfold Yo;rewrite G;exact Hz).
pose proof(proj1(proj2 Layout))as PlRoom.
set(cell:=(pl+n2w 88)%w).
assert(Acell:w2n cell=w2n pl+88)by(unfold cell;apply Yq;pose proof(w2n_lt hp);lia).
assert(Frame:memory last cell=memory u cell).
{ apply(YcpG F start u last si cell scratch ret M Ru);[|pose proof(w2n_lt pl);lia|lia|right;lia|exact Tail].
split;[exact U|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;split;[exact Hu|split;[lia|exact Bound]]]. }
change(memory last cell=panSem.Word(n2w(declaredGasLimit input)));rewrite Frame,Rest by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Written.
Qed.
End QcDb.

Module QcDc.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat QaME Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qkx Qkq Qak QnN QaF.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QbvN Qaj QkY Qtk.
Import QNI QbFu Qi1 QbFw QbV6 QaRG QaJ Qae.
Import QbFB Qb8z QahB QaM QacS Qak Qci Qam7 Qgk QaME Qaf Qa8 Qab.
Local Opaque guestAst evaluate_decls.
Import QcDb.
Definition Yj6Q input(start:state 64 HostMemory)base scratch pl:=
let raw:=(base+n2w 62)%w in exists en z n v,reached QG.entry_call start(Yh guestFn_decode_payload)en /\
evaluate(Yh guestFn_decode_payload,en)=(Some(panSem.Return v),z) /\Ya en(strlit "p")raw /\Ya en(strlit "len")n /\
Yo en pl /\FLOOKUP(globals en)(strlit "ssz_offs")=Some(ValWord scratch) /\
540<=w2n n /\w2n raw+w2n n<=w2n pl /\w2n scratch+32<=w2n raw /\w2n pl<=w2n Yy /\YaBS en raw input 62(w2n n).
Theorem YkI5 input start final base scratch:
mapped start ->YdRU input start final base scratch ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in Yj6Q input start base scratch(Yaa si(n2w 96)) /\
(YPD input=62 ->Yj final(Yaa si(n2w 96))88=panSem.Word(n2w(declaredGasLimit input))).
Proof.
intros M(s & t & len & ret & Site & Run & Last & Np & Len & Si & Sc & Hp & Room & Away & Sep & Cap & Bytes)si.
set(np:=(base+n2w 18)%w)in *;set(pl:=Yaa si(n2w 96))in *;fold si in Hp,Room,Sep,Cap;fold pl in Hp,Sep,Cap |- *.
destruct(Y7A _ _ _ _ _ _ _ _ _ Site Run)as(v0 & t0 & V0 & R0 & E0 & Mem0).
destruct(Yxb _ _ _ _ V0)as(lo & ->).
destruct(Y7A _ _ _ _ _ _ _ _ _ R0 E0)as(v1 & t1 & V1 & R1 & E1 & Mem1);destruct(Yxb _ _ _ _ V1)as(vh & ->).
destruct(Y7A _ _ _ _ _ _ _ _ _ R1 E1)as(v2 & t2 & V2 & R2 & E2 & Mem2);destruct(Yxb _ _ _ _ V2)as(rq & ->).
lazymatch type of E2 with evaluate(_,?x)=_=>set(b:=x)in * end.
assert(C:mapped b)by exact(path_mapped _ _ _ _ M R2).
assert(L:Ya b(strlit "o_pl")lo)by(unfold b;apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]]).
assert(V:Ya b(strlit "o_vh")vh)by(unfold b;apply Yav;[discriminate|apply YaS]).
assert(Q:Ya b(strlit "nlen")len)by(unfold b;repeat(apply Yav;[discriminate|]);exact Len).
assert(Fit:w2n scratch+24<dimword 64)by(pose proof(w2n_lt pl);lia).
destruct(Yeht start b t2 scratch lo vh rq len ret M R2 Sc Fit L V ltac:(apply YaS)Q E2)
as(c & Rc & Ec & Lc & Gc & A & B & D & Keep).
destruct(YgP _ _ _ _ Yc1s _ _ _ _ _ R2 E2)as(after & last & Path & _ & _ & _).
destruct(YfW _ _ _ _ _ Path)as(pre & Cut & _).
destruct(YcLc b pre scratch lo vh rq len np si(proj1 C)Sc L V ltac:(apply YaS)Q ltac:(lia)Room Cut)as(-> & Sl).
assert(Len44:44<=w2n len)by(change(w2n(n2w 44:word 64))with 44 in A;lia).
set(raw:=(base+n2w 62)%w).
assert(Plus:(np+n2w 44)%w=raw)by(unfold np,raw;rewrite <-WORD_ADD_ASSOC,word_add_n2w;reflexivity).
set(n:=(vh-n2w 44)%w)in *.
assert(Args:extra.OPT_MMAP(eval c)YadM=Some[ValWord raw;ValWord n]).
{ cbn[YadM extra.OPT_MMAP loc eval];rewrite Lc;assert(Pb:Ya b(strlit "np")np)by(unfold b;repeat(apply Yav;[discriminate|]);exact Np).
rewrite Pb,L,V;change(Some[ValWord(np+(n2w 44+n2w 0))%w;ValWord n]=Some[ValWord raw;ValWord n]);rewrite(proj1 WORD_ADD_0),Plus;reflexivity. }
destruct(YAU _ _ _ _ _ _ _ _ _ _ Rc Ec)as(vs & pc & ls & sh & val & z & end_ & Inp & Look & Visit & Body & _ & _).
rewrite Args in Inp;injection Inp as <-.
assert(Fn:FLOOKUP Yi(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_payload,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M Rc)),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as PC LS RT;subst pc ls sh|discriminate Look].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in * end.
assert(Min:540<=w2n n)by(exact(Yheo en z val n(proj1(path_mapped _ _ _ _ M Visit))eq_refl Body)).
assert(N:w2n n=w2n vh-44)by(unfold n;rewrite word_sub_w2n by(apply WORD_LS;exact A);reflexivity).
assert(Raw:w2n raw=w2n np+44)by(rewrite <-Plus;apply Yq;pose proof(w2n_lt si);lia).
assert(Window:YaBS en raw input 62(w2n n)).
{ intros j J;rewrite <-Plus,<-WORD_ADD_ASSOC,word_add_n2w.
pose proof(Bytes(44+j)ltac:(lia))as Original.
assert(Ad:w2n(np+n2w(44+j))%w=w2n np+(44+j))by(apply Yq;pose proof(w2n_lt si);lia).
assert(Above:w2n scratch+24<=w2n(byte_align(np+n2w(44+j))%w))by(unfold byte_align;rewrite w2n_align,Ad;change(w2n scratch+24<=(w2n np+(44+j))/8*8);lia).
assert(Dm:memaddrs en=memaddrs s)by(exact(eq_trans(proj2(path_mapped _ _ _ _ M Visit))(eq_sym(proj2(path_mapped _ _ _ _ M Site))))).
assert(Endian:be en=be s)by(exact(eq_trans(reached_byte_order _ _ _ _ Visit)(eq_sym(reached_byte_order _ _ _ _ Site)))).
unfold mem_load_byte;rewrite Dm,Endian;change(memory en)with(memory c);rewrite Keep by exact Above.
replace(62+j)with(18+(44+j))by lia;exact Original. }
split.
2:{ intro Offset;assert(Field:YaVn c raw input(YPD input))by(rewrite Offset;intros j J;exact(Window j ltac:(lia))).
assert(Sic:Ya c(strlit "si")si)by(unfold Ya;rewrite Lc;change(Ya b(strlit "si")si);unfold b;repeat(apply Yav;[discriminate|]);exact Si).
assert(ScC:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite Gc;exact Sc).
assert(Hc:Yo c pl)by(unfold Yo;rewrite Gc;exact Hp).
assert(Size:w2n n<=2^32)by(change(w2n pl<=2952790016)in Cap;change(w2n n<=4294967296);lia).
assert(W:Yj t2 pl 88=panSem.Word(n2w(declaredGasLimit input))).
{ apply(YhJZ input start c t2 si pl scratch raw n ret M Rc Sic Hc ScC ltac:(lia)Sep Cap Size ltac:(lia)ltac:(lia)Field Args Ec). }
unfold Yj;rewrite Last,(f_equal fst Mem0:memory t=memory t0),(f_equal fst Mem1:memory t0=memory t1),(f_equal fst Mem2:memory t1=memory t2);exact W. }
exists en,z,n,val;split;[exact Visit|];split;[exact Body|];split;[reflexivity|];split;[reflexivity|].
split;[change(Yo c pl);unfold Yo;rewrite Gc;exact Hp|].
split;[change(FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch));rewrite Gc;exact Sc|].
rewrite Plus in Sl;fold n in Sl;split;[exact Min|];split;[apply(N.le_trans _ _ _ Sl);lia|];split;[change(w2n scratch+32<=w2n raw);lia|];auto.
Qed.






Theorem Yjg0 input ctxt s0 k s t base:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
reached QG.entry_call(set_clock k s0)Ygc s ->evaluate(Ygc,s)=(None,t) ->Yo s base ->
let si:=Yaa base(n2w(LENGTH input)+n2w 8)%w in
Yj t(Yaa si(n2w 96))88=panSem.Word(n2w(declaredGasLimit input)).
Proof.
intros D At Run Hp;destruct(Yb1F input ctxt s0 k s t D At Run)as(b & scratch & Hb & Bytes).
unfold Yo in Hp,Hb;rewrite Hp in Hb;injection Hb as <-.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(YdqU input(set_clock k s0)t base scratch M Bytes)as(Start & View).
exact(proj2(YkI5 input(set_clock k s0)t base scratch M View)Start).
Qed.
End QcDc.

Module Qa0U.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat QaME Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qkx Qkq Qak QnN QaF.
Import GasLimit.
Import alignment.

Import list.
Import Parameters SourceSemantics.
Import HostMemory.
Import QbvN Qaj QkY Qtk.
Import QNI QbFu Qi1 QbFw QbV6 QaRG QaJ Qae.
Import QbFB Qb8z QahB QaM QacS Qak Qci Qam7 Qgk QaME Qaf Qa8 Qab.
Local Opaque guestAst evaluate_decls.
Import QcgA QbbL QacT Qabo QaF QY QdB Qcl.
Import Qlu Qcv QfI Qbe Qag QVk.
Definition YaHx:=Yh guestFn_check_gas_limit.
Definition Yiqd:=match YaHx with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma Ycvl {F} g tail(s t:state 64 F)v:v<>ValWord(n2w 0) ->
evaluate(Seq(If g(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)tail,s)=(Some(panSem.Return v),t) ->
eval s g=Some(ValWord(n2w 0)) /\evaluate(tail,s)=(Some(panSem.Return v),t).
Proof.
intros NZ E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|]eqn:Test;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;subst w;rewrite(evaluate_eqn panLang.Skip)in E;auto.
- rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;try discriminate E;exfalso;apply NZ;congruence.
Qed.
Theorem Yfn7 {F}(s t:state 64 F)lim v:
Ya s(strlit "gas_limit")lim ->v<>ValWord(n2w 0) ->evaluate(YaHx,s)=(Some(panSem.Return v),t) ->5000<=w2n lim.
Proof.
intros Lim NZ E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & delta & mid & last & A & L & Call & Tail & _).
lazymatch type of Tail with evaluate(_,?en)=_=>assert(Le:Ya en(strlit "gas_limit")lim)by(apply Yav;[discriminate|exact Lim])end.
destruct(Ycvl _ _ _ _ _ NZ Tail)as(_ & T1);destruct(Ycvl _ _ _ _ _ NZ T1)as(_ & T2).
destruct(Ycvl _ _ _ _ _ NZ T2)as(Test & _);destruct(YMW _ _ _ Test)as(x & min & X & Y & Bound).
lazymatch type of Le with Ya ?en _ _=>change(Ya en(strlit "gas_limit")x)in X end;unfold Ya in Le,X;rewrite Le in X;injection X as <-;injection Y as <-;exact Bound.
Qed.
Definition YlEZ:=match Yh guestFn_udiv with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Lemma Yfgn {F}(s t:state 64 F)ret a b:code s=Yi ->Ya s(strlit "a")a ->Ya s(strlit "b")b ->b<>n2w 0 ->
evaluate(Yh guestFn_udiv,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros C A B NZ E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & last & Args & L & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite A,B in Args;injection Args as <-.
unfold lookup_code in L;rewrite C,udivmod_declaration in L;destruct(_ && _)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Ygsv en z _ b C eq_refl NZ Call)as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(Yf6 no_reads YgZ YlEZ eq_refl en last _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Tail)as R end.
exact(eq_trans R D).
Qed.
Theorem YevX {F}(s t:state 64 F)parent ret:code s=Yi ->Ya s(strlit "parent_gas_limit")parent ->
evaluate(YaHx,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros C P E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & last & Args & L & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite P in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "udiv")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_udiv,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as PC LS RT;subst pc ls rt|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yfgn en z v parent(n2w 1024)C eq_refl eq_refl ltac:(discriminate)Call)as D end.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(Yf6 no_reads YgZ Yiqd eq_refl en last _(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Tail)as R end.
exact(eq_trans R D).
Qed.
End Qa0U.

Module Qb12.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY QbyI Qak Quv QnN.
Import Qbjq Qa0U Qae.
Definition gas_limit_args:= [YkL(strlit "pl")88;YkL(strlit "parent")104].
Definition db_bindings:=match payload_gas_suffix with DecCall _ _ _ _(Seq _ b)=>b|_=>panLang.Skip end.
Definition gas_ok_gate:prog 64:=If(Cmp Equal(loc "gas_ok")(panLang.Const(n2w 0)))(Raise(strlit "BlockErr")(panLang.Const(n2w 10)))panLang.Skip.
Example gas_limit_to_database:payload_gas_suffix=DecCall(strlit "gas_ok")One(strlit "check_gas_limit")gas_limit_args(Seq gas_ok_gate db_bindings).
Proof. reflexivity. Qed.
Theorem transaction_database_frame {F}(s u:state 64 F)p pl limit:
code s=Yi ->Ya s(strlit "pl")pl ->Yj s pl 88=panSem.Word limit ->
reached payload_gas_suffix s p u ->transaction_array_mark p=true ->
exists v,reached db_bindings v p u /\memory v=memory s /\globals v=globals s /\Ya v(strlit "pl")pl /\5000<=w2n limit /\ memaddrs v=memaddrs s /\(forall l,l<>strlit "gas_ok" ->FLOOKUP(locals v)l=FLOOKUP(locals s)l).
Proof.
intros C P Slot Path Mark;rewrite gas_limit_to_database in Path;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(b & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yeh _ _ array_excluded_callers _ _ _ _ _ _ C E eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ array_excluded_callers _ en p u C No Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Clock)end.
cbn[gas_limit_args extra.OPT_MMAP]in Args;destruct(eval s(YkL(strlit "pl")88))as[a|]eqn:A;[|discriminate Args];
destruct(eval s(YkL(strlit "parent")104))as[b|]eqn:B;[|discriminate Args];injection Args as <-.
destruct(Yhm _ _ _ A)as(lim & ->);destruct(Yhm _ _ _ B)as(parent & ->).
pose proof(Ym5 _ _ _ _(Ybc _ _ _(n2w 88)P)A)as L;change(Yj s pl 88=panSem.Word lim)in L;rewrite Slot in L;injection L as <-.
assert(Fn:FLOOKUP Yi(strlit "check_gas_limit")=Some([(strlit "gas_limit",One);(strlit "parent_gas_limit",One)],(YaHx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as PC LS RT;subst|discriminate Look].
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in * end.
match goal with Body:evaluate(YaHx,?en)=(Some(panSem.Return ?rv),?mid)|-_=>pose proof(YevX en mid parent rv C eq_refl Body)as Data;
assert(Cb:code bound=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C));
assert(Value:FLOOKUP(locals bound)(strlit "gas_ok")=Some rv)by(unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
destruct(array_suffix gas_ok_gate db_bindings bound p u Cb eq_refl Tail Mark)as(v & Passed & R).
pose proof(guard_zero_on_fallthrough _ _ _ _ _ Passed)as Test.
match goal with Body:evaluate(YaHx,?en)=(Some(panSem.Return ?rv),?mid)|-_=>assert(NZ:rv<>ValWord(n2w 0))by
(intros Zero;rewrite Zero in Value;cbn[gas_ok_gate eval loc]in Test;rewrite Value in Test;discriminate Test);
pose proof(Yfn7 en mid limit rv eq_refl NZ Body)as Min end.
pose proof(YbYU _ _ _ _ _ Passed)as ->;exists bound;split;[exact R|];split;[exact(f_equal fst Data)|];split;[exact(f_equal snd Data)|];split;[apply Yav;[discriminate|exact P]|split;[exact Min|]].
split;[match goal with Body:evaluate(YaHx,_)=_|-_=>exact(proj1(evaluate_invariants _ _ _ _ Body))end|].
intros l Ne;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qb12.

Module QcUZ.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY QbyI Qak Quv QnN.
Import Qbjq.
Definition layout_view {F} (s:state 64 F)l g :=
(FLOOKUP(locals s)l,FLOOKUP(globals s)g,memory s,memaddrs s).
Definition layout_agrees {F}(s t:state 64 F):=forall l g,strlit "nh"<>l ->strlit "parent"<>l ->
strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->layout_view s l g=layout_view t l g.
Definition gas_layout_path(b:prog 64) :=forall F(s u:state 64 F)p,
code s=Yi ->reached b s p u ->transaction_array_mark p=true ->
exists v,reached payload_gas_suffix v p u /\layout_agrees v s.
Lemma layout_decl k sh e b:(k=strlit "nh" \/ k=strlit "parent") ->gas_layout_path b ->gas_layout_path(Dec k sh e b).
Proof.
intros Ne Next F s u p C R Mark;destruct(Ya5 _ _ _ _ R)as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?st _ _=>destruct(Next F st u p C Tail Mark)as(v & V & H)end.
exists v;split;[exact V|];intros l g N P B G;rewrite(H l g N P B G);destruct Ne as[->| ->];unfold layout_view;cbn[set_var set_locals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma layout_prefix a b:excludes_site transaction_array_mark outside_array_callers a=true ->
(forall F(s t:state 64 F),evaluate(a,s)=(None,t) ->layout_agrees t s) ->
gas_layout_path b ->gas_layout_path(Seq a b).
Proof.
intros X Keep Next F s u p C R Mark;destruct(array_suffix _ _ _ _ _ C X R Mark)as(z & E & Tail).
destruct(Next F z u p ltac:(rewrite(evaluate_code_invariant _ _ _ _ E);exact C)Tail Mark)as(v & V & H).
exists v;split;[exact V|];intros l g N P B G;exact(eq_trans(H l g N P B G) (Keep F s z E l g N P B G)).
Qed.
Lemma layout_global k e b:(k=strlit "block_hashes" \/ k=strlit "block_hashes_n") ->gas_layout_path b ->gas_layout_path(Seq(Assign Global k e)b).
Proof.
intros Ne P;apply layout_prefix;[reflexivity| |exact P].
intros F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate E;injection E as <-.
intros l g N Fresh B G;destruct Ne as[->| ->];unfold layout_view;cbn[set_kvar set_global set_globals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma layout_guard a b:excludes_site transaction_array_mark outside_array_callers a=true ->is_raise_guard a=true ->gas_layout_path b ->gas_layout_path(Seq a b).
Proof.
intros X G P;apply layout_prefix;[exact X| |exact P];intros F s t E;destruct(Yb7B _ G _ _ _ E(or_introl eq_refl))as(_ & ->);red;reflexivity.
Qed.
Theorem header_gas_layout:gas_layout_path headers_after.
Proof.
unfold headers_after,Qa45.attempt_validation,attempt_body,Yh,guestFn_run_attempt;cbn iota.
apply layout_decl;[auto|];apply layout_guard;[reflexivity|reflexivity|];apply layout_decl;[auto|].
apply layout_global;[auto|];apply layout_global;[auto|];apply layout_guard;[reflexivity|reflexivity|];apply layout_guard;[reflexivity|reflexivity|].
intros F s u p C R Mark;exists s;split;[exact R|red;reflexivity].
Qed.
End QcUZ.

Module QbRS.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY QbyI Qak Quv QnN.
Import Qbjq.
Import Qa31 Qbk QcUZ.
Definition YbP0 {F}(a b:prog 64)(s:state 64 F)p u:
Yd6(Seq a b)=false ->code s=Yi -> excludes_site Yd6 outside_array_callers a=true ->
reached(Seq a b)s p u -> Yd6 p=true ->
exists z,evaluate(a,s)=(None,z) /\ reached b z p u.
Proof.
intros Off C X Path Mark;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(q & z & Edge & Tail)];[congruence|].
inversion Edge;subst.
- pose proof(YaT _ _ setup_excluded_callers _ _ _ _ C X Tail);congruence.
- eexists;split;eassumption.
Qed.
Definition YbyZ(b:prog 64) :=forall F(s u:state 64 F)p,
code s=Yi ->reached b s p u ->Yd6 p=true ->
exists v,reached payload_gas_suffix v p u /\layout_agrees v s.
Lemma Yg5S k sh e b:(k=strlit "nh" \/ k=strlit "parent") ->YbyZ b ->YbyZ(Dec k sh e b).
Proof.
intros Ne Next F s u p C R Mark;destruct(Ya5 _ _ _ _ R)as[(<- & _)|(q & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?st _ _=>destruct(Next F st u p C Tail Mark)as(v & V & H)end.
exists v;split;[exact V|];intros l g N P B G;rewrite(H l g N P B G);destruct Ne as[->| ->];unfold layout_view;cbn[set_var set_locals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Yg5U a b:Yd6(Seq a b)=false ->excludes_site Yd6 outside_array_callers a=true ->
(forall F(s t:state 64 F),evaluate(a,s)=(None,t) ->layout_agrees t s) ->
YbyZ b ->YbyZ(Seq a b).
Proof.
intros Off X Keep Next F s u p C R Mark;destruct(YbP0 _ _ _ _ _ Off C X R Mark)as(z & E & Tail).
destruct(Next F z u p ltac:(rewrite(evaluate_code_invariant _ _ _ _ E);exact C)Tail Mark)as(v & V & H).
exists v;split;[exact V|];intros l g N P B G;exact(eq_trans(H l g N P B G) (Keep F s z E l g N P B G)).
Qed.
Lemma Yg5T k e b:(k=strlit "block_hashes" \/ k=strlit "block_hashes_n") ->YbyZ b ->YbyZ(Seq(Assign Global k e)b).
Proof.
intros Ne P;apply Yg5U;[reflexivity|reflexivity| |exact P].
intros F s t E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];try discriminate E;injection E as <-.
intros l g N Fresh B G;destruct Ne as[->| ->];unfold layout_view;cbn[set_kvar set_global set_globals locals globals memory memaddrs];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Ye65 a b:Yd6(Seq a b)=false ->excludes_site Yd6 outside_array_callers a=true ->is_raise_guard a=true ->YbyZ b ->YbyZ(Seq a b).
Proof.
intros Off X G P;apply Yg5U;[exact Off|exact X| |exact P];intros F s t E;destruct(Yb7B _ G _ _ _ E(or_introl eq_refl))as(_ & ->);red;reflexivity.
Qed.
Theorem Yk95:YbyZ headers_after.
Proof.
unfold headers_after,Qa45.attempt_validation,attempt_body,Yh,guestFn_run_attempt;cbn iota.
apply Yg5S;[auto|];apply Ye65;[reflexivity|reflexivity|reflexivity|];apply Yg5S;[auto|].
apply Yg5T;[auto|];apply Yg5T;[auto|];apply Ye65;[reflexivity|reflexivity|reflexivity|];apply Ye65;[reflexivity|reflexivity|reflexivity|].
intros F s u p C R Mark;exists s;split;[exact R|red;reflexivity].
Qed.
End QbRS.

Module Qdlk.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qe8 QFQ Qax Qaa QkY Qab QrR Qbi Qbz.
Import QaPJ QY QcJ QPi QdB.
Import QaOY QbyI Qak Quv QnN.
Import Qbjq Qa0U Qae.
Import Qbk Qa31 Qb12 QbRS.
Theorem Yk9S {F}(s u:state 64 F)p pl:
code s=Yi ->Ya s(strlit "pl")pl ->
reached payload_gas_suffix s p u ->Yd6 p=true ->
exists v,reached db_bindings v p u /\memory v=memory s /\globals v=globals s /\Ya v(strlit "pl")pl /\ memaddrs v=memaddrs s /\(forall l,l<>strlit "gas_ok" ->FLOOKUP(locals v)l=FLOOKUP(locals s)l).
Proof.
intros C P Path Mark;rewrite gas_limit_to_database in Path;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(b & z & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yeh _ _ setup_excluded_callers _ _ _ _ _ _ C E eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ setup_excluded_callers _ en p u C No Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs & Args & Look & Clock)end.
cbn[gas_limit_args extra.OPT_MMAP]in Args;destruct(eval s(YkL(strlit "pl")88))as[a|]eqn:A;[|discriminate Args];
destruct(eval s(YkL(strlit "parent")104))as[b|]eqn:B;[|discriminate Args];injection Args as <-.
destruct(Yhm _ _ _ A)as(lim & ->);destruct(Yhm _ _ _ B)as(parent & ->).
assert(Fn:FLOOKUP Yi(strlit "check_gas_limit")=Some([(strlit "gas_limit",One);(strlit "parent_gas_limit",One)],(YaHx,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_ && _)%bool in Look;[injection Look as PC LS RT;subst|discriminate Look].
lazymatch type of Tail with reached _ ?st _ _=>set(bound:=st)in * end.
match goal with Body:evaluate(YaHx,?en)=(Some(panSem.Return ?rv),?mid)|-_=>pose proof(YevX en mid parent rv C eq_refl Body)as Data;
assert(Cb:code bound=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C));
assert(Value:FLOOKUP(locals bound)(strlit "gas_ok")=Some rv)by(unfold bound;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity)end.
destruct(YbP0 gas_ok_gate db_bindings bound p u eq_refl Cb eq_refl Tail Mark)as(v & Passed & R).
pose proof(YbYU _ _ _ _ _ Passed)as ->;exists bound;split;[exact R|];split;[exact(f_equal fst Data)|];split;[exact(f_equal snd Data)|];split;[apply Yav;[discriminate|exact P]|idtac].
split;[match goal with Body:evaluate(YaHx,_)=_|-_=>exact(proj1(evaluate_invariants _ _ _ _ Body))end|].
intros l Ne;unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qdlk.

Module QbyO.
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
Import QN QT QU QZ Qc7 QaM Qc2 Qbd QaP Qak QJ QQ Qae Qbe QfI QWk QVt QUp QXB QVE Qd3 Qdf QbN QaY Qg1 Qh2 QaZ Qa8 QU3 QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qace Qag QaOW Qaen QaOX QaM Qgk Qav QaX QaC.
Import Qat Qacf Qads Qab QaB QfI QEE Qae QaJ Qad.
Import QcJ QY Qaem Qabp Qacd Qaf QZ Qdu Q76 QVk.
Import QbN QU3.
Import QaQj Qa2N Qa0P QaME QaRG Qa2O QaJF.
Import alignment.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics Parameters.
Import Qa5c QakM Qai9 Qi1 QaeY QajB QEE QrR.
Import QaIg Qal1 Qak3 Qak2 Qai7 QakL QkY QhZ Qmq QpH.
Import QbaG Qapx QamF QamQ QahC QalB Qaku Qaj Qau QBz Qtk QAT Qbi Qav2 QawF Qah Qa2 QaY.
Import QbbR QbaH QayH QFQ QaJF QawY Qat5 QaAb QbP QaS.
Local Opaque guestAst evaluate_decls.
Import Qbc2 Qaq4 Qark QaqH.
Import Qbc3 QbY Qan Qaw.
Import QcC7 QaPJ QcC8 Qa45 QaOY Qcgz.
Import QcUX Qbjq.
Import QcDc.
Import Qb12 QcUZ QbRS Qdlk Qa6A Qbk.
Theorem YaRI {F}(h u:state 64 F)p si pl high st pad out:
mapped h ->YtY h high st pad out ->Ya h(strlit "si")si ->Ya h(strlit "pl")pl ->
reached QaOY.headers_after h p u ->Yd6 p=true ->
exists b,reached db_bindings b p u /\mapped b /\YtY b high st pad out /\Ya b(strlit "si")si /\Ya b(strlit "pl")pl /\memory b=memory h.
Proof.
intros M(Arena & Floor & St & Pad & Out)Si Pl Rest Mark.
destruct(Yk95 _ h u p(proj1 M)Rest Mark)as(v & R & View).
assert(L:forall l,strlit "nh"<>l ->strlit "parent"<>l ->FLOOKUP(locals v)l=FLOOKUP(locals h)l).
{ intros l N P;exact(f_equal(fun x=>fst(fst(fst x))) (View l(strlit "heap_ptr")N P ltac:(discriminate)ltac:(discriminate))). }
assert(G:forall g,strlit "block_hashes"<>g ->strlit "block_hashes_n"<>g ->FLOOKUP(globals v)g=FLOOKUP(globals h)g).
{ intros g B N;exact(f_equal(fun x=>snd(fst(fst x))) (View(strlit "si")g ltac:(discriminate)ltac:(discriminate)B N)). }
pose proof(View(strlit "si")(strlit "heap_ptr")ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)ltac:(discriminate))as Fixed.
pose proof(f_equal(fun x=>snd(fst x))Fixed)as Mem;change(memory v=memory h)in Mem.
pose proof(f_equal snd Fixed)as Dom;change(memaddrs v=memaddrs h)in Dom.
assert(Cv:code v=Yi)by(rewrite <-(YlG _ _ _ _ R),(YlG _ _ _ _ Rest);apply M).
assert(Pv:Ya v(strlit "pl")pl)by(unfold Ya;rewrite L by discriminate;exact Pl).
destruct(Yk9S v u p pl Cv Pv R Mark)as(b & Rb & Mb & Gb & Pb & Db & Lb).
exists b;split;[exact Rb|].
assert(Cb:code b=Yi)by(rewrite <-(YlG _ _ _ _ Rb),(YlG _ _ _ _ R);exact Cv).
split;[split;[exact Cb|rewrite Db,Dom;apply M]|].
split.
{ split.
- destruct Arena as(hp & fp & sp & (H & Fp & Sp) & A);exists hp,fp,sp;split;[unfold YaL;rewrite Gb;repeat rewrite G by discriminate;auto|exact A].
- split;[destruct Floor as(hp & H & Span);exists hp;rewrite Gb,G by discriminate;auto|].
rewrite Gb;repeat rewrite G by discriminate;auto. }
split;[unfold Ya;rewrite Lb,L by discriminate;exact Si|];split;[exact Pb|exact(eq_trans Mb Mem)].
Qed.
End QbyO.

Module QboU.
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
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qu1 Qaxk QRB Qay Qb6 QaoU QaJx QfX.
Import QaTB.
Import Parameters SourceSemantics.
Import Qdz Qdt QQ Qp0 Qxv Qd3 QmR Qiz QXz QaC Qg1 QqF Qb3 QaP QaY.
Import QaH Qa1J QZ.
Import QaXG Qa46 Qa3P Qrp QSI Qdx QM9.
Import QbmQ QbFK.
Import QY QPi QcJ QJ QaoU.
Import Qa6z.
Import alignment.
Import QbIZ Qae Qad QaSX.
Import QbM5.
Import Q9K QbP Qaw Qhp Qlm QaS QdK Qa2 Qdt.
Import Qa6A.
Import QbM6 QFQ Qe8 Qbi Qax.
Import Qbk Qa31 QfK.
Lemma setup_database_binding {F}(s u:state 64 F)key off q p:
code s=Yi ->Yd6 p=true ->
reached(DecCall key One(strlit "nodedb_build")(witness_database_args off)q)s p u ->
exists pc ls rt ret t,QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)pc ls rt /\
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) /\reached q(set_var key ret(set_locals(locals s)t))p u.
Proof.
intros C Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & _)|(pc & b & Edge & Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(Yeh _ _ setup_excluded_callers _ _ _ _ _ _ C H eq_refl)as Ex end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaT _ _ setup_excluded_callers _ en _ _ C Ex Tail);congruence end.
- do 5 eexists;split;[eassumption|];split;eassumption.
Qed.
Theorem YbkV {F}(s u:state 64 F)si n m high st pad out p:
mapped s ->YtY s high st pad out ->Ya s(strlit "si")si ->
Yj s si 48=panSem.Word(n2w n) ->n<1073741824 ->Yj s si 64=panSem.Word(n2w m) ->m<1073741824 ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n si ->w2n pad+136<=w2n si ->w2n out+32<=w2n si ->
w2n si+72<=high ->high<dimword 64 ->
reached(Ybdx(strlit "nodedb"))s p u ->Yd6 p=true ->
exists z,reached Ybpj z p u /\mapped z /\YtY z high st pad out /\
(forall a,w2n si<=w2n a ->w2n a+8<=high ->memory z a=memory s a) /\
(forall k,k<>strlit "nodedb" ->k<>strlit "codedb" ->FLOOKUP(locals z)k=FLOOKUP(locals s)k).
Proof.
intros M W Si N0 N1 M0 M1 As Ap S P O Size Fit Path Mark;rewrite database_bindings_shape in Path.
destruct(setup_database_binding s u(strlit "nodedb")40 _ p(proj1 M)Mark Path)as(pc & ls & rt & ret & t & Site & Run & Rest).
lazymatch type of Rest with reached _ ?x _ _=>set(b:=x)in * end.
destruct(YbFf s t si 40 n(w2n si)high st pad out(strlit "nodedb")pc ls rt ret M W Si N0 N1 As Ap S P O Site Run)
as(Mb & Wb & Keep & Loc).
assert(Sib:Ya b(strlit "si")si)by(unfold Ya;rewrite Loc by discriminate;exact Si).
assert(Code:Yj b si 64=panSem.Word(n2w m)).
{ unfold Yj;rewrite Keep;[exact M0| |];rewrite Yq by lia;lia. }
destruct(setup_database_binding b u(strlit "codedb")56 _ p(proj1 Mb)Mark Rest)as(q & ls2 & rt2 & rv & last & Call & End & Tail).
destruct(YbFf b last si 56 m(w2n si)high st pad out(strlit "codedb")q ls2 rt2 rv Mb Wb Sib Code M1 As Ap S P O Call End)
as(Mz & Wz & Kept & Loc2).
eexists;split;[exact Tail|];split;[exact Mz|];split;[exact Wz|];split.
- intros a L H;rewrite(Kept a L H);exact(Keep a L H).
- intros k N C;rewrite(Loc2 k C);exact(Loc k N).
Qed.
End QboU.

Module Qbv1.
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
Import QT QU QN Qbd.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qu1 Qaxk QRB Qay Qb6 QaoU QaJx QfX.
Import QaTB.
Import Parameters SourceSemantics.
Import Qdz Qdt QQ Qp0 Qxv Qd3 QmR Qiz QXz QaC Qg1 QqF Qb3 QaP QaY.
Import QaH Qa1J QZ.
Import QaXG Qa46 Qa3P Qrp QSI Qdx QM9.
Import QbmQ QbFK.
Import QY QPi QcJ QJ QaoU.
Import Qa6z.
Import alignment.
Import QbIZ Qae Qad QaSX.
Import QbM5.
Import Q9K QbP Qaw Qhp Qlm QaS QdK Qa2 Qdt.
Import Qa6A.
Import QbM6 QFQ Qe8 Qbi Qax.
Import QfK Qmd Qav Qa0 Qbjq QG.
Import QbRS QboU Qfj Qa31 Qbk QBC Qfs Qba.
Theorem YaZ8 {F}(s u:state 64 F)high p:
mapped s ->Y7 s ->YaG high(globals s) ->reached Ybpj s p u ->Yd6 p=true ->
exists z,reached YaFi z p u /\mapped z /\locals z=locals s /\Y7 z /\YaG high(globals z) /\
forall a,sourceBase<=w2n a ->w2n a+8<=high ->memory z a=memory s a.
Proof.
intros M A Floor Path Mark;rewrite state_setup_shape in Path.
destruct(YbP0(discard "state_init" YH4)YaFi s p u eq_refl(proj1 M)eq_refl Path Mark)as(z & Init & Rest).
exists z;split;[exact Rest|];split;[exact(YP _ _ _ _ Init M)|].
destruct(YbI _ _ _ _ _ Init Logic.I)as(vs & pc & ls & rt & val & mid & Args & Look & Call & _ & ->).
split;[reflexivity|].
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[|discriminate Look]. injection Look as PC _ _;subst pc.
destruct(YhaH(set_locals ls(dec_clock s))mid high val M A Floor Call)as(Az & Fz).
split;[exact Az|];split;[exact Fz|];intros a Lo Hi.
destruct Floor as(hp & Hp & Bound & Cap).
assert(F0:YaG(w2n a+8)(globals s))by(exists hp;split;[exact Hp|lia]).
exact(YhaJ(set_locals ls(dec_clock s))mid a val M A Lo F0 Call).
Qed.
Example setup_tail_spine:
forallb(YaE Yd6 Ydm)(functions guestAst)=true /\
checked_spine Yd6 Ydm YaFi=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yaln {F}(s t:state 64 F):
code s=Yi ->reached YaFi s Yec t ->s=t.
Proof.
intros C R;exact(Yble Yd6 Ydm(proj1 setup_tail_spine)YaFi s s t Yec(proj2 setup_tail_spine)C eq_refl(reached_root _ _)R).
Qed.
End Qbv1.

Module Qdll.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbhD Qcqx QaZK Qcgy QaXG QaTB QaJx QfX Qag Qcf8 Qcp6 Qlx QiE QaX Qat QU QN QT QQ QaP Qa2 QaS Qdf Qbd QaSX QY QaI QBA Quu Qc9 Qae Qad.

Import QaML.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma YkOB {F}(s t:state 64 F)
tab keys nodes order cap count arr st pad out lo hi ret:
mapped s ->Y53 s tab keys nodes order cap 0 ->
YaG(w2n order+(cap+1)*8)(globals s) ->
sourceBase<=w2n keys ->aligned 3 nodes ->aligned 3 order ->
Ya s(strlit "n")count ->Ya s(strlit "t")tab ->Ya s(strlit "slice_arr")arr ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<w2n count ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
w2n arr+16*w2n count<=w2n tab ->2*w2n count+2<=cap ->cap<dimword 64 ->
YFG s arr(w2n count)lo hi ->
evaluate(Yemv,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\YvW t tab arr(w2n count)lo hi.
Proof.
intros M Index Heap Low An Ao N T Arr St Pad Out As Ap SeparatedRanges KeyFit Fits Room Cap Rows Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & [= <-] & SeqRun & ->).
set(b:=set_var(strlit "i")(ValWord(n2w 0))s)in *.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body]in SeqRun;rewrite fix_clock_evaluate in SeqRun.
destruct(evaluate(row_loop,b))as[[r|]u]eqn:Loop in SeqRun.
{ injection SeqRun as Result _;subst r;exact(False_rect _(YfQ row_loop eq_refl _ _ _ Loop)). }
assert(Tb:Ya b(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
pose proof(YkO8 b u tab keys nodes order cap count arr st pad out lo hi
M(conj Index(or_introl eq_refl))Heap Low An Ao(YaS _ _ _)
ltac:(apply Yav;[discriminate|exact N])Tb
ltac:(apply Yav;[discriminate|exact Arr])
St Pad Out As Ap SeparatedRanges KeyFit Fits Room Cap Rows Loop)as Registered.
pose proof(Ybl(strlit "t")row_loop eq_refl b u None Loop Logic.I)as Fixed.
rewrite evaluate_eqn in SeqRun;cbn[evaluate_body eval]in SeqRun;rewrite Fixed,Tb in SeqRun.
destruct(_<=?_)in SeqRun;[|discriminate];injection SeqRun as Value Final;subst ret z.
exact(conj eq_refl Registered).
Qed.

Local Example witness_table_constructor:
FLOOKUP Yi(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem YkOC {F}(s t:state 64 F)tab cap count arr st pad out lo hi ret:
mapped s ->Yo s tab ->sourceBase<=w2n tab<=w2n Yy ->w2n tab mod 8=0 ->
Ya s(strlit "cap")(n2w cap) ->Ya s(strlit "n")count ->Ya s(strlit "slice_arr")arr ->
2*w2n count+2<=cap<=4294967296 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<w2n count ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
w2n arr+16*w2n count<=w2n tab ->YFG s arr(w2n count)lo hi ->
evaluate(YaqK,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\YvW t tab arr(w2n count)lo hi.
Proof.
intros M Hp Range Al Cp N Arr Bounds St Pad Out As Ap SeparatedRanges KeyFit Fits Rows Run.
rewrite YfL2 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(args & body & ls & shape & val & mid & z & Args & Lookup & Call & Fill & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Cp in Args;injection Args as <-.
unfold lookup_code in Lookup;rewrite(proj1 M),witness_table_constructor in Lookup.
destruct(_ && _)%bool;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Call with evaluate(_,?st0)=_=>set(entry:=st0)in * end.
destruct(YeK5 entry mid tab(w2n count)cap val M Hp Range Al eq_refl eq_refl Bounds Call)
as(-> & (keys & nodes & order & Index) & Old).
assert(Cap:N.max 2(w2n(n2w cap:word 64))=cap)
by(rewrite w2n_n2w,N.mod_small,N.max_r;change(dimword 64)with 18446744073709551616 in *;lia).
destruct(YfGB entry mid tab(n2w 32)(n2w cap)(ValWord tab)
(proj1 M)Hp(proj2 Range)eq_refl eq_refl
ltac:(rewrite Cap;change((cap+1)*32<18446744073709551616);lia)Call)
as(ks & ns & os & frontier & Ks & Ns & Os & _ & An & Ao & Front & _ & Space).
rewrite Cap in Space.
assert(Layout:YdP mid tab keys nodes order(n2w 0)32 32 cap).
{ destruct Index as[(_ & _ & L)|(pos & next & _ & B & _)];[exact(proj1 L)|lia]. }
destruct Layout as(_ & Low & _ & _ & _ & _ & _ & [_ K] & [_ N0] & _ & [_ O0]).
rewrite K in Ks;injection Ks as <-;rewrite N0 in Ns;injection Ns as <-;rewrite O0 in Os;injection Os as <-.
destruct(YhxM entry mid tab(ValWord tab)M Hp(proj2 Range)Call)
as(stop & Pstop & _ & Limit).
unfold Yo in Front;rewrite Front in Pstop;injection Pstop as <-.
assert(Heap:YaG(w2n order+(cap+1)*8)(globals mid))by(exists frontier;auto).
set(b:=set_var(strlit "t")(ValWord tab)(set_locals(locals s)mid))in *.
assert(Tb:Ya b(strlit "t")tab)by apply YaS.
assert(G:forall k,call_global_check k(preserves_key k 6)(Yh guestFn_htab_new)=true ->
FLOOKUP(globals b)k=FLOOKUP(globals s)k).
{ intros k Kc;exact(YbD k _(Ybw k 6)_ Kc entry mid _(proj1 M)Call). }
assert(RowsB:YFG b arr(w2n count)lo hi).
{ apply(YaAO s b arr tab(w2n count)lo hi Fits Rows);intros a _ Before;exact(Old a Before). }
destruct(YkOB b z tab keys nodes order cap count arr st pad out lo hi ret
(YP _ _ _ _ Call M)Index Heap ltac:(lia)An Ao
ltac:(apply Yav;[discriminate|exact N])Tb ltac:(apply Yav;[discriminate|exact Arr])
ltac:(rewrite(G(strlit "keccak_st")eq_refl);exact St)
ltac:(rewrite(G(strlit "keccak_pad")eq_refl);exact Pad)
ltac:(rewrite(G(strlit "mpt_hash_scratch")eq_refl);exact Out)
As Ap SeparatedRanges KeyFit Fits(proj1 Bounds)ltac:(change(cap<18446744073709551616);lia)RowsB Fill)
as(Value & Final).
exact(conj Value Final).
Qed.


Theorem YkOD {F}(s t:state 64 F)tab count arr st pad out lo hi ret:
mapped s ->Yo s tab ->sourceBase<=w2n tab<=w2n Yy ->w2n tab mod 8=0 ->
Ya s(strlit "n")(n2w count) ->count<1073741824 ->Ya s(strlit "slice_arr")arr ->
w2n arr+16*count<=w2n tab ->YFG s arr count lo hi ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<count ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
evaluate(Yh guestFn_nodedb_build,s)=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\YvW t tab arr count lo hi.
Proof.
intros M Hp Range Al N Small Arr Fits Rows St Pad Out As Ap SeparatedRanges KeyFit Run.
change(evaluate(Dec(strlit "cap")One(Const(n2w 4))(Seq YUo YaqK),s)=
(Some(panSem.Return ret),t))in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & z & [= <-] & Body & ->).
set(b:=set_var(strlit "cap")(ValWord(n2w 4))s)in *.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate in Body.
destruct(evaluate(YUo,b))as[[r|]mid]eqn:Loop in Body.
{ injection Body as Val _;subst r;exact(False_rect _(YfQ YUo eq_refl _ _ _ Loop)). }
destruct(Yhqq b mid count
ltac:(apply Yav;[discriminate|exact N])(YaS _ _ _)Small Loop)as(cap & Cp & Bounds & Count).
pose proof(Yf6(fun _=>false)(fun _ H=>False_rect _ ltac:(discriminate H))
YUo eq_refl b mid None(proj1 M)Loop)as Data.
pose proof(f_equal fst Data)as Mem;change(memory mid=memory s)in Mem.
pose proof(f_equal snd Data)as Gl;change(globals mid=globals s)in Gl.
assert(Width:w2n(n2w count:word 64)=count)
by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(count<18446744073709551616);lia]).
assert(Descs:YFG mid arr count lo hi)
by(unfold YFG,descriptor in *;rewrite Mem;exact Rows).
assert(ArrB:Ya b(strlit "slice_arr")arr)by(apply Yav;[discriminate|exact Arr]).
assert(ArrM:Ya mid(strlit "slice_arr")arr)
by(unfold Ya;rewrite(Ybl(strlit "slice_arr")YUo eq_refl b mid None Loop Logic.I);exact ArrB).
destruct(YkOC mid z tab cap(n2w count)arr st pad out lo hi ret
(YP _ _ _ _ Loop M)ltac:(unfold Yo;rewrite Gl;exact Hp)Range Al Cp Count
ArrM
ltac:(rewrite Width;exact Bounds)
ltac:(rewrite Gl;exact St)ltac:(rewrite Gl;exact Pad)ltac:(rewrite Gl;exact Out)
As Ap ltac:(rewrite Width;exact SeparatedRanges)KeyFit ltac:(rewrite Width;exact Fits)ltac:(rewrite Width;exact Descs)Body)as(V & Owned).
rewrite Width in Owned;exact(conj V Owned).
Qed.
End Qdll.

Module QcDd.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qa6z Qdll QaZK Qad Qae QQ QJ QN QT QU Qbd QaY QZ Qc2 QY QcJ QaoU QPi QbN Quu.

Import QaML.

Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem Ye1E {F}(s t:state 64 F)
(si arr tab st pad out:word 64)off n lo hi p ls rt ret:
mapped s ->Ya s(strlit "si")si ->
Yj s si off=panSem.Word arr ->Yj s si(off+8)=panSem.Word(n2w n) ->
n<1073741824 ->w2n arr+16*n<=w2n tab ->YFG s arr n lo hi ->
Yo s tab ->sourceBase<=w2n tab<=w2n Yy ->w2n tab mod 8=0 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
(0<n ->w2n st+200<=w2n arr /\w2n pad+136<=w2n arr /\w2n out+32<=w2n arr) ->
w2n out+39<=w2n tab ->
QJ.entry_call s(strlit "nodedb_build")(witness_database_args off)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
ret=ValWord tab /\YvW t tab arr n lo hi.
Proof.
intros M Si Ptr Count Small Fits Rows Hp Range Align St Pad Out As Ap SeparatedRanges KeyFit
(args & Args & Look & _)Run.
cbn[witness_database_args extra.OPT_MMAP]in Args.
destruct(eval s(YkL(strlit "si")off))as[x|]eqn:X in Args;[|discriminate Args].
destruct(Yhm _ _ _ X)as(base & ->).
destruct(eval s(YkL(strlit "si")(off+8)))as[y|]eqn:Y in Args;[|discriminate Args].
destruct(Yhm _ _ _ Y)as(count & ->).
pose proof(Ym5 _ _ _ _(Ybc _ _ _(n2w off)Si)X)as A.
pose proof(Ym5 _ _ _ _(Ybc _ _ _(n2w(off+8))Si)Y)as B.
change(Yj s si off=panSem.Word base)in A.
change(Yj s si(off+8)=panSem.Word count)in B.
rewrite Ptr in A;injection A as <-.
rewrite Count in B;injection B as <-.
injection Args as <-.
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?u)=_=>set(entry:=u)in * end.
exact(YkOD entry t tab n arr st pad out lo hi ret
M Hp Range Align eq_refl Small eq_refl Fits Rows St Pad Out As Ap SeparatedRanges KeyFit Run).
Qed.
End QcDd.

Module QcDe.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaML QbhD QaZK QbM5 Qa6A Qa6z QaoU QaS Qad Qae QQ QJ QN QT QU Qbd QaY QZ Qc2 QY QcJ QbN.

Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem Yeir {F}(s t:state 64 F)
(si tab descriptors codebase st pad out:word 64)n m lo hi p ls rt ret:
mapped s ->Ya s(strlit "si")si ->
Yo s codebase ->sourceBase<=w2n codebase<=w2n Yy ->w2n codebase mod 8=0 ->
Yj s si 64=panSem.Word(n2w m) ->m<1073741824 ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
FLOOKUP(globals s)(strlit "mpt_hash_scratch")=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=w2n tab ->w2n pad+136<=w2n tab ->w2n out+32<=w2n tab ->
(0<n ->w2n st+200<=w2n descriptors /\w2n pad+136<=w2n descriptors /\w2n out+32<=w2n descriptors) ->
w2n descriptors+16*n<=w2n codebase ->
YvW s tab descriptors n lo hi ->
QJ.entry_call s(strlit "nodedb_build")(witness_database_args 56)p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->
YvW t tab descriptors n lo hi.
Proof.
intros M Si Hp Fit Align Count Small St Pad Out As Ap GapSt GapPad GapOut Separated Array Owner Entry Run.
assert(Keep:forall a,w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n out+32<=w2n a ->
w2n a+8<=w2n codebase ->memory t a=memory s a).
{ intros a A B C D.
exact(proj1(proj2(YgWf s t si 56 m codebase st pad out a p ls rt ret
M Si Count Small Hp Fit Align St Pad Out As Ap A B C D Entry Run))). }
pose proof Entry as(args & Args & Look & Fuel).
unfold lookup_code in Look;rewrite(proj1 M),(proj2(proj2 database_declarations))in Look.
destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(YfL7(set_locals ls(dec_clock s))t(w2n codebase)ret M
ltac:(exists codebase;split;[exact Hp|lia])Run)as Floor.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(Ya6Z s t tab descriptors n lo hi codebase Owner Hp Floor Dom Endian).
- intros a Above Below;apply Keep;lia.
- destruct(YaI0 s tab descriptors n lo hi Owner)as(_ & Rows).
destruct(N.eq_dec n 0)as[->|Positive];[intros i Below;lia|].
destruct(Separated ltac:(lia))as(A & B & C).
apply(YaAO s t descriptors codebase n lo hi Array Rows).
intros a Above Below;apply Keep;lia.
Qed.
End QcDe.

Module Qe4.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QJ QaM QaC Qat Qac QU.
Open Scope N_scope.
Local Opaque evaluate.
Lemma YeE {F} root(start s t:state 64 F)key sh f args q ret:
reached root start(DecCall key sh f args q)s ->evaluate(DecCall key sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt v mid last,extra.OPT_MMAP(eval s)args=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),mid) /\
reached root start q(set_var key v(set_locals(locals s)mid)) /\
evaluate(q,set_var key v(set_locals(locals s)mid))=(Some(panSem.Return ret),last) /\Yl t=Yl last /\clock t=clock last.
Proof.
intros At Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & b & ls & rt & v & mid & last & A & L & Get & End & Exit).
destruct(YAU _ _ _ _ _ _ _ _ _ _ At Run)as(vs1 & b1 & ls1 & rt1 & v1 & mid1 & last1 & A1 & L1 & Visit & Get1 & Post & End1).
rewrite A in A1;injection A1 as <-;rewrite L in L1;injection L1 as <- <- <-;rewrite Get in Get1;injection Get1 as <- <-.
exists vs,b,ls,rt,v,mid,last;split;[exact A|split;[exact L|split;[exact Visit|split;[exact Get|split;[exact Post|split;[exact End|rewrite Exit;split;reflexivity]]]]]].
Qed.
End Qe4.

Module Qbx.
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
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp QbT Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import Qaat Qh6 QkA.
Import alignment.
Import Qds QcD Qe2 Qc9 QaI.
Import Qa4.
Import Qhy.
Import Qar QjW QaO Qco.
Definition YlX tab a:=Build_table_instance tab 20 3 a.
Lemma Yc1 {F}(s:state 64 F)hp r b n:Yay s hp r ->YV r b n ->
w2n(Yv r)<=w2n b /\w2n b+n<=w2n hp.
Proof.
intros(Base & Width & Wide & Min & Ak & An & Ao & End & Shape)Seg.
assert(L:exists p,YdP s(Yv r)(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))
(array_order(table_arrays_at r))p(Yas r)(table_stride r)(YcT(table_arrays_at r))).
{ destruct Shape as[(L & _)|(p & q & ((L & _) & _) & _)];eauto. }
destruct L as(p & (Head & NodeEnd & OrdEnd) & Key & KeyEnd & _);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Lemma Yawl {F}(s:state 64 F)hp stop r:Yay s hp r ->w2n hp<=w2n stop ->Yay s stop r.
Proof. intros(Base & Width & Wide & Min & Ak & An & Ao & End & R)Grow;split;[exact Base|split;[exact Width|split;[exact Wide|split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[lia|exact R]]]]]]]]. Qed.
Lemma YcT8 {F}(s:state 64 F)hp tab owns:
YyJ s hp tab 20 24 owns ->sourceBase<=w2n tab ->
exists a,Yay s hp(YlX tab a) /\Yat owns(YlX tab a).
Proof.
intros(ks & ns & ord & h & Layout & Head & Empty & Min & Ak & An & Ao & End & Sep)Base.
exists(Build_table_arrays ks ns ord h);split;[|apply(proj2(YeZ _ _));exact Sep].
split;[exact Base|split;[unfold YkQ;auto|split;[change(8<=24);lia|]]].
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|left;auto]]]]].
Qed.
Lemma Yedn {F}(s:state 64 F)hp bs tab owns:Yxu s hp bs tab owns ->
exists a,Yay s hp(YlX tab a) /\Yat owns(YlX tab a).
Proof.
intros(_ & _ & Low & Gap & _ & _ & Shape).
assert(Base:sourceBase<=w2n tab)by(change(w2n YF)with 2701132496 in Low;unfold sourceBase;lia).
destruct Shape as[E|L];[exact(YcT8 _ _ _ _ E Base)|].
destruct(Yd3C _ _ _ _ _ _ L)as(a & Contents & Sep);exists a;split;[|apply(proj2(YeZ _ _));exact Sep].
split;[exact Base|split;[unfold YkQ;auto|split;[change(8<=24);lia|exact Contents]]].
Qed.
Lemma Yd8V {F}(s:state 64 F)hp tab a owns:
Yay s hp(YlX tab a) ->Yat owns(YlX tab a) ->
YyJ s hp tab 20 24 owns \/YHO s hp tab 20 24(Yvl owns tab 24).
Proof.
intros(_ & _ & _ & Min & Ak & An & Ao & End & Shape)Apart;pose proof(proj1(YeZ _ _)Apart)as Sep.
destruct Shape as[(L & Head & Root)|(p & q & R & Range & Twice)];[left|right].
- exists(array_keys a),(array_nodes a),(array_order a),(array_half a);exact(conj L(conj Head(conj Root(conj Min(conj Ak(conj An(conj Ao(conj End Sep)))))))).
- exists(array_keys a),(array_nodes a),(array_order a),(array_half a),p,q;exact(conj Sep(conj R(conj Range(conj Twice(conj Min(conj Ak(conj An(conj Ao End)))))))).
Qed.
End Qbx.

Module Qdlm.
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
Import Qud Qbs Qlm QtH QkA.
Import QbI QaI.
Import QaO.
Import QaB Qak QdR Qah QyO Qgt.
Import Qsj Qcq QBI QhU.
Import Qbb Qq8 QY.
Import QBV QBW.
Import Qab QB4 Qbu Qci QBC Qe7 QaM QbY Qaw QbP.
Import Qcp8 Qby Qdo.
Import Qcf9 Qef.
Lemma YlDk {F}(s:state 64 F)base hi endp lastlo rows row:
records_in_order s base lastlo endp[row] ->
forall lo,records_in_order s base lo hi(rows++[row]) ->
w2n lo<=w2n endp /\records_in_order s base lo endp(rows++[row]).
Proof.
intros Last;induction rows as[|r rs IH];intros lo All.
- destruct Last as(t & stop & L & Rec & U & Tail).
destruct All as(t' & stop' & L' & Rec' & _).
destruct Rec as((D & Slot) & Size & Empty);destruct Rec' as((_ & Slot') & _).
rewrite Slot in Slot';injection Slot' as <-.
split;[lia|];exists t,stop;split;[exact L'|split;[exact(conj(conj D Slot)(conj Size Empty))|auto]].
- destruct All as(t & stop & Low & Rec & Bound & More).
destruct(IH stop More)as(Fit & Kept);pose proof(proj1(proj2 Rec))as Span.
split;[lia|];exists t,stop;exact(conj Low(conj Rec(conj Fit Kept))).
Qed.
Theorem Ylkb {F}(s t:state 64 F)ret:
mapped s ->Y7 s ->evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists base key,FLOOKUP(globals t)(strlit "bs")=Some(ValWord base) /\FLOOKUP(globals t)sk_key=Some(ValWord key) /\
sourceBase<=w2n base /\w2n base+80<=w2n(Yaa base(n2w 80)) /\
records_in_order t base(Yaa base(n2w 80))key(block_rows++[YaC]).
Proof.
intros M A Run;destruct(Yfan s t ret M A Run)as(base & stop & B & Low & H & Align & Room & Tables).
destruct(Yfao s t ret M A Run)as(owner & lo & key & Bind & K & Bound & Last).
rewrite B in Bind;injection Bind as <-.
destruct(YlDk t base stop key lo block_rows YaC Last _ Tables)as(High & Ready).
exists base,key;split;[exact B|split;[exact K|split;[exact Low|split;[|exact Ready]]]].
assert(Available:w2n(n2w 80:word 64)<=w2n(Yy-base)%w).
{ rewrite word_sub_w2n by(apply WORD_LS;lia);change(80<=w2n Yy-w2n base);lia. }
exact(YaOp base(n2w 80)ltac:(lia)Available).
Qed.
End Qdlm.

Module Qfd.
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
Import Qau QY QU Qat Qak QZ Qdo Qan Qc8.
Import Qcf9 Qaz.
Definition bounded_empty_read {F}(s:state 64 F)(hp bs tab:word 64):=
YyJ s hp tab 20 24 YzC /\w2n tab+88<=w2n(YE bs) /\
YyJ s(YE bs)tab 20 24 YzC.
Lemma bounded_empty_read_frame {F}(s t:state 64 F)hp next bs tab:
bounded_empty_read s hp bs tab ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->
(forall off,off<=80 ->Yj t tab off=Yj s tab off) ->bounded_empty_read t next bs tab.
Proof.
intros(E & Bound & Tight)Grow Dom Cells;split;[exact(YMd _ _ _ _ _ _ _ _ E Grow Dom Cells)|split;[exact Bound|exact(YMd _ _ _ _ _ _ _ _ Tight(N.le_refl _)Dom Cells)]].
Qed.
Import Qcq Qdlm Qb11 Qaz.
Definition YrC {F}(s:state 64 F) (bs:word 64):=
w2n bs+80<=w2n(Yaa bs(n2w 80)) /\w2n bs+80<=w2n(YE bs) /\
records_in_order s bs(Yaa bs(n2w 80)) (YE bs) (block_rows++[YaC]).
Lemma Yant {F}(s t:state 64 F)bs:
YrC s bs ->memaddrs t=memaddrs s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n(YE bs) ->memory t a=memory s a) ->
YrC t bs.
Proof.
intros(Low & Top & Rows)Dom Keep;split;[exact Low|split;[exact Top|]].
apply(YgPp s t _ _ _ _ Dom);[lia| |exact Keep|exact Rows].
intros r InR;assert(B:record_offset r+8<=80).
{ apply in_app_or in InR as[Old|[<-|[]]];[exact(Yif _ _ block_rows_checked _ Old)|reflexivity]. } lia.
Qed.
Theorem YjbK input ctxt s0 k st:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yec st ->
exists bs hp,FLOOKUP(globals st)(strlit "bs")=Some(ValWord bs) /\Yo st hp /\
w2n(YE bs)+64<=w2n hp /\YrC st bs.
Proof.
intros D start Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
destruct(Yks _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre & P & Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yec<>Call(Some(None,None))(strlit "state_init")YH4)by(vm_compute;discriminate);congruence. }
destruct(YbI _ _ _ _ _ Returned Logic.I)as(vs & body & ls & sh & v & last & Args & Look & Run & _ & ->).
assert(C:code pre=Yi)by exact(YN _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkY _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
pose proof(YaOQ input ctxt s0 k D _ E)as Ar;pose proof(path_mapped _ _ _ _ M E)as Mi.
destruct(Ylkb _ _ _ Mi Ar Run)as(bs & key & G & K & Low & Start & Rows).
destruct(YdaE _ _ _ Mi Ar Run)as(bs' & B2 & Addr);rewrite G in B2;injection B2 as <-;rewrite K in Addr;injection Addr as ->.
destruct(Ye1x start _ _ _ M(Yad _ _ _ D)E Run)as(w & Kw & stop & Ptr & Floor & Fits).
change(FLOOKUP(globals last)sk_key=Some(ValWord w))in Kw;rewrite K in Kw;injection Kw as <-.
pose proof Rows as(tab & endp & Below & Rec & End & _);pose proof(proj1(proj2 Rec)).
exists bs,stop;split;[exact G|split;[exact Ptr|split;[lia|split;[exact Start|split;[lia|exact Rows]]]]].
Qed.
End Qfd.

Module Qa9.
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
Import Qev Qaq.
Import Qd4 QlY QfL Qli.
Import Qan QcF.
Import Q34 Q4Y QGp QbT Qfp.
Import Q4r QjW.
Import Q0c Q5b.
Import Qaat Qh6 QkA.
Import alignment.
Import Qds QcD Qe2 Qc9 QaI.
Import Qa4.
Import Qhy.
Import Qar QjW QaO Qco.
Import Qbx QdR Qbb Qfd.
Definition YMH r:=YkQ(record_key_size r) /\8<=record_stride r /\record_stride r=8*(record_stride r/8).
Lemma YbbP r:List.In r(block_rows++[YaC]) ->YMH r.
Proof. cbn[block_rows YaC app List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YMH,YkQ;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Lemma YaNF {F}(s:state 64 F)tab stop row:
sourceBase<=w2n tab ->YMH row ->
YyJ s stop tab(record_key_size row)(record_stride row)YzC ->
exists item,Yv item=tab /\Yas item=record_key_size row /\table_stride item=record_stride row /\Yay s stop item.
Proof.
intros Base(Width & Wide & Eq)(ks & ns & ord & half & Layout & Head & Empty & Min & Ak & An & Ao & End & _).
set(r:=Build_table_instance tab(record_key_size row)(record_stride row/8)(Build_table_arrays ks ns ord half)).
assert(Str:table_stride r=record_stride row)by exact(eq_sym Eq).
exists r;split;[reflexivity|split;[reflexivity|split;[exact Str|]]].
unfold Yay;rewrite Str;split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(conj Min(conj Ak(conj An(conj Ao(conj End(or_introl(conj Layout(conj Head Empty)))))))).
Qed.
Fixpoint ordered_instances {F}(s:state 64 F)(lo hi:word 64)(items:list table_instance):Prop:=
match items with[]=>w2n lo<=w2n hi |r::rs=>exists stop,w2n lo<=w2n(Yv r) /\
w2n(Yv r)+88<=w2n stop /\Yay s stop r /\ordered_instances s stop hi rs end.
Definition YaP {F}(s:state 64 F)bs row item:=
Yaj s bs(record_offset row)(Yv item) /\Yas item=record_key_size row /\table_stride item=record_stride row.
Lemma YaJQ {F}(s:state 64 F)bs hi rows:forall lo,sourceBase<=w2n lo ->
(forall row,List.In row rows ->YMH row) ->records_in_order s bs lo hi rows ->
exists items,List.Forall2(YaP s bs)rows items /\ordered_instances s lo hi items.
Proof.
induction rows as[|r rs IH];intros lo Base Check Records;[exists[];split;[constructor|exact Records]|].
destruct Records as(tab & stop & Low & (Slot & Span & Empty) & Top & More).
destruct(YaNF s tab stop r ltac:(lia) (Check r(or_introl eq_refl))Empty)as(item & Addr & Size & Str & Ready).
destruct(IH stop ltac:(lia)ltac:(intros q Q;apply Check;now right)More)as(items & Reps & Ordered).
exists(item::items);split;[constructor;[unfold YaP;rewrite Addr;auto|exact Reps]|].
exists stop;rewrite Addr;auto.
Qed.
Lemma Ygvb {F}(s:state 64 F)hi items:forall lo,ordered_instances s lo hi items ->w2n lo<=w2n hi.
Proof. induction items as[|r rs IH];intros lo H;[exact H|destruct H as(stop & L & Span & _ & Tail);specialize(IH stop Tail);lia]. Qed.
Lemma Y8k {F}(s:state 64 F)hi items:forall lo r,ordered_instances s lo hi items ->List.In r items ->
exists stop,w2n lo<=w2n(Yv r) /\w2n stop<=w2n hi /\Yay s stop r.
Proof.
induction items as[|p ps IH];intros lo r H Member;[contradiction|];destruct H as(hp & L & Span & Ready & Tail).
destruct Member as[<-|M];[exists hp;exact(conj L(conj(Ygvb _ _ _ _ Tail)Ready))|].
destruct(IH hp r Tail M)as(stop & Low & Top & Layout);exists stop;split;[lia|auto].
Qed.
Lemma YjUc {F}(s:state 64 F)hi items:forall lo,ordered_instances s lo hi items ->forall r q,
List.In r items ->List.In q items ->Yv r<>Yv q ->Yat(YV q)r.
Proof.
induction items as[|p ps IH];intros lo H r q R Q Ne;[contradiction|].
destruct H as(hp & Low & Bound & Ready & Tail);destruct R as[<-|R],Q as[<-|Q];[contradiction| | |exact(IH hp Tail r q R Q Ne)].
- destruct(Y8k _ _ _ _ q Tail Q)as(stop & Bot & Top & I).
intros b n c k X Y;destruct(Yc1 _ _ _ b n I X);destruct(Yc1 _ _ _ c k Ready Y);right;lia.
- destruct(Y8k _ _ _ _ r Tail R)as(stop & Bot & Top & I).
intros b n c k X Y;destruct(Yc1 _ _ _ b n Ready X);destruct(Yc1 _ _ _ c k I Y);left;lia.
Qed.
Theorem YeM7 {F}(s:state 64 F)lo hi hp items(owns:word 64->N->Prop):
ordered_instances s lo hi items ->w2n hi<=w2n hp ->
(forall b n,owns b n ->w2n b+n<=w2n lo \/w2n hi<=w2n b) ->YdC s hp owns items.
Proof.
intros H End Apart;split;[|exact(YjUc _ _ _ _ H)].
intros r InR;destruct(Y8k _ _ _ _ r H InR)as(stop & Low & Top & Ready).
split;[apply(Yawl s stop hp r Ready);lia|intros b n c k Owned Seg;destruct(Yc1 _ _ _ _ _ Ready Seg);destruct(Apart b n Owned);unfold YS;intuition lia].
Qed.
End Qa9.

Module QcX.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaMJ Qef Qgt QaO QbI Qe4 Qbs Qa9 Qar QaI QZ QN QT QU QQ QJ Qac Qah Qae Qad Qbd QaB Qa4 Qaq Qlm QbP QY QyO Qbx.
Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Yfjx:=Build_record_table 32 32 32 32.
Definition YcUC:=YbIA(strlit "ws")Yfjx.
Definition YcdW:=
DecCall(strlit "t")One(strlit "htab_new")(YGh 32 32)
(Seq YcUC YMT).

Example witness_cache_initializer_shape:
YbmR=
Seq(Store(YUA(strlit "ws")(n2w 24))(Var Local(strlit "root")))
YcdW.
Proof. reflexivity. Qed.

Theorem YlO4 {F}(s t:state 64 F)ws tab ret:
mapped s ->Yo s tab ->aligned 3 tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->w2n ws+40<=w2n tab ->
evaluate(YcdW,s)=(Some(panSem.Return ret),t) ->
exists z hp item,
reached YcdW s YMT z /\
(exists last,evaluate(YMT,z)=(Some(panSem.Return ret),last) /\Yl t=Yl last) /\
Yo z hp /\aligned 3 hp /\w2n tab+88<=w2n hp<=w2n Yy /\
FLOOKUP(globals z)(strlit "ws")=Some(ValWord ws) /\Yaj z ws 32 tab /\
Yv item=tab /\Yas item=32 /\Yay z hp item.
Proof.
intros M H A Low Max Ws Before Run.
destruct(YeE _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs & body & ls & rt & rv & mid & last & Args & Lookup & Enter & Get & Post & Tail & End & _).
cbn[YGh extra.OPT_MMAP eval]in Args;injection Args as <-.
assert(Decl:FLOOKUP Yi(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 M),Decl in Lookup.
destruct(_ && _)%bool in Lookup;[injection Lookup as <- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?call_entry)=_=>set(callee:=call_entry)in Get end.
destruct(Y4k callee mid tab 32 32 32 rv M H Low Max A eq_refl eq_refl eq_refl Get)
as(-> & hp & Table).
set(entry:=set_var(strlit "t")(ValWord tab)(set_locals(locals s)mid))in *.
assert(W:Ya entry(strlit "t")tab)by apply YaS.
assert(Keep:forallb(Qah.entry_ok(strlit "ws")YQr)(functions guestAst)=true /\
keeps_key(strlit "ws")YQr(Yh guestFn_htab_new)=true)
by(vm_compute;split;reflexivity).
assert(EntryWs:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ change(FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
rewrite(Yao _ _(proj1 Keep) (Yh guestFn_htab_new,callee) (proj1 M)(proj2 Keep)_ _ Get);exact Ws. }
destruct(YaB YcUC YMT entry last ret eq_refl Tail)
as(z & Store & RunBlock).
change(Yyf entry tab hp 32 32)in Table.
destruct(Yd1n entry z ws(strlit "ws")tab hp 40 Yfjx EntryWs W
ltac:(reflexivity)Before Table Store)as((Slot & Room & Empty) & G & _).
destruct(YaNF z tab hp Yfjx Low ltac:(vm_compute;intuition congruence)Empty)
as(item & Address & Size & _ & Ready).
exists z,hp,item;split.
- eapply reached_child;[exact Post|apply seq_right_run;exact Store].
- split;[exists last;exact(conj RunBlock End)|].
destruct Table as(Ptr & Al & Span & _).
split;[unfold Yo;rewrite G;exact Ptr|split;[exact Al|split;[exact Span|]]].
split;[now rewrite G|exact(conj Slot(conj Address(conj Size Ready)))].
Qed.


Definition YbR {F}(s:state 64 F)hp ws item :=
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) /\
Yaj s ws 32(Yv item) /\
Yas item=32 /\w2n ws+40<=w2n(Yv item) /\
Yay s hp item.

Lemma YhLm {F}(s t:state 64 F)hp ws item ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
YbR s hp ws item ->
evaluate(YMT,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop /\w2n hp<=w2n stop<=w2n Yy /\
YbR t stop ws item.
Proof.
intros M H Limit(Ws & (Domain & Pointer) & Size & Older & Ready)Run.
pose proof(YabM s t YMT _(w2n hp)
ltac:(vm_compute;reflexivity)M(ex_intro _ hp(conj H(conj(N.le_refl _)Limit)))Run
(or_intror(ex_intro _ ret eq_refl)))as Credit.
destruct Credit as(stop & Ptr & Grow & Max).
assert(WordFrame:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Below.
apply(YdhJ(strlit "bs")80 YAa
ltac:(discriminate)ltac:(reflexivity)YdjY s t a ret M
(ex_intro _ hp(conj H(conj Below Limit)))Run). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Byte & _).
assert(Keep:keeps_key(strlit "ws")YQr YMT=true)by(vm_compute;reflexivity).
exists stop;split;[exact Ptr|split;[exact(conj Grow Max)|]].
split;[rewrite(Yao _ _ world_state_unchanged_by_tables(YMT,s)(proj1 M)Keep _ _ Run);exact Ws|].
split.
- split;[now rewrite Dom|unfold Yj in *;rewrite WordFrame;[exact Pointer|]].
assert(Header:YV item(Yv item)88)by(left;auto).
pose proof(proj2(Yc1 s hp item _ _ Ready Header))as Room.
rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split;[exact Size|split;[exact Older|]].
destruct Ready as(Base & Width & Wide & Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Yfr s t hp stop _ _ _(table_lanes item)_
Contents Grow Width eq_refl Dom Byte _).
intros b len a Region Cell;apply WordFrame.
pose proof(YgU s hp _ _ _ _ Contents Base Wide b len Region)as(_ & _ & Fit).
unfold YA in Cell;lia.
Qed.
End QcX.

Module QcU0.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qat Qae Qak QN QT QU Qbd QaY QZ Qc2 QaJ QaF QbN.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition hash_store(off:N)e:prog 64:=Store(increment(strlit "nd")(n2w off))e.

Local Lemma YlvD {F}(s t:state 64 F)base digest ret:
Ya s(strlit "nd")base ->Ya s(strlit "hash")digest ->
w2n base+32<=dimword 64 ->
evaluate(Yan4 guestFn_node_new_hashed,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 0).
Proof.
intros Nd Hash Limit Run.
change(evaluate(Seq(hash_store 0(Const(n2w 0)))(Seq(hash_store 8(Const(n2w 0)))
(Seq(hash_store 16(Const(n2w 0)))(Seq(hash_store 24(loc "hash"))(panLang.Return(loc "nd"))))),s)=
(Some(panSem.Return ret),t))in Run.
destruct(YcM _ _ _ _ _ _ Run)as(u & Put & R1).
destruct(YcM _ _ _ _ _ _ R1)as(v & Put8 & R2).
destruct(YcM _ _ _ _ _ _ R2)as(w & Put16 & R3).
destruct(YcM _ _ _ _ _ _ R3)as(z & Put24 & Exit).
pose proof(Ybc _ _ _(n2w 0)Nd)as Address;rewrite(proj1 WORD_ADD_0)in Address.
destruct(YbE s u _(Const(n2w 0))_(n2w 0)Address eq_refl Put)as(_ & Tag & _).
destruct(Ybi _ _ _ _ Put)as(Lu & _).
destruct(Ybi _ _ _ _ Put8)as(Lv & _).
destruct(Ybi _ _ _ _ Put16)as(Lw & _).
assert(U:Ya u(strlit "nd")base)by(unfold Ya;rewrite Lu;exact Nd).
assert(V:Ya v(strlit "nd")base)by(unfold Ya;rewrite Lv,Lu;exact Nd).
assert(W:Ya w(strlit "nd")base)by(unfold Ya;rewrite Lw,Lv,Lu;exact Nd).
assert(D:eval w(loc "hash")=Some(ValWord digest))by(cbn[loc eval];rewrite Lw,Lv,Lu;exact Hash).
destruct(YbE u v _(Const(n2w 0))_(n2w 0) (Ybc _ _ _(n2w 8)U)eq_refl Put8)as(_ & _ & Keep8).
destruct(YbE v w _(Const(n2w 0))_(n2w 0) (Ybc _ _ _(n2w 16)V)eq_refl Put16)as(_ & _ & Keep16).
destruct(YbE w z _ _ _ _(Ybc _ _ _(n2w 24)W)D Put24)as(_ & _ & Keep24).
rewrite evaluate_eqn in Exit;cbn[evaluate_body]in Exit.
destruct(eval z _)in Exit;[destruct(_<=?_)in Exit|];try discriminate Exit.
injection Exit as _ <-;change(memory z base=panSem.Word(n2w 0)).
rewrite Keep24,Keep16,Keep8;[exact Tag| | |];
intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia.
Qed.

Theorem YkN6 {F}(s t:state 64 F)base digest ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->
w2n base<=w2n Yy ->Ya s(strlit "hash")digest ->
evaluate(Yh guestFn_node_new_hashed,s)=(Some(panSem.Return ret),t) ->
memory t base=panSem.Word(n2w 0).
Proof.
intros C Heap Top Hash Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(args & pc & ls & rt & val & u & final & [= <-] & Look & Call & Tail & ->).
unfold lookup_code in Look;rewrite C,Yet in Look.
destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdK st u(n2w 32)val C
eq_refl Call)as(addr & Hp & Room & High & -> & _ & _)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord addr))in Hp.
rewrite Heap in Hp;injection Hp as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(entry:=st)in * end.
change(memory final base=panSem.Word(n2w 0)).
apply(YlvD entry final base digest ret).
- apply YaS.
- apply Yav;[discriminate|exact Hash].
- specialize(Room Top);change(w2n(n2w 32:word 64))with 32 in Room.
pose proof(w2n_lt Yy);lia.
- exact Tail.
Qed.
End QcU0.

Module QbWw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qaw Qc7 QSS QiZ QJW QaX Qat QU.
Open Scope N_scope.
Import Qav Qag Qcv Q51.
Local Opaque Yi evaluate.

Import QsL Qauh Q75 Q1f QauV Q8D Qfx QZ QawX QaC QaaY.

Import QalL QaD0 Qae Q48.
Import QpH.
Import Parameters.
Import QaUZ QaDd QcU0.
Definition YkLo {F}(s:state 64 F) (v:panSem.v 64):Prop:=forall ptr,
v=panSem.RStruct[ValWord(n2w 0);ValWord ptr;ValWord(n2w 0);ValWord(n2w 0)] ->
ptr<>n2w 0 ->memory s ptr=panSem.Word(n2w 0).

Theorem YkLj {F} (s t:state 64 F)hp fp sp out :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(Yh guestFn__resolve_step,s)=(Some(panSem.Return out),t) ->
YkLo t out.
Proof.
intros M Ptr O E;unfold Yh in E;cbn[guestFn__resolve_step body]in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(it & u & _ & A & ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err & y & _ & B & ->).
match type of B with evaluate(_,?entry)=_=>set(start:=entry)in * end.
destruct(YaMa _ _ _ _ start y out(proj1 M)B)as(args & pc & ls & rt & v & z & _ & L & Run & Rest).
set(input:=set_locals ls(dec_clock start))in *.
assert(Pre:framed s input hp fp sp)by(split;[exact M|split;[exact O|split;[exact Ptr|split;repeat split;reflexivity]]]).
pose proof(YXO _ _ _ _ L s input z hp fp sp v Pre Run)as Post.
destruct(YaRj _ _ _ _ input z v L(proj1 M)Run)as(tag & hash & len & total & ->).
match type of Rest with evaluate(_,?st)=_=>set(parsed:=st)in * end.
assert(It:FLOOKUP(locals parsed) (strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord hash;ValWord len;ValWord total]))
by(unfold parsed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply Y12 in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(Y4j _ _ _ _ _ _ _ Inline)as(w & x & sz & h & [= <-] & _ & _ & [= <-] & -> & ->).
intros ptr H _;discriminate H. }
apply Y12 in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(Y4j _ _ _ _ _ _ _ Empty)as(w & x & sz & h & [= <-] & [= <-] & [= <-] & [= <-] & -> & ->).
intros ptr H Nonzero;injection H as <-;contradiction. }
assert(C:code parsed=Yi)by exact(proj1(proj1 Post)).
pose proof(after_mpt_guard _ _ _ parsed y out C Lookup)as DB.
destruct(Ya8 _ _ _ _ _ _ _ _ DB)as(vs & b & locals0 & sh & val0 & looked & a & _ & DBL & DBR & Cont & ->).
rewrite C in DBL;pose proof(Ya3v _ _ _ _ DBL s(set_locals locals0(dec_clock parsed))looked hp fp sp val0 Post DBR)as PostDB.
match type of Cont with evaluate(_,?st)=_=>set(found:=st)in * end.
assert(IF:FLOOKUP(locals found) (strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord hash;ValWord len;ValWord total])).
{ unfold found;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact It. }
apply Y12 in Cont;[|reflexivity];destruct Cont as[Miss|Hit].
2:{ destruct(Y4j _ _ _ _ _ _ _ Hit)as(w & x & sz & h & [= <-] & _ & _ & H & -> & ->).
cbn[eval]in H;rewrite IF in H;injection H as <-.
intros ptr Eq _;discriminate Eq. }
destruct(Ya8 _ _ _ _ _ _ _ _ Miss)as(argsH & pcH & lsH & rtH & node & alloc & final & Hargs & LH & Alloc & Ret & ->).
cbn[extra.OPT_MMAP eval]in Hargs;rewrite IF in Hargs;injection Hargs as <-.
destruct PostDB as(Map & _ & P & Low & High).
assert(Code:code found=Yi)by exact(proj1 Map);rewrite Code in LH.
pose proof(YdyD hash pcH lsH rtH(dec_clock found)alloc hp fp sp node LH Code P O Alloc)as Fresh.
assert(Tag:memory alloc hp=panSem.Word(n2w 0)).
{ assert(Fn:FLOOKUP Yi(strlit "node_new_hashed")=Some
([(strlit "hash",One)],(Yh guestFn_node_new_hashed,One)))by(vm_compute;reflexivity).
pose proof LH as Look;unfold lookup_code in Look;rewrite Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>exact(YkN6 st alloc hp hash node
Code(proj1 P) (proj1(proj2 O))eq_refl Alloc)end. }
destruct Fresh as(-> & Room & Limit & _ & Outside).
destruct(Y4j _ _ _ _ _ _ _ Ret)as(w & x & sz & h & [= <-] & X & [= <-] & [= <-] & -> & ->).
cbn[eval set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;injection X as <-.
intros ptr Eq _;injection Eq as EqP;subst ptr;exact Tag.
Qed.
End QbWw.

Module QbmW.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaGS QaL Qfh QwB QZ.

Open Scope N_scope.

Local Lemma YlQH kind off:
YRi kind=Some off ->off+16<=Yde kind.
Proof. destruct kind;cbn[YRi Yde];intro E;try discriminate E;injection E as <-;lia. Qed.

Theorem Yaxt(before after:word 64->word_lab 64)
(base:word 64)lo hi kinds live:
YjG(w2n base)live kinds ->
holds(YKm lo hi kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
holds(YKm lo hi kinds live)after.
Proof.
intros(Fit & _)Values Frame n off In At.
pose proof(YlQH(kinds n)off At)as Slot.
pose proof(Fit n In)as Bound.
assert(P:w2n(n+n2w off)%w+8<=w2n base).
{ rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Q:w2n(n+n2w(off+8))%w+8<=w2n base).
{ rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
change(YaEN lo hi off(theWord(after(n+n2w off)%w))
(theWord(after(n+n2w(off+8))%w))).
rewrite(Frame _ P),(Frame _ Q);exact(Values n off In At).
Qed.

Theorem Ykkw(before after:word 64->word_lab 64)
(base:word 64)lo hi kinds live kind:
YjG(w2n base)live kinds ->
holds(YKm lo hi kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
(forall off,YRi kind=Some off ->
YaEN lo hi off(theWord(after(base+n2w off)%w))
(theWord(after(base+n2w(off+8))%w))) ->
holds(YKm lo hi(Yg6 kinds base kind)(fun n=>live n \/n=base))after.
Proof.
intros Layout Values Frame Value.
pose proof(Yaxt before after base lo hi kinds live Layout Values Frame)as Old.
intros n off[In| ->]At.
- assert(Ne:n<>base).
{ intro E;subst n;destruct Layout as(Fit & _);specialize(Fit base In).
destruct(kinds base);cbn[Yde]in Fit;lia. }
unfold Yg6 in At;destruct(decide _)as[E|_];[contradiction|exact(Old n off In At)].
- apply Value;unfold Yg6 in At;destruct(decide _)as[_|Ne];[exact At|contradiction].
Qed.

Lemma Yf1Y(m:word 64->word_lab 64)base lo hi ptr len:
m(base+n2w 48)%w=panSem.Word ptr ->m(base+n2w 56)%w=panSem.Word len ->
lo<=w2n ptr ->w2n ptr+w2n len<=hi ->
forall off,YRi leaf_block=Some off ->
YaEN lo hi off(theWord(m(base+n2w off)%w))(theWord(m(base+n2w(off+8))%w)).
Proof.
intros P Len L U off At;cbn[YRi]in At;injection At as <-.
change(48+8)with 56;rewrite P,Len;right;exact(conj L U).
Qed.

Lemma Yf1X(m:word 64->word_lab 64)base lo hi:
m(base+n2w 168)%w=panSem.Word(n2w 0) ->
forall off,YRi branch_block=Some off ->
YaEN lo hi off(theWord(m(base+n2w off)%w))(theWord(m(base+n2w(off+8))%w)).
Proof.
intros Zero off At;cbn[YRi]in At;injection At as <-.
change(160+8)with 168;rewrite Zero;left;split;reflexivity.
Qed.
End QbmW.

Module QbI7.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Qauh Quu QQ QY QcJ QU Qg1.
Open Scope N_scope.

Definition YbXL table i off:exp 64:=
if off =? 0 then Op Add[Var Local table;Panop Mul[Const(n2w i);Const(n2w 16)]]
else Op Add[Var Local table;Panop Mul[Const(n2w i);Const(n2w 16)];Const(n2w off)].
Definition Yb1N table i:=
[panLang.Load One(YbXL table i 0);panLang.Load One(YbXL table i 8)].

Lemma YiDL {F}(s:state 64 F)table arr i:
Ya s table arr ->
eval s(YbXL table i 0)=Some(ValWord(Yom arr(n2w i))) /\
eval s(YbXL table i 8)=Some(ValWord(Yom arr(n2w i)+n2w 8)%w).
Proof.
intro A;unfold YbXL;cbn[N.eqb eval extra.OPT_MMAP];rewrite !A.
unfold Yom,Ygh.
change(Some(ValWord(arr+(n2w i*n2w 16+n2w 0))%w)=Some(ValWord(arr+n2w i*n2w 16)%w) /\
Some(ValWord(arr+(n2w i*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+n2w i*n2w 16)+n2w 8)%w)).
rewrite !(proj1 WORD_ADD_0),WORD_ADD_ASSOC;split;reflexivity.
Qed.

Theorem Yc6p {F}(s t:state 64 F)table arr i count lo hi
args Yrq ls shape out:
mapped s ->Ya s table arr ->YuW s arr count lo hi ->
i<count ->hi<dimword 64 ->
extra.OPT_MMAP(eval s)(Yb1N table i)=Some args ->
lookup_code(code s)(strlit "rlp_item")args=Some(Yrq,(ls,shape)) ->
evaluate(Yrq,set_locals ls(dec_clock s))=(Some(panSem.Return out),t) ->
exists tag payload size total,
out=panSem.RStruct[ValWord tag;ValWord payload;ValWord size;ValWord total] /\
lo<=w2n payload /\w2n payload+w2n size<=hi.
Proof.
intros Map A Desc Index Ceiling Args Lookup Run.
destruct(Desc i Index)as(src & bytes & (Ptr & Len) & Low & _ & Span).
destruct(YiDL s table arr i A)as(P & L).
unfold Yb1N in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s(panLang.Load One(YbXL table i 0)))as[a|]eqn:R in Args;[|discriminate].
destruct(eval s(panLang.Load One(YbXL table i 8)))as[b|]eqn:S in Args;[injection Args as <-|discriminate].
destruct(Yhm _ _ _ R)as(p & ->);destruct(Yhm _ _ _ S)as(n & ->).
pose proof(Ym5 _ _ _ _ P R)as W;rewrite Ptr in W;injection W as <-.
pose proof(Ym5 _ _ _ _ L S)as W;rewrite Len in W;injection W as <-.
rewrite(proj1 Map)in Lookup.
destruct(YcUV src bytes out hi
(Ycok src bytes Yrq ls shape(dec_clock s)t out Map Lookup Run)Span Ceiling)
as(tag & payload & size & total & Result & Above & _ & _ & _ & Fit).
exists tag,payload,size,total;split;[exact Result|split;lia].
Qed.
End QbI7.

Module QbNh.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb1N Qat Qae QU QT QN.

Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YdhO {F}(s t:state 64 F)hp nib nlen ptr len ret:
code s=Yi ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")nlen ->
Ya s(strlit "vptr")ptr ->Ya s(strlit "vlen")len ->
evaluate(Yh guestFn_node_new_leaf,s)=(Some(panSem.Return ret),t) ->
memory t hp=panSem.Word(n2w 1) /\
memory t(hp+n2w 48)%w=panSem.Word ptr /\memory t(hp+n2w 56)%w=panSem.Word len.
Proof.
intros C Hp Nibble Nibbles P L Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(args & body & ls & rt & val & allocated & last & Args & Look & Alloc & Tail & ->).
change(Some[ValWord(n2w 64:word 64)]=Some args)in Args;injection Args as <-.
unfold lookup_code in Look;rewrite C,Yet in Look.
destruct(_&&_)%bool in Look;[injection Look as <- <- <-|discriminate].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(allocate_entry:=st)in Alloc end.
destruct(YdK allocate_entry allocated(n2w 64)val C eq_refl Alloc)
as(base & Base & _ & _ & -> & _ & _).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Hp in Base;injection Base as <-.
set(fields:=set_var(strlit "nd")(ValWord hp)(set_locals(locals s)allocated))in Tail.
assert(D:Ya fields(strlit "nd")hp)
by(unfold fields,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Keep:forall k,k<>strlit "nd" ->FLOOKUP(locals fields)k=FLOOKUP(locals s)k).
{ intros k Other;unfold fields;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _);congruence. }
exact(YdDp fields last hp nib nlen ptr len ret D
ltac:(unfold Ya;rewrite Keep by discriminate;exact Nibble)
ltac:(unfold Ya;rewrite Keep by discriminate;exact Nibbles)
ltac:(unfold Ya;rewrite Keep by discriminate;exact P)
ltac:(unfold Ya;rewrite Keep by discriminate;exact L)Tail).
Qed.
End QbNh.

Module QbWx.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbho QbI7 Quu QsL Qaw QpH Qat QbNh QU Qae Qak QaF QaJ QQ Qa7 QJ6 QT QN QWw.

Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ycfi:prog 64:=match YaO3 with DecCall _ _ _ _ b=>b|_=>Skip end.
Local Example leaf_item_binding:
YaO3=DecCall(strlit "vi")(Comb[One;One;One;One])(strlit "rlp_item")
(Yb1N(strlit "arr")1)Ycfi.
Proof. reflexivity. Qed.
Local Transparent Yi.
Local Example leaf_constructor_lookup:
FLOOKUP Yi(strlit "node_new_leaf")=
Some([(strlit "nib",One);(strlit "nlen",One);(strlit "vptr",One);(strlit "vlen",One)],
(Yh guestFn_node_new_leaf,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.

Theorem Yim8 {F}(s t:state 64 F)hp fp sp arr path path_len flag p n lo hi out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "arr")arr ->YuW s arr 2 lo hi ->hi<dimword 64 ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord path_len;ValWord flag]) ->
Ya s(strlit "p")p ->Ya s(strlit "n")n ->
evaluate(YaO3,s)=(Some(panSem.Return out),t) ->
exists ptr len,out=panSem.RStruct[ValWord(n2w 0);ValWord hp] /\
memory t(hp+n2w 48)%w=panSem.Word ptr /\memory t(hp+n2w 56)%w=panSem.Word len /\
lo<=w2n ptr /\w2n ptr+w2n len<=hi /\memory t hp=panSem.Word(n2w 1).
Proof.
intros Map Arena Ord Arr Rows Limit Path P N Run.
pose proof(YbFj s t hp fp sp path path_len flag p n out Map Arena Ord Path P N Run)
as(Returned & _ & _).
rewrite leaf_item_binding in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(args & body & ls & rt & val & parsed & last & Args & Look & Parse & Tail & ->).
destruct(Yc6p s parsed(strlit "arr")arr 1 2 lo hi
args body ls rt val Map Arr Rows ltac:(lia)Limit Args Look Parse)
as(tag & ptr & len & total & -> & Lo & Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:QsL.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(YXO _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)
as(Mapped & Ordered & Pointers & _ & _).
unfold Ycfi in Tail.
set(before:=set_var(strlit "vi")(panSem.RStruct[ValWord tag;ValWord ptr;ValWord len;ValWord total])
(set_locals(locals s)parsed))in Tail.
pose proof(proj1 Mapped)as C.
apply after_mpt_guard in Tail;[|exact C].
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)
as(values & leaf & le & sh & result & made & last' & Values & Lookup & Construct & Finish & ->).
unfold before in Values;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Values.
rewrite !FLOOKUP_UPDATE,Path in Values;injection Values as <-.
change(code before)with(code parsed)in Lookup;unfold lookup_code in Lookup;rewrite C,leaf_constructor_lookup in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
lazymatch type of Construct with evaluate(_,?st)=_=>set(make:=st)in Construct end.
set(fields:=FEMPTY |+ (strlit "nib",ValWord path) |+ (strlit "nlen",ValWord path_len)
|+ (strlit "vptr",ValWord ptr) |+ (strlit "vlen",ValWord len)).
assert(Env:locals make=fields)by reflexivity.
assert(Locals:Ya make(strlit "nib")path /\Ya make(strlit "nlen")path_len /\
Ya make(strlit "vptr")ptr /\Ya make(strlit "vlen")len).
{ unfold Ya;rewrite Env;unfold fields;rewrite !FLOOKUP_UPDATE;repeat split;reflexivity. }
destruct Locals as(A & B & X & Y).
pose proof(YdhO make made hp path path_len ptr len result C(proj1 Pointers)A B X Y Construct)
as(_ & Ptr & Len).
pose proof(YcV1 make made hp path path_len ptr len result C
(proj1 Pointers)A B X Y Construct)as Tag.
assert(Sc:YBo(map strlit["nib";"nlen";"vptr";"vlen"])make).
{ intros k[<-|[<-|[<-|[<-|[]]]]];eexists;eassumption. }
destruct(Yado make made hp result C(proj1 Pointers) (proj1(proj2 Ordered))Sc Construct)
as(-> & _ & _ & _).
lazymatch type of Finish with evaluate(_,?st)=_=>set(leaf_entry:=st)in Finish end.
assert(Leaf:Ya leaf_entry(strlit "lf")hp)
by(unfold leaf_entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Older:Ya leaf_entry(strlit "p")p /\Ya leaf_entry(strlit "n")n)
by(unfold leaf_entry,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct Older as(Pval & Nval).
destruct(YcM _ _ _ _ _ _ Finish)as(u & First & Next).
destruct(YcM _ _ _ _ _ _ Next)as(v & Second & Return).
destruct(Ybi _ _ _ _ First)as(Lu & _).
assert(Lf:Ya u(strlit "lf")hp)by(unfold Ya;now rewrite Lu).
assert(Nf:Ya u(strlit "n")n)by(unfold Ya;now rewrite Lu).
destruct(YbE leaf_entry u _(Var Local(strlit "p"))_ _(Ybc leaf_entry _ _(n2w 8)Leaf)Pval First)as(_ & _ & Keep1).
destruct(YbE u v _(Var Local(strlit "n"))_ _(Ybc u _ _(n2w 16)Lf)Nf Second)as(_ & _ & Keep2).
pose proof(f_equal(@memory _ _) (YaDL _ _ _ _ Return):memory last'=memory v)as Mem.
assert(Keep:forall off,off=48 \/off=56 ->memory v(hp+n2w off)%w=memory made(hp+n2w off)%w).
{ intros off[->| ->];rewrite Keep2,Keep1;try reflexivity;
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate. }
exists ptr,len;split;[exact Returned|split;[|split;[|split;[exact Lo|split;[exact Hi|]]]]].
- change(memory last'(hp+n2w 48)%w=panSem.Word ptr);rewrite Mem,Keep;[exact Ptr|auto].
- change(memory last'(hp+n2w 56)%w=panSem.Word len);rewrite Mem,Keep;[exact Len|auto].
- change(memory last' hp=panSem.Word(n2w 1));rewrite Mem,Keep2,Keep1;[exact Tag| |].
all:intro E;rewrite <-(proj1 WORD_ADD_0 hp)in E at 1;apply WORD_EQ_ADD_LCANCEL in E;discriminate E.
Qed.
End QbWx.

Module Qdln.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaOr QaUW Qf2 QsL Qav Qbs9 QSS QbmD QaP QU QaC QbN Qag QaX QN QT QQ Quu QaY Qaw Qcw QdQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation count_key:=(strlit "count").
Local Abbreviation off_key:=(strlit "off").
Local Abbreviation ptr_key:=(strlit "p").
Local Abbreviation len_key:=(strlit "len").
Local Abbreviation total_key:=(strlit "total").

Definition YdmD:=While QaOr.count_guard QaOr.count_body.

Local Lemma Yibf {F}:@YavP F QaOr.count_body.
Proof.
unfold QaOr.count_body,Yh;cbn[guestFn_rlp_list_count body].
rlp_frame_effect(@Ygdr F).
Qed.

Local Lemma YibO {F}(s t:state 64 F)count:
Ya s count_key count ->evaluate(Ybc9,s)=(None,t) ->
Ya t count_key(count+n2w 1)%w.
Proof.
intros Count Run.
destruct(Ya3 _ _ _ _ Run)as(u & Advance & Inc).
assert(C:Ya u count_key count).
{ unfold Ya in *;rewrite(Ybl count_key(Assign Local off_key(Op Add[Var Local off_key;Var Local total_key]))eq_refl _ _ _ Advance Logic.I);exact Count. }
destruct(YcU _ _ _ _ Inc)as(v & Value & ->).
change(eval u(increment count_key(n2w 1))=Some v)in Value.
rewrite(Ybc _ _ _ _ C)in Value;injection Value as <-.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.

Lemma YhZw {F}(original s t:state 64 F)hp fp sp p rem off count:
QsL.framed original s hp fp sp ->
Ya s ptr_key p ->Ya s len_key rem ->Ya s off_key off ->
Ya s count_key count ->
w2n off<w2n rem ->w2n p+w2n rem<=w2n hp ->
evaluate(QaOr.count_body,s)=(None,t) ->
exists enc len,
YaIL original(p+off)%w enc len /\
w2n off+Ybft enc<=w2n rem /\
0<w2n len /\w2n off+w2n len<=w2n rem /\
Ya t off_key(off+len)%w /\Ya t count_key(count+n2w 1)%w.
Proof.
intros Frame P Rem Off Count Less Bound Run.
pose proof(proj1 Frame)as M.
change(evaluate(DecCall total_key One(strlit "rlp_item_total")
[Op Add[Var Local ptr_key;Var Local off_key];Op Sub[Var Local len_key;Var Local off_key]]
Ybc9,s)=(None,t))in Run.
destruct(Yhj _ _ _ _ _ _ _ Run)as(vs & pc & ls & rt & val & z & u & Args & Lookup & Read & Tail & ->).
assert(Sub:eval s(Op Sub[Var Local len_key;Var Local off_key])=Some(ValWord(rem-off)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Rem,Off;reflexivity. }
cbn[extra.OPT_MMAP]in Args;rewrite(Ybip _ _ _ _ _ P Off),Sub in Args;injection Args as <-.
rewrite(proj1 M)in Lookup.
destruct(Ygti(dec_clock s)z(p+off)%w(rem-off)%w pc ls rt val M Lookup Read)
as(enc & len & Seen & Head & Val).
destruct(YiA5(dec_clock s)z(dec_clock s) (p+off)%w(rem-off)%w enc len pc ls rt val
M(proj1 M)Seen Seen Lookup Read)as(_ & _ & Positive & Fit).
assert(Left:w2n(rem-off)%w=w2n rem-w2n off)by(rewrite word_sub_w2n;[reflexivity|apply WORD_LS;lia]).
rewrite Left in Head,Fit.
assert(Addr:w2n(p+off)%w=w2n p+w2n off)
by(unfold word_add;rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt hp);lia).
pose proof Frame as(_ & (_ & Up & Floor & _) & _ & (Dom & Byte & Mem) & _).
assert(Back:YabU(dec_clock s)original(w2n hp)).
{ split;[exact(eq_sym Dom)|split;[exact(eq_sym Byte)|intros a Low;exact(eq_sym(Mem a ltac:(lia)))]]. }
assert(Seen':YaIL original(p+off)%w enc len).
{ apply(YfTA _ _ _ _ _ _ Back(w2n_lt hp));[rewrite Addr;lia|exact Seen]. }
set(mid:=set_var total_key val(set_locals(locals s)z))in Tail.
assert(O:Ya mid off_key off)by(unfold mid,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(T:Ya mid total_key len)by(unfold mid,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Val;reflexivity).
assert(C:Ya mid count_key count)by(unfold mid,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Count).
exists enc,len;split;[exact Seen'|split;[lia|split;[exact Positive|split;[lia|split]]]].
- exact(YcI s u total_key off_key _ ltac:(discriminate)
(YfH3 mid u _ _ _ O T Tail(or_introl eq_refl))).
- exact(YcI s u total_key count_key _ ltac:(discriminate)(YibO mid u count C Tail)).
Qed.

Theorem YhZx {F}(original s t:state 64 F)hp fp sp p rem off i:
QsL.framed original s hp fp sp ->
Ya s ptr_key p ->Ya s len_key rem ->Ya s off_key(n2w off) ->
Ya s count_key(n2w i) ->i<=off<=w2n rem ->w2n p+w2n rem<=w2n hp ->
evaluate(YdmD,s)=(None,t) ->
exists n,item_layout original p(w2n rem)off n /\
Ya t count_key(n2w(i+N.of_nat n)) /\i+N.of_nat n<=w2n rem.
Proof.
revert s t off i;intro s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s -> t off i Frame P Rem Off Count Rank Bound Run.
assert(NOff:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;pose proof(w2n_lt rem);lia).
assert(G:eval s QaOr.count_guard=Some(ValWord(if off<?w2n rem then n2w 1 else n2w 0))).
{ unfold QaOr.count_guard;cbn[eval];rewrite Off,Rem;cbn[ValWord word_cmp];rewrite word_lo_w2n,NOff;reflexivity. }
unfold YdmD in Run at 1;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run.
destruct(N.ltb_spec off(w2n rem))as[Lt|Ge].
- cbn[negb]in Run;destruct(clock s=?0)eqn:Tick;[discriminate|];apply N.eqb_neq in Tick.
rewrite fix_clock_evaluate in Run.
destruct(evaluate(QaOr.count_body,dec_clock s))as[[r|]u]eqn:Step.
{ pose proof(Yaod QaOr.count_body eq_refl _ _ _ Step)as Exit;destruct r;contradiction || discriminate. }
destruct(YhZw original(dec_clock s)u hp fp sp p rem(n2w off)(n2w i)
Frame P Rem Off Count ltac:(lia)Bound Step)as(enc & len & Seen & Head & Positive & Within & Ou & Cu).
pose proof(evaluate_clock _ _ _ _ Step)as Earlier;cbn[clock set_clock dec_clock]in Earlier.
pose proof(Yibf original(dec_clock s)u hp fp sp None Frame Step Logic.I)as Next.
assert(Pu:Ya u ptr_key p)by(unfold Ya;rewrite(Ybl ptr_key QaOr.count_body eq_refl _ _ _ Step Logic.I);exact P).
assert(Ru:Ya u len_key rem)by(unfold Ya;rewrite(Ybl len_key QaOr.count_body eq_refl _ _ _ Step Logic.I);exact Rem).
rewrite NOff in Head,Within;rewrite <- (n2w_w2n len),word_add_n2w in Ou.
rewrite word_add_n2w in Cu.
destruct(IH(clock u)ltac:(lia)u eq_refl t(off+w2n len)(i+1)
Next Pu Ru Ou Cu ltac:(lia)Bound Run)as(n & Layout & Final & Cap).
exists(Datatypes.S n);split.
+ exact(layout_item original p(w2n rem)off len enc n Seen Head Positive Within Layout).
+ rewrite Nat2N.inj_succ;replace(i+N.succ(N.of_nat n))with(i+1+N.of_nat n)by lia;exact(conj Final Cap).
- cbn[ValWord]in Run;rewrite(proj2(bool_decide_spec _)eq_refl)in Run;injection Run as <-.
assert(Eq:off=w2n rem)by lia;subst off.
exists O;split;[apply layout_end|rewrite N.add_0_r;split;[exact Count|lia]].
Qed.

Local Transparent Yi.
Local Example list_count_entry:
FLOOKUP Yi(strlit "rlp_list_count")=
Some([(ptr_key,One);(len_key,One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.

Theorem YkOf {F}(s t:state 64 F)hp fp sp p rem pc ls sh out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
w2n p+w2n rem<=w2n hp ->
lookup_code Yi(strlit "rlp_list_count")[ValWord p;ValWord rem]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return out),t) ->
exists n,out=ValWord(n2w(N.of_nat n)) /\item_layout s p(w2n rem)0 n /\N.of_nat n<dimword 64.
Proof.
intros Map Arena Ord Bound Lookup Run.
unfold lookup_code in Lookup;rewrite list_count_entry in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as <- <- <-|discriminate].
unfold Yh in Run;cbn[guestFn_rlp_list_count body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v & u & [= <-] & C & _).
destruct(returned_decl _ _ _ _ _ _ _ C)as(w & z & [= <-] & D & _).
lazymatch type of D with evaluate(_,?x)=_=>set(entry:=x)in * end.
change(evaluate(Seq YdmD(panLang.Return(Var Local count_key)),entry)=(Some(panSem.Return out),z))in D.
destruct(Ydl _ _ _ _ _(fun a b w E=>no_return_sound(YdmD,a)eq_refl _ _ E w eq_refl)D)as(last & Loop & Return).
assert(Frame:QsL.framed s entry hp fp sp)by(split;[exact Map|split;[exact Ord|split;[exact Arena|split;[exact(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))|exact(fun a H=>eq_refl)]]]]).
assert(P:Ya entry ptr_key p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(L:Ya entry len_key rem)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(O:Ya entry off_key(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N:Ya entry count_key(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YhZx s entry last hp fp sp p rem 0 0 Frame P L O N ltac:(lia)Bound Loop)
as(n & Layout & Number & Cap).
rewrite N.add_0_l in Number.
pose proof(Yuw _ _ _ _ Return)as V;change(Ya last count_key(n2w(N.of_nat n)))in Number.
change(FLOOKUP(locals last)count_key=Some out)in V;unfold Ya in Number;rewrite Number in V;injection V as <-.
exists n;split;[reflexivity|split;[exact Layout|]].
pose proof(w2n_lt rem);lia.
Qed.
End Qdln.

Module QboV.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdln QhD Q9L Qf2 Quu Q0L QsL Qav QJW QSS Qaw Qae QQ QU Qat QaX QaP QN QT QdQ QJ6.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation count_key:=(strlit "count").
Local Abbreviation ptr_key:=(strlit "p").
Local Abbreviation len_key:=(strlit "len").
Local Abbreviation array_key:=(strlit "arr").

Theorem Yczp {F}(s t:state 64 F)hp fp sp p rem out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s ptr_key p ->Ya s len_key rem ->w2n p+w2n rem<=w2n hp ->
evaluate(Yh guestFn_rlp_list_to_slices,s)=(Some(panSem.Return out),t) ->
exists count,out=panSem.RStruct[ValWord hp;ValWord count] /\
YuW t hp(w2n count) (w2n p) (w2n p+w2n rem).
Proof.
intros Map Arena Ord P Len Bound Run.
destruct(YazW s t hp fp sp out Map Arena Ord Run)as(count & Result & CountBound & _).
assert(Fits:w2n count*16<dimword 64).
{ change(w2n count<=1944059872)in CountBound;change(dimword 64)with 18446744073709551616;lia. }
unfold Yh in Run;cbn[guestFn_rlp_list_to_slices body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs & pc & ls & sh & number & counted & u & Args & Look & Check & Allocate & ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local ptr_key)=Some(ValWord p))in P;
change(eval s(Var Local len_key)=Some(ValWord rem))in Len.
rewrite P,Len in Args;injection Args as <-.
rewrite(proj1 Map)in Look.
destruct(YkOf(dec_clock s)counted hp fp sp p rem pc ls sh number
Map Arena Ord Bound Look Check)as(n & -> & Layout & Small).
set(size:=n2w(N.of_nat n):word 64)in *.
set(e:=set_locals ls(dec_clock s))in Check.
assert(Pre:QsL.framed s e hp fp sp)
by(exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl)))))).
destruct(YeFR _ _ _ _ Look s e counted hp fp sp(ValWord size)Pre Check)
as(Mapped & _ & Pointer & Below & _).
set(start:=set_var count_key(ValWord size)(set_locals(locals s)counted))in Allocate.
destruct(Ya8 _ _ _ _ _ _ _ _ Allocate)as(ws & b & l & rt & val & allocated & y & Bytes & Lookup & Alloc & Init & ->).
cbn[extra.OPT_MMAP eval start set_var set_locals locals]in Bytes;rewrite FLOOKUP_UPDATE in Bytes.
change(Some[ValWord(size*n2w 16)%w]=Some ws)in Bytes;injection Bytes as <-.
assert(C:code start=Yi)by exact(proj1 Mapped);rewrite C in Lookup.
destruct(YAB _ _ _ _(dec_clock start)allocated hp fp sp val C Pointer Ord Lookup Alloc)
as(-> & Room & _ & _ & Memory).
set(array:=set_var array_key(ValWord hp)(set_locals(locals start)allocated))in Init.
destruct(returned_decl _ _ _ _ _ _ _ Init)as(i & z & [= <-] & Init2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ Init2)as(off & finish & [= <-] & End & ->).
lazymatch type of End with evaluate(_,?x)=_=>set(entry:=x)in * end.
change(evaluate(Seq YaEg(panLang.Return(panLang.RStruct[Var Local array_key;Var Local count_key])),entry)=
(Some(panSem.Return out),finish))in End.
destruct(Ydl _ _ _ _ _(Yd42 _ Yaph eq_refl)End)as(last & Loop & Return).
assert(A:Ya entry array_key hp)by(unfold entry,array,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(I0:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(O0:Ya entry(strlit "off")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(N:Ya entry count_key size)by(unfold entry,array,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(P0:Ya entry ptr_key p)by(unfold entry,array,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
pose proof(Ybl array_key YaEg eq_refl _ _ _ Loop Logic.I)as LastA.
pose proof(Ybl count_key YaEg eq_refl _ _ _ Loop Logic.I)as LastN.
pose proof(Yuw _ _ _ _ Return)as Evaluated;pose proof Evaluated as V.
cbn[eval extra.OPT_MMAP]in V;rewrite LastA,LastN,A,N in V;cbn[OPTION_BIND]in V.
rewrite Result in V;injection V as Eq;subst count.
assert(Size:w2n size=N.of_nat n)by(unfold size;rewrite w2n_n2w,N.mod_small;auto).
assert(Mem:YabU(dec_clock s)entry(w2n p+w2n rem)).
{ destruct(evaluate_invariants _ _ _ _ Alloc)as(Dom & _ & Byte & _).
destruct Below as(D & B & Low).
pose proof Ord as(_ & Up & Floor & _).
split;[exact(eq_trans Dom D)|split;[exact(eq_trans Byte B)|]].
intros a Older;change(memory allocated a=memory s a);rewrite Memory;apply Low;lia. }
assert(Code:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
assert(Span:w2n hp+N.of_nat n*16<=dimword 64).
{ replace(size*n2w 16)%w with(n2w(w2n size*16):word 64)in Room
by(rewrite <-word_mul_n2w,n2w_w2n;reflexivity).
rewrite w2n_n2w,N.mod_small in Room by exact Fits.
pose proof(w2n_lt(Yaa hp(n2w(w2n size*16))));lia. }
pose proof(Yir0(dec_clock s)p(w2n rem)0 n Layout
entry hp 0(N.of_nat n) (w2n p) (w2n p+w2n rem)
Code Mem ltac:(intros j Bad;lia) (N.le_refl _) (N.le_refl _)
ltac:(pose proof(w2n_lt hp);lia)Bound Span ltac:(lia)A P0 I0 O0 N _ _ Loop)as Done.
destruct Done as(Own & _).
exists size;split;[exact Result|rewrite Size].
pose proof(YaDL _ _ _ _ Return)as Same.
pose proof(f_equal(@memory _ _)Same:memory finish=memory last)as LastMemory.
intros j Index;destruct(Own j Index)as(src & bytes & Cells & Range).
exists src,bytes;split;[|exact Range].
unfold descriptor in *;change(memory finish(Yom hp(n2w j))=panSem.Word src /\
memory finish(Yom hp(n2w j)+n2w 8)%w=panSem.Word bytes).
now rewrite LastMemory.
Qed.
End QboV.

Module QbRT.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaEQ QboV Q9L Quu QhD Qaw Qae QQ Qat QU QT QN QaX.

Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YlPX:prog 64:=
match list_site with DecCall _ _ _ _(Dec _ _ _ b)=>b|_=>Skip end.
Definition Yd5L:prog 64:=
DecCall(strlit "sl")(Comb[One;One])(strlit "rlp_list_to_slices")
[RField 1(Var Local(strlit "it"));RField 2(Var Local(strlit "it"))]
(Dec(strlit "arr")One(RField 0(Var Local(strlit "sl")))YlPX).
Local Example witness_list_binding_shape:list_site=Yd5L.
Proof. reflexivity. Qed.

Local Transparent Yi.
Local Example list_slices_lookup:
FLOOKUP Yi(strlit "rlp_list_to_slices")=
Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Local Lemma list_slice_call_args(data rem:word 64):
lookup_code Yi(strlit "rlp_list_to_slices")[ValWord data;ValWord rem]=
Some(Yh guestFn_rlp_list_to_slices,
(FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord rem),Comb[One;One])).
Proof.
unfold lookup_code;rewrite list_slices_lookup.
match goal with |- (if ?test then _ else _)=_ =>
assert(Check:test=true)
by(apply Bool.andb_true_iff;split;[vm_compute;reflexivity|apply bool_decide_spec;repeat constructor]);
rewrite Check;reflexivity end.
Qed.

Theorem YgWo {F}(s t:state 64 F)hp fp sp tag data len total lo hi out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
FLOOKUP(locals s)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord total]) ->
lo<=w2n data ->w2n data+w2n len<=hi ->hi<=w2n hp ->
evaluate(list_site,s)=(Some(panSem.Return out),t) ->
exists(count:word 64)(entry final:state 64 F),
mapped entry /\Yc9V s entry hp fp sp(w2n count) /\
Ya entry(strlit "arr")hp /\YuW entry hp(w2n count)lo hi /\
(forall k,k<>strlit "sl" ->k<>strlit "arr" ->FLOOKUP(locals entry)k=FLOOKUP(locals s)k) /\
globals t=globals final /\memory t=memory final /\
((count=n2w 2 /\evaluate(fst alternatives,entry)=(Some(panSem.Return out),final)) \/
(count=n2w 17 /\evaluate(snd alternatives,entry)=(Some(panSem.Return out),final))).
Proof.
intros Map Arena Ord Item Low Fit Cap Run.
rewrite witness_list_binding_shape in Run;unfold Yd5L in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(args & body & ls & sh & val & sliced & last & Args & Lookup & Slice & Tail & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Item in Args;change(Some[ValWord data;ValWord len]=Some args)in Args.
injection Args as <-.
rewrite(proj1 Map),list_slice_call_args in Lookup;injection Lookup as <- <- <-.
lazymatch type of Slice with evaluate(_,?u)=_=>set(slicer:=u)in Slice end.
set(Fields:=FEMPTY |+ (strlit "p",ValWord data) |+ (strlit "len",ValWord len)).
assert(Env:locals slicer=Fields)by reflexivity.
assert(P:Ya slicer(strlit "p")data)by(unfold Ya;rewrite Env;unfold Fields;rewrite !FLOOKUP_UPDATE;reflexivity).
assert(N:Ya slicer(strlit "len")len)by(unfold Ya;rewrite Env;unfold Fields;rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yczp slicer sliced hp fp sp data len val Map Arena Ord P N ltac:(lia)Slice)
as(count & -> & Rows).
destruct(YazW slicer sliced hp fp sp _ Map Arena Ord Slice)
as(c2 & Eq & _ & Frame);injection Eq as <-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(arr & final & Read & Dispatch & ->).
cbn[eval set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;injection Read as <-.
lazymatch type of Dispatch with evaluate(_,?u)=_=>set(entry:=u)in * end.
assert(Sl:FLOOKUP(locals entry)(strlit "sl")=Some(panSem.RStruct[ValWord hp;ValWord count]))
by(unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Me:mapped entry)by exact(YP _ _ _ _ Slice Map).
pose proof(YfMy entry final hp count out(proj1 Me)Sl Dispatch)as Choice.
assert(A:Ya entry(strlit "arr")hp)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists count,entry,final;split;[exact Me|split;[exact Frame|split;[exact A|split;[|split;
[|exact(conj eq_refl(conj eq_refl Choice))]]]]].
- intros j J;destruct(Rows j J)as(p & n & Cell & Min & Nz & Max).
exists p,n;split;[exact Cell|split;[lia|split;[exact Nz|lia]]].
- intros k Diff1 Diff2;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide(strlit "arr"=k)),(decide(strlit "sl"=k));congruence.
Qed.

Import QaK0 QaCw QpH QsL.

Theorem YfMK {F}(s t:state 64 F)hp fp sp ptr rem lo hi out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "p")ptr ->Ya s(strlit "n")rem ->
lo<=w2n ptr ->w2n ptr+w2n rem<=hi ->hi<=w2n hp ->
evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
(out=YcZi /\YaL t hp fp sp) \/
exists(count:word 64)(entry final:state 64 F),
let next:=Yaa hp(n2w(w2n count*16))in
mapped entry /\YaL entry next fp sp /\YbK next fp sp /\
w2n hp+w2n count*16<=w2n next /\
Ya entry(strlit "arr")hp /\YuW entry hp(w2n count)lo hi /\
Ya entry(strlit "p")ptr /\Ya entry(strlit "n")rem /\
memory t=memory final /\globals t=globals final /\
((count=n2w 2 /\evaluate(fst alternatives,entry)=(Some(panSem.Return out),final)) \/
(count=n2w 17 /\evaluate(snd alternatives,entry)=(Some(panSem.Return out),final))).
Proof.
intros Map Arena Ord P N Low Fit Cap Run.
unfold Yh in Run;cbn[guestFn__decode_step body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it & last & _ & It & ->).
destruct(returned_decl _ _ _ _ _ _ _ It)as(err & finish & _ & Err & ->).
lazymatch type of Err with evaluate(_,?u)=_=>set(start:=u)in * end.
destruct(YaMa _ _ _ _ start finish _(proj1 Map)Err)
as(args & body & ls & rt & value & parsed & Args & Look & Parse & Tail).
change(extra.OPT_MMAP(eval start)[Var Local(strlit "p");Var Local(strlit "n")]=Some args)in Args.
unfold start in Args;cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args.
rewrite !FLOOKUP_UPDATE,P,N in Args;injection Args as <-.
set(parsed_entry:=set_locals ls(dec_clock start))in Parse.
assert(Fr:QsL.framed s parsed_entry hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(YaOc _ _ _ _ Look s parsed_entry parsed hp fp sp value Fr Parse)
as(Mapped & Order & Pointers & _ & _).
destruct(YcRD ptr rem value
(YcSc ptr rem body ls rt(dec_clock start)parsed value Map Look Parse)
ltac:(pose proof(w2n_lt hp);lia))
as(tag & data & len & -> & Lo & Hi).
set(before:=set_var(strlit "it")(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord rem])
(set_locals(locals start)parsed))in Tail.
destruct(YbUr _ _ before finish out(proj1 Mapped)Tail)as[(Returned & ->)|List];[left;exact(conj Returned Pointers)|right].
assert(Item:FLOOKUP(locals before)(strlit "it")=Some(panSem.RStruct[ValWord tag;ValWord data;ValWord len;ValWord rem]))
by(unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YgWo before finish hp fp sp tag data len rem lo hi out
Mapped Pointers Order Item ltac:(lia)ltac:(lia)Cap List)
as(count & entry & final & M & (Size & Ap & Op & _) & Arr & Rows & Keep & Gl & Mem & Choice).
assert(Pe:Ya entry(strlit "p")ptr)
by(unfold Ya;rewrite Keep by discriminate;
unfold before,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Ne:Ya entry(strlit "n")rem)
by(unfold Ya;rewrite Keep by discriminate;
unfold before,start;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
exists count,entry,final.
exact(conj M(conj Ap(conj Op(conj Size(conj Arr(conj Rows(conj Pe(conj Ne(conj Mem(conj Gl Choice)))))))))).
Qed.
End QbRT.

Module QbCk.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbMJ QaEQ Qbho QaUZ Quu QbWx QU QQ Qaw QZ QT QN.

Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YbhJ {F}(s t:state 64 F)arr count hp lo hi:
YTx s t hp ->w2n arr+16*count<=w2n hp ->
YuW s arr count lo hi ->YuW t arr count lo hi.
Proof.
intros Old Fit Rows j J;destruct(Rows j J)as(p & n & Cell & Span).
exists p,n;split;[|exact Span].
unfold descriptor in *;rewrite !Old;[exact Cell| |].
- rewrite(proj2(Yzr arr j 8)),Yq by(pose proof(w2n_lt hp);lia);lia.
- rewrite(proj1(Yzr arr j 8)),Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.




Import extra.
Import Ast.
Import QbRT QaK0 Qcgx Qae.
End QbCk.

Module QbbS.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qaw Qae Qat QZ QaEQ Qbho Qb73 QaFw Qdr QaEo QpH Qa7 QiC QbCk Quu QaUZ QbmO Q48.

Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YaxS {F}(s:state 64 F)q arr count lo hi :=
memory s(q+n2w 24)%w=panSem.Word arr /\YuW s arr count lo hi.

Local Lemma descriptor_field_write {F}(s t:state 64 F)q writes arr program out:
List.Forall(fun x:N*word 64=>fst x<dimword 64)writes ->
(forall old,offset_value writes 24 old=panSem.Word arr) ->
store_trace s q(Yvq q)writes program ->
evaluate(program,s)=(Some(panSem.Return out),t) ->
memory t(q+n2w 24)%w=panSem.Word arr.
Proof.
intros Fits Arr Trace Run.
destruct(Yah4 s s t _ _ _ _ out eq_refl Trace Run)as(_ & _ & Writes).
rewrite Writes,YSp;[apply Arr|vm_compute;reflexivity|exact Fits].
Qed.

Local Lemma Yk3B {F}(s t:state 64 F)hp fp sp br arr ptr len out:
code s=Yi ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "br")br ->Ya s(strlit "arr")arr ->
Ya s(strlit "p")ptr ->Ya s(strlit "n")len ->
evaluate(scratch_site(strlit "rec2"),s)=(Some(panSem.Return out),t) ->
exists q,out=Yvq q /\
memory t(q+n2w 16)%w=panSem.Word br /\memory t(q+n2w 24)%w=panSem.Word arr.
Proof.
intros C Ptr O Br Arr P N Run.
assert(Ready:forall(z u:state 64 F)q,
let entry:=set_var(strlit "rec2")(ValWord q)(set_locals(locals s)z)in
w2n q+88<=dimword 64 ->
evaluate(Y3p(strlit "rec2"),entry)=(Some(panSem.Return out),u) ->
out=Yvq q /\
(memory u(q+n2w 16)%w=panSem.Word br /\memory u(q+n2w 24)%w=panSem.Word arr) /\
forall a,YwE q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:Ya entry(strlit "rec2")q /\Ya entry(strlit "br")br /\
Ya entry(strlit "arr")arr /\Ya entry(strlit "p")ptr /\Ya entry(strlit "n")len)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as(Q & B & A & Ps & Ns).
destruct(Yb1h entry u q br arr ptr len out Q B A Ps Ns Fit Tail)
as(Val & _ & _ & Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(YdAC entry u q br arr ptr len out Q B A Ps Ns Tail).
- exact(descriptor_field_write entry u q(YcJP br arr ptr len)arr _ out
ltac:(repeat constructor)ltac:(reflexivity) (YcJO _ _ _ _ _ _ Q B A Ps Ns)Tail). }
destruct(Ya9e(strlit "rec2")s t hp fp sp out _ C Ptr O Ready Run)
as(q & u & Val & Mem & Slots & _).
exists q;rewrite Mem;exact(conj Val Slots).
Qed.

Theorem YgWk {F}(s t:state 64 F)hp fp sp arr ptr len lo hi out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "arr")arr ->w2n arr+272<=w2n hp ->
Ya s(strlit "p")ptr ->Ya s(strlit "n")len ->
YuW s arr 17 lo hi ->
evaluate(snd alternatives,s)=(Some(panSem.Return out),t) ->
exists q,out=Yvq q /\YaxS t q arr 17 lo hi /\
memory t(q+n2w 16)%w=panSem.Word hp /\
memory t hp=panSem.Word(n2w 3) /\
(forall i,1<=i<22 ->memory t(hp+n2w(8*i))%w=panSem.Word(n2w 0)).
Proof.
intros M Ptr O A Space P N Rows Run.
pose proof(Yeeu s t hp fp sp arr ptr len out M Ptr O A P N Run)as Older.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)
as(vs & pc & ls & rt & br & z & u & [= <-] & L & Alloc & Tail & ->).
assert(Lookup:FLOOKUP Yi(strlit "node_new_branch")=
Some([],(Yh guestFn_node_new_branch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Lookup in L.
destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
match type of Alloc with evaluate(_,?st)=_=>set(input:=st)in * end.
assert(Al:aligned 3 hp)by exact(proj1(proj2(proj2(proj2(proj2(proj2 O)))))).
pose proof(Yaqk input z hp _(proj1 M)(proj1 Ptr)(proj1(proj2 O))Al Alloc)as Fresh.
destruct(Ycs1 input z hp _(proj1 M)(proj1 Ptr)(proj1(proj2 O))Al Alloc)
as(Tag & Zero).
destruct(YaBj input z hp fp sp 176 _ Ptr O Fresh)as(Pt & Ot).
destruct Fresh as(-> & Room & _ & _ & _).
match type of Tail with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Keys:Ya entry(strlit "br")hp /\Ya entry(strlit "arr")arr /\
Ya entry(strlit "p")ptr /\Ya entry(strlit "n")len)
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as(B & Arr & Ps & Ns).
assert(Code:code entry=Yi)
by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M)).
destruct(Yk3B entry u _ fp sp hp arr ptr len out Code Pt Ot B Arr Ps Ns Tail)
as(q & Val & Node & Desc).
pose proof(Yeey entry u _ fp sp hp arr ptr len out Code Pt Ot Room B Arr Ps Ns Tail)as Keep.
exists q;split;[exact Val|split;[split|split;[exact Node|split]]].
- exact Desc.
- exact(YbhJ s u arr 17 hp lo hi Older Space Rows).
- change(memory u hp=panSem.Word(n2w 3));rewrite Keep;[exact Tag|lia].
- intros i Index;change(memory u(hp+n2w(8*i))%w=panSem.Word(n2w 0));rewrite Keep.
+ exact(Zero i ltac:(lia)).
+ rewrite Yq by(pose proof(w2n_lt(Yaa hp(n2w 176)));lia);lia.
Qed.




Theorem YgWm {F}(s t:state 64 F)hp fp sp arr ptr len path plen flag lo hi out:
code s=Yi ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "arr")arr ->w2n arr+32<=w2n hp ->
Ya s(strlit "p")ptr ->Ya s(strlit "n")len ->
FLOOKUP(locals s)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]) ->
YuW s arr 2 lo hi ->
evaluate(Ybrs,s)=(Some(panSem.Return out),t) ->
exists q,out=Yvq q /\YaxS t q arr 2 lo hi /\
memory t(q+n2w 8)%w=panSem.Word(n2w 1).
Proof.
intros C Ptr O Arr Space P N Cn Rows Run.
pose proof(YcPZ s t hp fp sp arr ptr len path plen flag out C Ptr O Arr P N Cn Run)as Keep.
apply after_mpt_guard in Run;[|exact C].
assert(Ready:forall(z u:state 64 F)q,
let entry:=set_var(strlit "rec")(ValWord q)(set_locals(locals s)z)in
w2n q+88<=dimword 64 ->
evaluate(Y3p(strlit "rec"),entry)=(Some(panSem.Return out),u) ->
out=Yvq q /\
(memory u(q+n2w 24)%w=panSem.Word arr /\memory u(q+n2w 8)%w=panSem.Word(n2w 1)) /\
forall a,YwE q 88 a ->memory u a=memory entry a).
{ intros z u q entry Fit Tail.
assert(Keys:Ya entry(strlit "rec")q /\Ya entry(strlit "arr")arr /\
Ya entry(strlit "p")ptr /\Ya entry(strlit "n")len /\
FLOOKUP(locals entry)(strlit "cn")=Some(panSem.RStruct[ValWord path;ValWord plen;flag]))
by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
repeat split;assumption || reflexivity).
destruct Keys as(Q & A & Ps & Ns & Word).
destruct(Yb1l entry u q arr ptr len path plen flag out Q A Ps Ns Word Fit Tail)
as(Val & _ & Tag & Outside).
split;[exact Val|split;[split|exact Outside]].
- exact(descriptor_field_write entry u q(YbeC arr ptr len path plen)arr _ out
ltac:(repeat constructor)ltac:(reflexivity) (Ybru _ _ _ _ _ _ _ _ Q A Ps Ns Word)Tail).
- exact Tag. }
destruct(Ya9e(strlit "rec")s t hp fp sp out _ C Ptr O Ready Run)
as(q & u & Val & Mem & (Field & Tag) & _).
exists q;split;[exact Val|split;[split|rewrite Mem;exact Tag]].
- rewrite Mem;exact Field.
- exact(YbhJ s t arr 2 hp lo hi Keep Space Rows).
Qed.
End QbbS.

Module Qa32.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Q51 QbbS QbhD Quu QwB QaL QZ.

Open Scope N_scope.

Definition YalN(frame:witness_frame):N:=
match frame with ExtensionFrame=>2|BranchFrame _=>17 end.

Definition Yd5V {F}(s:state 64 F)kinds(live:word 64->Prop)
(at_record:word 64)frame :=
match frame with
|ExtensionFrame=>True
|BranchFrame _=>exists br,live br /\kinds br=branch_block /\
memory s(at_record+n2w 16)%w=panSem.Word br
end.

Fixpoint active_witness_records {F}(s:state 64 F) (hp:word 64)lo hi kinds live
(top:word 64) (frames:list witness_frame):Prop:=
match frames with
|[]=>True
|frame::rest=> exists arr prev,
w2n arr+16*YalN frame<=w2n hp /\
YaxS s top arr(YalN frame)lo hi /\
Yd5V s kinds live top frame /\
memory s top=panSem.Word prev /\active_witness_records s hp lo hi kinds live prev rest
end.

Fixpoint active_witness_record_cell(m:YxR) (top:word 64) (frames:list witness_frame) (addr:word 64):Prop:=
match frames with
|[]=>False
|_::rest=>
addr=top \/addr=(top+n2w 16)%w \/addr=(top+n2w 24)%w \/
exists prev,m top=panSem.Word prev /\active_witness_record_cell m prev rest addr
end.

Theorem YbiB {F}(s t:state 64 F)old_heap new_heap lo hi
kinds live kinds' live' top frames:
active_witness_records s old_heap lo hi kinds live top frames ->w2n old_heap<=w2n new_heap ->
(forall n,live n ->live' n /\kinds' n=kinds n) ->
(forall a,w2n a+8<=w2n old_heap ->memory t a=memory s a) ->
(forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a) ->
active_witness_records t new_heap lo hi kinds' live' top frames.
Proof.
revert top;induction frames as[|frame rest IH];intros top Active Grow Live Heap Scratch;[exact Logic.I|].
destruct Active as(arr & prev & Extent & (Pointer & Rows) & Branch & Link & Tail).
exists arr,prev;split;[lia|split].
- split.
+ rewrite Scratch;[exact Pointer|right;right;left;reflexivity].
+ intros i I;destruct(Rows i I)as(q & n & Cell & Span).
exists q,n;split;[|exact Span].
destruct Cell as(A & B);unfold descriptor;split.
* rewrite Heap;[exact A|rewrite(proj1(Yzr arr i 8)),Yq by
(pose proof(w2n_lt old_heap);lia);lia].
* rewrite Heap;[exact B|rewrite(proj2(Yzr arr i 8)),Yq by
(pose proof(w2n_lt old_heap);lia);lia].
- split.
+ destruct frame as[|slot];[exact Logic.I|].
destruct Branch as(br & Old & Kind & P);destruct(Live br Old)as(New & Types).
exists br;split;[exact New|split;[congruence|]].
rewrite Scratch;[exact P|right;left;reflexivity].
+ split.
* rewrite Scratch;[exact Link|left;reflexivity].
* apply(IH prev Tail Grow Live Heap);intros a Seat;apply Scratch;right;right;right.
exists prev;exact(conj Link Seat).
Qed.

Lemma Yfoa {F}(s:state 64 F)hp lo hi kinds live top rest j j':
active_witness_records s hp lo hi kinds live top(BranchFrame j::rest) ->
active_witness_records s hp lo hi kinds live top(BranchFrame j'::rest).
Proof. exact(fun A=>A). Qed.

Theorem Ya1N top frames(m:YxR)floor ceiling a:
witness_chain m floor ceiling top frames ->
ceiling<=dimword 64 ->active_witness_record_cell m top frames a ->
floor<=w2n a /\w2n a+8<=ceiling.
Proof.
revert top floor;induction frames as[|frame rest IH];intros top floor Chain Limit Cell;[contradiction|].
destruct Chain as(_ & Low & High & _ & prev & Link & Tail).
destruct Cell as[->|[->|[->|(next & W & Later)]]].
- lia.
- rewrite Yq by lia;lia.
- rewrite Yq by lia;lia.
- rewrite Link in W;injection W as <-.
destruct(IH prev(w2n top+88)Tail Limit Later);lia.
Qed.

Theorem YceR(m:YxR)top frame rest floor ceiling a off:
witness_chain m floor ceiling top(frame::rest) ->ceiling<=dimword 64 ->
active_witness_record_cell m top(frame::rest)a ->(off=32 \/off=40 \/off=80) ->
a<>(top+n2w off)%w.
Proof.
intros(_ & Low & High & _ & prev & Link & Tail)Limit Observe Metadata Eq.
assert(Small:off<88)by(destruct Metadata as[->|[->| ->]];lia).
assert(W:w2n(top+n2w off)%w=w2n top+off)by(apply Yq;lia).
apply(f_equal w2n)in Eq;rewrite W in Eq.
destruct Observe as[->|[->|[->|(next & Current & Older)]]].
- destruct Metadata as[->|[->| ->]];lia.
- rewrite Yq in Eq by lia;destruct Metadata as[->|[->| ->]];lia.
- rewrite Yq in Eq by lia;destruct Metadata as[->|[->| ->]];lia.
- rewrite Link in Current;injection Current as <-.
destruct(Ya1N prev rest m(w2n top+88)ceiling a Tail Limit Older);lia.
Qed.
End Qa32.

Module QaDh.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qa32 QbbS Q51 QZ QwB Qnk QaL.

Open Scope N_scope.

Definition YLV(lo hi:N)kinds(live:word 64->Prop) :=
forall node,live node ->
w2n node+Yde(kinds node)<=lo \/hi<=w2n node.

Definition YaLR(floor:N) (old new:word 64->Prop) :=
forall node,new node ->old node \/floor<=w2n node.

Lemma Ycd1 lo hi floor kinds old kinds' live:
YLV lo hi kinds old ->hi<=floor ->
YaLR floor old live ->
(forall n,old n ->kinds' n=kinds n) ->
YLV lo hi kinds' live.
Proof.
intros SeparatedRanges Hi Fresh Kind n In.
destruct(Fresh n In)as[Was|Above];[rewrite Kind by exact Was;apply SeparatedRanges,Was|right;lia].
Qed.

Lemma YcFS lo hi limit kinds live node addr off:
YjG limit live kinds ->limit<=dimword 64 ->live node ->
off+8<=Yde(kinds node) ->
YLV lo hi kinds live ->
lo<=w2n addr ->w2n addr+8<=hi ->addr<>(node+n2w off)%w.
Proof.
intros(Fit & _)Limit In Room SeparatedRanges Low High Eq.
apply(f_equal w2n)in Eq.
rewrite Yq in Eq by(specialize(Fit node In);lia).
destruct(SeparatedRanges node In);lia.
Qed.

Fixpoint separated_record_arrays(mem:YxR) (top:word 64)frames kinds live:Prop:=
match frames with
|[]=>True
|f::rest=>exists arr prev,
mem(top+n2w 24)%w=panSem.Word arr /\mem top=panSem.Word prev /\
YLV(w2n arr)(w2n arr+16*YalN f)kinds live /\
separated_record_arrays mem prev rest kinds live
end.

Theorem YctA {F}(s t:state 64 F)hp lo hi kinds live kinds' more top frames:
active_witness_records s hp lo hi kinds live top frames ->
separated_record_arrays(memory s)top frames kinds live ->
YaLR(w2n hp)live more ->
(forall n,live n ->kinds' n=kinds n) ->
(forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a) ->
separated_record_arrays(memory t)top frames kinds' more.
Proof.
revert top;induction frames as[|f rest IH];intros top Active Sep Fresh Kind Keep;[exact Logic.I|].
destruct Active as(arr & prev & Fit & (Arr & Rows) & Branch & Link & Tail).
destruct Sep as(arr' & prev' & Arr' & Link' & SeparatedRanges & Rest).
rewrite Arr in Arr';injection Arr' as ->.
rewrite Link in Link';injection Link' as ->.
exists arr',prev';split;[rewrite Keep;[exact Arr|right;right;left;reflexivity]|].
split;[rewrite Keep;[exact Link|now left]|].
split.
- exact(Ycd1 _ _ _ _ _ _ _ SeparatedRanges Fit Fresh Kind).
- apply(IH prev' Tail Rest Fresh Kind).
intros a Seat;apply Keep;right;right;right;exists prev';exact(conj Link Seat).
Qed.
End QaDh.

Module Qay1.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Ast.
Import QbqE QbWw QaDd Qaw Qae QQ QaL QwB Qaa0 Qm2 Qtq QaGS QbmW Qfh QZ Qnk QT QaDh.

Open Scope N_scope.

Definition YnC {F}(s:state 64 F) (hp:word 64)lo hi kinds live :=
YjG(w2n hp)live kinds /\
holds(Yli kinds live)(memory s) /\
holds(YKm lo hi kinds live)(memory s).

Theorem Yaxs(before after:YxR) (base:word 64)kinds live:
YjG(w2n base)live kinds ->
holds(Yli kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
holds(Yli kinds live)after.
Proof.
intros(Fit & _)Graph Frame;apply(holds_local _ before after);[|exact Graph].
intros a(node & In & At);apply Frame.
pose proof(Fit node In)as Bound.
destruct At as[->|Field].
- destruct(kinds node);cbn[Yde]in Bound;lia.
- destruct(kinds node)eqn:Kind;cbn[Yde]in Bound;try contradiction.
+ subst a;rewrite Yq by(pose proof(w2n_lt base);lia);lia.
+ destruct Field as(i & Small & ->);unfold slot_address.
rewrite Yq by(pose proof(w2n_lt base);lia);lia.
Qed.

Theorem YcwG(before after:YxR) (base:word 64)next lo hi kinds live kind:
YjG(w2n base)live kinds ->w2n base+Yde kind<=next ->
holds(Yli kinds live)before ->
holds(YKm lo hi kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
after base=panSem.Word(YnA kind) ->
YGP(fun n=>live n \/n=base)kind after base ->
(forall off,YRi kind=Some off ->
YaEN lo hi off(theWord(after(base+n2w off)%w))(theWord(after(base+n2w(off+8))%w))) ->
let more:=fun n=>live n \/n=base in let ks:=Yg6 kinds base kind in
YjG next more ks /\holds(Yli ks more)after /\
holds(YKm lo hi ks more)after.
Proof.
intros Layout Extent Graph Values Keep Tag NewEdges NewValue more ks.
split;[apply Yeac;[exact Layout|exact Extent]|split].
- pose proof(Yaxs before after base kinds live Layout Graph Keep)as Old.
intros n[In| ->].
+ assert(Ne:n<>base).
{ intro E;subst n;destruct Layout as(Fit & _);specialize(Fit base In).
destruct(kinds base);cbn[Yde]in Fit;lia. }
unfold ks,Yg6;destruct(decide _)as[E|_];[contradiction|].
destruct(Old n In)as(Item & Edges);split;[exact Item|].
apply(Yf9Z live more);[intros x H;left;exact H|exact Edges].
+ unfold ks,Yg6;destruct(decide _)as[_|Ne];[|contradiction].
split;[rewrite Tag;reflexivity|exact NewEdges].
- exact(Ykkw before after base lo hi kinds live kind Layout Values Keep NewValue).
Qed.

Theorem YgHW(before after:YxR) (base:word 64)next lo hi kinds live:
YjG(w2n base)live kinds ->w2n base+32<=next ->
holds(Yli kinds live)before ->
holds(YKm lo hi kinds live)before ->
(forall a,w2n a+8<=w2n base ->after a=before a) ->
after base=panSem.Word(n2w 0) ->
let more:=fun n=>live n \/n=base in let ks:=Yg6 kinds base hashed_block in
YjG next more ks /\holds(Yli ks more)after /\
holds(YKm lo hi ks more)after.
Proof.
intros Layout Extent Graph Values Keep Tag.
exact(YcwG before after base next lo hi kinds live hashed_block
Layout Extent Graph Values Keep Tag Logic.I(fun off H=>False_rect _ ltac:(discriminate H))).
Qed.


Theorem YkLm {F}(s t:state 64 F)
(hp fp sp child:word 64)lo hi kinds live:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
YjG(w2n hp)live kinds ->holds(Yli kinds live)(memory s) ->
holds(YKm lo hi kinds live)(memory s) ->
evaluate(Yh guestFn__resolve_step,s)=
(Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord child;ValWord(n2w 0);ValWord(n2w 0)])),t) ->
exists next ks more,YaL t next fp sp /\YbK next fp sp /\
YjG(w2n next)more ks /\holds(Yli ks more)(memory t) /\
holds(YKm lo hi ks more)(memory t) /\Ygq more child /\
(forall n,live n ->more n /\ks n=kinds n) /\YaLR(w2n hp)live more.
Proof.
intros M Arena Order Layout Graph Values Run.
destruct(Ycze s t hp fp sp _ M Arena Order Run)as(Frame & Child).
pose proof(YkLj s t hp fp sp _ M Arena Order Run)as Tag.
destruct(Yb9a s t hp fp sp _ M Arena Order Run)
as(next & Grow & NextOrder & NextArena & _ & Result).
destruct(decide(child=n2w 0))as[->|Nonzero].
- exists next,kinds,live;split;[exact NextArena|split;[exact NextOrder|]].
split.
+ destruct Layout as(A & B);split;[intros n In;specialize(A n In);lia|exact B].
+ exact(conj(Yaxs _ _ hp _ _ Layout Graph Frame)
(conj(Yaxt _ _ hp lo hi _ _ Layout Values Frame)
(conj(or_introl eq_refl)(conj(fun n In=>conj In eq_refl)(fun n In=>or_introl In))))).
- destruct(Child child eq_refl)as[Bad| ->];[contradiction|].
assert(Room:w2n hp+32<=w2n next).
{ destruct Result as[(p & E & Fit)|(p & bytes & hash & E)];[injection E as <-;exact Fit|discriminate E]. }
destruct(YgHW(memory s)(memory t)hp(w2n next)lo hi kinds live Layout Room
Graph Values Frame(Tag hp eq_refl Nonzero))as(Blocks & Structure & Payload).
exists next,(Yg6 kinds hp hashed_block),(fun n=>live n \/n=hp).
split;[exact NextArena|split;[exact NextOrder|split;[exact Blocks|split;[exact Structure|split;[exact Payload|]]]]].
split;[right;right;reflexivity|split].
+ intros n In;split;[now left|].
unfold Yg6;destruct(decide _)as[->|_];[|reflexivity].
destruct Layout as(Fit & _);specialize(Fit hp In);destruct(kinds hp);cbn[Yde]in Fit;lia.
+ intros q[In| ->];[now left|right;lia].
Qed.
End Qay1.

Module QbNi.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qay1 QaDh QwB Qnk QaGS QaL Qtq Qfh QZ Qm2.

Open Scope N_scope.

Theorem YeSQ {F}(s t:state 64 F) (hp:word 64)floor lo hi kinds live:
YnC s hp lo hi kinds live ->
YLV 0 floor kinds live ->
(forall a,floor<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->
YnC t hp lo hi kinds live.
Proof.
intros(Layout & Graph & Values)Sep Keep.
assert(Lower:forall node,live node ->floor<=w2n node).
{ intros node In;destruct(Sep node In)as[Bad|A];[|exact A].
destruct(kinds node);cbn[Yde]in Bad;lia. }
assert(W:forall node off,live node ->off+8<=Yde(kinds node) ->
memory t(node+n2w off)%w=memory s(node+n2w off)%w).
{ intros node off In Fit.
pose proof(proj1 Layout node In)as Bound;pose proof(Lower node In)as Low.
assert(Address:w2n(node+n2w off)%w=w2n node+off)
by(apply Yq;pose proof(w2n_lt hp);lia).
apply Keep;rewrite Address;lia. }
split;[exact Layout|split].
- intros node In;destruct(Graph node In)as(Tag & Edges);split.
+ rewrite Keep;[exact Tag|exact(Lower node In)|].
pose proof(proj1 Layout node In)as Fit;destruct(kinds node);cbn[Yde]in Fit;lia.
+ destruct(kinds node)eqn:Kind;cbn[YGP]in *;try exact Logic.I.
* rewrite W;[exact Edges|exact In|rewrite Kind;reflexivity].
* intros slot B;unfold YmR,slot_address;rewrite W.
-- exact(Edges slot B).
-- exact In.
-- rewrite Kind;cbn[Yde];lia.
- intros node off In Offset;change(YaEN lo hi off
(theWord(memory t(node+n2w off)%w))(theWord(memory t(node+n2w(off+8))%w))).
assert(Fit:off+16<=Yde(kinds node)).
{ destruct(kinds node);cbn[YRi]in Offset;try discriminate Offset;
injection Offset as <-;cbn[Yde];lia. }
rewrite !W by(assumption || lia);exact(Values node off In Offset).
Qed.
End QbNi.

Module QbRU.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaMJ QcX Qgt QyO QbY QacU QaS Qef QaO QbNi QaDh Qay1 Qlm Qad Qae QQ QZ QaF QaJ Qat QaB QaY QEE QbD QJ QU QT QN QaM Qah Qbd.

Open Scope N_scope.
Local Opaque evaluate Yi.

Lemma Ydfq {F}(s:state 64 F)ws off:
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
eval s(YUA(strlit "ws")(n2w off))=Some(ValWord(ws+n2w off)%w).
Proof.
intro W;unfold YUA;cbn[eval extra.OPT_MMAP];rewrite W.
change(Some(ValWord(ws+(n2w off+n2w 0))%w)=Some(ValWord(ws+n2w off)%w)).
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.

Local Lemma YhLz {F}:@YdIp F YMT.
Proof.
change(@YdIp F(Seq(Yk2(strlit "bs")80)YAa)).
apply YdhJ;[discriminate|reflexivity|exact YdjY].
Qed.

Local Lemma YhSO:
YcUC=Store(YUA(strlit "ws")(n2w 32))(Var Local(strlit "t")).
Proof. reflexivity. Qed.

Theorem YhrK {F}(s t:state 64 F)ws a ret:
mapped s ->YaG(w2n a+8)(globals s) ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->a<>(ws+n2w 32)%w ->
evaluate(YcdW,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Proof.
intros M(hp & Hp & Below & Limit)Ws Apart Run.
destruct(Yry _ _ _ _ _ _ _ _ _ _(reached_root _ s)Run)
as(args & body & ls & shape & val & z & last & _ & L & _ & Call & Scalar & _ & Tail & ->).
destruct(Ye4 val Scalar)as(tab & ->).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=
Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))
by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L.
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
set(bound:=set_var(strlit "t")(ValWord tab)(set_locals(locals s)z))in Tail.
assert(Copy:memory z a=memory s a).
{ exact(Yafw callee z hp _ M Hp Limit Call a Below). }
assert(W:FLOOKUP(globals bound)(strlit "ws")=Some(ValWord ws)).
{ change(FLOOKUP(globals z)(strlit "ws")=Some(ValWord ws)).
rewrite(Yao(strlit "ws")YQr world_state_unchanged_by_tables
(Yh guestFn_htab_new,callee)(proj1 M)ltac:(vm_compute;reflexivity)_ _ Call).
exact Ws. }
assert(Alloc:YaG(w2n a+8)(globals bound)).
{ exact(YabM callee z(Yh guestFn_htab_new)_(w2n a+8)
eq_refl M(ex_intro _ hp(conj Hp(conj Below Limit)))Call(or_intror(ex_intro _ _ eq_refl))). }
destruct(YaB YcUC YMT bound last ret eq_refl Tail)
as(u & Store & Rest).
rewrite YhSO in Store.
assert(T:Ya bound(strlit "t")tab)by apply YaS.
destruct(YbE bound u _(Var Local(strlit "t"))_ tab(Ydfq bound ws 32 W)T Store)
as(_ & _ & Keep).
destruct(Ybi _ _ _ _ Store)as(_ & G).
assert(Map:mapped bound)by exact(YP _ _ _ _ Call M).
change(memory last a=memory s a).
rewrite(YhLz u last a ret(YP _ _ _ _ Store Map)
ltac:(rewrite G;exact Alloc)Rest),Keep by exact Apart.
exact Copy.
Qed.

Theorem YhrN {F}(s t:state 64 F)
(hp ws root:word 64)floor lo hi kinds live ret:
mapped s ->YaG(w2n hp)(globals s) ->
YaG(w2n ws+40)(globals s) ->
FLOOKUP(globals s)(strlit "ws")=Some(ValWord ws) ->
Ya s(strlit "root")root ->w2n ws+40<=floor ->
YnC s hp lo hi kinds live ->YLV 0 floor kinds live ->
evaluate(YbmR,s)=(Some(panSem.Return ret),t) ->
memory t(ws+n2w 24)%w=panSem.Word root /\YnC t hp lo hi kinds live /\
forall a,YaG(w2n a+8)(globals s) ->a<>(ws+n2w 24)%w ->a<>(ws+n2w 32)%w ->memory t a=memory s a.
Proof.
intros M Alloc World Ws Root Low Forest Sep Run.
destruct World as(front & H & Fit & Top).
assert(Offsets:forall off,off<40 ->w2n(ws+n2w off)%w=w2n ws+off)
by(intros;apply Yq;pose proof(w2n_lt front);lia).
rewrite witness_cache_initializer_shape in Run.
destruct(YaB(Store(YUA(strlit "ws")(n2w 24))(Var Local(strlit "root")))
YcdW s t ret eq_refl Run)as(u & Put & Rest).
destruct(YbE s u _(Var Local(strlit "root"))_ root(Ydfq s ws 24 Ws)Root Put)
as(_ & Value & Other).
destruct(Ybi _ _ _ _ Put)as(_ & G).
assert(Map:mapped u)by exact(YP _ _ _ _ Put M).
assert(W:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws))by(exact(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ws"))G)Ws)).
assert(Keep:forall a,YaG(w2n a+8)(globals s) ->
a<>(ws+n2w 24)%w ->a<>(ws+n2w 32)%w ->memory t a=memory s a).
{ intros a Backed Apart24 Apart32.
rewrite(YhrK u t ws a ret Map ltac:(now rewrite G)W Apart32 Rest).
exact(Other a Apart24). }
split.
- rewrite(YhrK u t ws(ws+n2w 24)%w ret Map).
+ exact Value.
+ rewrite G;exists front;split;[exact H|rewrite Offsets by lia;lia].
+ exact W.
+ intro E;apply(f_equal w2n)in E;rewrite !Offsets in E by lia;lia.
+ exact Rest.
- split;[|exact Keep].
apply(YeSQ s t hp floor lo hi kinds live Forest Sep).
intros a Above Below.
assert(Distinct:forall off,off<40 ->a<>(ws+n2w off)%w).
{ intros off Small ->;rewrite Offsets in Above by exact Small;lia. }
apply Keep;[|exact(Distinct 24 ltac:(lia))|exact(Distinct 32 ltac:(lia))].
destruct Alloc as(top & Ptr & Bound & Ceiling).
exists top;split;[exact Ptr|lia].
Qed.
End QbRU.

Module QbRV.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaML QbhD QaZK QBC QaMJ QbRU QyO Qgt Qc7 QaF QbY Qci Qbu QaM QJ QaS Qlm Qad Qae QQ QN QT QU Qbd QaY QZ Qc2 QaJ QbN Qat Qag QEE Qab QcJ QaB Qaw.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition YdZa:=Yh guestFn_state_init.
Local Definition YbBm off key:prog 64:=Store(YUA(strlit "ws")(n2w off))(loc key).
Local Definition Yd59:=before_mark YcwA YdZa.

Local Lemma YhrU:Yd59=
Seq(Yk2(strlit "ws")40)
(Seq(YbBm 0 "nodedb")(Seq(YbBm 8 "state_root")
(Seq(YbBm 16 "codedb")panLang.Skip))).
Proof. reflexivity. Qed.

Local Lemma YlR0 {F}(s t:state 64 F) (hp a:word 64):
mapped s ->Yo s hp ->w2n a+8<=w2n hp<=w2n Yy ->
evaluate(Yd59,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Hp Range Run;rewrite YhrU in Run.
destruct(Ya3 _ _ _ _ Run)as(u & Alloc & Tail).
destruct(Ya3 _ _ _ _ Tail)as(v & PutDb & Rest).
destruct(Ya3 _ _ _ _ Rest)as(w & PutHash & Last).
destruct(Ya3 _ _ _ _ Last)as(z & PutCode & End).
rewrite evaluate_eqn in End;injection End as <-.
destruct(Yr6 s u(strlit "ws")40 hp(proj1 M)Hp(proj2 Range)eq_refl Alloc)
as(Room & Top & Aligned & G).
assert(Ws:FLOOKUP(globals u)(strlit "ws")=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(H:YaG(w2n a+8)(globals u)).
{ exists(Yaa hp(n2w 40));rewrite G,!FLOOKUP_UPDATE;split;[reflexivity|lia]. }
destruct(Ybi _ _ _ _ PutDb)as(_ & Gv).
destruct(Ybi _ _ _ _ PutHash)as(_ & Gw).
pose proof(YP _ _ _ _ Alloc M)as Mu.
pose proof(YP _ _ _ _ PutDb Mu)as Mv.
pose proof(YP _ _ _ _ PutHash Mv)as Mw.
rewrite(YbYX(strlit "ws")(n2w 16)(loc "codedb")eq_refl w z a hp Mw
ltac:(rewrite Gw,Gv;exact H)ltac:(rewrite Gw,Gv;exact Ws)(proj1 Range)(proj2 Range)PutCode).
rewrite(YbYX(strlit "ws")(n2w 8)(loc "state_root")eq_refl v w a hp Mv
ltac:(rewrite Gv;exact H)ltac:(rewrite Gv;exact Ws)(proj1 Range)(proj2 Range)PutHash).
rewrite(YbYX(strlit "ws")(n2w 0)(loc "nodedb")eq_refl u v a hp Mu
H Ws(proj1 Range)(proj2 Range)PutDb).
exact(YcHm Global(strlit "ws")(strlit "alloc")[Const(n2w 40)]
(or_intror eq_refl)s u a M(ex_intro _ hp(conj Hp Range))Alloc).
Qed.

Theorem Yfap {F}(s t:state 64 F) (hp db hash descriptors:word 64)n lo hi ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yy ->
w2n descriptors+16*n<=w2n hp ->
Ya s(strlit "nodedb")db ->Ya s(strlit "state_root")hash ->
YvW s db descriptors n lo hi ->
evaluate(YdZa,s)=(Some(panSem.Return ret),t) ->
exists en last root(post closed:state 64 F),
reached YdZa s(Yh guestFn_decode_witness_to_mpt)en /\
Ya en(strlit "db")db /\Ya en(strlit "root_hash")hash /\
YvW en db descriptors n lo hi /\
evaluate(Yh guestFn_decode_witness_to_mpt,en)=(Some(panSem.Return root),last) /\
mapped en /\(forall fp sp,YaL s hp fp sp ->YbK hp fp sp ->
YaL en(Yaa hp(n2w 40))fp sp /\YbK(Yaa hp(n2w 40))fp sp) /\
w2n hp+40<=w2n(Yaa hp(n2w 40)) /\
FLOOKUP(globals en)(strlit "ws")=Some(ValWord hp) /\memory en hp=panSem.Word db /\
FLOOKUP(locals post)(strlit "root")=Some root /\mapped post /\
memory post=memory last /\globals post=globals last /\
evaluate(YbmR,post)=(Some(panSem.Return ret),closed) /\
memory t=memory closed /\globals t=globals closed.
Proof.
intros M Hp Top Descs Db Hash Owner Run.
change(evaluate(Seq(Yk2(strlit "ws")40)
(Seq(YbBm 0 "nodedb")(Seq(YbBm 8 "state_root")
(Seq(YbBm 16 "codedb")root_binding))),s)=(Some(panSem.Return ret),t))in Run.
destruct(YaB(Yk2(strlit "ws")40)_ s t ret eq_refl Run)
as(x & Alloc & Rest).
destruct(YaB(YbBm 0 "nodedb")_ x t ret eq_refl Rest)as(y & PutDb & Rest').
destruct(YaB(YbBm 8 "state_root")_ y t ret eq_refl Rest')as(z & PutHash & Last).
destruct(YaB(YbBm 16 "codedb")root_binding z t ret eq_refl Last)as(u & PutCode & Body).
assert(At:reached YdZa s root_binding u).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ PutCode)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ PutHash)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ PutDb)].
eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Alloc)]. }
assert(Cut:evaluate(Yd59,s)=(None,u)).
{ rewrite YhrU.
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,Alloc.
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,PutDb.
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,PutHash.
rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,PutCode.
rewrite evaluate_eqn;reflexivity. }
assert(Keep:forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
{ intros a Low;exact(YlR0 s u hp a M Hp(conj Low Top)Cut). }
pose proof(YabM s u Yd59 None(w2n hp)eq_refl M
ltac:(exists hp;split;[exact Hp|lia])Cut(or_introl eq_refl))as Floor.
destruct(evaluate_invariants _ _ _ _ Cut)as(Dom & _ & Endian & _).
assert(OwnerU:YvW u db descriptors n lo hi).
{ apply(Ya6Z s u db descriptors n lo hi hp Owner Hp Floor).
- exact Dom.
- exact Endian.
- intros a Above Below;exact(Keep a Below).
- apply(YaAO s u descriptors hp n lo hi Descs
(proj2(YaI0 s db descriptors n lo hi Owner))).
intros a Above Below;exact(Keep a Below). }
assert(Locs:locals u=locals s).
{ rewrite(proj1(Ybi _ _ _ _ PutCode)),(proj1(Ybi _ _ _ _ PutHash)),
(proj1(Ybi _ _ _ _ PutDb)).
exact(Yam5 _ _ _ _ _ Alloc). }
assert(DbU:Ya u(strlit "nodedb")db)by(unfold Ya;rewrite Locs;exact Db).
assert(HashU:Ya u(strlit "state_root")hash)by(unfold Ya;rewrite Locs;exact Hash).
destruct(Yry _ _ _ _ _ _ _ _ _ _ At Body)
as(args & pc & ls & rt & val & last & exit & Args & Look & Visit & Call & _ & _ & Suffix & Exit).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite DbU,HashU in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some
([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))
by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look.
destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in * end.
lazymatch type of Suffix with evaluate(_,?entry)=_=>set(post:=entry)in * end.
destruct(Yr6 s x(strlit "ws")40 hp(proj1 M)Hp Top eq_refl Alloc)
as(Room & Limit & Aligned & G).
assert(Global:globals en=(globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 40)))) |+
(strlit "ws",ValWord hp)).
{ unfold en;cbn[set_locals dec_clock set_clock globals].
rewrite(proj2(Ybi _ _ _ _ PutCode)),
(proj2(Ybi _ _ _ _ PutHash)),(proj2(Ybi _ _ _ _ PutDb)).
exact G. }
assert(Map:mapped en)by exact(path_mapped _ _ _ _ M Visit).
assert(Arenas:forall fp sp,YaL s hp fp sp ->YbK hp fp sp ->
YaL en(Yaa hp(n2w 40))fp sp /\YbK(Yaa hp(n2w 40))fp sp).
{ intros fp sp Ptr(Base & _ & FpFloor & Between & High & _ & FpAligned & SpAligned).
split.
- unfold YaL;rewrite Global,!FLOOKUP_UPDATE;exact(conj eq_refl(proj2 Ptr)).
- split;[lia|exact(conj Limit(conj FpFloor(conj Between(conj High(conj Aligned(conj FpAligned SpAligned))))))]. }
assert(Ws:FLOOKUP(globals en)(strlit "ws")=Some(ValWord hp))by(rewrite Global,FLOOKUP_UPDATE;reflexivity).
assert(Installed:memory en hp=panSem.Word db).
{ assert(Mx:mapped x)by exact(YP _ _ _ _ Alloc M).
assert(My:mapped y)by exact(YP _ _ _ _ PutDb Mx).
assert(Mz:mapped z)by exact(YP _ _ _ _ PutHash My).
assert(Wx:FLOOKUP(globals x)(strlit "ws")=Some(ValWord hp))by(rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Wy:FLOOKUP(globals y)(strlit "ws")=Some(ValWord hp))
by(rewrite(proj2(Ybi _ _ _ _ PutDb));exact Wx).
assert(Wz:FLOOKUP(globals z)(strlit "ws")=Some(ValWord hp))
by(rewrite(proj2(Ybi _ _ _ _ PutHash));exact Wy).
assert(Dx:Ya x(strlit "nodedb")db)by(unfold Ya;rewrite(Yam5 _ _ _ _ _ Alloc);exact Db).
pose proof(Ydfq x hp 0 Wx)as Addr.
rewrite(proj1 WORD_ADD_0)in Addr.
destruct(YbE x y _(loc "nodedb")_ db Addr Dx PutDb)as(_ & Pointer & _).
assert(Offsets:forall off,off<=16 ->w2n(hp+n2w off)%w=w2n hp+off)
by(intros;apply Yq;pose proof(w2n_lt(Yaa hp(n2w 40)));lia).
change(memory u hp=panSem.Word db).
rewrite(Ysh z u _ _ _(w2n hp+1)Mz(Ydfq z hp 16 Wz)
ltac:(rewrite Offsets by lia;lia)PutCode hp ltac:(lia)).
rewrite(Ysh y z _ _ _(w2n hp+1)My(Ydfq y hp 8 Wy)
ltac:(rewrite Offsets by lia;lia)PutHash hp ltac:(lia)).
exact Pointer. }
assert(LocalRoot:FLOOKUP(locals post)(strlit "root")=Some val)
by(unfold post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(MapPost:mapped post)by exact(YP _ _ _ _ Call Map).
exists en,last,val,post,exit.
split;[exact Visit|split;[reflexivity|split;[reflexivity|split]]].
- destruct OwnerU as(keys & nodes & order & cap & Index & Count & Extent & Layout).
exists keys,nodes,order,cap;exact(conj Index(conj Count(conj Extent Layout))).
- split;[exact Call|split;[exact Map|split;[exact Arenas|]]].
split;[exact Room|split;[exact Ws|split;[exact Installed|split;[exact LocalRoot|split;[exact MapPost|]]]]].
split;[reflexivity|split;[reflexivity|split;[exact Suffix|]]].
exact(conj(f_equal(@memory _ _)Exit)(f_equal(@globals _ _)Exit)).
Qed.
End QbRV.

Module QanS.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbU Qaf Qbw ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Parameters.
Import Qah QbY Qjv Ql9 QbP Qaw Qae QQ QT QaM QaB Qam Qa0 Qav.
Import QU Qjr Qat QtR Qfk QnW QaL Qbc Qee.
Local Opaque evaluate Yi.
Import QAm Qdw QDR Qh2 QcE QhD Qaa.
Import QaC.
Lemma YPO {F} k sh f args q root(start s t:state 64 F)ret :
reached root start(DecCall k sh f args q)s ->
evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt val z last,
extra.OPT_MMAP(eval s)args=Some vs /\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last) /\ t=YcP s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
assert(Entry:entry_call s f args b ls rt)by(exists vs;auto).
eexists vs,b,ls,rt,_,z,last;split;[reflexivity|];split;[exact L|].
split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|exact(conj Tail eq_refl)].
Qed.
Lemma YjC9 {F} (s t:state 64 F)key size tail hp ret:
code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
key<>strlit "mark" ->size<dimword 64 ->evaluate(Ybux key size tail,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F),reached(Ybux key size tail)s tail u /\evaluate(tail,u)=(Some(panSem.Return ret),last) /\
code u=Yi /\Ya u(strlit "mark")hp /\Ya u key hp /\
memory u=memory s /\globals u=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w size))) /\
w2n hp+size<=w2n(Yaa hp(n2w size)) /\w2n(Yaa hp(n2w size))<=w2n Yy /\
(forall k,k<>key ->k<>strlit "mark" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
globals t=globals last /\memory t=memory last /\memaddrs u=memaddrs s.
Proof.
intros C Hp Hi Ne Fit E.
destruct(YPO _ _ _ _ _ _ _ _ _ _(reached_root _ s)E)as(v0 & p0 & ls0 & sh0 & mark & z0 & t0 & _ & L0 & _ & Mark & R0 & E0 & ->).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YM5 L0)as ->.
destruct(Yly(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in * end.
destruct(YPO _ _ _ _ _ _ _ _ _ _ R0 E0)as(vs & p1 & ls1 & sh1 & tmp & z1 & t1 & [= <-] & L1 & _ & Allocate & R1 & E1 & ->).
unfold lookup_code in L1;rewrite(C:code m=Yi),Yet in L1;destruct(_ && _)%bool in L1;[injection L1 as <- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?a)=_=>set(alloc:=a)in * end.
assert(Bytes:Ya alloc(strlit "n")(n2w size))by(unfold alloc,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdK alloc z1 _ tmp C Bytes Allocate)as(base & At & Room & Lim & -> & Mem & Gl).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as <-.
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
lazymatch type of E1 with evaluate(_,?st)=_=>exists st,t1 end;split;[exact R1|];split;[exact E1|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C)|]].
unfold Ya,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence.
assert(Domain:memaddrs z1=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Allocate)).
do 8(split;[first[reflexivity|assumption|intros k N1 N2;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence]|]);split;[reflexivity|exact Domain].
Qed.
End QanS.

Module Qb13.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaZK Qa0T QbD QJ Qaf QaM Qac QmM QpH Q1f Qat QU QN QT QaB QanS QaD0 QsL Qaw Qae QQ.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition witness_root_body:=Yh guestFn_decode_witness_to_mpt.
Local Definition YemI:=Yh guestFn__decode_witness_node.

Definition YcdZ:prog 64:=
match witness_root_body with
|DecCall _ _ _ _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ q))))=>q
|_=>Skip end.

Local Lemma YkNg {F}(s t:state 64 F)g tail v:
v<>ValWord(n2w 0) ->
evaluate(Seq(If g(panLang.Return(Const(n2w 0)))panLang.Skip)tail,s)=
(Some(panSem.Return v),t) ->
evaluate(If g(panLang.Return(Const(n2w 0)))panLang.Skip,s)=(None,s) /\
evaluate(tail,s)=(Some(panSem.Return v),t).
Proof.
intros Nonzero Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(If _ _ _))in Run|-*;cbn[evaluate_body]in Run|-*.
destruct(eval s g)as[[[test]| |]|];try discriminate Run.
destruct(negb _).
- rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run.
destruct(_<=?_)in Run;[injection Run as Eq _;congruence|discriminate Run].
- rewrite(evaluate_eqn panLang.Skip)in Run|-*;auto.
Qed.

Local Example decode_root_lookup_names:
FLOOKUP Yi(strlit "memeq")=
Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],
(Yh guestFn_memeq,One)) /\
FLOOKUP Yi(strlit "nodedb_lookup")=
Some([(strlit "db",One);(strlit "hash",One)],
(Yh guestFn_nodedb_lookup,Comb[One;One;One])) /\
FLOOKUP Yi(strlit "_decode_witness_node")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],(YemI,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.

Theorem YgWp {F}(s t:state 64 F)db hash arr count lo hi ret:
code s=Yi ->Ya s(strlit "db")db ->Ya s(strlit "root_hash")hash ->
YcdY s db arr count lo hi ->
evaluate(witness_root_body,s)=(Some(panSem.Return ret),t) ->ret<>ValWord(n2w 0) ->
exists en final p n child(post closed:state 64 F),
reached witness_root_body s YemI en /\
Ya en(strlit "db")db /\Ya en(strlit "p")p /\Ya en(strlit "n")n /\
lo<=w2n p /\w2n p+w2n n<=hi /\
evaluate(YemI,en)=(Some(panSem.Return child),final) /\
(forall hp fp sp,mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
QsL.framed s en hp fp sp) /\
FLOOKUP(locals post)(strlit "nd")=Some child /\Ya post(strlit "root_hash")hash /\
code post=Yi /\memory post=memory final /\globals post=globals final /\
evaluate(YcdZ,post)=(Some(panSem.Return ret),closed) /\
memory t=memory closed /\globals t=globals closed.
Proof.
intros C DB H Owned Run Nonzero.
destruct(decode_root_lookup_names)as(EqualDecl & LookupDecl & DecodeDecl).
destruct(YPO _ _ _ _ _ _ _ _ _ _(reached_root witness_root_body s)Run)
as(args & body & ls & shape & eq & compared & last & _ & Found & _ & Compare & AtComp & Rest & ExitCompare).
unfold lookup_code in Found;rewrite C,EqualDecl in Found.
destruct(_ && _)%bool;[injection Found as <- <- <-|discriminate Found].
lazymatch type of Compare with evaluate(_,?st)=_ =>
pose proof(YZc st compared _ C Compare)as Frame end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(comp:=st)in * end.
assert(Ccomp:code comp=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Compare)C).
destruct(YkNg comp last _ _ _ Nonzero Rest)as(Skip & Query).
assert(DbComp:Ya comp(strlit "db")db)
by(unfold comp,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact DB).
assert(Hcomp:Ya comp(strlit "root_hash")hash)
by(unfold comp,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H).
lazymatch type of Rest with evaluate(Seq ?a ?b,_)=_ =>
pose proof(reached_child _ _ _ _ _ _ AtComp(seq_right_run a b comp comp Skip))as AtQuery
end.
destruct(YPO _ _ _ _ _ _ _ _ _ _ AtQuery Query)
as(vs & qb & qls & qsh & result & found & final & Args & Look & _ & Read & AtNear & Tail & ExitQuery).
cbn[extra.OPT_MMAP eval]in Args;rewrite DbComp,Hcomp in Args;injection Args as <-.
rewrite Ccomp in Look;pose proof Look as LookupFrame.
unfold lookup_code in Look;rewrite LookupDecl in Look.
destruct(_ && _)%bool;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Read with evaluate(_,?st)=_=>set(entry:=st)in * end.
destruct(Yhqu entry found result Read)as[Miss|(vp & vn & Hit)].
{ subst result.
lazymatch type of Tail with evaluate(Seq(If ?g ?ok _)_,?st)=_ =>
set(at_guard:=st)in *;
assert(Yes:eval at_guard g=Some(ValWord(n2w 1)))by
(unfold at_guard;cbn[eval set_var set_locals locals YW1];rewrite FLOOKUP_UPDATE;reflexivity);
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail;
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail;rewrite Yes in Tail;
destruct(evaluate(ok,at_guard))as[[out|]done]eqn:Fail
end.
all:assert(Cguard:code at_guard=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)Ccomp).
- injection Tail as CodeFail _;subst out;exfalso;exact(Y8e _ _ _ _ Cguard Fail I).
- exfalso;exact(Y8e _ _ _ _ Cguard Fail I). }
subst result.
lazymatch type of Tail with evaluate(_,?st)=_=>set(near_decode:=st)in * end.
assert(Cnear:code near_decode=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)Ccomp).
lazymatch type of Tail with evaluate(Seq(If ?g ?ok panLang.Skip) ?q,near_decode)=_ =>
destruct(YaB(If g ok panLang.Skip)q near_decode final ret eq_refl Tail)
as(guarded & Guard & Decode);
pose proof(YMq g _ near_decode guarded Cnear Guard)as Same;
subst guarded;
pose proof(reached_child _ _ _ _ _ _ AtNear
(seq_right_run(If g ok panLang.Skip)q near_decode near_decode Guard))as DecoderCall
end.
destruct(YPO _ _ _ _ _ _ _ _ _ _ DecoderCall Decode)
as(vs & dbd & dls & dsh & child & decoded & wrapper_tail & DArgs & DLook & AtDecode & DRun & _ & After & ExitDecode).
assert(R:FLOOKUP(locals near_decode)(strlit "r")=Some(panSem.RStruct[ValWord(n2w 1);vp;vn]))
by(unfold near_decode;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(DbNear:Ya near_decode(strlit "db")db)
by(unfold near_decode,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact DbComp).
cbn[extra.OPT_MMAP eval]in DArgs;rewrite DbNear,R in DArgs;injection DArgs as <-.
unfold lookup_code in DLook;rewrite Cnear,DecodeDecl in DLook.
destruct(_ && _)%bool eqn:Shape in DLook;[injection DLook as <- <- <-|discriminate DLook].
apply Bool.andb_true_iff in Shape as[_ Shape];apply bool_decide_spec in Shape.
assert(Shapes:shape_of vp=One /\shape_of vn=One).
{ inversion Shape as[|a b xs ys _ Next];subst.
inversion Next as[|c d cs ds P Last];subst.
inversion Last as[|e h es hs N _];split;symmetry;assumption. }
destruct(Ye4 vp(proj1 Shapes))as(p & ->).
destruct(Ye4 vn(proj2 Shapes))as(n & ->).
assert(Rows: YcdY entry db arr count lo hi).
{ change(YcdY(Yl entry)db arr count lo hi).
change(Yl compared=Yl s)in Frame.
change(YcdY(Yl compared)db arr count lo hi).
rewrite Frame;exact Owned. }
destruct(YgWl entry found db hash arr count lo hi p n Ccomp
eq_refl eq_refl Rows Read)as(_ & _ & _ & Bounds).
lazymatch type of DRun with evaluate(_,?st)=_=>set(en:=st)in * end.
lazymatch type of After with evaluate(_,?st)=_=>set(post:=st)in * end.
assert(Orig:Yl entry=Yl s)
by(change(Yl compared=Yl s);exact Frame).
assert(EntryFrame:forall hp fp sp,mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
QsL.framed s en hp fp sp).
{ intros hp fp sp Map Arena Order.
pose proof(f_equal(@memory _ _)Orig)as Mem;change(memory entry=memory s)in Mem.
pose proof(f_equal(@globals _ _)Orig)as G;change(globals entry=globals s)in G.
pose proof(f_equal(@memaddrs _ _)Orig)as Dom;change(memaddrs entry=memaddrs s)in Dom.
pose proof(f_equal(@be _ _)Orig)as Endian;change(be entry=be s)in Endian.
assert(E:QsL.framed s entry hp fp sp).
{ split;[exact(conj Ccomp(eq_trans Dom(proj2 Map)))|split;[exact Order|]].
split;[unfold YaL;rewrite G;exact Arena|].
split;[exact(conj Dom(conj Endian(fun a _=>f_equal(fun m=>m a)Mem)))|
intros a _;exact(f_equal(fun m=>m a)Mem)]. }
exact(Ya3v _ _ _ _ LookupFrame s entry found hp fp sp _ E Read). }
assert(HashPost:Ya post(strlit "root_hash")hash).
{ unfold post,near_decode,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Hcomp. }
assert(NodePost:FLOOKUP(locals post)(strlit "nd")=Some child).
{ unfold post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Cpost:code post=Yi).
{ unfold post;cbn[set_var set_locals code].
rewrite(evaluate_code_invariant _ _ _ _ DRun);exact Cnear. }
assert(Mem:memory t=memory wrapper_tail)by(rewrite ExitCompare,ExitQuery,ExitDecode;reflexivity).
assert(Glob:globals t=globals wrapper_tail)by(rewrite ExitCompare,ExitQuery,ExitDecode;reflexivity).
exists en,decoded,p,n,child,post,wrapper_tail;split;[exact AtDecode|].
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
split;[tauto|split;[tauto|split;[exact DRun|split;[exact EntryFrame|]]]].
exact(conj NodePost(conj HashPost(conj Cpost(conj eq_refl(conj eq_refl(conj After(conj Mem Glob))))))).
Qed.
End Qb13.

Module QbRW.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbRT QbbS QbWx Quu QbCk QbqD QaEo QaK0 QbMJ Qaon QaFw Qbho Q51 QaBv Qaw Qae Qa7 QhD QaEQ Qa32 Qay1 QbmW QaGS QaL Qtq Qm2 Qfh QwB Qnk QaDh QZ QQ Qad QT QU.

Open Scope N_scope.

Definition Yhra {F}(s:state 64 F) (hp:word 64)lo hi kinds live out:Prop:=
(exists node,out=panSem.RStruct[ValWord(n2w 0);ValWord node] /\Ygq live node) \/
(exists frame record arr,out=Yvq record /\
(frame=ExtensionFrame \/frame=BranchFrame 0) /\
w2n arr+16*YalN frame<=w2n hp /\
YaxS s record arr(YalN frame)lo hi /\
Yd5V s kinds live record frame /\YLn(memory s)record frame /\
YLV(w2n arr)(w2n arr+16*YalN frame)kinds live).

Local Lemma trie_blocks_raise hp upper kinds live:
hp<=upper ->YjG hp live kinds ->YjG upper live kinds.
Proof.
intros Grow[Fit Sep];split;[intros n In;exact(N.le_trans _ _ _(Fit n In)Grow)|exact Sep].
Qed.

Local Lemma fresh_kind_extends(hp base:word 64)kinds live kind:
YjG(w2n hp)live kinds ->w2n hp<=w2n base ->
forall node,live node ->(live node \/node=base) /\Yg6 kinds base kind node=kinds node.
Proof.
intros(Fit & _)Grow n In;split;[left;exact In|].
unfold Yg6;destruct(decide _)as[->|_];[|reflexivity].
specialize(Fit base In);destruct(kinds base);cbn[Yde]in Fit;lia.
Qed.

Theorem Yim4 {F}(s t:state 64 F)
(hp fp sp input size:word 64)lo hi kinds live out:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "p")input ->Ya s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
YnC s hp lo hi kinds live ->
evaluate(Yh guestFn__decode_step,s)=(Some(panSem.Return out),t) ->
exists next ks more,Yo t next /\w2n hp<=w2n next /\
YnC t next lo hi ks more /\
(forall n,live n ->more n /\ks n=kinds n) /\
YaLR(w2n hp)live more /\
Yhra t next lo hi ks more out.
Proof.
intros M Arena Order P N Low High Upper(Layout & Graph & Values)Run.
pose proof(YcNF s t hp fp sp input size out M Arena Order P N Run)as Keep.
pose proof(Yaxs _ _ hp _ _ Layout Graph Keep)as Structure.
pose proof(Yaxt _ _ hp lo hi _ _ Layout Values Keep)as Payload.
destruct(YfMK s t hp fp sp input size lo hi out M Arena Order
P N Low High Upper Run)
as[(Empty & End)|(count & entry & final & Map & Pointers & ArenaOrder & Size & Arr & Rows & Pe & Ne & Mem & G & Case)].
{ exists hp,kinds,live;split;[exact(proj1 End)|split;[lia|]].
split;[exact(conj Layout(conj Structure Payload))|split;[intros q Q;auto|]].
split;[intros q Q;now left|].
left;exists(n2w 0);split;[exact Empty|left;reflexivity]. }
destruct Case as[(-> & Pair)|(-> & Branch)].
- change(w2n(n2w 2:word 64))with 2 in Pointers,ArenaOrder,Size,Rows.
set(list_end:=Yaa hp(n2w 32))in *.
destruct(YePN entry final list_end fp sp hp input size out Map Pointers ArenaOrder Arr Pe Ne Pair)
as(arm & end_arm & base & path & plen & flag & MappedArm & PtrArm & OrderArm & GrowArm &
OldCells & A & Ps & Ns & Compact & GArm & MArm & Arm).
change(w2n hp+32<=w2n list_end)in Size.
assert(Available:w2n hp+32<=w2n base)by lia.
pose proof(YbhJ entry arm hp 2 list_end lo hi OldCells Size Rows)as Descs.
destruct(Yb5R arm end_arm out Arm)as[Leaf|Extension].
+ destruct(Yim8 arm end_arm base fp sp hp path plen flag input size lo hi out
MappedArm PtrArm OrderArm A Descs ltac:(pose proof(w2n_lt hp);lia)Compact Ps Ns Leaf)
as(ptr & len & Answer & Value & Length & L & H & Tag).
destruct(YbFj arm end_arm base fp sp path plen flag input size out MappedArm
PtrArm OrderArm Compact Ps Ns Leaf)as(_ & Room & Next & _ & _).
set(next:=Yaa base(n2w 64))in *.
set(ks:=Yg6 kinds base leaf_block).
set(more:=fun n=>live n \/n=base).
pose proof(YcwG(memory t)(memory t)base(w2n next)lo hi kinds live leaf_block
(trie_blocks_raise(w2n hp) (w2n base)kinds live ltac:(lia)Layout)Room Structure Payload(fun _ _=>eq_refl)
ltac:(rewrite Mem,MArm;exact Tag)Logic.I
(Yf1Y(memory t)base lo hi ptr len
ltac:(rewrite Mem,MArm;exact Value)ltac:(rewrite Mem,MArm;exact Length)L H))
as(New & NewGraph & NewValue).
exists next,ks,more;split;[unfold Yo;rewrite G,GArm;exact(proj1 Next)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q[Q| ->];[now left|right;lia]|].
left;exists base;split;[exact Answer|right;right;reflexivity].
+ destruct(YgWm arm end_arm base fp sp hp input size path plen
(ValWord flag)lo hi out(proj1 MappedArm)PtrArm OrderArm A Available Ps Ns Compact Descs Extension)
as(record & Answer & Record & _).
destruct(YduJ arm end_arm base fp sp(n2w 0)[]hp input size path plen
(ValWord flag)out(proj1 MappedArm)PtrArm OrderArm eq_refl Logic.I A Ps Ns Compact Extension)
as((fresh & Ret & _ & _ & _ & End & _ & Fields & _) & _).
rewrite Answer in Ret;unfold Yvq in Ret;injection Ret as Match;subst fresh.
exists base,kinds,live.
split;[unfold Yo;rewrite G,GArm;exact(proj1 End)|split;[lia|]].
split;[exact(conj(trie_blocks_raise(w2n hp) (w2n base)kinds live ltac:(lia)Layout)(conj Structure Payload))|
split;[intros q Q;auto|]].
split;[intros q Q;now left|].
right;exists ExtensionFrame,record,hp;split;[exact Answer|split;[now left|split;[exact Available|]]].
split.
* unfold YaxS,YuW,descriptor in *;rewrite Mem,MArm;exact Record.
* split;[exact Logic.I|split;[rewrite Mem,MArm;exact Fields|]].
intros q Q;left;exact(proj1 Layout q Q).
- change(w2n(n2w 17:word 64))with 17 in Pointers,ArenaOrder,Size,Rows.
set(base:=Yaa hp(n2w 272))in *.
change(w2n hp+272<=w2n base)in Size.
destruct(YgWk entry final base fp sp hp input size lo hi out
Map Pointers ArenaOrder Arr Size Pe Ne Rows Branch)as(record & Answer & Record & Link & Tag & Zeros).
destruct(YemF entry final base fp sp(n2w 0)[]hp input size out Map Pointers
ArenaOrder eq_refl Logic.I Arr Pe Ne Branch)as((fresh & Ret & _ & _ & _ & End & _ & Fields & _) & _).
rewrite Answer in Ret;unfold Yvq in Ret;injection Ret as Match;subst fresh.
set(next:=Yaa base(n2w 176))in *.
assert(Room:w2n base+176<=w2n next).
{ pose proof(proj1(proj2 ArenaOrder))as B;change(w2n base<=2952790016)in B.
exact(proj1(Yb9M base 176 ltac:(change(w2n base+176+7<18446744073709551616);lia))). }
assert(NextEdges:YGP(fun n=>live n \/n=base)branch_block(memory t)base).
{ intros j J;left;unfold YmR,slot_address.
rewrite Mem;replace(32+j*8)with(8*(4+j))by lia;rewrite Zeros by lia;reflexivity. }
assert(Zero:memory t(base+n2w 168)%w=panSem.Word(n2w 0)).
{ rewrite Mem;exact(Zeros 21 ltac:(lia)). }
pose proof(YcwG(memory t)(memory t)base(w2n next)lo hi kinds live branch_block
(trie_blocks_raise(w2n hp) (w2n base)kinds live ltac:(lia)Layout)Room Structure Payload(fun _ _=>eq_refl)
ltac:(rewrite Mem;exact Tag)NextEdges(Yf1X _ _ _ _ Zero))
as(New & NewGraph & NewValue).
exists next,(Yg6 kinds base branch_block),(fun n=>live n \/n=base).
split;[unfold Yo;rewrite G;exact(proj1 End)|split;[lia|]].
split;[exact(conj New(conj NewGraph NewValue))|split;[apply(fresh_kind_extends hp base);[exact Layout|lia]|]].
split;[intros q[Q| ->];[now left|right;lia]|].
right;exists(BranchFrame 0),record,hp;split;[exact Answer|split;[now right|]].
split;[change(w2n hp+272<=w2n next);lia|].
split.
+ unfold YaxS,YuW,descriptor in *;rewrite Mem;exact Record.
+ split.
* exists base;split;[right;reflexivity|split;[unfold Yg6;destruct(decide _);congruence|rewrite Mem;exact Link]].
* split;[rewrite Mem;exact Fields|].
intros q[Q| ->].
-- left;rewrite(proj2(fresh_kind_extends hp base kinds live branch_block Layout ltac:(lia)q Q)).
exact(proj1 Layout q Q).
-- right;change(w2n hp+272<=w2n base);exact Size.
Qed.
End QbRW.

Module QbNj.
Import Base.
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
Import QbRW QaK1 Qbfx QaK0 Qa7 QaFN Qaon QaFw Q8D Qa32 QbbS QaHN Qfx Q51 QaBQ Qaw Qae QbqD QaBv QaEo Qay1 QbmW QaGS QaL QwB Qnk QaML QbhD Qad QZ QT QQ QN QU QaC QaY Qak QaUZ Quu QbCk Qbd QaF QaJ QbN QaDh.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma decode_arm_shape:
YbdC=DecCall(strlit "d") (Comb[One;One]) (strlit "_decode_step")
[Var Local(strlit "db");Var Local(strlit "cur_p");Var Local(strlit "cur_n")]decode_tail.
Proof. reflexivity. Qed.

Local Lemma decoder_step_lookup:
FLOOKUP Yi(strlit "_decode_step")=
Some([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(Yh guestFn__decode_step,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.

Local Lemma step_same_frame(m:YxR)q f g:
YLn m q f ->YLn m q g ->f=g.
Proof.
destruct f as[|i],g as[|j];cbn[YLn];try reflexivity.
- intros A(_ & B & _);rewrite A in B;discriminate B.
- intros(_ & A & _)B;rewrite A in B;discriminate B.
- intros(I & _ & A) (J & _ & B).
rewrite A in B;injection B as Eq.
rewrite !N.mod_small in Eq by
(change(dimword 64)with 18446744073709551616;lia).
now subst j.
Qed.

Local Lemma install_preserves_word {F}(s t:state 64 F)q top frame name w:
name<>YbF ->name<>strlit "slot" ->name<>Yhp ->
FLOOKUP(locals s)(strlit "d")=Some(Yvq q) ->
YLn(memory s)q frame ->w2n q+88<=dimword 64 ->
Ya s YbF top ->Ya s name w ->
evaluate(Ybs9,s)=(None,t) ->Ya t name w.
Proof.
intros Top Slot Mode D Fields Fit T0 W Run.
destruct(Ya3 _ _ _ _ Run)as(u & Link & More).
destruct(Ya3 _ _ _ _ More)as(v & PutTop & More').
destruct(Ya3 _ _ _ _ More')as(z & Select & PutMode).
destruct(Ybi _ _ _ _ Link)as(L & _).
destruct(YcU _ _ _ _ PutTop)as(value & Value & ->).
cbn[eval]in Value;rewrite L,D in Value;injection Value as <-.
set(entry:=set_var YbF(ValWord q)u)in *.
assert(T:Ya entry YbF q)by apply YaS.
assert(M:forall a,a<>q ->memory entry a=memory s a).
{ intros a Other.
unfold entry;cbn[set_var set_locals memory].
assert(Addr:eval s(Op Add[YaYt;Const(n2w 0)])=Some(ValWord q)).
{ cbn[YaYt eval extra.OPT_MMAP];rewrite D.
change(Some(ValWord(q+n2w 0)%w)=Some(ValWord q));rewrite(proj1 WORD_ADD_0);reflexivity. }
exact(proj2(proj2(YbE s u _(Var Local YbF)q top Addr T0 Link))a Other). }
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia. }
assert(Fields':YLn(memory entry)q frame).
{ destruct frame;cbn[YLn]in *;rewrite ?M by(apply Away;lia);exact Fields. }
rewrite(Yc8z entry z q frame T Fields' Select)in PutMode.
destruct(YcU _ _ _ _ PutMode)as(value & _ & ->).
apply(Yav _ Yhp value name w ltac:(congruence)).
apply(Yav _(strlit "slot") (ValWord(YaNY frame))name w ltac:(congruence)).
unfold entry;apply(Yav _ YbF(ValWord q)name w ltac:(congruence)).
unfold Ya in *;rewrite L;exact W.
Qed.

Theorem Yimo {F}(s t:state 64 F)
(hp fp sp db originals top input size:word 64)n lo hi frames kinds live:
YEq s hp fp sp top frames 1 ->
YvW s db originals n lo hi ->w2n originals+16*n<=w2n hp ->
active_witness_records s hp lo hi kinds live top frames ->
separated_record_arrays(memory s)top frames kinds live ->
YnC s hp lo hi kinds live ->
Ya s(strlit "db")db ->
Ya s(strlit "cur_p")input ->Ya s(strlit "cur_n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->hi<=w2n hp ->
evaluate(snd YmS,s)=(None,t) ->
exists next scratch top' frames' mode ks more,
w2n hp<=w2n next /\YEq t next fp scratch top' frames' mode /\
YvW t db originals n lo hi /\
active_witness_records t next lo hi ks more top' frames' /\
separated_record_arrays(memory t)top' frames' ks more /\
YnC t next lo hi ks more /\
YaLR(w2n hp)live more /\YTx s t hp /\
(forall n0,live n0 ->ks n0=kinds n0) /\
(forall k w,k<>YbF ->k<>Yhp ->k<>strlit "result" ->k<>strlit "slot" ->
Ya s k w ->Ya t k w) /\
((mode=0 /\exists child,Ya t(strlit "result")child /\Ygq more child) \/
(mode=2 /\exists f,frames'=f::frames /\
(f=ExtensionFrame \/f=BranchFrame 0) /\Ya t(strlit "slot")(YaNY f))).
Proof.
intros(M & Ptrs & Order & Top & Mode & Chain & Owners & _)Owned Size Rows Separated Forest
Db Input SizeArg Low High Cap Whole.
pose proof Whole as Run.
rewrite(YaU7 s Mode),decode_arm_shape in Run.
destruct(Yhj _ _ _ _ _ _ _ Run)as(args & pc & ls & rt & val & z & u & Args & L & Call & Tail & Exit).
rewrite(proj1 M)in L.
destruct(YbFk _ _ _ _(dec_clock s)z hp fp sp top frames val L M Ptrs Order Chain Owners Call)
as(next & Grow & Post).
cbn[extra.OPT_MMAP eval]in Args;rewrite Db,Input,SizeArg in Args;injection Args as <-.
unfold lookup_code in L;rewrite decoder_step_lookup in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(callee:=set_locals _(dec_clock s))in Call.
assert(P:Ya callee(strlit "p")input).
{ change(FLOOKUP(FEMPTY |+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "p")=Some(ValWord input)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(N:Ya callee(strlit "n")size).
{ change(FLOOKUP(FEMPTY |+ (strlit "db",ValWord db) |+ (strlit "p",ValWord input)
|+ (strlit "n",ValWord size))(strlit "n")=Some(ValWord size)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(KeepOld:forall a,w2n a+8<=w2n hp ->memory z a=memory s a)
by(exact(YcNF callee z hp fp sp input size val M Ptrs Order P N Call)).
destruct(Yim4 callee z hp fp sp input size lo hi kinds live val
M Ptrs Order P N Low High Cap Forest Call)
as(forest_heap & ks & more & Heap & _ & (Blocks & Graph & Values) & Extends & NewAbove & Fields).
destruct(YbXl s t hp fp sp top frames M Ptrs Order Top Mode Chain Owners Whole)
as(ScratchKeep & _).
assert(KeepRecords:forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a).
{ intros a A;apply ScratchKeep.
pose proof(Ya1N top frames(memory s)(w2n sp)scratchEnd a
Chain ltac:(vm_compute;discriminate)A);lia. }
assert(Map:mapped t)by exact(YP _ _ _ _ Whole M).
destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Endian & _).
set(entry:=set_var(strlit "d")val(set_locals(locals s)z))in *.
assert(D:FLOOKUP(locals entry)(strlit "d")=Some val)
by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(EntryWord:forall k w,k<>strlit "d" ->Ya s k w ->Ya entry k w).
{ intros k w Diff W;unfold entry;apply Yav;[congruence|exact W]. }
assert(T:Ya entry YbF top)by exact(EntryWord YbF top ltac:(discriminate)Top).
assert(Leave:forall k w,k<>strlit "d" ->Ya u k w ->Ya t k w).
{ intros k w Diff W;rewrite Exit;apply YcI;[congruence|exact W]. }
match goal with |- ?goal => assert(Finish:forall scratch new_top new_frames mode,
YaL t next fp scratch ->YbK next fp scratch ->
Yo z next ->
witness_chain(memory t)(w2n scratch)scratchEnd new_top new_frames ->
branch_owners(memory t)new_top new_frames(w2n next) ->
Ya t YbF new_top ->Ya t Yhp(n2w mode) ->
YeGa t next new_frames mode ->
(forall a,w2n a+8<=w2n next ->memory t a=memory z a) ->
active_witness_records t next lo hi ks more top frames /\
separated_record_arrays(memory t)top frames ks more /\
(active_witness_records t next lo hi ks more new_top new_frames ->
separated_record_arrays(memory t)new_top new_frames ks more ->
(forall k w,k<>YbF ->k<>Yhp ->k<>strlit "result" ->k<>strlit "slot" ->
Ya s k w ->Ya t k w) ->
((mode=0 /\exists child,Ya t(strlit "result")child /\Ygq more child) \/
(mode=2 /\exists f,new_frames=f::frames /\
(f=ExtensionFrame \/f=BranchFrame 0) /\Ya t(strlit "slot")(YaNY f))) ->
goal))end.
{ intros q top' frames' mode Arena Order' Pointer Chain' Owners' Top' Mode' Ready Keep.
assert(HeapEq:forest_heap=next).
{ unfold Yo in Heap,Pointer;rewrite Pointer in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Fits;rewrite Keep by lia;exact(KeepOld a Fits). }
split;[exact(YbiB s t hp next lo hi kinds live ks more
top frames Rows Grow Extends Old KeepRecords)|].
split;[exact(YctA s t hp lo hi kinds live ks more
top frames Rows Separated NewAbove(fun n0 H=>proj2(Extends n0 H))KeepRecords)|].
intros Active Sep Locals Choice.
exists next,q,top',frames',mode,ks,more;split;[exact Grow|].
split;[exact(conj Map(conj Arena(conj Order'(conj Top'(conj Mode'(conj Chain'(conj Owners' Ready)))))))|].
split.
- refine(Ya6Z s t db originals n lo hi hp Owned(proj1 Ptrs)
_ Dom Endian _ _).
+ exists next;split;[exact(proj1 Arena)|split;[exact Grow|exact(proj1(proj2 Order'))]].
+ intros a _ Fits;exact(Old a Fits).
+ refine(YaAO s t originals hp n lo hi Size
(proj2(YaI0 s db originals n lo hi Owned))_).
intros a _ Fits;exact(Old a Fits).
- split;[exact Active|split;[exact Sep|]].
split;[|exact(conj NewAbove(conj Old(conj(fun n0 H=>proj2(Extends n0 H))(conj Locals Choice))))].
exact(conj Blocks(conj(Yaxs _ _ next _ _ Blocks Graph Keep)
(Yaxt _ _ next lo hi _ _ Blocks Values Keep))). }
match goal with |- ?goal =>
assert(ReturnChild:forall child,val=panSem.RStruct[ValWord(n2w 0);ValWord child] ->
w2n child+32<=w2n next ->YaL z next fp sp ->YbK next fp sp ->
witness_chain(memory z)(w2n sp)scratchEnd top frames ->
branch_owners(memory z)top frames(w2n next) ->goal)
end.
{ intros child Answer Fit Arena Ord Ch Own;rewrite Answer in D.
pose proof(YaTU entry u child D Tail)as U.
assert(Mem:memory t=memory z)by(rewrite Exit,U;reflexivity).
assert(End:YaL t next fp sp)by(rewrite Exit,U;exact Arena).
assert(Child:Ya t(strlit "result")child).
{ apply Leave;[discriminate|rewrite U].
apply(Yav _ Yhp(ValWord(n2w 0)) (strlit "result")child
ltac:(discriminate));apply YaS. }
assert(Result:Ygq more child).
{ destruct Fields as[(child' & Ans & In)|(f & rec & arr & Ans & _)];
rewrite Answer in Ans;[injection Ans as <-;exact In|unfold Yvq in Ans;discriminate Ans]. }
assert(Top':Ya t YbF top).
{ apply Leave;[discriminate|rewrite U].
apply(Yav _ Yhp(ValWord(n2w 0))YbF top ltac:(discriminate)).
apply(Yav _(strlit "result") (ValWord child)YbF top ltac:(discriminate));exact T. }
assert(Mode':Ya t Yhp(n2w 0))
by(apply Leave;[discriminate|rewrite U;apply YaS]).
destruct(Finish sp top frames 0 End Ord(proj1 Arena)
ltac:(rewrite Mem;exact Ch)ltac:(rewrite Mem;exact Own)Top' Mode'
ltac:(right;left;split;[reflexivity|exists child;auto]) (fun a _=>f_equal(fun m=>m a)Mem))
as(Active & Sep & Finish').
apply Finish';[exact Active|exact Sep| |left;split;[reflexivity|exists child;auto]].
intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
- rewrite Exit;unfold Ya,YcP,res_var;cbn[set_locals locals].
unfold Ya in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
- apply Leave;[exact Diff|rewrite U].
apply(Yav _ Yhp(ValWord(n2w 0))k w ltac:(congruence)).
apply(Yav _(strlit "result") (ValWord child)k w ltac:(congruence)).
exact(EntryWord k w Diff W). }
destruct Post as[(V & Arena & Ord & Ch & Own)|
[(child & V & Fit & Arena & Ord & Ch & Own)|(f & (q & V & NZ & Floor & Room & Arena & Ord & PhysicalFields & Ch) & Owner)]].
- apply(ReturnChild(n2w 0)V);try assumption.
change(32<=w2n next);pose proof(proj1 Ord)as Lower;change(2701131776<=w2n next)in Lower;lia.
- apply(ReturnChild child V);try assumption;lia.
- destruct Fields as[(child & Ans & _)|(frame & record & arr & Ans & Fresh & Extent & Desc & Branch & Frame & SepNew)].
{ rewrite V in Ans;unfold Yvq in Ans;discriminate Ans. }
rewrite V in Ans;unfold Yvq in Ans;injection Ans as Same;subst record.
pose proof(step_same_frame(memory z)q f frame PhysicalFields Frame)as FrameEq;subst frame.
destruct Owner as(record & Ans & Own & OldOwn).
rewrite V in Ans;unfold Yvq in Ans;injection Ans as Same;subst record.
assert(HeapEq:forest_heap=next).
{ unfold Yo in Heap;rewrite(proj1 Arena)in Heap;injection Heap as Eq;symmetry;exact Eq. }
subst forest_heap.
rewrite V in D.
pose proof(Ybju entry u q D Tail)as Install.
assert(Lim:w2n sp<=scratchEnd)by(destruct Order as(_ & _ & _ & _ & B & _);exact B).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(Ybge entry u(ValWord(n2w 1))q top(w2n fp)(w2n sp)scratchEnd
frames f D T NZ Floor Room Lim Ceiling PhysicalFields Ch Install)
as(Ch' & Top' & Mode' & Slot & G & _).
pose proof(YcUz entry u(ValWord(n2w 1))q top
(w2n sp)scratchEnd frames f(w2n next)D T NZ Room Lim Ceiling PhysicalFields Own Ch OldOwn Install)
as Own'.
destruct(YcpO entry u(ValWord(n2w 1))q top D T Install)as(Link & Kept).
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory t a=memory z a).
{ intros a Fits;rewrite Exit;apply Kept.
intros ->;destruct Ord as(_ & B & A & C & _);lia. }
assert(End:YaL t next fp q).
{ rewrite Exit;change(YaL u next fp q);unfold YaL;rewrite G;exact Arena. }
assert(TopFinal:Ya t YbF q)by exact(Leave YbF q ltac:(discriminate)Top').
assert(MdFinal:Ya t Yhp(n2w 2))by exact(Leave Yhp(n2w 2)ltac:(discriminate)Mode').
assert(SlotFinal:Ya t(strlit "slot")(YaNY f))
by exact(Leave(strlit "slot") (YaNY f)ltac:(discriminate)Slot).
destruct(Finish q q(f::frames)2 End Ord(proj1 Arena)
ltac:(rewrite Exit;exact Ch')ltac:(rewrite Exit;exact Own')TopFinal MdFinal
ltac:(left;split;[reflexivity|discriminate])KeepNew)as(Old & SepOld & Finish').
assert(Away:forall i,0<i<88 ->(q+n2w i)%w<>q).
{ intros i Small Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by lia;lia. }
apply Finish'.
+ change(exists a prev,w2n a+16*YalN f<=w2n next /\
YaxS t q a(YalN f)lo hi /\
Yd5V t ks more q f /\memory t q=panSem.Word prev /\
active_witness_records t next lo hi ks more prev frames).
exists arr,top;split;[exact Extent|].
split.
* destruct Desc as(A & B);split.
-- rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact A.
--
exact(YbhJ z t arr(YalN f)next lo hi KeepNew Extent B).
* split.
-- destruct f;[exact Logic.I|].
destruct Branch as(br & In & K & Field);exists br;split;[exact In|split;[exact K|]].
rewrite Exit;change(memory u(q+n2w 16)%w=panSem.Word br).
rewrite Kept by(apply Away;lia);exact Field.
-- split;[rewrite Exit;exact Link|exact Old].
+ exists arr,top;split.
* rewrite Exit;change(memory u(q+n2w 24)%w=panSem.Word arr).
rewrite Kept by(apply Away;lia);exact(proj1 Desc).
* split;[rewrite Exit;exact Link|exact(conj SepNew SepOld)].
+ intros k w OtherTop OtherMode OtherResult OtherSlot W.
destruct(decide(k=strlit "d"))as[->|Diff].
* rewrite Exit;unfold Ya,YcP,res_var;cbn[set_locals locals].
unfold Ya in W;rewrite W,FLOOKUP_UPDATE;reflexivity.
* apply Leave;[exact Diff|].
exact(install_preserves_word entry u q top f k w OtherTop OtherSlot OtherMode D PhysicalFields
ltac:(pose proof(w2n_lt sp);lia)T(EntryWord k w Diff W)Install).
+ right;split;[reflexivity|exists f;exact(conj eq_refl(conj Fresh SlotFinal))].
Qed.
End QbNj.

Module QbRX.
Import Base.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qaw Qat QaX QpH QaDd QsL Qauh QalL QaZK Qa0T.

Open Scope N_scope.
Local Opaque evaluate Yi.

Definition YdSp(ptr len hash:word 64):panSem.v 64:=
panSem.RStruct[ValWord(n2w 1);ValWord ptr;ValWord len;ValWord hash].

Local Example reference_database_lookup:
FLOOKUP Yi(strlit "nodedb_lookup")=
Some([(strlit "db",One);(strlit "hash",One)],
(Yh guestFn_nodedb_lookup,Comb[One;One;One])).
Proof. vm_compute;reflexivity. Qed.

Theorem YkPb {F}(s t:state 64 F)hp fp sp db arr count lo hi
input size ptr len hash:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "db")db ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->
lo<=w2n input ->w2n input+w2n size<=hi ->
(forall en,framed s en hp fp sp ->YcdY en db arr count lo hi) ->
evaluate(Yh guestFn__resolve_step,s)=
(Some(panSem.Return(YdSp ptr len hash)),t) ->
lo<=w2n ptr /\w2n ptr+w2n len<=hi.
Proof.
intros M Arena Order Db P N Low High Owned Run.
unfold Yh in Run;cbn[guestFn__resolve_step panLang.body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it & v & _ & A & ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err & u & _ & Prefix & ->).
lazymatch type of Prefix with evaluate(_,?st)=_=>set(start:=st)in * end.
destruct(YaMa _ _ _ _ start u _(proj1 M)Prefix)
as(args & pc & ls & rt & item & z & _ & Look & Read & Rest).
set(entry:=set_locals ls(dec_clock start))in *.
assert(Pre:framed s entry hp fp sp)
by(split;[exact M|split;[exact Order|split;[exact Arena|split;repeat split;intros;reflexivity]]]).
pose proof(YXO _ _ _ _ Look s entry z hp fp sp item Pre Read)as Post.
destruct(YaRj _ _ _ _ entry z item Look(proj1 M)Read)
as(tag & key & keylen & total & ->).
lazymatch type of Rest with evaluate(_,?st)=_=>set(parsed:=st)in * end.
assert(It:FLOOKUP(locals parsed)(strlit "it")=
Some(panSem.RStruct[ValWord tag;ValWord key;ValWord keylen;ValWord total]))
by(unfold parsed;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
apply Y12 in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(Y4j _ _ _ _ parsed _ _ Inline)as(a & b & c & d & _ & B & C & _ & Val & _).
unfold YdSp in Val;injection Val as _ BP CN _.
assert(Pt:Ya parsed(strlit "p")input)
by(unfold parsed,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Nt:Ya parsed(strlit "n")size)
by(unfold parsed,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
cbn[eval]in B,C;rewrite Pt in B;rewrite Nt in C;injection B as VB;injection C as VC;subst b c;injection BP as WP;injection CN as WN;subst ptr len;exact(conj Low High). }
apply Y12 in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(Y4j _ _ _ _ _ _ _ Empty)as(a & b & c & d & [= <-] & _ & _ & _ & Val & _);
discriminate Val. }
assert(Code:code parsed=Yi)by exact(proj1(proj1 Post)).
pose proof(after_mpt_guard _ _ _ parsed _ _ Code Lookup)as DBCall.
destruct(Ya8 _ _ _ _ _ _ _ _ DBCall)
as(vs & body & db_ls & db_sh & ret & looked & final & Args & DbLook & DbRun & Tail & ->).
assert(DbP:Ya parsed(strlit "db")db)
by(unfold parsed,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Db).
cbn[extra.OPT_MMAP eval]in Args;rewrite DbP,It in Args;injection Args as <-.
unfold lookup_code in DbLook;rewrite Code,reference_database_lookup in DbLook.
destruct(_ && _)%bool;[injection DbLook as <- <- <-|discriminate DbLook].
lazymatch type of DbRun with evaluate(_,?st)=_=>set(db_entry:=st)in * end.
destruct(Yhqu db_entry looked ret DbRun)as[Miss|(vp & vn & Hit)].
{ subst ret.
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,?st)=_ =>
set(current:=st)in *;
assert(Guard:eval current g=Some(ValWord(n2w 1)))by
(unfold current;cbn[eval set_var set_locals locals YW1];
rewrite FLOOKUP_UPDATE;reflexivity)
end.
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
rewrite(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail;rewrite Guard in Tail.
lazymatch type of Tail with context[evaluate(DecCall ?k ?sh ?f ?es ?body,?st)] =>
destruct(evaluate(DecCall k sh f es body,st))as[[out|]res]eqn:MissRun
end.
2:{ exfalso;eapply Y5r;[|exact MissRun];reflexivity. }
injection Tail as CodeMiss Last;rewrite CodeMiss,Last in MissRun.
destruct(Ya8 _ _ _ _ _ _ _ _ MissRun)
as(As & f & Ls & Rt & n & a & b & _ & _ & _ & End & _).
destruct(Y4j _ _ _ _ _ _ _ End)as(x & y & w & zz & [= <-] & _ & _ & _ & Val & _);
discriminate Val. }
subst ret.
apply Y12 in Tail;[|reflexivity];destruct Tail as[Missing|Found].
{ destruct(Ya8 _ _ _ _ _ _ _ _ Missing)
as(As & f & Ls & Rt & n & a & b & _ & _ & _ & End & _).
destruct(Y4j _ _ _ _ _ _ _ End)as(x & y & w & zz & [= <-] & _ & _ & _ & Val & _);
discriminate Val. }
lazymatch type of Found with evaluate(_,?st)=_=>set(current:=st)in * end.
destruct(Y4j _ _ _ _ current _ _ Found)as(a & b & c & d & _ & B' & C' & _ & Val & _).
assert(R:FLOOKUP(locals current)(strlit "r")=Some(panSem.RStruct[ValWord(n2w 1);vp;vn]))
by(unfold current;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
cbn[eval]in B',C';rewrite R in B',C';injection B' as <-;injection C' as <-.
unfold YdSp in Val;injection Val as _ Pv Nv _;subst vp vn.
assert(Keep:framed s db_entry hp fp sp)by exact Post.
destruct(YgWl db_entry looked db key arr count lo hi ptr len
Code eq_refl eq_refl(Owned _ Keep)DbRun)as(_ & _ & _ & Span).
exact Span.
Qed.
End QbRX.

Module Qcqz.
Import Base.
Import words.
Import finite_map.
Import panSem.
Import QaML QbhD QaZK QsL Qav QSS Qaw Qae Qad QaS.

Open Scope N_scope.

Theorem Ye2q {F}(orig en:state 64 F)
(hp fp sp db arr:word 64)n lo hi:
Yo orig hp ->w2n hp<=w2n Yy ->w2n arr+16*n<=w2n hp ->
YvW orig db arr n lo hi ->
QsL.framed orig en hp fp sp ->
YvW en db arr n lo hi.
Proof.
intros Hp Top Size Owner(_ & Order & Pointers & (Dom & Endian & Kept) & _).
destruct Order as(_ & Bound & Below & _).
assert(Floor:YaG(w2n hp)(globals en))by(exists hp;split;[exact(proj1 Pointers)|lia]).
apply(Ya6Z orig en db arr n lo hi hp Owner Hp Floor Dom Endian).
- intros a Above Low;apply Kept;lia.
- apply(YaAO orig en arr hp n lo hi Size
(proj2(YaI0 orig db arr n lo hi Owner))).
intros a Above BelowHp;apply Kept;lia.
Qed.
End Qcqz.

Module QbWy.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbbS QaFN Qa2F Qfx QbI7 QboV Quu QbRX Qcqz QaML Qaw Qae Qad QQ QN QT QU Qbd QaY QZ Qc2 QY QcJ QbN QaC Qg1 Qac.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Definition Ye80:exp 64:=Panop Mul[loc "slot";Const(n2w 16)].
Local Definition YdX2:=Op Add[loc "arr";Ye80].
Local Definition YdX3:=Op Add[loc "arr";Ye80;Const(n2w 8)].
Local Definition YgUr:=[loc "db";panLang.Load One YdX2;
panLang.Load One YdX3].
Local Definition YgUs:=DecCall(strlit "r")(Comb[One;One;One;One])
(strlit "_resolve_step")YgUr YbjT.

Local Lemma YkLc:YbjR=
Dec(strlit "arr")One(panLang.Load One(increment YbF(n2w 24)))YgUs.
Proof. reflexivity. Qed.

Local Lemma YleX {F}(s:state 64 F)arr j:
Ya s(strlit "arr")arr ->Ya s(strlit "slot")(n2w j) ->
eval s YdX2=Some(ValWord(Yom arr(n2w j))) /\
eval s YdX3=Some(ValWord(Yom arr(n2w j)+n2w 8)%w).
Proof.
intros A J;unfold YdX2,YdX3,Ye80.
cbn[loc eval extra.OPT_MMAP];rewrite !A,!J;unfold Yom,Ygh.
change(Some(ValWord(arr+(n2w j*n2w 16+n2w 0))%w)=Some(ValWord(arr+n2w j*n2w 16)%w) /\
Some(ValWord(arr+(n2w j*n2w 16+(n2w 8+n2w 0)))%w)=Some(ValWord((arr+n2w j*n2w 16)+n2w 8)%w)).
rewrite !(proj1 WORD_ADD_0),WORD_ADD_ASSOC;split;reflexivity.
Qed.

Theorem Ye0M {F}(s t:state 64 F)
(hp fp sp db originals record descriptors:word 64)n dcount j lo hi:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
w2n hp<=w2n Yy ->w2n originals+16*n<=w2n hp ->
YvW s db originals n lo hi ->
YaxS s record descriptors dcount lo hi ->j<dcount ->
Ya s YbF record ->Ya s(strlit "slot")(n2w j) ->Ya s(strlit "db")db ->
evaluate(YbjR,s)=(None,t) ->
exists(en mid finish:state 64 F)value input size,
Yl en=Yl s /\Ya en(strlit "db")db /\
t=YcP s(YcP(set_var(strlit "arr")(ValWord descriptors)s)finish(strlit "r"))(strlit "arr") /\
lo<=w2n input /\w2n input+w2n size<=hi /\
Ya en(strlit "p")input /\Ya en(strlit "n")size /\
evaluate(Yh guestFn__resolve_step,en)=(Some(panSem.Return value),mid) /\
evaluate(YbjT,set_var(strlit "r")value
(set_locals(locals(set_var(strlit "arr")(ValWord descriptors)s))mid))=(None,finish) /\
(forall ptr len hash,value=YdSp ptr len hash ->lo<=w2n ptr /\w2n ptr+w2n len<=hi).
Proof.
intros M Arena Order Top OldSize Owner(Descriptor & Rows)Index TopLocal Slot Db Run.
rewrite YkLc in Run.
destruct(YdH _ _ _ _ _ _ Run)as(v & u & Read & Body & ->).
destruct(Yhm _ _ _ Read)as(a & ->).
pose proof(Ym5 _ _ _ _(Ybc _ _ _ _ TopLocal)Read)as Cell.
rewrite Descriptor in Cell;injection Cell as <-.
set(entry:=set_var(strlit "arr")(ValWord descriptors)s)in *.
change(evaluate(YgUs,entry)=(None,u))in Body.
destruct(Yhj _ _ _ _ _ _ _ Body)
as(args & pc & ls & rt & value & mid & finish & Args & Look & Call & Tail & ->).
assert(DbE:Ya entry(strlit "db")db)by(apply Yav;[discriminate|exact Db]).
assert(SlotE:Ya entry(strlit "slot")(n2w j))by(apply Yav;[discriminate|exact Slot]).
destruct(YleX entry descriptors j(YaS _ _ _)SlotE)as(A & B).
cbn[YgUr extra.OPT_MMAP loc]in Args.
change(eval entry(loc "db"))with(FLOOKUP(locals entry)(strlit "db"))in Args.
rewrite DbE in Args;cbn[option.OPTION_BIND]in Args.
destruct(eval entry(panLang.Load One YdX2))as[x|]eqn:X in Args;[|discriminate Args].
destruct(eval entry(panLang.Load One YdX3))as[y|]eqn:Y in Args;[|discriminate Args].
destruct(Yhm _ _ _ X)as(input & ->).
destruct(Yhm _ _ _ Y)as(size & ->).
injection Args as <-.
pose proof(Ym5 _ _ _ _ A X)as PX.
pose proof(Ym5 _ _ _ _ B Y)as PY.
destruct(Rows j Index)as(q & n0 & Old & Span).
destruct Old as(OldP & OldN).
change(memory s(Yom descriptors(n2w j))=panSem.Word input)in PX.
change(memory s(Yom descriptors(n2w j)+n2w 8)%w=panSem.Word size)in PY.
rewrite OldP in PX;injection PX as EqP;subst q.
rewrite OldN in PY;injection PY as EqN;subst n0.
assert(Fn:FLOOKUP Yi(strlit "_resolve_step")=Some
([(strlit "db",One);(strlit "p",One);(strlit "n",One)],
(Yh guestFn__resolve_step,Comb[One;One;One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;change(code entry)with(code s)in Look.
rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;
[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(callee:=st)in * end.
destruct Span as(L & _ & H).
exists callee,mid,finish,value,input,size.
do 3(split;[reflexivity|]).
split;[exact L|split;[exact H|split;[reflexivity|split;[reflexivity|split;[exact Call|split;[exact Tail|]]]]]].
intros ptr len hash Eq;rewrite Eq in Call.
refine(YkPb callee mid hp fp sp db originals n lo hi input size ptr len hash
M Arena Order eq_refl eq_refl eq_refl L H _ Call).
intros en Framed.
apply(YaI0 en db originals n lo hi).
exact(Ye2q callee en hp fp sp db originals n lo hi
(proj1 Arena)Top OldSize Owner Framed).
Qed.
End QbWy.

Module Qdlo.
Import Base.
Import words.
Import string.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Qcgx QT QcJ Qa0T.

Open Scope N_scope.

Local Definition YjyO:exp 64:=panLang.RStruct[Const(n2w 0);Const(n2w 0);Const(n2w 0)].
Local Definition YglG:=panLang.Load One(RField 1(Var Local(strlit "r"))):exp 64.
Local Definition YglC:exp 64:=panLang.Load One(Op Add[RField 1(Var Local(strlit "r"));Const(n2w 8)]).
Local Definition YglB:exp 64:=panLang.RStruct[Const(n2w 1);YglG;YglC].

Theorem YlPf {F}(s t:state 64 F)out:
evaluate(Yh guestFn_nodedb_lookup,s)=(Some(panSem.Return out),t) ->
out=YW1(n2w 0)(n2w 0)(n2w 0) \/
exists p n,out=YW1(n2w 1)p n.
Proof.
intro Run.
destruct(YdPf(Yh guestFn_nodedb_lookup)s t out eq_refl Run)
as(e & entry & In & _ & Return).
change(List.In e[YjyO;YglB])in In.
destruct In as[<-|[<-|[]]].
- left;injection Return as <-;reflexivity.
- right;unfold YglB in Return;cbn[eval extra.OPT_MMAP]in Return.
destruct(eval entry YglG)as[a|]eqn:A in Return;[|discriminate Return].
destruct(eval entry YglC)as[b|]eqn:B in Return;[|discriminate Return].
destruct(Yhm _ _ _ A)as(p & ->).
destruct(Yhm _ _ _ B)as(n & ->).
exists p,n;injection Return as <-;reflexivity.
Qed.
End Qdlo.

Module QbWz.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdlo QpH QaDd Qa0T QaX Qat QT QN QU Qbd QaY QZ Qc2 Qauh Q75.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Lemma Yjwc {F}(s t entry:state 64 F)answer:
evaluate(Yh guestFn_nodedb_lookup,s)=(Some(panSem.Return answer),t) ->
FLOOKUP(locals entry)(strlit "r")=Some answer ->
exists p n,eval entry(RField 1(loc "r"))=Some(ValWord p) /\
eval entry(RField 2(loc "r"))=Some(ValWord n).
Proof.
intros Run Binding.
destruct(YlPf s t answer Run)as[->|(p & n & ->)].
- exists(n2w 0),(n2w 0);cbn[eval loc];rewrite Binding;split;reflexivity.
- exists p,n;cbn[eval loc];rewrite Binding;split;reflexivity.
Qed.

Theorem Ye0L {F}(s t:state 64 F)input size(p n:panSem.v 64)hash:
code s=Yi ->Ya s(strlit "p")input ->Ya s(strlit "n")size ->
evaluate(Yh guestFn__resolve_step,s)=
(Some(panSem.Return(panSem.RStruct[ValWord(n2w 1);p;n;ValWord hash])),t) ->
exists ptr len,p=ValWord ptr /\n=ValWord len.
Proof.
intros C P N Run.
unfold Yh in Run;cbn[guestFn__resolve_step panLang.body]in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(it & v & _ & A & ->).
destruct(returned_decl _ _ _ _ _ _ _ A)as(err & u & _ & Prefix & ->).
lazymatch type of Prefix with evaluate(_,?st)=_=>set(start:=st)in * end.
destruct(YaMa _ _ _ _ start u _ C Prefix)
as(args & pc & ls & rt & item & z & _ & Look & Read & Rest).
lazymatch type of Rest with evaluate(_,?st)=_=>set(parsed:=st)in * end.
apply Y12 in Rest;[|reflexivity];destruct Rest as[Bytes|Inline].
2:{ destruct(Y4j _ _ _ _ parsed _ _ Inline)as(a & b & c & d & _ & B & L & _ & Val & _).
assert(Pt:Ya parsed(strlit "p")input)
by(unfold parsed,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact P).
assert(Nt:Ya parsed(strlit "n")size)
by(unfold parsed,start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N).
cbn[eval]in B,L;rewrite Pt in B;rewrite Nt in L;injection B as <-;injection L as <-.
injection Val as _ BP NL _;exists input,size;split;congruence. }
apply Y12 in Bytes;[|reflexivity];destruct Bytes as[Empty|Lookup].
{ destruct(Y4j _ _ _ _ _ _ _ Empty)as(a & b & c & d & [= <-] & _ & _ & _ & Value & _).
discriminate Value. }
assert(Code:code parsed=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)C).
pose proof(after_mpt_guard _ _ _ parsed _ _ Code Lookup)as DbCall.
destruct(Ya8 _ _ _ _ _ _ _ _ DbCall)
as(vs & body & db_ls & db_sh & answer & looked & final & _ & DbLook & DbRun & Tail & ->).
assert(Fn:FLOOKUP Yi(strlit "nodedb_lookup")=Some
([(strlit "db",One);(strlit "hash",One)],(Yh guestFn_nodedb_lookup,Comb[One;One;One])))
by(vm_compute;reflexivity).
unfold lookup_code in DbLook;rewrite Code,Fn in DbLook.
destruct(_ && _)%bool in DbLook;[injection DbLook as <- <- <-|discriminate DbLook].
apply Y12 in Tail;[|reflexivity];destruct Tail as[Missing|Found].
{ destruct(Ya8 _ _ _ _ _ _ _ _ Missing)
as(As & f & Ls & Rt & n0 & a & b & _ & _ & _ & End & _).
destruct(Y4j _ _ _ _ _ _ _ End)as(x & y & w & zz & [= <-] & _ & _ & _ & Val & _).
discriminate Val. }
lazymatch type of Found with evaluate(_,?st)=_=>set(current:=st)in * end.
destruct(Y4j _ _ _ _ current _ _ Found)as(a & b & c & d & _ & B & L & _ & Val & _).
assert(Binding:FLOOKUP(locals current)(strlit "r")=Some answer)
by(unfold current;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yjwc _ _ current answer DbRun Binding)as(ptr & len & R & W).
change(eval current(RField 1(loc "r"))=Some b)in B.
change(eval current(RField 2(loc "r"))=Some c)in L.
rewrite R in B;rewrite W in L;injection B as <-;injection L as <-.
injection Val as _ BP NL _;exists ptr,len;split;congruence.
Qed.
End QbWz.

Module QbyP.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QbWy QbWz QbRX Qay1 QbqE QaDd QaFN Qa2F Qa32 QbbS QaML QbhD QaZK Qfx Q51 Q8D Qaw Qae Qad QQ QaL QaGS QwB Qnk QbmW QN QT QU Qbd QaY QZ Qc2 QaC Qac QSS Qav QaUZ QaDh QaP.

Open Scope N_scope.
Local Opaque evaluate Yi.

Definition Ya1r(frame:witness_frame):N:=
match frame with ExtensionFrame=>1|BranchFrame i=>i end.

Definition Yd5R {F}(s:state 64 F)lo hi live descends :=
if descends:bool then exists p n,Ya s(strlit "cur_p")p /\Ya s(strlit "cur_n")n /\
lo<=w2n p /\w2n p+w2n n<=hi
else exists child,Ya s(strlit "result")child /\Ygq live child.

Theorem YkLd {F}(s t:state 64 F)
(hp fp sp db originals top:word 64)n lo hi frame rest kinds live:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
YvW s db originals n lo hi ->w2n originals+16*n<=w2n hp ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays(memory s)top(frame::rest)kinds live ->
YnC s hp lo hi kinds live ->
Ya s YbF top ->Ya s Yhp(n2w 2) ->Ya s(strlit "db")db ->
Ya s(strlit "slot")(n2w(Ya1r frame)) ->
evaluate(snd YmS,s)=(None,t) ->
exists next ks more descends,w2n hp<=w2n next /\
YaL t next fp sp /\YbK next fp sp /\
Ya t YbF top /\Ya t Yhp(n2w(YbjS descends)) /\
witness_chain(memory t)(w2n sp)scratchEnd top(frame::rest) /\
active_witness_records t next lo hi ks more top(frame::rest) /\
separated_record_arrays(memory t)top(frame::rest)ks more /\
YvW t db originals n lo hi /\
YnC t next lo hi ks more /\Yd5R t lo hi more descends /\
YaLR(w2n hp)live more /\YTx s t hp /\(forall n0,live n0 ->ks n0=kinds n0) /\
Ya t(strlit "db")db /\(forall v,Ya s go_key v ->Ya t go_key v).
Proof.
intros M Arena Order Db DbSize Chain Records Separated Forest Top Mode DbLocal Slot Run.
pose proof Run as Whole.
rewrite(YbYs s Mode)in Run.
assert(HpRange:w2n hp<=w2n Yy)by exact(proj1(proj2 Order)).
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
pose proof Records as(rec_array & prev & _ & Descriptor & _ & _ & _).
assert(Small:Ya1r frame<YalN frame).
{ destruct frame as[|slot];[cbn;lia|].
destruct Chain as(_ & _ & _ & (Fits & _) & _);cbn;lia. }
destruct(Ye0M s t hp fp sp db originals top rec_array n
(YalN frame)(Ya1r frame)lo hi M Arena Order HpRange DbSize Db
Descriptor Small Top Slot DbLocal Run)
as(callee & mid & finish & value & input & size & Layout & DbC & Exit & InL & InH &
P & N & Call & Tail & Bounds).
set(before:=set_var(strlit "arr")(ValWord rec_array)s)in *.
set(enter:=set_var(strlit "r")value(set_locals(locals before)mid))in *.
assert(Code:code callee=Yi)by exact(eq_trans(f_equal(@code _ _)Layout)(proj1 M)).
assert(Map:mapped callee)by exact(conj Code(eq_trans(f_equal(@memaddrs _ _)Layout)(proj2 M))).
assert(Mem:memory callee=memory s)by exact(f_equal(@memory _ _)Layout).
assert(G:globals callee=globals s)by exact(f_equal(@globals _ _)Layout).
assert(Ptrs:YaL callee hp fp sp)by(unfold YaL;rewrite G;exact Arena).
destruct(Yb9a callee mid hp fp sp value Map Ptrs Order Call)
as(next & Grow & NextOrder & Next & High & Choice).
assert(T:Ya enter YbF top)
by(unfold Ya,enter,before,YbF;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top).
assert(R:FLOOKUP(locals enter)(strlit "r")=Some value)
by(unfold enter;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(ChainM:witness_chain(memory enter)(w2n sp)scratchEnd top(frame::rest)).
{ apply(YIZ _(memory s)_(w2n sp));try assumption;try lia.
intros a[Above _];change(memory mid a=memory s a);rewrite <-Mem;apply High;exact Above. }
assert(KeepMeta:forall a,a<>(top+n2w 80)%w ->memory finish a=memory mid a).
{ exact(Yc52 enter finish top value next T R Choice Tail). }
assert(TopAddr:w2n(top+n2w 80)%w=w2n top+80).
{ destruct Chain as(_ & Low & End & _);apply Yq;lia. }
assert(KeepNew:forall a,w2n a+8<=w2n next ->memory finish a=memory mid a).
{ intros a Below;apply KeepMeta;intros ->;rewrite TopAddr in Below.
destruct Chain as(_ & Low & _);destruct NextOrder as(_ & A & B & C & _);lia. }
destruct(Ycze callee mid hp fp sp value Map Ptrs Order Call)as(Old & _).
assert(Kept:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a Low;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepNew by lia;rewrite Old by exact Low;rewrite Mem;reflexivity. }
assert(KeptRecords:forall a,active_witness_record_cell(memory s)top(frame::rest)a ->memory t a=memory s a).
{ intros a Seat;rewrite Exit;change(memory finish a=memory s a).
rewrite KeepMeta;[|exact(YceR _ _ _ _ _ _ _ _ Chain Ceiling Seat(or_intror(or_intror eq_refl)))].
destruct(Ya1N top(frame::rest)(memory s)(w2n sp)scratchEnd a Chain Ceiling Seat)
as(Above & _);rewrite <-Mem;apply High;exact Above. }
assert(Incoming:YnC callee hp lo hi kinds live)by(unfold YnC;rewrite Mem;exact Forest).
destruct Incoming as(Blocks & Graph & Values).
assert(Outcome:exists ks more descends,YnC mid next lo hi ks more /\
(forall n0,live n0 ->more n0 /\ks n0=kinds n0) /\YaLR(w2n hp)live more /\
Ya finish YbF top /\Ya finish Yhp(n2w(YbjS descends)) /\
Yd5R finish lo hi more descends /\
globals finish=globals mid /\witness_chain(memory finish)(w2n sp)scratchEnd top(frame::rest)).
{ destruct Choice as[(child & Result & ChildBound)|(p0 & n0 & hash & Result)].
- rewrite Result in Call,R.
destruct(YkLm callee mid hp fp sp child lo hi kinds live
Map Ptrs Order Blocks Graph Values Call)
as(end_heap & ks & more & Ptr & _ & NewBlocks & NewGraph & NewValues & Live & Monotone & Growth).
pose proof(proj1 Ptr)as End;rewrite(proj1 Next)in End;injection End as <-.
destruct(YbOm false enter finish top child(n2w 0)(n2w 0)
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)
as(FinalTop & Md & Child & Global & Ch & _).
exists ks,more,false;split;[exact(conj NewBlocks(conj NewGraph NewValues))|].
split;[exact Monotone|split;[exact Growth|]].
split;[exact FinalTop|split;[exact Md|split;[exists child;auto|auto]]].
- rewrite Result in Call.
destruct(Ye0L callee mid input size p0 n0 hash Code P N Call)
as(ptr & len & -> & ->).
destruct(Bounds ptr len hash Result)as(L & H).
rewrite Result in R.
destruct(YbOm true enter finish top ptr len hash
(w2n sp)scratchEnd frame rest 0 T R Ceiling ChainM Tail)
as(FinalTop & Md & (CurP & CurN) & Global & Ch & _).
exists kinds,live,true;split.
+ split.
* destruct Blocks as(Fit & Disjoint);split;[intros q In;specialize(Fit q In);lia|exact Disjoint].
* exact(conj(Yaxs _ _ hp _ _ Blocks Graph Old)
(Yaxt _ _ hp lo hi _ _ Blocks Values Old)).
+ split;[intros q In;exact(conj In eq_refl)|split;[intros q In;now left|]].
split;[exact FinalTop|split;[exact Md|split;[exists ptr,len;auto|auto]]]. }
destruct Outcome as(ks & more & descends & (LayoutMid & GraphMid & ValuesMid) &
Extends & NewAbove & FinalTop & Md & Payload & Global & Ch).
assert(Final:forall key w,key<>strlit "r" ->key<>strlit "arr" ->
Ya finish key w ->Ya t key w).
{ intros key w Diff Arr W;rewrite Exit;apply YcI;[congruence|apply YcI;[congruence|exact W]]. }
assert(NextT:YaL t next fp sp).
{ rewrite Exit;change(YaL finish next fp sp);unfold YaL;rewrite Global;exact Next. }
assert(Owned:YvW t db originals n lo hi).
{ destruct(evaluate_invariants _ _ _ _ Whole)as(Dom & _ & Endian & _).
refine(Ya6Z s t db originals n lo hi hp Db(proj1 Arena)
_ Dom Endian _ _).
- exists next;split;[exact(proj1 NextT)|split;[exact Grow|exact(proj1(proj2 NextOrder))]].
- intros a Above Low;exact(Kept a Low).
- apply(YaAO s t originals hp n lo hi DbSize
(proj2(YaI0 s db originals n lo hi Db))).
intros a Above Low;exact(Kept a Low). }
exists next,ks,more,descends;split;[exact Grow|split;[exact NextT|split;[exact NextOrder|]]].
split;[apply Final;[discriminate|discriminate|exact FinalTop]|].
split;[apply Final;[discriminate|discriminate|exact Md]|].
split;[rewrite Exit;exact Ch|].
split;[exact(YbiB s t hp next lo hi kinds live ks more
top(frame::rest)Records Grow Extends Kept KeptRecords)|].
split;[exact(YctA s t hp lo hi kinds live ks more top(frame::rest)
Records Separated NewAbove(fun j J=>proj2(Extends j J))KeptRecords)|].
split;[exact Owned|split].
- rewrite Exit;change(YnC finish next lo hi ks more);split;[exact LayoutMid|].
exact(conj(Yaxs _ _ next _ _ LayoutMid GraphMid KeepNew)
(Yaxt _ _ next lo hi _ _ LayoutMid ValuesMid KeepNew)).
- split;[|split;[exact NewAbove|split;[exact Kept|split;[intros j J;exact(proj2(Extends j J))|split]]]].
2:{ unfold Ya;rewrite(QaP.Ybl(strlit "db")YbjR eq_refl s t None Run Logic.I);exact DbLocal. }
2:{ intros v V;unfold Ya;rewrite(QaP.Ybl go_key YbjR eq_refl s t None Run Logic.I);exact V. }
destruct descends.
+ destruct Payload as(p & n0 & CurP & CurN & L & H).
exists p,n0;split;[apply Final;[discriminate|discriminate|exact CurP]|].
split;[apply Final;[discriminate|discriminate|exact CurN]|auto].
+ destruct Payload as(child & Returned & Live);exists child;split.
* apply Final;[discriminate|discriminate|exact Returned].
* exact Live.
Qed.
End QbyP.

Module QbWA.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaGS QaL Qfh QwB QZ Qtq.

Open Scope N_scope.

Local Lemma YdWp limit kinds live(a b:word 64)i j:
YjG limit live kinds ->limit<=dimword 64 ->
live a ->live b ->i+8<=Yde(kinds a) ->j+8<=Yde(kinds b) ->
(a<>b \/i<>j) ->(a+n2w i)%w<>(b+n2w j)%w.
Proof.
intros(Fit & SeparatedRanges)Limit A B FitsA FitsB Different Eq.
apply(f_equal w2n)in Eq.
pose proof(Fit a A)as Ba;pose proof(Fit b B)as Bb.
rewrite !Yq in Eq by lia.
destruct(decide(a=b))as[->|Ne];[destruct Different;[contradiction|lia]|].
destruct(SeparatedRanges a b A B Ne);lia.
Qed.

Local Lemma YhdX kinds live addr:
YaeC kinds live addr ->
exists node off,live node /\addr=(node+n2w off)%w /\
off+8<=Yde(kinds node) /\
(off=0 \/ (kinds node=extension_block /\off=48) \/
(kinds node=branch_block /\exists i,i<16 /\off=32+i*8)).
Proof.
intros(node & In & At);destruct At as[->|At].
- exists node,0;split;[exact In|split;[rewrite(proj1 WORD_ADD_0);reflexivity|]].
split;[destruct(kinds node);cbn[Yde];lia|left;reflexivity].
- destruct(kinds node)eqn:Kind;try contradiction.
+ exists node,48;split;[exact In|split;[exact At|split;[rewrite Kind;cbn[Yde];lia|]]].
right;left;split;[exact Kind|reflexivity].
+ destruct At as(i & Lt & ->).
exists node,(32+i*8);split;[exact In|split;[reflexivity|split;[rewrite Kind;cbn[Yde];lia|]]].
right;right;split;[exact Kind|exists i;auto].
Qed.

Local Lemma YlHN kinds live addr:
YbRW kinds live addr ->
exists node off,live node /\addr=(node+n2w off)%w /\
off+8<=Yde(kinds node) /\48<=off.
Proof.
intros(node & start & In & Point & Seat).
destruct(kinds node)eqn:Kind;cbn[YRi]in Point;try discriminate Point;
injection Point as <-;destruct Seat as[->| ->].
all:do 2 eexists;split;[exact In|split;[reflexivity|rewrite Kind;cbn[Yde];lia]].
Qed.

Lemma YfbS limit kinds live(node addr:word 64)off:
YjG limit live kinds ->limit<=dimword 64 ->
live node ->off+8<=Yde(kinds node) ->
(off=8 \/off=16 \/off=24 \/off=160 \/off=168) ->
YaeC kinds live addr ->addr<>(node+n2w off)%w.
Proof.
intros Layout Limit Live Offset Metadata Observe.
destruct(YhdX kinds live _ Observe)as(old & i & In & -> & Room & Role).
apply(YdWp limit kinds live old node i off Layout Limit In Live Room Offset).
right;intros ->;destruct Role as[Zero|[(_ & Ext)|(K & j & J & Eq)]];
destruct Metadata as[->|[->|[->|[->| ->]]]];lia.
Qed.

Theorem Yd5P(before after:YxR)limit kinds live
(node:word 64)off lo hi:
YjG limit live kinds ->limit<=dimword 64 ->
live node ->off+8<=Yde(kinds node) ->(off=8 \/off=16 \/off=24) ->
holds(Yli kinds live)before ->holds(YKm lo hi kinds live)before ->
(forall a,a<>(node+n2w off)%w ->after a=before a) ->
holds(Yli kinds live)after /\holds(YKm lo hi kinds live)after.
Proof.
intros Layout Limit Live Offset Meta Graph Values Keep;split.
- apply(holds_local _ before after);[|exact Graph].
intros a Read;apply Keep.
eapply YfbS;[exact Layout|exact Limit|exact Live|exact Offset| |exact Read].
destruct Meta as[->|[->| ->]];auto 8.
- apply(holds_local _ before after);[|exact Values].
intros a Observe;apply Keep.
destruct(YlHN _ _ _ Observe)as(old & i & In & -> & Room & Lower).
apply(YdWp limit kinds live old node i off Layout Limit In Live Room Offset).
right;destruct Meta as[->|[->| ->]];lia.
Qed.

Theorem Yhql(before after:YxR)limit kinds live
(branch:word 64)lo hi:
YjG limit live kinds ->limit<=dimword 64 ->
live branch ->kinds branch=branch_block ->
holds(Yli kinds live)before ->holds(YKm lo hi kinds live)before ->
YaEN lo hi 160
(theWord(after(branch+n2w 160)%w))(theWord(after(branch+n2w 168)%w)) ->
(forall a,w2n a+8<=limit ->a<>(branch+n2w 160)%w ->a<>(branch+n2w 168)%w ->after a=before a) ->
holds(Yli kinds live)after /\holds(YKm lo hi kinds live)after.
Proof.
intros Layout Limit Live Kind Graph Values Span Keep.
assert(A:160+8<=Yde(kinds branch))by(rewrite Kind;cbn[Yde];lia).
assert(B:168+8<=Yde(kinds branch))by(rewrite Kind;cbn[Yde];lia).
assert(Below:forall node off,live node ->off+8<=Yde(kinds node) ->
w2n(node+n2w off)%w+8<=limit).
{ intros node off In Room;pose proof(proj1 Layout node In)as Extent.
rewrite Yq by lia;lia. }
split.
- apply(holds_local _ before after);[|exact Graph].
intros a Read;apply Keep.
+ destruct(YhdX kinds live a Read)as(node & off & In & -> & Room & _).
exact(Below node off In Room).
+ exact(YfbS limit kinds live branch a 160
Layout Limit Live A(or_intror(or_intror(or_intror(or_introl eq_refl))))Read).
+ exact(YfbS limit kinds live branch a 168
Layout Limit Live B(or_intror(or_intror(or_intror(or_intror eq_refl))))Read).
- intros node off In Value;change(YaEN lo hi off
(theWord(after(node+n2w off)%w))(theWord(after(node+n2w(off+8))%w))).
destruct(decide(node=branch))as[->|Ne].
+ rewrite Kind in Value;injection Value as <-.
exact Span.
+ assert(Fits:off+16<=Yde(kinds node)).
{ destruct(kinds node)eqn:NodeKind;cbn[YRi]in Value;try discriminate Value;
injection Value as <-;cbn[Yde];lia. }
assert(Old:forall i,i+8<=Yde(kinds node) ->after(node+n2w i)%w=before(node+n2w i)%w).
{ intros i Room;apply Keep;[exact(Below node i In Room)| |].
- exact(YdWp _ _ _ _ _ _ _ Layout Limit In Live Room A(or_introl Ne)).
- exact(YdWp _ _ _ _ _ _ _ Layout Limit In Live Room B(or_introl Ne)). }
rewrite !Old by lia;exact(Values node off In Value).
Qed.
End QbWA.

Module QcgB.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaGp Q8D QU QZ QaF QaJ QT QwB Qnk QbWA QaGS QaL Qay1.

Open Scope N_scope.
Local Opaque evaluate.

Local Definition YeLP(k:mlstring):exp 64:=
Cmp NotEqual(Const(n2w 0))(Cmp NotEqual(Var Local k)(Const(n2w 0))).

Local Lemma YlSA:
Ycej=If(Op And[YeLP(strlit "hash");YeLP(strlit "result")])
(Store(increment(strlit "result")(n2w 24))(Var Local(strlit "hash")))Skip.
Proof. reflexivity. Qed.

Theorem YkR0 {F}(s t:state 64 F)result:
Ya s(strlit "result")result ->evaluate(Ycej,s)=(None,t) ->
globals t=globals s /\locals t=locals s /\
((result<>n2w 0 /\forall a,a<>(result+n2w 24)%w ->memory t a=memory s a) \/
memory t=memory s).
Proof.
intros R Run;rewrite YlSA,evaluate_eqn in Run.
cbn[evaluate_body YeLP eval extra.OPT_MMAP]in Run;rewrite R in Run.
destruct(FLOOKUP(locals s)(strlit "hash"))as[[[hash]| | ]|]eqn:H;try discriminate Run.
cbn[ValWord option.OPTION_BIND word_cmp]in Run.
destruct(bool_decide(hash=n2w 0))eqn:HashZero;
destruct(bool_decide(result=n2w 0))eqn:ResultZero;cbn[negb]in Run.
all:assert(A:bool_decide((n2w 0:word 64)=n2w 0)=true)by reflexivity.
all:assert(B:bool_decide((n2w 0:word 64)=n2w 1)=false)by reflexivity.
all:rewrite ?A,?B in Run.
all:cbn[negb andb list.EVERY List.map option_map ValWord wordLang.word_op]in Run.
all:lazymatch type of Run with context[list.FOLDR word_and ?seed ?values] =>
let result := eval vm_compute in(w2n(list.FOLDR word_and seed values))in
replace(list.FOLDR word_and seed values)with(n2w result:word 64)in Run
by(apply(proj1(w2n_11 _ _));vm_compute;reflexivity)
end.
all:cbn[andb ValWord]in Run.
all:assert(C:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
all:rewrite ?A,?C in Run;cbn[negb]in Run.
- rewrite(evaluate_eqn Skip)in Run;injection Run as <-;auto.
- rewrite(evaluate_eqn Skip)in Run;injection Run as <-;auto.
- rewrite(evaluate_eqn Skip)in Run;injection Run as <-;auto.
- assert(Ne:result<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(YbE s t(increment(strlit "result")(n2w 24)) (Var Local(strlit "hash"))
_ hash(Ybc s _ _(n2w 24)R)H Run)
as(_ & _ & Other).
destruct(Ybi _ _ _ _ Run)as(L & G).
exact(conj G(conj L(or_introl(conj Ne Other)))).
Qed.

Theorem Yhq2 {F}(s t:state 64 F) (hp result:word 64)lo hi kinds live:
YnC s hp lo hi kinds live ->
Ygq live result ->Ya s(strlit "result")result ->
evaluate(Ycej,s)=(None,t) ->
YnC t hp lo hi kinds live /\
globals t=globals s /\locals t=locals s /\
(forall a,memory t a<>memory s a ->exists node,live node /\a=(node+n2w 24)%w).
Proof.
intros(Layout & Graph & Values)Child R Run.
destruct(YkR0 s t result R Run)as(G & L & Writes).
destruct Writes as[(Nonzero & Keep)|Mem].
- assert(Live:live result)by(destruct Child as[Z|In];[contradiction|exact In]).
assert(Room:24+8<=Yde(kinds result))by(destruct(kinds result);cbn[Yde];lia).
split.
+ split;[exact Layout|].
exact(Yd5P(memory s)(memory t)(w2n hp)kinds live
result 24 lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Live Room
(or_intror(or_intror eq_refl))Graph Values Keep).
+ split;[exact G|split;[exact L|]].
intros a Change;exists result;split;[exact Live|].
destruct(decide(a=(result+n2w 24)%w))as[Eq|Other];[exact Eq|].
exfalso;exact(Change(Keep a Other)).
- split;[unfold YnC;rewrite Mem;exact(conj Layout(conj Graph Values))|].
split;[exact G|split;[exact L|intros a Change;rewrite Mem in Change;contradiction]].
Qed.
End QcgB.

Module QbhE.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaDh Qa32 QbbS Quu QZ Q51 QwB Qnk QaBv QaL.

Open Scope N_scope.

Definition YcFR kinds live(addr:word 64):Prop:=
exists node off,live node /\off+8<=Yde(kinds node) /\addr=(node+n2w off)%w.

Theorem YirR {F}(s t:state 64 F)arr count(hp:word 64)lo hi kinds live:
YuW s arr count lo hi ->
w2n arr+16*count<=w2n hp ->YjG(w2n hp)live kinds ->
YLV(w2n arr)(w2n arr+16*count)kinds live ->
(forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->YcFR kinds live a) ->
YuW t arr count lo hi.
Proof.
intros Rows Extent Layout Disjoint Writes.
assert(Keep:forall a,w2n arr<=w2n a ->w2n a+8<=w2n arr+16*count ->memory t a=memory s a).
{ intros a Low High;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a ltac:(lia)Changed)as(node & off & In & Room & Eq).
exact(False_rect _(YcFS _ _ _ _ _ node a off Layout
ltac:(pose proof(w2n_lt hp);lia)In Room Disjoint Low High Eq)). }
intros i I;destruct(Rows i I)as(ptr & len & Data & Span);exists ptr,len;split;[|exact Span].
assert(Start:w2n(Yom arr(n2w i))=w2n arr+16*i).
{ rewrite(proj1(Yzr arr i 8)),Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Length:w2n(Yom arr(n2w i)+n2w 8)%w=w2n arr+16*i+8).
{ rewrite(proj2(Yzr arr i 8)),Yq by(pose proof(w2n_lt hp);lia);lia. }
destruct Data as(P & L);unfold descriptor;split.
- rewrite Keep;[exact P|rewrite Start;lia|rewrite Start;lia].
- rewrite Keep;[exact L|rewrite Length;lia|rewrite Length;lia].
Qed.

Theorem YdgG {F}(s t:state 64 F)hp lo hi kinds live top frames:
active_witness_records s hp lo hi kinds live top frames ->
separated_record_arrays(memory s)top frames kinds live ->
YjG(w2n hp)live kinds ->
(forall a,w2n a+8<=w2n hp ->memory t a<>memory s a ->YcFR kinds live a) ->
(forall a,active_witness_record_cell(memory s)top frames a ->memory t a=memory s a) ->
active_witness_records t hp lo hi kinds live top frames /\
separated_record_arrays(memory t)top frames kinds live.
Proof.
revert top;induction frames as[|frame rest IH];intros top Active SeparatedRanges Layout Writes Keep;
[exact(conj Logic.I Logic.I)|].
destruct Active as(arr & prev & Extent & (Pointer & Rows) & Branch & Link & Tail).
destruct SeparatedRanges as(other & earlier & Ptr & L & Range & Ranges).
rewrite Pointer in Ptr;injection Ptr as Eq;subst other.
rewrite Link in L;injection L as Eq;subst earlier.
destruct(IH prev Tail Ranges Layout Writes)as(Remaining & RemainingRanges).
{ intros a Cell;apply Keep;right;right;right;exists prev;exact(conj Link Cell). }
assert(Arr:memory t(top+n2w 24)%w=panSem.Word arr).
{ rewrite Keep;[exact Pointer|right;right;left;reflexivity]. }
assert(Older:memory t top=panSem.Word prev).
{ rewrite Keep;[exact Link|now left]. }
split.
- exists arr,prev;split;[exact Extent|split].
+ split;[exact Arr|].
exact(YirR s t arr(YalN frame)hp lo hi
kinds live Rows Extent Layout Range Writes).
+ split;[|exact(conj Older Remaining)].
destruct frame;[exact Logic.I|].
destruct Branch as(node & In & Kind & Field).
exists node;split;[exact In|split;[exact Kind|]].
rewrite Keep;[exact Field|right;left;reflexivity].
- exists arr,prev;exact(conj Arr(conj Older(conj Range RemainingRanges))).
Qed.

Theorem YcGP {F}(s:state 64 F)hp lo hi kinds live top frames:
active_witness_records s hp lo hi kinds live top frames ->
YjG(w2n hp)live kinds ->
branch_owners(memory s)top frames(w2n hp).
Proof.
revert top;induction frames as[|frame rest IH];intros top Active Layout;[exact Logic.I|].
destruct Active as(arr & prev & _ & _ & Branch & Link & Tail).
split.
- destruct frame;[exact Logic.I|].
destruct Branch as(node & In & Kind & Field).
exists node;split;[exact Field|].
pose proof(proj1 Layout node In)as Bound;rewrite Kind in Bound;exact Bound.
- exists prev;exact(conj Link(IH prev Tail Layout)).
Qed.

Lemma YgjN kinds live(hp child:word 64):
32<=w2n hp ->YjG(w2n hp)live kinds ->Ygq live child ->
w2n child+32<=w2n hp.
Proof.
intros Min(Fit & _) [->|In];[exact Min|].
specialize(Fit child In);destruct(kinds child);cbn[Yde]in Fit;lia.
Qed.
End QbhE.

Module QbaJ.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import QaML QaZK QbhD QaDh Qad QaS QwB Qnk Qcgy Qcqx.

Open Scope N_scope.

Definition YLA {F}(s:state 64 F)tab arr n lo hi(end_db:word 64):Prop:=
exists keys nodes order cap,
Yau8 s tab keys nodes order cap n(YbFg arr n) /\
2*n<=cap /\w2n order+(cap+1)*8<=w2n end_db /\
w2n arr+16*n<=w2n end_db /\YFG s arr n lo hi.

Theorem YgHt {F}(s:state 64 F)tab arr n lo hi end_db:
YvW s tab arr n lo hi ->Yo s end_db ->
w2n arr+16*n<=w2n end_db ->YLA s tab arr n lo hi end_db.
Proof.
intros(keys & nodes & order & cap & Index & Count & (hp & Ptr & Fit) & Rows)End Room.
unfold Yo in End;rewrite End in Ptr;injection Ptr as Same;subst hp.
exists keys,nodes,order,cap;exact(conj Index(conj Count(conj(proj1 Fit)(conj Room Rows)))).
Qed.

Theorem YgHF {F}(s:state 64 F)tab arr n lo hi end_db:
YLA s tab arr n lo hi end_db ->
YaG(w2n end_db)(globals s) ->YvW s tab arr n lo hi.
Proof.
intros(keys & nodes & order & cap & Index & Count & Fit & _ & Rows)(hp & Ptr & Span).
exists keys,nodes,order,cap;split;[exact Index|split;[exact Count|split;[|exact Rows]]].
exists hp;split;[exact Ptr|lia].
Qed.

Theorem Ya7v {F}(s t:state 64 F)tab arr n lo hi end_db:
YLA s tab arr n lo hi end_db ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n end_db ->memory t a=memory s a) ->
YLA t tab arr n lo hi end_db.
Proof.
intros(keys & nodes & order & cap & Index & Count & Extent & Size & Rows)Dom Endian Keep.
exists keys,nodes,order,cap;split.
- exact(YfL5 s t tab keys nodes order cap n _ end_db
Index Extent Count Dom Endian(fun a _ Fit=>Keep a Fit)).
- split;[exact Count|split;[exact Extent|split;[exact Size|]]].
exact(YaAO s t arr end_db n lo hi Size Rows(fun a _ Fit=>Keep a Fit)).
Qed.

Theorem Yhqv {F}(s t:state 64 F)tab arr n lo hi end_db
limit kinds live:
YLA s tab arr n lo hi end_db ->
YjG limit live kinds ->limit<=dimword 64 ->
YLV 0(w2n end_db)kinds live ->
memaddrs t=memaddrs s ->be t=be s ->
(forall a,memory t a<>memory s a ->
exists node off,live node /\off+8<=Yde(kinds node) /\a=(node+n2w off)%w) ->
YLA t tab arr n lo hi end_db.
Proof.
intros Db Layout Limit Sep Dom Endian Writes.
apply(Ya7v s t tab arr n lo hi end_db Db Dom Endian).
intros a Fits;destruct(decide(memory t a=memory s a))as[Same|Changed];[exact Same|].
destruct(Writes a Changed)as(node & off & Live & Room & Eq).
exact(False_rect _(YcFS 0(w2n end_db)limit kinds live
node a off Layout Limit Live Room Sep ltac:(lia)Fits Eq)).
Qed.
End QbaJ.

Module QbRY.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import QaGp Q48 QiC QcgB QbhE QbaJ QaDh Qa32 Q51 Q8D Qfx Qaw Qae Qay1 QwB Qnk QaC Qbd QaY QU QQ.

Open Scope N_scope.
Local Opaque evaluate.

Definition YdVZ frame:prog 64:=
match frame with ExtensionFrame=>YaZi|BranchFrame _=>Yax4 end.

Local Definition resume_dispatch:prog 64:=
match YaKi with Dec _ _ _(Seq _ p)=>p|_=>Skip end.

Local Lemma resume_dispatch_shape:
resume_dispatch=If(Cmp asm.Equal(panLang.Load One(increment YbF(n2w 8))) (Const(n2w 1)))
YaZi Yax4.
Proof. reflexivity. Qed.

Theorem YlQk {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi frame rest kinds live:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s YbF top ->Ya s Yhp(n2w 0) ->
Ya s(strlit "result")child ->Ygq live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(frame::rest) ->
YnC s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(frame::rest) ->
separated_record_arrays(memory s)top(frame::rest)kinds live ->
YLA s db arr n lo hi end_db ->
YLV 0(w2n end_db)kinds live ->
evaluate(snd YmS,s)=(None,t) ->
exists entry last,
evaluate(YdVZ frame,entry)=(None,last) /\t=YcP s last(strlit "hash") /\
mapped entry /\YaL entry hp fp sp /\
witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest) /\
YnC entry hp lo hi kinds live /\
active_witness_records entry hp lo hi kinds live top(frame::rest) /\
separated_record_arrays(memory entry)top(frame::rest)kinds live /\
YLA entry db arr n lo hi end_db /\
(forall key w,key<>strlit "hash" ->Ya s key w ->Ya entry key w).
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Records Separated Db Disjoint Run.
rewrite(Yavr s top Mode Top(proj1 Chain))in Run.
destruct(YdH _ _ _ _ _ _ Run)as(hash & last & _ & Body & ->).
set(start:=set_var(strlit "hash")hash s)in Body.
destruct(Ya3 _ _ _ _ Body)as(entry & Store & Dispatch).
assert(S:forall key w,key<>strlit "hash" ->Ya s key w ->Ya start key w).
{ intros key w Ne W;unfold start;apply Yav;[congruence|exact W]. }
destruct(Yhq2 start entry hp child lo hi kinds live Forest Live
(S(strlit "result")child ltac:(discriminate)Child)Store)as(New & G & L & Writes).
assert(HeadBound:w2n child+32<=w2n sp).
{ destruct Order as(Base & Heap & Fp & Sp & _).
change(2701131776<=w2n hp)in Base.
pose proof(YgjN kinds live hp child ltac:(lia)(proj1 Forest)Live);lia. }
destruct(YaVS start entry child sp
(S(strlit "result")child ltac:(discriminate)Child)HeadBound Store)
as(_ & _ & Above).
assert(Locs:forall key w,key<>strlit "hash" ->Ya s key w ->Ya entry key w).
{ intros key w Ne W;unfold Ya;rewrite L;exact(S key w Ne W). }
assert(T:Ya entry YbF top)by exact(Locs YbF top ltac:(discriminate)Top).
assert(Limit:scratchEnd<=dimword 64)by(vm_compute;discriminate).
assert(Ch:witness_chain(memory entry)(w2n sp)scratchEnd top(frame::rest)).
{ apply(YIZ _(memory s)_(w2n sp));try assumption;try lia.
intros a(Low & _);apply Above,Low. }
assert(NewWrites:forall a,memory entry a<>memory s a ->YcFR kinds live a).
{ intros a Changed;destruct(Writes a Changed)as(node & In & At).
exists node,24;split;[exact In|split;[|exact At]].
destruct(kinds node);cbn[Yde];lia. }
destruct(YdgG s entry hp lo hi kinds live top(frame::rest)
Records Separated(proj1 Forest)(fun a _=>NewWrites a))as(NewRecords & NewSeparated).
{ intros a A;apply Above.
pose proof(Ya1N top(frame::rest)(memory s)(w2n sp)scratchEnd
a Chain Limit A);lia. }
assert(FinalDb:YLA entry db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Store)as(Dom & _ & Endian & _).
exact(Yhqv s entry db arr n lo hi end_db
(w2n hp)kinds live Db(proj1 Forest)ltac:(pose proof(w2n_lt hp);lia)Disjoint Dom Endian NewWrites). }
assert(Arm:evaluate(YdVZ frame,entry)=(None,last)).
{ change(evaluate(resume_dispatch,entry)=(None,last))in Dispatch.
rewrite resume_dispatch_shape in Dispatch.
destruct Ch as(_ & _ & _ & Fields & _).
destruct frame;[eapply YcmE|eapply YbDb];
[exact T|exact Fields|exact Dispatch|exact T|exact(proj1(proj2 Fields))|exact Dispatch]. }
exists entry,last;split;[exact Arm|split;[reflexivity|]].
split;[exact(YP _ _ _ _ Store M)|split;[unfold YaL;rewrite G;exact Arena|]].
exact(conj Ch(conj New(conj NewRecords(conj NewSeparated(conj FinalDb Locs))))).
Qed.
End QbRY.

Module Qb14.
Import Base.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panSem.
Import QbcQ QbWA QbmE QawX Qfx Qay1 QZ Qak QbN QwB Qnk QaGS QaL QU QaY.

Open Scope N_scope.
Local Opaque evaluate.

Theorem YcQw {F}(s t:state 64 F)key(hp node top:word 64)lo hi kinds live:
Ya s key node ->Ya s YbF top ->live node ->
YnC s hp lo hi kinds live ->
evaluate(YbeL key,s)=(None,t) ->
YnC t hp lo hi kinds live /\globals t=globals s /\
(forall a,a<>(node+n2w 8)%w ->a<>(node+n2w 16)%w ->memory t a=memory s a).
Proof.
intros Node Top Live(Layout & Graph & Values)Run.
unfold YbeL in Run.
destruct(Ya3 _ _ _ _ Run)as(u & PutPtr & Rest).
destruct(Ya3 _ _ _ _ Rest)as(v & PutLen & Tail).
destruct(Ybc3 key 8 48 s u node top Node Top PutPtr)
as(Lu & Gu & _ & KeepU).
assert(Nu:Ya u key node)by(unfold Ya;rewrite Lu;exact Node).
assert(Tu:Ya u YbF top)by(unfold Ya;rewrite Lu;exact Top).
destruct(Ybc3 key 16 56 u v node top Nu Tu PutLen)
as(_ & Gv & _ & KeepV).
assert(Fit:forall off,off<=24 ->off+8<=Yde(kinds node)).
{ intros off H;destruct(kinds node);cbn[Yde];lia. }
destruct(Yd5P(memory s)(memory u)(w2n hp)kinds live
node 8 lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Live(Fit 8 ltac:(lia))
(or_introl eq_refl)Graph Values KeepU)as(GraphU & ValuesU).
destruct(Yd5P(memory u)(memory v)(w2n hp)kinds live
node 16 lo hi Layout ltac:(pose proof(w2n_lt hp);lia)Live(Fit 16 ltac:(lia))
(or_intror(or_introl eq_refl))GraphU ValuesU KeepV)as(GraphV & ValuesV).
unfold Ydvv,YbxT in Tail.
destruct(Ya3 _ _ _ _ Tail)as(last & SetTop & SetResult).
destruct(YcU _ _ _ _ SetTop)as(next & _ & ->).
destruct(YcU _ _ _ _ SetResult)as(result & _ & ->).
split;[exact(conj Layout(conj GraphV ValuesV))|].
split;[change(globals v=globals s);congruence|].
intros a Ptr Len;change(memory v a=memory s a).
rewrite KeepV,KeepU;[reflexivity|exact Ptr|exact Len].
Qed.
End Qb14.

Module QcqA.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q48 Q51 Qfx Qaw Qae Qay1 Qb14 QbcQ Q1f Qat QZ QW7 QT QU QQ QwB Qnk Qaa0 QaGS QaL Qtq QaY QaC Qbd QY Qad QaUZ QN QcJ.

Open Scope N_scope.
Local Opaque evaluate Yi.

Theorem Yevh {F}(s t:state 64 F)hp fp sp nib len child ret lo hi kinds live:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "nib")nib ->Ya s(strlit "nlen")len ->
Ya s(strlit "child")child ->Ygq live child ->
YnC s hp lo hi kinds live ->
evaluate(Yh guestFn_node_new_ext,s)=(Some(panSem.Return ret),t) ->
let ks:=Yg6 kinds hp extension_block in
let more:=fun n=>live n \/n=hp in
YZs s t hp 56 ret /\YnC t(Yaa hp(n2w 56))lo hi ks more.
Proof.
intros M Arena Order Nib Len Child Valid(Blocks & Graph & Values)Run ks more.
assert(Args:YBo(List.map strlit["nib";"nlen";"child"])s)
by(intros k[<-|[<-|[<-|[]]]];eexists;eassumption).
pose proof(YaNP s t hp ret(proj1 M)(proj1 Arena)(proj1(proj2 Order))Args Run)as Fresh.
destruct(Yess s t hp nib len child ret(proj1 M)(proj1 Arena)Nib Len Child Run)
as(Tag & Link).
split;[exact Fresh|].
destruct Fresh as(_ & Extent & _ & _ & Outside).
assert(Edge:YGP more extension_block(memory t)hp).
{ cbn[YGP];rewrite Link;destruct Valid as[->|In];[left;reflexivity|right;left;exact In]. }
assert(Old:YTx s t hp).
{ intros a Fit;apply Outside;left;lia. }
exact(YcwG(memory s)(memory t)hp(w2n(Yaa hp(n2w 56)))lo hi
kinds live extension_block Blocks Extent Graph Values
Old Tag Edge
(fun off H=>False_rect _ ltac:(discriminate H))).
Qed.

Theorem YlPu {F}(s t:state 64 F)hp fp sp top child lo hi kinds live:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s YbF top ->Ya s(strlit "result")child ->Ygq live child ->
YnC s hp lo hi kinds live ->
evaluate(YaZi,s)=(None,t) ->
let ks:=Yg6 kinds hp extension_block in
let more:=fun n=>live n \/n=hp in
YnC t(Yaa hp(n2w 56))lo hi ks more /\
YTx s t hp.
Proof.
intros M Arena Order Top Child Live Forest Run ks more.
destruct(Ya3 _ _ _ _ Run)as(u & Guard & Rest).
pose proof(YMq _ _ s u(proj1 M)Guard)as ->.
destruct(YdH _ _ _ _ _ _ Rest)as(ck & z & _ & Tail & ->).
set(start:=set_var(strlit "ck")ck s)in Tail.
destruct(Ya3 _ _ _ _ Tail)as(v & Check & Build).
pose proof(YMq _ _ start v(proj1 M)Check)as ->.
destruct(Yhj _ _ _ _ _ _ _ Build)as(args & pc & ls & rt & value & alloc & y & A & L & Call & Finish & ->).
assert(R:Ya start(strlit "result")child).
{ unfold start;exact(Yav s(strlit "ck")ck(strlit "result")child ltac:(discriminate)Child). }
change(extra.OPT_MMAP(eval start)
[panLang.Load One(increment YbF(n2w 64));panLang.Load One(increment YbF(n2w 72));
Var Local(strlit "result")]=Some args)in A.
cbn[extra.OPT_MMAP]in A.
destruct(eval start(panLang.Load One(increment YbF(n2w 64))))as[p|]eqn:P;[|discriminate A].
destruct(eval start(panLang.Load One(increment YbF(n2w 72))))as[q|]eqn:Q;[|discriminate A].
destruct(Yhm _ _ _ P)as(nib & ->).
destruct(Yhm _ _ _ Q)as(len & ->).
cbn[eval option.OPTION_BIND]in A;rewrite R in A;injection A as <-.
change(lookup_code(code s) (strlit "node_new_ext")[ValWord nib;ValWord len;ValWord child]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite(proj1 M),YduB in L.
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
set(callee:=set_locals _(dec_clock start))in Call.
assert(Nib:Ya callee(strlit "nib")nib).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nib")=Some(ValWord nib)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Len:Ya callee(strlit "nlen")len).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "nlen")=Some(ValWord len)).
rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Ch:Ya callee(strlit "child")child).
{ change(FLOOKUP(FEMPTY |+ (strlit "nib",ValWord nib) |+ (strlit "nlen",ValWord len)
|+ (strlit "child",ValWord child))(strlit "child")=Some(ValWord child)).
rewrite FLOOKUP_UPDATE;reflexivity. }
destruct(Yevh callee alloc hp fp sp nib len child value lo hi kinds live
M Arena Order Nib Len Ch Live Forest Call)as((-> & Room & _ & _ & Keep) & Allocated).
set(entry:=set_var(strlit "ex")(ValWord hp)(set_locals(locals start)alloc))in Finish.
assert(Ex:Ya entry(strlit "ex")hp)by apply YaS.
assert(T:Ya entry YbF top).
{ unfold entry,start,Ya,YbF;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Top. }
destruct(YcQw entry y(strlit "ex") (Yaa hp(n2w 56))hp
top lo hi ks more Ex T(or_intror eq_refl)Allocated Finish)as(End & _ & Bound).
split;[exact End|].
intros a Older;change(memory y a=memory s a).
assert(Away:forall i,0<i<=16 ->a<>(hp+n2w i)%w).
{ intros i Pos Eq;subst a;rewrite Yq in Older by(pose proof(w2n_lt(Yaa hp(n2w 56)));lia);lia. }
assert(OldAddr:w2n a<w2n hp)by lia.
rewrite Bound by(apply Away;lia);exact(Keep a(or_introl OldAddr)).
Qed.
End QcqA.

Module QbFT.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcqA Q48 QaPI QbhE QaDh QbaJ Qa32 QbbS Q51 Qfx Qaw Qae Qay1 QwB Qnk QZ QQ Qtq QU Qat QaX.

Open Scope N_scope.

Theorem YkRZ {F}(s t:state 64 F)
(hp fp sp top child db arr end_db:word 64)n lo hi rest kinds live:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s YbF top ->Ya s Yhp(n2w 0) ->
Ya s(strlit "result")child ->Ygq live child ->
witness_chain(memory s)(w2n sp)scratchEnd top(ExtensionFrame::rest) ->
YnC s hp lo hi kinds live ->
active_witness_records s hp lo hi kinds live top(ExtensionFrame::rest) ->
separated_record_arrays(memory s)top(ExtensionFrame::rest)kinds live ->
YLA s db arr n lo hi end_db ->
YLV 0(w2n end_db)kinds live ->
w2n end_db<=w2n hp ->
evaluate(YaZi,s)=(None,t) ->
let next:=Yaa hp(n2w 56)in
let ks:=Yg6 kinds hp extension_block in
let more:=fun node=>live node \/node=hp in
exists parent,
w2n hp<=w2n next /\YaL t next fp sp /\YbK next fp sp /\
Ya t YbF parent /\Ya t Yhp(n2w 0) /\
Ya t(strlit "result")hp /\
witness_chain(memory t)(w2n sp)scratchEnd parent rest /\
YnC t next lo hi ks more /\
active_witness_records t next lo hi ks more parent rest /\
separated_record_arrays(memory t)parent rest ks more /\
YLA t db arr n lo hi end_db /\
YLV 0(w2n end_db)ks more.
Proof.
intros M Arena Order Top Mode Child Live Chain Forest Record Sep Db Prefix DbEnd Run next ks more.
assert(Ceiling:scratchEnd<=dimword 64)by(vm_compute;discriminate).
destruct(YlPu s t hp fp sp top child lo hi kinds live
M Arena Order Top Child Live Forest Run)as(New & Kept).
destruct(Yesv s t hp fp sp top scratchEnd rest 0 M Arena Order Top Mode
Ceiling Chain Run)as(parent & P & Result & Md & Ptr & Ord & Grow & Ch & _).
destruct Chain as(_ & Low & High & _ & saved & Link & Tail).
destruct(YcmG s t hp fp sp top saved M Arena Order Top Link Low Run)as(Saved & Above).
assert(Same:parent=saved).
{ unfold Ya in P,Saved;rewrite P in Saved;injection Saved as Eq;exact Eq. }
subst saved.
destruct Record as(d & prev & _ & _ & _ & Link' & Older).
rewrite Link in Link';injection Link' as Eq;subst prev.
destruct Sep as(_ & prev & _ & Link' & _ & Ranges).
rewrite Link in Link';injection Link' as Eq;subst prev.
assert(OldKinds:forall node,live node ->ks node=kinds node).
{ intros node LiveOld;unfold ks,Yg6;destruct(decide _)as[->|_];[|reflexivity].
pose proof(proj1(proj1 Forest)hp LiveOld)as Fit.
destruct(kinds hp);cbn[Yde]in Fit;lia. }
assert(NewNodes:YaLR(w2n hp)live more).
{ intros node[In| ->];[now left|right;lia]. }
assert(Scratch:forall a,active_witness_record_cell(memory s)parent rest a ->memory t a=memory s a).
{ intros a A;apply Above.
pose proof(Ya1N parent rest(memory s)(w2n top+88)scratchEnd a
Tail Ceiling A);lia. }
assert(Database:YLA t db arr n lo hi end_db).
{ destruct(evaluate_invariants _ _ _ _ Run)as(Dom & _ & Endian & _).
apply(Ya7v s t db arr n lo hi end_db Db Dom Endian).
intros a Fit;apply Kept;lia. }
assert(Rise:w2n hp<=w2n next)by(unfold next;lia).
exists parent;split;[exact Rise|split;[exact Ptr|split;[exact Ord|]]].
split;[exact P|split;[exact Md|split;[exact Result|split;[exact Ch|split;[exact New|]]]]].
split.
- apply(YbiB s t hp next lo hi kinds live ks more parent rest Older);
[exact Rise|intros node In;exact(conj(or_introl In)(OldKinds node In))|exact Kept|exact Scratch].
- split.
+ exact(YctA s t hp lo hi kinds live ks more parent rest Older Ranges
NewNodes OldKinds Scratch).
+ split;[exact Database|].
exact(Ycd1 0(w2n end_db)(w2n hp)kinds live ks more
Prefix DbEnd NewNodes OldKinds).
Qed.
End QbFT.

Module QcqB.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Q1f QaGS Qak QaF QaJ QU Qag QT QN QaY.

Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yfxe off field:prog 64:=
Store(increment Yw6(n2w off))(RField field(Var Local Yafg)).
Definition Yeew:prog 64:=
match YbtG with If _(Seq _(Seq _ p))_=>p|_=>Skip end.
Local Example branch_payload_program:
YbtG=If(Cmp Equal(RField 0(Var Local Yafg))(Const(n2w 0)))
(Seq(Yfxe 160 1)(Seq(Yfxe 168 2)Yeew))
Skip.
Proof. reflexivity. Qed.
Local Example branch_occupancy_read_only:Ylk(fun _=>false)Yeew=true.
Proof. reflexivity. Qed.

Theorem Yjn3 {F}(s t:state 64 F)br tag ptr len total:
code s=Yi ->
Yaz2 s br ptr len(ValWord tag)(ValWord total) ->
evaluate(YbtG,s)=(None,t) ->
(forall a,a<>(br+n2w 160)%w ->a<>(br+n2w 168)%w ->memory t a=memory s a) /\
((tag=n2w 0 /\memory t(br+n2w 160)%w=panSem.Word ptr /\
memory t(br+n2w 168)%w=panSem.Word len) \/
(tag<>n2w 0 /\memory t=memory s)).
Proof.
intros C(Node & Fields)Run.
assert(G:eval s(Cmp Equal(RField 0(Var Local Yafg))(Const(n2w 0)))=
Some(ValWord(if bool_decide(tag=n2w 0)then n2w 1 else n2w 0))).
{ cbn[eval];rewrite Fields;reflexivity. }
rewrite branch_payload_program,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite G in Run.
destruct(bool_decide(tag=n2w 0))eqn:Kind;cbn[ValWord]in Run.
- apply bool_decide_spec in Kind.
assert(Test:bool_decide((n2w 1:word 64)=n2w 0)=false)by reflexivity.
rewrite Test in Run;cbn[negb]in Run.
destruct(Ya3 _ _ _ _ Run)as(u & WritePtr & Rest).
destruct(Ya3 _ _ _ _ Rest)as(v & WriteLen & Finish).
assert(Ptr:eval s(RField 1(Var Local Yafg))=Some(ValWord ptr))by(cbn[eval];now rewrite Fields).
destruct(YbE s u _ _ _ _(Ybc s _ _(n2w 160)Node)Ptr WritePtr)as(_ & Cell & KeepPtr).
destruct(Ybi _ _ _ _ WritePtr)as(L & _).
assert(N:Ya u Yw6 br)by(unfold Ya;now rewrite L).
assert(Sz:eval u(RField 2(Var Local Yafg))=Some(ValWord len))by(cbn[eval];now rewrite L,Fields).
destruct(YbE u v _ _ _ _(Ybc u _ _(n2w 168)N)Sz WriteLen)as(_ & Size & Other).
assert(Cv:code v=Yi).
{ exact(eq_trans(evaluate_code_invariant _ _ _ _ WriteLen)
(eq_trans(evaluate_code_invariant _ _ _ _ WritePtr)C)). }
pose proof(Yf6(fun _=>false)ltac:(intros f Bad;discriminate Bad)
Yeew branch_occupancy_read_only v t None Cv Finish)as Frame.
pose proof(f_equal fst Frame:memory t=memory v)as Mem.
split.
+ intros a P L';rewrite Mem,Other,KeepPtr;assumption || reflexivity.
+ left;split;[exact Kind|split;[rewrite Mem,Other;[exact Cell|]|now rewrite Mem]].
intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate.
- rewrite(proj2(bool_decide_spec _)eq_refl)in Run;cbn[negb]in Run.
rewrite evaluate_eqn in Run;injection Run as <-.
split;[intros;reflexivity|].
right;split;[intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence|reflexivity].
Qed.

Import extra.
Import QauV QbI7 Quu QsL Qaw QSS QaC QQ QZ.

Definition YdkH:prog 64:=
match YalX with Seq _(If _ _(Dec _ _ _ p))=>p|_=>Skip end.
Definition YdkF:prog 64:=
match YbtF with Dec _ _ _(Seq _ p)=>p|_=>Skip end.
Local Example branch_value_scope_shape:
YdkH=DecCall Yafg(Comb[One;One;One;One])(strlit "rlp_item")
(Yb1N(strlit "arr2")16)YbtF.
Proof. reflexivity. Qed.
Local Example branch_value_tail_shape:
YbtF=Dec Ya6I One
(panLang.Load One(increment(strlit "top")(n2w 40)))
(Seq YbtG YdkF).
Proof. reflexivity. Qed.

Theorem YfMM {F}(s t:state 64 F)hp fp sp arr br lo hi:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "arr2")arr ->YuW s arr 17 lo hi ->hi<dimword 64 ->
Ya s Yw6 br ->w2n br+176<=w2n fp ->
YaEN lo hi 160
(theWord(memory s(br+n2w 160)%w))(theWord(memory s(br+n2w 168)%w)) ->
evaluate(YdkH,s)=(None,t) ->
exists(written last:state 64 F),
YaEN lo hi 160
(theWord(memory written(br+n2w 160)%w))(theWord(memory written(br+n2w 168)%w)) /\
Ya written Yw6 br /\code written=Yi /\
evaluate(YdkF,written)=(None,last) /\memory t=memory last /\
(forall key word,key<>Yafg ->key<>Ya6I ->
Ya last key word ->Ya t key word) /\
(forall key word,key<>Yafg ->key<>Ya6I ->
Ya s key word ->Ya written key word) /\
(forall a,w2n a<w2n fp \/w2n sp<=w2n a ->
a<>(br+n2w 160)%w ->a<>(br+n2w 168)%w ->memory written a=memory s a).
Proof.
intros Map Arena Ord Arr Rows Limit Node Before InitialSpan Run.
rewrite branch_value_scope_shape in Run.
destruct(Yhj _ _ _ _ _ _ _ Run)
as(args & body & ls & rt & val & parsed & end_ & Args & Look & Parse & Tail & ->).
destruct(Yc6p s parsed(strlit "arr2")arr 16 17 lo hi
args body ls rt val Map Arr Rows ltac:(lia)Limit Args Look Parse)
as(tag & ptr & len & total & -> & Lo & Hi).
rewrite(proj1 Map)in Look.
set(item_state:=set_locals ls(dec_clock s))in Parse.
assert(Fr:QsL.framed s item_state hp fp sp).
{ exact(conj Map(conj Ord(conj Arena(conj(conj eq_refl(conj eq_refl(fun a H=>eq_refl)))(fun a H=>eq_refl))))). }
destruct(YXO _ _ _ _ Look s item_state parsed hp fp sp _ Fr Parse)
as(Mapped & _ & _ & (_ & _ & Keep) & KeptAbove).
rewrite branch_value_tail_shape in Tail.
destruct(YdH _ _ _ _ _ _ Tail)as(occ & last & _ & R & ->).
lazymatch type of R with evaluate(_,?st)=_=>set(to_write:=st)in * end.
destruct(Ya3 _ _ _ _ R)as(written & Write & Finish).
assert(B:Ya to_write Yw6 br)
by(unfold to_write,Ya,Yw6,Yafg,Ya6I;
cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Node).
assert(Fields:Yaz2 to_write br ptr len(ValWord tag)(ValWord total)).
{ split;[exact B|unfold to_write,Yafg,Ya6I;cbn[set_var set_locals locals];
rewrite !FLOOKUP_UPDATE;reflexivity]. }
assert(C:code to_write=Yi)by exact(proj1 Mapped).
pose proof(value_prefix_sound _ YcSe to_write written br ptr len
(ValWord tag)(ValWord total)ltac:(pose proof(w2n_lt fp);lia)Fields Write)as Preserved.
pose proof(proj1(YcEX _ _ _ _ _ _ _ Preserved Fields))as Ws.
assert(Cw:code written=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Write)C).
destruct(Yjn3 to_write written br tag ptr len total C Fields Write)
as(Frame & Choice).
exists written,last;split.
- destruct Choice as[(_ & P & N)|(_ & Mem)];[rewrite P,N;right;exact(conj Lo Hi)|].
rewrite Mem;change(YaEN lo hi 160
(theWord(memory parsed(br+n2w 160)%w))(theWord(memory parsed(br+n2w 168)%w))).
rewrite !Keep by(rewrite Yq by(pose proof(w2n_lt fp);lia);lia).
exact InitialSpan.
- split;[exact Ws|split;[exact Cw|split;[exact Finish|split;[reflexivity|]]]].
split.
+ intros key w NotValue NotOcc W.
apply YcI;[congruence|apply YcI;[congruence|exact W]].
+ split.
* intros key w NotValue NotOcc W;unfold Ya.
destruct Preserved as[L _ _];rewrite L by exact NotOcc.
unfold to_write;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[congruence|].
destruct(decide _)as[E|_];[congruence|exact W].
* intros a[Below|Above]P' N';rewrite Frame by assumption;
[exact(Keep a Below)|exact(KeptAbove a Above)].
Qed.

Import Ast.
Import QDf Qax Qbw QbU QJ Qaf QcJ.
End QcqB.
