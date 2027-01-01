From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0006 ProofBatch0002 ProofBatch0011 ProofBatch0046 ProofBatch0047 ProofBatch0010 ProofBatch0005 ProofBatch0001 ProofBatch0060 ProofBatch0029 ProofBatch0038 ProofBatch0021 ProofBatch0146 ProofBatch0067 ProofBatch0012 ProofBatch0044 ProofBatch0009 ProofBatch0040 ProofBatch0013 ProofBatch0068 ProofBatch0184 ProofBatch0020 ProofBatch0028 ProofBatch0004 ProofBatch0007 ProofBatch0008 ProofBatch0014 ProofBatch0017 ProofBatch0018 ProofBatch0019 ProofBatch0154 ProofBatch0041 ProofBatch0043 ProofBatch0042 ProofBatch0026 ProofBatch0032 ProofBatch0052 ProofBatch0024 ProofBatch0023 ProofBatch0155 ProofBatch0076 ProofBatch0161 ProofBatch0162 ProofBatch0071 ProofBatch0072 ProofBatch0080 ProofBatch0074 ProofBatch0079 ProofBatch0057 ProofBatch0054 ProofBatch0063 ProofBatch0078 ProofBatch0055 ProofBatch0070 ProofBatch0051 ProofBatch0069 ProofBatch0089 ProofBatch0084 ProofBatch0064 ProofBatch0059 ProofBatch0058 ProofBatch0081 ProofBatch0135 ProofBatch0167 ProofBatch0168 ProofBatch0034 ProofBatch0039 ProofBatch0087 ProofBatch0145 ProofBatch0120 ProofBatch0119 ProofBatch0036 ProofBatch0035 ProofBatch0106 ProofBatch0075 ProofBatch0022 ProofBatch0025 ProofBatch0045 ProofBatch0053 ProofBatch0065 ProofBatch0085 ProofBatch0093 ProofBatch0128 ProofBatch0130 ProofBatch0134 ProofBatch0061 ProofBatch0139 ProofBatch0137 ProofBatch0138 ProofBatch0115 ProofBatch0114 ProofBatch0125 ProofBatch0062 ProofBatch0140 ProofBatch0037 ProofBatch0073 ProofBatch0151 ProofBatch0105 ProofBatch0156 ProofBatch0158 ProofBatch0088 ProofBatch0159 ProofBatch0176 ProofBatch0113 ProofBatch0112 ProofBatch0133 ProofBatch0126 ProofBatch0104 ProofBatch0077 ProofBatch0132 ProofBatch0083 ProofBatch0056 ProofBatch0049 ProofBatch0090 ProofBatch0129 ProofBatch0103 ProofBatch0095 ProofBatch0172 ProofBatch0173 ProofBatch0050 ProofBatch0111 ProofBatch0091 ProofBatch0152 ProofBatch0118 ProofBatch0131 ProofBatch0124 ProofBatch0141 ProofBatch0142 ProofBatch0082 ProofBatch0096 ProofBatch0102 ProofBatch0098 ProofBatch0092 ProofBatch0123 ProofBatch0097 ProofBatch0116 ProofBatch0099 ProofBatch0066 ProofBatch0100 ProofBatch0101 ProofBatch0086 ProofBatch0122 ProofBatch0121 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0117 ProofBatch0127 ProofBatch0144 ProofBatch0109 ProofBatch0094 ProofBatch0107 ProofBatch0108.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast Basic HostMemory GasLimit.
From Galette.HOL.src.list.src Require list rich_list.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation.
From Stdlib Require Lia List Relations ZArith.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From InitE Require Parameters.
Module QeqE.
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
Import QN QT QU Qam QZ Qa1 QaK QaO Qny Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQE QQ Qae Qad Qix Qbe Qr7 Qaa QaQ.
Import alignment.
Import list.
Import QQE QQ Qae Qad Qix Qbe Qr7 Qaa QaB.
Import Qd25 Q0v QUs QaZ.
  Lemma YmmE {F}(s t:state 64 F)l hp data count w:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->8*w*count*2<dimword 64 ->Yl s l 0=panSem.Word data ->aligned 3 data ->aligned 3 hp ->w2n data+8*w*count<=w2n hp ->w2n l+24<=w2n hp ->Ya s(strlit "esz")(n2w(8*w)) ->Ya s(strlit "cap")(n2w count) ->Ya s(strlit "n")(n2w count) ->Ya s(strlit "l")l ->evaluate(YdUe,s)=(None,t) ->forall j,j<w*count ->memory t(hp+n2w(8*j))%w=memory s(data+n2w(8*j))%w.
Proof.
intros M Hp Limit Size Base0 Ad Ah Old Head Es Cap N L Run;set(width:=8*w)in*.
cbv[YdUe Yh guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _[?e] ?tail,_)=_=>assert(A:eval s e=Some(ValWord(n2w(width*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w width:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(width*count*2))));now rewrite !word_mul_n2w);destruct(YcVf s t _ e tail _ hp M Hp Limit A Run)as(b&fin&Mb&Lb&Mem&H&Room&Hi&Tail&Mt&_&_&End)end.
rewrite w2n_n2w in Room;rewrite N.mod_small in Room by exact Size.
destruct(Ya5 _ _ _ _ Tail)as(u&Copy&Stores);destruct(Ya5 _ _ _ _ Stores)as(v&Put&SetCap).
assert(B:Ya b(strlit "np")hp/\Ya b(strlit "esz")(n2w width) /\Ya b(strlit "n")(n2w count) /\Ya b(strlit "cap")(n2w count) /\Ya b(strlit "l")l)by(unfold Ya;rewrite Lb,!FLOOKUP_UPDATE;auto).
destruct B as(Np&Esb&Nb&Cb&Lb').
assert(Bb:Yl b l 0=panSem.Word data)by(unfold Yl;rewrite Mem;exact Base0).
assert(Big:w2n hp+width*count*2<=2952790016)by(change(w2n(Yac hp(n2w(width*count*2)))<=2952790016)in Hi;lia).
lazymatch type of Copy with evaluate(Call _ _[?dst;?src;?len],_)=_=>assert(Len:eval b len=Some(ValWord(n2w(8*(w*count)))))by(cbn[eval extra.OPT_MMAP];rewrite Esb,Nb;change(Some(ValWord(((n2w width:word 64)*n2w count)%w))=Some(ValWord(n2w(8*(w*count)))));rewrite word_mul_n2w;unfold width;now rewrite N.mul_assoc);pose proof(YjeC b u dst src len data hp(w*count) (proj1 Mb)Np(fun v R=>YsQ b _ l 0 _ v Lb' Bb R)Len ltac:(change(dimword 64)with 18446744073709551616;unfold width in Big;lia)ltac:(change(dimword 64)with 18446744073709551616;unfold width in Big;lia)ltac:(change(dimword 64)with 18446744073709551616;unfold width in Big,Old;lia)ltac:(right;unfold width in Old;lia)Ad Ah Copy)as Copied;destruct(copy_call_range b u dst src len hp(width*count) (proj1 Mb)Np ltac:(rewrite Len;unfold width;now rewrite N.mul_assoc)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Copy)as(Loc&Keep)end.
assert(Lu:Ya u(strlit "l")l)by(unfold Ya;now rewrite Loc).
assert(Npu:Ya u(strlit "np")hp)by(unfold Ya;now rewrite Loc).
destruct(YbT u v _(Var Local(strlit "np"))_ hp(Ybj u _ l(n2w 0)Lu)Npu Put)as(_&Base&Other).
pose proof(proj1(Ybr _ _ _ _ Put))as Lv.
assert(Lv':Ya v(strlit "l")l)by(unfold Ya;now rewrite Lv,Loc).
assert(Cv:Ya v(strlit "cap")(n2w count))by(unfold Ya;now rewrite Lv,Loc).
lazymatch type of SetCap with evaluate(Store _ ?e,_)=_=>assert(Val:eval v e=Some(ValWord(n2w(count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Cv;change(Some(ValWord(((n2w count:word 64)*n2w 2)%w))=Some(ValWord(n2w(count*2))));now rewrite word_mul_n2w);destruct(YbT _ _ _ _ _ _(Ybj v _ l(n2w 16)Lv')Val SetCap)as(_&NewCap&OtherCap)end.
intros j J.
assert(Addr:w2n(hp+n2w(8*j))%w=w2n hp+8*j)by(apply Yq;change(dimword 64)with 18446744073709551616;unfold width in Big;nia).
assert(Away:forall off,off<=16 ->(hp+n2w(8*j))%w<>(l+n2w off)%w).
{ intros off Le Eq;apply(f_equal w2n)in Eq;rewrite Addr,Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite Mt,OtherCap,Other by(apply Away;lia);rewrite Copied by exact J;now rewrite Mem.
Qed.
Theorem YmmF {F}(s t:state 64 F)l hp data count w rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->8*w*count*2<dimword 64 ->Yl s l 0=panSem.Word data ->aligned 3 data ->aligned 3 hp ->w2n data+8*w*count<=w2n hp ->w2n l+24<=w2n hp ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w(8*w)) ->Yl s l 8=panSem.Word(n2w count) ->Yl s l 16=panSem.Word(n2w count) ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->forall j,j<w*count ->memory t(hp+n2w(8*j))%w=memory s(data+n2w(8*j))%w.
Proof.
intros M H Lim Room Base0 Ad Ah Old Head List Size N Cap Run;set(width:=8*w)in*.
set(n:=n2w count:word 64)in*;set(esz:=n2w width:word 64)in*.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&B& ->).
pose proof(YsQ s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in*.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&last&ReadCap&SeqRun& ->).
pose proof(YsQ one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l/\Ya entry(strlit "n")n/\Ya entry(strlit "cap")n/\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le&Ne&Ce&Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(YaG p q _ _ _ eq_refl SeqRun)as(g&Guard&Tail)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(Low:(n<+n)%w=false)by(rewrite word_lo_w2n,N.ltb_irrefl;reflexivity).
rewrite Low in Guard;cbn iota in Guard.
destruct(Ye0F entry g l hp count width M H Lim Room Se Ce Ne Le Guard)as(Data&Cap' &Bindings&Span&Keep).
pose proof(YmmE entry g l hp data count w M H Lim Room Base0 Ad Ah Old Head Se Ce Ne Le Guard)as Rows.
assert(Lg:Ya g(strlit "l")l/\Ya g(strlit "n")n/\Ya g(strlit "esz")esz)by(unfold Ya;rewrite !Bindings;auto).
destruct Lg as(Lg&Ng&Sg).
destruct(Yc4 _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(YbT _ _ _ _ _ _(Ybj g _ l(n2w 8)Lg) (Ybj g _ n(n2w 1)Ng)Put)as(_&New&Other).
pose proof(proj1(Ybr _ _ _ _ Put))as Loc.
assert(Lu:Ya u(strlit "l")l/\Ya u(strlit "n")n/\Ya u(strlit "esz")esz)by(unfold Ya;rewrite Loc;auto).
destruct Lu as(Lu&Nu&Su).
assert(Du:Yl u l 0=panSem.Word hp).
{ unfold Yl;rewrite Other;[exact Data|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u(Op Add[?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn[eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn[eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(YsQ u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as<- <-;intros j J.
change(memory u(hp+n2w(8*j))%w=memory entry(data+n2w(8*j))%w).
assert(Addr:w2n(hp+n2w(8*j))%w=w2n hp+8*j)by(apply Yq;change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;unfold width in Span;nia).
rewrite Other;[exact(Rows j J)|].
intro Eq;apply(f_equal w2n)in Eq;rewrite Addr,Yq in Eq by(change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QeqE.
Module QeqF.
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
Import QN QT QU Qda Qaa QaO QaK Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qf0 QaZ Qab Qam QZ QQ Qad Qae QaK Qax QarK QvO Q0w Qgw QaQ QeqC QeqE.
Import alignment.
Import Lia.
Open Scope N_scope.
  Definition YBv {F}(s:state 64 F)(l hp:word 64)(top:N):Prop:=exists data n cap,YeR s l data n cap/\n<=cap/\0<cap/\w2n l+24<=w2n data/\w2n data+40*cap<=w2n hp/\aligned 3 data/\stepped s data 40 n top.
Lemma YmmG {F}(s:state 64 F)l hp top data n cap:YBv s l hp top ->YeR s l data n cap ->n<dimword 64 ->w2n hp<=w2n Yy ->n<=top+1.
Proof.
intros(d&m&c& (D&M&C) &Le&_&_&Fit&_&St)(_&N&_)Small Hi;unfold Yl in M,N;rewrite M in N;injection N as N.
change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616 in*.
change(dimword 64)with 18446744073709551616 in N;rewrite !N.mod_small in N by lia.
rewrite<-N;exact(Ymm4 s d 40 m top St).
Qed.
Lemma slot_addr(b:word 64)k:w2n b+k<dimword 64 ->w2n(b+n2w k)%w=w2n b+k.
Proof. intros H;apply Yq;exact H. Qed.
  Definition YmmH {F}(t:state 64 F)(l:word 64)(rv:v 64):=exists d m c j,YeR t l d m c/\j<c/\w2n d+40*c<=2952790016/\rv=ValWord(d+n2w(j*40))%w.
  Definition YmmI {F}(s t:state 64 F)(l hp:word 64):=forall d,Yl t l 0=panSem.Word d ->(Yl s l 0=panSem.Word d/\Yl t l 16=Yl s l 16) \/w2n hp<=w2n d.
Lemma YmmJ {F}(s t:state 64 F)l data hp n cap(idx:word 64)rv:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->Ya s(strlit "idx")idx ->YeR s l data n cap ->n<=cap ->0<cap ->w2n l+24<=w2n data ->w2n data+40*cap<=w2n hp ->aligned 3 data ->stepped s data 40 n(w2n idx) ->(forall i,i<n ->Yl s data(i*40)<>panSem.Word idx) ->evaluate(Y86,s)=(Some(panSem.Return rv),t) ->Yl t l 8=panSem.Word(n2w(n+1)) /\YmmB s t l data cap hp(w2n idx) /\(YmmH t l rv/\YmmI s t l hp) /\ forall later:word 64,w2n hp<=w2n later ->(n=cap ->w2n hp+80*cap<=w2n later) ->YBv t l later(w2n idx).
Proof.
intros M H Al High L W Id(D&Nn&K)Le Pos Below Fit Ad St Absent E.
change(w2n Yy)with 2952790016 in High.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&body&ls&rt&slot&z&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Post:exists base slots,slot=ValWord(base+n2w n*n2w 40)%w/\Yl z l 0=panSem.Word base/\Yl z l 8=panSem.Word(n2w(n+1)) /\Yl z l 16=panSem.Word(n2w slots) /\ (forall i,i<n ->Yl z base(i*40)=Yl s data(i*40)) /\n+1<=slots/\w2n l+24<=w2n base/\(forall later:word 64,w2n hp<=w2n later ->(n=cap ->w2n hp+80*cap<=w2n later) ->w2n base+40*slots<=w2n later) /\aligned 3 base/\w2n base+40*slots<=2952790016/\ (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n l \/w2n l+24<=w2n a) ->memory z a=memory s a) /\((base=data/\n<cap/\slots=cap) \/base=hp)).
{ destruct(N.eq_dec n cap)as[-> |Ne].
- destruct(Ye0G entry z l hp cap 40 slot M H High ltac:(change(dimword 64)with 18446744073709551616;lia)eq_refl eq_refl Nn K Call)as(-> &D1&N1&K1&Span&Fz).
pose proof(YmmF entry z l hp data cap 5 _ M H High ltac:(change(dimword 64)with 18446744073709551616;lia)D Ad Al ltac:(lia)ltac:(lia)eq_refl eq_refl Nn K Call)as Rows.
change(w2n Yy)with 2952790016 in Span.
exists hp,(cap*2);split;[reflexivity|split;[exact D1|split;[exact N1|split;[exact K1|split;[|split;[lia|split;[lia|split;[intros later _ Room;specialize(Room eq_refl);lia|split;[exact Al|split;[lia|split;[|right;reflexivity]]]]]]]]]]].
2:{ intros a Hi Side;apply Fz;[left;exact Hi|intros o O Eq;apply(f_equal w2n)in Eq].
destruct O as[<-|[<-|[<-|[]]]];rewrite slot_addr in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold Yl;replace(i*40)with(8*(5*i))by lia;exact(Rows(5*i)ltac:(lia)).
- assert(Lt:w2n(n2w n:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite !N.mod_small by lia;lia).
destruct(YcNh entry z l data(n2w n)(n2w cap)(n2w 40)slot eq_refl eq_refl D Nn K Lt Call)as(-> &N1&Keep).
assert(Hd:forall o,o<=16 ->o<>8 ->Yl z l o=Yl s l o).
{ intros o O Q;unfold Yl;apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite !slot_addr in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists data,cap;split;[reflexivity|split;[rewrite Hd by lia;exact D|split;[rewrite word_add_n2w in N1;exact N1|split;[rewrite Hd by lia;exact K|]]]].
split;[|split;[lia|split;[exact Below|split;[intros later Grow _;lia|split;[exact Ad|split;[lia|split;[|left;split;[reflexivity|split;[lia|reflexivity]]]]]]]]].
2:{ intros a Hi Side;apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite slot_addr in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros i I;unfold Yl;apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite !slot_addr in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct Post as(base&slots& -> &D1&N1&K1&Rows&Size&Below1&Fit1&Ab&Cap1&Fz&Where).
destruct(Yc4 _ _ _ _ _ _ Tail)as(u&Put&Back).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(Se:Ya writer(strlit "e")(base+n2w n*n2w 40)%w)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ix:Ya writer(strlit "idx")idx)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
destruct(YbT writer u(loc "e")(loc "idx")_ idx Se Ix Put)as(_&New&Cells).
rewrite word_mul_n2w in New,Cells.
pose proof(proj1(Ybr _ _ _ _ Put))as LU.
rewrite evaluate_eqn in Back;cbn[evaluate_body loc eval]in Back;rewrite LU,Se in Back;injection Back as Er Eu.
assert(Mu:memory last=memory u)by(rewrite<-Eu;reflexivity).
assert(Same:forall b o,(w2n b+o<w2n base \/w2n base<=w2n b+o<w2n base+n*40) ->w2n b+o<=2952790016 ->Yl last b o=Yl z b o).
{ intros b o Off Top;unfold Yl;rewrite Mu;apply Cells;intro Eq;apply(f_equal w2n)in Eq.
rewrite !slot_addr in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[change(Yl last l 8=panSem.Word(n2w(n+1)));rewrite Same by lia;exact N1|split;[|split;[|intros later Grow Room;specialize(Fit1 later Grow Room)]]].
{ change(YmmB s last l data cap hp(w2n idx)).
assert(Put1:forall a,w2n a<>w2n base+n*40 ->memory last a=memory z a).
{ intros a Ne;rewrite Mu;apply Cells;intro Eq;apply(f_equal w2n)in Eq;rewrite slot_addr in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- intros i I.
assert(Adr:w2n(data+n2w(i*40))%w=w2n data+i*40)by(apply slot_addr;change(dimword 64)with 18446744073709551616;lia).
destruct Where as[(-> &Lt&_)| ->].
+destruct(N.eq_dec i n)as[-> |Ne].
*right;exists idx;split;[unfold Yl;rewrite Mu;exact New|split;[exact(Ymm7 s data 40 n idx St Absent)|apply N.le_refl]].
*left;unfold Yl;rewrite Put1 by(rewrite Adr;lia);apply Fz;rewrite Adr;lia.
+left;unfold Yl;rewrite Put1 by(rewrite Adr;lia);apply Fz;rewrite Adr;lia.
- intros a Hi Side Out;rewrite Put1;[exact(Fz a Hi Side)|destruct Where as[(-> &Lt&_)| ->];lia]. }
{ change(YmmH last l rv/\YmmI s last l hp);split.
2:{ intros d Ed;rewrite Same,D1 in Ed by lia;injection Ed as<-;destruct Where as[(-> &_& ->)| ->];[left;split;[exact D|rewrite Same,K1,K by lia;reflexivity]|right;lia]. }
exists base,(n+1),slots,n;split;[split;[|split]|split;[lia|split;[exact Cap1|]]].
- rewrite Same by lia;exact D1.
- rewrite Same by lia;exact N1.
- rewrite Same by lia;exact K1.
- rewrite<-Er,<-word_mul_n2w;reflexivity. }
exists base,(n+1),slots;split;[split;[|split]|].
- change(Yl last l 0=panSem.Word base);rewrite Same by lia;exact D1.
- change(Yl last l 8=panSem.Word(n2w(n+1)));rewrite Same by lia;exact N1.
- change(Yl last l 16=panSem.Word(n2w slots));rewrite Same by lia;exact K1.
- split;[exact Size|split;[lia|split;[exact Below1|split;[exact Fit1|split;[exact Ab|]]]]].
refine(Ymm8 s last data base 40 n idx St Absent _ _).
+intros i I;rewrite Same by lia;exact(Rows i I).
+unfold Yl;rewrite Mu;exact New.
Qed.
End QeqF.
Module QeqG.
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
Import QN QT Qbe Qf0 Qab QaQ Qad.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qad Qm0 Qcz.
Import Classical.
Import Qcg Qad QAf.
Import List.
Import Base.
Import Qay QbM QaP.
Import IRPreSettled Q83 QdVU.
Import Qm0 Qcz Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qvg QqU QtM Qab.
Import lemmas.
Import Q0l Qa9 Qat QdVY Qcz Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import Qks QeN Qat.
Import QqU SiteTracker Qvg Qjy.
Import QdVY Qcz Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qeon Qvg QeqC QeqF Qeq9 Qpa Qth Qks.
Open Scope N_scope.
  Definition YXX {F}(s:state 64 F)hp top T:=Yhr s T(n2w 32*n2w 8)%w(fun l=>YBv s l hp top).
Definition YsV {F}(s:state 64 F)hp acc top:=Yhr s acc(n2w 20*n2w 8)%w(fun rec=>forall T,memory s rec=Word T ->YXX s hp top T).
Lemma YmmK {F}(s:state 64 F)tab bits P Q:Yhr s tab bits P ->Yhr s tab bits Q ->Yhr s tab bits(fun v=>P v/\Q v).
Proof.
intros(n1&k1&A1&B1&H1)(n2&k2&A2&B2&H2).
assert(n2=n1)by(destruct A1 as(_&A1),A2 as(_&A2);rewrite A1 in A2;now injection A2).
assert(k2=k1)by(destruct B1 as(_&B1),B2 as(_&B2);rewrite B1 in B2;now injection B2).
subst n2 k2;exists n1,k1;split;[exact A1|split;[exact B1|]].
intros i v I Tg V;split;[exact(H1 i v I Tg V)|exact(H2 i v I Tg V)].
Qed.
Lemma YmmL {F}(s:state 64 F)tab bits(P Q:word 64->Prop):(forall v,P v ->Q v) ->Yhr s tab bits P ->Yhr s tab bits Q.
Proof. intros W(n&k&A&B&H);exists n,k;split;[exact A|split;[exact B|intros i v I Tg V;exact(W v(H i v I Tg V))]]. Qed.
Lemma YmmM {F}(s:state 64 F)tab(P Q:word 64->Prop):(forall v,P v ->Q v) ->YmE s tab P ->YmE s tab Q.
Proof.
intros W[E|(bytes&nodes&root&live&tag&A&B&C&D&E&G&H)];[left;exact E|right].
exists bytes,nodes,root,live,tag;do 6(split;[assumption|]);intros i v Li Ti V;exact(W v(H i v Li Ti V)).
Qed.
Lemma YmmN {F}(s:state 64 F)out hp top l:w2n hp<=w2n Yy ->YBv s l hp top ->short_at(top+1)s out l.
Proof.
intros Hi St data used slots Cnt(V&_)_;exact(YmmG s l hp top data used slots St V Cnt Hi).
Qed.
  Theorem YmmO {F}(X:word 64->N->Prop)(s0 s:state 64 F)hp rows R out dir top:Yd6 X s0 s hp rows R out ->YgV s hp dir rows R X ->YsV s hp dir top ->Ymly(top+1)s out dir.
Proof.
intros Inv(_&_&Acc)Steps.
pose proof Inv as(((Rows&_) &_) & (_&_&_&_&_&_&_&Hi)).
unfold Ymly;destruct Acc as[(ks&ns&ord&half&_&_&Empty&_)|(Owned&Values)];[left;exact Empty|].
refine(YbnU s dir hp 20 24 _ _ Owned(YmmL _ _ _ _ _ _(YmmK _ _ _ _ _ Values Steps))).
intros rec((r&Hr) &Deep)T At.
destruct(Rows rec r Hr)as(Gr&_& (B32&Row&_) &_).
rewrite Gr in At;injection At as<-.
refine(YmmM _ _ _ _(fun l=>YmmN s out hp top l Hi)(YXk s hp r _ _ _ Row(Deep _ Gr))).
rewrite B32;reflexivity.
Qed.
End QeqG.
Module QeqH.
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
Import QN QT Qaa Qbe Qf0 QaZ Qab QZ QaQ Qgw Qad.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ QJ QeQ Qg2 QaP Qad Qm0 Qcz.
Import Classical.
Import Qcg Qad QAf.
Import List.
Import Base.
Import Qay QbM QaP.
Import IRPreSettled Q83 QdVU.
Import Qm0 Qcz Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QqU QtM Qab QlC.
Import lemmas.
Import Q0l Qaa QaL QZ Qa9 Qat QdVY Qcz Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import QeN Qat.
Import QqU SiteTracker Qjy.
Import QdVY Qcz Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qeon QaL QeqC QeqF Qeq9 Qpa.
Open Scope N_scope.
Import QeqG Qbg Qfg QD6 Qaa Qau QtM QCe Qkk QIe QxX QlC Qgw QeE QdQ.
Open Scope N_scope.
  Lemma owned_mono {F}(s:state 64 F)tab bits(P Q:word 64->Prop):(forall v,P v ->Q v) ->Yhr s tab bits P ->Yhr s tab bits Q.
Proof. exact(YmmL s tab bits P Q). Qed.
Lemma YmmP {F}(s:state 64 F)l hp hp' top top':w2n hp<=w2n hp' ->top<=top' ->YBv s l hp top ->YBv s l hp' top'.
Proof.
intros H T(data&n&cap&V&Le&Pos&Low&High&Al&St);exists data,n,cap.
split;[exact V|split;[exact Le|split;[exact Pos|split;[exact Low|split;[lia|split;[exact Al|exact(Ymm5 s data 40 n top top' T St)]]]]]].
Qed.
Theorem YmmQ {F}(s:state 64 F)hp hp' acc top top':w2n hp<=w2n hp' ->top<=top' ->YsV s hp acc top ->YsV s hp' acc top'.
Proof.
intros H T B;refine(owned_mono s acc _ _ _ _ B);intros rec Q tab At;refine(owned_mono s tab _ _ _ _(Q tab At)).
intros l;exact(YmmP s l hp hp' top top' H T).
Qed.
Lemma cell_kept {F}(s t:state 64 F)b len off:(forall a,YD b len a ->memory t a=memory s a) ->off+8<=len ->w2n b+len<=dimword 64 ->Yl t b off=Yl s b off.
Proof.
intros K Lt Fit;unfold Yl;apply K;unfold YD;pose proof(w2n_lt b)as Hb.
rewrite Yq by lia;lia.
Qed.
Lemma YmmR {F}(s t:state 64 F)tab ns nx cap bits(P Q:word 64->Prop):Yan s tab 40 ns ->Yan s tab 64 nx ->w2n nx<=cap ->w2n tab+88<=dimword 64 ->w2n ns+(cap+1)*32<=dimword 64 ->memaddrs t=memaddrs s ->(forall a,YD tab 88 a ->memory t a=memory s a) ->(forall a,YD ns((cap+1)*32)a ->memory t a=memory s a) -> (forall v,P v ->Q v) ->Yhr s tab bits P ->Yhr t tab bits Q.
Proof.
intros Ns Nx Le Ft Fn Dom Kt Kn W(n1&k1& (D1&A1) & (D2&B1) &H).
assert(n1=ns)by(destruct Ns as(_&E);rewrite E in A1;now injection A1).
assert(k1=nx)by(destruct Nx as(_&E);rewrite E in B1;now injection B1).
subst n1 k1;exists ns,nx.
split;[split;[rewrite Dom;exact D1|rewrite(cell_kept s t tab 88 40 Kt ltac:(lia)Ft);exact A1]|].
split;[split;[rewrite Dom;exact D2|rewrite(cell_kept s t tab 88 64 Kt ltac:(lia)Ft);exact B1]|].
assert(Node:forall i off,0<w2n i<w2n nx ->off+8<=32 ->memory t(Yb6 ns i(n2w off))=memory s(Yb6 ns i(n2w off))).
{ intros i off Bi Bo;apply Kn;unfold YD;rewrite(node_field_unsigned' ns i cap off Fn ltac:(lia)ltac:(lia));nia. }
intros i v Bi Tg V;unfold YfZ in Tg,V;rewrite Node in Tg by(exact Bi||lia);rewrite Node in V by(exact Bi||lia);exact(W v(H i v Bi Tg V)).
Qed.
Lemma YmmS {F}(s t:state 64 F)l hp top:w2n l+24<=dimword 64 -> (forall a,YD l 24 a ->memory t a=memory s a) -> (forall data n cap a,YeR s l data n cap ->n<=cap ->w2n data+40*cap<=w2n hp ->YD data(cap*40)a ->memory t a=memory s a) ->YBv s l hp top ->YBv t l hp top.
Proof.
intros Fl Kl Kd(data&n&cap&V&Le&Pos&Low&High&Al&St);exists data,n,cap.
pose proof(w2n_lt hp)as Hh.
split;[destruct V as(V1&V2&V3);unfold YeR;rewrite !(fun o B=>cell_kept s t l 24 o Kl B Fl)by lia;split;[exact V1|split;[exact V2|exact V3]]|].
split;[exact Le|split;[exact Pos|split;[exact Low|split;[exact High|split;[exact Al|]]]]].
refine(Ymm6 s t data data 40 n top _ St).
intros i Bi;refine(cell_kept s t data(cap*40)(i*40)(fun a=>Kd data n cap a V Le High)_ _);nia.
Qed.
Lemma YmmT {F}(s:state 64 F)tab ks ns ord pos size stride cap free nx:YdN s tab ks ns ord pos size stride cap ->Ydd s tab free nx cap stride ->Yan s tab 40 ns/\Yan s tab 64 nx/\Yl s tab 80=Word(n2w cap) /\w2n tab+88<=dimword 64/\w2n ns+(cap+1)*32<=dimword 64.
Proof.
intros((R1&R2&R3) &_&_&_&_&_&_&_&Ns&_)Head.
pose proof(w2n_lt Yy)as HL.
split;[exact Ns|split;[exact(Head 64 nx ltac:(auto))|split;[exact(proj2(Head 80(n2w cap)ltac:(auto)))|split;lia]]].
Qed.
Lemma YmmU {F}(s:state 64 F)hp acc owns vals:YTJ s hp acc owns vals ->exists ks ns ord cap nx,Yan s acc 40 ns/\Yan s acc 64 nx/\w2n nx<=cap/\w2n acc+88<=dimword 64/\w2n ns+(cap+1)*32<=dimword 64/\ (forall b n,Yr5 acc ks ns ord cap 24 b n ->YT2 s hp acc 20 24 owns b n) /\ Yhr s acc(n2w 20*n2w 8)%w vals.
Proof.
intros[(ks&ns&ord&half&Lay&Head&_&Half&_&_&_&Top&Sep)|((ks&ns&ord&half&pos&nx&Sep&Ready& (_&Nx) &_&Half&_&_&_&Top) &Values)].
- pose proof(YmmT s acc ks ns ord _ 20 24 _ _ _ Lay Head)as(Ns&N64&Cap&F1&F2).
assert(One1:w2n(n2w 1:word 64)=1)by reflexivity.
exists ks,ns,ord,(2*half),(n2w 1);split;[exact Ns|split;[exact N64|split;[lia|split;[exact F1|split;[exact F2|split]]]]].
+intros b n Seg;exists ks,ns,ord,(n2w 0),(2*half);split;[exact Lay|split;[exact Top|split;[lia|split;[exact Cap|split;[exact Sep|exact Seg]]]]].
+exists ns,(n2w 1);split;[exact Ns|split;[exact N64|intros i v Bi;lia]].
- pose proof(proj1 Ready)as(Lay&Head).
pose proof(YmmT s acc ks ns ord _ 20 24 _ _ _ Lay Head)as(Ns&N64&Cap&F1&F2).
exists ks,ns,ord,(2*half),nx;split;[exact Ns|split;[exact N64|split;[exact Nx|split;[exact F1|split;[exact F2|split;[|exact Values]]]]]].
intros b n Seg;exists ks,ns,ord,pos,(2*half);split;[exact Lay|split;[exact Top|split;[lia|split;[exact Cap|split;[exact Sep|exact Seg]]]]].
Qed.
  Theorem YmmV {F}(X:word 64->N->Prop)(s0 s t:state 64 F)hp rows R out acc top:Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->memaddrs t=memaddrs s ->Ycf(Ynj s hp acc rows R X)s t ->YsV s hp acc top ->YsV t hp acc top.
Proof.
intros Inv(_&_&Acc)Dom Keep Steps.
pose proof Inv as(((Rows&_) &_) & (Below&Data&_&Formed&_&_&_&Hi)).
pose proof(w2n_lt hp)as Hh.
destruct(YmmU s hp acc _ _ Acc)as(ks&ns&ord&cap&nx&Ns&Nx&Le&F1&F2&Piece&Values).
refine(YmmR s t acc ns nx cap _ _ _ Ns Nx Le F1 F2 Dom _ _ _(YmmK _ _ _ _ _ Values Steps)).
{ intros a Ca;exact(Keep acc 88 a(or_intror(Piece _ _(or_introl(conj eq_refl eq_refl))))Ca). }
{ intros a Ca;exact(Keep ns((cap+1)*32)a(or_intror(Piece _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))))Ca). }
intros rec((r&Hr) &Deep)tab At.
destruct(Rows rec r Hr)as(Gr&_& (B32&Row&_&Owned) &_&R88&R24).
assert(Kr:forall b n a,YV r b n ->YD b n a ->memory t a=memory s a).
{ intros b n a Seg Ca;exact(Keep b n a(or_introl(or_intror(ex_intro _ rec(ex_intro _ r(conj Hr(or_intror Seg))))))Ca). }
assert(Same:memory t rec=memory s rec).
{ apply(Keep rec 24);[left;right;exists rec,r;split;[exact Hr|left;split;reflexivity]|unfold YD;lia]. }
rewrite Same,Gr in At;injection At as<-;specialize(Deep _ Gr).
destruct Row as((_&_&_& (_&_&_&_&_&pos&rn&live&slots&Lay&Head&_&_& (_&Rn) &_)) &_).
destruct(YmmT s _ _ _ _ _ _ _ _ _ _ Lay Head)as(Ns' &Nx' &_&F1' &F2').
unfold YXX in*.
refine(YmmR s t _ _ rn _ _ _ _ Ns' Nx' Rn F1' F2' Dom _ _ _(YmmK _ _ _ _ _ Owned Deep)).
{ intros a Ca;exact(Kr _ _ a(or_introl(conj eq_refl eq_refl))Ca). }
{ intros a Ca;exact(Kr _ _ a(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))Ca). }
intros l(Rl&St).
destruct(Below l 24 Rl)as(_&_&L3).
refine(YmmS s t l hp top ltac:(lia)_ _ St).
{ intros a Ca;refine(Keep l 24 a(or_introl(or_introl(conj Rl _)))Ca);lia. }
intros data n cp a V Lc High Ca.
destruct(Formed l Rl)as(d' &u' &sl&Form).
pose proof(Data l d' u' sl Rl Form)as Rd.
destruct(Below d'(sl*40)Rd)as(_&_&D3).
destruct Form as((V1&_&V3) &_).
destruct V as(W1&_&W3).
rewrite V1 in W1;injection W1 as<-.
rewrite V3 in W3;injection W3 as W3.
rewrite !N.mod_small in W3 by(change(dimword 64)with 18446744073709551616 in*;lia).
subst cp;refine(Keep d'(sl*40)a(or_introl(or_introl(conj Rd _)))Ca);lia.
Qed.
  Theorem YmmW {F}(X:word 64->N->Prop)(s0 s t:state 64 F)hp high rows R out acc top:Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->memaddrs t=memaddrs s ->Ycf(Ynj s hp acc rows R X)s t ->w2n hp<=w2n high ->YsV t high acc top ->YsV s hp acc top.
Proof.
intros Inv(_&_&Acc)Dom Keep Later Steps.
pose proof Inv as(((Rows&_) &_) & (Below&Data&_&Formed&_&_&_&Hi)).
pose proof(w2n_lt hp)as Hh;pose proof(w2n_lt high)as Hhi.
destruct(YmmU s hp acc _ _ Acc)as(ks&ns&ord&cap&nx&Ns&Nx&Le&F1&F2&Piece&Values).
assert(Kt:forall a,YD acc 88 a ->memory t a=memory s a)by(intros a Ca;exact(Keep acc 88 a(or_intror(Piece _ _(or_introl(conj eq_refl eq_refl))))Ca)).
assert(Kn:forall a,YD ns((cap+1)*32)a ->memory t a=memory s a)by(intros a Ca;exact(Keep ns((cap+1)*32)a(or_intror(Piece _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))))Ca)).
assert(Nst:Yan t acc 40 ns)by(destruct Ns as(D&E);split;[rewrite Dom;exact D|rewrite(cell_kept s t acc 88 40 Kt ltac:(lia)F1);exact E]).
assert(Nxt:Yan t acc 64 nx)by(destruct Nx as(D&E);split;[rewrite Dom;exact D|rewrite(cell_kept s t acc 88 64 Kt ltac:(lia)F1);exact E]).
refine(owned_mono s acc _ _ _ _(YmmK _ _ _ _ _ Values(YmmR t s acc ns nx cap _ _ _ Nst Nxt Le F1 F2(eq_sym Dom) (fun a Ca=>eq_sym(Kt a Ca))(fun a Ca=>eq_sym(Kn a Ca))(fun v H=>H)Steps))).
intros rec((r&Hr) &Deep)tab At.
destruct(Rows rec r Hr)as(Gr&_& (B32&Row&_&Owned) &_&R88&R24).
assert(Kr:forall b n a,YV r b n ->YD b n a ->memory t a=memory s a).
{ intros b n a Seg Ca;exact(Keep b n a(or_introl(or_intror(ex_intro _ rec(ex_intro _ r(conj Hr(or_intror Seg))))))Ca). }
assert(Same:memory t rec=memory s rec).
{ apply(Keep rec 24);[left;right;exists rec,r;split;[exact Hr|left;split;reflexivity]|unfold YD;lia]. }
rewrite Gr in At;injection At as<-;rewrite Same in Deep;specialize(Deep _ Gr).
destruct Row as((_&_&_& (_&_&_&_&_&pos&rn&live&slots&Lay&Head&_&_& (_&Rn) &_)) &_).
destruct(YmmT s _ _ _ _ _ _ _ _ _ _ Lay Head)as(Ns' &Nx' &_&F1' &F2').
assert(Kt':forall a,YD(Yo r)88 a ->memory t a=memory s a)by(intros a Ca;exact(Kr _ _ a(or_introl(conj eq_refl eq_refl))Ca)).
pose proof(fun a Ca=>Kr _ _ a(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))Ca)as Kn'.
assert(Nst':Yan t(Yo r)40(array_nodes(table_arrays_at r)))by(destruct Ns' as(D&E);split;[rewrite Dom;exact D|rewrite(cell_kept s t _ 88 40 Kt' ltac:(lia)F1');exact E]).
assert(Nxt':Yan t(Yo r)64 rn)by(destruct Nx' as(D&E);split;[rewrite Dom;exact D|rewrite(cell_kept s t _ 88 64 Kt' ltac:(lia)F1');exact E]).
unfold YXX in*.
refine(owned_mono s _ _ _ _ _(YmmK _ _ _ _ _ Owned(YmmR t s _ _ rn _ _ _ _ Nst' Nxt' Rn F1' F2' (eq_sym Dom) (fun a Ca=>eq_sym(Kt' a Ca))(fun a Ca=>eq_sym(Kn' a Ca))(fun v H=>H)Deep))).
intros l(Rl&St).
destruct(Below l 24 Rl)as(_&_&L3).
assert(Kl:forall a,YD l 24 a ->memory t a=memory s a)by(intros a Ca;refine(Keep l 24 a(or_introl(or_introl(conj Rl _)))Ca);lia).
assert(Kd:forall data n cp,YeR t l data n cp ->w2n data+40*cp<=w2n high ->w2n data+40*cp<=w2n hp/\forall a,YD data(cp*40)a ->memory t a=memory s a).
2:{ destruct St as(data&n&cp&V&Lc&Pos&Low&High&Al&St).
destruct(Kd data n cp V High)as(High' &Kc).
assert(V':YeR s l data n cp).
{ destruct V as(W0&W1&W2);unfold YeR;rewrite<-(cell_kept s t l 24 0 Kl ltac:(lia)ltac:(lia)),<-(cell_kept s t l 24 8 Kl ltac:(lia)ltac:(lia)),<-(cell_kept s t l 24 16 Kl ltac:(lia)ltac:(lia));split;[exact W0|split;[exact W1|exact W2]]. }
exists data,n,cp;split;[exact V'|split;[exact Lc|split;[exact Pos|split;[exact Low|split;[exact High'|split;[exact Al|]]]]]].
refine(Ymm6 t s data data 40 n top _ St).
intros i Bi;symmetry;refine(cell_kept s t data(cp*40)(i*40)Kc _ _);nia. }
intros data n cp V High.
destruct(Formed l Rl)as(d' &u' &sl&Form).
pose proof(Data l d' u' sl Rl Form)as Rd.
destruct(Below d'(sl*40)Rd)as(_&_&D3).
destruct Form as((V1&_&V3) &_).
destruct V as(W1&_&W3).
rewrite(cell_kept s t l 24 0 Kl)in W1 by lia;rewrite(cell_kept s t l 24 16 Kl)in W3 by lia.
rewrite V1 in W1;injection W1 as<-.
rewrite V3 in W3;injection W3 as W3.
rewrite !N.mod_small in W3 by(change(dimword 64)with 18446744073709551616 in*;lia).
subst cp;split;[lia|intros a Ca;refine(Keep d'(sl*40)a(or_introl(or_introl(conj Rd _)))Ca);lia].
Qed.
End QeqH.
Module QeqI.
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
Import QN QT Qbe Qf0 Qab QaQ Qae.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import Base.
Import Qay QbM QaP.
Import IRPreSettled Q83 QdVU.
Import Qm0 Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qab.
Import lemmas.
Import Q0l Qa9 Qat Qae QdVY Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import QeN Qat.
Import SiteTracker Qjy.
Import QdVY Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QdgU QdVb QdhY Qeon.
Open Scope N_scope.
Import QeqA QeqG QeqH QdgU.
  Definition YmmX {F}(s:state 64 F):Prop:=exists hp acc top,Yn s hp/\FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) /\ YsV s hp acc top/\top<=8191.
Lemma YmmY {F}(y:state 64 F):YSf y ->YmmX y ->QeqA.compact_entry 8192 y.
Proof.
intros(bs&pl&rows&n&bo&arr&tx&log&buf&cell&dir&floor&packet&bytes&msg&fence&first&owns&X&Ts&_) (h&acc&top&Ptr&Bal&Steps&Bound).
exists bs,pl,rows,n,bo,arr,tx,log,buf,cell,dir,floor,packet,bytes,msg,fence,first,owns,X;split;[exact Ts|].
destruct Ts as(RS&_).
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R&Before&AI&_) &_)) &_).
unfold Yn in Ptr,H;pose proof Ptr as Same;rewrite H in Same.
pose proof(proj1 AI)as Get;rewrite Get in Bal;injection Bal as<-.
assert(Eq:h=hp).
{ injection Same;auto. }
subst h.
refine(YmmO X origin y hp src R packet dir 8191 Before AI _).
exact(YmmQ y hp hp dir top 8191(N.le_refl _)Bound Steps).
Qed.
End QeqI.
Module QeqJ.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qcl Qcn Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QY QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QY QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdTj Qcz QhT.
Import IRPreSettled.
Import words alignment.
Import QQ.
Import QT.
Import option.
Import QN QT.
Import QQ FrameIterationWork QY QJ Qak.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qcl Qcn Qfl Qcz Qcg Qvu QbM Qgc QAf.
Import QhT.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgZ QdVb Qdyc Qdye Qdyf Q83 IRPreSettled.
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
Import QT QN QJ QbY QQ Qdc Qak QY QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM Qak QG QT QN QJ QQ Qow QOD QaQ Qha Qef QhA Qkb QY QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QQ QJ QN Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QY QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ QY Qak Qem Qgc QeN Qcl Qcn Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QN QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QY QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej QhT.
Import Qab Qak QdPy QdQ9 QCZ QdPx QdPz QhT QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ Qcn Qcl Qej QcR QdQA QdTl QXS.
Import QdXK IRPreSettled.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qeos Qeol Qeoo Qeoy Qeox Qdyz.
Open Scope N_scope.
Import QepM Qeq4 Qeq8 Qeq7 Qdyg Qdgi Qak Qcl Qcn Qep0 Qdz0.
Local Abbreviation root:=QG.entry_call.
Definition storage_fixed:N:=Eval vm_compute in QepM.pair_flat exit_price.
Definition storage_rate:N:=QepM.pair_byte.
Import QeqI.
Definition list_sites(z:state 64 HostMemory.HostMemory):Prop:=forall q y,(q=Yh guestFn_add_storage_write \/q=Yh guestFn_remove_storage_write) ->reached Ybf z q y ->YmmX y.
Theorem storage_at C:300000000000<=C ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall B sys z,B=Yae \/B=sys_body ->reached root start B sys ->reached B sys Ybf z ->mapped z ->has_heap z ->pair_at 0 sys z ->list_sites z ->forall d,room sys<=room z+d ->YdR C z Ybf(storage_fixed+storage_rate*d)).
Proof.
intro Rate.
refine(Ya8 _ _ _(Yab _ _ exit_cost(Yab _ _ Ymlv(Yab _ _ Ycn Qeq3.Ymlu)))).
intros input ctxt s0 k(Term&Mid&Facts&Price)start B sys z Kind R Visit M H Pair Sites d Bound.
destruct(Mid B sys z Kind R Visit)as(Slab&Reg).
destruct(Price B sys z Kind R Visit Slab Reg)as(Entries&Index).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M0&_).
pose proof(reached_trans _ _ _ _ _ _ R Visit)as Z.
assert(Short:forall q y,(q=Yh guestFn_add_storage_write \/q=Yh guestFn_remove_storage_write) ->reached Ybf z q y ->QeqA.compact_entry 8192 y).
{ intros q y Which At;apply YmmY;[refine(Entries q y _ At)|exact(Sites q y Which At)].
destruct Which as[->| ->];[right;left|right;right;left];reflexivity. }
refine(QepM.Ymkv exit_price sys z C d M H Pair Bound _ _).
- intros x Rx Mx Hx;exact(YGH 300000000000 C x Yg6 exit_price Rate scan_floor Mx Hx(Term B sys z Kind R Visit x Rx Mx Hx)).
- exact(YlnB _ _ _ _ 300000000000 0 C scan_floor Rate(QeqB.scan_step 8192 start z M0 Z Entries Index Short)).
Qed.
Theorem transaction_storage_at C:300000000000<=C ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys z,reached root start Yae sys ->reached Yae sys Ybf z ->mapped z ->has_heap z ->list_sites z ->forall d,room sys<=room z+d ->YdR C z Ybf(storage_fixed+storage_rate*d)).
Proof.
intro Rate.
refine(Ya8 _ _ _(Yab _ _(storage_at C Rate) (Yb5t Ycn Yei))).
intros input ctxt s0 k(Cost&Pair)start sys z R V M H.
exact(Cost Yae sys z(or_introl eq_refl)R V M H(Pair sys z R V)).
Qed.
End QeqJ.
Module QeqK.
  Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaD Qc9m Qb5 Qas Qki QayN QeN QZ QT Qag QU Qb3 Qht QzC Qb6r QKz Qc57 Qc58 Qc59 Qya Qboq QQ Qek Qaf QJ Qab Qayi QY QN Qat QG QvS QayO Qayc QlC Qc5A QbqJ Qc5C Qc5B QuN Qgc Qt5 Qd3F.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Import QdIo QdIr QdgT.
  Definition YmmZ {F}(X:word 64->N->Prop)(scan s t:state 64 F):Prop:= (exists key slot idx nv ret,Ya s(strlit "addr")key/\ Ya s(strlit "slot")slot/\ Ya s(strlit "idx")idx/\ FLOOKUP(locals s)(strlit "new_value")=Some nv/\ shape_of nv=Comb[One;One;One;One] /\Ycg 20 X key/\Ycg 32 X slot/\ reached Ybf scan(Yh guestFn_add_storage_write)s/\ evaluate(Yh guestFn_add_storage_write,s)=(Some(panSem.Return ret),t)) \/ (exists ret,reached Ybf scan(Yh guestFn_remove_storage_write)s/\ evaluate(Yh guestFn_remove_storage_write,s)=(Some(panSem.Return ret),t)).
Import Qayd QRC Qc5B.
Theorem Ymma {F}(lower:N)(cut:word 64)(initial scan baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo(Carry:(word 64->N->Prop)->state 64 F->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Carry X u) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in(forall X u v,Yj v=Yj u ->Carry X u ->Carry X v) -> (forall X u v,memaddrs v=memaddrs u ->be v=be u ->Ycf X u v ->Tables X u ->Tables X v ->Yc3 u bs tx buf arr msg owns X ->FLOOKUP(globals v)(Yag true)=FLOOKUP(globals u)(Yag true) ->Yjjr cut u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->YmmZ X scan u v ->Carry X u ->Carry X v) ->mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Ybf scan ->Inv scan ->w2n bs<=w2n arr+128 ->(forall a,wanted a ->Yew owns lo bs arr buf a) -> (forall inner x s X key slot,reached Ybf scan YgN inner ->Inv inner ->reached YgN inner Yg6 x ->Inv x ->reached Yg6 x(Yh guestFn_add_storage_write)s ->Inv s ->Tables X s ->Carry X s ->Yc3 s bs tx buf arr msg owns X ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->Ycg 32 X slot) -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached Ybf scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->Inv s ->(forall a,Ya s(strlit "addr")a ->Ynr s tx a) ->Inv t) -> (forall q inner,List.In q YtO ->reached Ybf scan q inner ->lower<=clock inner ->Inv inner) /\ (forall last rv,evaluate(Ybf,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last).
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index.
assert(Frames:forall u v,Yj v=Yj u ->Inv u ->Inv v).
{ intros u v E(((X&Ts&Work&Extra) &Sep) &Obs&Snap);split;[split|].
- exists X;split;[exact(YYZ u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(Yvh u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(YmU u v msg E Sep).
- exact(conj(YtY baseline u v tx wanted Obs(YDd u v tx wanted E))(YER scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,Yj(Yj u)=Yj u)by(intros[];reflexivity).
pose proof AtStart as(((X0&T0&_) &_) &_).
pose proof(proj1(proj1 T0))as Runtime.
assert(Writes:forall inner,reached Ybf scan YgN inner ->Inv(Yj inner) ->forall x,reached YgN inner Yg6 x ->Inv(Yj x) ->YkNW lower Yg6 x Inv(Ysy YeMC)).
{ intros inner Inner StartInner.
destruct(Frames(Yj inner)inner(eq_sym(Id inner))StartInner)as(_&_&SInner).
destruct(Yh3M initial scan inner bs tx msg fence first owns(proj1 M)Root Inner Runtime SInner)as(selected&Field&SelectedKey).
pose proof(reached_trans _ _ _ _ _ _ Root Inner)as InnerRoot.
intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Cu Pin;pose proof(reached_trans _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _(Id t)).
pose proof(reached_trans _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames(Yj s)s(eq_sym(Id s))Pin)as Live.
unfold Ysy,YeMC in Allow;cbn[existsb]in Allow.
pose proof Live as(((X&Ts&Work&Extra) &Sep) &Obs&Snap).
pose proof(Yh3L scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Cu Live).
intros a Arg;unfold lookup_code in Look;destruct Qayc.storage_index_caller_checked as(_&_&_&_&_&Decl).
rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof(YhTg initial inner s a(proj1 M)InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as<-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct QayO.add_decl as(ps&sh&Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YeNQ initial scan s(proj1 M)Root R)as(caller&key&slot&idx&nv&_&_&_&A&K&I&V&Shape&_).
pose proof(Keys inner x s X key slot Inner(Frames _ inner(eq_sym(Id inner))StartInner)Item(Frames _ x(eq_sym(Id x))InvX)InItem Live Ts Extra Work A K)as Qs.
pose proof(YhTh initial inner s key(proj1 M)InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as<-.
rename selected into key;destruct CurrentKey as(outer&SlotField&Indexed).
pose proof(YhTe s bs tx buf arr msg fence first owns X key outer(proj1(proj1 Ts))Work SlotField Indexed)as Q.
assert(O:exists outer,Yl s tx 32=Word outer/\YiB s outer key)by(exists outer;auto).
destruct(YhTc initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(reached_trans _ _ _ _ _ _ Root R)Ts Sep Work Order A K I V Shape Q Qs O E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc57.storage_add_keeps_true_index as(Checked&AtTrue).
pose proof(Yao _ _ Checked(_,s)(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:Yjjr cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(Yjjs cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhbe initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X more(fun _=>False)M Base(reached_trans _ _ _ _ _ _ Root R)Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)A K I V Shape Q Qs O E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
assert(Change:YmmZ X scan s t).
{ left;exists key,slot,idx,nv,v;exact(conj A(conj K(conj I(conj V(conj Shape(conj Q(conj Qs(conj R E)))))))). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Change Extra)))|exact Stable]|exact(conj(YtY baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YIT scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps&sh&Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
destruct(YhTd initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post&Stable) &Wt& (Desc&Words) &Outer&Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
destruct ProofBatch0112.Qc58.storage_remove_keeps_true_index as(Checked&AtTrue).
pose proof(Yao _ _ Checked(_,s)(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:Yjjr cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(Yjjs cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_&_&_&Ic&Cover).
destruct(Yhbf initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X more(fun _=>False)M Root R Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))ltac:(intros a Bad;contradiction)E)as(Grow&Names& (End&_) &_).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect(or_intror(ex_intro _ v(conj R E)))Extra)))|exact Stable]|exact(conj(YtY baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YIT scan s t _ _ tx Snap E Outer))]. }
split.
- intros q0 y Q0 Ay Cy;apply(Frames(Yj y)y(eq_sym(Id y))).
exact(YlQR lower initial scan Inv(proj1 M)Root Writes(Frames scan _(Id scan)AtStart)q0 y Q0 Ay Cy).
- intros last rv Run Time.
apply(Frames(Yj last)last(eq_sym(Id last))).
pose proof(YN _ _(proj1 M)_ _ Root)as C.
refine(checked_timed_frame lower Ybf scan Inv C YeN8(Ysy YeMD)(YkNe lower Ybf scan Inv C)_ Ybf(proj1 checked_storage_scan_scopes)scan last _(reached_root _ _)Run I Time(Frames scan _(Id scan)AtStart)).
intros p Mp inner t r Ai E Good Cu Pin.
pose proof(YeNG initial inner p(proj1 M)(reached_trans _ _ _ _ _ _ Root Ai)Mp)as Eq;subst p.
exact(YkNh lower inner Inv(YN _ _ C _ _ Ai)(Writes inner Ai Pin)inner t r(reached_root _ _)E Good Cu Pin).
Qed.
End QeqK.
Module QeqL.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeN Qd7 QcT Qav Qaq Qab QbX QG QN QT Qaf QJ.
Local Abbreviation index_body:=(Yh guestFn_idx_start_storage).
Import Qayc QaX.
Import Qayi Qca QeS QTR Qds.
Definition Ymmb(f:mlstring):bool:=negb(List.existsb(Ydc f) (List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"execute_block";"incorporate_tx_into_block";"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"update_builder_from_tx"])).
Lemma Ymmc:List.forallb(YaD(invokes_name(strlit "add_storage_write"))Ymmb)(functions guestAst)=true/\ List.forallb(YaD(fun _=>false)Ymmb)(functions guestAst)=true/\ excludes_site(fun _=>false)Ymmb Ybf=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ymmd {F}(initial s en:state 64 F):code initial=Yi ->reached QG.entry_call initial Ybf s ->reached Ybf s Yyc en ->FLOOKUP(locals en)(strlit "idx")=FLOOKUP(locals s)(strlit "idx").
Proof.
intros Code Root At.
pose proof(proj1(proj2 add_site_checked))as Allowed.
pose proof(proj1(proj2(proj2 add_site_checked)))as Off.
destruct add_site_checked as((Decl&Parents) &_&_&Mark&Only&Fn).
pose proof(YN _ _ Code _ _ Root)as C.
destruct(Ygm _ _ _ Decl Parents Ybf s en Yyc C Allowed Off At Mark)as(site&caller&Site&_& [Bad|(f&args&ls&rt&Name&Here& (vs&Args&Look&Tick) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(AtCall:(invokes_name(strlit "add_storage_write"))site=true).
{ destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct Ymmc as(MarkOk&Calls&Allow).
pose proof(YMt(invokes_name(strlit "add_storage_write"))Ymmb Ybf s site caller MarkOk Calls Allow C Site AtCall)as Lex.
pose proof(Qca.lreach_sub _ _ _ _ Lex)as Member.
assert(OnlySite:List.filter(invokes_name(strlit "add_storage_write")) (Qca.subs Ybf)=[add_site])by(vm_compute;reflexivity).
assert(Unique:List.In site[add_site])by(rewrite<-OnlySite;apply List.filter_In;auto).
destruct Unique as[<-|[]].
change(strlit "add_storage_write"=strlit "add_storage_write" /\ [RField 1(Var Local(strlit "s2"));RField 1(Var Local(strlit "e"));Var Local(strlit "idx");Var Local(strlit "post_v")]=args)in Here.
destruct Here as[_<-].
cbn[extra.OPT_MMAP]in Args.
destruct(eval caller(RField 1(Var Local(strlit "s2"))))as[a|]eqn:Addr in Args;[|discriminate Args].
destruct(eval caller(RField 1(Var Local(strlit "e"))))as[k|]eqn:Key in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "idx")))as[ix|]eqn:Ix in Args;[|discriminate Args].
destruct(eval caller(Var Local(strlit "post_v")))as[pv|]eqn:Pv in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(YN _ _ C _ _ Site),Fn in Look;destruct(_&&_)%bool eqn:Shape in Look;[injection Look as<- <-|discriminate Look].
apply Bool.andb_true_iff in Shape as(_&Rel);apply bool_decide_spec in Rel.
inversion Rel;subst.
repeat match goal with H:list.LIST_REL _(_::_)(_::_)|- _=>inversion H;subst;clear H end.
match goal with H:snd(strlit "addr",One)=shape_of a|- _=>destruct(YfI a(eq_sym H))as[addr ->]end.
match goal with H:snd(strlit "slot",One)=shape_of k|- _=>destruct(YfI k(eq_sym H))as[slot ->]end.
match goal with H:snd(strlit "idx",One)=shape_of ix|- _=>destruct(YfI ix(eq_sym H))as[idx ->]end.
pose proof(YjI(strlit "idx")Ybf s add_site caller ltac:(vm_compute;reflexivity)Lex)as Keep.
change(FLOOKUP(locals caller)(strlit "idx")=Some(ValWord idx))in Ix.
rewrite<-Keep,Ix;reflexivity.
Qed.
End QeqL.
Module QeqM.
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
Import QN QT Qbe Qf0 Qab QaQ Qgw.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import Base.
Import Qay QbM QaP.
Import IRPreSettled Q83 QdVU.
Import Qm0 Qcz Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QqU QtM Qab QlC.
Import lemmas.
Import Q0l Qa9 Qat QdVY Qcz Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import Qks QeN Qat.
Import QqU SiteTracker Qjy.
Import QdVY Qcz Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qeon QeqC QeqF Qeq9 Qks.
Open Scope N_scope.
Import QeqG Qau QtM Qkk QIe QxX QlC Qgw QeqH.
Open Scope N_scope.
    Definition Ymme {F}(s:state 64 F)hp acc(rows:word 64->table_instance->Prop)R X p len:= (exists ad r,rows ad r/\((p=ad/\len=8) \/YV r p len)) \/YT2 s hp acc 20 24(YtK rows R X)p len.
Theorem Ymmf {F}(X:word 64->N->Prop)(s0 s t:state 64 F)hp later rows R out acc top:Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->memaddrs t=memaddrs s ->Ycf(Ymme s hp acc rows R X)s t -> (forall l,R l 24 ->YBv s l hp top ->YBv t l later top) ->YsV s hp acc top ->YsV t later acc top.
Proof.
intros Inv(_&_&Acc)Dom Keep Lists Steps.
pose proof Inv as(((Rows&_) &_) & (Below&_)).
pose proof(w2n_lt hp)as Hh.
destruct(YmmU s hp acc _ _ Acc)as(ks&ns&ord&cap&nx&Ns&Nx&Le&F1&F2&Piece&Values).
refine(YmmR s t acc ns nx cap _ _ _ Ns Nx Le F1 F2 Dom _ _ _(YmmK _ _ _ _ _ Values Steps)).
{ intros a Ca;exact(Keep acc 88 a(or_intror(Piece _ _(or_introl(conj eq_refl eq_refl))))Ca). }
{ intros a Ca;exact(Keep ns((cap+1)*32)a(or_intror(Piece _ _(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))))Ca). }
intros rec((r&Hr) &Deep)tab At.
destruct(Rows rec r Hr)as(Gr&_& (B32&Row&_&Owned) &_&R88&R24).
assert(Kr:forall b n a,YV r b n ->YD b n a ->memory t a=memory s a).
{ intros b n a Seg Ca;exact(Keep b n a(or_introl(ex_intro _ rec(ex_intro _ r(conj Hr(or_intror Seg)))))Ca). }
assert(Same:memory t rec=memory s rec).
{ apply(Keep rec 8);[left;exists rec,r;split;[exact Hr|left;split;reflexivity]|unfold YD;lia]. }
rewrite Same,Gr in At;injection At as<-;specialize(Deep _ Gr).
destruct Row as((_&_&_& (_&_&_&_&_&pos&rn&live&slots&Lay&Head&_&_& (_&Rn) &_)) &_).
destruct(YmmT s _ _ _ _ _ _ _ _ _ _ Lay Head)as(Ns' &Nx' &_&F1' &F2').
unfold YXX in*.
refine(YmmR s t _ _ rn _ _ _ _ Ns' Nx' Rn F1' F2' Dom _ _ _(YmmK _ _ _ _ _ Owned Deep)).
{ intros a Ca;exact(Kr _ _ a(or_introl(conj eq_refl eq_refl))Ca). }
{ intros a Ca;exact(Kr _ _ a(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))Ca). }
intros l(Rl&St).
exact(Lists l Rl St).
Qed.
Lemma Ymmg {F}(s t:state 64 F)(data:word 64)cap n top:n<=cap ->YmmA s t data cap top ->stepped s data 40 n top ->stepped t data 40 n top.
Proof.
intros Le Good St i Bi;destruct(Good i ltac:(lia))as[Same|New];[rewrite Same;exact(St i Bi)|exact New].
Qed.
  Theorem Ymmh {F}(X:word 64->N->Prop)(s0 s t:state 64 F)hp later rows R out acc top l data n cap:Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->memaddrs t=memaddrs s ->w2n hp<=w2n later ->Ycf(Ymme s hp acc rows R X)s t ->R l 24 ->YeR s l data n cap ->w2n data+40*cap<=w2n hp -> (forall b k a,R b k ->k<>96 ->~(b=l/\k=24) ->~(b=data/\k=cap*40) ->YD b k a ->memory t a=memory s a) ->YmmA s t data cap top ->YBv t l later top ->YsV s hp acc top ->YsV t later acc top.
Proof.
intros Inv Acc Dom Later Tab Rl Vl Fit Keep Good New.
refine(Ymmf X s0 s t hp later rows R out acc top Inv Acc Dom Tab _).
intros l' Rl' St.
destruct(classical_dec(l'=l))as[->|Ne];[exact New|].
pose proof Inv as(_& (Below&Data&_&Formed&_)).
pose proof(w2n_lt hp)as Hh.
destruct(Below l' 24 Rl')as(_&_&L3).
assert(Kl:forall a,YD l' 24 a ->memory t a=memory s a).
{ intros a Ca;refine(Keep l' 24 a Rl' _ _ _ Ca);[lia|intros(E&_);exact(Ne E)|intros(_&E);lia]. }
destruct St as(d&m&c&V&Lc&Pos&Low&High&Al&St).
destruct(Formed l' Rl')as(d' &u' &sl&Form).
pose proof(Data l' d' u' sl Rl' Form)as Rd.
destruct(Below d'(sl*40)Rd)as(_&_&D3).
destruct Form as((V1&_&V3) &_).
pose proof V as(W1&_&W3).
rewrite V1 in W1;injection W1 as ->.
rewrite V3 in W3;injection W3 as W3.
rewrite !N.mod_small in W3 by(change(dimword 64)with 18446744073709551616 in*;lia).
subst sl;exists d,m,c.
split;[destruct V as(V1' &V2' &V3');unfold YeR;rewrite(cell_kept s t l' 24 0 Kl ltac:(lia)ltac:(lia)),(cell_kept s t l' 24 8 Kl ltac:(lia)ltac:(lia)),(cell_kept s t l' 24 16 Kl ltac:(lia)ltac:(lia));split;[exact V1'|split;[exact V2'|exact V3']]|].
split;[exact Lc|split;[exact Pos|split;[exact Low|split;[lia|split;[exact Al|]]]]].
destruct(classical_dec(d=data/\c=cap))as[(-> & ->)|Other].
- exact(Ymmg s t data cap m top Lc Good St).
- refine(Ymm6 s t d d 40 m top _ St).
intros i Bi;refine(cell_kept s t d(c*40)(i*40)(fun a Ca=>Keep d(c*40)a Rd _ _ _ Ca)_ _);[lia|intros(_&E);lia| |nia|nia].
intros(E1&E2);apply Other;split;[exact E1|lia].
Qed.
  Theorem Ymmi {F}(X:word 64->N->Prop)(s0 s t:state 64 F)hp later rows R out acc top l:Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->memaddrs t=memaddrs s ->w2n hp<=w2n later ->R l 24 -> (exists data n cap,YeR s l data n cap/\w2n data+40*cap<=w2n hp/\YmmB s t l data cap hp top) ->YBv t l later top ->YsV s hp acc top ->YsV t later acc top.
Proof.
intros Inv Acc Dom Later Rl(data&n&cap&V&Fit&Good&Frame)New Steps.
pose proof Inv as(((Rows&Pairs) &_) & (Below&Data&Disj&Formed&_)).
pose proof(w2n_lt hp)as Hh.
destruct(Below l 24 Rl)as(_&_&L3).
assert(Rd:R data(cap*40)).
{ destruct(Formed l Rl)as(d' &u' &sl&Form);pose proof(Data l d' u' sl Rl Form)as Rd.
destruct(Below d'(sl*40)Rd)as(_&_&D3).
destruct Form as((V1&_&V3) &_);pose proof V as(W1&_&W3).
rewrite V1 in W1;injection W1 as ->;rewrite V3 in W3;injection W3 as W3.
rewrite !N.mod_small in W3 by(change(dimword 64)with 18446744073709551616 in*;lia).
subst sl;exact Rd. }
assert(Other:forall b k a,w2n b+k<=w2n hp ->YU b k l 24 ->YU b k data(cap*40) ->YD b k a ->memory t a=memory s a).
{ intros b k a Hi A1 A2 Ca;unfold YU,YD in*;apply Frame;lia. }
refine(Ymmh X s0 s t hp later rows R out acc top l data n cap Inv Acc Dom Later _ Rl V Fit _ Good New Steps).
- intros b k a[(rec&r&Hr&Seg)|Piece]Ca.
+destruct(Rows rec r Hr)as(_&_& (_&Row&Apart&_) &Out&R88&R24).
destruct Seg as[(-> & ->)|Seg].
*refine(Other rec 8 a ltac:(lia)_ _ Ca);[exact(Out l 24 Rl)|exact(Out data(cap*40)Rd)].
*assert(Hi:w2n b+k<=w2n hp)by exact(Qks.Yjz s hp r b k Row Seg).
pose proof(Apart l 24 b k Rl Seg)as A1;pose proof(Apart data(cap*40)b k Rd Seg)as A2.
refine(Other b k a Hi _ _ Ca);unfold YU in*;lia.
+destruct(YTw X s0 s hp rows R out acc Inv Acc b k(or_intror Piece))as(_&_&Hi&_).
destruct Piece as(ks&ns&ord&pos&cp&_&_&_&_&Sep&Seg).
pose proof(Sep l 24(or_introl Rl))as A1;pose proof(Sep data(cap*40)(or_introl Rd))as A2.
refine(Other b k a Hi _ _ Ca);unfold YoY,Yr5,YU in*;intuition(subst;lia).
- intros b k a Rb N1 N2 N3 Ca.
destruct(Below b k Rb)as(_&_&Hi).
refine(Other b k a Hi _ _ Ca).
+destruct(Disj b k l 24 Rb Rl)as[(E1&E2)|Ap];[exfalso;exact(N2(conj E1 E2))|exact Ap].
+destruct(Disj b k data(cap*40)Rb Rd)as[(E1&E2)|Ap];[exfalso;exact(N3(conj E1 E2))|exact Ap].
Qed.
End QeqM.
Module QeqN.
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
Import QN QT QU Qda Qix Qa1 QaB QaK Qvb Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q2j Qf0 QaZ Q1d QaN Qab QsX QZ Qny QQ Qad Qae QaK Qvb QarK Q5M Qgw QaQ QeqC QeqD.
Import alignment.
Import Lia.
Open Scope N_scope.
Import QeqF Qab QaN Q2j Q1d Qamd Qd25 QaBv.
Import Lia.
Open Scope N_scope.
  Theorem Ymmj {F}(s t:state 64 F)l hp(idx:word 64)rv:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->Ya s(strlit "idx")idx ->YBv s l hp(w2n idx) ->evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) -> (exists data n cap,YeR s l data n cap/\w2n data+40*cap<=w2n hp/\YmmB s t l data cap hp(w2n idx)) /\(YmmH t l rv/\YmmI s t l hp) /\ forall later:word 64,w2n hp<=w2n later -> (forall data n,n<2^63 ->YeR s l data n n ->Yl t l 8=panSem.Word(n2w(n+1)) ->w2n hp+80*n<=w2n later) ->YBv t l later(w2n idx).
Proof.
intros M H Al High L W Id(data&n&cap&V&Le&Pos&Below&Fit&Ad&St)Run;pose proof V as(D&Nn&K).
assert(Small:n<2^63)by(change(w2n Yy)with 2952790016 in High;change(2^63)with 9223372036854775808;lia).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
pose proof(YsQ s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p&v&ReadP&Rest& ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YsQ _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i&z&ReadI&Final& ->);injection ReadI as<-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in*end.
change(evaluate(Seq YwP Y86,start)=(Some(panSem.Return rv),z))in Final.
cut(YmmB s z l data cap hp(w2n idx) /\(YmmH z l rv/\YmmI s z l hp) /\forall later:word 64,w2n hp<=w2n later ->(n=cap ->Yl z l 8=panSem.Word(n2w(n+1)) ->w2n hp+80*cap<=w2n later) ->YBv z l later(w2n idx)).
{ intros(Ch&Slot&Fin);split;[exists data,n,cap;split;[exact V|split;[exact Fit|exact Ch]]|split;[exact Slot|]].
intros later Grow Room;refine(Fin later Grow _);intros Eq;subst cap;exact(Room data n Small V). }
assert(At:Ya start(strlit "p")data/\Ya start(strlit "i")(n2w 0) /\Ya start(strlit "n")(n2w n) /\Ya start(strlit "esz")(n2w 40) /\Ya start(strlit "l")l/\Ya start(strlit "idx")idx).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P&J&N&Sz&Ll&Ix).
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(YwP,start))as[r q]eqn:R in Final.
pose proof(YmmD data n 40 idx 0 start q r Small(N.le_0_l _)P J N Sz Ix ltac:(intros j X;lia)R)as Found.
destruct r as[res|].
- injection Final as -> ->;destruct Found as(Mem&j&Lj&Erv&_);change(memory z=memory s)in Mem.
split;[exact(YmmC s z l data cap hp(w2n idx)Mem)|split;[|intros later Grow _]].
{ split;[|intros d Ed;left;unfold Yl in*;rewrite Mem in*;split;[exact Ed|reflexivity]].
exists data,n,cap,j;split;[unfold YeR,Yl in*;rewrite Mem;exact V|split;[lia|split;[change(w2n Yy)with 2952790016 in High;lia|exact Erv]]]. }
exists data,n,cap;unfold YeR,stepped,Yl in*;rewrite Mem;split;[exact V|split;[exact Le|split;[exact Pos|split;[exact Below|split;[lia|split;[exact Ad|exact St]]]]]].
- destruct Found as(Mem&Absent);change(memory q=memory s)in Mem.
pose proof(YFJ YwP eq_refl start q _(proj1 M)R)as Fr.
assert(G:globals q=globals s)by exact(f_equal(@globals 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybg(strlit "l")YwP eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:Ya q(strlit "esz")(n2w 40))by(unfold Ya;rewrite(Ybg(strlit "esz")YwP eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:Ya q(strlit "idx")idx)by(unfold Ya;rewrite(Ybg(strlit "idx")YwP eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:Yn q hp)by(unfold Yn;rewrite G;exact H).
assert(More:Yl z l 8=panSem.Word(n2w(n+1)) /\YmmB q z l data cap hp(w2n idx) /\(YmmH z l rv/\YmmI q z l hp) /\forall later0:word 64,w2n hp<=w2n later0 ->(n=cap ->w2n hp+80*cap<=w2n later0) ->YBv z l later0(w2n idx)).
{ refine(YmmJ q z l data hp n cap idx rv(YI _ _ _ _ R M)Hq Al High Lq Wq Iq _ Le Pos Below Fit Ad _ _ Final).
- unfold YeR,Yl in*;rewrite Mem;exact V.
- unfold stepped,Yl in*;rewrite Mem;exact St.
- intros j X;unfold Yl;rewrite Mem;exact(Absent j X). }
destruct More as(Cnt&Ch&Slot&Fin).
split;[unfold YmmB,YmmA,Yl in*;rewrite Mem in Ch;exact Ch|split;[split;[exact(proj1 Slot)|intros d Ed;destruct(proj2 Slot d Ed)as[Old|New];[left;unfold Yl in*;rewrite Mem in Old;exact Old|right;exact New]]|intros later Grow Room;exact(Fin later Grow(fun Eq=>Room Eq Cnt))]].
Qed.
  Lemma Ymmk {F}(s t:state 64 F)data i n:code s=Yi ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "esz")(n2w 40) ->i<n ->w2n data+n*40<=2952790016 ->aligned 3 data ->evaluate(Ye05,s)=(None,t) ->locals t=locals s/\(forall a,(w2n a+8<=w2n data+i*40 \/w2n data+i*40+40<=w2n a) ->memory t a=memory s a) /\ Yl t data(i*40)=Yl s data((n-1)*40).
Proof.
intros C P I Nn W Less Fit Ad E.
assert(Last:eval s Ye03=Some(ValWord((n2w(n-1)):word 64))).
{ unfold Ye03;cbn[eval extra.OPT_MMAP loc];rewrite Nn;change(Some(ValWord((n2w n:word 64)-n2w 1)%w)=Some(ValWord((n2w(n-1)):word 64)));f_equal;f_equal;rewrite Ydlr;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite !N.mod_small by lia;[reflexivity|lia]. }
assert(Slot:forall j e,j<n ->eval s e=Some(ValWord(n2w j:word 64)) ->eval s(Ye04 e)=Some(ValWord(data+n2w(j*40))%w)).
{ intros j e J V;unfold Ye04;cbn[eval extra.OPT_MMAP loc];rewrite P,V,W.
change(Some(ValWord(data+((n2w j*n2w 40)+n2w 0))%w)=Some(ValWord(data+n2w(j*40))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
pose proof(Slot i(loc "i")Less I)as Dst;pose proof(Slot(n-1)Ye03 ltac:(lia)Last)as Src.
assert(G:eval s(Cmp NotEqual(loc "i")Ye03)=Some(ValWord(if word_cmp NotEqual(n2w i:word 64)(n2w(n-1))then n2w 1 else n2w 0))).
{ cbn[eval];rewrite Last;cbn[loc eval];rewrite I;reflexivity. }
assert(Addr:forall j,j<n ->w2n(data+n2w(j*40))%w=w2n data+j*40)by(intros j J;apply slot_addr;change(dimword 64)with 18446744073709551616;lia).
unfold Ye05 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;clear G.
cbn[word_cmp]in E;destruct(bool_decide(n2w i=(n2w(n-1):word 64)))eqn:Q in E;cbn[negb]in E.
- unfold ValWord in E;cbv beta iota in E;match type of E with context[if negb ?b then _ else _]=>replace b with true in E by(symmetry;apply bool_decide_spec;reflexivity)end;cbn[negb]in E.
rewrite(evaluate_eqn Skip)in E;injection E as<-.
apply bool_decide_spec in Q;apply(f_equal w2n)in Q;rewrite !w2n_n2w in Q;change(dimword 64)with 18446744073709551616 in Q;rewrite !N.mod_small in Q by lia.
rewrite Q;repeat split;reflexivity.
- assert(Diff:(n2w 1:word 64)<>n2w 0).
{ intros Z;apply(f_equal w2n)in Z;rewrite !w2n_n2w in Z;change(dimword 64)with 18446744073709551616 in Z;rewrite !N.mod_small in Z by lia;lia. }
assert(One:bool_decide((n2w 1:word 64)=n2w 0)=false).
{ destruct(bool_decide((n2w 1:word 64)=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]. }
unfold ValWord in E;cbv beta iota in E;match type of E with context[if negb ?b then _ else _]=>replace b with false in E by(symmetry;exact One)end;cbn[negb]in E.
assert(Ne:i<>n-1)by(intros Eq;rewrite Eq,(proj2(bool_decide_spec _)eq_refl)in Q;discriminate Q).
destruct(copy_call_range s t(Ye04(loc "i")) (Ye04 Ye03) (loc "esz")_ 40 C Dst W ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Addr by lia;change(dimword 64)with 18446744073709551616;lia)E)as(L&Writes).
split;[exact L|split;[intros a Side;apply Writes;rewrite Addr by lia;lia|]].
assert(Al:forall j,j<n ->aligned 3(data+n2w(j*40))%w).
{ intros j J;refine(Ybba data(j*40)_ _ _);[exact Ad|replace(j*40)with((j*5)*8)by lia;apply N.Div0.mod_mul|change(dimword 64)with 18446744073709551616;lia]. }
pose proof(YjeC s t(Ye04(loc "i")) (Ye04 Ye03) (loc "esz") (data+n2w((n-1)*40))%w(data+n2w(i*40))%w 5 C Dst ltac:(intros v Rv;rewrite Src in Rv;injection Rv as<-;reflexivity)W ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Addr by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Addr by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite !Addr by lia;lia) (Al(n-1)ltac:(lia)) (Al i Less)E 0 ltac:(lia))as Cell.
change(8*0)with 0 in Cell;rewrite !(proj1 WORD_ADD_0)in Cell;exact Cell.
Qed.
  Theorem Ymml {F}(s t:state 64 F)l hp idx top rv:mapped s ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->YBv s l hp top ->evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return rv),t) ->Ya s(strlit "idx")idx -> (exists data n cap,YeR s l data n cap/\w2n data+40*cap<=w2n hp/\YmmB s t l data cap hp top) /\YBv t l hp top.
Proof.
intros M High L W(data&n&cap& (D&Nn&K) &Le&Pos&Below&Fit&Ad&St)Run Id.
change(w2n Yy)with 2952790016 in High.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
pose proof(YEN s l 8(n2w n)v L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p&v&ReadP&Rest& ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YEN _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i&z&ReadI&Final& ->);injection ReadI as<-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in*end.
change(evaluate(Seq(While remove_guard YLs)(panLang.Return(Const(n2w 0))),start)=(Some(panSem.Return rv),z))in Final.
cut(YmmB s z l data cap hp top/\YBv z l hp top).
{ intros(Ch&Fin);split;[exists data,n,cap;split;[exact(conj D(conj Nn K))|split;[exact Fit|exact Ch]]|exact Fin]. }
assert(H:forall j(q:state 64 F)r fuel(st:state 64 F),clock st=fuel ->j<=n ->code st=Yi ->memory st=memory s ->Ya st(strlit "l")l ->Ya st(strlit "p")data ->Ya st(strlit "i")(n2w j) ->Ya st(strlit "n")(n2w n) ->Ya st(strlit "esz")(n2w 40) ->evaluate(While remove_guard YLs,st)=(r,q) -> (r=None ->memory q=memory s) /\(forall v,r=Some(panSem.Return v) ->YmmB s q l data cap hp top/\YBv q l hp top)).
{ clear Final Rest Tail Run z;intros j q r fuel;revert j;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j st Clk Lj C Mem Ll P Ij Nj Wj E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval st remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as<- <-;split;[discriminate|intros ? X;discriminate X]].
destruct(negb _)eqn:On in E;[|injection E as<- <-;split;[auto|intros ? X;discriminate X]].
assert(Lt:j<n).
{ destruct(N.eq_dec j n)as[->|Ne];[|lia];cbn[remove_guard loc eval]in Guard;rewrite Ij,Nj in Guard.
cbn[ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as<-;discriminate On. }
destruct(clock st=?0)eqn:Tick in E;[injection E as<- <-;split;[discriminate|intros ? X;discriminate X]|apply N.eqb_neq in Tick].
destruct(evaluate(YLs,dec_clock st))as[[res|]u]eqn:Row in E;pose proof(Ye0C(dec_clock st)u j _ Ij Row)as Case.
- destruct res;try contradiction;try solve[injection E as<- <-;split;[discriminate|intros ? X;discriminate X]].
injection E as<- <-;split;[discriminate|intros v1 _].
destruct(YaG Ye05 _ _ _ _ eq_refl Case)as(a&Move&Tail).
destruct(Ymmk(dec_clock st)a data j n C P Ij Nj Wj Lt ltac:(lia)Ad Move)as(Loc&Frame&Seat).
destruct(YaG Ye06 _ _ _ _ eq_refl Tail)as(b&Store&Exit).
pose proof(return_state _ _ _ _ Exit)as Eb.
assert(Adr:eval a(Op Add[loc "l";Const(n2w 8)])=Some(ValWord(l+n2w 8)%w)).
{ cbn[eval extra.OPT_MMAP loc];rewrite Loc,Ll;reflexivity. }
assert(V:eval a Ye03=Some(ValWord((n2w(n-1)):word 64))).
{ unfold Ye03;cbn[eval extra.OPT_MMAP loc];rewrite Loc;change(FLOOKUP(locals(dec_clock st))(strlit "n"))with(FLOOKUP(locals st)(strlit "n"));rewrite Nj;change(Some(ValWord((n2w n:word 64)-n2w 1)%w)=Some(ValWord((n2w(n-1)):word 64)));f_equal;f_equal;rewrite Ydlr;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite !N.mod_small by lia;[reflexivity|lia]. }
destruct(YbT a b _ _ _ _ Adr V Store)as(_&New&Other).
assert(Mu:memory u=memory b)by(rewrite Eb;reflexivity).
assert(Cell:forall c o,o<>8 \/w2n l+24<=w2n c ->w2n c+o<=2952790016 ->(c=l \/w2n l+24<=w2n c) ->Yl u c o=Yl a c o).
{ intros c o Off Hi Wh;unfold Yl;rewrite Mu;apply Other;intro Eq;apply(f_equal w2n)in Eq.
destruct Wh as[-> |Wh];rewrite !slot_addr in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Old:forall c o,w2n c+o<=2952790016 ->(w2n c+o+8<=w2n data+j*40 \/w2n data+j*40+40<=w2n c+o) ->Yl a c o=Yl s c o).
{ intros c o Hi Side;unfold Yl;rewrite Frame,<-Mem by(rewrite slot_addr by(change(dimword 64)with 18446744073709551616;lia);exact Side);reflexivity. }
split.
{ assert(Adr1:forall i,i<cap ->w2n(data+n2w(i*40))%w=w2n data+i*40)by(intros i I;apply slot_addr;change(dimword 64)with 18446744073709551616;lia).
split.
- intros i I;destruct(N.eq_dec i j)as[-> |Ne].
+right;destruct(St(n-1)ltac:(lia))as(k&Ck&Lo&Hi).
exists k;split;[|split;[lia|exact Hi]].
rewrite Cell by(first[right;exact Below|lia]);rewrite Seat;unfold Yl;change(memory(dec_clock st))with(memory st);rewrite Mem;exact Ck.
+left;rewrite Cell by(first[right;exact Below|lia]);apply Old;lia.
- intros c Hi Side Out;rewrite Mu,Other,Frame,<-Mem;[reflexivity|lia|].
intro Eq;apply(f_equal w2n)in Eq;rewrite slot_addr in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
exists data,(n-1),cap;split;[split;[|split]|].
+change(Yl u l 0=panSem.Word data);rewrite Cell,Old by(auto;lia);exact D.
+change(Yl u l 8=panSem.Word(n2w(n-1)));unfold Yl;rewrite Mu;exact New.
+change(Yl u l 16=panSem.Word(n2w cap));rewrite Cell,Old by(auto;lia);exact K.
+split;[lia|split;[exact Pos|split;[exact Below|split;[exact Fit|split;[exact Ad|]]]]].
refine(Ymm9 s u data 40 n j top St Lt _ _).
*intros i I1 Ne;rewrite Cell by(first[right;exact Below|lia]);apply Old;lia.
*intros _;rewrite Cell by(first[right;exact Below|lia]);rewrite Seat;unfold Yl;change(memory(dec_clock st))with(memory st);now rewrite Mem.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock st-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(j+1)))(dec_clock st))in Case;subst u.
apply(IH(clock st-1)ltac:(lia) (j+1) (set_var(strlit "i")(ValWord(n2w(j+1)))(dec_clock st))eq_refl ltac:(lia)C Mem);try exact E;unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption. }
assert(B:Ya start(strlit "l")l/\Ya start(strlit "p")data/\Ya start(strlit "i")(n2w 0) /\Ya start(strlit "n")(n2w n) /\Ya start(strlit "esz")(n2w 40)).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct B as(B1&B2&B3&B4&B5).
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard YLs,start))as[r q]eqn:R in Final.
destruct(H 0 q r _ start eq_refl(N.le_0_l _) (proj1 M)eq_refl B1 B2 B3 B4 B5 R)as(Quiet&Done).
destruct r as[res|].
- injection Final as -> ->;exact(Done rv eq_refl).
- pose proof(return_state _ _ _ _ Final)as Eq;specialize(Quiet eq_refl).
assert(Mz:memory z=memory s)by(rewrite Eq;exact Quiet).
split;[exact(YmmC s z l data cap hp top Mz)|].
exists data,n,cap;unfold YeR,stepped,Yl in*;rewrite Mz;auto 12.
Qed.
End QeqN.
Module QeqO.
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
Import QN QT QU QaB Qbe Qf0 QaZ Qab QZ QaQ Qgw QQ Qad Qae Qax Qvb.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ QJ QeQ Qg2 QaP Qad Qax Qm0 Qcz.
Import Classical.
Import Qcg Qad QAf.
Import List.
Import Base.
Import Qay QbM QaP QQ.
Import IRPreSettled Q83 QdVU.
Import Qm0 Qcz Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QqU QtM Qab QVI.
Import lemmas.
Import Q0l QZ Qa9 Qat Qae QQ QVI QdVY Qcz Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import QeN Qat.
Import QqU SiteTracker Qjy Qax QaB QVI.
Import QdVY Qcz Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qeon QeqC QeqF Qeq9.
Open Scope N_scope.
Import QeqG QtM Qgw Qae QeqM QeqN.
Open Scope N_scope.
    Lemma owned_data {F}(X:word 64->N->Prop)(s0 t:state 64 F)stop rows R out l d m c:Yd6 X s0 t stop rows R out ->R l 24 ->YeR t l d m c ->w2n d+40*c<2^63 ->R d(c*40) /\w2n d+40*c<=w2n stop.
Proof.
intros(_& (Below&Data&_&Formed&_))Rl V Small.
destruct(Formed l Rl)as(d' &u' &sl&Form);pose proof(Data l d' u' sl Rl Form)as Rd.
destruct(Below d'(sl*40)Rd)as(_&_&D3);pose proof(w2n_lt stop)as Hs.
destruct Form as((V1&_&V3) &_);destruct V as(W1&_&W3).
rewrite V1 in W1;injection W1 as ->;rewrite V3 in W3;injection W3 as W3.
change(dimword 64)with 18446744073709551616 in*;change(2^63)with 9223372036854775808 in Small.
rewrite !N.mod_small in W3 by lia;subst sl;split;[exact Rd|lia].
Qed.
Lemma step_list_fit {F}(X:word 64->N->Prop)(s0 t:state 64 F)stop far rows R out l top:Yd6 X s0 t stop rows R out ->R l 24 ->w2n far<2^63 ->YBv t l far top ->YBv t l stop top.
Proof.
intros Inv Rl Small(d&m&c&V&Le&Pos&Low&High&Al&St).
destruct(owned_data X s0 t stop rows R out l d m c Inv Rl V ltac:(lia))as(_&Fit).
exists d,m,c;split;[exact V|split;[exact Le|split;[exact Pos|split;[exact Low|split;[exact Fit|split;[exact Al|exact St]]]]]].
Qed.
Theorem upsert_builder {F}(X:word 64->N->Prop)(s0 s t:state 64 F)hp stop rows rows' R R' out acc l(idx:word 64)rv:Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->mapped s ->R l 24 ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->Ya s(strlit "idx")idx ->evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->Yd6 X s0 t stop rows' R' out ->R' l 24 ->w2n hp<=w2n stop ->YBv s l hp(w2n idx) ->YsV s hp acc(w2n idx) ->YsV t stop acc(w2n idx) /\YBv t l stop(w2n idx) /\(YmmH t l rv/\YmmI s t l hp).
Proof.
intros Inv Acc M Rl L W Id Run Inv' Rl' Grow St Steps.
pose proof Inv as(_& (_&_&_&_&_&Hp&Al&Hi)).
destruct(Ymmj s t l hp idx rv M Hp Al Hi L W Id St Run)as(Ch&Slot&Fin).
set(far:=n2w 1099511627776:word 64).
assert(Far:w2n far=1099511627776)by reflexivity.
change(w2n Yy)with 2952790016 in Hi.
assert(New:YBv t l far(w2n idx)).
{ apply Fin;[lia|intros data n Sm V _].
destruct(owned_data X s0 s hp rows R out l data n n Inv Rl V)as(_&Fit);[|lia].
destruct St as(d&m&c&V' &_&_&_&High&_).
destruct V as(A1&_&A3),V' as(B1&_&B3).
rewrite B1 in A1;injection A1 as ->;rewrite B3 in A3;injection A3 as A3.
change(dimword 64)with 18446744073709551616 in A3;change(2^63)with 9223372036854775808 in*.
rewrite !N.mod_small in A3 by lia;lia. }
pose proof(step_list_fit X s0 t stop far rows' R' out l(w2n idx)Inv' Rl' ltac:(rewrite Far;reflexivity)New)as Now.
split;[|exact(conj Now Slot)].
exact(Ymmi X s0 s t hp stop rows R out acc(w2n idx)l Inv Acc(proj1(evaluate_invariants _ _ _ _ Run))Grow Rl Ch Now Steps).
Qed.
  Import QdT.
Import list.
  Lemma value_list {F}(t u:state 64 F)hp l p top:YmmH t l(ValWord p) ->w2n hp<2^63 -> (forall a,Ymy(w2n(p+n2w 8)%w)32 a ->memory u a=memory t a) ->YBv t l hp top ->YBv u l hp top.
Proof.
intros(d&m&c&j&V&Lj&Cap&Ep)Hh Other(d' &n&c' &V' &Le&Pos&Low&High&Al&St).
injection Ep as Ep;change(2^63)with 9223372036854775808 in Hh.
assert(d'=d/\c'=c)as(-> & ->).
{ destruct V as(A1&_&A3),V' as(B1&_&B3).
rewrite B1 in A1;injection A1 as ->;rewrite B3 in A3;injection A3 as A3.
change(dimword 64)with 18446744073709551616 in*;rewrite !N.mod_small in A3 by lia;split;[reflexivity|exact A3]. }
assert(P:w2n p=w2n d+j*40)by(rewrite Ep;apply slot_addr;change(dimword 64)with 18446744073709551616;lia).
assert(At:w2n(p+n2w 8)%w=w2n d+j*40+8)by(rewrite slot_addr;rewrite P;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Else:forall a,w2n a<w2n d+j*40+8 \/w2n d+j*40+40<=w2n a ->memory u a=memory t a).
{ intros a Ne;apply Other;unfold Ymy;lia. }
exists d,n,c;split;[destruct V' as(B1&B2&B3);unfold YeR,Yl in*;rewrite !Else by(rewrite slot_addr by(change(dimword 64)with 18446744073709551616;lia);lia);auto|].
split;[exact Le|split;[exact Pos|split;[exact Low|split;[exact High|split;[exact Al|]]]]].
refine(Ymm6 t u d d 40 n top _ St);intros i Li;unfold Yl;apply Else;rewrite slot_addr by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma value_change {F}(s t u:state 64 F)hp l data n cap p top:YeR s l data n cap ->w2n data+40*cap<=w2n hp ->w2n hp<2^63 ->YmmB s t l data cap hp top ->YmmH t l(ValWord p) ->YmmI s t l hp -> (forall a,Ymy(w2n(p+n2w 8)%w)32 a ->memory u a=memory t a) ->YmmB s u l data cap hp top.
Proof.
intros V Fit Hh(Good&Frame)(d&m&c&j&W&Lj&Cap&Ep)Place Other.
injection Ep as Ep;change(2^63)with 9223372036854775808 in Hh.
assert(P:w2n p=w2n d+j*40)by(rewrite Ep;apply slot_addr;change(dimword 64)with 18446744073709551616;lia).
assert(At:w2n(p+n2w 8)%w=w2n d+j*40+8)by(rewrite slot_addr;rewrite P;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Where:(d=data/\c=cap) \/w2n hp<=w2n d).
{ destruct W as(A1&_&A3),V as(B1&_&B3).
destruct(Place d A1)as[(Old&Size)|New];[left|right;exact New].
rewrite B1 in Old;injection Old as ->;rewrite A3,B3 in Size;injection Size as Size.
change(dimword 64)with 18446744073709551616 in*;rewrite !N.mod_small in Size by lia;split;[reflexivity|exact Size]. }
assert(Else:forall a,w2n a<w2n d+j*40+8 \/w2n d+j*40+40<=w2n a ->memory u a=memory t a).
{ intros a Ne;apply Other;unfold Ymy;lia. }
split.
- intros i Li.
assert(E:Yl u data(i*40)=Yl t data(i*40)).
{ unfold Yl;apply Else;rewrite slot_addr by(change(dimword 64)with 18446744073709551616;lia).
destruct Where as[(-> & ->)|New];lia. }
rewrite E;exact(Good i Li).
- intros a Hi Side Out;rewrite Else;[exact(Frame a Hi Side Out)|destruct Where as[(-> & ->)|New];lia].
Qed.
  Definition steps_now {F}(s:state 64 F)acc top:=forall h,Yn s h ->YsV s h acc top.
Theorem write_upsert_now {F}(X:word 64->N->Prop)(s0 s u:state 64 F)hp rows R out acc l idx nv ret:Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->mapped s ->R l 24 ->FLOOKUP(locals s)(strlit "l")=Some(ValWord l) ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->evaluate(YeIG,s)=(Some(panSem.Return ret),u) ->YBv s l hp(w2n idx) ->YsV s hp acc(w2n idx) ->steps_now u acc(w2n idx).
Proof.
intros Inv Acc M Rl L I V Shp Run St Steps.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z2&u6&Args&Look&Body&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite L,I in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),upsert_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Me:mapped en)by exact M.
assert(Ie:Yd6 X s0 en hp rows R out)by(apply(Yl0 X s0 s);[reflexivity|exact Inv]).
destruct(YeLe X s0 en z2 rows hp R out l idx val Ie Rl Me eq_refl eq_refl eq_refl Body)as(stop&base&slots&ptr& -> &Grow&Inv2&_&_&_&_&Incl).
pose proof(Incl l 24 Rl)as Rl2.
assert(Ae:YgV en hp acc rows R X)by(change(YgV(Yj en)hp acc rows R X);exact Acc).
assert(Se:YBv en l hp(w2n idx))by exact St.
assert(Be:YsV en hp acc(w2n idx))by exact Steps.
destruct(upsert_builder X s0 en z2 hp stop rows rows R _ out acc l idx _ Ie Ae Me Rl eq_refl eq_refl eq_refl Body Inv2 Rl2 Grow Se Be)as(_&New&Slot&Place).
pose proof Ie as(_& (_&_&_&_&_&Hp&Al&Hi)).
destruct(Ymmj en z2 l hp idx _ Me Hp Al Hi eq_refl eq_refl eq_refl Se Body)as((data&n&cap&Vl&Fit&Ch) &_&_).
set(s6:=set_var(strlit "e")(ValWord ptr)(set_locals(locals s)z2))in*.
assert(He:Ya s6(strlit "e")ptr)by(unfold Ya,s6;apply YnZ).
assert(V6:FLOOKUP(locals s6)(strlit "new_value")=Some nv)by(unfold s6;rewrite Yke by discriminate;exact V).
destruct(YaG(Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Tail)as(u7&Put&Ret).
assert(Ad:eval s6(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])=Some(ValWord(ptr+n2w 8)%w))by exact(Ybj s6(strlit "e")ptr(n2w 8)He).
assert(End:w2n(ptr+n2w 8)%w+32<dimword 64).
{ destruct Slot as(d&m&c&j&_&Lj&Cap&Ep).
injection Ep as Ep;rewrite Ep;change(dimword 64)with 18446744073709551616 in*.
rewrite !slot_addr by(try rewrite slot_addr;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Width:forall w,eval s6(Var Local(strlit "new_value"))=Some w ->8*N.of_nat(List.length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s6)(strlit "new_value")=Some w)in Read.
rewrite V6 in Read;injection Read as<-.
pose proof(length_flatten_eq_size_of_shape nv ltac:(rewrite Shp;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shp;reflexivity. }
destruct(YMV _ _ s6 u7 None(ptr+n2w 8)%w 32 Ad End Width Put)as(Glob&Other).
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as Dom1.
pose proof(proj1(evaluate_invariants _ _ _ _ Body))as Dom2.
pose proof Inv2 as(_& (_&_&_&_&_&Hp2&_&Hi2)).
change(w2n Yy)with 2952790016 in Hi,Hi2.
rewrite(return_state _ _ _ _ Ret).
intros h Hh;change(Yn u7 h)in Hh;change(YsV u7 h acc(w2n idx)).
assert(h=stop).
{ unfold Yn in Hh,Hp2;rewrite Glob in Hh;change(globals s6)with(globals z2)in Hh;rewrite Hp2 in Hh;now injection Hh. }
subst h.
assert(Small:w2n hp<2^63)by(change(2^63)with 9223372036854775808;lia).
assert(Small2:w2n stop<2^63)by(change(2^63)with 9223372036854775808;lia).
refine(Ymmi X s0 en u7 hp stop rows R out acc(w2n idx)l Ie Ae(eq_trans Dom1 Dom2)Grow Rl _(value_list z2 u7 stop l ptr _ Slot Small2 Other New)Be).
exists data,n,cap;split;[exact Vl|split;[exact Fit|exact(value_change en z2 u7 hp l data n cap ptr _ Vl Fit Small Ch Slot Place Other)]].
Qed.
End QeqO.
Module QeqP.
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
Import QN QT QU QaO QaB Qbe Qf0 QaZ Qab QZ QaQ Qgw QQ Qad Qae QaK Qax Qvb.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ QJ QeQ Qg2 QaP Qad Qax Qm0 Qcz.
Import Classical.
Import Qcg Qad QAf.
Import List.
Import Base.
Import Qay QbM QaP QQ.
Import IRPreSettled Q83 QdVU.
Import Qm0 Qcz Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QqU QtM Qab QVI.
Import lemmas.
Import Q0l QZ Qa9 Qat Qae QQ QVI QdVY Qcz Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import QeN Qat.
Import QqU SiteTracker Qjy Qax QaB QVI.
Import QdVY Qcz Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qeon QeqC QeqF Qeq9.
Open Scope N_scope.
Import QeqG QtM Qgw Qae QeqM QeqN.
Open Scope N_scope.
    Lemma owned_data {F}(X:word 64->N->Prop)(s0 t:state 64 F)stop rows R out l d m c:Yd6 X s0 t stop rows R out ->R l 24 ->YeR t l d m c ->w2n d+40*c<2^63 ->R d(c*40) /\w2n d+40*c<=w2n stop.
Proof.
intros(_& (Below&Data&_&Formed&_))Rl V Small.
destruct(Formed l Rl)as(d' &u' &sl&Form);pose proof(Data l d' u' sl Rl Form)as Rd.
destruct(Below d'(sl*40)Rd)as(_&_&D3);pose proof(w2n_lt stop)as Hs.
destruct Form as((V1&_&V3) &_);destruct V as(W1&_&W3).
rewrite V1 in W1;injection W1 as ->;rewrite V3 in W3;injection W3 as W3.
change(dimword 64)with 18446744073709551616 in*;change(2^63)with 9223372036854775808 in Small.
rewrite !N.mod_small in W3 by lia;subst sl;split;[exact Rd|lia].
Qed.
Lemma step_list_fit {F}(X:word 64->N->Prop)(s0 t:state 64 F)stop far rows R out l top:Yd6 X s0 t stop rows R out ->R l 24 ->w2n far<2^63 ->YBv t l far top ->YBv t l stop top.
Proof.
intros Inv Rl Small(d&m&c&V&Le&Pos&Low&High&Al&St).
destruct(owned_data X s0 t stop rows R out l d m c Inv Rl V ltac:(lia))as(_&Fit).
exists d,m,c;split;[exact V|split;[exact Le|split;[exact Pos|split;[exact Low|split;[exact Fit|split;[exact Al|exact St]]]]]].
Qed.
Theorem upsert_builder {F}(X:word 64->N->Prop)(s0 s t:state 64 F)hp stop rows rows' R R' out acc l(idx:word 64)rv:Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->mapped s ->R l 24 ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->Ya s(strlit "idx")idx ->evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->Yd6 X s0 t stop rows' R' out ->R' l 24 ->w2n hp<=w2n stop ->YBv s l hp(w2n idx) ->YsV s hp acc(w2n idx) ->YsV t stop acc(w2n idx) /\YBv t l stop(w2n idx) /\(YmmH t l rv/\YmmI s t l hp).
Proof.
intros Inv Acc M Rl L W Id Run Inv' Rl' Grow St Steps.
pose proof Inv as(_& (_&_&_&_&_&Hp&Al&Hi)).
destruct(Ymmj s t l hp idx rv M Hp Al Hi L W Id St Run)as(Ch&Slot&Fin).
set(far:=n2w 1099511627776:word 64).
assert(Far:w2n far=1099511627776)by reflexivity.
change(w2n Yy)with 2952790016 in Hi.
assert(New:YBv t l far(w2n idx)).
{ apply Fin;[lia|intros data n Sm V _].
destruct(owned_data X s0 s hp rows R out l data n n Inv Rl V)as(_&Fit);[|lia].
destruct St as(d&m&c&V' &_&_&_&High&_).
destruct V as(A1&_&A3),V' as(B1&_&B3).
rewrite B1 in A1;injection A1 as ->;rewrite B3 in A3;injection A3 as A3.
change(dimword 64)with 18446744073709551616 in A3;change(2^63)with 9223372036854775808 in*.
rewrite !N.mod_small in A3 by lia;lia. }
pose proof(step_list_fit X s0 t stop far rows' R' out l(w2n idx)Inv' Rl' ltac:(rewrite Far;reflexivity)New)as Now.
split;[|exact(conj Now Slot)].
exact(Ymmi X s0 s t hp stop rows R out acc(w2n idx)l Inv Acc(proj1(evaluate_invariants _ _ _ _ Run))Grow Rl Ch Now Steps).
Qed.
  Lemma value_list {F}(t u:state 64 F)hp l p top:YmmH t l(ValWord p) ->w2n hp<2^63 -> (forall a,a<>(p+n2w 8)%w ->memory u a=memory t a) ->YBv t l hp top ->YBv u l hp top.
Proof.
intros(d&m&c&j&V&Lj&Cap&Ep)Hh Other(d' &n&c' &V' &Le&Pos&Low&High&Al&St).
injection Ep as Ep;change(2^63)with 9223372036854775808 in Hh.
assert(d'=d/\c'=c)as(-> & ->).
{ destruct V as(A1&_&A3),V' as(B1&_&B3).
rewrite B1 in A1;injection A1 as ->;rewrite B3 in A3;injection A3 as A3.
change(dimword 64)with 18446744073709551616 in*;rewrite !N.mod_small in A3 by lia;split;[reflexivity|exact A3]. }
assert(P:w2n p=w2n d+j*40)by(rewrite Ep;apply slot_addr;change(dimword 64)with 18446744073709551616;lia).
assert(At:w2n(p+n2w 8)%w=w2n d+j*40+8)by(rewrite slot_addr;rewrite P;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Else:forall a,w2n a<>w2n d+j*40+8 ->memory u a=memory t a).
{ intros a Ne;apply Other;intros Eq;apply Ne;rewrite Eq;exact At. }
exists d,n,c;split;[destruct V' as(B1&B2&B3);unfold YeR,Yl in*;rewrite !Else by(rewrite slot_addr by(change(dimword 64)with 18446744073709551616;lia);lia);auto|].
split;[exact Le|split;[exact Pos|split;[exact Low|split;[exact High|split;[exact Al|]]]]].
refine(Ymm6 t u d d 40 n top _ St);intros i Li;unfold Yl;apply Else;rewrite slot_addr by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma value_change {F}(s t u:state 64 F)hp l data n cap p top:YeR s l data n cap ->w2n data+40*cap<=w2n hp ->w2n hp<2^63 ->YmmB s t l data cap hp top ->YmmH t l(ValWord p) ->YmmI s t l hp -> (forall a,a<>(p+n2w 8)%w ->memory u a=memory t a) ->YmmB s u l data cap hp top.
Proof.
intros V Fit Hh(Good&Frame)(d&m&c&j&W&Lj&Cap&Ep)Place Other.
injection Ep as Ep;change(2^63)with 9223372036854775808 in Hh.
assert(P:w2n p=w2n d+j*40)by(rewrite Ep;apply slot_addr;change(dimword 64)with 18446744073709551616;lia).
assert(At:w2n(p+n2w 8)%w=w2n d+j*40+8)by(rewrite slot_addr;rewrite P;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
assert(Where:(d=data/\c=cap) \/w2n hp<=w2n d).
{ destruct W as(A1&_&A3),V as(B1&_&B3).
destruct(Place d A1)as[(Old&Size)|New];[left|right;exact New].
rewrite B1 in Old;injection Old as ->;rewrite A3,B3 in Size;injection Size as Size.
change(dimword 64)with 18446744073709551616 in*;rewrite !N.mod_small in Size by lia;split;[reflexivity|exact Size]. }
assert(Else:forall a,w2n a<>w2n d+j*40+8 ->memory u a=memory t a).
{ intros a Ne;apply Other;intros Eq;apply Ne;rewrite Eq;exact At. }
split.
- intros i Li.
assert(E:Yl u data(i*40)=Yl t data(i*40)).
{ unfold Yl;apply Else;rewrite slot_addr by(change(dimword 64)with 18446744073709551616;lia).
destruct Where as[(-> & ->)|New];lia. }
rewrite E;exact(Good i Li).
- intros a Hi Side Out;rewrite Else;[exact(Frame a Hi Side Out)|destruct Where as[(-> & ->)|New];lia].
Qed.
  Definition steps_now {F}(s:state 64 F)acc top:=forall h,Yn s h ->YsV s h acc top.
Theorem write_upsert_now {F}(X:word 64->N->Prop)(s0 s u:state 64 F)hp rows R out acc l idx nv ret:Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->mapped s ->R l 24 ->FLOOKUP(locals s)(strlit "l")=Some(ValWord l) ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some(ValWord nv) ->evaluate(YeIG,s)=(Some(panSem.Return ret),u) ->YBv s l hp(w2n idx) ->YsV s hp acc(w2n idx) ->steps_now u acc(w2n idx).
Proof.
intros Inv Acc M Rl L I V Run St Steps.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z2&u6&Args&Look&Body&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite L,I in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),upsert_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Me:mapped en)by exact M.
assert(Ie:Yd6 X s0 en hp rows R out)by(apply(Yl0 X s0 s);[reflexivity|exact Inv]).
destruct(YeLe X s0 en z2 rows hp R out l idx val Ie Rl Me eq_refl eq_refl eq_refl Body)as(stop&base&slots&ptr& -> &Grow&Inv2&_&_&_&_&Incl).
pose proof(Incl l 24 Rl)as Rl2.
assert(Ae:YgV en hp acc rows R X)by(change(YgV(Yj en)hp acc rows R X);exact Acc).
assert(Se:YBv en l hp(w2n idx))by exact St.
assert(Be:YsV en hp acc(w2n idx))by exact Steps.
destruct(upsert_builder X s0 en z2 hp stop rows rows R _ out acc l idx _ Ie Ae Me Rl eq_refl eq_refl eq_refl Body Inv2 Rl2 Grow Se Be)as(_&New&Slot&Place).
pose proof Ie as(_& (_&_&_&_&_&Hp&Al&Hi)).
destruct(Ymmj en z2 l hp idx _ Me Hp Al Hi eq_refl eq_refl eq_refl Se Body)as((data&n&cap&Vl&Fit&Ch) &_&_).
set(s6:=set_var(strlit "e")(ValWord ptr)(set_locals(locals s)z2))in*.
assert(He:Ya s6(strlit "e")ptr)by(unfold Ya,s6;apply YnZ).
assert(V6:FLOOKUP(locals s6)(strlit "new_value")=Some(ValWord nv))by(unfold s6;rewrite Yke by discriminate;exact V).
destruct(YaG(Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0)))_ _ _ eq_refl Tail)as(u7&Put&Ret).
assert(Ad:eval s6(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])=Some(ValWord(ptr+n2w 8)%w))by exact(Ybj s6(strlit "e")ptr(n2w 8)He).
assert(Vv:eval s6(Var Local(strlit "new_value"))=Some(ValWord nv))by exact V6.
destruct(YbT s6 u7 _ _ _ _ Ad Vv Put)as(_&_&Other).
pose proof(proj2(Ybr _ _ _ _ Put))as Glob.
pose proof(proj1(evaluate_invariants _ _ _ _ Put))as Dom1.
pose proof(proj1(evaluate_invariants _ _ _ _ Body))as Dom2.
pose proof Inv2 as(_& (_&_&_&_&_&Hp2&_&Hi2)).
change(w2n Yy)with 2952790016 in Hi,Hi2.
rewrite(return_state _ _ _ _ Ret).
intros h Hh;change(Yn u7 h)in Hh;change(YsV u7 h acc(w2n idx)).
assert(h=stop).
{ unfold Yn in Hh,Hp2;rewrite Glob in Hh;change(globals s6)with(globals z2)in Hh;rewrite Hp2 in Hh;now injection Hh. }
subst h.
assert(Small:w2n hp<2^63)by(change(2^63)with 9223372036854775808;lia).
assert(Small2:w2n stop<2^63)by(change(2^63)with 9223372036854775808;lia).
refine(Ymmi X s0 en u7 hp stop rows R out acc(w2n idx)l Ie Ae(eq_trans Dom1 Dom2)Grow Rl _(value_list z2 u7 stop l ptr _ Slot Small2 Other New)Be).
exists data,n,cap;split;[exact Vl|split;[exact Fit|exact(value_change en z2 u7 hp l data n cap ptr _ Vl Fit Small Ch Slot Place Other)]].
Qed.
End QeqP.
Module QeqQ.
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
Import QN QT QU Qbe Qf0 Qab QaQ QQ Qad Qae.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qad Qm0.
Import Classical.
Import Qcg Qad QAf.
Import List.
Import Base.
Import Qay QbM QaP QQ.
Import IRPreSettled Q83 QdVU.
Import Qm0 Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QqU QtM Qab.
Import lemmas.
Import Q0l Qa9 Qat Qae QQ QdVY Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import QeN Qat.
Import QqU SiteTracker QR8 Qjy.
Import QdVY Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qeon QeqC QeqF Qeq9.
Open Scope N_scope.
Import QeqG Qau QtM Qkk QIe Qae QeqH.
Import alignment.
Import QeqP QzK Qs2 Q79 QR8 QCA QpN.
Open Scope N_scope.
  Theorem Ymmm {F}(X:word 64->N->Prop)(s0 s t:state 64 F)hp rows R out acc top rv:Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->mapped s ->Ya s(strlit "esz")(n2w 40) ->Ya s(strlit "cap")(n2w 2) ->evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->YsV s hp acc top ->forall h,Yn t h ->w2n hp<=w2n h ->YsV t h acc top/\YBv t hp h top.
Proof.
intros Inv Acc M Esz Cap Run Steps h Hh Grow.
pose proof Inv as(_& (_&_&_&_&_&Hp&Al&Hi)).
split.
- refine(YmmQ t hp h acc top top Grow(N.le_refl _)(YmmV X s0 s t hp rows R out acc top Inv Acc(proj1(evaluate_invariants _ _ _ _ Run))_ Steps)).
intros b n a Seg Ca.
destruct(YTw X s0 s hp rows R out acc Inv Acc b n Seg)as(_&_&End&_).
refine(YdJn s t hp _ a M Hp Hi _ Run);unfold YD in Ca;lia.
- destruct(YdJo s t hp rv(proj1 M)Hp Hi Run)as(w&k&A&B&Stop&Room&_&Header&Words).
unfold Ya in Esz,Cap,A,B;rewrite Esz in A;rewrite Cap in B;injection A as<-;injection B as<-.
unfold Yn in Hh,Stop;rewrite Hh in Stop;injection Stop as ->.
change(w2n((n2w 40:word 64)*n2w 2)%w)with 80 in Room.
refine(ex_intro _ _(ex_intro _ 0(ex_intro _ 2(conj Words _)))).
split;[lia|split;[lia|split;[exact(proj1 Header)|split;[lia|split;[apply aligned_align|apply Ymm3]]]]].
Qed.
  Theorem Ymmn {F}(X:word 64->N->Prop)(s0 s t:state 64 F)hp rows R out acc top rec0 r0 key l ret:let a0:=table_arrays_at r0 in Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->rows rec0 r0 ->YpU(Yo r0)hp(array_keys a0)(array_nodes a0)(array_order a0)(Yde a0)(Qat.table_stride r0)key 32 ->mapped s ->Ya s(strlit "t")(Yo r0) ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(ValWord l) ->R l 24 ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YBv s l hp top ->YsV s hp acc top ->forall h,Yn t h ->YsV t h acc top/\forall l1,R l1 24 ->YBv s l1 hp top ->YBv t l1 h top.
Proof.
intros a0 Inv Acc H0 Rel M T K V Rl Run St Steps h Hh.
destruct(YeLj X s0 s t hp rows R out rec0 r0 key l ret Inv H0 Rel M T K V Rl Run)as(stop&r1&Grow&_&Inv').
pose proof Inv' as(_& (_&_&_&_&_&Hp' &_)).
unfold Yn in Hh,Hp';rewrite Hp' in Hh;injection Hh as<-;clear Inv' r1 Hp'.
pose proof Inv as(((Rows&Pairs) &_) & (Below&Data&_&Formed&_&Hp&Al&Hi)).
pose proof(w2n_lt hp)as Hhp;pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(Rows rec0 r0 H0)as(G0&_& (B0&Row0&Apart0&Owned0) &_).
  pose proof Rel as Rel0;rewrite<-B0 in Rel0.
pose proof(Ylk s t hp r0 key l ret(proj1 Row0)Hp Hi M T K V Run)as Frame.
assert(Keep:forall b n a,88<=w2n b ->24<=n ->w2n b+n<=w2n hp ->(forall c k,YV r0 c k ->YU b n c k) ->YD b n a ->memory t a=memory s a).
{ intros b n a B1 B2 B3 Ap Ca;refine(Frame b n a B1 B2 B3 _ Ca).
repeat split;apply Ap;unfold YV,YIi,Yr5;auto 6. }
assert(KeepR:forall b n a,R b n ->YD b n a ->memory t a=memory s a).
{ intros b n a Rb Ca;destruct(Below b n Rb)as(B1&B2&B3).
exact(Keep b n a B1 B2 B3(fun c k Seg=>Apart0 b n c k Rb Seg)Ca). }
  assert(Lists:forall l1,R l1 24 ->YBv s l1 hp top ->YBv t l1 stop top).
{ intros l1 Rl1 S1;refine(YmmP t l1 hp stop top top Grow(N.le_refl _)_).
destruct(Below l1 24 Rl1)as(_&_&L3).
refine(YmmS s t l1 hp top ltac:(lia)(fun a Ca=>KeepR l1 24 a Rl1 Ca)_ S1).
intros d n c a W _ High Ca.
destruct(owned_data X s0 s hp rows R out l1 d n c Inv Rl1 W)as(Rd&_).
{ change(w2n Yy)with 2952790016 in Hi;change(2^63)with 9223372036854775808;lia. }
exact(KeepR d(c*40)a Rd Ca). }
split;[|exact Lists].
  pose proof Acc as(_&_&AS).
destruct(YmmU s hp acc _ _ AS)as(ks&ns&ord&cap&nx&Ns&Nx&Le&F1&F2&Piece&Values).
assert(KeepA:forall b n a,Yr5 acc ks ns ord cap 24 b n ->YD b n a ->memory t a=memory s a).
{ intros b n a Seg Ca;pose proof(Piece b n Seg)as Pc.
destruct(YTw X s0 s hp rows R out acc Inv Acc b n(or_intror Pc))as(A1&A2&A3&_).
refine(Keep b n a A1 A2 A3 _ Ca);intros c k Sc.
destruct Pc as(ks' &ns' &ord' &pos&cp&_&_&_&_&Sep&Seg').
pose proof(Sep c k(or_intror(or_intror(ex_intro _ rec0(ex_intro _ r0(conj H0(or_introl Sc)))))))as Ap.
unfold YoY,Yr5,YU in*;intuition(subst;lia). }
refine(YmmR s t acc ns nx cap _ _ _ Ns Nx Le F1 F2 Dom(fun a Ca=>KeepA acc 88 a(or_introl(conj eq_refl eq_refl))Ca) (fun a Ca=>KeepA ns((cap+1)*32)a(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))Ca)_(YmmK _ _ _ _ _ Values Steps)).
intros rec((r&Hr) &Deep)tab At.
destruct(Rows rec r Hr)as(Gr&_& (B32&Row&_&Owned) &_&R88&R24).
assert(Same:memory t rec=memory s rec).
{ refine(Keep rec 24 rec R88(N.le_refl _)R24(fun c k Seg=>proj1(Pairs rec0 r0 rec r H0 Hr)c k Seg)_);unfold YD;lia. }
rewrite Same,Gr in At;injection At as<-;specialize(Deep _ Gr);unfold YXX in*.
destruct(classical_dec(Yo r0=Yo r))as[Eq|Ne].
- destruct(proj1(proj2(Pairs rec0 r0 rec r H0 Hr))Eq)as(_& <-).
pose proof(YmmK _ _ _ _ _ Owned Deep)as Both;rewrite<-B0 in Both.
destruct(YeIp s t hp r0 key l ret(fun q=>R q 24/\YBv s q hp top)Row0 Hp Al Hi Rel0 M T K V(conj Rl St)Both Run)as(_&Res).
rewrite B0 in Res;refine(owned_mono t _ _ _ _ _ Res);intros q(Rq&Sq);exact(Lists q Rq Sq).
- assert(Kr:forall b n a,YV r b n ->YD b n a ->memory t a=memory s a).
{ intros b n a Seg Ca;destruct(YCN s hp r b n Row Seg)as(A1&A2&A3).
refine(Keep b n a A1 A2 A3 _ Ca);intros c k Sc.
exact(proj2(proj2(Pairs rec0 r0 rec r H0 Hr))Ne b n c k Seg Sc). }
destruct Row as((_&_&_& (_&_&_&_&_&pos&rn&live&slots&Lay&Head&_&_& (_&Rn) &_)) &_).
destruct(YmmT s _ _ _ _ _ _ _ _ _ _ Lay Head)as(Ns' &Nx' &_&F1' &F2').
refine(YmmR s t _ _ rn _ _ _ _ Ns' Nx' Rn F1' F2' Dom(fun a Ca=>Kr _ _ a(or_introl(conj eq_refl eq_refl))Ca)(fun a Ca=>Kr _ _ a(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))Ca) (fun q J=>Lists q(proj1 J)(proj2 J))(YmmK _ _ _ _ _ Owned Deep)).
Qed.
End QeqQ.
Module QeqR.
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
Import QN QT QU Qda Qa1 QaB Qbe Qf0 Qab QaQ QQ Qax.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qax Qm0 Qag QZU QFU QaB QaxK QR8 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import Base.
Import Qay QbM QaP QQ.
Import IRPreSettled Q83 QdVU.
Import Qm0 Qcz Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qvg QqU QtM Qab QVI.
Import lemmas.
Import Q0l Qa9 Qat QQ QVI QdVY Qcz Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import Qks QeN Qat.
Import QqU SiteTracker QR8 Qvg QFU Qjy Qax QaB QVI.
Import QdVY Qcz Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qeon Qvg QeqC QeqF Qeq9 Qks.
Open Scope N_scope.
Import QeqG QtM Qkk.
Import alignment.
Import QeqP Qag QZU QFU QaB QaxK QR8 QgM Qjy QpN QayK Qev QES QtM QsF QqU QVI QeqQ.
Open Scope N_scope.
    Definition Ymmo(X:word 64->N->Prop)acc ks ns ord half:word 64->N->Prop:=fun b n=>X b n \/Yr5 acc ks ns ord(2*half)24 b n.
Lemma Ymmp {F}(X:word 64->N->Prop)(s0 s:state 64 F)hp rows R out acc:Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->exists ks ns ord half,accounts_at s hp acc(YtK rows R X)(YAc rows)ks ns ord half/\ Yd6(Ymmo X acc ks ns ord half)s s hp rows R out.
Proof.
intros Inv(_&Base&AS);destruct(YGp _ _ _ _ _ AS)as(ks&ns&ord&half&AT).
exists ks,ns,ord,half;split;[exact AT|refine(YeM6 X _ s0 s hp rows R out Inv _)].
intros c k Seg;destruct(YeM4 s hp acc _ _ ks ns ord half Base AT c k Seg)as(C1&C2&C3&Ap).
split;[exact C1|split;[exact C2|split;[exact C3|split]]].
- intros b' n' Rb;exact(Ap b' n'(or_introl Rb)).
- intros rec q H;split;[intros c' k' S';exact(Ap c' k'(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_introl S')))))))|].
exact(Ap rec 24(or_intror(or_intror(ex_intro _ rec(ex_intro _ q(conj H(or_intror(conj eq_refl eq_refl)))))))).
Qed.
Lemma Ymmq {F}(X:word 64->N->Prop)(s0 s t:state 64 F)hp stop rows rows' R R' out acc ks ns ord half:Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->accounts_at s hp acc(YtK rows R X)(YAc rows)ks ns ord half ->Yd6(Ymmo X acc ks ns ord half)s t stop rows' R' out ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->FLOOKUP(globals t)(strlit "bal_accounts")=Some(ValWord acc) ->(forall v,YAc rows v ->YAc rows' v) ->YgV t stop acc rows' R' X/\Yd6 X s0 t stop rows' R' out.
Proof.
intros Inv(_&Base&_)AT Wide Le Dom Be Bal Vals.
pose proof Inv as((_&_&Fz0) &_);pose proof Wide as((_&Sep&Fz) &_).
split;[split;[exact Bal|split;[exact Base|]]|exact(YeM7 X _ s0 s t stop rows' R' out Wide Fz0)].
refine(Y4Q _ _ _ _ _ _ _ _ _(Y9j s t hp stop acc _ _ _ _ ks ns ord half AT Le Dom Be _ _ Vals)).
- intros c k a Seg Ca;exact(Fz c k a(or_intror Seg)Ca).
- apply YeM9;intros b0 n0 O c k Seg.
destruct(Sep c k(or_intror Seg))as(_&_&_&ApR&ApRows).
destruct O as[Rb|[Xb|(rec&q&H& [S'|(-> & ->)])]].
+exact(ApR b0 n0 Rb).
+destruct(YeM4 s hp acc _ _ ks ns ord half Base AT c k Seg)as(_&_&_&Ap);exact(Ap b0 n0(or_intror(or_introl Xb))).
+exact(proj1(ApRows rec q H)b0 n0 S').
+exact(proj2(ApRows rec q H)).
Qed.
Lemma Ymmr:keeps_key(strlit "bal_accounts")Yht(Yh guestFn_lst_new)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ymms {F}(X:word 64->N->Prop)(s0 s u:state 64 F)hp rows rec0 r R out acc key top:let tab:=Yo r in Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->YpU tab hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yde(table_arrays_at r))(Qat.table_stride r)key 32 ->YsV s hp acc top ->evaluate(YeID,s)=(None,u) ->exists stop R1 rows1,Yd6 X s0 u stop rows1 R1 out/\YgV u stop acc rows1 R1 X/\R1 hp 24/\ YsV u stop acc top/\YBv u hp stop top/\FLOOKUP(locals u)(strlit "l")=Some(ValWord hp) /\ forall k,k<>strlit "l" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros tab Inv Acc H0 M T K Rel Steps Run.
destruct(Ymmp X s0 s hp rows R out acc Inv Acc)as(ks&ns&ord&half&AT&Wide).
set(W:=Ymmo X acc ks ns ord half)in*.
destruct accounts_key_preserved as(Entries&Good).
unfold YeID in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run;cbv[ProofBatch0071.QVI.loc]in Run.
destruct(evaluate(Call _(strlit "lst_new")_,s))as[[res0|]w]eqn:First in Run;[discriminate Run|].
destruct(YqI _ _ _ _ _ First)as(vs&pc&ls&sh&val&u4&Args&Look&Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),new_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(en1:=en)in*end.
assert(Me:mapped en1)by exact M.
assert(We:Yd6 W s en1 hp rows R out)by(apply(Yl0 W s s);[reflexivity|exact Wide]).
assert(Ie:Yd6 X s0 en1 hp rows R out)by(apply(Yl0 X s0 s);[reflexivity|exact Inv]).
assert(Ae:YgV en1 hp acc rows R X)by(change(YgV(Yj en1)hp acc rows R X);exact Acc).
destruct(YeLd W s en1 u4 rows hp R out val We Me(YeLX W s _ _ _ _ _ We)eq_refl eq_refl Body)as(data&h1& -> &Grow&W1&Rh&_).
pose proof W1 as(_& (_&_&_&_&_&Hp1&_)).
destruct(Ymmm X s0 en1 u4 hp rows R out acc top _ Ie Ae Me eq_refl eq_refl Body Steps h1 Hp1 Grow)as(B1&L1).
set(w:=set_var(strlit "l")(ValWord hp)(set_locals(locals s)u4))in*.
destruct(evaluate_invariants _ _ _ _ Body)as(D4&_&E4&_&_&_&C4&_).
pose proof(Yao(strlit "bal_accounts")Yht Entries(Yh guestFn_lst_new,en1)(proj1 Me)Ymmr _ _ Body)as G4.
assert(Ww:Yd6 W s w h1 rows(YXs R hp data)out)by(apply(Yl0 W s u4);[reflexivity|exact W1]).
destruct(Ymmq X s0 s w hp h1 rows rows R _ out acc ks ns ord half Inv Acc AT Ww Grow D4 E4(eq_trans G4(proj1 Acc))(fun v H=>H))as(Aw&Iw).
assert(Tw:FLOOKUP(locals w)(strlit "t")=Some(ValWord tab))by(unfold w;rewrite Yke by discriminate;exact T).
assert(Kw:FLOOKUP(locals w)(strlit "slot")=Some(ValWord key))by(unfold w;rewrite Yke by discriminate;exact K).
assert(Lw:FLOOKUP(locals w)(strlit "l")=Some(ValWord hp))by(unfold w;apply YnZ).
assert(Ow:forall k,k<>strlit "l" ->FLOOKUP(locals w)k=FLOOKUP(locals s)k)by(intros k Nk;unfold w;rewrite Yke by exact Nk;reflexivity).
assert(Mw:mapped w)by(split;[change(code u4=Yi);rewrite C4;exact(proj1 Me)|change(memaddrs u4=ordinaryDomain);rewrite D4;exact(proj2 Me)]).
assert(Bw:YsV w h1 acc top)by exact B1.
assert(Sw:YBv w hp h1 top)by exact L1.
assert(Dw:memaddrs w=memaddrs s)by exact D4.
assert(Ew:be w=be s)by exact E4.
clearbody w.
destruct(call_none _ _ _ _ Run)as(b&ls2&rt&v&z&Entry&Body2& ->).
pose proof Entry as(vs2&Args2&Look2&Tick2).
change(extra.OPT_MMAP(eval w)[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Tw,Kw,Lw in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 Mw),YeIH in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of Body2 with evaluate(_,?en)=_=>set(en2:=en)in*end.
assert(Me2:mapped en2)by exact Mw.
assert(We2:Yd6 W s en2 h1 rows(YXs R hp data)out)by(apply(Yl0 W s w);[reflexivity|exact Ww]).
assert(Ie2:Yd6 X s0 en2 h1 rows(YXs R hp data)out)by(apply(Yl0 X s0 w);[reflexivity|exact Iw]).
assert(Ae2:YgV en2 h1 acc rows(YXs R hp data)X)by(change(YgV(Yj en2)h1 acc rows(YXs R hp data)X);exact Aw).
pose proof(YeLO _ hp h1 _ _ _ _ _ _ 32 Rel Grow)as Rel1.
destruct(YeLj W s en2 z h1 rows(YXs R hp data)out rec0 r key hp v We2 H0 Rel1 Me2 eq_refl eq_refl eq_refl Rh Body2)as(stop&r1&Grow2&_&W2).
pose proof W2 as(_& (_&_&_&_&_&Hp2&_)).
destruct(Ymmn X s0 en2 z h1 rows(YXs R hp data)out acc top rec0 r key hp v Ie2 Ae2 H0 Rel1 Me2 eq_refl eq_refl eq_refl Rh Body2 Sw Bw stop Hp2)as(B2&Ls).
destruct(evaluate_invariants _ _ _ _ Body2)as(D5&_&E5&_).
pose proof(Yao(strlit "bal_accounts")Yht Entries(Yh guestFn_htab_set,en2)(proj1 Me2)setter_keeps_accounts _ _ Body2)as G5.
set(zf:=set_locals(locals w)z)in*.
assert(Wf:Yd6 W s zf stop(Y2f rows rec0 r1)(YXs R hp data)out)by(apply(Yl0 W s z);[reflexivity|exact W2]).
destruct(Ymmq X s0 s zf hp stop rows(Y2f rows rec0 r1)R _ out acc ks ns ord half Inv Acc AT Wf ltac:(lia)(eq_trans D5 Dw)(eq_trans E5 Ew)(eq_trans G5(proj1 Aw)))as(Af&If).
{ intros v0(q&Hq);destruct(classical_dec(v0=rec0))as[-> |Ne];[exists r1;right;split;reflexivity|exists q;left;split;[exact Ne|exact Hq]]. }
exists stop,(YXs R hp data),(Y2f rows rec0 r1).
split;[exact If|split;[exact Af|split;[exact Rh|split;[exact B2|split;[exact(Ls hp Rh Sw)|split;[exact Lw|exact Ow]]]]]].
Qed.
  Theorem write_lookup_now {F}(X:word 64->N->Prop)(s0 s z:state 64 F)rows rec0 r hp R out acc key(idx nv:word 64)ret:let tab:=Yo r in Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some(ValWord nv) ->YpU tab hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yde(table_arrays_at r))(Qat.table_stride r)key 32 ->YsV s hp acc(w2n idx) ->YXX s hp(w2n idx)tab ->evaluate(YU6,s)=(Some(panSem.Return ret),z) ->steps_now z acc(w2n idx).
Proof.
intros tab Inv Acc H0 M T K I V Rel Steps Slots Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Ybmu in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")tab)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
pose proof(Ysl en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yj s1=Yj s)by(transitivity(Yj z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yj s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0&u2&E0&Run2& ->);cbn[eval]in E0;injection E0 as<-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in*.
assert(F2:Yj s2=Yj s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:Yd6 X s0 s2 hp rows R out)by(apply(Yl0 X s0 s);[exact F2|exact Inv]).
assert(A2:YgV s2 hp acc rows R X)by(change(YgV(Yj s2)hp acc rows R X);rewrite F2;exact Acc).
assert(B2:YsV s2 hp acc(w2n idx))by(change(YsV(Yj s2)hp acc(w2n idx));rewrite F2;exact Steps).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite Yke by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply YnZ).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)by(intros k Nm Nl;unfold s2;rewrite Yke by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(YaG YeIF YeIG _ _ _ eq_refl Run2)as(u3&Choice&Up).
cut(steps_now u2 acc(w2n idx));[intros Done h Hh;exact(Done h Hh)|].
unfold YeIF in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0071.QVI.loc]in Choice.
destruct(YHP en z1 val Get)as[Missing|(st&v&_&_&Hit)].
- assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
assert(T2:Ya s2(strlit "t")tab)by(unfold Ya;rewrite Os2 by discriminate;exact T).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya;rewrite Os2 by discriminate;exact K).
destruct(Ymms X s0 s2 u3 hp rows rec0 r R out acc key(w2n idx)I2 A2 H0 M2 T2 K2 Rel B2 Choice)as(stop1&R1&rows1&I3&A3&Rh&B3&S3&Lu3&Ou3).
assert(M3:mapped u3)by exact(YI _ _ _ _ Choice M2).
refine(write_upsert_now X s0 u3 u2 stop1 rows1 R1 out acc hp idx nv ret I3 A3 M3 Rh Lu3 _ _ Up S3 B3).
+rewrite Ou3,Os2 by discriminate;exact I.
+rewrite Ou3,Os2 by discriminate;exact V.
- assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ms2,Hit;reflexivity. }
rewrite G in Choice;change(evaluate(Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))),s2)=(None,u3))in Choice.
assert(Ev:eval s2(RField 1(Var Local(strlit "m")))=Some v)by(cbn[eval];rewrite Ms2,Hit;reflexivity).
rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite Ev in Choice.
assert(Valid:is_valid_value s2 Local(strlit "l")v=bool_decide(shape_of v=shape_of(ValWord(n2w 0))))by(unfold is_valid_value,lookup_kvar;rewrite Ls2;reflexivity).
rewrite Valid in Choice.
destruct(bool_decide(shape_of v=shape_of(ValWord(n2w 0))))eqn:Sh in Choice;[|discriminate Choice].
injection Choice as<-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:YmE en tab(fun l=>R l 24/\YBv s l hp(w2n idx))).
{ assert(Ien:Yd6 X s0 en hp rows R out)by(apply(Yl0 X s0 s);[reflexivity|exact Inv]).
assert(Sen:YXX en hp(w2n idx)tab)by exact Slots.
pose proof Ien as(((Rows&_) &_) &_);destruct(Rows rec0 r H0)as(_&_& (B32&Row&_&Owned) &_).
refine(YXk en hp r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity)Row(YmmK _ _ _ _ _ Owned Sen)). }
rewrite Hit in Get.
destruct(YJ0 en z1 tab key x _ Cen Te Ke Outer Get)as(Rx&Sx).
set(s3:=set_var(strlit "l")(Val(Word x))s2)in*.
assert(I3:Yd6 X s0 s3 hp rows R out)by(apply(Yl0 X s0 s2);[reflexivity|exact I2]).
assert(A3:YgV s3 hp acc rows R X)by(change(YgV(Yj s3)hp acc rows R X);exact A2).
assert(S3:YBv s3 x hp(w2n idx))by(change(YBv(Yj s3)x hp(w2n idx));change(Yj s3)with(Yj s2);rewrite F2;exact Sx).
refine(write_upsert_now X s0 s3 u2 hp rows R out acc x idx nv ret I3 A3 M2 Rx _ _ _ Up S3 B2).
+unfold s3;apply YnZ.
+unfold s3;rewrite Yke,Os2 by discriminate;exact I.
+unfold s3;rewrite Yke,Os2 by discriminate;exact V.
Qed.
End QeqR.
Module QeqS.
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
Import QN QT QU QaB Qvb Qbe Qf0 QZ Qag Qae Qad QaQ Qau Q0p QZ7.
Import alignment.
Import Qat Qa9 Qbg Qcq.
Import Qks QN QT QU QZ Qad QQ Qae Qab Qax QaB QgM Qjy QJ QaQ Qau QcH Qvb QZ7 QVI.
Import SourceSemantics.
Import extra.
Import Qks Qjy QaB Qvb.
Import Qay QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT Qef Qnj Qha QgV Qkb QiP Q8a QqU QCe.
Import Base.
Import QmZ QWV QWq QaX QCe QqU Q8a.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import QayM Quw Qev QES ProtectedGlobal.
Import QbX.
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
Import QN QT QU QaB Qbe Qf0 Qab QZ QaQ QQ Qad Qae Qax Qvb.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QZ QJ QeQ Qg2 QaP Qad Qax Qm0 Qag QaB Qcz.
Import Classical.
Import Qcg Qad QAf.
Import List.
Import Base.
Import Qay QbM QaP QQ.
Import IRPreSettled Q83 QdVU.
Import Qm0 Qcz Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QqU QtM Qab QVI.
Import lemmas.
Import Q0l QZ Qa9 Qat Qae QQ QVI QdVY Qcz Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import QWq Q8a Qks QeN Qat.
Import QqU SiteTracker Qjy Qax QaB QVI.
Import QdVY Qcz Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qeon QeqC Qeq9 Qks.
Open Scope N_scope.
Import QeqG Qbg Qau QtM QCe QIe Q0p Qae QeqH.
Import alignment.
Import QeqP Qag QaB QgM Qjy Qev QES QCe QtM QqU QVI.
Open Scope N_scope.
  Lemma Ymmt {F}(X:word 64->N->Prop)(s0 s t:state 64 F)hp hp' rows R out top rec r:Yd6 X s0 s hp rows R out ->rows rec r ->memaddrs t=memaddrs s ->w2n hp<=w2n hp' -> (forall b n a,(R b n \/YV r b n) ->YD b n a ->memory t a=memory s a) ->YXX s hp top(Yo r) ->YXX t hp' top(Yo r).
Proof.
intros Inv Hr Dom Le Keep Deep.
pose proof Inv as(((Rows&_) &_) & (Below&_&_&_&_&_&_&Hi)).
destruct(Rows rec r Hr)as(_&_& (_&Row&_&Owned) &_).
destruct Row as((_&_&_& (_&_&_&_&_&pos&rn&live&slots&Lay&Head&_&_& (_&Rn) &_)) &_).
destruct(YmmT s _ _ _ _ _ _ _ _ _ _ Lay Head)as(Ns&Nx&_&F1&F2).
unfold YXX in*.
refine(YmmR s t _ _ rn _ _ _ _ Ns Nx Rn F1 F2 Dom(fun a Ca=>Keep _ _ a(or_intror(or_introl(conj eq_refl eq_refl)))Ca)(fun a Ca=>Keep _ _ a(or_intror(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))Ca)_(YmmK _ _ _ _ _ Owned Deep)).
intros l(Rl&St);refine(YmmP t l hp hp' top top Le(N.le_refl _)_).
destruct(Below l 24 Rl)as(_&_&L3);pose proof(w2n_lt hp)as Hh.
refine(YmmS s t l hp top ltac:(lia)(fun a Ca=>Keep l 24 a(or_introl Rl)Ca)_ St).
intros d n c a V _ High Ca.
destruct(owned_data X s0 s hp rows R out l d n c Inv Rl V)as(Rd&_).
{ change(w2n Yy)with 2952790016 in Hi;change(2^63)with 9223372036854775808;lia. }
exact(Keep d(c*40)a(or_introl Rd)Ca).
Qed.
Theorem Ymmu {F} X(s0 s t:state 64 F)heap rows R out acc key ptr top:Yd6 X s0 s heap rows R out ->YgV s heap acc rows R X ->YsV s heap acc top ->mapped s ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b n,X b n/\YD b n a) ->w2n key+20<=dimword 64 ->evaluate(YDp,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists heap' rows',w2n heap<=w2n heap' /\(forall rec r,rows rec r ->rows' rec r) /\YAc rows' ptr/\ Yd6 X s0 t heap' rows' R out/\YgV t heap' acc rows' R X/\ YsV t heap' acc top/\forall T,memory t ptr=Word T ->YXX t heap' top T.
Proof.
intros Inv AI0 Steps0 M K Q Fit Run;pose proof AI0 as(Acc&Base&AS).
pose proof Inv as(G&Reg);pose proof Reg as(Below&Data&Disj&Formed&Ro&Hp&Al&Limit).
pose proof(YeLz s heap acc _ _ AS)as AccB.
destruct(Below out 96 Ro)as(O1&_&O3).
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&Args&Look&CallA&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of CallA with evaluate(_,?en)=_=>destruct(Yd8 en z(n2w 40)val(proj1 M)eq_refl CallA)as(p&Ptr&Grow&Lim2& -> &Mem&Gz)end.
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in Ptr;pose proof Hp as Hp';unfold Yn in Hp';rewrite Hp' in Ptr;injection Ptr as<-.
set(tab1:=Yac heap(n2w 40))in*.
specialize(Grow Limit);change(w2n heap+40<=w2n tab1)in Grow.
lazymatch type of Tail with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Me:mapped entry)by exact(YI _ _ _ _ CallA M).
assert(He:Yn entry tab1)by(change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord tab1));rewrite Gz,FLOOKUP_UPDATE;reflexivity).
assert(Te:FLOOKUP(globals entry)(strlit "bal_accounts")=Some(ValWord acc))by(change(FLOOKUP(globals z)(strlit "bal_accounts")=Some(ValWord acc));rewrite Gz,FLOOKUP_UPDATE;exact Acc).
assert(Ke:FLOOKUP(locals entry)(strlit "addr")=Some(ValWord key))by(unfold entry;rewrite Yke by discriminate;exact K).
destruct(evaluate_invariants _ _ _ _ CallA)as(DomZ&_&BeZ&_).
destruct(YeLv entry u heap tab1 _ Me He ltac:(unfold sourceBase in*;lia)Lim2 ltac:(apply aligned_align)(YaS _ _ _)Grow Tail)as(caller&fin&tab2&l1&l2&l3&d1&d2&d3&stop&HA&KA&At&Pub&FrU&Mc&AdC&Hc&Bd1&Bd2&Bd3&Bd4&Bd5&Bd6&Bd7& (Bd8&Bd9) &Before&Fresh).
assert(Kc:FLOOKUP(locals caller)(strlit "addr")=Some(ValWord key))by(rewrite KA;exact Ke).
destruct accounts_key_preserved as(Entries&Good).
assert(Ac:FLOOKUP(globals caller)(strlit "bal_accounts")=Some(ValWord acc))by(rewrite(proj2(Yaf _ _ Entries _ _ _ _(proj1 Me)Good At));exact Te).
assert(DomC:memaddrs caller=memaddrs s)by(rewrite(proj2 Mc);exact(eq_sym(proj2 M))).
assert(BeC:be caller=be s)by(rewrite(reached_byte_order _ _ _ _ At);change(be z=be s);exact BeZ).
assert(MemKeep:forall a,w2n a+8<=w2n heap ->memory caller a=memory s a).
{ intros a Ba;rewrite(Before a Ba);change(memory z a=memory s a);rewrite Mem;reflexivity. }
pose proof(YeLT X s0 s caller heap heap rows R R G(N.le_refl _)DomC BeC(fun a _ B=>MemKeep a B)(fun b l H=>or_introl H)(fun l H=>H))as G1.
destruct(Fresh out ltac:(right;lia))as(T1&_).
destruct T1 as((Dom0&Cell0) &T88&Empty1).
destruct(YeLP caller stop tab1 R YBT ltac:(unfold sourceBase in*;lia)Empty1 ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);lia))as(ks&ns&ord&half&St&Segs).
set(rn:=fresh_row tab1 ks ns ord half)in*.
assert(Cell:memory caller heap=Word(Yo rn)).
{ unfold Yl in Cell0;rewrite(proj1 WORD_ADD_0)in Cell0;exact Cell0. }
assert(DomH:memaddrs caller heap)by(rewrite(proj1 WORD_ADD_0)in Dom0;exact Dom0).
pose proof(YeLw X s0 caller heap stop rows R heap rn G1(N.le_refl _)ltac:(lia)ltac:(change(w2n heap+40<=w2n tab1);lia)ltac:(lia)Cell DomH St ltac:(intros b0 n0 Rb;destruct(Below b0 n0 Rb);right;lia)Segs ltac:(intros b0 n0 Rb;exact(proj2(proj2(Below b0 n0 Rb))))ltac:(lia))as G2.
set(rows':=fun rec q=>rows rec q \/(rec=heap/\q=rn))in*.
pose proof(HA stop Hc)as AlC.
assert(RegC:Y8X caller stop R out).
{ apply(regions_kept s caller heap stop R out Reg Hc AlC ltac:(lia)).
intros b0 n0 a0 Rb Ca;apply MemKeep;destruct(Below b0 n0 Rb);unfold YD in Ca;lia. }
assert(InvC:Yd6 X s0 caller stop rows' R out)by exact(conj G2 RegC).
assert(ASc:YTJ caller stop acc(YtK rows' R X)(YAc rows')).
{ apply(YeLl s caller heap stop acc _ _ _ _ AS ltac:(lia)DomC BeC);[|intros v(r&H);exists r;left;exact H|exact MemKeep].
intros b0 n0[Rb|[Xb|(rec&r& [H|(-> & ->)] & [Seg|(-> & ->)])]].
- left;left;exact Rb.
- left;right;left;exact Xb.
- left;right;right;exists rec,r;split;[exact H|left;exact Seg].
- left;right;right;exists rec,r;split;[exact H|right;split;reflexivity].
- right;pose proof(Segs b0 n0 Seg);change(w2n tab1<=w2n b0)in H;lia.
- right;lia. }
  assert(Bc:YsV caller stop acc top).
{ refine(YmmQ caller heap stop acc top top ltac:(lia)(N.le_refl _)(YmmV X s0 s caller heap rows R out acc top Inv AI0 DomC _ Steps0)).
intros b0 n0 a0 Seg Ca;destruct(YTw X s0 s heap rows R out acc Inv AI0 b0 n0 Seg)as(_&_&Hi0&_).
apply MemKeep;unfold YD in Ca;lia. }
assert(Bf:YXX caller stop top tab1).
{ destruct Empty1 as(ks1&ns1&ord1&half1&Lay1&Head1&_).
destruct(YmmT caller tab1 ks1 ns1 ord1 _ 32 32 _ _ _ Lay1 Head1)as(N40&N64&_).
exists ns1,(n2w 1);split;[exact N40|split;[exact N64|intros i v Bi;change(w2n(n2w 1:word 64))with 1 in Bi;lia]]. }
set(V0:=fun v:word 64=>YAc rows' v/\forall T,memory caller v=Word T ->YXX caller stop top T).
assert(ASq:YTJ caller stop acc(YtK rows' R X)V0).
{ destruct ASc as[E|(Ow&Val)];[left;exact E|right;split;[exact Ow|exact(YmmK _ _ _ _ _ Val Bc)]]. }
assert(Vh:V0 heap).
{ split;[exists rn;right;split;reflexivity|intros T Et;rewrite Cell in Et;injection Et as<-;exact Bf]. }
unfold YZ0 in Pub.
destruct(YaG(Call(Some(None,None))(strlit "htab_set")_)_ _ _ _ eq_refl Pub)as(mid&CallP&Back).
destruct(call_none _ _ _ _ CallP)as(b2&ls2&rt2&v2&z2&EntryP&BodyP& ->).
pose proof EntryP as(vs2&Args2&Look2&_).
change(extra.OPT_MMAP(eval caller)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs2)in Args2.
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ac,Kc,AdC in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 Mc),YeIH in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- _|discriminate Look2].
lazymatch type of BodyP with evaluate(_,?x)=_=>set(en2:=x)in*end.
destruct(YeLm en2 z2 stop acc(YtK rows' R X)(YAc rows')key heap v2 ASc(YeLy X s0 caller stop rows' R out InvC)ltac:(intros a0 Qa;destruct(Q a0 Qa)as(b0&n0&Xb&Ca);exists b0,n0;split;[right;left;exact Xb|exact Ca])Fit Hc AlC Bd9 ltac:(lia)Mc eq_refl eq_refl eq_refl ltac:(exists rn;right;split;reflexivity)BodyP)as(stop2&Ht2&At2&Bound2&AS2&Keep2).
destruct(YeLm en2 z2 stop acc(YtK rows' R X)V0 key heap v2 ASq(YeLy X s0 caller stop rows' R out InvC)ltac:(intros a0 Qa;destruct(Q a0 Qa)as(b0&n0&Xb&Ca);exists b0,n0;split;[right;left;exact Xb|exact Ca])Fit Hc AlC Bd9 ltac:(lia)Mc eq_refl eq_refl eq_refl Vh BodyP)as(stopq&Htq&_&_&ASz&_).
assert(stopq=stop2)by(unfold Yn in Htq,Ht2;rewrite Ht2 in Htq;now injection Htq);subst stopq.
destruct(evaluate_invariants _ _ _ _ BodyP)as(Dom2&_&Be2&_).
assert(Move:forall v,V0 v ->forall T,memory z2 v=Word T ->YXX z2 stop2 top T).
{ intros v((r1&H1) &Deep)T Et.
pose proof InvC as(((RowsC&_) &_) &_);destruct(RowsC v r1 H1)as(Gv&_&_&_&V88&V24).
assert(Sv:memory z2 v=memory caller v).
{ refine(Keep2 v 24 v _ _);[right;right;exists v,r1;split;[exact H1|right;split;reflexivity]|unfold YD;pose proof(w2n_lt v);lia]. }
rewrite Sv,Gv in Et;injection Et as<-.
refine(Ymmt X s0 caller z2 stop stop2 rows' R out top v r1 InvC H1 Dom2 ltac:(lia)_(Deep _ Gv)).
intros b0 n0 a0[Rb|Seg]Ca;refine(Keep2 b0 n0 a0 _ Ca);[left;exact Rb|right;right;exists v,r1;split;[exact H1|left;exact Seg]]. }
assert(Bz:YsV z2 stop2 acc top).
{ destruct(YmmU z2 stop2 acc _ _ ASz)as(_&_&_&_&_&_&_&_&_&_&_&Values).
exact(owned_mono z2 acc _ _ _ Move Values). }
pose proof(return_var _ _ _ _ Back)as Rv;cbn[set_locals locals]in Rv;rewrite AdC in Rv;injection Rv as<-.
pose proof(Yao(strlit "bal_accounts")Yht Entries(Yh guestFn_htab_set,en2)(proj1 Mc)setter_keeps_accounts _ _ BodyP)as GA.
assert(Fz:Yj(set_locals(locals caller)z2)=Yj z2)by reflexivity.
exists stop2,rows';split;[lia|split;[intros rec r H;left;exact H|split;[exists rn;right;split;reflexivity|]]].
assert(Fin:Yj u=Yj z2).
{ rewrite FrU,(return_state _ _ _ _ Back);reflexivity. }
split.
- apply(Yl0 X s0 z2);[transitivity(Yj u);[reflexivity|exact Fin]|].
split;[exact(YeLx X s0 caller z2 stop stop2 rows' R G2 ltac:(lia)Dom2 Be2 Keep2)|].
apply(regions_kept caller z2 stop stop2 R out RegC Ht2 At2 ltac:(lia)).
intros b0 n0 a0 Rb Ca;exact(Keep2 b0 n0 a0(or_introl Rb)Ca).
- split;[|split].
2:{ lazymatch goal with|-YsV ?T _ _ _=>change(YsV(Yj T)stop2 acc top);replace(Yj T)with(Yj z2)by(rewrite<-Fin;reflexivity)end;exact Bz. }
2:{ lazymatch goal with|-forall T0,memory ?T _=Word T0 ->_=>change(forall T0,memory(Yj T)heap=Word T0 ->YXX(Yj T)stop2 top T0);replace(Yj T)with(Yj z2)by(rewrite<-Fin;reflexivity)end;exact(Move heap Vh). }
assert(AI:YgV z2 stop2 acc rows' R X)by(split;[rewrite GA;exact Ac|split;[exact Base|exact AS2]]).
lazymatch goal with|-YgV ?T _ _ _ _ _=>change(YgV(Yj T)stop2 acc rows' R X);replace(Yj T)with(Yj z2)by(rewrite<-Fin;reflexivity)end.
exact AI.
Qed.
End QeqS.
Module QeqT.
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
Import QN QT QU Qda Qa1 QaB Qbe Qf0 Qab QaQ QQ Qax.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qax Qm0 QZU QFU QaB.
Import Classical.
Import Qcg QAf.
Import List.
Import Base.
Import Qay QbM QaP QQ.
Import IRPreSettled Q83 QdVU.
Import Qm0 Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qvg QqU QtM Qab QVI.
Import lemmas.
Import Q0l Qa9 Qat QQ QVI QdVY Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import Qks QeN Qat.
Import QqU SiteTracker Qvg QFU Qjy Qax QaB QVI.
Import QdVY Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qeon Qvg QeqC QeqF Qeq9 Qks.
Open Scope N_scope.
Import QeqG QtM.
Import alignment.
Import QeqP QZU QFU QaB QgM Qjy QpN QtM QqU QVI.
Open Scope N_scope.
    Import QeqR QeqO.
Theorem write_lookup_now {F}(X:word 64->N->Prop)(s0 s z:state 64 F)rows rec0 r hp R out acc key(idx:word 64)nv ret:let tab:=Yo r in Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] ->YpU tab hp(array_keys(table_arrays_at r))(array_nodes(table_arrays_at r))(array_order(table_arrays_at r))(Yde(table_arrays_at r))(Qat.table_stride r)key 32 ->YsV s hp acc(w2n idx) ->YXX s hp(w2n idx)tab ->evaluate(YU6,s)=(Some(panSem.Return ret),z) ->steps_now z acc(w2n idx).
Proof.
intros tab Inv Acc H0 M T K I V Shp Rel Steps Slots Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Ybmu in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")tab)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
pose proof(Ysl en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yj s1=Yj s)by(transitivity(Yj z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yj s1));rewrite F1;exact M).
assert(Ms1:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
clearbody s1.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v0&u2&E0&Run2& ->);cbn[eval]in E0;injection E0 as<-.
set(s2:=set_var(strlit "l")(ValWord(n2w 0))s1)in*.
assert(F2:Yj s2=Yj s)by exact F1.
assert(M2:mapped s2)by exact M1.
assert(I2:Yd6 X s0 s2 hp rows R out)by(apply(Yl0 X s0 s);[exact F2|exact Inv]).
assert(A2:YgV s2 hp acc rows R X)by(change(YgV(Yj s2)hp acc rows R X);rewrite F2;exact Acc).
assert(B2:YsV s2 hp acc(w2n idx))by(change(YsV(Yj s2)hp acc(w2n idx));rewrite F2;exact Steps).
assert(Ms2:FLOOKUP(locals s2)(strlit "m")=Some val)by(unfold s2;rewrite Yke by discriminate;exact Ms1).
assert(Ls2:FLOOKUP(locals s2)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s2;apply YnZ).
assert(Os2:forall k,k<>strlit "m" ->k<>strlit "l" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)by(intros k Nm Nl;unfold s2;rewrite Yke by exact Nl;exact(Os1 k Nm)).
clearbody s2.
destruct(YaG YeIF YeIG _ _ _ eq_refl Run2)as(u3&Choice&Up).
cut(steps_now u2 acc(w2n idx));[intros Done h Hh;exact(Done h Hh)|].
unfold YeIF in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;cbv[ProofBatch0071.QVI.loc]in Choice.
destruct(YHP en z1 val Get)as[Missing|(st&v&_&_&Hit)].
- assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1))).
{ cbn[eval];rewrite Ms2,Missing;reflexivity. }
rewrite G in Choice;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Choice.
assert(T2:Ya s2(strlit "t")tab)by(unfold Ya;rewrite Os2 by discriminate;exact T).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya;rewrite Os2 by discriminate;exact K).
destruct(Ymms X s0 s2 u3 hp rows rec0 r R out acc key(w2n idx)I2 A2 H0 M2 T2 K2 Rel B2 Choice)as(stop1&R1&rows1&I3&A3&Rh&B3&S3&Lu3&Ou3).
assert(M3:mapped u3)by exact(YI _ _ _ _ Choice M2).
refine(QeqO.write_upsert_now X s0 u3 u2 stop1 rows1 R1 out acc hp idx nv ret I3 A3 M3 Rh Lu3 _ _ Shp Up S3 B3).
+rewrite Ou3,Os2 by discriminate;exact I.
+rewrite Ou3,Os2 by discriminate;exact V.
- assert(G:eval s2(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite Ms2,Hit;reflexivity. }
rewrite G in Choice;change(evaluate(Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))),s2)=(None,u3))in Choice.
assert(Ev:eval s2(RField 1(Var Local(strlit "m")))=Some v)by(cbn[eval];rewrite Ms2,Hit;reflexivity).
rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice;rewrite Ev in Choice.
assert(Valid:is_valid_value s2 Local(strlit "l")v=bool_decide(shape_of v=shape_of(ValWord(n2w 0))))by(unfold is_valid_value,lookup_kvar;rewrite Ls2;reflexivity).
rewrite Valid in Choice.
destruct(bool_decide(shape_of v=shape_of(ValWord(n2w 0))))eqn:Sh in Choice;[|discriminate Choice].
injection Choice as<-;apply bool_decide_spec in Sh.
destruct v as[[x]|vs'|nm fs];[|discriminate Sh|discriminate Sh].
assert(Outer:YmE en tab(fun l=>R l 24/\YBv s l hp(w2n idx))).
{ assert(Ien:Yd6 X s0 en hp rows R out)by(apply(Yl0 X s0 s);[reflexivity|exact Inv]).
assert(Sen:YXX en hp(w2n idx)tab)by exact Slots.
pose proof Ien as(((Rows&_) &_) &_);destruct(Rows rec0 r H0)as(_&_& (B32&Row&_&Owned) &_).
refine(YXk en hp r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity)Row(YmmK _ _ _ _ _ Owned Sen)). }
rewrite Hit in Get.
destruct(YJ0 en z1 tab key x _ Cen Te Ke Outer Get)as(Rx&Sx).
set(s3:=set_var(strlit "l")(Val(Word x))s2)in*.
assert(I3:Yd6 X s0 s3 hp rows R out)by(apply(Yl0 X s0 s2);[reflexivity|exact I2]).
assert(A3:YgV s3 hp acc rows R X)by(change(YgV(Yj s3)hp acc rows R X);exact A2).
assert(S3:YBv s3 x hp(w2n idx))by(change(YBv(Yj s3)x hp(w2n idx));change(Yj s3)with(Yj s2);rewrite F2;exact Sx).
refine(QeqO.write_upsert_now X s0 s3 u2 hp rows R out acc x idx nv ret I3 A3 M2 Rx _ _ _ Shp Up S3 B2).
+unfold s3;apply YnZ.
+unfold s3;rewrite Yke,Os2 by discriminate;exact I.
+unfold s3;rewrite Yke,Os2 by discriminate;exact V.
Qed.
End QeqT.
Module QeqU.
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
Import QN QT QU Qda Qa1 Qbe Qf0 QaQ Qau QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QU QQ Qab Qa1 Qax QgM Qjy QJ QaQ Qau QcH Qvg Qth QZ7 QVI.
Import SourceSemantics.
Import extra.
Import Qjy Qvg.
Import Qay QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT Qef Qnj Qha QgV Qkb QiP QqU.
Import Base.
Import QmZ QaX QqU.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QcZ QbX.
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
Import QN QT QU Qda Qa1 Qbe Qf0 Qab QaQ QQ Qax.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qax Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import Base.
Import Qay QbM QaP QQ.
Import IRPreSettled Q83 QdVU.
Import Qm0 Qcz Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qvg QqU QtM Qab QVI.
Import lemmas.
Import Q0l Qa9 Qat QQ QVI Qatn QdVY Qcz Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import QeN Qat.
Import QqU SiteTracker Qvg Qjy Qax QVI.
Import QdVY Qcz Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qeon Qvg QeqC Qeq9 Qth.
Open Scope N_scope.
Import QeqG Qau QtM.
Import alignment.
Import QeqP QgM Qjy Qatn Qth QVI QqU QtM QeqR QeqS.
Open Scope N_scope.
  Theorem Ymmv {F}(X:word 64->N->Prop)(s0 s t:state 64 F)hp rows R out acc key ptr top:Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->YsV s hp acc top ->mapped s ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b n,X b n/\YD b n a) ->w2n key+20<=dimword 64 ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->exists hp' rows',w2n hp<=w2n hp' /\YAc rows' ptr/\Yd6 X s0 t hp' rows' R out/\YgV t hp' acc rows' R X/\ YsV t hp' acc top/\forall T,memory t ptr=Word T ->YXX t hp' top T.
Proof.
intros Inv Acc Steps M K Q Fit Run.
assert(Outer:YmE s acc(fun rec=>YAc rows rec/\forall T,memory s rec=Word T ->YXX s hp top T)).
{ destruct Acc as(_&_& [(ks&ns&ord&half&_&_&Empty&_)|(Owned&Values)]);[left;exact Empty|].
exact(YbnU s acc hp 20 24 _ _ Owned(YmmK _ _ _ _ _ Values Steps)). }
destruct(Ye8r s t acc key ptr _ M(proj1 Acc)K Outer Run)as[((Val&Deep) &Fr)|(en&fin&_&Alloc&Fe&Ke&Ft)].
- exists hp,rows;split;[lia|split;[exact Val|split;[|split;[|split]]]].
+exact(Yl0 X s0 s t hp rows R out Fr Inv).
+change(YgV(Yj t)hp acc rows R X);rewrite Fr;exact Acc.
+change(YsV(Yj t)hp acc top);rewrite Fr;exact Steps.
+change(forall T,memory(Yj t)ptr=Word T ->YXX(Yj t)hp top T);rewrite Fr;exact Deep.
- assert(Ie:Yd6 X s0 en hp rows R out)by exact(Yl0 X s0 s en hp rows R out Fe Inv).
assert(Ae:YgV en hp acc rows R X)by(change(YgV(Yj en)hp acc rows R X);rewrite Fe;exact Acc).
assert(Be:YsV en hp acc top)by(change(YsV(Yj en)hp acc top);rewrite Fe;exact Steps).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Fe;exact M).
destruct(Ymmu X s0 en fin hp rows R out acc key ptr top Ie Ae Be Me Ke Q Fit Alloc)as(hp' &rows' &Le&_&Own&I2&A2&B2&D2).
exists hp',rows';split;[exact Le|split;[exact Own|split;[|split;[|split]]]].
+exact(Yl0 X s0 fin t hp' rows' R out Ft I2).
+change(YgV(Yj t)hp' acc rows' R X);rewrite Ft;exact A2.
+change(YsV(Yj t)hp' acc top);rewrite Ft;exact B2.
+change(forall T,memory(Yj t)ptr=Word T ->YXX(Yj t)hp' top T);rewrite Ft;exact D2.
Qed.
Import QayQ QeqT.
Theorem Ymmw {F}(X:word 64->N->Prop)(s0 s z:state 64 F)hp rows R out acc key slot(idx:word 64)nv ret:Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->YsV s hp acc(w2n idx) ->mapped s ->Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->FLOOKUP(locals s)(strlit "new_value")=Some nv ->shape_of nv=Comb[One;One;One;One] -> (forall a,YcI key 20 a ->exists b n,X b n/\YD b n a) ->w2n key+20<=dimword 64 -> (forall a,YcI slot 32 a ->exists b n,X b n/\YD b n a) ->evaluate(Yh guestFn_add_storage_write,s)=(Some(panSem.Return ret),z) ->steps_now z acc(w2n idx).
Proof.
intros Inv AI Steps M K SL I V Shp QK FitK QS Run.
rewrite write_body_shape in Run;cbv[ProofBatch0071.QVI.loc]in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Call1&Tail& ->).
pose proof(Yp1 _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call1)as Sh.
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
destruct val as[[w]|vs'|nm fs];try discriminate Sh.
lazymatch type of Call1 with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ien:Yd6 X s0 en hp rows R out)by exact(Yl0 X s0 s en hp rows R out eq_refl Inv).
assert(Aen:YgV en hp acc rows R X)by(change(YgV(Yj en)hp acc rows R X);exact AI).
assert(Ben:YsV en hp acc(w2n idx))by exact Steps.
destruct(Ymmv X s0 en z1 hp rows R out acc key w _ Ien Aen Ben M eq_refl QK FitK Call1)as(hp1&rows1&Le1& (r&Hr) &I1&A1&B1&D1).
lazymatch type of Tail with evaluate(_,?x)=_=>set(s2:=x)in*end.
assert(I2:Yd6 X s0 s2 hp1 rows1 R out)by exact(Yl0 X s0 z1 s2 hp1 rows1 R out eq_refl I1).
assert(A2:YgV s2 hp1 acc rows1 R X)by(change(YgV(Yj s2)hp1 acc rows1 R X);exact A1).
assert(B2:YsV s2 hp1 acc(w2n idx))by exact B1.
assert(D2:forall T,memory s2 w=Word T ->YXX s2 hp1(w2n idx)T)by exact D1.
assert(Ad2:FLOOKUP(locals s2)(strlit "ad")=Some(ValWord w))by(unfold s2;apply YnZ).
assert(Os2:forall k,k<>strlit "ad" ->FLOOKUP(locals s2)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s2;rewrite Yke by exact Nk;reflexivity).
assert(M2:mapped s2)by(split;[change(code z1=Yi);rewrite(proj1(proj2(proj2(proj2(proj2(proj2(proj2(evaluate_invariants _ _ _ _ Call1))))))));exact(proj1 M)|change(memaddrs z1=ordinaryDomain);rewrite(proj1(evaluate_invariants _ _ _ _ Call1));exact(proj2 M)]).
clearbody s2.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(tv&last&Read&Rest& ->).
pose proof I2 as(((Rows2&_) &_&_) &_);destruct(Rows2 w r Hr)as(Gr&Mr&_).
cbn[eval extra.OPT_MMAP]in Read;rewrite Ad2 in Read;cbn in Read.
rewrite !(proj1 WORD_ADD_0)in Read.
destruct(classical_dec _)in Read;[|discriminate Read].
rewrite Gr in Read;injection Read as<-.
set(s3:=set_var(strlit "t")(Val(Word(Yo r)))s2)in*.
assert(I3:Yd6 X s0 s3 hp1 rows1 R out)by exact(Yl0 X s0 s2 s3 hp1 rows1 R out eq_refl I2).
assert(A3:YgV s3 hp1 acc rows1 R X)by(change(YgV(Yj s3)hp1 acc rows1 R X);exact A2).
assert(B3:YsV s3 hp1 acc(w2n idx))by exact B2.
assert(D3:YXX s3 hp1(w2n idx)(Yo r))by exact(D2 _ Gr).
assert(M3:mapped s3)by exact M2.
assert(T3:Ya s3(strlit "t")(Yo r))by(unfold Ya,s3;apply YnZ).
assert(K3:Ya s3(strlit "slot")slot)by(unfold Ya,s3;rewrite Yke,Os2 by discriminate;exact SL).
assert(Id3:FLOOKUP(locals s3)(strlit "idx")=Some(ValWord idx))by(unfold s3;rewrite Yke,Os2 by discriminate;exact I).
assert(V3:FLOOKUP(locals s3)(strlit "new_value")=Some nv)by(unfold s3;rewrite Yke,Os2 by discriminate;exact V).
clearbody s3.
pose proof(YeMJ X s0 s3 hp1 rows1 R out w r slot I3 Hr QS)as Rel.
pose proof(QeqT.write_lookup_now X s0 s3 last rows1 w r hp1 R out acc slot idx nv ret I3 A3 Hr M3 T3 K3 Id3 V3 Shp Rel B3 D3 Rest)as Done.
intros h Hh;exact(Done h Hh).
Qed.
End QeqU.
Module QeqV.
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
Import QN QT QU Qa1 QaB Qvb Qbe Qf0 Q1d Qag Qad QaQ Qau QZ7.
Import alignment.
Import Qat Q2z Qm5 Qa9 Qkk.
Import Qks QN QT QU Qad QQ Qab Qa1 Qax QaB QgM Qjy QJ QaQ Qau Qvg QZU QFU Qth Qvb QZ7 QVI.
Import SourceSemantics.
Import extra.
Import Qks QFU Qjy QaB Qvb QZU Qvg QaxO.
Import Qay QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT Qef Qnj Qha QgV Qkb QiP QR8 QqU.
Import Base.
Import QmZ QaX QqU.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qev QES ProtectedGlobal.
Import QbX.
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
Import QN QT QU Qa1 QaB Qbe Qf0 Q1d Qab QaQ QQ Qad Qax Qvb.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qad Qax Qm0 Qag QZU QFU QaB QR8 Qcz.
Import Classical.
Import Qcg Qad QAf.
Import List.
Import Base.
Import Qay QbM QaP QQ.
Import Q1d IRPreSettled Q83 QdVU.
Import Qm0 Qcz Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qvg QqU QtM Qab QVI.
Import lemmas.
Import Q0l Qa9 Qat QQ QVI QdVY Qcz Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import Qks QeN Qat.
Import QqU SiteTracker QR8 QaxO Qvg QFU Qjy Qax QaB QVI.
Import QdVY Qcz Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qeon Qvg QeqC QeqF Qeq9 Qth Qks.
Open Scope N_scope.
Import QeqG Qau QtM Qkk QIe QeqH QeqM QeqN.
Import alignment.
Import QeqP Qag QFU QaB QR8 QgM Qjy Qev QES Qth QVI QqU QtM QsF QZU Q2z QaxO QeqR.
Open Scope N_scope.
  Lemma YeMA:keeps_key(strlit "bal_accounts")Yht(Yh guestFn_bal_list_remove_idx)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ymmx {F}(X:word 64->N->Prop)(s0 s t:state 64 F)hp rows R out acc top rec0 r0 ret:Yd6 X s0 s hp rows R out ->YgV s hp acc rows R X ->rows rec0 r0 ->mapped s ->Ya s(strlit "t")(Yo r0) ->evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return ret),t) ->YsV s hp acc top ->YsV t hp acc top.
Proof.
intros Inv Acc H0 M T Run Steps.
pose proof Inv as(((Rows&Pairs) &_) & (Below&Data&_&Formed&_&Hp&Al&Hi)).
pose proof(w2n_lt hp)as Hhp;pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(Rows rec0 r0 H0)as(G0&_& (B0&Row0&Apart0&Owned0) &_).
  pose proof(Ywu s t r0 hp ret(proj1 Row0)(proj1 M)T Run)as Wr.
assert(Keep:forall b n a,(forall c k,YV r0 c k ->YU b n c k) ->YD b n a ->memory t a=memory s a).
{ intros b n a Ap Ca;apply Wr;intros(c&k&Seg&Ck);exact(YeHu b n c k a a(Ap c k Seg)Ca Ck eq_refl). }
assert(KeepR:forall b n a,R b n ->YD b n a ->memory t a=memory s a).
{ intros b n a Rb Ca.
exact(Keep b n a(fun c k Seg=>Apart0 b n c k Rb Seg)Ca). }
  assert(Lists:forall l1,R l1 24 ->YBv s l1 hp top ->YBv t l1 hp top).
{ intros l1 Rl1 S1.
destruct(Below l1 24 Rl1)as(_&_&L3).
refine(YmmS s t l1 hp top ltac:(lia)(fun a Ca=>KeepR l1 24 a Rl1 Ca)_ S1).
intros d n c a W _ High Ca.
destruct(owned_data X s0 s hp rows R out l1 d n c Inv Rl1 W)as(Rd&_).
{ change(w2n Yy)with 2952790016 in Hi;change(2^63)with 9223372036854775808;lia. }
exact(KeepR d(c*40)a Rd Ca). }
  pose proof Acc as(_&_&AS).
destruct(YmmU s hp acc _ _ AS)as(ks&ns&ord&cap&nx&Ns&Nx&Le&F1&F2&Piece&Values).
assert(KeepA:forall b n a,Yr5 acc ks ns ord cap 24 b n ->YD b n a ->memory t a=memory s a).
{ intros b n a Seg Ca;pose proof(Piece b n Seg)as Pc.
destruct(YTw X s0 s hp rows R out acc Inv Acc b n(or_intror Pc))as(A1&A2&A3&_).
refine(Keep b n a _ Ca);intros c k Sc.
destruct Pc as(ks' &ns' &ord' &pos&cp&_&_&_&_&Sep&Seg').
pose proof(Sep c k(or_intror(or_intror(ex_intro _ rec0(ex_intro _ r0(conj H0(or_introl Sc)))))))as Ap.
unfold YoY,Yr5,YU in*;intuition(subst;lia). }
refine(YmmR s t acc ns nx cap _ _ _ Ns Nx Le F1 F2 Dom(fun a Ca=>KeepA acc 88 a(or_introl(conj eq_refl eq_refl))Ca) (fun a Ca=>KeepA ns((cap+1)*32)a(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))Ca)_(YmmK _ _ _ _ _ Values Steps)).
intros rec((r&Hr) &Deep)tab At.
destruct(Rows rec r Hr)as(Gr&_& (B32&Row&_&Owned) &_&R88&R24).
assert(Same:memory t rec=memory s rec).
{ refine(Keep rec 24 rec(fun c k Seg=>proj1(Pairs rec0 r0 rec r H0 Hr)c k Seg)_);unfold YD;lia. }
rewrite Same,Gr in At;injection At as<-;specialize(Deep _ Gr);unfold YXX in*.
destruct(classical_dec(Yo r0=Yo r))as[Eq|Ne].
- destruct(proj1(proj2(Pairs rec0 r0 rec r H0 Hr))Eq)as(_& <-).
pose proof(YmmK _ _ _ _ _ Owned Deep)as Both;rewrite<-B0 in Both.
destruct(YeHs s t hp r0 ret(fun q=>R q 24/\YBv s q hp top)Row0 Both(proj1 M)T Run)as(_&Res).
rewrite B0 in Res;refine(owned_mono t _ _ _ _ _ Res);intros q(Rq&Sq);exact(Lists q Rq Sq).
- assert(Kr:forall b n a,YV r b n ->YD b n a ->memory t a=memory s a).
{ intros b n a Seg Ca;destruct(YCN s hp r b n Row Seg)as(A1&A2&A3).
refine(Keep b n a _ Ca);intros c k Sc.
exact(proj2(proj2(Pairs rec0 r0 rec r H0 Hr))Ne b n c k Seg Sc). }
destruct Row as((_&_&_& (_&_&_&_&_&pos&rn&live&slots&Lay&Head&_&_& (_&Rn) &_)) &_).
destruct(YmmT s _ _ _ _ _ _ _ _ _ _ Lay Head)as(Ns' &Nx' &_&F1' &F2').
refine(YmmR s t _ _ rn _ _ _ _ Ns' Nx' Rn F1' F2' Dom(fun a Ca=>Kr _ _ a(or_introl(conj eq_refl eq_refl))Ca)(fun a Ca=>Kr _ _ a(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))Ca) (fun q J=>Lists q(proj1 J)(proj2 J))(YmmK _ _ _ _ _ Owned Deep)).
Qed.
Theorem Ymmy {F}(X:word 64->N->Prop)(s0 s z:state 64 F)rows rec0 r heap R out acc key idx ret top:let tab:=Yo r in Yd6 X s0 s heap rows R out ->YgV s heap acc rows R X ->YsV s heap acc top ->YXX s heap top tab ->rows rec0 r ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->evaluate(YeIK,s)=(Some(panSem.Return ret),z) ->YsV z heap acc top.
Proof.
intros tab Inv AI Steps Slots H0 M T K I Run.
destruct(Ymmp X s0 s heap rows R out acc Inv AI)as(ks&ns&ord&half&AT&Wide).
set(Wd:=Ymmo X acc ks ns ord half)in*.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Ybmu in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")tab)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
assert(Ien:Yd6 X s0 en heap rows R out)by(apply(Yl0 X s0 s);[reflexivity|exact Inv]).
pose proof(Ysl en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "sl")val(set_locals(locals s)z1))in*.
assert(F1:Yj s1=Yj s)by(transitivity(Yj z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yj s1));rewrite F1;exact M).
assert(I1:Yd6 X s0 s1 heap rows R out)by(apply(Yl0 X s0 s);[exact F1|exact Inv]).
assert(B1:YsV s1 heap acc top)by(change(YsV(Yj s1)heap acc top);rewrite F1;exact Steps).
assert(A1:YgV s1 heap acc rows R X)by(change(YgV(Yj s1)heap acc rows R X);rewrite F1;exact AI).
assert(W1:Yd6 Wd s s1 heap rows R out)by(apply(Yl0 Wd s s);[exact F1|exact Wide]).
assert(D1:memaddrs s1=memaddrs s)by exact(f_equal(@memaddrs 64 F)F1).
assert(E1:be s1=be s)by exact(f_equal(@be 64 F)F1).
assert(S1:forall l,YBv s l heap top ->YBv s1 l heap top)by(intros l St;change(YBv(Yj s1)l heap top);rewrite F1;exact St).
assert(Ss:FLOOKUP(locals s1)(strlit "sl")=Some val)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "sl" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
clearbody s1.
change(YsV u heap acc top).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
destruct(evaluate(remove_guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _<-.
assert(Fu:Yj u1=Yj s1).
{ unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _<-;reflexivity).
destruct(negb _);[exact(YeIM _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _<-;reflexivity]. }
change(YsV(Yj u1)heap acc top);rewrite Fu;exact B1. }
unfold remove_guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YHP en z1 val Get)as[Missing|(st&v&_&_&Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ss,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YeIL _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "sl")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ss,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as<-.
destruct(YaG YeIJ _ _ _ _ eq_refl Tail)as(u2&Cl&Rest).
destruct(call_none _ _ _ _ Cl)as(b2&ls2&rt2&v2&z2&Entry&Body& ->).
pose proof Entry as(vs2&Args2&Look2&_).
change(extra.OPT_MMAP(eval s1)[RField 1(Var Local(strlit "sl"));Const(n2w 40);Var Local(strlit "idx")]=Some vs2)in Args2.
assert(Is1:FLOOKUP(locals s1)(strlit "idx")=Some(ValWord idx))by(rewrite Os1 by discriminate;exact I).
cbn[extra.OPT_MMAP eval]in Args2;rewrite Ss,Hit,Is1 in Args2;cbn in Args2;injection Args2 as<-.
unfold lookup_code in Look2;rewrite(proj1 M1),remove_decl in Look2.
destruct v as[[x]|vs'|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2; [injection Look2 as<- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? H _];cbn in H;discriminate H..].
assert(Outer:YmE en tab(fun l=>R l 24/\YBv s l heap top)).
{ assert(Slots0:YXX en heap top tab)by exact Slots.
destruct Ien as(((Rows&_) &_) &_);destruct(Rows rec0 r H0)as(_&_& (B32&Row&_&Owned) &_).
exact(YXk en heap r(n2w 32*n2w 8)%w _ ltac:(rewrite B32;reflexivity)Row(YmmK _ _ _ _ _ Owned Slots0)). }
rewrite Hit in Get.
destruct(YJ0 en z1 tab key x _ Cen Te Ke Outer Get)as(Rx&Sx0).
lazymatch type of Body with evaluate(_,?x)=_=>set(en2:=x)in*end.
assert(Ie2:Yd6 X s0 en2 heap rows R out)by(apply(Yl0 X s0 s1);[reflexivity|exact I1]).
assert(We2:Yd6 Wd s en2 heap rows R out)by(apply(Yl0 Wd s s1);[reflexivity|exact W1]).
pose proof(YeLg Wd s en2 z2 heap rows R out x v2 We2 Rx(proj1 M1)eq_refl eq_refl Body)as W2.
pose proof Ie2 as(_& (_&_&_&_&_&Hp0&_&Hi)).
assert(Ae2:YgV en2 heap acc rows R X)by(change(YgV(Yj en2)heap acc rows R X);exact A1).
assert(Sx:YBv en2 x heap top)by exact(S1 x Sx0).
assert(Be2:YsV en2 heap acc top)by exact B1.
destruct(Ymml en2 z2 x heap idx top v2 M1 Hi eq_refl eq_refl Sx Body eq_refl)as(Ch&Sz).
destruct(evaluate_invariants _ _ _ _ Body)as(D2&_&E2&_&_&_&C2&_).
pose proof(Ymmi X s0 en2 z2 heap heap rows R out acc top x Ie2 Ae2 D2(N.le_refl _)Rx Ch Sz Be2)as B2.
destruct accounts_key_preserved as(Entries&Good).
pose proof(Yao(strlit "bal_accounts")Yht Entries(Yh guestFn_bal_list_remove_idx,en2)(proj1 M1)YeMA _ _ Body)as G2.
set(w2:=set_locals(locals s1)z2)in*.
assert(Ww:Yd6 Wd s w2 heap rows R out)by(apply(Yl0 Wd s z2);[reflexivity|exact W2]).
destruct(Ymmq X s0 s w2 heap heap rows rows R R out acc ks ns ord half Inv AI AT Ww(N.le_refl _)(eq_trans D2 D1)(eq_trans E2 E1)(eq_trans G2(proj1 A1))(fun v H=>H))as(Aw&Iw0).
assert(Bw:YsV w2 heap acc top)by exact B2.
assert(Mw:mapped w2)by(split;[change(code z2=Yi);rewrite C2;exact(proj1 M1)|change(memaddrs z2=ordinaryDomain);rewrite D2;exact(proj2 M1)]).
assert(Iw:Yd6 X s0 w2 heap rows R out)by exact Iw0.
assert(Cw:code w2=Yi)by(change(code z2=Yi);rewrite C2;exact(proj1 M1)).
assert(Tw:FLOOKUP(locals w2)(strlit "t")=Some(ValWord tab))by(change(FLOOKUP(locals s1)(strlit "t")=Some(ValWord tab));rewrite Os1 by discriminate;exact T).
assert(Kw:FLOOKUP(locals w2)(strlit "slot")=Some(ValWord key))by(change(FLOOKUP(locals s1)(strlit "slot")=Some(ValWord key));rewrite Os1 by discriminate;exact K).
clearbody w2.
destruct(YaG YeII _ _ _ _ eq_refl Rest)as(u3&Dr&Rt).
rewrite(return_state _ _ _ _ Rt);change(YsV u3 heap acc top).
unfold YeII in Dr;rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr.
destruct(eval w2 _)as[[[w]| | ]|];try discriminate Dr.
destruct(negb _).
- destruct(call_none _ _ _ _ Dr)as(b3&ls3&rt3&v3&z3&Entry3&Body3& ->).
pose proof Entry3 as(vs3&Args3&Look3&_).
change(extra.OPT_MMAP(eval w2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some vs3)in Args3.
cbn[extra.OPT_MMAP eval]in Args3;rewrite Tw,Kw in Args3;injection Args3 as<-.
destruct del_decl as(ps&Dd& ->).
unfold lookup_code in Look3;rewrite Cw,Dd in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- _|discriminate Look3].
lazymatch type of Body3 with evaluate(_,?x)=_=>set(en3:=x)in*end.
assert(Ie3:Yd6 X s0 en3 heap rows R out)by(apply(Yl0 X s0 w2);[reflexivity|exact Iw]).
assert(Ae3:YgV en3 heap acc rows R X)by(change(YgV(Yj en3)heap acc rows R X);exact Aw).
assert(Be3:YsV en3 heap acc top)by exact Bw.
change(YsV z3 heap acc top).
exact(Ymmx X s0 en3 z3 heap rows R out acc top rec0 r v3 Ie3 Ae3 H0 Mw eq_refl Body3 Be3).
- rewrite evaluate_eqn in Dr;cbn[evaluate_body]in Dr;injection Dr as<-;exact Bw.
Qed.
Theorem Ymmz {F}(X:word 64->N->Prop)(s0 s z:state 64 F)rows heap R out acc addr key idx ret top:Yd6 X s0 s heap rows R out ->YgV s heap acc rows R X ->YsV s heap acc top ->mapped s ->Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->evaluate(Yh guestFn_remove_storage_write,s)=(Some(panSem.Return ret),z) ->YsV z heap acc top.
Proof.
intros Inv AI Steps M A K I Run;pose proof(proj1 AI)as Acc.
assert(Outer:YmE s acc(fun rec=>YAc rows rec/\forall T,memory s rec=Word T ->YXX s heap top T)).
{ destruct AI as(_&_& [(ks&ns&ord&half&_&_&Empty&_)|(Owned&Values)]);[left;exact Empty|].
exact(YbnU s acc heap 20 24 _ _ Owned(YmmK _ _ _ _ _ Values Steps)). }
rewrite remove_body_exact in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,A in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Ybmu in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")acc)by reflexivity.
assert(Ke:Ya en(strlit "key")addr)by reflexivity.
pose proof(Ysl en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yj s1=Yj s)by(transitivity(Yj z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yj s1));rewrite F1;exact M).
assert(I1:Yd6 X s0 s1 heap rows R out)by(apply(Yl0 X s0 s);[exact F1|exact Inv]).
assert(A1:YgV s1 heap acc rows R X)by(change(YgV(Yj s1)heap acc rows R X);rewrite F1;exact AI).
assert(B1:YsV s1 heap acc top)by(change(YsV(Yj s1)heap acc top);rewrite F1;exact Steps).
assert(S1:forall T,YXX s heap top T ->YXX s1 heap top T)by(intros T0 St;change(YXX(Yj s1)heap top T0);rewrite F1;exact St).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YnZ).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yke by exact Nk;reflexivity).
assert(Mem1:memory s1=memory s)by exact(f_equal(@memory 64 F)F1).
assert(Dom1:memaddrs s1=memaddrs s)by exact(f_equal(@memaddrs 64 F)F1).
clearbody s1.
change(YsV u heap acc top).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
{ injection Tail as _<-.
assert(Fu:Yj u1=Yj s1).
{ unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(eval s1 _)as[[[w]| | ]|];try(injection Gd as _<-;reflexivity).
destruct(negb _);[exact(YeIM _ _ _ _ Gd)|rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as _<-;reflexivity]. }
change(YsV(Yj u1)heap acc top);rewrite Fu;exact B1. }
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YHP en z1 val Get)as[Missing|(st&v&_&_&Hit)].
{ assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YeIL _ _ _ Gd)). }
assert(G:eval s1(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as<-.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(tv&last&Read&Rest& ->).
change(YsV last heap acc top).
cbn[eval extra.OPT_MMAP]in Read;rewrite Ms,Hit in Read.
destruct v as[[rec]|vs'|nm fs];cbn in Read;try discriminate Read.
rewrite !(proj1 WORD_ADD_0)in Read.
rewrite Hit in Get.
destruct(YJ0 en z1 acc addr rec _ Cen Te Ke Outer Get)as((r&Hr) &Deep).
pose proof I1 as(((Rows&_) &_) &_);destruct(Rows rec r Hr)as(Gr&Mr&_).
destruct(classical_dec _)in Read;[|discriminate Read].
rewrite Gr in Read;injection Read as<-.
set(s2:=set_var(strlit "t")(ValWord(Yo r))s1)in*.
assert(I2:Yd6 X s0 s2 heap rows R out)by(apply(Yl0 X s0 s1);[reflexivity|exact I1]).
assert(T2:Ya s2(strlit "t")(Yo r))by(unfold Ya,s2;apply YnZ).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yke,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yke,Os1 by discriminate;exact I).
assert(D2:YXX s2 heap top(Yo r)).
{ refine(S1 _(Deep _ _));change(memory s rec=Word(Yo r));rewrite<-Mem1;exact Gr. }
assert(A2:YgV s2 heap acc rows R X)by(change(YgV(Yj s2)heap acc rows R X);exact A1).
assert(B2:YsV s2 heap acc top)by exact B1.
exact(Ymmy X s0 s2 last rows rec r heap R out acc key idx ret top I2 A2 B2 D2 Hr M1 T2 K2 I2' Rest).
Qed.
End QeqV.
Module QeqW.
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
Import QN QT QU Qbe Qf0 Qab QaQ QQ Qae.
Import panSem.
Import panProps.
Import QU QT QQ QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QaS QJ QeQ Qg2 QaP Qm0 Qme.
Import Classical.
Import Qcg QAf.
Import List.
Import Base.
Import Qay QbM QaP QQ.
Import IRPreSettled Q83 QdVU.
Import Qm0 Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qab.
Import lemmas.
Import Qya Q0l Qa9 Qat Qae QQ Qayi QdVY Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import Qac QeN Qat.
Import SiteTracker Qjy.
Import QdVY Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qayi QdVb QdhY Qeon.
Open Scope N_scope.
Import QeqA QeqH.
Import QeqK QeqL QeqO QeqU QeqV Qme QaS Qcg.
  Lemma Ymn0 {F} (initial scan s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X idx:mapped initial ->reached QG.entry_call initial Ybf scan ->Yj9 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X ->Ya scan(strlit "idx")idx ->YmmZ X scan s t ->QeqO.steps_now s dir(w2n idx) ->QeqO.steps_now t dir(w2n idx).
Proof.
intros M Root(RS&_)Id Change Steps.
pose proof RS as(_&hp&parts0&records0&zones0&old0&fresh0&index0&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& ((origin&src&R0&Before&AI&_) &_)) &_).
specialize(Steps hp H).
destruct Change as[(key&slot&i&nv&ret&K&S&I&V&Sh& (Fit&Q) & (_&Qs) &R&E)|(ret&R&E)].
- pose proof(QeqL.Ymmd initial scan s(proj1 M)Root R)as At.
unfold Ya in Id,I;rewrite Id,I in At;injection At as ->.
exact(QeqU.Ymmw X origin s t hp src R0 packet dir key slot idx nv ret Before AI Steps(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)R)K S I V Sh Q Fit Qs E).
- destruct(YeNW initial scan s(proj1 M)Root R)as(_&key&slot&i&_&_&_&K&S&I&_).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)R)as Ms.
pose proof(Ymmz X origin s t src hp R0 packet dir key slot i ret _ Before AI Steps Ms K S I E)as Out.
pose proof Before as(_& (_&_&_&_&_&_&_&Hi)).
assert(G:YaJ(w2n hp)(globals s))by(exists hp;exact(conj H(conj(N.le_refl _)Hi))).
destruct(YGM(Yh guestFn_remove_storage_write)s t _ _(proj1 Ms)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)G E(YkUr(Some(panSem.Return ret))eq_refl))as(h&Hp&Grow&_).
intros u Hu;unfold Yn in Hu;rewrite Hp in Hu;injection Hu as<-.
exact(YmmQ t hp h dir _ _ Grow(N.le_refl _)Out).
Qed.
End QeqW.
Module QeqX.
Import QCj.
  Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaD QSi QF5 Qc4w Qas QB8 QeN QT QU Qb3 Qaa QH9 Qgo Qht QzC Qc4x Qya Qboq QQ QnJ Qc5T QJ Qab Qlq QN Qau Qat QG QBY Qaz QvS Qc5F Qyq Qtz Qr3 QuN Qc9q Qc5W Qt5 QuJ Qd3F.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Import Qd3G QdgT.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QeqK QeqW QeqO.
Lemma Ymn1 {F}(s t:state 64 F)dir top:Yj t=Yj s ->steps_now s dir top ->steps_now t dir top.
Proof.
intros E H;change(steps_now(Yj s)dir top)in H.
change(steps_now(Yj t)dir top);rewrite E;exact H.
Qed.
Theorem Ymn2(idx:word 64)(lower:N)(cut:word 64)(initial scan baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo hp outer sources(wlo:N)(watched:word 64->N->Prop):let Carry:=fun X u=>steps_now u dir(w2n idx) /\Yhf u hp sources X/\Yll u bs bo buf(Yc9 sources) /\(Yp5 scan u bs tx sources/\mark_step scan u bs tx) /\(YbF scan msg ->YlA u msg) /\YNc cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Carry X u) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in Ya scan(strlit "idx")idx ->mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial Ybf scan ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp outer sources ->88<=w2n(YE bs) ->w2n bo+88<=w2n arr -> (forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->forall s t v,reached Ybf scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->Inv s ->(forall a,Ya s(strlit "addr")a ->Ynr s tx a) ->Inv t) -> (forall q inner,List.In q YtO ->reached Ybf scan q inner ->lower<=clock inner ->Inv inner) /\ (forall last rv,evaluate(Ybf,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last).
Proof.
intros Carry owns Tables Inv LocalIdx M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index.
refine(Ymma lower cut initial scan baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo Carry _ _ M Base Root Start Order Selected _ Index).
- intros X u v E(Steps&R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(Ymn1 u v dir _ E Steps)|].
split;[exact(YTC u v hp sources X E R)|split;[exact(YWN u v bs bo buf _ E P)|split;[exact(conj(Yhby scan u v bs tx sources E St)(YEy scan u v bs tx Mark(YJg u v bs tx E)))|]]].
split;[intro Seed;exact(Yh4f u v msg E(Hdr Seed))|split;[exact(conj(Yjjq cut scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched E Payload) (conj Includes(fun p k a J C=>eq_trans(f_equal(fun z=>memory z a)E)(Past p k a J C))))|split;[intro I;exact(Yov u v bs E(Link I))|split]]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YKS u v bs tx buf arr E Q)|split;[exact(YqR u v bs _ E Rw)|split]].
+intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name Effect Change(Steps&R&P& (St&Mark) &Hdr& (Payload&Includes&Past) &Link& (Q&Rw&Wy&W24) &Tx);split;[exact(Ymn0 initial scan u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X idx M Root Tu LocalIdx Change Steps)|].
split;[exact(YgI3 u v hp sources X R D B W)|split].
+refine(YhTS u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row&Member&Width&Seg);exact(proj2(R row Member Width)b len Seg).
+assert(MarkV:mark_step scan v bs tx).
{ refine(YEy scan u v bs tx Mark _).
exact(YiRF u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))W). }
split;[exact(conj(Yhbx scan u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)MarkV)|].
split;[intro Seed;exact(Yh4i u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(conj(Effect scan sources watched Payload) (conj Includes(fun p k a J C=>eq_trans(W p k a(Includes p k J)C)(Past p k a J C))))|]].
split;[intro I;exact(Yhbl u v bs tx msg fence first owns X(proj1(proj1 Tu))(proj1(proj1 Tv))(proj2(proj2(proj2(proj2 Work))))W D B(Link I))|].
split;[|intros a Ca;rewrite(YhU4 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(Yf0I u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_&_&Prefix&_&_).
split;[exact(YhU3 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(YdV u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
*intros y G Ly Ky;unfold YD in G.
rewrite(W _ _ y Prefix ltac:(unfold YD;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold YD;lia)Ly Ky).
*intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _(bo+n2w off)%w Prefix ltac:(unfold YD;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts(_&RX)Work Ad Sl.
destruct Start as(((X0&T0&_) &_) &_).
destruct Ii as(_&_&Snapshot).
destruct Ix as(((Xi&Ti&Wi&_&RowsI&_) &_) &_).
apply(YhTn initial scan inner x en bs tx msg fence first owns hp outer sources X slot(proj1 M)Root Inner Item At Sl(proj1(proj1 T0))Dir Snapshot).
+intros row In Width Local;exact(proj1(RowsI row In Width)).
+intros row In Width b len a Part W;exists b,len;exact(conj(proj2(proj1 RX row In Width)b len Part)W).
Qed.
End QeqX.
Module QeqY.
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
Import QN QT Qbe Qf0 Qab QaQ.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qcg QAf.
Import List.
Import Base.
Import Qay QbM QaP.
Import IRPreSettled Q83 QdVU.
Import Qm0 Qcz Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QqU QtM Qab QlC.
Import lemmas.
Import Q0l QaL Qa9 Qat QdVY Qcz Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import QeN Qat.
Import QqU SiteTracker Qjy.
Import QdVY Qcz Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qeon QaL QeqC Qeq9 Qpa.
Open Scope N_scope.
Import QeqG Qau QtM QIe QlC.
Open Scope N_scope.
  Import QeqH Qayl QsF.
Theorem Ymn3 {F}(X:word 64->N->Prop)(s0 s t:state 64 F)hp rows R out acc top ks ns ord half:Yd6 X s0 s hp rows R out ->accounts_at s hp acc(YtK rows R X)(YAc rows)ks ns ord half ->memaddrs t=memaddrs s ->Ycf(YeNX rows R(fun _ _=>False)acc ks ns ord half)s t ->YsV s hp acc top ->YsV t hp acc top.
Proof.
intros Inv Acc Dom Keep Steps.
pose proof Inv as(((Rows&_) &_) & (Below&Data&_&Formed&_&_&_&Hi)).
pose proof(w2n_lt hp)as Hh.
assert(Reg:Ycf(Yisr rows R)s t).
{ intros p n a[(Hr&_)|(rec&r&Hr& [Pair|Seg])]C;apply(Keep p n a);try exact C.
- left;left;exact Hr.
- left;right;right;exists rec,r;split;[exact Hr|right;exact Pair].
- left;right;right;exists rec,r;split;[exact Hr|left;exact Seg]. }
set(cap:=2*half).
assert(Header:exists nx,Yan s acc 40 ns/\Yan s acc 64 nx/\w2n nx<=cap/\w2n acc+88<=dimword 64/\w2n ns+(cap+1)*32<=dimword 64/\Yhr s acc(n2w 20*n2w 8)%w(YAc rows)).
{ destruct Acc as[(Lay&Head&_&Half&_)|(pos&nx&_&Ready& (_&Nx) &_&Values0&_&_&_&_&Values)].
- destruct(YmmT s acc ks ns ord _ 20 24 _ _ _ Lay Head)as(Ns&N64&_&F1&F2).
exists(n2w 1);split;[exact Ns|split;[exact N64|split;[unfold cap;change(w2n(n2w 1:word 64))with 1;lia|split;[exact F1|split;[exact F2|]]]]].
assert(One1:w2n(n2w 1:word 64)=1)by reflexivity.
exists ns,(n2w 1);split;[exact Ns|split;[exact N64|intros i v Bi;lia]].
- pose proof(proj1 Ready)as(Lay&Head).
destruct(YmmT s acc ks ns ord _ 20 24 _ _ _ Lay Head)as(Ns&N64&_&F1&F2).
exists nx;exact(conj Ns(conj N64(conj Nx(conj F1(conj F2 Values))))). }
destruct Header as(nx&Ns&Nx&Le&F1&F2&Values).
refine(YmmR s t acc ns nx cap _ _ _ Ns Nx Le F1 F2 Dom _ _ _(YmmK _ _ _ _ _ Values Steps)).
{ intros a Ca;apply(Keep acc 88 a);[right;left;split;reflexivity|exact Ca]. }
{ intros a Ca;apply(Keep ns((cap+1)*32)a);[right;right;right;left;split;reflexivity|exact Ca]. }
intros rec((r&Hr) &Deep)tab At.
destruct(Rows rec r Hr)as(Gr&_& (B32&Row&_&Owned) &_&R88&R24).
assert(Kr:forall b n a,YV r b n ->YD b n a ->memory t a=memory s a).
{ intros b n a Seg Ca;exact(Reg b n a(or_intror(ex_intro _ rec(ex_intro _ r(conj Hr(or_intror Seg)))))Ca). }
assert(Same:memory t rec=memory s rec).
{ apply(Reg rec 24);[right;exists rec,r;split;[exact Hr|left;split;reflexivity]|unfold YD;lia]. }
rewrite Same,Gr in At;injection At as<-;specialize(Deep _ Gr).
destruct Row as((_&_&_& (_&_&_&_&_&pos&rn&live&slots&Lay&Head&_&_& (_&Rn) &_)) &_).
destruct(YmmT s _ _ _ _ _ _ _ _ _ _ Lay Head)as(Ns' &Nx' &_&F1' &F2').
unfold YXX in*.
refine(YmmR s t _ _ rn _ _ _ _ Ns' Nx' Rn F1' F2' Dom _ _ _(YmmK _ _ _ _ _ Owned Deep)).
{ intros a Ca;exact(Kr _ _ a(or_introl(conj eq_refl eq_refl))Ca). }
{ intros a Ca;exact(Kr _ _ a(or_intror(or_intror(or_introl(conj eq_refl eq_refl))))Ca). }
intros l(Rl&St).
destruct(Below l 24 Rl)as(_&_&L3).
refine(YmmS s t l hp top ltac:(lia)_ _ St).
{ intros a Ca;refine(Reg l 24 a(or_introl(conj Rl _))Ca);lia. }
intros data n cp a V Lc High Ca.
destruct(Formed l Rl)as(d' &u' &sl&Form).
pose proof(Data l d' u' sl Rl Form)as Rd.
destruct(Below d'(sl*40)Rd)as(_&_&D3).
destruct Form as((V1&_&V3) &_).
destruct V as(W1&_&W3).
rewrite V1 in W1;injection W1 as<-.
rewrite V3 in W3;injection W3 as W3.
rewrite !N.mod_small in W3 by(change(dimword 64)with 18446744073709551616 in*;lia).
subst cp;refine(Reg d'(sl*40)a(or_introl(conj Rd _))Ca);lia.
Qed.
End QeqY.
Module QeqZ.
Import QcnE QcnH Qb9 QbpD Qbp5 Qb7s Qboi Qbog Qya Qbos Qboq Qbou.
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
Import Qan QTp Qbow.
Open Scope N_scope.
Import alignment.
Import Qe2 Qkv Qat Qfi Qau QfS Qae QaD QaT Qa9 QU QY QQ QT QJ QaQ Qb5 QiN QdO Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QT QU QiN QQ Qac Qab QJ Qau Qae Qad.
Open Scope N_scope.
Import Qa9 Qayi Qag QlC QMF QzS QG.
Local Abbreviation YhH:=(YhT true).
Import Qb3 QaD QMF ProtectedGlobal Qac QTp QfO QzC Qht Qb6u.
Import panLang.
Import QasV QarI Q6S QG Qan Qah Qc1 Qai QbOW Qev QboY Qb6v QlC QzC.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboZ Qb7m Qlq QEZ QAW QlC Qcr QayR Qfi QasV QasG QasU Qayl QqU QtM QsF Qb7s QvS Qbp2 Qaya.
Import Qb8i QOH Qag.
Local Example storage_keeps_account_index_binding:forallb(Qag.entry_ok(Yag false)Yht)(functions guestAst)=true/\keeps_key(Yag false)Yht index_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qb5B QB5 QCP QFn QB8 QbpC QcnI QeqY QeqO QeqH Qayl.
Theorem Ymn4(top:N)input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret ix ws item X origin registry R ks ns ord half parts records zones hp r readout(wanted:word 64->Prop):let kept:=Y6G en hp dir registry R ks ns ord half parts records zones in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun u=>registered_scan_tables u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->Ya en(strlit "addr")addr ->Ya en(strlit "key")slot ->Tables en ->YbA en msg -> (forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) -> (forall a,wanted a ->exists b n,owns b n/\YD b n a) ->Ynr en tx addr -> (forall u hp,reached index_body en Ycy u ->Tables u ->Yn u hp ->exists nib X,FLOOKUP(globals u)YaF=Some(ValWord nib) /\ (forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp/\w2n YG<=w2n b/\w2n nib+64<=w2n b) /\ YFT u X/\Yj7 u bs tx msg owns X/\ YwK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo ix)) ->YaB u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a)) -> (forall u hp,reached index_body en(YhT true)u ->Tables u ->Yn u hp ->exists X,(forall b n,X b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) /\ (forall b n,X b n ->YU b n buf 64) /\Yz7 u hp buf X/\Yj7 u bs tx msg owns X/\ YwK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ (forall ix,FLOOKUP(globals u)(Yag false)=Some(ValWord(Yo ix)) ->YaB u hp ix ->forall b n,YV ix b n ->X b n) /\ (forall a,wanted a ->exists b n,X b n/\YD b n a)) ->Yd6 X origin en hp registry R packet ->YlM registry R records zones ->YcW en hp dir parts records zones ->sourceBase<=w2n dir ->accounts_at en hp dir(YtK registry R X)(YAc registry)ks ns ord half ->Ypu en hp bo readout bs r ->w2n bs+80<=w2n(Yo r) ->w2n bo+72<=w2n hp ->w2n readout+48<=w2n hp ->Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n YG<=w2n bs -> (forall b n,YFN bs r b n ->YU b n buf 64) -> (forall before mid q,reached index_body en Ycy before ->Ypu before mid bo readout bs q ->Yo q=Yo r ->YFT before(YFN bs q)) -> (forall b len,kept b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) ->(forall b len,kept b len ->YU b len buf 64) ->88<=w2n buf ->w2n bs<=w2n buf ->w2n buf+64<=w2n hp ->aligned 3 buf ->sourceBase<=w2n hp ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB en hp ix ->Yau(YuR kept buf)ix ->w2n bs<=w2n(Yo ix) ->Yau kept r ->Yau(YV ix)r ->sourceBase<=w2n ws ->YbY en hp ws item ->Yau(YeMS kept buf ix)item -> (forall b n,YSz ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->Yau(YSz ws item)r -> (forall b n,YSz ws item b n ->YU b n buf 64) -> (forall before cache h,reached index_body en Ycy before ->Yn before h ->w2n h<=w2n Yy ->lower<=clock(snd(evaluate(Ycy,before))) ->YbY before h ws item ->reached Ycy before Ywa cache ->exists h',Yn cache h' /\YbY cache h' ws item) ->Yc3 en bs tx buf arr msg owns X ->forall peers:word 64->N->Prop, (forall b len,Y8Z en bs tx msg b len ->peers b len) -> (forall b len,peers b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) -> (forall b len,peers b len ->YU b len buf 64) ->Yau(YuR peers buf)ix ->Yau peers r ->Yau(YeMS peers buf ix)item ->Yru en bs ->YaB en hp r ->Yry en hp parts records zones ix ->(forall b len,YV ix b len ->X b len) ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->steps_now en dir top ->steps_now t dir top/\ (Yc3 t bs tx buf arr msg owns(Ygb en t X) /\ Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV(Ygb en t X)t dir packet) /\named_storage_index_covered t(Ygb en t X) /\ Yru t bs/\YWv t bs) /\YbA t msg/\(Ymf en t tx wanted/\YPh en t tx/\Ycf peers en t/\Yll t bs bo buf peers/\Yh0y en t buf/\Yh0z t bs).
Proof.
intros kept owns Tables D start Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Group Private Dir Db AT Row Before Bo Out H Pal Hi Floor Apart CacheRows Sizes Diff BufLow BufBs BufEnd BufAl HpLow Id Width Ready IxSep IxBs Peer Both WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Work peers Includes Bounds Buffer IxPeer RowPeer CachePeer Sep0 ReadyRow CI CoverIx Run Cut Steps.
split;[|exact(Yiyn input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret ix ws item X origin registry R ks ns ord half parts records zones hp r readout wanted D Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Group Private Dir Db AT Row Before Bo Out H Pal Hi Floor Apart CacheRows Sizes Diff BufLow BufBs BufEnd BufAl HpLow Id Width Ready IxSep IxBs Peer Both WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Work peers Includes Bounds Buffer IxPeer RowPeer CachePeer Sep0 ReadyRow CI CoverIx Run Cut)].
destruct(Yiym input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret wanted D Sys At U Pair Low BsHi BufHi Al KB A K Init Sep Away Owned Source Cache Fresh Run Cut)as((Ts&Stable) &Obs).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Men.
destruct(Yiyg input ctxt s0 k sys en t lower bs bo readout hp r addr buf ret hp kept ix ws item D Sys At U Pair Row H Pal Hi Floor A KB Apart Sizes Diff BufLow BufBs BufEnd BufAl HpLow(N.le_refl _)Id Width Ready IxSep IxBs Peer Both WsLow WC CacheSep CacheBounds CacheApart CacheBuf Entries Run Cut)as((top2&next&Ptr2&Al2&Grow2&Name2&Width2&Ready2&Apart2&Addr2&Origin2) &Keep2).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
intros h Ph;assert(h=top2)by(unfold Yn in Ph,Ptr2;rewrite Ptr2 in Ph;now injection Ph);subst h.
refine(YmmQ t hp top2 dir top top(proj1 Grow2)(N.le_refl _)_).
exact(Ymn3 X origin en t hp registry R packet dir top ks ns ord half Group AT Dom(fun b n a I=>Keep2 b n a(or_introl I))(Steps hp H)).
Qed.
End QeqZ.
Module Qeqa.
Import QcnI Qcn9 Qb9 QbpG QboW Qboi Qbog Qya Qbos Qboq Qbou Qbov.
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
Import QZ Qan Qbow.
Open Scope N_scope.
Import alignment.
Import Qe2 Qkv QcF Qat QbO Qfi Qau QfS Qae QaD QaT Qa9 QU QY QT QJ QZ QaQ Qb5 QiN QdO Qbm QbE Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QaD QZ QT QU Qaa QiN QbO Qab QJ Qau Qae.
Open Scope N_scope.
Import Qbm QbE Qa9 Qayi QlC QzS QG.
Local Abbreviation YhH:=(YhT true).
Import Qb3 QaD ProtectedGlobal Qaa QzC Qht Qb6u.
Import panLang.
Import QG Qan Qai QbOW Qev QboY Qb6v QlC QzC.
Local Abbreviation index_body:= (Yh guestFn_idx_start_storage).
Import QboZ Qlq QEZ QAW QlC Qfi QasG QasU Qayl Qaya Qboa QvS Qbob Qb7o Qbox Qboy QbNY Qbp3 Qb7s QbpD QCP QbpE QB5 QOH Qbv QB8 QbpC QeqZ QeqO.
Theorem Ymn5(top:N)input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower ret(wanted:word 64->Prop)X(extra scope:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys index_body en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in Yd2 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X en dir packet) ->Yc3 en bs tx buf arr msg owns X ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->YbA en msg ->(forall a,wanted a ->w2n a+8<=w2n buf \/w2n buf+64<=w2n a) -> (forall a,wanted a ->exists b n,owns b n/\YD b n a) -> (forall h,Yn en h ->w2n bo+72<=w2n h) -> (forall hp st,Yn en hp ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo st)) ->YaB en hp st ->w2n bs<=w2n(Yo st)) ->Yru en bs -> (forall h st,Yn en h ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo st)) ->YaB en h st ->forall b len,YV st b len ->X b len) -> (forall addr,Ya en(strlit "addr")addr ->Ynr en tx addr) -> (forall hp r ix,Yn en hp ->Ypu en hp bo bo bs r ->FLOOKUP(globals en)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB en hp ix -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,extra b len ->YU b len buf 64) /\Yau extra r/\Yau extra ix) -> (forall b len,extra b len ->scan_extra en bs tx arr scope b len) ->YP5 start en bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X scope ->evaluate(index_body,en)=(Some(panSem.Return ret),t) ->lower<=clock t ->steps_now en dir top ->steps_now t dir top/\ (Yc3 t bs tx buf arr msg owns(Ygb en t X) /\ Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV(Ygb en t X)t dir packet) /\named_storage_index_covered t(Ygb en t X) /\Yru t bs/\YWv t bs) /\YbA t msg/\(Ymf en t tx wanted/\YPh en t tx/\Ycf extra en t/\Yll t bs bo buf extra/\Yh0y en t buf/\Yh0z t bs/\Ycf(Y8Z en bs tx msg)en t).
Proof.
intros D start Sys At U Pair owns Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Sep Away Owned Room HeaderFloor Separation Covers ArgKey Geometry ScopeX Sites Run Cut Steps.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
destruct(YVS en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X Reg Work Order Floor BsLow Before Fit)as(origin&registry&R&ks&ns&ord&half&parts&records&zones&hp&r&ix&Name&Size& (Live&CProt) &H&Group&Priv&Dir&Db&AT&Bind&Ready&W&Str&Bound&Buffer&Apart&Ret&RowLow&PrivateBounds).
destruct(Sites hp r ix H Ret Name Size Live)as(addr&slot&ws&item&A&S&Suffix&Alloc&CacheSites&WsLow&WC& (HeadEnd&CacheSeg) &Peer&InitialCache&PI).
pose proof(ArgKey addr A)as Key.
pose proof(HeaderFloor hp ix H Name Live)as IxLow.
assert(ReadRowAddr:Yo r=load_table(memory en)bs 72)by(change(Yo r=theWord(Yl en bs 72));now rewrite(proj2 Bind)).
pose proof(YCx r ix(proj2 Separation hp ix r H Name Live Ready ReadRowAddr))as RowsApart.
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
pose proof WC as(_&_&_&WsBefore&Base&Wide&Stride&Contents).
assert(Bounds:forall b n,YV item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp)by(exact(Yh1 _ _ _ _ _ _ Contents Base Stride)).
pose proof(Bounds(Yo item)88(or_introl(conj eq_refl eq_refl)))as HB.
assert(CacheBounds:forall b n,YSz ws item b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp).
{ intros b len[(-> & ->)|C];[unfold sourceBase in WsLow;lia|exact(Bounds b len C)]. }
pose proof(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg)as Ts.
pose proof(Yh0D en bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp r Ts BsLow Order BsBuf BufTx H Ret)as Geo.
assert(PB:forall b len,Y8Z en bs tx msg b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b)by(intros b len C;exact(proj1(Geo b len C))).
assert(PA:forall b len,Y8Z en bs tx msg b len ->YU b len buf 64)by(intros b len C;exact(proj1(proj2(Geo b len C)))).
assert(PR:Yau(Y8Z en bs tx msg)r)by(intros b len p width C Seg;exact(proj2(proj2(Geo b len C))p width Seg)).
pose proof(Yh0W en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns hp r Ts Ret)as Above.
assert(CacheRead:Yau(YSz ws item)r).
{ intros b len p size Cell Piece;specialize(Above p size Piece);destruct Cell as[(-> & ->)|C];unfold YU;[lia|destruct CacheSeg as[L|[R0 _]];[specialize(L b len C);lia|exact(R0 b len p size C Piece)]]. }
assert(CacheBuf:forall b n,YSz ws item b n ->YU b n buf 64).
{ intros b len[(-> & ->)|C];unfold YU;[lia|destruct CacheSeg as[L|[_[B0 _]]];[specialize(L b len C);lia|pose proof(B0 buf 64 b len(conj eq_refl eq_refl)C);unfold YU in*;lia]]. }
pose proof(proj1 Ts)as(ht&os&fs&ws0&Ptr&Pal&Lim&BL&TL&MF&Fst&Limit&_).
assert(ht=hp)by(unfold Yn in Ptr,H;rewrite H in Ptr;now injection Ptr);subst ht.
specialize(Room hp H).
destruct(Geometry hp r ix H Ret Name Size Live)as(EB&EA&ER&EI).
set(combined:=fun b len=>Y8Z en bs tx msg b len \/extra b len).
assert(CB:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b)by(intros b len[C|C];[exact(PB b len C)|exact(EB b len C)]).
assert(CA:forall b len,combined b len ->YU b len buf 64)by(intros b len[C|C];[exact(PA b len C)|exact(EA b len C)]).
assert(CR:Yau combined r)by(intros b len p w[C|C]Sg;[exact(PR b len p w C Sg)|exact(ER b len p w C Sg)]).
assert(CI:Yau(YuR combined buf)ix).
{ intros b len p w[[C|C]|Buf]Sg;[exact(PI b len p w(or_introl C)Sg)|exact(EI b len p w C Sg)|exact(PI b len p w(or_intror Buf)Sg)]. }
enough(Post:steps_now t dir top/\(Yc3 t bs tx buf arr msg owns(Ygb en t X) /\ Yd2 t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV(Ygb en t X)t dir packet) /\named_storage_index_covered t(Ygb en t X) /\Yru t bs/\YWv t bs) /\YbA t msg/\Ymf en t tx wanted/\YPh en t tx/\Ycf combined en t/\Yll t bs bo buf combined/\Yh0y en t buf/\Yh0z t bs).
{ destruct Post as(NowFinal&Wfinal&SepFinal&ObsFinal&OuterFinal&KeepFinal&FactsFinal&MovedFinal&ApartFinal);split;[exact NowFinal|];exact(conj Wfinal(conj SepFinal(conj ObsFinal(conj OuterFinal(conj(fun b len a E C=>KeepFinal b len a(or_intror E)C) (conj(Yh0x t bs bo buf combined extra FactsFinal(fun _ _ E=>or_intror E))(conj MovedFinal(conj ApartFinal(fun b len a E C=>KeepFinal b len a(or_introl E)C))))))))). }
assert(Select:Ygzy en hp bs buf dir packet X r ix item).
{ destruct CacheSeg as[L|(_&_&_&_&Choose)];[|exact(Choose ix Name Live)].
exists origin,registry,R,ks,ns,ord,half,parts,records,zones.
refine(conj Group(conj Priv(conj Dir(conj Db(conj AT(conj CProt(conj Apart(conj _ PrivateBounds)))))))).
intros b len p w C Seg;pose proof(PrivateBounds b len C);specialize(L p w Seg);unfold YU;lia. }
clear Group Priv Dir Db AT CProt Apart PrivateBounds Bound Buffer origin registry R ks ns ord half parts records zones.
destruct Select as(origin&registry&R&ks&ns&ord&half&parts&records&zones&Group&Priv&Dir&Db&AT&CProt&Apart&CacheFrame&PrivateBounds).
refine(Ymn4 top input ctxt s0 k sys en t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr slot lower ret ix ws item X origin registry R ks ns ord half parts records zones hp r bo wanted D Sys At U Pair Low BsBuf BufTx Al KB A S Ts Sep Away Owned Key Suffix Alloc Group Priv Dir Db AT Ret RowLow Room ltac:(lia)H Pal Lim Front SepBuf CacheSites _ _ ltac:(lia)ltac:(lia)ltac:(lia)Al ltac:(lia)Name Size Live _ IxLow Apart RowsApart WsLow WC _ CacheBounds CacheRead CacheBuf _ Work combined(fun _ _ C=>or_introl C)CB CA CI CR _ Separation Ready(conj Live CProt)(Covers hp ix H Name Live)Run Cut Steps).
- intros b len C;destruct(PrivateBounds b len C)as(L&K&E&Before0&_);auto.
- intros b len C;exact(proj2(proj2(proj2(proj2(PrivateBounds b len C))))).
- intros b len p width[C|(-> & ->)]SegI;pose proof(Covers hp ix H Name Live p width SegI)as Own.
+exact(YWw X origin en hp dir registry R ks ns ord half parts records zones packet p width Group AT Dir Own(CProt p width SegI)b len C).
+exact(PI buf 64 p width(or_intror(conj eq_refl eq_refl))SegI).
- intros b len p width[[C|(-> & ->)]|I]Which.
+exact(CacheFrame b len p width C Which).
+destruct CacheSeg as[L|(_&Ap&_)];[specialize(L p width Which);unfold YU;lia|exact(Ap buf 64 p width(conj eq_refl eq_refl)Which)].
+exact(Peer b len p width I Which).
- intros before cache h Path Ptr0 Limit0 Time Ready0 Cache.
exact(Yiya input ctxt s0 k sys before cache h lower ws item D Sys(reached_trans _ _ _ _ _ _ At Path)U Pair InitialCache Ptr0 Limit0 Ready0 Time Cache).
- intros b len p width[[C|(-> & ->)]|I]Which.
+pose proof(CB b len C)as(_&_&_&BL0);destruct CacheSeg as[L|(_&_&Peers&More&_)];[specialize(L p width Which);unfold YU;lia|destruct C as[C|C];[exact(Peers b len p width C Which)|exact(More b len BL0(ScopeX b len C)p width Which)]].
+destruct CacheSeg as[L|(_&Ap&_)];[specialize(L p width Which);unfold YU;lia|exact(Ap buf 64 p width(conj eq_refl eq_refl)Which)].
+exact(Peer b len p width I Which).
Qed.
End Qeqa.
Module Qeqb.
Import QCj.
  Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaD QSi QF5 Qbm Qb5 Qev Qas QB8 QeN QZ QT Qag Qb7s QU Qaw Qb3 Qan Qaa QH9 Qah Qgo Qht QzC QbpE QbpG Qya Qboq QQ QnJ Qbi Qai QbO Qaf QJ Qab QcF QhN Qlq QqA QasG QY QaJ QN Qau Qat QG QBY Qaz QvS QlC Qyq QbpF QayT Qtz Qr3 QuN Qc5W Qt5 QuJ Qae QcC QSO.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Import Qd3G QdgT.
  Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.
    Import QcnK QcnO QZ Qb9 QCj.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaD QSi QF5 Qbm Qb5 Qev Qas QB8 QeN QZ QT Qag Qb7s QU Qaw Qb3 Qan Qaa QH9 Qah Qgo Qht QzC QbpE QbpG Qya Qboq QQ QnJ Qbi Qai QbO Qaf QJ Qab QcF QhN Qlq QqA QasG QY QaJ QN Qau Qat QG QBY Qaz QvS QlC Qyq QbpF QayT Qtz Qr3 QuN Qc5W Qt5 QuJ Qae QcC QSO.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
  Import QeqX QeqO Qeqa.
Theorem Ymn6(idx:word 64)(cut:word 64)input ctxt s0 k sys scan baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys Ybf scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\(Yp5 scan u bs tx sources/\mark_step scan u bs tx) /\(YbF scan msg ->YlA u msg) /\YNc cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in let DeepInv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\steps_now u dir(w2n idx) /\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\(Yp5 scan u bs tx sources/\mark_step scan u bs tx) /\(YbF scan msg ->YlA u msg) /\YNc cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymf baseline u tx wanted/\YjN scan u tx in FLOOKUP(globals scan)Ybm=Some(ValWord buf) ->Ya scan(strlit "idx")idx ->DeepInv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp0 outer sources ->88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) -> (forall s X,reached Ybf scan(Yh guestFn_idx_start_storage)s ->lower<=clock(snd(evaluate(Yh guestFn_idx_start_storage,s))) ->Inv s ->Tables X s ->Yc3 s bs tx buf arr msg owns X ->YNc cut scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->FLOOKUP(globals s)Ybm=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->Ynr s tx addr) ->YP5 start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuN s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Tables(Ygb s t X)t ->Yc3 t bs tx buf arr msg owns(Ygb s t X) ->Yhf t hp0 sources(Ygb s t X) ->YNc cut scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygb s t X)sources watched) -> (forall q inner,List.In q YtO ->reached Ybf scan q inner ->lower<=clock inner ->DeepInv inner) /\ (forall last rv,evaluate(Ybf,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->DeepInv last).
Proof.
intros D start Sys At U Pair owns Tables Inv DeepInv Key LocalIdx Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(Ymn2 idx lower cut start scan baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo hp0 outer sources wlo watched LocalIdx M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _).
intros vs p ls rt Look s t v Here E Time Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
pose proof Live as(((X&Ts&Work&Steps&Rows&G& (St&Mark) &Hdr&Cache&Link& ((Prot&Rws&Wy&W24) &TxS)) &Stable) &Obs&Snap).
assert(KB:FLOOKUP(globals s)Ybm=Some(ValWord buf))by(rewrite(proj2(Yaf _ _(proj1 builder_key_checks)Ybf scan _ _(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Sys At))ltac:(vm_compute;reflexivity)Here));exact Key).
assert(Lite:Inv s).
{ split;[split;[exists X;split;[exact Ts|split;[exact Work|]]|exact Stable]|exact(conj Obs Snap)].
exact(conj Rows(conj G(conj(conj St Mark)(conj Hdr(conj Cache(conj Link(conj(conj Prot(conj Rws(conj Wy W24)))TxS))))))). }
pose proof(Sites s X Here(eq_ind_r(fun q=>lower<=clock(snd q)) (Time:lower<=clock(snd(Some(panSem.Return v),t)))E)Lite Ts Work Cache KB KeyAt)as(S&NextData).
destruct Ts as(Reg&Cov&Sep&Header).
assert(Room:forall h,Yn s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_&h0&parts&records&zones&old&fresh&ix&P&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&_).
unfold Yn in Ptr,P;rewrite P in Ptr;injection Ptr as<-;lia. }
pose proof(proj1(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold YbE;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold YbE;cbn[builder_base YqB];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(Yh16 s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)as(hu&os0&r72&fs&Hu&B0&B72&Tr&Rd&TxHu&Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=YE bs/\len=Yds(YE bs)arr).
set(extra:=fun b len=>(Yc9 sources b len \/YQ5 bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(YaU s bs)(block_rows++[YaL])(os0++[r72]))by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->Ybl s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->YaB s hu r).
{ pose proof(proj2(YdV _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq&parts0&records0&zones0&old0&fresh0&ix0&Hq&_&Bp&_&Gp&StrongP&_).
assert(Ehq:hq=hu)by(unfold Yn in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(Yif s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,Yn s hp ->Ypu s hp bo bo bs r ->FLOOKUP(globals s)(Yag true)=Some(ValWord(Yo ix)) ->Yaw ix=60 ->YaB s hp ix -> (forall b len,extra b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp/\w2n bs<=w2n b) /\ (forall b len,extra b len ->YU b len buf 64) /\Yau extra r/\Yau extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1&A1&R1&I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2&A2&R2&I2).
assert(Ehp:hp=hu)by(unfold Yn in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(Yba s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_& (_&S1) &_);destruct B72 as((_&S2) &_);change(Yl s bs 72=Word(Yo r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len[[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold Yds;lia]|split;[intros b len[[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold Yds;lia]|split]].
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1&_).
pose proof(ready_segments_above s hu ix Ready c w Sg)as Up;left;unfold Yds;lia. }
destruct(Ymn5(w2n idx)input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra(YuN s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt Both(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[left;left;exact C0|right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|right;left;exact C0]))S E ltac:(lia)Steps)as(NextSteps& (Wt&Post) &StableT&Observed&Outer&Kept&NewGeometry&Moved&Row72&MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
pose proof(YgI4 s t hp0 sources X(Ygb s t X)Rows Dom Byte(fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(Yh0x t bs bo buf extra(Yc9 sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(Yh14 s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(YE bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold YD,Yds;lia. }
assert(WyT:forall y:word 64,YD(YE bs)(w2n bo-w2n(YE bs))y ->wlo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold YD in Gy;rewrite(GCell y ltac:(lia)ltac:(lia));exact(Wy y ltac:(unfold YD;lia)Ly Ky). }
assert(W24T:forall off,16<=off/\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia)ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,YD tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow&MovedIx).
assert(KeepStart:Ycf(YQ5 bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(YVS t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ygb s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)as(origin&registry&Rr&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&NameT&SizeT& (LiveT&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_&_).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_&_&ApRow&_).
assert(Bt:List.Forall2(YaU t bs)block_rows os0).
{ apply(Y6r s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia)Yh12);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->Ybl t hpt r).
{ intros r I;apply(Yh13 s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:Ye3 t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1&o2&B1' &B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(YtW t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(YaQ t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(Yba t hp' hpt r' row(YaQ t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(YaQ t hpt row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yl t bs 72=Word(Yo r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(MarkT:mark_step scan t bs tx).
{ refine(YEy scan s t bs tx Mark _).
exact(Yiyp input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(YuN s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room KeyAt S E ltac:(lia)). }
assert(StT:Yp5 scan t bs tx sources).
{ refine(Yhbw scan s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:YbF scan msg ->YlA t msg).
{ intro Seed.
refine(Yh20 s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0&oss&fss&wss&PtrR&_&_&_&_&_&MFR&FHR&_).
apply(Yh4h s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
assert(LinkT:YcB bentry bs ->YcB t bs).
{ intro InitialIndex.
pose proof(Yiyt input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(YuN s sources)D Sys(reached_trans _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt S E ltac:(lia)(proj1(proj1 Post))(Link InitialIndex))as FinishIndex. exact FinishIndex. }
exact(conj(conj(ex_intro _(Ygb s t X)(conj Post(conj Wt(conj NextSteps(conj NextRows(conj NextPeers(conj(conj StT MarkT)(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT)))))))))))StableT)(conj(YtY baseline s t tx wanted Obs Observed)(YIT scan s t _ _ tx Snap E Outer))).
Qed.
End Qeqb.
Module Qeqc.
Import Qat QCj.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaD QF5 Qbph Qev Qas QB8 QeN QT Qag Qb3 Qan QH9 Qah Qgo Qht QzC Qya QQ Qba QnJ Qai Qaf QJ QY QN Qau QG QBY Qo3 Qaz QvS Qayc Qtz Qr3 QuN QdZ Qd3D Qd3G.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque Yi guestAst evaluate.
Import Qd3G Qd3D QbR QZ Qb9 Qat QCj.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaD QF5 Qbph Qev Qas QB8 QeN QT Qag Qb3 Qan QH9 Qah Qgo Qht QzC Qya QQ Qba QnJ Qai Qaf QJ QY QN Qau QG QBY Qo3 Qaz QvS Qayc Qtz Qr3 QuN QdZ Qd3D Qd3G.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Import Qd3G QdgT QdgU Qepp QU Qepq Qeqb QeqO.
Theorem Ymn7(idx:word 64)(cut:word 64)input ctxt s0 k sys scan(tab:word 64)(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys Ybf scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let wanted:=Ymli start tab in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\steps_now u dir(w2n idx) /\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\(Yp5 scan u bs tx sources/\mark_step scan u bs tx) /\(YbF scan msg ->YlA u msg) /\YNc cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymf scan u tx wanted/\YjN scan u tx in FLOOKUP(globals scan)Ybm=Some(ValWord buf) ->Ya scan(strlit "idx")idx ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YG<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp0 outer sources ->88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->Yaj bs tx ->w2n(YE bs)+64<=w2n arr+128 ->YbF scan msg -> (forall w,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord w) ->Ya1 start w) -> (forall ws,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->memory scan(ws+n2w 32)%w=Word tab/\wanted(ws+n2w 32)%w) -> (forall q inner,List.In q YtO ->reached Ybf scan q inner ->lower<=clock inner ->Inv inner) /\ (forall last rv,evaluate(Ybf,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->Inv last).
Proof.
intros D start Sys At U Pair wanted owns Tables Inv Key Idx Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Nib SP PL Above Below Room Size Ord KeyBound Warm Space Ptr.
refine(Ymn6 idx cut input ctxt s0 k sys scan scan bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo lower hp0 outer sources wlo watched D Sys At U Pair Key Idx Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey _).
intros u X Hit Time Live Ts Work((L&ws&item&W&Data& (Band&FromMid) &High&Watch) &Inc&Past)KB ScanIx.
destruct Live as(((Y&_&_&_&Peers&_&Hdr&_&_& ((Prot&_) &_)) &_) & (_&Obs) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as ToMid.
pose proof(reached_trans _ _ _ _ _ _ At Hit)as Site.
destruct(YeN1 start scan u(proj1 M)ToMid Hit)as(call0&addr&slot&_&_&_&Addr&_).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)Ybf scan _ _(YN _ _(proj1 M)_ _ ToMid)ltac:(vm_compute;reflexivity)Hit));exact W. }
split.
- refine(Yh22 start scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources(proj1 M)ToMid Hit ltac:(lia)Ts Prot _).
refine(Ymlh cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item wanted D Sys Site(Space ws W)Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band Ord KeyBound High _).
destruct(Ptr ws W)as(Slot&Keep).
destruct Data as(_&_& (_&Cell) &_).
unfold Yl in Cell;rewrite(Obs _ Keep),Slot in Cell;injection Cell as<-.
exact(fun _ J=>J).
- intros t v RunIdx Post _ _.
destruct(Yjjo cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item v t watched D Sys Site(Space ws W)Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band RunIdx High Post scan W FromMid Watch)as(Kept&New).
split;[exact New|split].
+intros p k0 J;left;exact(Inc p k0 J).
+intros p k0 a J C0;exact(eq_trans(Kept p k0 a J C0)(Past p k0 a J C0)).
Qed.
End Qeqc.
Module Qeqd.
Import QUF QCj.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaD QqW QSi QF5 Qev Qas QB8 QeN QT Qb3 Qan QH9 Qgo Qht QzC Qya Qba QnJ Qai QJ Qab QGa QBY QG3 QaR QN Qau QG Qaz QvS Qtz Qr3 QuN QdZ QQS QGf Qat QaT QU Qd37 Qd3G.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque Yi guestAst evaluate.
Import QbR QqW Qb9 QUF QCj.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaD QqW QSi QF5 Qev Qas QB8 QeN QT Qb3 Qan QH9 Qgo Qht QzC Qya Qba QnJ Qai QJ Qab QGa QBY QG3 QaR QN Qau QG Qaz QvS Qtz Qr3 QuN QdZ QQS QGf Qat QaT QU Qd37 Qd3G.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
  Import Qd3G QdgV QdgT QdgU Qepq QU Qeqc QeqO QeqI.
Theorem Ymn8(idx:word 64)input ctxt s0 k sys scan ws(tab:word 64) (bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yaq)sys ->reached(Yaq)sys Ybf scan ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let cut:=Ydx arr in let wanted:=Ymli start tab in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Tables:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Inv:=fun u=>((exists X,Tables X u/\Yc3 u bs tx buf arr msg owns X/\steps_now u dir(w2n idx) /\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\(Yp5 scan u bs tx sources/\mark_step scan u bs tx) /\(YbF scan msg ->YlA u msg) /\YNc cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched/\(YcB bentry bs ->YcB u bs) /\(YnK bentry bs bo arr tx buf wlo u/\(forall a,YD tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymf scan u tx wanted/\YjN scan u tx in FLOOKUP(globals scan)Ybm=Some(ValWord buf) ->forall reserve X,YoQ reserve scan bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->Yc3 scan bs tx buf arr msg owns X ->Yhf scan hp0 sources X ->Y7 scan bs tx msg fence first(fun b n=>owns b n \/Yc9 sources b n) -> (forall p k,Yc9 sources p k ->w2n fence<=w2n p) ->Y0M cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources -> (YcB bentry bs ->YcB scan bs) ->YnK bentry bs bo arr tx buf wlo scan -> (forall a,YD tx 72 a ->memory scan a=memory bentry a) ->YbA scan msg ->w2n bs<=w2n dir ->w2n bs+80<=w2n buf ->w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->Yhu scan tx hp0 outer sources ->Yaj bs tx ->w2n(YE bs)+52<=w2n bo ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YbF scan msg -> (forall w,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord w) ->Ya1 start w) ->FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->memory scan(ws+n2w 32)%w=Word tab ->wanted(ws+n2w 32)%w -> (forall p k,watched p k ->X p k) -> (forall item,YhF scan ws bs pl cut X item ->Yjjd scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched) ->Ya scan(strlit "idx")idx ->steps_now scan dir(w2n idx) ->w2n idx<=8191 -> (forall q inner,List.In q YtO ->reached Ybf scan q inner ->lower<=clock inner ->YmmX inner) /\ (forall last rv,evaluate(Ybf,scan)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall d,FLOOKUP(globals last)(strlit "bal_accounts")=Some(ValWord d) ->steps_now last d(w2n idx)).
Proof.
intros D start Sys Path U P cut wanted owns Tables Inv Key reserve X(Reg&Window&Sep&Read&Cover)Work Rows Rt Above Payload Link Carry Tx Stable DirFloor Before Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Space Name Slot Want Inc Context Idx Steps Limit.
pose proof(YiRK scan dir buf tx reserve Window)as Span.
assert(HeadFloor:YWv scan bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(Span hp ix Pt Named Rd(Yo ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof(Yin7 scan bs tx msg fence first bo buf dir owns(Yc9 sources)Rt Span Before Hi Above)as Peers.
pose proof(Yhbz scan bs tx msg fence first owns sources Rt)as St.
assert(Hdr:YbF scan msg ->YlA scan msg).
{ destruct Rt as(h&os&fs&ws0&_&_&_&_&Bound&FM&_).
exact(Yh4g scan msg dir tx Span ltac:(lia)). }
assert(PayloadW:YNc cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched).
{ split;[|split;[exact Inc|intros p len a J C;reflexivity]].
destruct Payload as(L&w&item&W&Data&Band&High).
rewrite Name in W;injection W as<-.
split;[exact L|exists ws,item;exact(conj Name(conj Data(conj Band(conj High(Context item Data)))))]. }
assert(Initial:Inv scan).
{ split;[split;[exists X|exact Stable]|].
- exact(conj(conj Reg(conj Cover(conj Sep HeadFloor)))(conj Work(conj Steps(conj Rows(conj Peers(conj(conj St(YJg scan scan bs tx eq_refl))(conj Hdr(conj PayloadW(conj Link(conj Carry Tx)))))))))).
- exact(conj(YDd scan scan tx wanted eq_refl)(YQ7 scan tx)). }
pose proof Order as(BsKey&_).
assert(Min:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Sponge;lia).
assert(End:w2n cut+176=w2n arr+128)by(apply Y7M;lia).
pose proof(Ymn7 idx cut input ctxt s0 k sys scan tab bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources wlo watched D Sys Path U P Key Idx Initial ltac:(lia)Floor Min ltac:(lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt arr);lia)ltac:(lia)Hi Align Words Directory ltac:(lia)BO Bo Arr BsKey Input Sponge PL ltac:(lia)ltac:(lia)Room Size Order ltac:(lia)Warm Space)as Done.
assert(At:forall w,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord w) ->memory scan(w+n2w 32)%w=Word tab/\wanted(w+n2w 32)%w).
{ intros w Named;rewrite Name in Named;injection Named as<-;exact(conj Slot Want). }
destruct(Done At)as(Sites&Exit);split;[|intros last rv Run Time;destruct(Exit last rv Run Time)as(((Y& (RI&_) &_&Now&_) &_) &_);destruct RI as(_&h&ps&rs&zs&old&fresh&index&H&Dir&_);intros d Gd;rewrite(proj1(proj2 Dir))in Gd;injection Gd as<-;exact Now].
intros q inner In Reach Time.
destruct(Sites q inner In Reach Time)as(((Y& (RI&_) &_&Now&_) &_) &_).
destruct RI as(_&h&ps&rs&zs&old&fresh&index&H&Dir&_).
exists h,dir,(w2n idx);exact(conj H(conj(proj1(proj2 Dir))(conj(Now h H)Limit))).
Qed.
End Qeqd.
Module Qeqe.
Import Base.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qab QJ QT QN.
Open Scope N_scope.
Import Ast.
Import Qav.
Import string.
Import Qef QJQ QU QaX QG.
Local Abbreviation item_body:= (Yh guestFn_htab_item).
Import QeN Qcv QaDz QauY QNZ Qki Qbs QJQ.
Import QTW.
Definition Ymn9(p:prog 64):=match p with|Dec k One(panLang.Load One(Op asm.Add[Var Global name;panLang.Const a]))_=>bool_decide(k=strlit "outer" /\ name=strlit "ts" /\ a=n2w 32) |_=>false end.
Example idx_protected:forallb(YaD Ymn9 YRm)(functions guestAst)=true/\ local_path_check(strlit "idx")YRm YKn=true/\Ymn9 Ybf=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YmnA {F}(s x:state 64 F)sh e q:reached(Dec(strlit "idx")sh e q)s Ybf x ->exists v,eval s e=Some v/\reached q(set_var(strlit "idx")v s)Ybf x.
Proof.
intros R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(p&u&Edge&Tail)];[discriminate Bad|inversion Edge;subst;eauto].
Qed.
Theorem YmnB {F}(b x:state 64 F)idx:code b=Yi ->FLOOKUP(globals b)(strlit "bal_index")=Some(ValWord idx) ->reached Ybb b Ybf x ->Ya x(strlit "idx")idx.
Proof.
intros C Index R;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(p&u&Edge&Tail)];[discriminate Bad|].
change(child_run(panLang.Call(Some(None,None))(strlit "update_builder_from_tx")[])b p u)in Edge;inversion Edge;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick);change(Some[]=Some vs)in Args;injection Args as<-;unfold lookup_code in Look;rewrite C,builder_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look]end.
change(reached YhQ(set_locals FEMPTY(dec_clock b))Ybf x)in Tail.
rewrite builder_entry_shape in Tail;destruct(YmnA _ _ _ _ _ Tail)as(i&Read&Path).
change(FLOOKUP(globals b)(strlit "bal_index")=Some i)in Read.
rewrite Index in Read;injection Read as<-.
destruct idx_protected as(Closed&PathOK&Mark).
unfold Ya;lazymatch type of Path with reached _ ?st _ _=>rewrite(YblA _ _ _ _ st Closed C PathOK _ _ Path Mark);reflexivity end.
Qed.
End Qeqe.
Module Qeqf.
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
Import QN QT QU Qbe Qf0 Qae QaQ Qau QZ7.
Import alignment.
Import Qat Qa9.
Import QN QT QU QQ Qae Qab Qax QgM Qjy QJ QaQ Qau QcH Qvg QZU QFU QZ7 QVI.
Import SourceSemantics.
Import extra.
Import QFU Qjy QZU Qvg.
Import QaxO.
Import QiF Qa7 Qap QgI QdH Qr7 Q6R Q8B QYL Qhl QaBh QaT.
Import Qef Qnj Qha QgV Qkb QiP.
Import QqU.
Import Base.
Import QmZ QaX QqU.
Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import ProtectedGlobal.
Import QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtM QeqO QeqX QeqS.
Theorem YmnC {F} (bound:N)X(s0 s t:state 64 F)heap rows R out acc key ptr:Yd6 X s0 s heap rows R out ->YgV s heap acc rows R X ->mapped s ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b n,X b n/\YD b n a) ->w2n key+20<=dimword 64 ->evaluate(Yh guestFn_bal_ensure_account,s)=(Some(panSem.Return(ValWord ptr)),t) ->steps_now s acc bound ->steps_now t acc bound.
Proof.
intros Inv AI M K Q Fit Run Steps.
pose proof AI as(Acc&Base&AS).
rewrite ensure_body_exact in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z1&u&Args&Look&Get&Tail& ->).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Acc,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Ybmu in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- _|discriminate Look].
lazymatch type of Get with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Cen:code en=Yi)by exact(proj1 M).
assert(Te:Ya en(strlit "t")acc)by reflexivity.
assert(Ke:Ya en(strlit "key")key)by reflexivity.
pose proof(YeM2 s heap acc rows R X AS)as Outer.
pose proof(Ysl en z1 val Cen Get)as Fr.
set(s1:=set_var(strlit "m")val(set_locals(locals s)z1))in*.
assert(F1:Yj s1=Yj s)by(transitivity(Yj z1);[reflexivity|rewrite Fr;reflexivity]).
assert(M1:mapped s1)by(change(mapped(Yj s1));rewrite F1;exact M).
assert(I1:Yd6 X s0 s1 heap rows R out)by exact(Yl0 X s0 s s1 heap rows R out F1 Inv).
assert(A1:YgV s1 heap acc rows R X)by(change(YgV(Yj s1)heap acc rows R X);rewrite F1;exact AI).
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some val)by(unfold s1;apply YnZ).
assert(K1:Ya s1(strlit "addr")key)by(unfold Ya,s1;rewrite Yke by discriminate;exact K).
clearbody s1.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate in Tail.
lazymatch type of Tail with context[evaluate(?g,s1)]=>set(guard:=g)in Tail end.
destruct(evaluate(guard,s1))as[[res|]u1]eqn:Gd in Tail.
- injection Tail as Eres Eu;subst u1 res.
unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YHP en z1 val Get)as[Missing|(st&v&_&_&Hit)].
{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;discriminate Gd. }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
pose proof(YeM1 _ _ _ _ Gd)as Ev;cbn[eval]in Ev;rewrite Ms,Hit in Ev;cbn in Ev;injection Ev as ->.
rewrite Hit in Get.
pose proof(YJ0 en z1 acc key ptr _ Cen Te Ke Outer Get)as Own.
pose proof(YeIM _ _ _ _ Gd)as Fu.
eapply Ymn1;[|exact Steps];rewrite<-F1,<-Fu;reflexivity.
- unfold guard in Gd;rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd.
destruct(YHP en z1 val Get)as[Missing|(st&v&_&_&Hit)].
2:{ assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 1)))by(cbn[eval];rewrite Ms,Hit;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Gd.
exact(False_ind _(YeIL _ _ _ Gd)). }
assert(G:eval s1(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Ms,Missing;reflexivity).
rewrite G in Gd;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Gd.
rewrite evaluate_eqn in Gd;cbn[evaluate_body]in Gd;injection Gd as<-.
pose proof(Ymn1 s s1 acc bound F1 Steps)as Step1.
destruct(Ymmu X s0 s1 u heap rows R out acc key ptr bound I1 A1(Step1 heap(proj1(proj2(proj2(proj2(proj2(proj2(proj2 I1))))))))M1 K1 Q Fit Tail)as(h&rr&_&_&_&GroupEnd&_&Next&_).
apply(Ymn1 u);[reflexivity|].
intros other P;pose proof(proj2 GroupEnd)as(_&_&_&_&_&H&_).
unfold Yn in H,P;rewrite H in P;injection P as<-;exact Next.
Qed.
End Qeqf.
Module Qeqg.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qad Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Local Opaque guestAst.
Import QG QcH Qau Qac QdO Ql7 Qfv Qda Qbg QiL.
Lemma bound_account_scalar {F}(s t mid:state 64 F)q key vs b ls rt val rv:extra.OPT_MMAP(eval s)[loc "addr"]=Some vs ->lookup_code(code s)(strlit "bal_ensure_account")vs=Some(b,(ls,rt)) ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),mid) ->evaluate(DecCall key One(strlit "bal_ensure_account")[loc "addr"]q,s)=(Some(panSem.Return rv),t) ->exists ptr,val=ValWord ptr.
Proof.
intros Args Look Call;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look;destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate,Call.
destruct(_&&_)%bool eqn:Ok;[|discriminate]. apply Bool.andb_true_iff in Ok as[X Y];apply bool_decide_spec in X,Y;destruct val as[[ptr]| |];[intros;exists ptr;reflexivity| |];discriminate.
Qed.
Import Qb7a QEZ QqU QtM Qat.
Lemma storage_ownership_same_frame {F} X(s t:state 64 F)hp tab out parts records zones:Yj t=Yj s ->YyT X s tab out hp parts records zones ->YyT X t tab out hp parts records zones.
Proof.
intros Frame(origin&rows&R&Group&Accounts&Private);exists origin,rows,R.
split;[exact(Yl0 X origin s t hp rows R out Frame Group)|split;[|exact Private]].
change(YgV(Yj t)hp tab rows R X);rewrite Frame;exact Accounts.
Qed.
Import Qeqf QeqO QeqX.
Theorem YmnD {F} (bound:N)(start s t:state 64 F)q hp tab segments records zones key rv X out:let root:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]q in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start root s ->YyT X s tab out hp segments records zones ->YcW s hp tab segments records zones ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b len,segments b len/\YD b len a) ->w2n key+20<=dimword 64 ->evaluate(root,s)=(Some(panSem.Return rv),t) -> (forall a,YcI key 20 a ->exists b n,X b n/\YD b n a) ->steps_now s tab bound ->exists caller last ptr stop more rs zs,steps_now caller tab bound/\ reached QG.entry_call start q caller/\evaluate(q,caller)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\ Ya caller(strlit "ad")ptr/\(forall x,x<>strlit "ad" ->FLOOKUP(locals caller)x=FLOOKUP(locals s)x) /\ aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\rs ptr/\YpJ hp segments records zones more rs zs/\YcW caller stop tab more rs zs/\YyT X caller tab out stop more rs zs.
Proof.
intros root M Base Enter Storage Dir Key Query Fit Run XQ Steps.
pose proof(path_mapped _ _ _ _ M Enter)as Ms.
destruct(Yfw _ _ _ _ _ _ _ _ _ _ Enter Run)as(vs&b&ls&rt&val&mid&last&Args&Look&At&Call&Post&Tail&Exit&Tick).
destruct(bound_account_scalar s t mid q(strlit "ad")vs b ls rt val rv Args Look Call Run)as(ptr& ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Decl:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(D:YcW entry hp tab segments records zones)by(exact(YuX s entry hp tab segments records zones eq_refl Dir)).
destruct(YeyF X start entry mid hp out tab key ptr segments records zones M Base At(storage_ownership_same_frame X s entry hp tab out segments records zones eq_refl Storage)D eq_refl Fit Query Call)as(stop&more&rs&zs&NextStorage&After&Member&Progress&Agree&Le).
pose proof NextStorage as(org&rr&regions&G&_).
pose proof(proj2 G)as(_&_&_&_&_&H&Align&Hi).
lazymatch type of Tail with evaluate(_,?st)=_=>set(caller:=st)in*end.
exists caller,last,ptr,stop,more,rs,zs;split.
{ apply(Ymn1 mid);[reflexivity|].
pose proof(storage_ownership_same_frame X s entry hp tab out segments records zones eq_refl Storage)as S0.
destruct S0 as(og&rr0&reg&IG&IA&_).
exact(YmnC bound X og entry mid hp rr0 reg out tab key ptr IG IA(path_mapped _ _ _ _ M At)eq_refl XQ Fit Call(Ymn1 s entry tab bound eq_refl Steps)). }
split;[exact Post|split;[exact Tail|split;[exact Exit|split;[apply YaS|split]]]].
- intros x N;unfold caller;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- exact(conj Align(conj(conj Le Hi)(conj Member(conj Progress(conj(YuX mid caller stop tab more rs zs eq_refl After)(storage_ownership_same_frame X mid caller stop tab out more rs zs eq_refl NextStorage)))))).
Qed.
End Qeqg.
Module Qeqh.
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
Import QN QT Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qae Qad Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import Qnl.
Local Opaque guestAst.
Import Qau Qas5 QCf QdO Qatg Qap Qab QPp QEZ QAW QsF QtM QR8 Qat QaQ Qb7X QiL QEf QeqY QeqO QeqH.
Theorem YmnE {F} (bound:N)X(s t:state 64 F)hp top dir out parts records zones more rs zs ad kind:YyT X s dir out hp parts records zones ->YcW s hp dir parts records zones ->YcW t top dir more rs zs ->YpJ hp parts records zones more rs zs ->aligned 3 top ->w2n hp<=w2n top<=w2n Yy ->memaddrs t=memaddrs s ->be t=be s ->records ad -> (forall a,w2n a+8<=w2n hp ->(forall p len,zones ad kind p len ->YU a 8 p len) ->memory t a=memory s a) ->steps_now s dir bound ->steps_now t dir bound.
Proof.
intros(origin&rows&R&Before&AI&Private)Dir Final(_&GrowRecords&GrowZones)Al Span Dom Byte Rec Keep Steps.
destruct(YeyA X origin s hp dir rows R out parts records zones Before AI Private Dir)as(Group& (Name&Base&Accounts) &Apart).
set(registry:=fun rec r=>rows rec r/\records rec)in*.
destruct(YGp s hp dir _ _ Accounts)as(ks&ns&ord&half&AT).
assert(Below:forall b n,YtK registry R(fun _ _=>False)b n ->w2n b+n<=w2n hp).
{ intros b n[L|[[]|(rec&r&Member&Seg)]];[exact(proj2(proj2(proj1(proj2 Group)b n L)))|].
destruct(proj1(proj1(proj1 Group))rec r Member)as(_&_& (_&Ready&_) &_&_&End).
destruct Seg as[S|(-> & ->)];[exact(proj2(proj2(YCN s hp r b n Ready S)))|exact End]. }
intros h Pt;pose proof(proj1 Final)as P.
assert(h=top)by(unfold Yn in Pt,P;rewrite P in Pt;now injection Pt);subst h.
refine(YmmQ t hp top dir bound bound(proj1 Span)(N.le_refl _)_).
refine(Ymn3 X origin s t hp registry R out dir bound ks ns ord half Group AT Dom _(Steps hp(proj1 Dir))).
intros b len a[Phys|Seg]Cell.
- apply Keep;[specialize(Below b len Phys);unfold YD in Cell;lia|].
intros p size Zone;assert(Seg:YU p size b len).
{ destruct Phys as[Region|[[]|(rec&r&Member& [Table|(-> & ->)])]].
- exact(proj2(Apart b len(or_introl Region))p size(ex_intro _ ad(ex_intro _ kind(conj Rec Zone)))).
- exact(proj2(Apart b len(or_intror(ex_intro _ rec(ex_intro _ r(conj Member Table)))))p size(ex_intro _ ad(ex_intro _ kind(conj Rec Zone)))).
- pose proof(catalog_record_apart _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Dir)))))rec ad kind p size(proj2 Member)Rec Zone)as A;unfold YU in*;lia. }
unfold YD in Cell;unfold YU in*;lia.
- apply Keep.
+destruct(YYj s hp dir _ _ ks ns ord half b len AT Seg)as(keys&nodes&order&pos&cap&Ly&End&_&_&_&Piece).
pose proof(QEf.table_segments_fit s _ _ _ _ _ _ _ _ hp Ly End b len Piece);unfold YD in Cell;lia.
+intros p size Zone;pose proof(Yexi s hp dir _ _ ks ns ord half parts records zones b len ad kind p size AT Seg Dir Rec Zone)as Away;unfold YD in Cell;unfold YU in*;lia.
Qed.
End Qeqh.
Module Qeqi.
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
Import QN QT QU QZ Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qax QQ Qae Qbe Qr7 QaQ QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Local Opaque guestAst.
Import Qau Qas5 QCf QdO Qatg Ql7 Qac QcH Qda Qep Qdd.
Definition account_row_pair kind k:=(kind=BalanceRow/\k=BalanceList) \/(kind=CodeRow/\k=CodeList).
Lemma account_row_returned_list {F}kind k(s t:state 64 F)ptr rv:account_row_pair kind k ->Ya s(strlit "ad")ptr ->evaluate(Y0J kind,s)=(Some(panSem.Return rv),t) ->exists l,eval s(Ye8d kind)=Some(ValWord l) /\Yl s ptr(Yvu k)=Word l.
Proof.
intros Pair Ad Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&mid&last&Args&Rest).
change(extra.OPT_MMAP(eval s)[Ye8d kind;Const(n2w(row_width kind));loc "idx"]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Ye8d kind))as[v|]eqn:E;[|discriminate].
destruct Pair as[(-> & ->)|(-> & ->)];destruct(YgT _ _ _ E)as(l& ->);exists l;split;[reflexivity| |reflexivity|].
all:destruct(YMg s _ _ l E)as(p&P&Cell);unfold Ya in P;rewrite Ad in P;injection P as<-;exact Cell.
Qed.
Import Qb7Z Qb7c QEZ Qeqg QeqO QeqX Qeqh.
Theorem YmnF {F} (bound:N)kind k(start s t:state 64 F)hp tab segments records zones key idx rv X out:account_row_pair kind k ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh(Ye8c kind))s ->YyT X s tab out hp segments records zones ->YcW s hp tab segments records zones ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b len,segments b len/\YD b len a) ->w2n key+20<=dimword 64 ->Ya s(strlit "idx")idx ->row_values kind s ->evaluate(Yh(Ye8c kind),s)=(Some(panSem.Return rv),t) -> (forall a,YcI key 20 a ->exists b n,X b n/\YD b n a) ->steps_now s tab bound ->steps_now t tab bound.
Proof.
intros Pair M Base At Storage Dir Key Query Fit I V Run XQ Steps.
assert(Body:Yh(Ye8c kind)=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"](Y0J kind))by(destruct Pair as[(-> &_)|(-> &_)];reflexivity).
rewrite Body in At,Run.
destruct(YmnD bound start s t(Y0J kind)hp tab segments records zones key rv X out M Base At Storage Dir Key Query Fit Run XQ Steps)as(caller&last&ptr&mid&seg&rs&zs&Now&Here&Tail&Exit&Ad&Locals&Align&Grow&Member&First&Next&SLayout).
destruct(account_row_returned_list kind k caller last ptr rv Pair Ad Tail)as(l&Arg&Cell).
assert(Id:Ya caller(strlit "idx")idx)by(unfold Ya;rewrite Locals by discriminate;exact I).
assert(Values:row_values kind caller).
{ destruct Pair as[(-> &_)|(-> &_)].
- destruct V as(w&Val&Ty);exists w;rewrite Locals by discriminate;auto.
- destruct V as(c&len&C&L);exists c,len;unfold Ya;rewrite !Locals by discriminate;auto. }
destruct(Ye9u kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity) (path_mapped _ _ _ _ M Here)(proj2 Grow)Arg Id Values Tail)as(stop&more&fresh&Room&Second&End).
pose proof(path_mapped _ _ _ _ M Here)as Ms.
destruct(YeyJ kind caller last _ Ms(ex_intro _ mid(conj(proj1 Next)Align))Tail Logic.I)as(h&PH&AH).
assert(P:Yn last stop)by exact(proj1 End);unfold Yn in P;rewrite PH in P;injection P as ->.
destruct(evaluate_invariants _ _ _ _ Tail)as(Dom&_&Byte&_).
pose proof(YmnE bound X caller last mid stop tab out seg rs zs more rs fresh ptr k SLayout Next End Second AH Room Dom Byte Member(YeyD kind caller last mid tab seg rs zs ptr k l idx rv Next Member Cell ltac:(destruct Pair as[(-> & ->)|(-> & ->)];reflexivity)Ms(proj2 Grow)Arg Id Values Tail))as After.
exact(Ymn1 last t tab bound Exit(After Now)).
Qed.
End Qeqi.
Module Qeqj.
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
Import QN QT QU Qa1 Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Local Opaque guestAst.
Import Qau QCf QdO Qatg Ql7 Qac QcH Qep Qdd Qbg Qas5 QaM Qb7Z Qb7b Qb7c QEZ Qeqg QeqO QeqX Qeqh.
Theorem YmnG {F} (bound:N) (start s t:state 64 F)hp tab segments records zones key idx val rv X out:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_add_nonce_change)s ->YyT X s tab out hp segments records zones ->YcW s hp tab segments records zones ->Ya s(strlit "addr")key -> (forall a,YcI key 20 a ->exists b len,segments b len/\YD b len a) ->w2n key+20<=dimword 64 ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->evaluate(Yh guestFn_add_nonce_change,s)=(Some(panSem.Return rv),t) -> (forall a,YcI key 20 a ->exists b n,X b n/\YD b n a) ->steps_now s tab bound ->steps_now t tab bound.
Proof.
intros M Base At Storage Dir Key Query Fit I V Run XQ Steps.
destruct(YmnD bound start s t _ hp tab segments records zones key rv X out M Base At Storage Dir Key Query Fit Run XQ Steps)as(caller&last&ptr&mid&seg&rs&zs&Now&Here&Tail&Exit&Ad&Locals&Align&Grow&Member&First&Next&SLayout).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&u&Read&Rest& ->);destruct(YgT _ _ _ Read)as(l& ->).
destruct(YMg caller _ _ l Read)as(p&P&Cell);unfold Ya in P;rewrite Ad in P;injection P as<-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(scan:=st)in*end.
assert(Same:Yj scan=Yj caller)by reflexivity.
assert(D:YcW scan mid tab seg rs zs)by(exact(YuX caller scan mid tab seg rs zs Same Next)).
assert(Id:Ya scan(strlit "idx")idx/\Ya scan(strlit "new_nonce")val).
{ unfold scan,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,!Locals by discriminate;auto. }
destruct(Ye9v scan u mid tab seg rs zs ptr l idx val rv D Member Cell(path_mapped _ _ _ _ M Here)(proj2 Grow)(YaS _ _ _)(proj1 Id)(proj2 Id)Rest)as(stop&more&fresh&Room&Second&End).
pose proof(storage_ownership_same_frame X caller scan mid tab out seg rs zs Same SLayout)as Ss.
pose proof(path_mapped _ _ _ _ M Here)as Ms.
destruct(YeyK scan u _ Ms(ex_intro _ mid(conj(proj1 D)Align))Rest Logic.I)as(h&PH&AH).
assert(P:Yn u stop)by exact(proj1 End);unfold Yn in P;rewrite PH in P;injection P as ->.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
pose proof(YmnE bound X scan u mid stop tab out seg rs zs more rs fresh ptr NonceList Ss D End Second AH Room Dom Byte Member(YeyE scan u mid tab seg rs zs ptr l idx val rv D Member Cell Ms(proj2 Grow)(YaS _ _ _)(proj1 Id)(proj2 Id)Rest))as After.
assert(Frame:Yj t=Yj u)by(rewrite Exit;reflexivity).
exact(Ymn1 u t tab bound Frame(After(Ymn1 caller scan tab bound Same Now))).
Qed.
End Qeqj.
Module Qeqk.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Local Opaque guestAst.
Import Qau Qas5 QCf QdO Qatg Qap Qab Qb7V QPp QEZ QAW QsF Qat QaQ QavE Qb7X QeqY QeqO.
Theorem YmnH {F} (bound:N)X(s t:state 64 F)hp dir out parts records zones k key idx rv:YyT X s dir out hp parts records zones ->mapped s ->YcW s hp dir parts records zones ->Ya s(strlit "addr")key ->Ya s(strlit "which")(n2w(Yvu k)) ->Ya s(strlit "esz")(n2w(YtM k)) ->Ya s(strlit "idx")idx ->evaluate(Yh guestFn_bal_remove_change,s)=(Some(panSem.Return rv),t) ->steps_now s dir bound ->steps_now t dir bound.
Proof.
intros(origin&rows&R&Group&Accounts&Private)M Dir K O W I Run Steps.
destruct(YeyA X origin s hp dir rows R out parts records zones Group Accounts Private Dir)as(G&A&P).
clear Group Accounts Private.
set(registry:=fun rec r=>rows rec r/\records rec)in*.
assert(Back:forall rec r,registry rec r ->records rec)by(intros rec r E;exact(proj2 E)).
rename G into Group,P into Private,K into Key,O into Off,W into Width,I into Id.
destruct A as(Name&Base&Accounts).
pose proof(YeCx s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run)as Final.
destruct(YGp s hp dir _ _ Accounts)as(ks&ns&ord&half&AT).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
intros h Pt;pose proof(proj1 Final)as P.
assert(h=hp)by(unfold Yn in Pt,P;rewrite P in Pt;now injection Pt);subst h.
refine(Ymn3 X origin s t hp registry R out dir bound ks ns ord half Group AT Dom _(Steps hp(proj1 Dir))).
intros b len a[Phys|Seg]Cell.
- apply(Yey8 s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run a).
intros ad p size Rec Zone.
assert(Seg:YU p size b len).
{ destruct Phys as[Region|[[]|(rec&r&Member& [Table|(-> & ->)])]].
- exact(proj2(Private b len(or_introl Region))p size(ex_intro _ ad(ex_intro _ k(conj Rec Zone)))).
- exact(proj2(Private b len(or_intror(ex_intro _ rec(ex_intro _ r(conj Member Table)))))p size(ex_intro _ ad(ex_intro _ k(conj Rec Zone)))).
- pose proof(catalog_record_apart _ _ _ _ _(proj2(proj2(proj2(proj2(proj2 Dir)))))rec ad k p size(Back rec r Member)Rec Zone)as A.
unfold YU in*;lia. }
unfold YD in Cell;unfold YU in*;lia.
- apply(Yey8 s t hp dir parts records zones k key idx rv M Dir Key Off Width Id Run a).
intros ad p size Rec Zone.
pose proof(Yexi s hp dir _ _ ks ns ord half parts records zones b len ad k p size AT Seg Dir Rec Zone)as Away.
unfold YD in Cell;unfold YU in*;lia.
Qed.
End Qeqk.
Module Qeql.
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
Import QN QT QU Qa7 QmZ.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qbe Qr7 QaQ QJ Qab.
Import alignment.
Import Parameters.
Import Qha QaT.
Import QY.
Local Opaque guestAst.
Import Qau Qas5 QCf QdO Qatg Qac QcH QavI Qaf QbU QatG Qav4 QEZ QeqO Qeqi Qeqj Qeqk.
Theorem YmnI {F} (bound:N)(start before s t:state 64 F)cmd hp tab segments records zones rv X out:List.In cmd YZB ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY before ->reached YaY before cmd s ->YyT X s tab out hp segments records zones ->YcW s hp tab segments records zones -> (forall key,Ya s(strlit "addr")key ->(forall a,YcI key 20 a ->exists b len,segments b len/\YD b len a) /\w2n key+20<=dimword 64) ->evaluate(cmd,s)=(Some(panSem.Return rv),t) -> (forall key,Ya s(strlit "addr")key ->forall a,YcI key 20 a ->exists b len,X b len/\YD b len a) ->steps_now s tab bound ->steps_now t tab bound.
Proof.
intros Choices M Base Start At Storage Dir Query Run XQ Steps.
pose proof(YN _ _(proj1 M)_ _ Start)as C;pose proof(reached_trans _ _ _ _ _ _ Start At)as Enter.
destruct Choices as[<-|[<-|[<-|[<-|[]]]]].
- destruct(YeD4 before s C At)as(key&idx&K&I&V);destruct(Query key K)as(Q&Fit).
exact(YmnF bound BalanceRow BalanceList start s t hp tab segments records zones key idx rv X out(or_introl(conj eq_refl eq_refl))M Base Enter Storage Dir K Q Fit I V Run(XQ key K)Steps).
- destruct(YeD5 before s C At)as(key&idx&v&K&I&V);destruct(Query key K)as(Q&Fit).
exact(YmnG bound start s t hp tab segments records zones key idx v rv X out M Base Enter Storage Dir K Q Fit I V Run(XQ key K)Steps).
- destruct(YeD6 before s C At)as(key&idx&K&I&V);destruct(Query key K)as(Q&Fit).
exact(YmnF bound CodeRow CodeList start s t hp tab segments records zones key idx rv X out(or_intror(conj eq_refl eq_refl))M Base Enter Storage Dir K Q Fit I V Run(XQ key K)Steps).
- destruct(YeD7 before s C At)as(key&idx&K&I).
destruct(YeCi before s C At)as(off&width&Shape&O&W).
destruct Shape as[(-> & ->)|[(-> & ->)|(-> & ->)]];[apply(YmnH bound X s t hp tab out segments records zones BalanceList key idx rv)|apply(YmnH bound X s t hp tab out segments records zones NonceList key idx rv)|apply(YmnH bound X s t hp tab out segments records zones CodeList key idx rv)];try assumption;exact(path_mapped _ _ _ _ M Enter).
Qed.
End Qeql.
Module Qeqm.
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
Import Qat QaQ QbU Qcv QG QQ QT QN QJ QY Qab QU QdO QavI QatG Qef.
Open Scope N_scope.
Import Qa0 QaT QbE Qas QaJ Qek QcF QZ Q7I QOQ Qav8 QeN Qb5 Qaza Qag QfO Qlq Qa9 QB5.
Example vector_storage_index_closed:forallb(Qag.entry_ok(Yag true)YeCq)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Import Qeql QeqO QMF.
Theorem YmnJ {F} (bound:N)(start en b x u z:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet bytes f(vs:list(panSem.v 64))cmd ls rt rv X:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->lookup_code Yi f vs=Some(cmd,(ls,rt)) ->reached YaY en Ybb b ->reached Ybb b YbX x ->reached YbX x cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->sourceBase<=w2n msg ->Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(YlV X u dir packet) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->YnD x u tx ->Yj7 u bs tx msg owns X ->steps_now u dir bound ->steps_now z dir bound.
Proof.
intros M Base Root Target Look Build Scan At Run Low Input Rx Capture Retained Coverage Steps.
destruct Input as(Runtime&Cat).
assert(Key:forall key,Ya u(strlit "addr")key ->exists r h,Ycg 20(YV r)key/\ Ybl u h r/\Yl u tx 16=Word(Yo r)).
{ intros key K;destruct(YeZG start x u f cmd key bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(proj1 M) (reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Build Scan))Target At K Capture Rx)as(h&r&Ptr&Row&Field&W&Words).
destruct(YeZH x u bs tx msg fence first owns Runtime Retained h r Ptr Row Field W)as(top&Now&Slot);exists r,top;auto. }
assert(Body:List.In cmd YZB)by(change(List.In cmd(map snd Yqi));apply in_map_iff;exists(f,cmd);auto).
destruct Cat as(hp&parts&records&zones&old&fresh&index&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat&Storage&_) &IX).
pose proof(YeZU u tx hp old fresh _ parts records zones T G Sep Key)as Operand.
refine(YmnI bound start en u z cmd hp dir parts records zones rv X packet Body M Base Root(reached_trans _ _ _ _ _ _ Build(reached_trans _ _ _ _ _ _ Scan At))Storage Dir ltac:(intros key K;destruct(Operand key K);auto)Run _ Steps).
destruct Runtime as(h&os&fs&ws&Ptr&A&L&BT&TF&FM&FP&Hi&Bs&Ts&Brow&Txrow&Warm&Gr&_).
intros key K a W;destruct(Key key K)as(r&h0& (Fit&Words) &R&Slot).
set(spec:=Build_record_table 16 20 24 32).
assert(Member:List.In spec tx_rows)by(right;left;reflexivity).
destruct(Ybv u tx _ _ spec Txrow Member)as(xs&q&ys&Eq& (_&Field) &_).
change(Yl u tx 16=Word(Yo q))in Field.
assert(Iq:List.In q((os++fs)++ws))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
assert(r=q)by(apply(Yba u h0 h r q R(proj1(proj1 Gr q Iq)));congruence).
subst q;destruct(Words a W)as(p&l&Piece&C).
apply(Coverage h os fs ws Ptr Brow Txrow Warm Gr a).
right;right;right;exists r,p,l;auto.
Qed.
End Qeqm.
Module Qeqn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qio QsF Qas QZ QT Qb7l QQf Qb7r Qb3 QQ Qba QB5 Qlq QaJ Qau Qat Qaz Qb7o Qb7m Qb7n QaT Qae Qa9 QbE Qa0.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import lemmas.
Import alignment.
Import SourceSemantics Parameters.
Import QeqY QeqO QeqH.
Theorem code_steps(bound:N) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let key:=YE bs in mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->Yaj bs tx ->w2n key+52<=w2n arr+128 ->X key 52 ->(forall hp r,Yn s hp ->Ybl s hp r ->Yl s tx 40=Word(Yo r) ->forall b len,YV r b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->evaluate(body,s)=(Some(panSem.Return rv),t) ->steps_now s dir bound ->steps_now t dir bound.
Proof.
intros owns key M Sk Order Early Xkey Cover Initial Run Steps.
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
destruct Accounts as(_&Base&AC);destruct(YGp s hp dir _ _ AC)as(ks&ns&ord&half&AT).
intros h P;assert(h=top)by(unfold Yn in P,Pt;rewrite Pt in P;now injection P);subst h.
refine(YmmQ t hp top dir bound bound(proj1 Grow)(N.le_refl _)_).
refine(Ymn3 X origin s t hp registry R packet dir bound ks ns ord half Group AT Dom _(Steps hp H)).
intros p len a Piece Cell;assert(Phys:Y6G s hp dir registry R ks ns ord half parts records zones p len)by(now left).
destruct(YeyU X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir p len Phys)as(Low&Width' &End).
apply(Keep p len a Low Width' End);[| |exact Cell].
- destruct Regions as(_&_&_&_&KeyPart);exact(YWw X origin s hp dir registry R ks ns ord half parts records zones packet key 52 Group AT Dir Xkey KeyPart p len Phys).
- intros c k S;exact(YWw X origin s hp dir registry R ks ns ord half parts records zones packet c k Group AT Dir(Cover hp q H Row(proj2 Slot)c k S)(Sep q InQ c k S)p len Phys).
Qed.
End Qeqn.
Module Qeqo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbLa QVC QaD QsF QzS Q3o Qas QT QU Qb3 Qb83 QQ ProtectedGlobal QJ QQS Qb80 QB5 Qlq Qau Qat Qb7o Qae Qa9.
Open Scope N_scope.
Import panLang.
Import lemmas.
Import alignment.
Local Abbreviation allocation:=(YhT false).
Import QeqY QeqO.
Theorem YmnK(bound:N) (reserve:word 64->N->Prop) {F}(s t:state 64 F)p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first(X:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in YvZ p ->mapped s ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->X buf 64 ->YBC s bs X ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->Ywo s dir buf tx reserve ->evaluate(p,s)=(None,t) ->steps_now s dir bound ->steps_now t dir bound.
Proof.
intros owns Piece M K Low Hi Xb Cov Init Span Run Steps.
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
intros dest Pt;assert(dest=hp)by(unfold Yn in Pt,Stop;rewrite Stop in Pt;now injection Pt);subst dest.
refine(Ymn3 X origin s t hp registry R packet dir bound ks ns ord half Group AT Dom _(Steps hp H)).
intros b len a Part C;apply Words.
pose proof(YWw X origin s hp dir registry R ks ns ord half parts records zones packet buf 64 Group AT Dir Xb(proj1(proj2(proj2(proj2 Regions))))b len(or_introl Part))as Away.
unfold YD,YU in*;lia.
Qed.
End Qeqo.
Module Qeqp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG Qab Qac QT QJ Qr5 Qef.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qas QaD QhA Qau Qat Qae Qa9 QaT QU Qb3 QaQ.
Import lemmas.
Import Qb7j Qas.
Import alignment.
Import SourceSemantics Parameters.
Import Qb7k Qb7l Qb7n Qb7m QsF.
Import Qb7s Qaup Qb80 QzS Qht Qfi QaQ Qas QdO Qb7o QAW Qb5 Qlq QEZ.
Local Abbreviation allocation:=(YhT false).
Import QeqY QeqO QeqH.
Theorem YmnL {F} (bound:N)(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv(X:word 64->N->Prop)out:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Ygb s t X in mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial allocation s ->sourceBase<=w2n bs ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ya s(strlit "kb")buf ->X buf 64 ->(forall hp ix,Yn s hp ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo ix)) ->YaB s hp ix ->forall b len,YV ix b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YyT X s dir out) ->YbA s msg ->evaluate(allocation,s)=(Some(panSem.Return rv),t) ->steps_now s dir bound ->steps_now t dir bound.
Proof.
intros owns Y M Base Root Low Before Hi Align KB Xb Cov Init Stable Run Steps.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&IXapart&Scratch&SI&Floor&Limit&Regions& (Heat&origin&registry&R&Group&Accounts&Private) &IX).
destruct Accounts as(_&Addr&AC);destruct(YGp s hp dir _ _ AC)as(ks&ns&ord&half&AT).
set(keep:=Y6G s hp dir registry R ks ns ord half parts records zones).
pose proof(proj2 Group)as(_&_&_&_&_&Hp&Al&Max).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
pose proof Runtime as(heap&os&fs&ws&P&_&_&BL&TL&MF&Fst&Limit0&_).
assert(heap=hp)by(unfold Yn in H,P;rewrite H in P;now injection P);subst heap.
destruct Regions as(Bs&Tx&Cell&Buf&Key).
assert(Bounds:forall b n0,YuR keep buf b n0 ->88<=w2n b/\24<=n0/\w2n b+n0<=w2n hp).
{ intros b n0[Phys|(-> & ->)];[exact(YeyU X origin s hp dir registry R ks ns ord half parts records zones out Group AT Dir b n0 Phys)|unfold sourceBase in Low;lia]. }
assert(Apart:Yau(YuR keep buf)ix).
{ intros b n0 c k[Phys|BufReg]Piece;[|exact(Scratch _ _ _ _ BufReg Piece)].
exact(YWw X origin s hp dir registry R ks ns ord half parts records zones out c k Group AT Dir(Cov hp ix H Name Ready c k Piece)(SI c k Piece)b n0 Phys). }
destruct(YeBx initial s t hp ix buf rv keep M Base Root H Al ltac:(lia)Max Width Ready Apart Bounds Align ltac:(pose proof(w2n_lt tx);lia)KB Name Run)as(top&arrays&Hit&A&Grow&New&Kept&Origin&Words).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
intros dest Pt;assert(dest=top)by(unfold Yn in Pt,Hit;rewrite Hit in Pt;now injection Pt);subst dest.
refine(YmmQ t hp top dir bound bound(proj1 Grow)(N.le_refl _)_).
refine(Ymn3 X origin s t hp registry R out dir bound ks ns ord half Group AT Dom _(Steps hp H)).
intros b len a Part Cell0;assert(Phys:keep b len)by(now left).
apply(Words b len a Phys Cell0).
pose proof(YWw X origin s hp dir registry R ks ns ord half parts records zones out buf 64 Group AT Dir Xb Buf b len Phys)as Away.
unfold YD,YU in*;lia.
Qed.
End Qeqp.
Module Qeqq.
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
Import Qb86 Qb8V QaD QsF Qb8U Qb8F Qbm Qas QeN QZ QT Qb7s QU Qrz Qb3 QKz Qb8Q QQ QJ Qab QcF QQS Qbv Qb4W QB5 QfO Qlq Qs2 Qat QBD Qb7o Qb7m Qb7n QaT Qae Qa9 QbE Qa0 QcC.
Open Scope N_scope.
  Lemma scan_window_frame {F}(s t:state 64 F)dir buf tx reserve:Yj t=Yj s ->Ywo s dir buf tx reserve ->Ywo t dir buf tx reserve.
Proof. intros E;exact(YiRJ s t dir buf tx reserve(YCR s t E)). Qed.
Import QeqY QeqO QeqX QeqH.
Theorem YmnM(bound:N) (reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first br tr dst src key value rv(X:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Y:=Ygb s t X in mapped s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) -> (forall h r,Yn s h ->YaB s h r ->Yo r=dst ->forall c k,YV r c k ->X c k) ->List.In br(block_rows++[YaL]) ->List.In tr tx_rows ->record_key_size br=record_key_size tr ->Yl s bs(record_offset br)=Word dst ->Yl s tx(record_offset tr)=Word src ->YiB s src key ->Ya s(strlit "t")dst ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->Ywo s dir buf tx reserve ->Yezh s dst ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->steps_now s dir bound ->steps_now t dir bound.
Proof.
intros owns Y M Init Cov Bin Tin Size D S Indexed Tab Key Val Span Away Run Steps.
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
intros dest Pt;assert(dest=top)by(unfold Yn in Pt,Hit;rewrite Hit in Pt;now injection Pt);subst dest.
refine(YmmQ t hp top dir bound bound(proj1 Grow)(N.le_refl _)_).
refine(Ymn3 X origin s t hp registry R packet dir bound ks ns ord half Group AT Dom _(Steps hp H)).
intros b len a Part C;assert(Phys:Y6G s hp dir registry R ks ns ord half parts records zones b len)by(now left).
destruct(YeyU X origin s hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(L&Size0&End).
apply(Ylk s t hp r key value rv(YaQ s hp r Ready)H ltac:(lia)M ltac:(now rewrite Id)Key Val Run b len a L Size0 End);[|exact C].
apply(proj1(YfV(fun c k=>c=b/\k=len)r));[|auto].
intros c k p size(-> & ->)Seg;exact(YWw X origin s hp dir registry R ks ns ord half parts records zones packet p size Group AT Dir(Cov hp r H Ready Id p size Seg)(Sep r InR p size Seg)b len Phys).
Qed.
Theorem YmnN(bound:N) (reserve:word 64->N->Prop) {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv(X:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped s ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) -> (forall h r,Yn s h ->YaB s h r ->Yl s bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len) ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->Ywo s dir buf tx reserve ->Yezh s(load_table(memory s)bs 72) ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return rv),t) ->steps_now s dir bound ->steps_now t dir bound.
Proof.
intros owns M Init Cover Addr Aw Indexed Span Away Run Steps.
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
apply(Ymn1 fin t dir bound Exit).
exact(YmnM bound reserve en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first YaL spec _ aw addr(n2w 1)ret X Me Ie Cov Member InSpec eq_refl D S I T K V(scan_window_frame s en dir buf tx reserve Entry Span)(Yezk s en _ Entry Away)Body(Ymn1 s en dir bound Entry Steps)).
Qed.
End Qeqq.
Module Qeqr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbLa QVC QaD QsF Qc7 QzS Qas Qxc QeH QT Qag Qb3 Qan Qah QQ Qc1 Qac Qai ProtectedGlobal QJ QQS Qb80 QB5 Qlq Qcw Qau Qat QG Qb82 Qb7m Qb7n Qae Qa9 QhW Qh9.
Open Scope N_scope.
Import panLang.
Import lemmas.
Import alignment.
Local Abbreviation allocation:=(YhT false).
Import QeqY QeqO QeqH.
Theorem witness_steps(bound:N) (reserve:word 64->N->Prop)input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv(X:word 64->N->Prop)prefix:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->X(n2w 88)prefix ->lo<=88+prefix ->Yd2 en bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X en dir packet) ->Ywo en dir buf tx reserve ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->steps_now en dir bound ->steps_now last dir bound.
Proof.
intros owns D start At Nib lo L F I U P Xprefix EndPrefix Init Span Run Time Steps.
destruct Init as(Runtime&hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Heat& (origin&registry&R&Group&Accounts&Private) &item&Named&Width60&Ready60&Guard) &IX).
destruct Accounts as(_&Addr&AC);destruct(YGp en hp dir _ _ AC)as(ks&ns&ord&half&AT).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Me;pose proof(proj2 Group)as(_&_&_&_&_&_&Al&Max).
destruct(Yie after_block_read en last(w2n hp)rv(proj1 Me)eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Max)))Run)as(next&Hn&Grow).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yao _ _(proj1 witness_accounts_key)(after_block_read,en) (proj1 Me) (proj2 witness_accounts_key)_ _ Run)as Gl.
assert(Lower:YxE dir records zones lo)by(destruct Floor as(Lo&Recs&Zones);split;[lia|split;[intros ad Member;specialize(Recs ad Member);lia|intros ad j p len Member Z;specialize(Zones ad j p len Member Z);lia]]).
assert(Keep:forall a,lo<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Low End;apply(YkW en last a rv(proj1 Me));[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At H Max End Nib);unfold lo in*;try assumption;lia. }
intros dest Pt;assert(dest=next)by(unfold Yn in Pt,Hn;rewrite Hn in Pt;now injection Pt);subst dest.
refine(YmmQ last hp next dir bound bound(proj1 Grow)(N.le_refl _)_).
refine(Ymn3 X origin en last hp registry R packet dir bound ks ns ord half Group AT Dom _(Steps hp H)).
intros b len a Part C;assert(Phys:Y6G en hp dir registry R ks ns ord half parts records zones b len)by(now left).
pose proof(Yeyv X origin en hp dir registry R ks ns ord half parts records zones packet lo prefix Group AT Dir Lower Xprefix EndPrefix b len Phys)as Lo.
destruct(YeyU X origin en hp dir registry R ks ns ord half parts records zones packet Group AT Dir b len Phys)as(_&_&End).
apply Keep;unfold YD in C;lia.
Qed.
End Qeqr.
Module Qeqs.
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
Import Qb86 QaD Qc7 Qb9 Qb5 Qas QeN QZ QT QU Qaw Qb3 Qan Qah Qht Qb6r QKz Qb8Q QbLX QZv QQ QHT Qc1 QSq Qac Qai Qb8a Qkt Qaf QJ QaU Qab QQS QB5 Qlq QY QN QOH Qat QG QaT Qae Qa9.
Open Scope N_scope.
  Import QcTj QeqO QeqX Qeqp Qeqq Qeqr.
Theorem YmnO(bound:N) (reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out block_lookup_tail s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->X(n2w 88)prefix ->lo<=88+prefix -> (forall h r,Yn s h ->YaB s h r ->Yl s bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->Ywo s dir buf tx reserve ->Yru s bs ->evaluate(block_lookup_tail,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->steps_now s dir bound ->steps_now t dir bound.
Proof.
intros owns D start Root At Nib lo L F I U P Xprefix Wide Cover Init Arg Slot Row Span InitialSep Run Cut Steps.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Full.
pose proof(path_mapped _ _ _ _ M Full)as Ms.
destruct(YqK block_lookup_tail s s t addr ret(reached_root _ _) (proj1 Ms)Arg Run)as[Eq|(en&fin&before&last&rv&Mark&Entry&In&Exec&Next&_&Visit&RunW&Exit)].
- exact(Ymn1 s t dir bound Eq Steps).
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
pose proof(YmnN bound reserve en fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first addr aw rv X Me Te Cov In SlotE RowE(scan_window_frame s en dir buf tx reserve Entry Span)(proj2(YJu s en bs Entry InitialSep))Exec(Ymn1 s en dir bound Entry Steps))as Paid.
apply(Ymn1 last t dir bound Exit).
exact(witness_steps bound reserve input ctxt s0 k before last lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret Y prefix D(reached_trans _ _ _ _ _ _ Root To)Nb L F I U P(Ext _ _ Xprefix)Wide(YHb fin before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y Next Reg)(scan_window_frame fin before dir buf tx reserve Next SpanM)RunW ltac:(lia) (Ymn1 fin before dir bound Next Paid)).
Qed.
Theorem YmnP(bound:N) (reserve:word 64->N->Prop)input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib ret(X:word 64->N->Prop)prefix:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out(Yq7 false)s ->FLOOKUP(globals s)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix -> (forall h r,Yn s h ->YaB s h r ->Yl s bs 72=Word(Yo r) ->forall b len,YV r b len ->X b len) -> (forall h r,Yn s h ->YaB s h r ->FLOOKUP(globals s)(Yag false)=Some(ValWord(Yo r)) ->forall b len,YV r b len ->X b len) ->Yd2 s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV X s dir packet) ->YbA s msg ->Ya s(strlit "addr")addr ->Yl s tx 16=Word aw ->YiB s aw addr ->Ya s(strlit "kb")buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->Ywo s dir buf tx reserve ->Yru s bs ->evaluate(Yq7 false,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->steps_now s dir bound ->steps_now t dir bound.
Proof.
intros owns D start Root At Nib lo L F I U P Buf Old EndPrefix Block Index Init Stable Arg Slot Row KB Low Hi Align Span InitialSep Run Cut Steps.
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
pose proof(YmnO bound reserve input ctxt s0 k out g m lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root(reached_trans _ _ _ _ _ _ At G)Ng L F I U P Old EndPrefix BlockG SgT Ga Sg Rg(scan_window_frame s g dir buf tx reserve En Span)(YJu s g bs En InitialSep)Read ltac:(lia) (Ymn1 s g dir bound En Steps))as Paid.
apply(Ymn1 z t dir bound Exit).
exact(YmnL bound start a z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ret Y packet M(Yaa _ _ _ D)(reached_trans _ _ _ _ _ _ Full A)B Low Hi Align Key(Ext _ _ Buf)IndexA(Y3j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RegA) (YmU m a msg After Sep)Alloc(Ymn1 m a dir bound After Paid)).
Qed.
End Qeqs.
Module Qeqt.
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
Import QVC Qb8L Qbok Qc4m Qb86 QaD Qb9 Q3o Qc4l Qev Qas QeN QZ QT QU Qb3 Qan Qah Qht Qb84 Qb6r Qb8Q QQ QHT Qc1 QSq Qac Qai Qb8a QJ QaU Qab QQS QcTi Qbv QB5 Qlq QY QMF QaJ QOH Qat QG QBD QaT Qa9.
Open Scope N_scope.
  Import QcTj QeqO QeqX Qeqo Qeqs.
Theorem YmnQ(bound:N) (reserve:word 64->N->Prop)input ctxt s0 k out x en t lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib ret(X:word 64->N->Prop)prefix:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u Y=>Yd2 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(YlV Y u dir packet) /\ Ywo u dir buf tx reserve/\Yru u bs/\load_table(memory u)tx 40=load_table(memory en)tx 40/\YrP en u in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out YbX x ->reached YbX x(Yh guestFn_idx_start_account)en ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YC QG.entry_call start lower ->YB QG.entry_call start lower -> (forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw) ->Yak x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->X buf 64 ->X(n2w 88)prefix ->lo<=88+prefix ->YBC en bs X ->Reg en X ->aligned 3 buf ->YbA en msg ->evaluate((Yh guestFn_idx_start_account),en)=(Some(panSem.Return ret),t) ->lower<=clock t ->steps_now en dir bound ->steps_now t dir bound.
Proof.
intros owns Reg D start Root Scan At KB Nib lo L F I Low Hi U P Capture Rx Xb Xp Wide Cov Initial Align Stable Run Cut Steps.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Scan)as Sx;pose proof(reached_trans _ _ _ _ _ _ Scan At)as Out.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sx At))as Me.
set(Pre:=fun a=>steps_now a dir bound/\ mark_step en a bs tx/\Reg a X/\(Yj7 en bs tx msg owns X ->Yj7 a bs tx msg owns X) /\YBC a bs X/\YbA a msg).
set(Post:=fun a:state 64 HostMemory.HostMemory=>steps_now a dir bound).
assert(RegFrame:forall u v Y,Yj v=Yj u ->Reg u Y ->Reg v Y).
{ intros u v Y E(T&Span&S&W&OrU);split;[exact(YHb u v _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y E T)|].
exact(conj(scan_window_frame u v dir buf tx reserve E Span)(conj(YJu u v bs E S)(conj(eq_trans(f_equal(fun z=>load_table(memory z)tx 40)E)W)(YFU en u v OrU(YCR u v E))))). }
assert(Fr:forall a b,Yj b=Yj a ->Pre a ->Pre b).
{ intros a b E(Paid&Hist&T&Cx&Mk&A);split;[exact(Ymn1 a b dir bound E Paid)|]. split;[exact(YEy en a b bs tx Hist(YJg a b bs tx E))|]. refine(conj(RegFrame a b X E T)(conj(fun Ce=>YUu a b bs tx msg owns X E(Cx Ce))(conj(Yeyy a b bs X E Mk)(YmU a b msg E A)))). }
assert(After:forall a b,Yj b=Yj a ->Post a ->Post b)by(intros a b E;exact(Ymn1 a b dir bound E)).
assert(Id:forall a:state 64 HostMemory.HostMemory,Yj(Yj a)=Yj a)by(intros[];reflexivity).
apply(After(Yj t)t(eq_sym(Id t))).
refine(YhTG false en buf Pre Post _ Me _ _ t ret KB(Fr en _(Id en)(conj Steps(conj(YJg en en bs tx eq_refl)(conj Initial(conj(fun Ce=>Ce)(conj Cov Stable))))))Run).
- intros a(Paid&_);exact Paid.
- intros p a b Piece Reach Key Ev Ta;pose proof(path_mapped _ _ _ _ Me Reach)as Ma.
split;[exact(proj1(YKo a b buf p Piece(proj1 Ma)Key ltac:(pose proof(w2n_lt tx);lia)Ev))|].
apply(Fr b _(Id b));destruct(Fr(Yj a)a(eq_sym(Id a))Ta)as(Paid&Hist& (Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
destruct(YiRP reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev)as(Ib&Origin&SpanB&WB).
pose proof(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)as Ta0.
pose proof(YhTH a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev)as Adv.
pose proof(Adv X Ca)as Cb.
assert(SepB:Yru b bs).
{ apply(Yezw a b bs Origin);[|exact(Y67 b bs tx msg fence first owns(proj1 Ib))|exact SepA].
intros h r P0 R0 S0 W CW;exact(Adv W CW h r P0 R0 S0). }
assert(Rb:Reg b X)by(exact(conj Ib(conj SpanB(conj SepB(conj(eq_trans WB WA)(YFU en a b OrA Origin)))))).
split;[exact(YmnK bound reserve a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi Xb Ca Ra SpanA Ev Paid)|].
split;[exact(YEy en a b bs tx Hist(YiRO a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi Ta0 Ev))|].
refine(conj Rb(conj _(conj Cb(Yeyx a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first Piece Ma Key Low Hi(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Sa Ev)))).
intro Ce;exact(YezN a b p bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first X Piece Ma Key Low Hi(YdV a _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra)Ev(Trk Ce)).
- intros a b v Reach Key Ta Ev.
destruct(Yh0F start x en a bs pl rows n bo arr tx log buf msg fence first packet stop M Sx At Reach Capture Rx(proj1(proj1 Initial))KB Hi)as(addr&aw&Arg&Slot&Row).
pose proof(reached_trans _ _ _ _ _ _ Out Reach)as OA.
assert(Na:FLOOKUP(globals a)YaF=Some(ValWord nib))by(rewrite(YiY input ctxt s0 k out a _ D Root OA),<-(YiY input ctxt s0 k out en _ D Root Out);exact Nib).
change(reached(Yh guestFn_idx_start_account)en(Yq7 false)a)in Reach;pose proof(YaP _ _ _ _ Reach)as Time;rewrite Run,Ev in Time;cbn[snd]in Time.
apply(After b _(Id b));destruct(Fr(Yj a)a(eq_sym(Id a))Ta)as(Paid&Hist& (Ra&SpanA&SepA&WA&OrA) &Trk&Ca&Sa).
exact(YmnP bound reserve input ctxt s0 k out a b lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop addr aw nib v X prefix D Root OA Na L F I U P Xb Xp Wide(fun h r H R S=>Ca h r H R(or_introl S))(fun h r H R N=>Ca h r H R(or_intror N))Ra Sa Arg Slot Row Key Low Hi Align SpanA SepA Ev ltac:(lia)Paid).
Qed.
End Qeqt.
Module Qequ.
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
Import QaD Qb9 Qev Qas QeN Qr5 QT Qb3 Qan Qah Qht QzC Qb6r Qc4Y QQ Qba Qc1 Qac Qai QJ Qab QB5 Qlq QY QaR Q7I Qat SiteTracker QG Qaz QvS QBD QaT Qcv QbU.
Import Qef QmZ.
Open Scope N_scope.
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
Import QaD Qb9 Qev Qas QeN QT Qb3 Qan Qah Qht QzC Qb6r QQ Qba Qc1 Qai QJ Qab QGf Qlq QY Q7I Qat QG Qaz QvS QaT Qcv QbU.
Open Scope N_scope.
Local Abbreviation scan_loop:=(While outer_guard YbX).
  Import Qcey QeqO QeqX Qeqm Qeqn Qeqt.
Theorem YmnR(bound:N) (reserve:word 64->N->Prop)input ctxt s0 k out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(wanted:word 64->Prop)(seed:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in let Inv:=fun u=>(Tables u/\YbA u msg) /\YnD b u tx/\forall a,wanted a ->memory u a=memory b a in let InvX:=fun(x u:state 64 HostMemory.HostMemory)=>(Tables u/\YbA u msg) /\YnD x u tx/\forall a,wanted a ->memory u a=memory x a in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->reached Ybb b scan_loop first_head ->Yj first_head=Yj b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock z ->steps_now b dir bound ->evaluate(scan_loop,first_head)=(None,z) ->steps_now z dir bound.
Proof.
intros owns Reg Tables Inv InvX D start Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Start KB NB lo L F I Before Hi Align Stable Words U P Cut Steps Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(proj2(Yilz reserve input ctxt s0 k out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed(fun u=>steps_now u dir bound)D Base Root Sys Build Visit Entry KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Start KB NB L F I Before Hi Align Stable Words U P Cut(fun u v=>Ymn1 u v dir bound)_ _ _ Steps Run)).
- intros x Scan Capture(X0&_&Initial&_)_ _ u last f vs cmd ls rt rv Tg Look At Ev(((X&_& (R&_) & (_&_&_&_&Coverage)) &_) &Dsc&_)_ Paid.
pose proof(YdV x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Initial))as Tx.
exact(YmnJ bound start en b x u last bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)f vs cmd ls rt rv X M Base(reached_trans _ _ _ _ _ _ Root Sys)Tg Look Build Scan At Ev Msg R(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tx))Capture Dsc Coverage Paid).
- intros x Scan Capture Init Key Nib caller ls fin rv u At Ev Time Pre Post Paid.
destruct Init as(X0&Inc0&Initial&Mark0);pose proof(YdV x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Initial))as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Scan))as ToScan.
pose proof(reached_trans _ _ _ _ _ _ Root ToScan)as Sx.
pose proof(YhSz start x u(proj1 M)Sx At)as Fr.
assert(Ku:FLOOKUP(globals u)Ybm=Some(ValWord buf))by(change(FLOOKUP(globals(Yj u))Ybm=Some(ValWord buf));now rewrite Fr).
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nib))by(change(FLOOKUP(globals(Yj u))YaF=Some(ValWord nib));now rewrite Fr).
destruct(YIY reserve x u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X0 Fr Initial)as(Input&Span&Apart&ReadFloor&CovIx).
destruct(Yvh x u bs tx buf arr msg owns X0 Fr Mark0)as(MkX&Xb&Xp&IndexCov&LookupCov).
set(prefix:=w2n arr+128-88);assert(Wide:lo<=88+prefix)by(unfold prefix;lia).
destruct Pre as((_&StableA) &_).
apply(Ymn1 fin _ dir bound);[destruct fin;reflexivity|].
exact(YmnQ bound reserve input ctxt s0 k out x u fin lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop nib rv X0 prefix D Root ToScan At Ku Nu L F I Before Hi U P Capture(YpV x _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Init))Xb Xp Wide IndexCov(conj Input(conj Span(conj Apart(conj eq_refl(YCR u u eq_refl)))))Align(YmU(Yj caller)u msg eq_refl StableA)Ev Time(Ymn1(Yj caller)u dir bound eq_refl Paid)).
- intros x Scan Capture Init Key Nib caller ls fin rv u At Ev Pre Post Paid.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Scan))as ToScan.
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
apply(Ymn1 fin _ dir bound);[destruct fin;reflexivity|].
exact(code_steps bound u fin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first rv X Mu Sk Ord Low(proj1 Cover)(proj2 Cover)Strong Ev(Ymn1(Yj caller)u dir bound eq_refl Paid)).
Qed.
End Qequ.
Module Qeqv.
Import QJ9 QtP QB0 Qzj QZ Qaa Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qhr Qag Qaf QY QH0.
Import QUQ QWk.
Import QmO QdO QEc QtP.
Import Qaa Qb9 Qc1 QbR QpH Qd3 QQj QCc QuJ Qcv QbU QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qzj QV2 Qyq Qa9 QcC QJ9 Qla QKs QTs QB0 QaD Qev Qas QeN QT Qb3 Qan Qht QzC Qba QnJ Qai QJ Qab QGa QaR QN Qau QG Qaz QvS Qr3 QfA QdZ QGf QcF Qat QZ QaT QU QWD Qbh QeK QSq Qd4.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QVQ Qd2v Qd38 Qcnd Qcnc.
  Import Qd3J QdIq QdgW QdgT QdgU.
Import QepN Qepq Qepr Qaa.
Definition band_kept {F}(start mid y:state 64 F):Prop:=forall ws tab,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->memory mid(ws+n2w 32)%w=Word tab ->forall a,Ymli start tab a ->memory y a=memory mid a.
Import Qeqd Qeqe QeqO QeqI.
Theorem YmnS(idx:word 64)input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in let reserve:=fun p k=>YdL(Ydx arr)item p k \/Q p k in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock mid ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya1 start ws ->YbF b msg ->Yj b=Yj en ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Yay en ws item ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->96<=w2n stop-w2n packet ->Ym6 tailfin en tx packet ->YBc item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,mid) ->reached Ybb b Ybf mid ->let High:=YdL(Ydx arr)item in Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) -> (forall c len,Q c len ->24<=len/\YLK arr buf tx packet msg c len) ->Yau Q item -> (forall p k,seed p k ->forall c len,Q c len ->YU c len p k) -> (forall c len,Q c len ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->FLOOKUP(globals b)(strlit "bal_index")=Some(ValWord idx) ->steps_now mid dir(w2n idx) ->w2n idx<=8191 -> (forall q y,List.In q YtO ->reached Ybf mid q y ->lower<=clock y ->YmmX y) /\ (forall last rv,evaluate(Ybf,mid)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall d,FLOOKUP(globals last)(strlit "bal_accounts")=Some(ValWord d) ->steps_now last d(w2n idx)).
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed Bal Steps Limit.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_&_&chosen&_&_&_&_&Parts&_).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(YkNc input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)as(Transport&StableB&_&SepMid&_&Link&Carry&Tx&KeepBlock&_&_&_&X&Ext&RegX&WorkX&h0&outer&sources&hp&old&fresh&warm&Ptr&Dir&Rows&Peer&Floor&Pair&Look&Sep&Directory&Use&MidData&_&_&Payload).
destruct Use as(Above&SeedOf&Use);pose proof(proj1 Use)as SrcUse;destruct Use as((_&Rt&_) &WarmMid&_&RowX).
assert(InFence:forall p k,Yc9 sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_&_&_&_&_&_&_&_&_&FM&_).
intros p k(r&J&W&Part);pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_&_&_&_&_&Bind&_).
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yaf _ _(proj1 ws_pointer_after_init)Ybb b _ _(YN _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yj b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof(YdV mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->Yjo b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(Transport c len(YjjE bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Yc9 sources)in*.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p/\w2n p+k<=w2n h0).
{ intros p k(r&J&W&Part);destruct(Rows r J W)as((Base0&Key0&Wide0&Cont) &_).
pose proof(Ymk tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(YcE tailfin h0(Yo r) (Yaw r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:Y7 mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YHp mid bs tx msg fence first owns Q Src _ _).
- exact(Yiy2 mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(YeA mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:Ydp mid dir(Ymo Both)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
apply(Ys9 mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(Yiy1 b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1&Hi1).
exact(YiyQ b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
assert(NibOrigin:FLOOKUP(globals(YcC start))YaF=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build)))_);exact Nib. }
set(tab:=Yo item).
pose proof MidData as(PW0& (l0&h1&_&tab0&bound0&kinds0&live0&child0&Tab0&Fit0&_) & (_&Slot0) &_&Older0&_).
unfold Yl in Slot0;rewrite Tab0 in Slot0;injection Slot0 as ->.
change(memory mid(ws+n2w 32)%w=Word tab)in Tab0.
assert(Stop0:w2n tab+88<=w2n bs)by exact Fit0.
assert(Want:Ymli start tab(ws+n2w 32)%w).
{ assert(A32:w2n(ws+n2w 32)%w=w2n ws+32)by(apply Yq;pose proof(w2n_lt bs);lia).
unfold Ymli,tab;split;[lia|split;[lia|]];intros nd N0;specialize(Input nd N0);lia. }
assert(WordsAll:forall a,Ymli start tab a ->Yew owns lo bs arr buf a).
{ intros a(U0&L0&Ni);specialize(Ni nib NibOrigin).
assert(B88:88<=w2n a)by(change(w2n YG)with 2701132496 in L0;lia).
unfold Yew,lo;split;[lia|split;[assumption|split;[left;lia|split;[left;lia|]]]].
exists(n2w 88),(w2n bs+80-88);split.
- left;left;left;right;right;right;right;right;split;reflexivity.
- unfold YD;change(w2n(n2w 88:word 64))with 88;lia. }
assert(KeyMid:FLOOKUP(globals mid)Ybm=Some(ValWord buf)).
{ rewrite(proj2(Yaf _ _(proj1 builder_key_checks)Ybb b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Ya1 start w).
{ intros w Now;rewrite Name in Now;injection Now as<-;exact Work. }
unshelve epose proof(Ymn8 idx input ctxt s0 fuel out mid ws tab b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both D Root(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)WarmMid Space Name Tab0 Want _ _(YmnB b mid idx CodeB Bal Site)Steps Limit)as Loop.
{ intros p k[J|(r&Ir&Wd&Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_&_& (_&Slot) &_&_& (top&Rd) &_).
pose proof Now as(_&_& (_&Slot') &_&_& (top' &Rd') &_).
apply(Yba mid top' top actual item(YaQ mid top' actual Rd') (YaQ mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_&_&_&_&_&_&_&_&TxF&FenceM&_).
refine(Yjjy mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0&Hi0&Buf0&Gap).
destruct J as[J|J].
+pose proof(Gap p k(or_intror J))as G;unfold YU in*;tauto.
+pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+exact(proj2(Each p k J)).
+pose proof(proj1(SrcSpan p k J));apply YjjB;lia. }
exact Loop.
Qed.
End Qeqv.
Module Qeqw.
Import QJ9 QtP QB0 Qzj Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QUQ QWk.
Import QmO QdO QEc QtP.
Import Qb9 Qc1 QbR QpH Qd3 QQj QCc QuJ Qcv QbU QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH QAW Qzj QV2 Qyq Qa9 QJ9 QKs QTs QB0 QaD Qev Qas QeN QT Qb3 Qan Qht QzC Qba QnJ Qai QJ Qab QGa QN Qau QG Qaz QvS QfA QdZ QGf Qat QaT QU QWD.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QVQ Qd2v Qd38 Qcnd Qcnc.
  Import Qd3J QdIq QdgW QdgT QdgU.
Import QepN Qepq Qepr.
Definition band_kept {F}(start mid y:state 64 F):Prop:=forall ws tab,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws) ->memory mid(ws+n2w 32)%w=Word tab ->forall a,Ymli start tab a ->memory y a=memory mid a.
Import Qeqd QeqO QeqI Qequ Qeqv.
Theorem YmnT(idx:word 64)input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):let retained:=fun p k=>seed p k \/Q p k in let reserve:=fun p k=>YdL(Ydx arr)item p k \/Q p k in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YoQ reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->Tables b ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock mid ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya1 start ws ->YbF b msg ->Yj b=Yj en ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Yay en ws item ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->96<=w2n stop-w2n packet ->Ym6 tailfin en tx packet ->YBc item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,mid) ->reached Ybb b Ybf mid ->let High:=YdL(Ydx arr)item in Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) -> (forall c len,Q c len ->24<=len/\YLK arr buf tx packet msg c len) ->Yau Q item -> (forall p k,seed p k ->forall c len,Q c len ->YU c len p k) -> (forall c len,Q c len ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->FLOOKUP(globals b)(strlit "bal_index")=Some(ValWord idx) ->steps_now b dir(w2n idx) ->w2n idx<=8191 -> (forall q y,List.In q YtO ->reached Ybf mid q y ->lower<=clock y ->YmmX y) /\ (forall last rv,evaluate(Ybf,mid)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall d,FLOOKUP(globals last)(strlit "bal_accounts")=Some(ValWord d) ->steps_now last d(w2n idx)).
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed Bal Steps Limit.
pose proof(YmnR(w2n idx)reserve input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib(fun _=>False)retained D Base Root Sys Build AV AE KeyDir DirBuf Ord Low PL BO BOend(fun _ e=>False_ind _ e)(fun _ e=>False_ind _ e)Msg Init KB Nib L F I Before Hi Align Stable(fun _ e=>False_ind _ e)U P Cut Steps AL)as MidSteps.
exact(YmnS idx input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site Input Sponge DirFloor Words Each ItemQ SeedGap Seed Bal MidSteps Limit).
Qed.
End Qeqw.
Module Qeqx.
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
Import QN QT Qbe Qf0 Qab QaQ Qae.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import Base.
Import Qay QbM QaP.
Import IRPreSettled Q83 QdVU.
Import Qm0 Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qab.
Import lemmas.
Import Q0l Qa9 Qat Qae QdVY Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import QeN Qat.
Import SiteTracker Qjy.
Import QdVY Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qeon QeqC Qeq9.
Open Scope N_scope.
Import QeqG Qau Qae QeqH Qq5 Qcps QIe QaQ.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem YmnU(s t:S)bs arr hp hp' dir top:Yn s hp ->w2n hp<=w2n hp' ->memaddrs t=memaddrs s ->Yj7j s t hp bs arr ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->YMk s bs arr ->YsV s hp dir top ->YsV t hp' dir top.
Proof.
intros H Later Dom Frame Bal(ws&item&buf&last&hp0&dir0&origin&packet&registry&regions&records&zones&X&_&_&_&Saved&_)Steps.
destruct Saved as(ws0&pl0&msg0&Group&Accounts&_&_&X88&BalS&GrowS&DomS&_&KeptS).
rewrite Bal in BalS;injection BalS as<-.
pose proof(GrowS hp H)as Hp0.
pose proof(YmmW X origin last s hp0 hp registry regions packet dir top Group Accounts DomS KeptS Hp0 Steps)as Old.
refine(YmmQ t hp0 hp' dir top top ltac:(lia)(N.le_refl _)(YmmV X origin last t hp0 registry regions packet dir top Group Accounts(eq_trans Dom DomS)_ Old)).
intros c l a J W;rewrite<-(KeptS c l a J W).
destruct(YTw X origin last hp0 registry regions packet dir Group Accounts c l J)as(L1&L2&L3&L4).
pose proof(L4 _ _ X88)as Ap;unfold YU in Ap;change(w2n(n2w 88:word 64))with 88 in Ap.
unfold YD in W;apply Frame;lia.
Qed.
End Qeqx.
Module Qeqy.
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
Import QN QT Qbe Qf0 Qab QaQ Qae.
Import panSem.
Import panProps.
Import QT QN QbM Qay.
Import SourceSemantics.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qcg QAf.
Import List.
Import Base.
Import Qay QbM QaP.
Import IRPreSettled Q83 QdVU.
Import Qm0 Qcg.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QqU QtM Qab QlC.
Import lemmas.
Import Q0l Qa9 Qat Qae QdVY Qcg Q83 QdVU QdVZ QdVb.
Import extra.
Import QeN Qat.
Import QqU SiteTracker Qjy.
Import QdVY Qcg Q83 QdVU.
Import extra.
Import QdVc.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import Qeon QeqC Qeq9.
Open Scope N_scope.
Import QeqG QtM QlC Qae QeqH Qq5 Qcps QIe QaQ Qeqx QA2 QCD QUM Qcj8.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
    Theorem YmnV(sys b:S)bs arr prev hp0 registry regions P hp hp' dir top:Yixl sys bs arr prev hp0 registry regions P ->Ycf P sys b ->Yn sys hp ->w2n hp<=w2n hp' ->memaddrs b=memaddrs sys ->FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir) ->YsV sys hp dir top ->YsV b hp' dir top.
Proof.
intros(last&dir0&origin&packet&records&zones&X&Saved&Eq&_)Keep H Later Dom Bal Steps.
destruct Saved as(ws0&pl0&msg0&Group&Accounts&_&_&_&BalS&GrowS&DomS&_&KeptS).
rewrite Bal in BalS;injection BalS as<-.
pose proof(GrowS hp H)as Hp0.
pose proof(YmmW X origin last sys hp0 hp registry regions packet dir top Group Accounts DomS KeptS Hp0 Steps)as Old.
refine(YmmQ b hp0 hp' dir top top ltac:(lia)(N.le_refl _)(YmmV X origin last b hp0 registry regions packet dir top Group Accounts(eq_trans Dom DomS)_ Old)).
intros c l a J W;rewrite<-(KeptS c l a J W);refine(Keep c l a _ W);first[rewrite Eq;exact J|rewrite<-Eq;exact J].
Qed.
    Theorem YmnW(X:word 64->N->Prop)(origin last en z finish sys:S)hp h rows R packet acc top:Yd6 X origin last hp rows R packet ->YgV last hp acc rows R X ->Yj en=Yj last ->Ycf(Ynj last hp acc rows R X)en z ->Yj sys=Yj finish ->w2n hp<=w2n h ->memaddrs sys=memaddrs last -> (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory finish a=memory z a) ->YsV last hp acc top ->YsV sys h acc top.
Proof.
intros Group Acc Fr Keep Fs Le Dom Mark Steps.
refine(YmmQ sys hp h acc top top Le(N.le_refl _)(YmmV X origin last sys hp rows R packet acc top Group Acc Dom _ Steps)).
exact(Yisz X origin last en z finish sys hp rows R packet acc h Group Acc Fr Keep Fs Le Mark).
Qed.
End Qeqy.
Module Qeqz.
Import QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qag QBZ.
Import QUQ QWk.
Import QdO QEc.
Import Qb9 QbR QpH QQj QWc QPv QKQ QmH QBj QlO QVm QUK QBs QqH Qlq QAW QV2 Qa9.
Import QKs QTs.
Import Qas QVt QeN Qan QH9 Qht Qai QGa QG Qat QaT Qae QWD QN QT Qaf QJ QaQ Qcv QbU Qap QY Qab Qef QSw Qcn3 Q8k Qcn2 Qla Qcn4 QmO QlT QA2 QR3 Qtx QH0 QfA Q7a QGg QGs QqO Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import Qb9 Qas QeN QT Qan QH9 Qht Qai QJ QbR Qab QpH QqH QPv QBj QGa QQj QKQ QBs Qlq QN Qat QG QAW Qcv QbU Qae QG2 QHj Qyp QaX.
Import extra.
Import QWc QmH QlO QVm QUK QV2 Qa9 QKs QBZ QdO.
Import QEc QUQ QTs QWk QVt QaT QVg Qsj Qhv QqH Qag Qaf QY Qab Qae Qat Qlq QH1 QEL Qcox Q7Z QWD QKQ QCD QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QeN QepN Qo3 Qcnv QdJ8 Qcv.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QdgT QdgU Qeps Qepq Qept Qeqw QeqO QeqI Qeqy.
Theorem YmnX(idx:word 64)input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,z) ->lower<=clock z ->reached Ybb b Ybf z ->Y8b start sys out en packet bs pl rows n bo arr ->FLOOKUP(globals b)(strlit "bal_index")=Some(ValWord idx) ->w2n idx<=8191 -> (forall d,FLOOKUP(globals b)(strlit "bal_accounts")=Some(ValWord d) ->steps_now b d(w2n idx)) -> (forall q y,List.In q YtO ->reached Ybf z q y ->lower<=clock y ->YmmX y) /\ (forall last rv,evaluate(Ybf,z)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall d,FLOOKUP(globals last)(strlit "bal_accounts")=Some(ValWord d) ->steps_now last d(w2n idx)).
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site(tx&log&buf&cell&dir&floor&stop&msg&fence&first&nib&tailfin&prev&v&Facts).
cbv zeta in Facts.
destruct Facts as(Cache0&KeyDir&DirBuf&Ord&Low&PL&BO&BOend&Msg&KB&NB&L&F&I&Before&Hi&Align&BoArr88&ArrBuf&ArrFloor&Order&TxPacket&PacketStop&Entry&Bands&Cache&SourcePub&Limits&Published&Iterator&OldCache&Move&Limit&Old&PLName&FitPacket&Key&InputOrder&Sponge&DirFloor&Words&Builder).
destruct(Builder b Build Frame)as(Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
intros Bal Upper OldSteps.
pose proof Init as(_&_& ((_&_&_&_&_&_&_&_&_& (_&Tab&_) &_) &_) &_).
pose proof(OldSteps dir Tab)as BuilderSteps.
exact(YmnT idx input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end)Bal BuilderSteps Upper).
Qed.
End Qeqz.
Module Qer0.
Import Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP Qaa Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QUQ QWk Qcr.
Import QdO QEc.
Import Qb9 Qc1 QpH QQj QCc QWc QPv QKQ QmH QBj QcD QlO QVm QUK QBs QqH Qlq QAW Qb5 QOH QV2 Qa9.
Import QKs QTs.
Import QaD Qev Qas QeN Qb3 Qan Qht QzC Qba Qai QG Qaz QdZ Qat QaT Qae QWD QN QT QJ QaQ Qcv QbU Qap QY Qab Qef QeF Qcml Qcb QaI Qcn3 Q8k Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 Qaa QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx Qti Qcnd Qcne QFF Qq5 QtP QVQ QJ9 Qau.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaD QcD Qb9 Qb5 Qev Qas QeN QT Qb3 Qan Qht QzC Qba Qc1 Qai QJ Qab QpH QqH QPv QBj QQj QKQ QBs QCc Qlq QN Qat QG Qaz QAW Qcv QbU Qae QdZ QG2 QHj QaX.
Import extra.
Import QWc QmH QlO QVm QUK QOH QV2 Qa9 QKs QdO Qcr.
Import QEc QUQ QTs QWk QaT QVg Qsj Qe5 QqH QtW QY Qab Qae Qat Qb5 Qlq QeF QH1 QEL Qcox Q7Z QWD QKQ QCD QUM.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
  Import QeN QepN QdgT QdgU Qeps Qepq QSq Qc1.
Definition band_entry {F}(z y:state 64 F):Prop:=ordered_entry y/\ (forall ws tab,FLOOKUP(globals z)(strlit "ws")=Some(ValWord ws) ->memory z(ws+n2w 32)%w=Word tab ->forall a,w2n a+8<=w2n tab ->w2n YG<=w2n a -> (forall nib,FLOOKUP(globals z)YaF=Some(ValWord nib) ->w2n nib+64<=w2n a) ->memory y a=memory z a).
Import Qeqw QeqO QeqI Qeqy.
Theorem YmnY(idx:word 64)packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae sys ->reached Yae sys YaY en ->reached YaY en Ybb b ->Yj b=Yj en ->reached Ybb b(While outer_guard YbX)first_head ->Yj first_head=Yj b ->evaluate(While outer_guard YbX,first_head)=(None,z) ->lower<=clock z ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbR sys bo arr pl rows n bs cell) -> (forall out,reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->YjXT packet sys out en b bs pl rows n bo arr) ->YdM start en bs arr ->reached Ybb b Ybf z ->FLOOKUP(globals b)(strlit "bal_index")=Some(ValWord idx) ->w2n idx<=8191 -> (forall d,FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord d) ->steps_now sys d(w2n idx)) -> (forall q y,List.In q YtO ->reached Ybf z q y ->lower<=clock y ->YmmX y) /\ (forall last rv,evaluate(Ybf,z)=(Some(panSem.Return rv),last) ->lower<=clock last ->forall d,FLOOKUP(globals last)(strlit "bal_accounts")=Some(ValWord d) ->steps_now last d(w2n idx)).
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YAq start en(proj1 M)R)as(out&Root&Sys).
pose proof Cached as(_&ws&_&_&Work& (W&_) &_).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top);lia. }
destruct(Y27 start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp&item&PtE&WC0&Seed0).
assert(Ptr:Yn b hp)by(change(Yn(Yj b)hp);rewrite Frame;exact PtE).
assert(WC:YbY b hp ws item)by(change(YbY(Yj b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)as(tx&log&buf&cell&dir&floor&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(Yas _ _ _ _ ToEn);pose proof(Yas _ _ _ _ Build);pose proof(Yas _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(Y4H start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Y2v ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YDD _ _ _ Code Route key J).
exact(YDD _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yj en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Y32 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(Y6K start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybm=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybm=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(Y6z sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YU c l p k)by(intros c l[]).
pose proof(Y8E sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX Q Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yaj bs tx)by(unfold Yaj;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Ym6 tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(YUK tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Y6A sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yj en)top);rewrite<-Frame;exact Htop. }
destruct(YZr sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(YTP sys b(Yyw sys en b AcOrigin(YAG en b Frame))Origin Pair0)as Pair.
destruct(Y2o sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->Ydp b dir(Yij c l))by(intros c l[]).
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:Yay en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Ypm en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yay b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
destruct(YIs item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed&Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p/\24<=k/\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(YLB sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0 Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YQV sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
intros Bal Upper OldSteps.
assert(BuilderSteps:steps_now b dir(w2n idx)).
{ intros h Heap.
assert(h=top)by(unfold Yn in Heap,Htop;rewrite Htop in Heap;now injection Heap);subst h.
exact(YmnV sys b bs arr prev heap0 savedRows savedRegions Private hcat top dir(w2n idx)Saved PrivateKeep Hcat(N.le_trans _ _ _(Limit hcat Hcat)TopTx)Dom DirName(OldSteps dir DirName hcat Hcat)). }
exact(YmnT idx input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site NibOrder Sponge ltac:(lia)Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end)Bal BuilderSteps Upper).
Qed.
End Qer0.
Module Qer1.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeN Qd7 Qav Qab QbX QU QN QT Qaf QJ.
Import QbU Qak Qmm Qev Qag QazB Qc0 Qbs Qda.
Import panProps.
Import lemmas.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YmnZ f:=Yht f&&negb(bool_decide(f=strlit "process_transaction")).
Definition incorporation:=Qd7.invokes_name(strlit "incorporate_tx_into_block").
Example checked_index:forallb(Qag.entry_ok(strlit "bal_index")YmnZ)(functions guestAst)=true/\ keeps_key(strlit "bal_index")YmnZ Y94=true/\ forallb(YaD incorporation YeWj)(functions guestAst)=true/\ excludes_site incorporation YeWj YbEO=true/\ excludes_site incorporation YeWj YbEP=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ymna {F}(s t:state 64 F)a b:code s=Yi ->excludes_site incorporation YeWj a=true ->reached(Seq a b)s YaY t ->exists u,evaluate(a,s)=(None,u) /\reached b u YaY t.
Proof.
intros C Ex Path.
destruct(Ya3 _ _ _ _ Path)as[(Bad&_)|(q&u&E&Next)];[discriminate Bad|].
inversion E;subst.
- pose proof(YaR incorporation YeWj(proj1(proj2(proj2 checked_index)))_ _ _ _ C Ex Next)as Bad;discriminate Bad.
- exists u;auto.
Qed.
Theorem Ymnb {F}(s t:state 64 F)i:code s=Yi ->Ya s(strlit "index")i ->reached Yae s YaY t ->FLOOKUP(globals t)(strlit "bal_index")=Some(ValWord(i+n2w 1)%w).
Proof.
intros C Name Path;rewrite YavH in Path.
destruct checked_index as(Close&Rest&_&Fresh&Assign).
destruct(Ymna _ _ _ _ C Fresh Path)as(u&Run&Mid).
assert(Cu:code u=Yi)by(exact(YN _ _ C _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ Y94 _ _ Run)))).
destruct(Ymna _ _ _ _ Cu Assign Mid)as(v&Write&PathV).
assert(Cv:code v=Yi)by(exact(YN _ _ Cu _ _(reached_child _ _ _ _ _ _(reached_root _ _)(seq_right_run _ Y94 _ _ Write)))).
rewrite(proj2(Yaf _ _ Close _ _ _ _ Cv Rest PathV)).
assert(N:FLOOKUP(locals u)(strlit "index")=Some(ValWord i))by(exact(eq_trans(YeO(strlit "index")(YbEO,s)eq_refl _ _ Run(or_introl eq_refl))Name)).
unfold YbEP in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
assert(V:eval u(Op asm.Add[loc "index";Const(n2w 1)])=Some(ValWord(i+n2w 1)%w))by(cbn[loc eval extra.OPT_MMAP];rewrite N;reflexivity).
rewrite V in Write.
repeat match type of Write with context[if ?b then _ else _]=>destruct b eqn:? in Write;try discriminate Write end.
injection Write as<-;change(FLOOKUP((globals u|+ (strlit "bal_index",ValWord(i+n2w 1)%w))) (strlit "bal_index")=Some(ValWord(i+n2w 1)%w));rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
End Qer1.
Module Qer2.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ QY Qah Qaw Qai Qak Qem QaI QeN Qfl Qso Qwq QsZ QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT QU Qqh Qai QeF Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QepN QdgT Qept.
  Import words.
Import finite_map.
Import QU Qer0 Qer1 QeqO QeqI QeqH.
Theorem Ymnc input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YkMx start lower ->forall sys(z:S) (i:N),Ya sys(strlit "index")(n2w i) ->i<=8190 -> (forall d,FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord d) ->steps_now sys d i) ->reached QG.entry_call start Yae sys ->reached Yae sys Ybf z ->lower+1<=clock z -> (forall q y,List.In q YtO ->reached Ybf z q y ->lower+1<=clock y ->YmmX y) /\ (forall last rv,evaluate(Ybf,z)=(Some(panSem.Return rv),last) ->lower+1<=clock last ->forall d,FLOOKUP(globals last)(strlit "bal_accounts")=Some(ValWord d) ->steps_now last d(i+1)).
Proof.
intros D start U P Scans sys z i Name Small Prior Root At Tz.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as Base.
destruct(YkvI sys z(YN _ _(proj1 M)_ _ Root)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3;pose proof(Yas _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YvL input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdM start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YAq start inc(proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o&Init&To).
refine(Y1p start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YJ4 out start sys o inc inc bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
pose proof(Ymnb sys inc _(YN _ _(proj1 M)_ _ Root)Name Route)as Bal.
assert(G:globals b=globals inc)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
rewrite<- G in Bal.
assert(I:w2n((n2w i:word 64)+n2w 1)%w=i+1).
{ unfold word_add;rewrite !w2n_n2w;change(dimword 64)with 18446744073709551616;rewrite(N.mod_small i)by lia;rewrite(N.mod_small 1)by lia;apply N.mod_small;lia. }
rewrite<-I.
refine(Qer0.YmnY((n2w i:word 64)+n2w 1)%w out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat)_ Before Tail Bal ltac:(lia)_).
{ intros o Init To;exact(YJ4 out start sys o inc b bo arr pl rows n bs cell M(Yaa _ _ _ D)Root State Places Init Route Selected(YjXY out sys inc b bs pl rows n bo arr Frame Work)). }
intros dir Look heapA H;exact(YmmQ sys heapA heapA dir i(w2n((n2w i:word 64)+n2w 1)%w) (N.le_refl _)ltac:(lia) (Prior dir Look heapA H)).
Qed.
Theorem Ymnd input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YkMx start lower ->forall sys(z:S) (i:N),Ya sys(strlit "index")(n2w i) ->i<=8190 -> (forall d,FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord d) ->steps_now sys d i) ->reached QG.entry_call start Yae sys ->reached Yae sys Ybf z ->forall q y,List.In q YtO ->reached Ybf z q y ->lower+1<=clock y ->YmmX y.
Proof.
intros D start U P Scans sys z i Name Small Prior Root At q y Q Ry Ty.
assert(Tz:lower+1<=clock z)by(pose proof(Yas _ _ _ _ Ry);lia).
exact(proj1(Ymnc input ctxt s0 k lower D U P Scans sys z i Name Small Prior Root At Tz)q y Q Ry Ty).
Qed.
End Qer2.
Module Qer3.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaC Qax QQ QaQ Qad Qae QJ Qaf QY QG QaS QaT Qce Qaq QbH Qav Qmo Qlc Qf7 QbY Qcc Qfd Qar QaF1 QiF Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaM Qdc QdD Qqp QdJa Qdqn QiZ Qe3.
Definition hot(p:prog 64):=match p with|DecCall k _ f _ _=> (bool_decide(k=strlit "te") &&bool_decide(f=strlit "te_new")) || (bool_decide(k=strlit "m") &&bool_decide(f=strlit "msg_new")) || ((bool_decide(k=strlit "aa") ||bool_decide(k=strlit "ak")) &&bool_decide(f=strlit "htab_new")) |_=>false end.
Lemma hot_tables:forallb(YaD hot Ynx)(functions guestAst)=true/\ forallb(YaD hot Ykd)(functions guestAst)=true/\ excludes_site hot Ykd YgO=true/\ forallb(YaD hot writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Rows.
Context {F:Type}(start:state 64 F).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis P:YB QG.entry_call start 0.
Lemma next_hot p(s t:state 64 F)h ret q:check_marks[]p=true ->Yg8 p=true ->excludes_site Ynb Yno p=true ->prefix_target hot[]p=Some q ->hot q=true ->reached QG.entry_call start p s ->heap_at s h ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last ptr,reached QG.entry_call start q u/\ heap_at u ptr/\ w2n h<=w2n ptr/\ evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Marks Pure No Cut Target At(H&Al&Low&High)E.
destruct(YldD _ _ _ Cut _ _ _ _ _(reached_root p s)E)as(u&last&Visit&Run&G).
assert(C:code s=Yi)by exact(YN _ _(proj1 M)_ _ At).
set(low:=w2n h).
assert(Init:YaJ low(globals s))by exact(ex_intro _ h(conj H(conj(N.le_refl _)High))).
assert(NoInit:forall q y args,reached p s q y ->YJ q(strlit "mem_init")args ->False).
{ intros q0 y args Visit0 Here;destruct permanent_sponge_checks as(Closed&_).
pose proof(YaR _ _ Closed _ _ _ _ C No Visit0)as Off.
destruct q0;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Off. }
assert(Saved:YbeE p s low 0).
{ apply(YbeH p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(YbeA p s lower(YlB low)C(Y33 p s low C NoInit lower Old)heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
destruct hot_tables as(A1&A2&A3&A4).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Site.
pose proof(YbeA p s 0(YlB low)C(Y33 p s low C NoInit 0 Saved)hot A4 Init Pure _ _ Visit Target(N.le_0_l _))as Floor.
change(YaJ low(globals u))in Floor.
destruct Floor as(ptr&Ptr&Bound&Top).
assert(Ar:YZ u).
{ refine(Yld hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site(N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Ar as(hp&fp&sp& (Hh&_&_) & (_&_&_&_&_&Ah&_&_)).
change(Yn u ptr)in Ptr.
assert(hp=ptr)by(unfold Yn in Ptr;rewrite Hh in Ptr;now injection Ptr).
subst hp;exists u,last,ptr;split;[exact Site|split;[|auto]].
exact(conj Ptr(conj Ah(conj(N.le_trans _ _ _ Low Bound)Top))).
Qed.
End Rows.
Import QdS Qlg Qag.
Definition Ymne(_:funname):bool:=false.
Lemma Ymnf:keeps_key(strlit "heap_ptr")Ymne(Yh guestFn_memzero)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ymng:forallb(Qag.entry_ok(strlit "heap_ptr")Ymne)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma msg_new_heap {F}(s t:state 64 F)ret p:code s=Yi ->heap_at s p ->evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->heap_at t(Yac p(n2w 176)) /\w2n p+176<=w2n(Yac p(n2w 176)).
Proof.
intros C(Hp&Al&Low&High)E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(Yd8 st u(n2w 176)val C eq_refl B)as(m&Hm&Space&Lim& -> &Mem&G)end.
unfold Yn in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hp in Hm;injection Hm as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YrT _ _ _ _ _ _ Body)as(args&p2&ls2&rt2&val2&z&A2&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A2;rewrite M in A2;injection A2 as<-.
apply YOg in End;subst last.
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,Y0m in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p2 ls2 rt2|discriminate L2].
pose proof Ymnf as Sf;pose proof Ymng as Cl.
lazymatch type of Clear with evaluate(_,?cs)=_=>pose proof(Yao _ _ Cl(Yh guestFn_memzero,cs)Ce Sf _ _ Clear)as Hz end.
specialize(Space High);change(w2n(n2w 176:word 64))with 176 in Space.
split;[|exact Space]. split;[|split;[apply aligned_align|lia]].
unfold Yn;cbn[YcX empty_locals set_locals globals].
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac p(n2w 176)))).
rewrite Hz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yac p(n2w 176))));rewrite G,FLOOKUP_UPDATE.
destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
Qed.
Lemma Ymnh {F}(s t:state 64 F)ret p:code s=Yi ->heap_at s p ->evaluate(Yh guestFn_te_new,s)=(Some(panSem.Return ret),t) ->heap_at t(Yac p(n2w 200)) /\w2n p+200<=w2n(Yac p(n2w 200)).
Proof.
intros C(Hp&Al&Low&High)E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(Yd8 st u(n2w 200)val C eq_refl B)as(m&Hm&Space&Lim& -> &Mem&G)end.
unfold Yn in Hp;change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord m))in Hm;rewrite Hp in Hm;injection Hm as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "te")p)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YrT _ _ _ _ _ _ Body)as(args&p2&ls2&rt2&val2&z&A2&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A2;rewrite M in A2;injection A2 as<-.
apply YOg in End;subst last.
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,Y0m in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p2 ls2 rt2|discriminate L2].
pose proof Ymnf as Sf;pose proof Ymng as Cl.
lazymatch type of Clear with evaluate(_,?cs)=_=>pose proof(Yao _ _ Cl(Yh guestFn_memzero,cs)Ce Sf _ _ Clear)as Hz end.
specialize(Space High);change(w2n(n2w 200:word 64))with 200 in Space.
split;[|exact Space]. split;[|split;[apply aligned_align|lia]].
unfold Yn;cbn[YcX empty_locals set_locals globals].
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord(Yac p(n2w 200)))).
rewrite Hz;change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord(Yac p(n2w 200))));rewrite G,FLOOKUP_UPDATE.
destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity].
Qed.
End Qer3.
Module Qer4.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT Qax QQ QaQ Qad Qae QJ Qaf QG QaT Qlc Qcw QbY Qnx Qac QaF1 QiF Qab Qai.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QaM Qdc QdJa Qdqn QiZ Qdqp Qer3.
Lemma Ymni {F} root(start s t:state 64 F)q ret h:mapped s ->heap_at s h ->reached root start(DecCall(strlit "te")One(strlit "te_new")[]q)s ->evaluate(DecCall(strlit "te")One(strlit "te_new")[]q,s)=(Some(panSem.Return ret),t) ->exists u last ptr,reached root start q u/\ heap_at u ptr/\ w2n h+200<=w2n ptr/\ evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Ms H At E.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ At E)as(vs&b&ls&rt&val&z&last&A&L&R&New&Site&Tail).
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs' &b' &ls' &rt' &val' &z' &last' &A' &L' &New' &Tail' & ->).
rewrite A in A';injection A' as<-. rewrite L in L';injection L' as<- <- <-.
rewrite New in New';injection New' as<- <-. rewrite Tail in Tail';injection Tail' as<-.
injection A as<-.
assert(Lk:FLOOKUP Yi(strlit "te_new")=Some([],(Yh guestFn_te_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Lk in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(Ymnh en z val h(proj1 Ms)H New)as(H1&G1).
eexists;exists last,(Yac h(n2w 200));split;[exact Site|split;[exact H1|split;[exact G1|split;[exact Tail|reflexivity]]]].
Qed.
Lemma Ymnj {F} root(start s t:state 64 F)q ret h:mapped s ->heap_at s h ->reached root start(DecCall(strlit "m")One(strlit "msg_new")[]q)s ->evaluate(DecCall(strlit "m")One(strlit "msg_new")[]q,s)=(Some(panSem.Return ret),t) ->exists u last ptr,reached root start q u/\ heap_at u ptr/\ w2n h+176<=w2n ptr/\ evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Ms H At E.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ At E)as(vs&b&ls&rt&val&z&last&A&L&R&New&Site&Tail).
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs' &b' &ls' &rt' &val' &z' &last' &A' &L' &New' &Tail' & ->).
rewrite A in A';injection A' as<-. rewrite L in L';injection L' as<- <- <-.
rewrite New in New';injection New' as<- <-. rewrite Tail in Tail';injection Tail' as<-.
injection A as<-.
assert(Lk:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Lk in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(msg_new_heap en z val h(proj1 Ms)H New)as(H1&G1).
eexists;exists last,(Yac h(n2w 176));split;[exact Site|split;[exact H1|split;[exact G1|split;[exact Tail|reflexivity]]]].
Qed.
Definition Ymnk:=Eval vm_compute in match prefix_target hot[] (Ydv false)with Some p=>p|_=>panLang.Skip end.
Definition Ymnl:=match Ymnk with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition Ymnm:=Eval vm_compute in match prefix_target hot[]Ymnl with Some p=>p|_=>panLang.Skip end.
Definition Ymnn:=match Ymnm with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition Ymno:=Eval vm_compute in match prefix_target hot[]Ymnn with Some p=>p|_=>panLang.Skip end.
Definition Ymnp:=match Ymno with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition key_tail:=Eval vm_compute in match prefix_target hot[]Ymnp with Some p=>p|_=>panLang.Skip end.
Definition key_rest:=match key_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma warm_growth {F} (start s t:state 64 F)h ret:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start(Ydv false)s ->heap_at s h ->evaluate(Ydv false,s)=(Some(panSem.Return ret),t) ->exists ptr,Yn t ptr/\ w2n h+6344<=w2n ptr<=w2n Yy.
Proof.
intros M B U P At H E.
destruct(next_hot start M B U P(Ydv false)s t h ret Ymnk ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl At H E)as(e0&f0&p0&R0&H0&L0&E0&G0).
destruct(Ymni _ _ e0 f0 Ymnl ret p0(path_mapped _ _ _ _ M R0)H0 R0 E0)as(e1&f1&p1&R1&H1&L1&E1&G1).
destruct(next_hot start M B U P Ymnl e1 f1 p1 ret Ymnm ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl R1 H1 E1)as(e2&f2&p2&R2&H2&L2&E2&G2).
destruct(Ymnj _ _ e2 f2 Ymnn ret p2(path_mapped _ _ _ _ M R2)H2 R2 E2)as(e3&f3&p3&R3&H3&L3&E3&G3).
destruct(next_hot start M B U P Ymnn e3 f3 p3 ret Ymno ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl R3 H3 E3)as(a&ta&ha&Ra&Ha&La&Ea&Ga).
destruct(YldE _ _ a ta(strlit "aa")20 24 32 Ymnp ret ha ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Ra)Ha Ra Ea)as(b&tb&hb&Rb&Hb&Lb&Eb&Gb).
destruct(next_hot start M B U P Ymnp b tb hb ret key_tail ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)eq_refl Rb Hb Eb)as(c&tc&hc&Rc&Hc&Lc&Ec&Gc).
destruct(YldE _ _ c tc(strlit "ak")52 56 8 key_rest ret hc ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Rc)Hc Rc Ec)as(d&td&hd&Rd&Hd&Ld&Ed&Gd).
destruct(Yie key_rest d td(w2n hd)ret(YN _ _(proj1 M)_ _ Rd)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity) (ex_intro _ hd(conj(proj1 Hd)(conj(N.le_refl _)(proj2(proj2(proj2 Hd))))))Ed)as(ptr&Ptr&Grow).
exists ptr;split;[unfold Yn;rewrite G0,G1,G2,G3,Ga,Gb,Gc,Gd;exact Ptr|].
change(Yaw 24 32)with 4248 in Lb;change(Yaw 56 8)with 1720 in Ld;lia.
Qed.
End Qer4.
Module Qer5.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaQ Qad Qae QJ QY QG Qbj QaT QaB Qlc QbY Qak Qnx Qac Qar QdJZ QaF1 QiF Qay Qao Qab Qai Qaj.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QdJa Qer4 QB1.
Definition Ymnq:=28344.
Theorem body_grows {F}(start s t:state 64 F)h fp sp ret:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yae s ->mapped s ->YaH s h fp sp ->YbD h fp sp ->evaluate(Yae,s)=(Some(panSem.Return ret),t) ->exists h',Yn t h' /\w2n h+Ymnq<=w2n h'<=w2n Yy.
Proof.
intros M0 B U P Site M Ptr O E.
change(evaluate(Seq Qc4.fresh_tx_call(Ydv false),s)=(Some(panSem.Return ret),t))in E.
destruct(YaG Qc4.fresh_tx_call _ s t ret eq_refl E)as(mid&New&Tail).
destruct(Ydh s mid None _ _ New)as(p&ls&sh&v&fin& (vs&A&L&Tick) &Run&Frame&Loc).
cbn[extra.OPT_MMAP]in A;injection A as<-.
unfold lookup_code in L;rewrite(proj1 M),YkVK in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(YkVL en fin h fp sp v M Ptr O Run)as(h1&H1&G1).
assert(Hm:heap_at mid h1).
{ apply(YkVA fin mid h1);[|exact H1].
change(globals(Yj fin)=globals(Yj mid));rewrite Frame;reflexivity. }
destruct(warm_growth start mid t h1 ret M0 B U P(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ New))Hm Tail)as(h2&H2&G2).
change(w2n h+22000<=w2n h1)in G1;exists h2;split;[exact H2|unfold Ymnq;lia].
Qed.
Definition row_bytes:=28744.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start YdC st ->evaluate(YdC,st)=(None,u) ->sourceBase<=YUh st/\YUh st+row_bytes<=YUh u<=w2n Yy.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YkVJ start st 0 M B U P(N.le_0_l _)At)as(h&fp&sp&Ptr&Ord).
pose proof(proj1 Ptr)as Ph;pose proof Ord as(Low&High&_);change(Yn st h)in Ph.
destruct(Yaz YA YdC st)as(k&W).
destruct(YaiA st u k(proj1 Ms)Run W)as(decode&dend&entry&z&tx&rv&d&j&Dec&_&De&Dd&Dc&Dg&Eg&Tg&Tx&Ce&_&To&_).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[Yx snd]in G1,G2,G3.
assert(Hd:Yn decode h)by(unfold Yn;rewrite G1;exact Ph).
assert(Pd:YaH decode h fp sp)by(unfold YaH;rewrite G1;exact Ptr).
assert(Md:mapped decode)by(split;[exact(eq_trans Dc(proj1 Ms))|rewrite Dd;exact(proj2 Ms)]).
destruct(YcqR decode dend h fp sp tx(n2w 0)Md Pd Ord ltac:(change(0+8<=w2n h);change(2701131776<=w2n h)in Low;lia)Dec)as(h1& (H1&_) &_&Grow1&_).
pose proof(reached_trans _ _ _ _ _ _ At To)as En.
destruct(YkV9 start entry 0 M B U P(N.le_0_l _)En)as(h2&fp2&sp2&Ptr2&Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(Yn entry h2)in X;unfold Yn in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En(path_mapped _ _ _ _ M En)Ptr2 Ord2 Tx)as(h3&H3&Grow3).
assert(Hu:Yn u h3)by(unfold Yn;rewrite G3;exact H3).
rewrite(YkVM _ _ Ph),(YkVM _ _ Hu);split;[exact Low|change(w2n h1+28344<=w2n h3<=w2n Yy)in Grow3;unfold row_bytes;lia].
Qed.
  Definition heap_rank {F}(s:state 64 F):=(w2n Yy-N.max sourceBase(YUh s))/row_bytes.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=YUh s ->YUh s+row_bytes<=YUh u<=w2n Yy ->heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n Yy)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite<-(N.div_add(2952790016-YUh u)1 28744)by lia.
apply N.Div0.div_le_mono;lia.
Qed.
End Qer5.
Module Qer6.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QQ QaQ Qad QJ QY QG QaT Qlc QbY QaF1 QiF Qab Qai.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT QG QQ QJ QY Qai Qem Qgc QeN Qfl QMv.
Open Scope N_scope.
Import QN QT QG QQ QJ QY Qai Qem Qgc QeN QMv QdJG QdJH Qfl QaP QbM QdJa Qcg.
Open Scope N_scope.
Local Opaque inner_limit YgN evaluate Yi guestAst panSem.evaluate evaluate_decls.
  Import Qad.
Import Qdqv QdJa Qdqr QPM QnE QLC Qer5.
Theorem Ymnr {F}(start initial head:state 64 F)j:mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yeb initial ->earlier_transactions initial head j ->N.of_nat j+heap_rank head<=heap_rank initial.
Proof.
intros M B U P R H;revert R;induction H;intro R;[lia|].
pose proof(IHearlier_transactions R)as Bound.
assert(A:reached QG.entry_call start YdC(dec_clock prior)).
{ eapply reached_trans;[exact R|];eapply reached_trans;[exact(Y1U _ _ _ H)|apply active_transaction_iteration;assumption]. }
destruct(iteration_grows start(dec_clock prior)s M B U P A H1)as(L&G).
pose proof(heap_rank_step prior s L G);rewrite Nat2N.inj_succ;lia.
Qed.
Theorem Ymns input ctxt s0 k s head j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->base_addr start=n2w 2701131776 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start(Seq Yeb Yfs)s ->earlier_transactions s head j ->N.of_nat j<=8171.
Proof.
intros D start Ms B U P Site Hist.
assert(At:reached QG.entry_call start Yeb s)by(eapply reached_child;[exact Site|apply seq_left_run]).
pose proof(Ymnr start s head j Ms B U P At Hist).
destruct(YldI input ctxt s0 k s D Ms U P At)as(hp&Ph&Low&High).
assert(Bound:heap_rank s<=8171).
{ unfold heap_rank,row_bytes;rewrite(YkVM s hp Ph);change(w2n Yy)with 2952790016.
transitivity((2952790016-2717909712)/28744);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate]. }
lia.
Qed.
End Qer6.
Module Qer7.
Import QbC Qaf Qda.
Import extra.
Import Qdi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QN QT QU QG QJ Qak QaA.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import lemmas.
Import QPM QbY QaX QaP QlY.
Open Scope N_scope.
Import QaQ QaX.
Import QtU ProtectedGlobal.
Import QaC QbY QagQ Qf6.
Import alist.
Local Lemma normal_entry_checks {F} key sh f args tail(s t:state 64 F)vs body ls rt val z:evaluate(DecCall key sh f args tail,s)=(None,t) ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(body,(ls,rt)) ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->QJ.entry_call s f args body ls rt/\shape_of val=sh/\shape_of val=rt.
Proof.
intros E Args L D;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,L in E.
destruct(clock s=?0)eqn:T;[discriminate E|];rewrite fix_clock_evaluate,D in E.
destruct(_&&_)%bool eqn:B;[|discriminate E];apply Bool.andb_true_iff in B as(X&Y);apply bool_decide_spec in X,Y.
split;[exists vs;split;[exact Args|split;[exact L|now apply N.eqb_neq]]|exact(conj X Y)].
Qed.
Import Qab.
Theorem Ymnt {F}(s t:state 64 F)i:code s=Yi ->Ya s(strlit "i")(n2w i) ->evaluate(YdC,s)=(None,t) ->exists d z en last val ret,reached YdC s Yln d/\ evaluate(Yln,d)=(Some(panSem.Return val),z) /\Yj d=Yj s/\ reached YdC s Yae en/\Ya en(strlit "index")(n2w i) /\Yj en=Yj z/\ evaluate(Yae,en)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros C Ix Run.
destruct(Yhn _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&D&Cont& ->).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yln,One)))by(vm_compute;reflexivity).
pose proof(Yal s _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(d:=set_locals ls(dec_clock s))in*;set(c:=set_var(strlit "tx")val(set_locals(locals s)z))in*.
destruct(normal_entry_checks _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look D)as(Enter&Sh&Rt).
assert(Rd:reached YdC s Yln d)by(eapply reached_child;[apply reached_root|eapply bound_run;exact Enter]).
assert(Rc:reached YdC s Y4I c)by(eapply reached_child;[apply reached_root|eapply continuation_run;[exact Enter|exact D|exact Sh|exact Rt]]).
destruct(Ypv _ _ _ _ Cont)as(c0&Sk&Tail);rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(Ypv _ _ _ _ Tail)as(mid&RunCall&End).
assert(Site:reached YdC s YHy c)by(eapply reached_child;[eapply reached_child;[exact Rc|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]).
destruct(YbP _ _ _ _ _ RunCall Logic.I)as(vals&p&binds&sh&ret&last&A&L&Body&_& ->).
change(OPT_MMAP(eval c)[loc "tx";loc "i"]=Some vals)in A.
assert(A0:OPT_MMAP(eval c)[loc "tx";loc "i"]=Some[val;ValWord(n2w i)]).
{ unfold c,loc;cbn[OPT_MMAP eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn.
unfold Ya in Ix;rewrite Ix;reflexivity. }
rewrite A0 in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "process_transaction")=Some([(strlit "tx",One);(strlit "index",One)],(Yae,One)))by(vm_compute;reflexivity).
destruct(YdSa c _ _ _ _ _ _ _ _(YN _ _ C _ _ Rc)Decl L)as(-> & -> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Tick:clock c<>0)by(exact(YkD _ _ _ _ RunCall)).
lazymatch type of L with lookup_code _ _ _=Some(_, (?ls0,_))=>assert(E:QJ.entry_call c(strlit "process_transaction")[loc "tx";loc "i"]Yae ls0 One)by(exists[val;ValWord(n2w i)];exact(conj A0(conj L Tick)))end.
assert(At:reached YdC s Yae en)by(eapply reached_child;[exact Site|apply called_run with(rt:=One);exact E]).
assert(Index:Ya en(strlit "index")(n2w i))by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Ypv _ _ _ _ End)as(tmp&Sk&Inc);rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(Yc5 _ _ _ _ Inc)as(advance&_& ->).
exists d,z,en,last,val,ret;repeat first[assumption|split|reflexivity].
Qed.
End Qer7.
Module Qer8.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ Qak Qem QeN Qfl Qso Qwq QsZ QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY QlY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT QU Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QepN Qept.
  Import words.
Import finite_map.
Import QU Qer0 QeqO QPM Qer2 Qab.
Definition Yu1(s:S) (i:N):=forall dir,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir) ->steps_now s dir i.
Lemma Ymnu(s t:S)i:Yj t=Yj s ->Yu1 s i ->Yu1 t i.
Proof.
intro H;change(Yu1(Yj s)i ->Yu1(Yj t)i);rewrite H;auto.
Qed.
Section History.
Context(start:S).
Hypothesis M:mapped start.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->Yu1 init 0.
Hypothesis Decode:forall u v rv i,reached QG.entry_call start Yln u ->evaluate(Yln,u)=(Some(panSem.Return rv),v) ->Yu1 u i ->Yu1 v i.
Hypothesis Body:forall u v rv i,reached QG.entry_call start Yae u ->Ya u(strlit "index")(n2w i) ->i<=8171 ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->Yu1 u i ->Yu1 v(i+1).
End History.
End Qer8.
Module Qer9.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ Qaw Qcy Qb6 Qak Qem QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ Quc QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT QU Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qti QmH QRP QGg QFF QqH QGs QnE QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QepN QdgT Qept.
  Import words.
Import finite_map.
Import QU Qer0 QeqO QeqI QnE QPM Qer2 Qer6.
Definition Ymnv(start:S):=forall(sys:S)i,reached QG.entry_call start Yae sys ->Ya sys(strlit "index")(n2w i) ->i<=8171 ->forall dir,FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir) ->steps_now sys dir i.
Section Facts.
Hypothesis Ycn:covered_starts Yef.
Hypothesis Yei:covered_starts Ywv.
Theorem transaction_lists:covered_starts(fun _ _ s0 k=>Ymnv(set_clock(k+1)s0) ->forall sys z,reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys Ybf z ->forall q y,List.In q YtO ->reached Ybf z q y ->YmmX y).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 1 _ Ycn)(Yi9 1 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Prior sys z Root At q y Q Ry.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+1)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(YkMz input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
pose proof(Yg3 1 _ _ _ _ Root)as R.
change(reached QG.entry_call(set_clock(k+1)s0)Yae(Ycw 1 sys))in R.
destruct(YJp _ _ M R)as(initial&head&j&ls&rv&last&Site&_&Hist&_&Id&_).
pose proof(Ymns input ctxt s0(k+1)initial head j D M B U P Site Hist)as J.
pose proof(Ymnd input ctxt s0(k+1)0 D U1 P1 Scans(Ycw 1 sys) (Ycw 1 z) (N.of_nat j)Id ltac:(lia) (Prior _ _ R Id J)R(Yg3 1 _ _ _ _ At)q(Ycw 1 y)Q(Yg3 1 _ _ _ _ Ry) (N.le_add_l _ _))as Bound.
exact Bound.
Qed.
End Facts.
End Qer9.
Module QerA.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QJ Qem QeN Qfl Qso Qwq QsZ QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qae Qa9 Qau QaQ Qab QvP Qh5 QyK QaM QbF QJ QN QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QepN Qept.
  Import words.
Import finite_map.
Import Qer0 QPM Qer2 Qab Qer8 Qeqy QIe QA2 Qq5 Qe7 Qau Qae.
Theorem Ymnw(s t:S)i hp hp': (exists bs arr prev hp0 registry regions P,Yixl s bs arr prev hp0 registry regions P) ->Yn s hp ->Yn t hp' ->w2n hp<=w2n hp' ->memaddrs t=memaddrs s ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->older_words s t hp ->Yu1 s i ->Yu1 t i.
Proof.
intros(bs&arr&prev&hp0&registry&regions&P&Archive)H T Grow Dom Bal Old Steps dir Look h Top.
rewrite Bal in Look.
unfold Yn in T,Top;rewrite Top in T;injection T as<-.
refine(YmnV s t bs arr prev hp0 registry regions P hp h dir i Archive _ H Grow Dom Look(Steps dir Look hp H)).
destruct Archive as(last&dir0&origin&packet&records&zones&X&Saved& -> &_).
destruct Saved as(ws&pl&msg&Group&Accounts&_&_&_&_&Limit&_).
specialize(Limit hp H).
intros p len a Own W;destruct(YTw X origin last hp0 registry regions packet dir0 Group Accounts p len Own)as(Lo&_&Hi&_).
unfold YD in W;apply Old;lia.
Qed.
End QerA.
Module QerB.
Import QeN Qef QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QYB QYO QbY QdO Qab QaQ QT QJ QN QED Qat QiN Qas Qa9 QaT Qqh.
Import HostMemory.
Import Qt5 QNq.
Import QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb QcqI.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
  Import QcqP Qer8.
Local Abbreviation LS:=(state 64 HostMemory.HostMemory).
End QerB.
Module QerC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU QQ Qac QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QlY QaX QbN QEX QPM QaP Qab.
Theorem decoder_frame_index {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YHy u ->exists iter ls rv last,reached QG.entry_call start YdC iter/\reached YdC iter YHy u/\ QJ.entry_call iter(strlit "decode_transaction")decode_args Yln ls One/\ evaluate(Yln,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\ Yj u=Yj last/\FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals iter)(strlit "i").
Proof.
intros M Site;destruct(YeX _ _ _ _ start u iteration_dispatch_route(proj1 M)Site)as(iter&At&p&cont& [= <-] &Bind&q&mid& [= <-] &Sk&q2&z& [= <-] &Left&_& <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as<-.
assert(Eq:z=cont)by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(Ymq[seq_second;seq_first]YcpG _ _ _ _ _ YHy iter cont iteration_dispatch_route(proj1 Mi)Bind)as(pc&ls&rt&rv&last&Enter&Eval& ->).
destruct Enter as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yln,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
repeat split;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ Qai Qak Qem QeN Qfl Qso Qwq QsZ QPV.
Open Scope N_scope.
Import Qdc QPM QaP QEX QaX QWA QbY QlY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT QU Qqh Qai Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF Qac QJ QN QG Qak QUY Qsj Qaz QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QepN Qept.
  Import words.
Import finite_map.
Import QU Qer0 QPM Qer2 Qab Qer8 Qer9 QcqP QerB QerA.
Definition Ymnx(start s:S)i:=Yu1 s i/\mapped s/\exists bo arr pl rows n bs cell,w2n bs+80<=w2n(YE bs) /\walk_state start s bo arr pl rows n bs cell.
Lemma indexed_frame start(s t:S)i:Yj t=Yj s ->Ymnx start s i ->Ymnx start t i.
Proof.
intros Frame(Steps&Ms&bo&arr&pl&rows&n&bs&cell&Key&W).
split;[exact(Ymnu _ _ _ Frame Steps)|split;[change(mapped(Yj t));rewrite Frame;exact Ms|]].
exists bo,arr,pl,rows,n,bs,cell;split;[exact Key|exact(walk_frame start bo arr pl rows n bs cell Key s t Ms Frame W)].
Qed.
Section Walk.
Context(start:S).
Hypothesis M:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis P:YB QG.entry_call start 0.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->Ymnx start init 0.
Hypothesis Body:forall u v rv i,reached QG.entry_call start Yae u ->Ya u(strlit "index")(n2w i) ->i<=8171 ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->Ymnx start u i ->Ymnx start v(i+1).
Hypothesis Limit:forall init head j,reached QG.entry_call start(Seq Yeb Yfs)init ->earlier_transactions init head j ->N.of_nat j<=8171.
End Walk.
End QerC.
Module QerD.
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
Import QT QJ QbY QQ Qai Qdc QY QG.
Import alignment.
Import QPM QaP QaI QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QaI QbY Qh5 Qas QET QaM QG QT QJ QQ QbU Qaf Qai Qow QOD QaQ Qcy Qha Qef QhA Qkb QY QzZ QaH Qab Qah Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QQ Qai Qaf QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv Qai QbL QbU QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QQ QJ QY Qah Qaw Qcy Qb6 Qai Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QbU QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Qaf QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QepN QdTm QdgT Qept Qepv Qepw.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import words.
Import finite_map.
Import Qeqz Qer8 QeqI.
Definition Ymny(root:S):=forall sys inc,reached QG.entry_call root sys_body sys ->reached sys_body sys Yec inc ->exists idx,FLOOKUP(globals inc)(strlit "bal_index")=Some(ValWord idx) /\w2n idx<=8191/\Yu1 inc(w2n idx).
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbI start(lower+1).
Hypothesis Txs:Yfe start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Hypothesis Prior:Ymny start.
Theorem Ymnz sys0(z:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 Ybf z ->lower+1+1<=clock z -> (forall q y,List.In q YtO ->reached Ybf z q y ->lower+1+1<=clock y ->YmmX y) /\ (exists i,i<=8191/\forall last rv,evaluate(Ybf,z)=(Some(panSem.Return rv),last) ->lower+1<=clock last ->Yu1 last i).
Proof.
intros Root0 At Time.
pose proof(Yaa _ _ _ D)as Base.
destruct(Ykve sys0 z(YN _ _(proj1 M)_ _ Root0)At)as(inc&b&fh&z1&Route&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3.
destruct(YkPY input ctxt s0 k lower inc D U P Seeds Txs(reached_trans _ _ _ _ _ _ Root0 Route)ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys YaY inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(Prior sys0 inc Root0 Route)as(idx&Bal&Bound&Steps).
assert(G:globals b=globals inc)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
rewrite<- G in Bal.
destruct(Qeqz.YmnX idx input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts Bal Bound(Ymnu inc b _ Frame Steps))as(Sites&Exit).
split;[intros q y Q Ry Ty;exact(Sites q y Q Ry ltac:(lia))|].
exists(w2n idx);exact(conj Bound Exit).
Qed.
Theorem Ymo0 sys0(z:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 Ybf z ->forall q y,List.In q YtO ->reached Ybf z q y ->lower+1+1<=clock y ->YmmX y.
Proof.
intros Root0 At q y Q Ry Ty.
assert(Time:lower+1+1<=clock z)by(pose proof(Yas _ _ _ _ Ry);lia).
exact(proj1(Ymnz sys0 z Root0 At Time)q y Q Ry Ty).
Qed.
End At.
Theorem Ymo1:covered_starts(fun _ _ s0 k=>Ymny(set_clock(k+2)s0) ->forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->forall z,reached sys_body sys Ybf z ->forall q y,List.In q YtO ->reached Ybf z q y ->YmmX y).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Prior sys Root.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
assert(Seeds:YbI(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
intros z At q y Q Ry.
exact(Ymo0 input ctxt s0(k+2)0 D U1 P1 Seeds Txs Prior(Ycw 2 sys)(Ycw 2 z) (Yg3 2 _ _ _ _ Root)(Yg3 2 _ _ _ _ At)q(Ycw 2 y)Q(Yg3 2 _ _ _ _ Ry)(N.le_add_l _ _)).
Qed.
Check Ycn. Check Yei.
End QerD.
Module QerE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qao Qay.
Import string.
Import mlstring.
Import Ast.
Import Qao Qay QT.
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
Import Qao Qay Qbx FrameIterationWork QJ QbM.
Import QaM QkT Qds QeC Qhc Qfo QmY Q7h Qkw QmX QjS Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qjq Qcg Qvu.
Open Scope N_scope.
Import QbM QdKt Qgc QDY QAf.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import Qeq6 Qdg0 QhT QCZ QjS.
  Definition leaf_given:=[(strlit "trie_lookup",QI1.trie_lookup_price);(strlit "ws_account_leaf",QdUF.leaf_fee)].
Definition leaf_chain:=List.map strlit["ws_get_account_optional";"ws_storage_root_of"].
Definition leaf_rows:=List.fold_left(Ykdm leaf_given)leaf_chain(YBM leaf_given).
Definition rest_quote:=Qff.paid_quote(YaI leaf_rows)ws_layers read_rest.
Lemma leaf_holds {F} root(start:state 64 F):List.Forall(YaW root start)leaf_given.
Proof.
assert(T:List.Forall(YaW root start)QdUF.trie_given).
{ constructor;[refine(YdK _ _ "trie_lookup" _ _ _(Ydr _ _ _ _(QI1.trie_lookup_work F)));vm_compute;reflexivity|constructor]. }
constructor;[exact(List.Forall_inv T)|constructor;[|constructor]].
intros ps p sh D.
exact(YPk root start QdUF.trie_given(YBM QdUF.trie_given)(strlit "ws_account_leaf") (YMa root start QdUF.trie_given T)_ ps p sh QdUF.leaf_fee D QdUF.leaf_checked).
Qed.
Lemma leaf_env {F} root(start:state 64 F):Yhi root start(YaI leaf_rows).
Proof.
pose proof(leaf_holds root start)as G.
exact(YPk root start leaf_given _ _(YPk root start leaf_given _ _(YMa root start leaf_given G))).
Qed.
Definition read_flat:=(Yrk leaf_rows(Yh guestFn_ws_storage_root_of),YaI Yma(strlit "memeq"),rest_quote).
Definition read_price C:option N:=match read_flat with(Some a,Some n,Some m)=>let b:=N.max(YA read_rest+(n+100))(m-56*C)in Some(YA YQS+(a+b))|_=>None end.
Definition pre_name:=strlit "get_pre_tx_storage".
Definition read_name:=strlit "ws_get_storage".
Definition low_rate C f:option N:=if bool_decide(f=read_name)then read_price C else None.
Definition pre_price C:option N:=paid_quote C(Yrk Yma)(YaI Yma)(low_rate C)no_mark 60(Yh guestFn_get_pre_tx_storage).
Definition top_rate C f:option N:=if bool_decide(f=pre_name)then pre_price C else low_rate C f.
Definition start_name:=strlit "idx_start_storage".
Definition start_price C:option N:=paid_quote C(Yrk Yma)(YaI Yma)(top_rate C)no_mark 60(Yh guestFn_idx_start_storage).
Definition full_rate C f:option N:=if bool_decide(f=start_name)then start_price C else top_rate C f.
Definition entry_rate C:option N:=paid_quote C(Yrk Yma)(YaI Yma)(full_rate C)no_mark 60 Yg6.
Local Opaque YoX sharp_rows Yea paid_quote YaI Yma leaf_rows.
Section Entry.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N).
Hypothesis Rc:witness_rate<=C.
Hypothesis Env:Qff.YcM witness_rate root start(Qff.Ybh ws_layers).
Hypothesis Dec:YaW root start YYI.
Lemma entry_env:Yhi root start(YaI Yma).
Proof. exact(YkgD root start[YYI](List.Forall_cons _ Dec(List.Forall_nil _))). Qed.
Lemma no_marked p:forall q j,List.In(q,j)(marked_regions no_mark p) ->Ybt C root start q j.
Proof. intros q j In;destruct(no_regions _ _ _ In). Qed.
Lemma some_eq(a b:N):Some a=Some b ->a=b.
Proof. intros[=];assumption. Qed.
Lemma read_price_ok n:read_price C=Some n ->Ybt C root start YQS n.
Proof.
intro Q;unfold read_price in Q;destruct read_flat as[[[a|] [m|]] [r|]]eqn:Fl;try discriminate Q;unfold read_flat in Fl;cbv zeta in Q;apply some_eq in Q;subst n.
apply pair_equal_spec in Fl as(Fl&Q3);apply pair_equal_spec in Fl as(Q1&Q2).
refine(QdWq.read_paid root start C a m r _(YTh root start leaf_rows(leaf_env root start)_ _ Q1)_ _ _(N.le_max_l _ _));[| |match goal with|-_<=N.max ?x ?y+_=>pose proof(N.le_max_r x y);generalize dependent(N.max x y);intros;lia end].
exact(entry_env _ _ _ _ _ QrN.YhwR Q2).
intros s R M H;refine(YGH witness_rate C s read_rest r Rc _ M H _);[vm_compute;reflexivity|].
exact(Qff.paid_quote_ok _ _ _ _ _ _ _(leaf_env root start)Env Q3 s R M H).
Qed.
Lemma code_paid(f:string)p n:code_of f p ->Ybt C root start p n ->forall ps body rt,FLOOKUP Yi(strlit f)=Some(ps,(body,rt)) ->Ybt C root start body n.
Proof. intros D P ps body rt L;unfold code_of in D;rewrite L in D;cbn in D;injection D as ->;exact P. Qed.
Lemma read_code:code_of "ws_get_storage"YQS. Proof. vm_compute;reflexivity. Qed.
Lemma pre_code:code_of "get_pre_tx_storage"(Yh guestFn_get_pre_tx_storage). Proof. vm_compute;reflexivity. Qed.
Lemma start_code:code_of "idx_start_storage"(Yh guestFn_idx_start_storage). Proof. vm_compute;reflexivity. Qed.
Definition rate_valid(rate:mlstring ->option N):=forall f ps body rt n,FLOOKUP Yi f=Some(ps,(body,rt)) ->rate f=Some n ->Ybt C root start body n.
Lemma quoted rate p n:rate_valid rate ->paid_quote C(Yrk Yma)(YaI Yma)rate no_mark 60 p=Some n ->Ybt C root start p n.
Proof. intros R Q;exact(paid_quote_ok C(Yrk Yma)(YaI Yma)rate no_mark root start(YTh root start Yma entry_env)entry_env R 60 p n(no_marked p)Q). Qed.
Lemma low_valid:rate_valid(low_rate C).
Proof.
intros f ps body rt n D Q;unfold low_rate in Q;destruct(bool_decide _)eqn:E;[|discriminate Q];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ read_code(read_price_ok n Q)_ _ _ D).
Qed.
Lemma top_valid:rate_valid(top_rate C).
Proof.
intros f ps body rt n D Q;unfold top_rate in Q;destruct(bool_decide _)eqn:E;[|exact(low_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ pre_code(quoted _ _ _ low_valid Q)_ _ _ D).
Qed.
Lemma full_valid:rate_valid(full_rate C).
Proof.
intros f ps body rt n D Q;unfold full_rate in Q;destruct(bool_decide _)eqn:E;[|exact(top_valid f ps body rt n D Q)];apply bool_decide_spec in E;subst f.
exact(code_paid _ _ _ start_code(quoted _ _ _ top_valid Q)_ _ _ D).
Qed.
Theorem entry_rate_ok n:entry_rate C=Some n ->Ybt C root start Yg6 n.
Proof. intro Q;exact(quoted _ _ _ full_valid Q). Qed.
End Entry.
Definition exit_price:=Eval vm_compute in match entry_rate witness_rate with Some n=>n|None=>0 end.
Print exit_price.
Lemma check_exit:entry_rate witness_rate=Some exit_price.
Proof. vm_compute;reflexivity. Qed.
End QerE.
Module QerF.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Qay.
Import string.
Import mlstring.
Import Ast.
Import Qay QT.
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
Import QN QT QY.
Open Scope N_scope.
Import Qay FrameIterationWork QY QJ Qak QbM.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qcl Qcn Qfl.
Import list.
Import finite_map.
Import SourceSemantics.
Import Qcg Qvu.
Open Scope N_scope.
Import QbM Qgc QAf.
Import QpK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QhT.
Import Qeq5 Qeq6 QerE Qdg0 Qak QeN QY.
Local Abbreviation sysb:=(Yh guestFn_process_unchecked_system_transaction).
Theorem exit_cost:covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall B sys z,B=Yae \/B=sysb ->reached QG.entry_call start B sys ->reached B sys Ybf z ->Ybt witness_rate Ybf z Yg6 exit_price).
Proof.
refine(Ya8 _ _ _(Yab _ _ YkOD(Yab _ _ ws_environment scan_scope))).
intros input ctxt s0 k(D&Env&Scope)start B sys z Kind Root Visit.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Z.
refine(entry_rate_ok Ybf z witness_rate(N.le_refl _) (Env _ _ Z(Scope B sys z Kind Root Visit))_ _ check_exit).
intros ps p sh E;change(fst YYI)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some QhS.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->.
intros s r t n V;exact(D s r t n(reached_trans _ _ _ _ _ _ Z V)).
Qed.
Print Qeoa.economical_price.
End QerF.
Module QerG.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qem Qcl Qcn Qfl Qwq QsZ QPV Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QY QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU Qgc QdPu QdPw QXS QdgY.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QT QQ QN QbM.
Import extra.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QY QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdTj Qcz QhT.
Import IRPreSettled.
Import words alignment.
Import QQ.
Import QT.
Import option.
Import QN QT.
Import QQ FrameIterationWork QY QJ Qak.
Import QaM Qds QeC Qhc Qfo QmY Q7h Qcl Qcn Qfl Qcz Qcg Qvu QbM Qgc QAf.
Import QhT.
Import IRPreSettled QdKr QeC Qfo Q7h.
Import Qcg QAf.
Import List.
Import QdgZ QdVb Qdyc Qdye Qdyf Q83 IRPreSettled.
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
Import QT QN QJ QbY QQ Qdc Qak QY QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM Qak QG QT QN QJ QQ Qow QOD QaQ Qha Qef QhA Qkb QY QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT Qqh QQ QJ QN Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QY QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD Qgc QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QN QT QG QQ QJ QY Qak Qem Qgc QeN Qcl Qcn Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QN QbM.
Import list.
Import Qsx QoT Qhj Qem Qgc QJ QY QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej QhT.
Import Qab Qak QdPy QdQ9 QCZ QdPx QdPz QhT QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ Qcn Qcl Qej QcR QdQA QdTl QXS.
Import QdXK IRPreSettled.
Import QdTm Qdgi Q83 Qdgn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qeos Qeol Qeoo Qeoy Qeox Qdyz.
Open Scope N_scope.
Import QepM Qeq4 QerF QerE Qdyg Qdgi Qak Qcl Qcn Qep0 Qdz0.
Local Abbreviation root:=QG.entry_call.
Definition storage_fixed:N:=Eval vm_compute in QepM.pair_flat exit_price.
Definition storage_rate:N:=QepM.pair_byte.
Import QeqI.
Definition list_sites(z:state 64 HostMemory.HostMemory):Prop:=forall q y,(q=Yh guestFn_add_storage_write \/q=Yh guestFn_remove_storage_write) ->reached Ybf z q y ->YmmX y.
Theorem storage_at C:300000000000<=C ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall B sys z,B=Yae \/B=sys_body ->reached root start B sys ->reached B sys Ybf z ->mapped z ->has_heap z ->pair_at 0 sys z ->list_sites z ->forall d,room sys<=room z+d ->YdR C z Ybf(storage_fixed+storage_rate*d)).
Proof.
intro Rate.
refine(Ya8 _ _ _(Yab _ _ exit_cost(Yab _ _ Ymlv(Yab _ _ Ycn Qeq3.Ymlu)))).
intros input ctxt s0 k(Term&Mid&Facts&Price)start B sys z Kind R Visit M H Pair Sites d Bound.
destruct(Mid B sys z Kind R Visit)as(Slab&Reg).
destruct(Price B sys z Kind R Visit Slab Reg)as(Entries&Index).
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M0&_).
pose proof(reached_trans _ _ _ _ _ _ R Visit)as Z.
assert(Short:forall q y,(q=Yh guestFn_add_storage_write \/q=Yh guestFn_remove_storage_write) ->reached Ybf z q y ->QeqA.compact_entry 8192 y).
{ intros q y Which At;apply YmmY;[refine(Entries q y _ At)|exact(Sites q y Which At)].
destruct Which as[->| ->];[right;left|right;right;left];reflexivity. }
refine(QepM.Ymkv exit_price sys z C d M H Pair Bound _ _).
- intros x Rx Mx Hx;exact(YGH 300000000000 C x Yg6 exit_price Rate scan_floor Mx Hx(Term B sys z Kind R Visit x Rx Mx Hx)).
- exact(YlnB _ _ _ _ 300000000000 0 C scan_floor Rate(QeqB.scan_step 8192 start z M0 Z Entries Index Short)).
Qed.
Theorem transaction_storage_at C:300000000000<=C ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in forall sys z,reached root start Yae sys ->reached Yae sys Ybf z ->mapped z ->has_heap z ->list_sites z ->forall d,room sys<=room z+d ->YdR C z Ybf(storage_fixed+storage_rate*d)).
Proof.
intro Rate.
refine(Ya8 _ _ _(Yab _ _(storage_at C Rate) (Yb5t Ycn Yei))).
intros input ctxt s0 k(Cost&Pair)start sys z R V M H.
exact(Cost Yae sys z(or_introl eq_refl)R V M H(Pair sys z R V)).
Qed.
End QerG.
Module QerH.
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
Import QT QJ QbY Qdc Qak QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM Qak QG QT QJ Qow QOD QaQ Qcy Qha Qef QhA Qkb Qae QzZ QaH Qab Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QJ Qat QG Qae.
Import HostMemory.
Import Qlf Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qti QmH QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QbL QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QJ Qaw Qcy Qb6 Qak Qem QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Qak QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QepN QdTm Qept Qepv Qepw.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import words.
Import finite_map.
Import Qeqz Qer8 Qer2 QerD QdFX Qsj Qq2 Qae.
Definition Ymo2(s:S):=exists prev hp bs arr,Yj s=Yj prev/\Yn prev hp/\88<=w2n hp/\Yj9F prev bs arr.
Lemma Ymo3(s t:S):Yj t=Yj s ->Ymo2 s ->Ymo2 t.
Proof. intros F(p&hp&b&a&G&Rest);exists p,hp,b,a;exact(conj(eq_trans F G)Rest). Qed.
Theorem Ymo4:covered_starts(fun _ _ s0 k=>forall sys fin rv,reached QG.entry_call(set_clock k s0)Yae sys ->evaluate(Yae,sys)=(Some(panSem.Return rv),fin) ->Ymo2 fin).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys fin rv Root Run.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+2)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(YkMz input ctxt s0(k+2)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
set(start:=set_clock(k+2)s0).
pose proof(Yg3 2 _ _ _ _ Root)as R.
pose proof(YHf 2 _ _ _ _ Run ltac:(discriminate))as Tx.
assert(C:2<=clock(Ycw 2 fin))by exact(N.le_add_l _ _).
destruct(Yk9A start _ _ rv 2 M R Tx C)as(site&ls&mid&val&_&_&_&_&_&_&_&_&inc&Route&cut&mark&_&_&_&Call&Time&_).
pose proof(evaluate_clock _ _ _ _ Call)as T.
destruct(Scans _ inc R Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&_).
pose proof(proj1 Origins)as(_&_&_&_&_&_&_&_&Key&Bound).
pose proof(Txs _ _ _ _ _ _ _ _ _ _ Origins R Tx C State)as Post.
destruct(Yj9u start bo arr pl rows n bs cell Bound Key _ Post)as(hp&H&_&Room&Low&_).
exists(Ycw 2 fin),hp,bs,arr;split;[reflexivity|];split;[exact H|split;[lia|exact(proj1(proj2(proj1 Post)))]].
Qed.
End QerH.
Module QerI.
Import QeN Qef QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QG QQ.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QYB QYO QbY QdO Qab QaQ QT Qcb QQ QJ QN QED Qat QiN Qas QG Qa9 Qae Qai QaT Qqh.
Import HostMemory.
Import Qt5 QNq.
Import QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qcb QOO QlY QxW QcqI.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
  Import QIe QcqP Qer8 QerA.
Local Abbreviation LS:=(state 64 HostMemory.HostMemory).
Import QerH.
Theorem Ymo5(start s t:LS)rv i:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->reached QG.entry_call start Yln s ->evaluate(Yln,s)=(Some(panSem.Return rv),t) ->Ymo2 s ->Yu1 s i ->Yu1 t i.
Proof.
intros Mapped Base U P At Run(prev&hp&bs&arr&Frame&H&Low&Archive)Old.
assert(Hs:Yn s hp)by(change(Yn(Yj s)hp);rewrite Frame;exact H).
destruct(YCP Ycpt decoder_entry_writers decoder_entry_after_entry eq_refl eq_refl eq_refl start s Yln Mapped Base eq_refl At)as(q&Hq&_&_&Al).
unfold Yn in Hq;pose proof Hs as H1;unfold Yn in H1;rewrite H1 in Hq;injection Hq as<-.
destruct(Archive hp H Al)as(ws&item&buf&last&h&dir&origin&packet&registry&regions&records&zones&X&_&_&_&Saved&_&Clear&_).
destruct(YeAf start s t 0 rv hp Mapped Base U P(N.le_0_l _)At Hs Low Run)as(top&T&Grow&_&Words&Keys).
refine(Ymnw prev t i hp top _ H T Grow _ _ _(Ymnu s prev i(eq_sym Frame)Old)).
- exists bs,arr,item,h,registry,regions,(Ynj last h dir registry regions X).
exists last,dir,origin,packet,records,zones,X;exact(conj Saved(conj eq_refl Clear)).
- exact(eq_trans(proj1(evaluate_invariants _ _ _ _ Run))(f_equal(@memaddrs 64 HostMemory.HostMemory)Frame)).
- rewrite(Keys(strlit "bal_accounts")ltac:(unfold Yha;do 6 right;left;reflexivity)).
exact(f_equal(fun z=>FLOOKUP(globals z)(strlit "bal_accounts"))Frame).
- intros a L E;exact(eq_trans(Words a L E)(f_equal(fun z=>memory z a)Frame)).
Qed.
End QerI.
Module QerJ.
Import QJ9 QtP QlC Qzj QZ Qaa Qau.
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
Import QUQ QWk.
Import QmO QEc.
Import QWc.
Import QmH QlO QeB QVm QUK QV2 QJ9.
Import QWD Q7m.
Import Qaa.
Import Qa9.
Import QqW Qzj Qb5 Qev Qas QeN QT QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qau QG Qaz QAW Qr3 Qcv Qae QdB Q69 Q50 Qag QQ Qbi QZ QaT Qbm QTJ Q2B Q2O Qti QdO QXk Q0C QciA QtP QM1 Qcj6 QIe QlC Qwm Qat Qcng Qad Qcw Qac Qo3 Qcnr Qcno QTs Qq5 Q3k QcjB Qcj9 QR3 QX0 QsY QVQ Q2N QKs Qla QlT Q4x.
Import Q4l.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma marked_piece {F}(z t:state 64 F)(h packet c:word 64)l: (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory t a=memory z a) ->w2n packet+96<=w2n h ->w2n c+l<=w2n h ->YU c l packet 96 ->forall a,YD c l a ->memory t a=memory z a.
Proof.
intros Mark Fit End Apart a W;apply Mark;unfold YD in W;[lia|].
intros ->;rewrite Yq in W by(pose proof(w2n_lt h);lia).
unfold YU in Apart;lia.
Qed.
  Lemma reads_bounded_away {F}(s:state 64 F)dir(hp c:word 64)l top:Ydp s dir(fun b n=>w2n b+n<=w2n hp) ->Ydp s dir(Yij c l) ->w2n hp<=w2n top ->Ydp s dir(Yc0(Yij c l)top).
Proof.
intros Low Away Le.
pose proof Low as(h&ps&rs&zs&Cat&_).
assert(Two:Ydp s dir(Ymo(fun p k=>(p=c/\k=l) \/(p=hp/\k=dimword 64)))).
{ refine(Ys9 s h dir ps rs zs _ Cat _).
intros p k[(-> & ->)|(-> & ->)];[exact Away|].
destruct Low as(h1&p1&r1&z1&D1&A&B&C).
assert(Wide:forall b n,w2n b+n<=w2n hp ->Yij hp(dimword 64)b n)by(intros b n E;unfold Yij,YU;lia).
exists h1,p1,r1,z1;refine(conj D1(conj _(conj _ _))).
- intros b n J;exact(Wide b n(A b n J)).
- intros r N R b n J;exact(Wide b n(B r N R b n J)).
- intros ad R kind;exact(YEL s _ _ ad _ _ Wide(C ad R kind)). }
destruct Two as(h1&p1&r1&z1&D1&A&B&C).
assert(Sub:forall b n,Ymo(fun p k=>(p=c/\k=l) \/(p=hp/\k=dimword 64))b n ->Yc0(Yij c l)top b n).
{ intros b n J;split;[|exact(J c l(or_introl(conj eq_refl eq_refl)))].
pose proof(J hp(dimword 64)(or_intror(conj eq_refl eq_refl)))as Q;unfold Yij,YU in Q.
pose proof(w2n_lt b);lia. }
exists h1,p1,r1,z1;refine(conj D1(conj _(conj _ _))).
- intros b n J;exact(Sub b n(A b n J)).
- intros r N R b n J;exact(Sub b n(B r N R b n J)).
- intros ad R kind;exact(YEL s _ _ ad _ _ Sub(C ad R kind)).
Qed.
Lemma merge_heap_growth {F}(s z:state 64 F)hp h ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Yn z h ->w2n hp<=w2n h.
Proof.
intros C H Lim Run Hz.
destruct(Yie(Yh guestFn_merge_tx_into_block)s z(w2n hp)ret C eq_refl eq_refl eq_refl(ex_intro _ hp(conj H(conj(N.le_refl _)Lim)))Run)as(h1&H1&Le&_).
unfold Yn in Hz,H1;rewrite Hz in H1;injection H1 as<-;exact Le.
Qed.
  Import Qer8 Qeqy QeqH.
Theorem Ymo6(initial b final s z prev:S)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo(Q:word 64->N->Prop)h0 previous prior oldTx oldOwn:mapped initial ->reached QG.entry_call initial Ybb b ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n arr+128 ->w2n buf+64<=w2n tx ->w2n tx<=w2n packet ->48<=w2n arr ->88<=w2n pl ->w2n bs<=w2n arr ->sourceBase<=w2n ws ->Yb7 b tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YiyU b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo Q ->Yj s=Yj final ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yh7 prev h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->YtT prev h0 bs tx previous prior ->Yl s bs 32=Yl prev bs 32 ->memaddrs s=memaddrs prev ->be s=be prev -> (forall br,List.In br previous ->Yl prev bs 32=panSem.Word(Yo br) ->Ycf(YV br)prev s) -> (forall c l,Yn1 prev h0 bs prior c l ->Q c l) ->Ycf Q prev b -> (forall c l,Q c l ->w2n buf+64<=w2n c) -> (forall h old,List.Forall2(YaU s bs)(block_rows++[YaL])old -> (forall r,List.In r old ->YaB s h r) ->forall r,List.In r old ->forall c l,YV r c l ->Yilm h0 previous oldOwn c l) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists item h,YhF final ws bs pl(Ydx arr)(YdL(Ydx arr)item)item/\Yn z h/\ forall t:S,(exists top,Yn t top/\aligned 3 top/\w2n h<=w2n top/\w2n top<=w2n Yy) ->memaddrs t=memaddrs z ->be t=be z ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals final)(strlit "ws") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals final)(strlit "bal_accounts") -> (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals final)(Yag flag)) ->FLOOKUP(globals t)Ybm=Some(ValWord buf) -> (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory t a=memory z a) ->forall i,Yu1 final i ->Yu1 t i.
Proof.
intros M Rb Order Front Small Before Fit K L ArrBuf Room BufTx TxP Cut48 PlLow BsArr WsLow Fields MsgP PacketStop(mid&last&rv&hp0&outer&sources&Rm&Ws&Dir&Floor&Pair&Late&Tail&Exit&_&KeptQ&_&WarmMid&Kept)En At Prev Prefix Limit Registry Field Dom Byte Outer Covers PrevB QLow Blocks Run.
pose proof(eq_trans En Exit)as Fs.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(path_mapped _ _ _ _ Mb Rm)as Mm.
pose proof(YI _ _ _ _ Tail Mm)as Ml.
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Keys:FLOOKUP(globals last)(strlit "ws")=FLOOKUP(globals mid)(strlit "ws")).
{ exact(Yao _ _(proj1 decoder_keeps_ws)(Ybf,mid)(proj1 Mm)ltac:(vm_compute;reflexivity)_ _ Tail). }
set(W:=fun p k=>Q p k \/Yc9 sources p k)in Kept.
destruct(YizO b mid last bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 sources lo W Kept WarmMid MsgP PacketStop)as(X&ws1&item&hp&origin&registry&regions&parts&records&zones&st&ix&Loop&Work&R&Peers&Heads&WX&Name1&Data&Hp&Cat&Group&Accounts&Private&NameS&WidthS&CatS&NameI&ReadyI&RtE&AwayW&ByPacket&LowReads&WReads&Layout&Protected&Based&TxWords&Stable&KeptW&Snap&HighBuf).
rewrite Ws in Name1;injection Name1 as<-.
set(E:=YizN last hp dir registry regions X packet st ix(Ydx arr)item parts zones)in*.
specialize(Layout Keys).
pose proof Loop as((Rt&_) &CoverS&_).
pose proof Rt as(hp1&os&fs&warm&H1&Al&Cap&_&TF&FM&MF&FH&Bs1&Ts1&Bl1&Tr1&_&G1&_).
assert(hp1=hp)by(unfold Yn in Hp,H1;rewrite Hp in H1;now injection H1);subst hp1.
assert(SouE:forall r,List.In r sources ->Yaw r=32 ->Yau E r).
{ intros r I Wd c l p k J Seg;apply(AwayW c l J p k);right;exists r;exact(conj I(conj Wd Seg)). }
assert(TarE:forall q,List.In q prior ->Yaw q=32 ->YaB prev h0 q ->YAF prev bs(Yo q) ->Yau E q).
{ intros q I Wd Rq Tq c l p k J Seg;apply(AwayW c l J p k);left;apply Covers;exists q;exact(conj I(conj Wd(conj Rq(conj Tq Seg)))). }
assert(KeptT:forall q,List.In q prior ->Yaw q=32 ->YaB prev h0 q ->YAF prev bs(Yo q) ->Ycf(YV q)prev s).
{ intros q I Wd Rq Tq c l a Seg Cw.
assert(Qc:Q c l)by(apply Covers;exists q;exact(conj I(conj Wd(conj Rq(conj Tq Seg))))).
transitivity(memory last a);[exact(f_equal(fun u=>memory u a)Fs)|].
rewrite(KeptW c l a(or_introl Qc)Cw),(KeptQ c l a Qc Cw);exact(PrevB c l a Qc Cw). }
destruct(Yizh initial b mid last final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X E M Order Front Small Before Fit K L ltac:(lia)Fields Exit Based TxWords Dir Snap Stable Floor Pair Loop Work R Peers RtE SouE s z prev ret h0 previous prior oldTx oldOwn En At Prev Prefix Limit Registry Field Dom Byte Outer KeptT TarE Blocks Run)as(h&rows1&peers&KeepOwn&Top&Inners).
destruct(Yizi initial b mid last final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X E M Order Front Small Before Fit K L ltac:(lia)Fields Exit Based TxWords Dir Snap Stable Floor Pair Loop Work R Peers RtE SouE s z prev ret h0 previous prior oldTx oldOwn(w2n hp)En At Prev Prefix Limit Registry ltac:(intros top P;unfold Yn in P,Hp;rewrite Hp in P;injection P as<-;lia)Field Dom Byte Outer KeptT TarE Blocks Run)as(bw&CellZ&Placed).
pose proof Top as(Hz&_&_&_&_&BindZ&_&ReadyZ& (GrpZ&_) &_&_&BoundZ&_&_&_&OBz&_).
assert(OwnE:forall c l,E c l ->Qc9i.merge_protected bs tx E c l)by(intros c l J;right;right;exact J).
assert(KeepE:Ycf E last z).
{ intros c l a J Cw;rewrite(KeepOwn c l a(OwnE c l J)Cw);exact(f_equal(fun u=>memory u a)Fs). }
assert(Hs:Yn s hp)by(change(Yn(Yj s)hp);rewrite Fs;exact Hp).
pose proof(merge_heap_growth s z hp h ret(proj1 Ms)Hs Cap Run Hz)as Grow.
assert(InP:E packet 96)by(right;left;split;reflexivity).
pose proof(proj2(proj2(BoundZ packet 96(OwnE _ _ InP))))as PacketH.
assert(Priv:forall c l,Ynj last hp dir registry regions X c l ->E c l)by(intros c l J;left;exact J).
assert(InS:forall c l,YV st c l ->E c l)by(intros c l J;right;right;left;exact J).
assert(InI:forall c l,YV ix c l ->E c l)by(intros c l J;right;right;right;left;exact J).
assert(InC:forall c l,YdL(Ydx arr)item c l ->E c l)by(intros c l J;right;right;right;right;left;exact J).
assert(InD:forall c l,YeW last hp dir parts(Yud last hp dir)zones c l ->E c l)by(intros c l J;right;right;right;right;right;exact J).
exists item,h;split;[|split;[exact Hz|]].
{ refine(YQ0 last final ws bs pl _ _ item PlLow Exit _).
destruct Data as(D1&D2&D3&D4&D5&D6&D7&_).
exact(conj D1(conj D2(conj D3(conj D4(conj D5(conj D6(conj D7(fun _ _ J=>J)))))))). }
intros t(top&Ht&AlT&TopH&CapT)DomT ByteT WsT BalT IdxT KeyT Mark.
assert(Grown:forall x,Yn t x ->w2n h<=w2n x).
{ intros x P;unfold Yn in Ht,P;rewrite Ht in P;injection P as<-;exact TopH. }
destruct(evaluate_invariants _ _ _ _ Run)as(DomZ&_&ByteZ&_).
assert(DomL:memaddrs t=memaddrs last).
{ rewrite DomT,DomZ;exact(f_equal(@memaddrs 64 HostMemory.HostMemory)Fs). }
assert(ByteL:be t=be last).
{ rewrite ByteT,ByteZ;exact(f_equal(@be 64 HostMemory.HostMemory)Fs). }
assert(BalL:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals last)(strlit "bal_accounts")).
{ rewrite BalT;exact(f_equal(fun u=>FLOOKUP(globals u)(strlit "bal_accounts"))Exit). }
intros i Old acc Named heapEnd HEnd.
rewrite BalL,(proj1 Accounts)in Named;injection Named as<-.
pose proof(Ymnu final last i(eq_sym Exit)Old dir(proj1 Accounts)hp Hp)as Steps.
refine(YmmQ t h heapEnd dir i i(Grown heapEnd HEnd)(N.le_refl _)_).
refine(YmnW X origin last s z t t hp h registry regions packet dir i Group Accounts Fs _ eq_refl Grow DomL Mark Steps).
intros c l a J Cw;exact(KeepOwn c l a(OwnE c l(Priv c l J))Cw).
Qed.
End QerJ.
Module QerK.
Import QJ9 QtP QlC QcP Qzj.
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
Import QUQ QWk.
Import QmO QEc.
Import QWc.
Import QmH QlO QVm QUK QV2 QJ9.
Import QWD Q7m.
Import QJG QcP.
Import QcTe Qa9.
Import QqW Qzj Qb5 Qev Qas QeN QT QJ Qab QpH QqH QPv QBj QGa QQj QBs QN QG Qaz QAW Qcv Qae QdB Q69 QQ QaT Qbm QTJ Q2B Q2O Qti QdO QXk Q0C QciA QQL QtP QM1 Qcj6 QlC Qwm Qat Qcng Qad Qcnr Qcno QTs Qq5 Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N QKs QlT Q4x.
Import QJG QcP Q0C QcTe Qa9.
Import QqW Qzj Qb5 Qev Qas QeN QT QJ Qab QpH QqH QPv QBj QGa QQj QBs QN Qat QG Qaz QAW Qcv Qae QdB Q69 QXk QQ Qwm QlC QaT Qbm QM1 Qti QtP QQL Qq5.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QerJ Qer8.
Theorem Ymo7(initial b final s z prev:S)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo h0 previous prior oldTx oldOwn:mapped initial ->reached QG.entry_call initial Ybb b ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n arr+128 ->w2n buf+64<=w2n tx ->w2n tx<=w2n packet ->48<=w2n arr ->88<=w2n pl ->w2n bs<=w2n arr ->sourceBase<=w2n ws ->Yb7 b tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->YiyU b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo(Yn1 prev h0 bs prior) ->Yj s=Yj final ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->Yh7 prev h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) ->w2n h0<=w2n tx ->YtT prev h0 bs tx previous prior ->memaddrs s=memaddrs prev ->be s=be prev ->account_snapshot prev b bs tx ->Ycf(Yn1 prev h0 bs prior)prev b -> (forall c l,Yn1 prev h0 bs prior c l ->w2n buf+64<=w2n c) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->exists item h,YhF final ws bs pl(Ydx arr)(YdL(Ydx arr)item)item/\Yn z h/\ forall t:S,(exists top,Yn t top/\aligned 3 top/\w2n h<=w2n top/\w2n top<=w2n Yy) ->memaddrs t=memaddrs z ->be t=be z ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals final)(strlit "ws") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals final)(strlit "bal_accounts") -> (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals final)(Yag flag)) ->FLOOKUP(globals t)Ybm=Some(ValWord buf) -> (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory t a=memory z a) ->forall i,Yu1 final i ->Yu1 t i.
Proof.
intros M Rb Order Front Small Before Fit K L ArrBuf Room BufTx TxP Cut48 PlLow BsArr WsLow Fields MsgP PacketStop Finished En At Prev Prefix Limit Registry Dom Byte Rows0 PrevB QLow Run.
pose proof Finished as(mid&last&rv&hp0&outer&sources&_&_&_&_&_&_&_&Exit&_&_&Seen&_&Kept).
pose proof Kept as(((X&_&_&_&_& (St&Marks) &_) &_) &_).
pose proof(eq_trans En Exit)as Fs.
pose proof Prev as(_&_&_&_&_&Rows&_&Ready&_).
assert(Whole:account_snapshot prev s bs tx).
{ refine(Yej prev last s bs tx Fs(Ych prev b last bs tx Rows0(Ych b mid last bs tx Seen _))).
exact(conj(YiRG mid last bs tx sources ltac:(pose proof(w2n_lt arr);lia)St)Marks). }
set(spec:=Build_record_table 32 20 24 32).
assert(J:List.In spec block_rows)by(unfold spec;cbn;tauto).
destruct(YA2 _ _ _ Rows spec(in_or_app _ _ _(or_introl J)))as(br&Ib& (_&Field) &_).
pose proof(proj1(proj1 Whole spec J prev h0 br(Ready br Ib)Field(fun _ _ _ _ _=>eq_refl)))as Final.
refine(Ymo6 initial b final s z prev ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo(Yn1 prev h0 bs prior)h0 previous prior oldTx oldOwn M Rb Order Front Small Before Fit K L ArrBuf Room BufTx TxP Cut48 PlLow BsArr WsLow Fields MsgP PacketStop Finished En At Prev Prefix Limit Registry(eq_trans Final(eq_sym Field))Dom Byte _(fun _ _ T=>T)PrevB QLow _ Run).
- intros o I Name.
exact(proj2(proj1 Whole spec J prev h0 o(Ready o I)Name(fun _ _ _ _ _=>eq_refl))).
- intros h old O D r I c l Seg;destruct(N.lt_ge_cases(w2n c)(w2n tx))as[Early|Late];[|left;lia].
right;right;exact(Y6T prev s bs tx h0 previous Rows Ready Whole h old O D r I c l Seg Early).
Qed.
End QerK.
Module QerL.
Import Qcnd.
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
Import QaD Qas QT Qb3 QN Qat Qaz Qae QdB.
Open Scope N_scope.
Import QaT Qau Qat QlC QQ QG QJ QdB Qab Qa9 QN QT.
Import HostMemory.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import Q69 QM1 QG.
Import QFF QVQ Qq5 Q7a Qti QtP QcP QcD QlC Qab QeN.
  Import Qcnf Qco1 Qcno Qaz Qcv.
Import Qco3 QY9 Qcnw QpH QES Qev Qo3 Qag Qb5 Qac Qad.
Definition count_mark_cache(mark:S)bs arr:=YMk mark bs arr/\ (exists dir,YkY mark dir) /\ forall buf,FLOOKUP(globals mark)Ybm=Some(ValWord buf) ->forall w q,Yay mark w q ->YhB bs buf q.
Import QerK Qer8.
Theorem Ymo8(start sys en mark b final s z:S)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item(Q:word 64->N->Prop)v prev Inner:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped start ->reached QG.entry_call start Ybb b ->reached QG.entry_call start(Yh guestFn_merge_tx_into_block)s ->Yj b=Yj en ->Yj s=Yj final ->Yj mark=Yj z ->evaluate(Ybb,b)=(None,final) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->88<=w2n pl ->88<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n buf ->w2n buf+64<=w2n tx ->w2n tx<=w2n packet ->w2n msg+176<=w2n packet ->96<=w2n stop-w2n packet ->sourceBase<=w2n ws ->lo<=w2n bs ->Yb7 b tx ->YizD b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q -> (forall mid,reached Ybb b Ybf mid ->forall a,YBR pl bo lo a ->memory mid a=memory b a) ->w2n pl+64<=w2n bs ->88<=lo ->Yay sys v prev ->YHe sys bs arr(YxA bs prev)Inner -> (forall h,Yn sys h ->w2n h<=w2n tx) ->memaddrs b=memaddrs sys ->be b=be sys ->account_snapshot sys b bs tx -> (forall q,Inner q ->target_clear sys bs tx arr q ->Ycf(YV q)sys b/\(forall c k,YV q c k ->Q c k)) -> (forall c l,Q c l ->w2n buf+64<=w2n c) ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->forall i,(forall mid last rv,reached Ybb b Ybf mid ->evaluate(Ybf,mid)=(Some(panSem.Return rv),last) ->Yu1 last i) ->Yu1 mark i.
Proof.
intros owns M Build Site Frame Fe Exit Run Done PlLo Small Key BO BA Floor ArrBuf Hi Packet Msg Size WsLow L Fields Finished EarlyB PL Lo88 Live(base&h0&previous&prior&oldOwn&oldTx&Top&Low88&More&Prior&Below&Dom&Byte&Slots&Kept&Each)Limit Db Bb Snap Targets QLow KB.
pose proof Live as(h&Ptr&_).
pose proof(N.le_trans _ _ _(Below h Ptr)(Limit h Ptr))as End.
pose proof Top as(_&_&_&_&_&Rows&_&Ready&_).
pose proof(YTu base sys bs tx h0 previous Rows Ready Slots(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(Ready r I)))as Seed.
assert(Sub:forall c l,Yn1 base h0 bs prior c l ->Q c l/\forall a,YD c l a ->memory b a=memory base a).
{ intros c l(q&I&W&R&T&Seg).
destruct(Targets q(Each q I W R T)(YNr base sys h0 oldOwn bs oldTx arr previous prior tx v prev q Top Low88 Live More End Seed I R))as(Keep&In).
split;[exact(In c l Seg)|].
intros a A;exact(eq_trans(Keep c l a Seg A)(Kept q(in_or_app _ _ _(or_intror I))R c l a Seg A)). }
pose proof(YizK b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item(Yn1 base h0 bs prior)Q(fun c l J=>proj1(Sub c l J))Finished)as Scan.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
pose proof(w2n_lt arr).
destruct(Yj0J start b final s z base ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo h0 previous prior oldTx oldOwn M Build ltac:(lia)Floor Small ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ArrBuf ltac:(lia)Hi Packet ltac:(lia)PlLo ltac:(lia)WsLow Fields Msg ltac:(lia)Scan Fe Site Top Low88 End(Prior tx End) (eq_trans(f_equal memaddrs Fe)(eq_trans Df(eq_trans Db Dom)))(eq_trans(f_equal be Fe)(eq_trans Bf(eq_trans Bb Byte))) (Ych base sys b bs tx Seed Snap) (fun c l a J=>proj2(Sub c l J)a) (fun c l J=>QLow c l(proj1(Sub c l J)))Done)as(EndRows&GapKeep&LowKeep&GzCatalog&Lz).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct merge_keeps_names as(Cws&Cba&Cbk&Cix).
pose proof(Yao _ _(proj1 decoder_keeps_ws)(Yh guestFn_merge_tx_into_block,s)(proj1 Ms)Cws _ _ Done)as Kws.
pose proof(Yao _ _(proj1 accounts_key_preserved)(Yh guestFn_merge_tx_into_block,s)(proj1 Ms)Cba _ _ Done)as Kba.
pose proof(Yao _ _(proj1 builder_key_checks)(Yh guestFn_merge_tx_into_block,s)(proj1 Ms)Cbk _ _ Done)as Kbk.
assert(Kix:forall flag,FLOOKUP(globals z)(Yag flag)=FLOOKUP(globals s)(Yag flag)).
{ intros flag;exact(Yao _ _(index_names_closed flag)(Yh guestFn_merge_tx_into_block,s)(proj1 Ms) (Cix flag)_ _ Done). }
cbn[snd]in Kws,Kba,Kbk.
assert(Gz:globals mark=globals z)by exact(f_equal(@globals 64 HostMemory.HostMemory)Exit).
assert(Gs:globals s=globals final)by exact(f_equal(@globals 64 HostMemory.HostMemory)Fe).
assert(BufF:FLOOKUP(globals final)Ybm=Some(ValWord buf)).
{ rewrite(Yao _ _(proj1 builder_key_checks)(Ybb,b)(proj1(path_mapped _ _ _ _ M Build))builder_keeps_buffer _ _ Run);cbn[snd];exact KB. }
assert(BufM:FLOOKUP(globals mark)Ybm=Some(ValWord buf))by(now rewrite Gz,Kbk,Gs).
pose proof(proj1 GzCatalog)as(top&_&_&_&Pt&Al&Cap&_).
assert(Heap:forall h1,Yn z h1 ->exists h2,Yn mark h2/\aligned 3 h2/\w2n h1<=w2n h2/\w2n h2<=w2n Yy).
{ intros h1 Hz;unfold Yn in Hz;rewrite Pt in Hz;injection Hz as<-.
exists top;split;[unfold Yn;now rewrite Gz|exact(conj Al(conj(N.le_refl _)Cap))]. }
assert(WsM:FLOOKUP(globals mark)(strlit "ws")=FLOOKUP(globals final)(strlit "ws"))by(now rewrite Gz,Kws,Gs).
assert(BalM:FLOOKUP(globals mark)(strlit "bal_accounts")=FLOOKUP(globals final)(strlit "bal_accounts"))by(now rewrite Gz,Kba,Gs).
assert(IdxM:forall f,FLOOKUP(globals mark)(Yag f)=FLOOKUP(globals final)(Yag f))by(intros;now rewrite Gz,Kix,Gs).
destruct(Ymo7 start b final s z base ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo h0 previous prior oldTx oldOwn M Build ltac:(lia)Floor Small ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ArrBuf ltac:(lia)Hi Packet ltac:(lia)PlLo ltac:(lia)WsLow Fields Msg ltac:(lia)Scan Fe Site Top Low88 End(Prior tx End) (eq_trans(f_equal memaddrs Fe)(eq_trans Df(eq_trans Db Dom)))(eq_trans(f_equal be Fe)(eq_trans Bf(eq_trans Bb Byte))) (Ych base sys b bs tx Seed Snap) (fun c l a J=>proj2(Sub c l J)a) (fun c l J=>QLow c l(proj1(Sub c l J)))Done)as(next&h1&_&Hz&Refresh).
intros i ScanAt.
destruct Scan as(mid&last&rv&hp0&outer&sources&Rm&_&_&_&_&_&Tail&ExitS&_).
refine(Refresh mark(Heap h1 Hz) (f_equal memaddrs Exit) (f_equal be Exit)WsM BalM IdxM BufM(fun a _ _=>f_equal(fun u=>memory u a)Exit)i(Ymnu last final i ExitS(ScanAt mid last rv Rm Tail))).
Qed.
End QerL.
Module QerM.
Import Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP QlC QB0 QcP Qzj Qau.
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
Import QY.
Import QUQ QWk.
Import QmO QdO QEc QtP QcP.
Import Qb9 Qc1 QbR QpH Qd3 QQj Qu9 QCc QuJ Qcv QbU QWc QPv QqU QmH QBj QcD Qn9 QlO QtM QVm QUK QBs QqH Qlq QFn QAW Qb5 Qzj QdB QV2 Qyq QBD Qa9 QEj QJ9 Qla QKs QTs QB0 QlC QaD Qev Qas QeN QT Qb3 Qan Qht QzC QCP Qba QnJ Qai QJ Qab QGa QN Qau QG Qaz QvS QfA QdZ Qat QaT QU Qae QWD.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma apart_inside(q:word 64)n b len p k:YU b len q n ->w2n q<=w2n p ->w2n p+k<=w2n q+n ->YU b len p k.
Proof. unfold YU;lia. Qed.
  Import Qco4 Qah QQ QJ QbR QfA QerL Qer8.
Definition Ymo9(b en mark final:S) :=forall s z ret,reached YaY en(Yh guestFn_merge_tx_into_block)s ->Yj s=Yj final ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Yj mark=Yj z ->forall i,(forall mid last rv,reached Ybb b Ybf mid ->evaluate(Ybf,mid)=(Some(panSem.Return rv),last) ->Yu1 last i) ->Yu1 mark i.
Theorem YmoA(mark:S)Inner input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX(Q:word 64->N->Prop):let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->reached YaY en Ybb b ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals b)Ybm=Some(ValWord buf) ->FLOOKUP(globals b)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock final ->Yjp b bs tx buf arr ->Ye3 b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->Ya1 start ws ->YbF b msg ->Yj b=Yj en ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Yay en ws item ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->96<=w2n stop-w2n packet ->Ym6 tailfin en tx packet ->YpN(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yay sys v prev -> (forall w0 i w q,Yay sys w0 i ->Yay en w q ->Yo7 tx i q) ->YzB b ->YrP sys b ->(forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix) /\Yau(YV ix)prev) ->Yb7 b tx ->named_storage_index_covered b initialX ->Yc3 b bs tx buf arr msg owns initialX ->Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=> (exists origin registry regions,Yd6 initialX origin b hp registry regions packet/\YgV b hp dir registry regions initialX/\ YlM registry regions records zones/\ (forall c k,regions c k ->(c=packet/\ k=96) \/ (Ymv tx prev c k/\(forall p0 k0,Q p0 k0 ->YU p0 k0 c k))) /\ forall ad r,registry ad r -> (forall c k,YV r c k ->Ymv tx prev c k/\(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)) /\Ymv tx prev ad 24/\(forall p0 k0,Q p0 k0 ->YU p0 k0 ad 24)) /\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\Yry b hp parts records zones ix) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->evaluate(Ybb,b)=(None,final) ->let High:=YdL(Ydx arr)item in Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) -> (forall c len,Q c len ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YV q c len) ->Ydp b dir(Ymo Q) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)) -> (forall c len,Q c len ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)) ->w2n bs+80<=w2n bo ->YHe sys bs arr(YxA bs prev)Inner ->memaddrs b=memaddrs sys ->be b=be sys ->account_snapshot sys b bs tx -> (forall q,Inner q ->target_clear sys bs tx arr q ->Ycf(YV q)sys b/\(forall c k,YV q c k ->Q c k)) ->FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->Ymo9 b en mark final.
Proof.
intros owns D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run High.
intros InputOrder Sponge DirFloor Words Each Limit0 End0 Carry BsBo Registry Dom Byte Snap Targets CellName LogName BufferName.
assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_&_&_&_&_&_&_&_&T&FM&_);lia. }
pose proof OldCache as(h&Ptr&_).
pose proof(YizF input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run InputOrder Sponge DirFloor Words Each Limit0 End0 Carry)as(Finished&EarlyB).
intros s z ret Site Fe Done Exit.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(reached_trans _ _ _ _ _ _ Root Sys)as Path.
pose proof(proj1 Work)as FloorWs.
assert(Mn:sourceBase<=w2n YG)by(vm_compute;discriminate).
pose proof(proj1 Ord)as Key.
assert(PlLo:88<=w2n pl)by(change(w2n YG)with 2701132496 in Sponge;lia).
exact(Ymo8 start sys en mark b final s z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws lo item Q v prev Inner M(reached_trans _ _ _ _ _ _ Path Build) (reached_trans _ _ _ _ _ _ Path Site)Frame Fe Exit Run Done PlLo ltac:(lia)Key BO BoArr88 ArrFloor ArrBuf Hi TxPacket FitPacket Size ltac:(lia)L Name Finished EarlyB PL ltac:(unfold lo;change(w2n YG)with 2701132496;lia)OldCache Registry Limit Dom Byte Snap Targets(fun c l J=>proj1(Each c l J))KB).
Qed.
End QerM.
Module QerN.
Import Qcml QSw Qcb QaI Qcn3 Q8k QIe Qcmm Qcn2 QZv Qla Qcn4 QmO QlT Qbk Qak Qac QA2 QR3 Qtx QH0 QfA QSq Q7a Qe5 Qaj QQ QGg QGs QFx QaU Qti Qcnd Qcne QFF Qq5 QVQ QJ9 QtP QlC QB0 QcP Qaa Qau.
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
Import Qaf QY QH0.
Import QUQ QWk Qcr.
Import QmO QdO QEc QtP QcP.
Import Qaa Qb9 Qc1 QbR QpH Qd3 QQj Qu9 QCc Qcv QbU QWc QPv QmH QBj QcD Qn9 QlO QVm QUK QBs QqH Qlq QFn QAW Qb5 QOH QdB QV2 Qa9 QJ9 Qla QKs QTs QB0 QlC QaD Qev Qas QeN QT Qb3 Qan Qht QzC QCP Qba QnJ Qai QJ Qab QaR QN Qau QG Qaz QvS QfA QdZ Qat QaT QU Qae QWD QSq.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma apart_inside(q:word 64)n b len p k:YU b len q n ->w2n q<=w2n p ->w2n p+k<=w2n q+n ->YU b len p k.
Proof. unfold YU;lia. Qed.
  Definition ordinary_scan_entry(sys out en b:S)bs pl rows n bo arr:=exists tx log buf cell dir floor packet stop msg fence first tailfin prev v initialX hp0 registry oldRegions private(Inner:table_instance->Prop),let Q:=YGN Inner in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in w2n arr+128<=floor/\ YbF b msg/\ Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ (forall w q,Yay en w q ->Ylg bs arr tx packet q) /\ YhB bs buf prev/\ Yin sys(Yc0(YhD sys)) /\ Ycf(Yixp sys dir)sys en/\ Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop/\ 96<=w2n stop-w2n packet/\ YpN(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first/\ Yixm sys bs arr buf v prev Inner hp0 registry oldRegions private/\ Ycf private sys b/\ (forall w0 i w q,Yay sys w0 i ->Yay en w q ->Yo7 tx i q) /\ (forall p,FLOOKUP(globals sys)(Yag true)=Some(ValWord p) ->YRc sys b p) /\ (forall h,Yn sys h ->w2n h<=w2n tx) /\ Yb7 b tx/\named_storage_index_covered b initialX/\ Yc3 b bs tx buf arr msg owns initialX/\ Yd2 b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(fun hp parts records zones=>YZh(YA6 private)initialX hp0 hp packet/\ YlM registry oldRegions records zones/\ exists ix,FLOOKUP(globals b)(Yag true)=Some(ValWord(Yo ix)) /\ Yaw ix=60/\Yry b hp parts records zones ix) /\ Ya out(strlit "pl")pl/\w2n msg+176<=w2n packet/\ (forall c l,Q c l ->Y7 b bs tx msg fence first(fun p k=>owns p k \/(p=c/\k=l))) /\ account_snapshot sys b bs tx/\ Ycf Q sys b/\ FLOOKUP(globals sys)(strlit "ws")=Some(ValWord cell) /\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log).
Definition ordinary_scan_sites(start sys en:S)bs pl rows n bo arr:=forall out,reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->forall world,FLOOKUP(globals en)(strlit "ws")=Some(ValWord world) ->Ya1 start world ->forall b final,reached YaY en Ybb b ->Yj b=Yj en ->evaluate(Ybb,b)=(None,final) ->forall hp item,Yn b hp ->YbY b hp world item ->YiwF b world bs arr item ->ordinary_scan_entry sys out en b bs pl rows n bo arr.
Import Qwv QeF QbF QerM Qer8.
Theorem YmoB input ctxt s0 fuel(sys en mark:S)bs pl rows n bo arr lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yae sys ->reached Yae sys YaY en ->evaluate(YaY,en)=(None,mark) ->lower<=clock mark ->Ybe start pl ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr -> (exists cell,YbR sys bo arr pl rows n bs cell) ->ordinary_scan_sites start sys en bs pl rows n bo arr ->YdM start en bs arr ->forall i,(forall mid last rv,reached Yae sys Ybf mid ->evaluate(Ybf,mid)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yu1 last i) ->Yu1 mark i.
Proof.
intros D start M Base U P TxPath ToEn Inc Time NibOrder Sponge PL Key BO Bound BA Prior Sites.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YG)with 2701132496 in Sp.
pose proof(reached_trans _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YAq start en(proj1 M)R)as(out&Root&Sys).
assert(Both:forall world,FLOOKUP(globals en)(strlit "ws")=Some(ValWord world) ->Ya1 start world ->forall b final,reached YaY en Ybb b ->Yj b=Yj en ->evaluate(Ybb,b)=(None,final) ->forall hp item,Yn b hp ->YbY b hp world item ->YiwF b world bs arr item ->Ymo9 b en mark final).
{
intros ws W Work b final Build Frame Run hp item Ptr WC Seed.
destruct(Sites out Root Sys ws W Work b final Build Frame Run hp item Ptr WC Seed)as(tx&log&buf&cell&dir&floor&packet&stop&msg&fence&first&tailfin&prev&v&initialX&heap0&savedRows&savedRegions&Private&Inner&ArrFloor&Warm&Entry&Positions&Buffer&PrevReads&DirKeep&SourcePub&Size&Iterator&Archive&PrivateKeep&Move&Header&Limit&Name&Index&Workspace&RawInput&PLName&FitPacket&Watch&Snap&Keep&CellName&LogName).
destruct Archive as(Ksys&StRow&Saved&OldCache&Registry&Installed&Pair0&Archived&IndexGap).
pose proof(reached_trans _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys)by(pose proof(Yas _ _ _ _ ToEn);pose proof(evaluate_clock _ _ _ _ Inc);lia).
destruct(Y4H start sys lower M Base U P TxPath Tsys)as(setup&baseFloor&_&Route&Code).
assert(Names:forall key,List.In key Y2v ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YDD _ _ _ Code Route key J).
exact(YDD _ _ _ Code(reached_trans _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_&h1&p1&r1&z1&o1&f1&i1&_& (_&Tab&_) &_).
rewrite<-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yj en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite<-Frame;exact Tab. }
pose proof Prior as(catalogCell0&Cat0).
destruct(Y32 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)as(KeyDir&DirFrame).
destruct(Y6K start sys lower _ b dir buf M Base U P TxPath Tsys ToB DirName Ksys)as(DirBuf&IXLow&Keys).
assert(KB:FLOOKUP(globals b)Ybm=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell&_&_& (hcat&jcat&kcat&members&acct&Hcat&_&Kcat&Align&ArrBuf&EndBuf&_) &_).
change(FLOOKUP(globals sys)Ybm=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as<-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(Y6z sys b hcat Hcat(StRow hcat Hcat) (Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
assert(GapPrivate:forall c l,YGN Inner c l ->forall p k,Private p k ->YU c l p k).
{ intros c l(q&Iq&Seg)p k Part.
destruct(Installed q Iq)as((_&Sep&_) &_).
destruct(Sep p k c l Part Seg);[now right|now left]. }
pose proof(Y8E sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first v prev heap0 savedRows savedRegions Private initialX(YGN Inner)Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yaj bs tx)by(unfold Yaj;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0&os&fs&ws0&_&_&_&_&EndTx&StartMsg&_) &_).
unfold sourceBase;lia. }
assert(Published:Ym6 tailfin en tx packet).
{ destruct SourcePub as(RunTabs&SameD&SameB&Words0&Keys0).
pose proof(w2n_lt stop).
exact(YUK tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YU bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YU;lia. }
unfold YU in Gap;lia. }
set(Q:=YGN Inner).
assert(Each:forall c l,Q c l ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YV q c l).
{ intros c l(q&Iq&Seg).
destruct(Installed q Iq)as((Pos&_) &Clear).
split;[exact(proj1(proj2(Pos c l Seg)))|exists q;exact(conj(Clear tx Limit)Seg)]. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(Y6A sys b bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_&top&ps&rs&zs&old&fresh&accIndex&Htop&_&_&_&_&_&_&IName&_&_&IReady&_).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1&os&fs&ws1&Pt&_&_&_&TxEnd&StartMsg&MsgEnd&EndTop&_) &_).
pose proof Htop as TopHeap;unfold Yn in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as<-;lia. }
assert(HeadPtr:Yn en top).
{ change(Yn(Yj en)top);rewrite<-Frame;exact Htop. }
destruct(YZr sys en dir tx top DirFrame Ms HeadPtr Limit TopTx(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))as(AcOrigin&Transfer).
pose proof(YTP sys b(Yyw sys en b AcOrigin(YAG en b Frame))Origin Pair0)as Pair.
destruct(Y2o sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache&Limits).
assert(ReadsB:forall c l,Q c l ->Ydp b dir(Yij c l)).
{ intros c l(q&Iq&Seg).
destruct(Installed q Iq)as((Pos&_) &_).
apply(YWH en b dir(Yij c l)Frame).
exact(YisD en dir(Yij c l)tx(Transfer _(proj2(proj2(Pos c l Seg))))). }
assert(Limit0:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YU p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0(q&Iq&Seg).
destruct(Installed q Iq)as((_&_&Away) &_).
destruct(Away h ix Hix Nm Rd c k p0 k0 Piece Seg);[now right|now left]. }
assert(Carry:forall c len,Q c len ->Yjo b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c/\k=len)).
{ intros c len J;exact(YUJ b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len Tabs(Watch c len J)(ReadsB c len J)). }
assert(Targets:forall q,Inner q ->target_clear sys bs tx arr q ->Ycf(YV q)sys b/\(forall c k,YV q c k ->Q c k)).
{ intros q Iq _;split.
- intros c k a Seg Cell;exact(Keep c k a(ex_intro _ q(conj Iq Seg))Cell).
- intros c k Seg;exists q;auto. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (HeadP&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yn in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k Rsite Piece);lia. }
pose proof Work as(_&_&_&nib&N&_).
assert(Nib:FLOOKUP(globals b)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 fuel out b _ D Root(reached_trans _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&Rsite&Wsite).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YQV sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
assert(LiveEntry:Yay en ws item).
{ pose proof Entry as(w0&i0&_&_&Live&_).
pose proof(Ypm en b w0 i0 Live(f_equal(@Yx _)Frame) (f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h&HeapB&Al&Cap&Low&Name0&_).
unfold Yn in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as<-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as<-.
assert(Same:Yay b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_& ->);exact Live. }
pose proof(YaP _ _ _ _ Build)as T;rewrite Inc,Run in T;cbn[snd]in T.
exact(YmoA mark Inner input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P ltac:(lia)Cb Rb BA ArrBuf ArrFloor ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator OldCache Move Pair Origin Limit Old Name Index Workspace Input PLName FitPacket Run NibOrder Sponge ltac:(lia)Words Each Limit0 End0 Carry Bound Registry Dom Byte Snap Targets CellName LogName Ksys).
}
intros Cache i Scan.
pose proof Cache as(_&ws&_&_&Work& (W&_) &_).
pose proof Prior as(cell&_&_&_&top&dir&parts&records&zones&buf&floor&_&_&_&Span&_).
pose proof(w2n_lt top).
destruct(Y27 start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cache W)as(hp&item&Pt&WC&Seed).
destruct(YXM en mark(YN _ _(proj1 M)_ _ R)Inc)as(b&final&s&z&ret&Build&Run&Frame&Site&Fe&Done&Exit&_).
refine(Both ws W Work b final Build Frame Run hp item _ _ _ s z ret Site Fe Done Exit i _).
+change(Yn(Yj b)hp);rewrite Frame;exact Pt.
+change(YbY(Yj b)hp ws item);rewrite Frame;exact WC.
+change(YiwF(Yj b)ws bs arr item);rewrite Frame;exact Seed.
+intros mid last rv Visit Tail;refine(Scan mid last rv _ Tail _).
eapply reached_trans;[exact ToEn|];eapply reached_trans;[exact Build|exact Visit].
exact(N.le_trans _ _ _ Time(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Build Visit)Inc Tail)).
Qed.
End QerN.
Module QerO.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QJ QY Qaw Qcy Qb6 Qak Qem QaI QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qcy Qha Qef QhA Qkb QzZ QaH Qap QfF QT QU Qqh QeF Qlf Qa9 QaQ Qab QbU QvP Qh5 QyK QaM QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qti QmH QY QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdLF QdPU QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QepN Qept.
  Import words.
Import finite_map.
Import QU Qer0 QcR Qej Qer2 QerN Qer8 QH1.
Theorem YmoC:covered_starts(fun _ _ s0 k=>forall sys inc i mark,reached QG.entry_call(set_clock k s0)Yae sys ->reached Yae sys YaY inc ->Ya sys(strlit "index")(n2w i) ->i<=8171 ->Yu1 sys i ->evaluate(YaY,inc)=(None,mark) ->Yu1 mark(i+1)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 1 _ Ycn)(Yi9 1 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)sys en i last Root At Name Small Prior Run.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock(k+1)s0)M B(Yfb _(proj1 M)Sites))as(U&P).
destruct(Ycd _ _ _ U P)as(U1&P1).
pose proof(YkMz input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
pose proof(Yg3 1 _ _ _ _ Root)as R.
pose proof(Yg3 1 _ _ _ _ At)as Route.
pose proof(YHf 1 _ _ _ _ Run ltac:(discriminate))as Inc.
pose proof(Yas _ _ _ _ Route)as T4.
pose proof(evaluate_clock _ _ _ _ Inc)as T1.
assert(Tz:1<=clock(Ycw 1 last))by exact(N.le_add_l _ _).
set(start:=set_clock(k+1)s0).
set(u:=Ycw 1 sys)in*;set(inc:=Ycw 1 en)in*.
destruct(Scans u inc R Route ltac:(lia))as(out&bo&arr&pl&rows&n&bs&cell&Origins&State&Selected&Work).
pose proof(proj1 Origins)as Places.
destruct(YvL input ctxt s0(k+1) (1)u bo arr pl rows n bs cell D U1 P1 Places R ltac:(lia)State)as(((_&Nib&_) &_) &BO&_).
assert(Before:YdM start inc bs arr).
{ pose proof State as(((Cat&Cache&_) &_) &_).
destruct(YAq start inc(proj1 M) (reached_trans _ _ _ _ _ _ R Route))as(o&Init&To).
refine(Y1p start u o inc inc bs pl rows n bo arr M R Route(ex_intro _ cell Cat)Cache _).
destruct(YJ4 out start u o inc inc bo arr pl rows n bs cell M(Yaa _ _ _ D)R State Places Init Route Selected Work)as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0&_&_&_&_&_&_&Sponge&Key&Bound).
pose proof State as(((Cat&_) &_) &_).
pose proof Cat as((_&Low&PL&_) & (idx&h&key&log&bs0&tab&_&_&_&_&_&_&_&BA&_) &_).
refine(YmoB input ctxt s0(k+1)u inc(Ycw 1 last)bs pl rows n bo arr 1 D M B U1 P1 R Route Inc Tz Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat)_ Before(i+1)_).
- intros o Init To world W Workspaces b final Build Frame Call hp item Ptr WC Seed.
destruct(YJ4 out start u o inc b bo arr pl rows n bs cell M B R State Places Init Route Selected(YjXY out u inc b bs pl rows n bo arr Frame Work))as(tx0&log0&buf0&cell0&dir0&floor0&stop0&msg0&fence0&first0&tailfin0&prev0&v0&initialX0&hp0&registry0&oldRegions0&private0&Inner0&All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0;exact All.
- intros mid finish rv Hit Tail.
intro Time.
pose proof(evaluate_clock _ _ _ _ Tail)as C.
exact(proj2(Ymnc input ctxt s0(k+1)0 D U1 P1 Scans u mid i Name ltac:(lia)Prior R Hit ltac:(lia))finish rv Tail Time).
Qed.
End QerO.
Module QerP.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ Qak Qem QeN Qfl Qso Qwq QsZ QPV.
Open Scope N_scope.
Import Qdc QPM QaP QaX QWA QbY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT Qcb Qqh Qae Qlf Qa9 QaQ Qab QbU QvP Qh5 QyK QZ QaM QQ QbF QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QepN Qept.
  Import words.
Import finite_map.
Import Qer0 QPM Qer2 Qab Qer8 QeqH QdFX Qcb Qpa Qbg Qae.
Lemma YmoD(s t:S)tab bits(P Q:word 64->Prop):Yk97 s t ->(forall v,P v ->Q v) ->Yhr s tab bits P ->Yhr t tab bits Q.
Proof.
intros(Dom&_&Mem&_)Next(ns&nx& (D1&H1) & (D2&H2) &Terms).
exists ns,nx;split;[split;[rewrite Dom;exact D1|unfold Yl;rewrite Mem;exact H1]|].
split;[split;[rewrite Dom;exact D2|unfold Yl;rewrite Mem;exact H2]|].
intros i v Small A B;unfold YfZ in A,B;rewrite Mem in A,B;exact(Next v(Terms i v Small A B)).
Qed.
Lemma YmoE(s t:S)i:Yk97 s t ->Yu1 s i ->Yu1 t i.
Proof.
intros Frame Old dir G hp H.
pose proof Frame as(_&_&Mem&Keys).
rewrite(Keys(strlit "bal_accounts")ltac:(unfold Yk96,Yha;do 9 right;left;reflexivity))in G.
unfold Yn in H;rewrite(Keys _(or_introl eq_refl))in H.
refine(YmoD s t _ _ _ _ Frame _(Old dir G hp H)).
intros rec Slots T At;rewrite Mem in At.
refine(YmoD s t _ _ _ _ Frame _(Slots T At)).
intros l Steps;refine(YmmS s t l hp i _(fun a _=>Mem a)(fun _ _ _ a _ _ _ _=>Mem a)Steps).
destruct Steps as(d&n&cap&_&_&_&Lo&Hi&_);pose proof(w2n_lt hp);lia.
Qed.
Theorem YmoF(start en fin:S)rv i:mapped start ->reached QG.entry_call start Yae en ->evaluate(Yae,en)=(Some(panSem.Return rv),fin) -> (forall inc mark,reached Yae en YaY inc ->evaluate(YaY,inc)=(None,mark) ->Yu1 mark i) ->Yu1 fin i.
Proof.
intros M Root Tx Merge.
destruct(Yk9A start en fin rv 0 M Root Tx(N.le_0_l _))as(site&ls&mid&val&_&_&_&_&_&_&_&_&inc&Route&cut&mark&_&_&_&Call&_&Settle).
exact(YmoE mark fin i Settle(Merge inc mark Route Call)).
Qed.
End QerP.
Module QerQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QN QT QU QQ Qac QG QJ Qak.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import QbY QlY QaX QbN QEX QPM QaP Qab.
Theorem decoder_frame_index {F}(start u:state 64 F):mapped start ->reached QG.entry_call start YHy u ->exists iter ls rv last,reached QG.entry_call start YdC iter/\reached YdC iter YHy u/\ QJ.entry_call iter(strlit "decode_transaction")decode_args Yln ls One/\ evaluate(Yln,set_locals ls(dec_clock iter))=(Some(panSem.Return rv),last) /\ Yj u=Yj last/\FLOOKUP(locals u)(strlit "i")=FLOOKUP(locals iter)(strlit "i").
Proof.
intros M Site;destruct(YeX _ _ _ _ start u iteration_dispatch_route(proj1 M)Site)as(iter&At&p&cont& [= <-] &Bind&q&mid& [= <-] &Sk&q2&z& [= <-] &Left&_& <-).
assert(Run:evaluate(panLang.Skip,cont)=(None,mid))by(inversion Sk;subst;assumption).
rewrite evaluate_eqn in Run;injection Run as<-.
assert(Eq:z=cont)by(inversion Left;subst;reflexivity).
subst z;pose proof(path_mapped _ _ _ _ M At)as Mi.
destruct(Ymq[seq_second;seq_first]YcpG _ _ _ _ _ YHy iter cont iteration_dispatch_route(proj1 Mi)Bind)as(pc&ls&rt&rv&last&Enter&Eval& ->).
destruct Enter as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "decode_transaction")=Some([(strlit "p",One);(strlit "len",One)],(Yln,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 Mi),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
exists iter,ls,rv,last;split;[exact At|split;[|split;[exists vs;auto|split;[exact Eval|]]]].
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact Bind]|exact Sk]|exact Left]. }
repeat split;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT QG QQ QJ Qak Qem QeN Qfl Qso Qwq QsZ QPV.
Open Scope N_scope.
Import Qdc QPM QaP QEX QaX QWA QbY QlY Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF QT QU Qqh Qa9 QaQ Qab QvP Qh5 QyK QaM QQ QbF Qac QJ QN QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QUM QdPU QdPu QdPw QXS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QepN Qept.
  Import words.
Import finite_map.
Import QU Qer0 QPM Qer2 Qab Qer8 Qer9.
Section History.
Context(start:S).
Hypothesis M:mapped start.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->Yu1 init 0.
Hypothesis Decode:forall u v rv i,reached QG.entry_call start Yln u ->evaluate(Yln,u)=(Some(panSem.Return rv),v) ->Yu1 u i ->Yu1 v i.
Hypothesis Body:forall u v rv i,reached QG.entry_call start Yae u ->Ya u(strlit "index")(n2w i) ->i<=8171 ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->Yu1 u i ->Yu1 v(i+1).
Hypothesis Limit:forall init head j,reached QG.entry_call start(Seq Yeb Yfs)init ->earlier_transactions init head j ->N.of_nat j<=8171.
End History.
End QerQ.
Module QerR.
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
Import QT QJ QbY QQ Qai Qdc Qak QY QG.
Import alignment.
Import QnE QPM QaP QP4 QaX QbW QlY QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY QlY Qh5 Qas QET QaM Qak QG QT QJ QQ Qaf QU Qai Qow QOD QaQ Qha Qef QhA Qkb QY QzZ QaH Qab Qap QfF.
Import finite_map alist.
Import QT QU Qqh QQ Qai Qaf QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qti QmH QY QRP QFF QqH QGs QnE QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qai QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QQ QJ QY Qai Qak Qem QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QU QT QQ QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab Qak Qaf QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS QepN QdTm Qept Qepv Qepw.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import words.
Import finite_map.
Import Qeqz QerC QerD QerG QbY QlY QaX QnE QPM QP4 QY QaP QbW Qab.
Import Qer7 QLC Qer2 QerI QerH QerO QerP Qer8 QerQ Qer9.
Section History.
Context(start:S).
Hypothesis M:mapped start.
Hypothesis Base:base_addr start=n2w 2701131776.
Hypothesis U:YC QG.entry_call start 0.
Hypothesis P:YB QG.entry_call start 0.
Hypothesis Seed:forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->Yu1 init 0/\Ymo2 init.
Hypothesis Body:forall u v rv i,reached QG.entry_call start Yae u ->Ya u(strlit "index")(n2w i) ->i<=8171 ->evaluate(Yae,u)=(Some(panSem.Return rv),v) ->Yu1 u i ->Yu1 v(i+1) /\Ymo2 v.
Hypothesis Limit:forall init head j,reached QG.entry_call start(Seq Yeb Yfs)init ->earlier_transactions init head j ->N.of_nat j<=8171.
Lemma YmoG init head j:reached QG.entry_call start(Seq Yeb Yfs)init ->earlier_transactions init head j ->N.of_nat j<=8171 ->Yu1 head(N.of_nat j) /\Ymo2 head.
Proof.
intros R Hist;induction Hist;intro Bound;[exact(Seed _ R)|].
rewrite Nat2N.inj_succ in Bound|-*.
assert(At:reached QG.entry_call start Yeb prior)by(eapply reached_trans;[eapply reached_child;[exact R|apply seq_left_run]|exact(Y1U _ _ _ Hist)]).
pose proof(reached_trans _ _ _ _ _ _ At(QLC.active_transaction_iteration prior H))as Iter.
pose proof(YcpU _ _ _ Hist(YcpT _ _ M R))as Id.
destruct(Ymnt(dec_clock prior)s _(YN _ _(proj1 M)_ _ Iter)Id H0)as(d&z&en&last&val&ret&D&Run&Fd&E&Name&Fe&Call&Fl).
destruct(IHHist R ltac:(lia))as(L0&A0).
pose proof(Ymo5 start d z val _ M Base U P(reached_trans _ _ _ _ _ _ Iter D)Run(Ymo3 prior d Fd A0)(Ymnu prior d _ Fd L0))as Dz.
pose proof(Body _ _ _ _(reached_trans _ _ _ _ _ _ Iter E)Name ltac:(lia)Call(Ymnu z en _ Fe Dz))as B.
replace(N.succ(N.of_nat j))with(N.of_nat j+1)by lia;exact(conj(Ymnu last s _ Fl(proj1 B))(Ymo3 last s Fl(proj2 B))).
Qed.
Theorem YmoH:Ymnv start.
Proof.
intros en i Root Name Small.
destruct(YcpN start en M Root)as(u&Site&Called&_&_&_&Ix).
assert(Fen:Yj en=Yj u)by(inversion Called;subst;reflexivity).
destruct(decoder_frame_index start u M Site)as(iter&ls&rv&last&At&To&Enter&Run&Fu&Iu).
destruct(YkM _ _ _ _ _(proj1 transaction_loop_origins)(proj1 M)At eq_refl)as(head&Loop&Edge).
inversion Edge;subst.
destruct(YcpF start head M Loop)as(init&j&R&Hist).
pose proof(Limit _ _ _ R Hist)as J.
pose proof(YcpU _ _ _ Hist(YcpT _ _ M R))as Id.
unfold Ya in Name,Id;rewrite Ix,Iu in Name.
change(FLOOKUP(locals head)(strlit "i")=Some(ValWord(n2w i)))in Name.
rewrite Id in Name;injection Name as Eq.
change(dimword 64)with 18446744073709551616 in Eq.
rewrite(N.mod_small(N.of_nat j)),(N.mod_small i)in Eq by lia;subst i.
pose proof(YmoG init head j R Hist J)as Ih.
assert(Rd:reached QG.entry_call start Yln(set_locals ls(dec_clock(dec_clock head))))by(eapply reached_child;[exact At|apply bound_run with(rt:=One);exact Enter]).
pose proof(Ymo5 start _ _ _ _ M Base U P Rd Run(Ymo3 head(set_locals ls(dec_clock(dec_clock head)))eq_refl(proj2 Ih)) (Ymnu head(set_locals ls(dec_clock(dec_clock head)))_ eq_refl(proj1 Ih)))as Iz.
exact(Ymnu last en _(eq_trans Fen Fu)Iz).
Qed.
End History.
End QerR.
Module QerS.
Import QeN Qef QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qag QU.
Import Parameters.
Import QG QaA QQ.
Import SourceSemantics.
Import Qac.
Import lemmas.
Import alignment.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QYB QYO QbY Qac QdO Qab QaQ QsD QT Qag QU Qcb QlG QQ Qc4 QJ QN Qei QjP QaA QED Qat Qau QiN Qas QG Qa9 Qae Qai QaT Qqh.
Import HostMemory.
Import Qt5 QNq.
Import QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb QcqP QG QJ QN QT QU QQ Qac Qai QbY QlG Qc4 Qcb Qae Qh5.
Import QPz Qcb QjP Qc4 QsD QcqI.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
  Import Qer8 Qeqy QIe Qcb Qae.
Import Qsj Qau.
Section Walk.
Variables(start:state 64 HostMemory.HostMemory)(bo arr pl rows:word 64)(n:word 64)(bs cell:word 64).
Hypothesis BlockLow:w2n bs+80<=w2n bo.
Hypothesis KeyLo:w2n bs+80<=w2n(YE bs).
Local Abbreviation W s:=(count_state start s bo arr pl rows n bs cell).
Lemma YmoI s t hp:mapped s ->evaluate(YpM,s)=(None,t) ->W s ->Yn s hp ->Yn t hp/\globals t=globals s/\YZL s t hp bs.
Proof.
intros M Run C H0;destruct(Yj9u start bo arr pl rows n bs cell BlockLow KeyLo s C)as(q&H&Lim&Room&Low&Bs).
unfold Yn in H,H0;rewrite H0 in H;injection H as<-.
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Offset:Ya en(strlit "offset")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->globals last=globals s/\memory last a=memory s a)by(intros a Safe;exact(YYn en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
assert(G:globals last=globals s)by(apply(proj1(Effects bs ltac:(left;lia)))).
split;[unfold Yn;change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;exact H0|].
exact(conj G(fun a _ _ Safe=>proj2(Effects a Safe))).
Qed.
Variable lower:N.
Hypothesis Mapped:mapped start.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Paired:YC QG.entry_call start lower.
Hypothesis Saved:YB QG.entry_call start lower.
Lemma YmoJ s t u i:lower<=clock t ->reached QG.entry_call start Qc4.fresh_tx_call s ->evaluate(Qc4.fresh_tx_call,s)=(None,t) ->evaluate(YpM,t)=(None,u) ->W s ->W t ->Yu1 s i ->Yu1 u i.
Proof.
intros Cut At Run Anc Cs Ct Old.
pose proof(evaluate_clock _ _ _ _ Run)as Clock.
destruct(Ys3 start s t lower Mapped Base At Paired Saved ltac:(lia)Run)as(hp&H&Ts&_&Dom&Byte&Keep).
destruct(YPJ start s t Mapped Base At Run)as(owner&top&_&_&Tx&Ptr&_&Range&_).
rewrite Ts in Tx;injection Tx as<-.
destruct(fresh_tx_site_heap start s Qc4.fresh_tx_call Mapped Base eq_refl At)as(q&Hq&_&_&Al).
unfold Yn in H,Hq;rewrite H in Hq;injection Hq as<-.
pose proof(path_mapped _ _ _ _ Mapped At)as Ms.
destruct(YmoI t u top(YI _ _ _ _ Run Ms)Anc Ct Ptr)as(Pu&Gu&Wu).
assert(Bal:FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts")).
{ set(key:=strlit "bal_accounts").
assert(In:List.In key Yha)by(unfold Yha;do 6 right;left;reflexivity).
pose proof checked_fresh_catalog_globals as Keys.
rewrite List.forallb_forall in Keys;specialize(Keys key In);apply Bool.andb_true_iff in Keys as(C&K).
exact(Yao _ _ C(Qc4.fresh_tx_call,s)(proj1 Ms)K _ _ Run).
}
assert(Gap:w2n bo+88<=w2n arr)by(pose proof(proj1(proj1(proj1 Cs)))as(_& (i2&h2&k2&l2&o2&t2&_&_&_&_&_&_&_&G2&_) &_);exact G2).
pose proof(proj1(proj2(proj1 Cs)))as Archive.
destruct(Archive hp H Al)as(ws&item&buf&last&h&dir&origin&packet&registry&regions&records&zones&X&_&_&_&Saved0&_&Clear&_).
intros d Look h1 Hu.
unfold Yn in Hu,Pu;rewrite Pu in Hu;injection Hu as<-.
rewrite Gu,Bal in Look.
refine(YmnV s u bs arr item h registry regions(Ynj last h dir registry regions X)hp top d i _ _ H ltac:(lia) (eq_trans(proj1(evaluate_invariants _ _ _ _ Anc))Dom)Look(Old d Look hp H)).
- exists last,dir,origin,packet,records,zones,X;exact(conj Saved0(conj eq_refl Clear)).
- destruct Saved0 as(ws0&pl0&msg&Group&Accounts&_&_&Prefix&_&Limit&_).
specialize(Limit hp H).
intros p len a Own Wd;destruct(YTw X origin last h registry regions packet dir Group Accounts p len Own)as(Lo&_&Hi&Apart).
specialize(Apart _ _ Prefix);unfold YU in Apart;change(w2n(n2w 88:word 64))with 88 in Apart.
unfold YD in Wd;unfold YU in Apart.
rewrite(Wu a ltac:(lia)ltac:(lia)ltac:(lia));exact(Keep a ltac:(lia)ltac:(lia)).
Qed.
End Walk.
End QerS.
Module QerT.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW Qhy QaX QhI QeT Qb8 QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Import Parameters.
Import QG QaA QQ QY Qdi.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QbY Qak Qac QaI QdO Qab Qdi QdK Qe8 Qd5 Qlf QaQ QT QU QlG QQ Qaf Qc4 QJ QN QaA QED Qat QiN Qas QG QY QqB Qa9 Qai QaT QDm Qqh.
Import HostMemory.
Import Qt5 QNq.
Import QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb QcqP QG QJ QN QT QU QQ Qac QY Qaw Qah Qaf Qai QaI Qak QdK QbY QlG Qc4 Qh5.
Import QPz Qc4 QY9 QcqI.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
  Import Qer8 QA2.
Import Qyo QfA QKn Qcpr QXq QPz QcqK Qsj.
Import panSem.
Import Q7r.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q5P.
Import Q9C Qhv QSB QTd Qvy Qe8 QMn Qd5 QnE QNp Qc4 QbY QlG QeT QSa.
Local Opaque evaluate.
Local Lemma open_binding {F} mark target(u s:state 64 F)k sh e q:mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Import Qqw QkP Qdi Qak QaA QdK QerS Qer8 QerH.
Definition history_lists(start:state 64 HostMemory.HostMemory)lower:=forall b h args sys mid rv,reached QG.entry_call start YaM b ->QUh.history_cache_origin b h args ->Yvc args h sys ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),mid) ->lower<=clock mid ->Yu1 mid 0.
Theorem YmoK input ctxt s0 k init0 lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ymw start lower ->history_lists start lower ->reached QG.entry_call start(Seq Yeb Yfs)init0 ->lower<=clock init0 ->Yu1 init0 0/\Ymo2 init0.
Proof.
intros D start U P Systems Effect Seen Ti.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B.
destruct(YLH start init0 M Seen)as(b&At&Path);pose proof(proj1(path_mapped _ _ _ _ M At))as C.
pose proof(YtS _ _ _ _ _ b init0 systems_loop_route(proj1 system_effects_checked)C Path)as Way.
change(caller_path Yk8(Seq Yeb Yfs)init0(Seq YjF Yof)b)in Way.
destruct(YvU Yk8 _ init0 b YjF Yof eq_refl Way)as(bret&Beacon&Next).
pose proof(proj1 history_prefix_shape)as Shape;rewrite Shape in Next.
destruct(open_binding Yk8 _ init0 bret(strlit "lasth")One Ycu7(Seq YCB Yja)eq_refl Next)as(val1&Arg&Valid&More).
destruct(YvU Yk8 _ init0 _ YCB Yja eq_refl More)as(h&Hash&History).
change(caller_path Yk8(Seq Yeb Yfs)init0(Seq Ygk Yhd)h)in History.
destruct(YvU Yk8 _ init0 h Ygk Yhd eq_refl History)as(t&Run&Tail).
assert(Rb:reached YlK b Yof bret)by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Beacon)]).
assert(Bh:reached YlK b Yja h).
{ rewrite Shape in Rb;eapply reached_child;[eapply reached_child;[exact Rb|apply dec_run;eassumption]|apply seq_right_run;exact Hash]. }
pose proof(reached_trans _ _ _ _ _ _ At Bh)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
assert(Cut0:clock init0<=clock t)by(exact(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))).
destruct history_call_is_system as(args&Args).
assert(Rc:reached QG.entry_call start Ygk h).
{ eapply reached_child;[exact Rh|];change Yja with(Seq Ygk Yhd);apply seq_left_run. }
destruct(YSJ start h M Rc)as(b1&ret&B1&BeaconRun&_&FrameH&Th&_).
pose proof(YeT start b b1(proj1 M)At B1)as<-.
assert(Origin:QUh.history_cache_origin b h args).
{ split;[exact Bh|split;[exact Args|exists ret;exact(conj BeaconRun(conj Th FrameH))]]. }
pose proof Run as Run1;rewrite Args in Run1.
destruct(YbP _ _ _ _ _ Run1 Logic.I)as(vs&pc&ls&rt&rv&mid&Vals&Look&Body&Tick& ->).
assert(Fn:FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some([(strlit "target",One);(strlit "data",One);(strlit "data_n",One)],(body,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mh)Fn Look)as Eq;subst pc.
set(sys:=set_locals ls(dec_clock h))in*.
assert(Entry:Yvc args h sys)by(exists vs,body,ls,rt;exact(conj Vals(conj Look eq_refl))).
assert(Rsys:reached QG.entry_call start body sys).
{ eapply reached_child;[exact Rc|];rewrite Args;apply called_run with(rt:=rt);exists vs;split;[exact Vals|split;[exact Look|exact(YkD _ _ _ _ Run1)]]. }
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
change(clock init0<=clock mid)in Cut0.
destruct(YjAV input ctxt s0 k b h args sys lower D U P At Origin Entry Rsys ltac:(lia) (YTr sys mid rv(YN _ _(proj1 M)_ _ Rsys)Body))as(bo&arr&pl&rows&n&bs&cell&Pl&Ws&Bs&Sw&Low&KeyLo&BoLo&Sponge&Cat& (St&Zero)).
destruct(Ymg input ctxt s0 k b lower D U P ltac:(pose proof(Yas _ _ _ _ Bh);assert(clock sys<=clock h)by(unfold sys;cbn;lia);lia)At)as(pl0&_&_&_&_&Order&SpPl&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
assert(Places:YkN start bo pl bs cell)by(exists b;exact(conj At(conj Pl(conj Ws(conj Bs(conj Sw(conj Low(conj SpPl(conj KeyLo BoLo)))))))) ).
destruct(Systems bo arr pl rows n bs cell sys mid rv Places Rsys Body ltac:(lia)St)as(Early&Join&Mark&Link&Refresh&Passed).
destruct(Yj9M input ctxt s0 k b sys mid rv lower bs pl rows n bo arr cell D U P At Pl Rsys Body ltac:(lia)Sponge Low KeyLo Early Join Mark Link(proj1(proj1 St))Refresh Passed(proj2(proj2 St)))as(Smid&Zmid).
assert(Mm:mapped mid)by exact(YI _ _ _ _ Body(path_mapped _ _ _ _ M Rsys)).
assert(Ct:count_state start(set_locals(locals h)mid)bo arr pl rows n bs cell).
{ split;[exact(request_state_frame start mid(set_locals(locals h)mid)bo arr pl rows n bs cell KeyLo Mm eq_refl Smid)|exact(eq_trans Zmid Zero)]. }
assert(Rt:reached QG.entry_call start Yhd(set_locals(locals h)mid)).
{ eapply reached_child;[exact Rh|];change Yja with(Seq Ygk Yhd);apply seq_right_run;exact Run. }
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
destruct(YvU Yk8 _ init0 _ panLang.Skip _ eq_refl Tail)as(u0&Sk&Tail1).
rewrite evaluate_eqn in Sk;injection Sk as<-.
assert(R1:reached QG.entry_call start(Seq fresh_tx_call(Seq YpM YtN))(set_locals(locals h)mid)).
{ eapply reached_child;[exact Rt|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
destruct(YvU Yk8 _ init0 _ fresh_tx_call(Seq YpM YtN)eq_refl Tail1)as(v&Fresh&Tail2).
assert(FreshAt:reached QG.entry_call start fresh_tx_call(set_locals(locals h)mid))by(eapply reached_child;[exact R1|apply seq_left_run]).
pose proof(Yas _ _ _ _(cut_path_reaches _ _ _ _ _ Tail2))as Tv.
pose proof(Yj9y start bo arr pl rows n bs cell BoLo KeyLo lower M B U P _ v ltac:(lia)FreshAt Fresh Ct)as Cv.
assert(R2:reached QG.entry_call start(Seq YpM YtN)v)by(eapply reached_child;[exact R1|apply seq_right_run;exact Fresh]).
pose proof(path_mapped _ _ _ _ M R2)as Mv.
destruct(YvU Yk8 _ init0 v YpM YtN eq_refl Tail2)as(w&Anc&Tail3).
pose proof(Yj9x start bo arr pl rows n bs cell BoLo KeyLo v w Mv Anc Cv)as Cw.
pose proof(YI _ _ _ _ Anc Mv)as Mw.
change(YtN)with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)]))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yeb Yfs)))in Tail3.
destruct(open_binding Yk8 _ init0 w _ _ _ _ eq_refl Tail3)as(v1&_&_&Tail4).
destruct(open_binding Yk8 _ init0 _ _ _ _ _ eq_refl Tail4)as(v2&_&_&Tail5).
assert(E:init0=set_var(strlit "i")v2(set_var(strlit "ptxs")v1 w)).
{ inversion Tail5;subst;first[reflexivity|match goal with H:Yk8 _=false|- _=>vm_compute in H;discriminate H end]. }
pose proof(Effect b h args sys mid rv At Origin Entry Rsys Body ltac:(lia))as Old.
pose proof(YmoJ start bo arr pl rows n bs cell BoLo KeyLo lower M B U P(set_locals(locals h)mid)v w 0 ltac:(lia)FreshAt Fresh Anc Ct Cv(Ymnu mid(set_locals(locals h)mid)0 eq_refl Old))as L.
split;[exact(Ymnu w init0 _(f_equal Yj E)L)|].
destruct(Yj9u start bo arr pl rows n bs cell BoLo KeyLo w Cw)as(hp&H&_&Room&LowW&_).
exists w,hp,bs,arr;split;[exact(f_equal Yj E)|];split;[exact H|split;[lia|exact(proj1(proj2(proj1 Cw)))]].
Qed.
End QerT.
Module QerU.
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
Import QT QJ QbY Qdc Qak QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM Qak QG QT QJ Qow QOD QaQ Qcy Qha Qef QhA Qkb QzZ QaH Qab Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QJ Qat QG.
Import HostMemory.
Import Qlf Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qti QmH QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QJ Qaw Qcy Qb6 Qak Qem QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0 Qcz.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Qak QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QepN QdTm QdgT Qept Qepv Qepw.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import words.
Import finite_map.
Import Qeqz QerC Qer6 QerD QerG.
Import QerI QerH QerO QerP Qer8 QerR Qer9.
Definition YmoL(start:S):=forall init,reached QG.entry_call start(Seq Yeb Yfs)init ->Yu1 init 0/\Ymo2 init.
Theorem YmoM:covered_starts(fun _ _ s0 k=>YmoL(set_clock k s0) ->Ymnv(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ YmoC Ymo4)))).
intros input ctxt s0 k(D&Facts&Merge&Archive)Seed.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
refine(YmoH(set_clock k s0)M B U P Seed _ _).
- intros u v rv i Root Name Small Run Prior.
split;[|exact(Archive u v rv Root Run)].
refine(YmoF _ _ _ _ _ M Root Run _).
intros inc mark Path Call;exact(Merge u inc i mark Root Path Name Small Prior Call).
- intros init head j Site Hist;exact(Ymns input ctxt s0 k init head j D M B U P Site Hist).
Qed.
Theorem YmoN:covered_starts(fun _ _ s0 k=>YmoL(set_clock(k+1)s0) ->Ymny(set_clock(k+2)s0) ->forall p sys z,p=Yae \/p=sys_body ->reached QG.entry_call(set_clock k s0)p sys ->reached p sys Ybf z ->list_sites z).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 1 _ YmoM) (Yab _ _(transaction_lists Ycn Yei)Ymo1)))).
intros input ctxt s0 k(D&Initial&T&Sys)Seed Other p sys z Kind Root Visit q y Q Path.
assert(InQ:List.In q YtO).
{ unfold YtO;right;destruct Q as[->| ->];[left|right;left];reflexivity. }
destruct Kind as[->| ->];[|exact(Sys Other sys Root z Visit q y InQ Path)].
refine(T _ sys z Root Visit q y InQ Path).
exact(Initial Seed).
Qed.
End QerU.
Module QerV.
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
Import QT QJ QbY Qdc QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QG QT QJ Qow QOD QaQ Qcy Qha Qef QhA Qkb QzZ QaH Qab Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qti QmH QRP QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QbL QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QJ Qaw Qcy Qb6 Qem QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QepN QdTm Qept Qepv Qepw.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import words.
Import finite_map.
Import Qeqz QerC QerD QerG.
Import QerI QerH QerO QerP Qer8 QerR Qer9.
Import QerT QerU.
Theorem YmoO:covered_starts(fun _ _ s0 k=>history_lists(set_clock(k+2)s0)2 ->YmoL(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&_)Effect init Seen.
set(start:=set_clock(k+2)s0).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa start M Base(Yfb start(proj1 M)Sites))as(U0&P0).
destruct(Ycd QG.entry_call start 0 U0 P0)as(U1&P1).
destruct(Ycd QG.entry_call start(0+1)U1 P1)as(U&P).
destruct(proj2 Meter 0 U1 P1)as((_&Cuts) &_).
destruct(Cuts(N.le_0_l _))as((_& (Systems&_) &_) &_).
destruct(YmoK input ctxt s0(k+2) (Ycw 2 init)2 D U P Systems Effect(Yg3 2 _ _ _ _ Seen)(N.le_add_l _ _))as(L&Head).
exact(conj(Ymnu(Ycw 2 init)init 0 eq_refl L)(Ymo3(Ycw 2 init)init eq_refl Head)).
Qed.
End QerV.
Module QerW.
Import Q2B Q0C Qti Qc9j Q2N QpH Q7R QmH.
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
Import QT Qag QU QqB Qan Qex Q4c QKn QaY QQ Qai Qaf QJ QaU Qab QY Qat QG Qo3 Qc39 QaCw QbU Qae Qa9.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Base.
Import words alignment.
Import HostMemory.
Import QDm QcY4 QYX Qb5.
Local Opaque evaluate guestAst.
Import QDm Qev QES QQ Qad Qq5 QY9 Qcpr.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Q7r Qer8 QdQ9 QbF QeN.
Definition YmoP(sys:S) :=exists before mark packet h,reached body sys Yec before/\Ya before(strlit "out")packet/\ evaluate(YaY,before)=(None,mark) /\Yn mark h/\ forall t:S,(exists top,Yn t top/\aligned 3 top/\w2n h<=w2n top/\w2n top<=w2n Yy) ->memaddrs t=memaddrs mark ->be t=be mark ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals mark)(strlit "ws") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals mark)(strlit "bal_accounts") -> (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals mark)(Yag flag)) ->FLOOKUP(globals t)Ybm=FLOOKUP(globals mark)Ybm -> (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory t a=memory mark a) ->forall i,(forall mid last rv,reached YaY before Ybf mid ->evaluate(Ybf,mid)=(Some(panSem.Return rv),last) ->Yu1 last i) ->Yu1 t i.
Theorem YmoQ(start sys fin:S)rv lower bs pl rows n bo arr cell:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->w2n YG<=w2n bs ->YNZ sys fin rv bs pl rows n bo arr cell ->YmoP sys ->forall i,(forall before mid last v,reached body sys Yec before ->reached YaY before Ybf mid ->evaluate(Ybf,mid)=(Some(panSem.Return v),last) ->lower<=clock last ->Yu1 last i) ->Yu1 fin i.
Proof.
intros M Base U P Root Run Cut Sponge Merge(u&v&out&h&Ru&Out&Ev&Hv&Refresh)i Scan.
destruct Merge as(before&mark&last&packet&tx&log&buf&directory&floor&msg&fence&tab&stop&At&Packet&Inc&Mark&RetFrame&Geo&J&Early&Room&Ext&Rows&Output&Keep&Gr&Safe).
assert(u=before)by exact(YCf sys u before(YN _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in Ev;injection Ev as<-.
unfold Ya in Out;rewrite Packet in Out;injection Out as<-.
assert(Visit:reached body sys Yn5 mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(Yil _ _ _ _ Inc);exact Packet).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Site.
pose proof Gr as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_).
assert(Valid:Yt2 hp).
{ unfold Yt2;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhQO start mark last lower packet hp rv M Base U P Site OutM H Valid Mark ltac:(lia))as(top&Top&AlTop&Span&Dom&Byte&_&Write).
assert(hp=h)by(unfold Yn in H,Hv;rewrite H in Hv;now injection Hv);subst hp.
pose proof(YN _ _(proj1 M)_ _ Site)as Code.
destruct Yj9K as(Cws&Cba&Cbk&Cix).
assert(G:globals fin=globals last)by exact(f_equal(@globals 64 HostMemory.HostMemory)RetFrame).
refine(Refresh fin _ _ _ _ _ _ _ _ i _).
- exists top;split;[change(Yn(Yj fin)top);rewrite RetFrame;exact Top|split;[exact AlTop|exact Span]].
- exact(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)RetFrame)Dom).
- exact(eq_trans(f_equal(@be 64 HostMemory.HostMemory)RetFrame)Byte).
- rewrite G;exact(Yao _ _(proj1 decoder_keeps_ws)(Yn5,mark)Code Cws _ _ Mark).
- rewrite G;exact(Yao _ _(proj1 accounts_key_preserved)(Yn5,mark)Code Cba _ _ Mark).
- intros flag;rewrite G;exact(Yao _ _(index_names_closed flag)(Yn5,mark)Code(Cix flag)_ _ Mark).
- rewrite G;exact(Yao _ _(proj1 builder_key_checks)(Yn5,mark)Code Cbk _ _ Mark).
- intros a Small Ne;exact(eq_trans(f_equal(fun u=>memory u a)RetFrame)(Write a Small Ne)).
- intros mid end0 v0 Path Tail.
refine(Scan before mid end0 v0 At Path Tail _).
refine(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ _ Run Tail)).
eapply reached_trans;[|exact Path].
rewrite system_incorporate_shape in At;eapply reached_child;[exact At|apply seq_left_run].
Qed.
End QerW.
Module QerX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ Qav Qbd QbU Qcv Qki QeN QaW Qab Q7s Q3l QdPw QdJD.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Example sys_tail_cut:forallb(cut_entry Y4B tail_mark YqY)(functions guestAst)=true/\ YfA Y4B tail_mark YqY sys_body=true/\ YfA Y4B tail_mark YqY Ybf=false/\ Ye1 Y4B sys_body=[Yec;Yec].
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sys_tail_rest:exists q,Yec=Seq YaY q/\excludes_site tail_mark YqY q=true.
Proof. eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.
Local Opaque Ybf YtJ YbX excludes_site Yec.
Local Ltac Yir H Way:=let E:=fresh in let v:=fresh "v" in let V:=fresh "V" in let G:=fresh "G" in destruct(Y7n _ _ _ _ _ _ _ H)as[(E&_)|(v&V&G&R1)];[clear -E;pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1|];pose proof(reached_child _ _ _ _ _ _ Way G)as Way1;clear H Way;rename R1 into H;rename Way1 into Way.
Theorem YmoR {F}(inc st:state 64 F):code inc=Yi ->reached YaY inc Ybf st ->exists b first z,reached YaY inc Ybb b/\ Yj b=Yj inc/\reached Ybb b(While outer_guard YbX)first/\Yj first=Yj b/\ evaluate(While outer_guard YbX,first)=(None,z) /\reached Ybb b Ybf z/\st=z.
Proof.
intros Ci Path;destruct tail_site_marks as(_&N1&N2).
destruct(YIo _ _ _ _ _ Path)as[(E&_)|(body&ls&rt& (vs&A&L&Tick) &In2)].
{ change(Ybf=YaY)in E;rewrite<-E in N1;rewrite tail_marked in N1;discriminate N1. }
assert(E1:body=Yh guestFn_incorporate_tx_into_block).
{ unfold lookup_code in L;rewrite Ci,incorporated_lookup in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
set(b:=set_locals ls(dec_clock inc))in*.
assert(Cb:code b=Yi)by exact Ci.
destruct tail_incorporation_split as(q&Sq&Xq).
assert(Enter:reached YaY inc body b)by(eapply reached_child;[apply reached_root|econstructor;exists vs;split;[exact A|split;[exact L|exact Tick]]]).
rewrite E1,Sq in In2,Enter.
assert(Build:reached YaY inc Ybb b)by(eapply reached_child;[exact Enter|apply seq_left_run]).
destruct(seq_head _ _ _ _ _ In2)as[(E&_)|[In3|(t&Et&Later)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
2:{ exfalso;exact(YkvG t st q(YkvF _ _ _ Cb Et)Xq Later). }
destruct(YIo _ _ _ _ _ In3)as[(E&_)|(body2&ls2&rt2& (vs2&A2&L2&Tick2) &In4)].
{ change(Ybf=Ybb)in E;rewrite<-E in N2;rewrite tail_marked in N2;discriminate N2. }
assert(E2:body2=Yh guestFn_update_builder_from_tx).
{ unfold lookup_code in L2;rewrite Cb,builder_decl in L2;destruct(_&&_)%bool in L2;[injection L2 as<- _ _;reflexivity|discriminate L2]. }
set(c:=set_locals ls2(dec_clock b))in*.
assert(Enter2:reached Ybb b body2 c)by(eapply reached_child;[apply reached_root|econstructor;exists vs2;split;[exact A2|split;[exact L2|exact Tick2]]]).
destruct tail_loop_split as(g1&g2&g3&Sb);rewrite E2,Sb in In4,Enter2.
Yir In4 Enter2. Yir In4 Enter2. Yir In4 Enter2. Yir In4 Enter2.
match type of In4 with reached _ ?x _ _=>set(first:=x)in*end.
assert(Fc:Yj first=Yj b)by reflexivity.
assert(Cf:code first=Yi)by exact Cb.
pose proof(reached_child _ _ _ _ _ _ Enter2(seq_left_run _ _ _))as AtLoop.
destruct(seq_head _ _ _ _ _ In4)as[(E&_)|[In5|(z&Ez&In5)]].
{ pose proof tail_marked as Bad1;rewrite E in Bad1;discriminate Bad1. }
{ exfalso;exact(YkvG _ _ _ Cf tail_loop_scope In5). }
exists b,first,z;split;[exact Build|split;[reflexivity|split;[exact AtLoop|split;[exact Fc|split;[exact Ez|split]]]]].
- refine(reached_child _ _ _ _ _ _ _(seq_right_run _ _ _ _ Ez));exact Enter2.
- exact(YkvH z st(YkvF _ _ _ Cf Ez)In5).
Qed.
End QerX.
Module QerY.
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
Import QT QJ QbY QQ Qai Qdc QG.
Import alignment.
Import QPM QaP QaI QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QaI QbY Qh5 Qas QET QaM QG QT QJ QQ QbU Qaf Qai Qow QOD QaQ Qha Qef QhA Qkb QzZ QaH Qab Qah Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QQ Qai Qaf QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QQ QbF QJ QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qah Qti QmH QRP QGg QFF QaI QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ Qhv Qai QbU QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QQ QJ Qah Qaw Qai Qem QaI QeN Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QQ QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QbU QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab Qaf QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ QdQA QdTl QXS QepN QdTm Qept Qepv Qepw.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import words.
Import finite_map.
Import Qeqz Qer8 QerX.
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:YbI start(lower+1).
Hypothesis Txs:Yfe start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem YmoS(inc z:S)idx:reached QG.entry_call start Yec inc ->reached YaY inc Ybf z ->lower+1+1<=clock z ->FLOOKUP(globals inc)(strlit "bal_index")=Some(ValWord idx) ->w2n idx<=8191 ->Yu1 inc(w2n idx) ->forall last rv,evaluate(Ybf,z)=(Some(panSem.Return rv),last) ->lower+1<=clock last ->Yu1 last(w2n idx).
Proof.
intros Root0 At Time Bal Bound Steps.
pose proof(Yaa _ _ _ D)as Base.
destruct(YmoR inc z(YN _ _(proj1 M)_ _ Root0)At)as(b&fh&z1&Build&Frame&Visit&Entry&Loop&Tail& ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(Yas _ _ _ _ Visit)as T2;pose proof(Yas _ _ _ _ Build)as T3.
destruct(YkPY input ctxt s0 k lower inc D U P Seeds Txs Root0 ltac:(lia))as(sys&out&packet&bs&pl&rows&n&bo&arr&Root&To&Seen&Facts).
assert(ToEn:reached sys_body sys YaY inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
assert(G:globals b=globals inc)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
rewrite<- G in Bal.
destruct(Qeqz.YmnX idx input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts Bal Bound(Ymnu inc b _ Frame Steps))as(Sites&Exit).
exact Exit.
Qed.
End At.
End QerY.
Module QerZ.
Import QJ9 QtP QlC QcP Qau.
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
Import QBZ.
Import QUQ QWk.
Import QmO QEc.
Import QWc.
Import QmH QlO QVm QUK QV2 QJ9.
Import QVt QWD Q7m.
Import Q9B.
Import QcP.
Import Qa9.
Import Qtx QH0 QaR QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QPv QBj QGa QQj Qu9 QBs QCc Qn9 Qlq QN Qau QG Qaz QAW QfA QuJ Qcv QbU Qae QdB QdZ Q69 Qag Qaf QY Qah QQ QaT QDm QeF QTJ Q2B Q2O Qti QdO QXk Q0C QciA QtP QM1 Qcj6 QlC Qwm Qat Qcng Qad Qac Qo3 Qcnr Qcno QTs Qq5 Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N Qht QKs Qla QlT Q4x.
Import Q9B.
Import QcP Q0C Qa9.
Import Qtx QH0 QaR QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 Qht QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QPv QBj QGa QQj Qu9 QBs QCc Qn9 Qlq QN Qau Qat QG Qaz QAW QfA QuJ Qcv QbU Qae QdB QdZ Q69 QXk Qag Qaf QY Qah QQ Qwm QlC QaT QDm QeF QM1 Qti Qbb QUd QtP Qq5.
Import Q9B.
Import QcP Q0C Qa9.
Import Qtx QH0 QaR QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 Qht QzC Qba Qc1 Qai QJ QbR Qab QpH Qd3 QqH QBj QGa QQj Qu9 QBs QCc Qn9 Qlq QN Qau Qat QG Qaz QAW QfA QuJ Qcv QbU Qae QdB QdZ Q69 QXk Qag Qaf QY Qah QQ Qwm QlC QaT QDm QeF QM1 QtP Qla QPv QUQ QKs QTs Qwv Qav Qcnv Qcnw.
Open Scope N_scope.
  Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QES.
Lemma index_names_closed flag:forallb(Qag.entry_ok(Yag flag)Yht)(functions guestAst)=true.
Proof. destruct flag;vm_compute;reflexivity. Qed.
Lemma merge_keeps_names:keeps_key(strlit "ws")YmX(Yh guestFn_merge_tx_into_block)=true/\ keeps_key(strlit "bal_accounts")Yht(Yh guestFn_merge_tx_into_block)=true/\ keeps_key Ybm Yht(Yh guestFn_merge_tx_into_block)=true/\ forall flag,keeps_key(Yag flag)Yht(Yh guestFn_merge_tx_into_block)=true.
Proof. repeat split;try(intros[]);vm_compute;reflexivity. Qed.
Lemma builder_keeps_buffer:keeps_key Ybm Yht Ybb=true.
Proof. vm_compute;reflexivity. Qed.
  Import QerK Qer8.
Theorem YmoT input ctxt s0 fuel sys out en mark bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib tailfin prev v z0 h0 previous prior oldOwn oldTx:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys Yec en ->Ya en(strlit "out")packet ->evaluate(YaY,en)=(None,mark) ->YdM start sys bs arr ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->sourceBase<=w2n msg ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->w2n bs<=w2n arr ->w2n tx<=w2n packet ->w2n packet+96<=w2n stop ->Yj1 en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first -> (forall w q,Yay en w q ->Ylg bs arr tx packet q/\YhB bs buf q) ->YkY en dir ->Ylu tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->YnV en dir tx ->Ym6 tailfin en tx packet ->YpN(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->Yay sys v prev -> (forall w0 i w q,Yay sys w0 i ->Yay en w q ->Yo7 tx i q) -> (forall h,Yn sys h ->w2n h<=w2n tx) -> (forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix) /\Yau(YV ix)prev) ->Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Ybe start pl ->w2n YG<=w2n pl ->w2n bs<=w2n dir -> (forall a,Yf6 pl bo a ->Yew owns lo bs arr buf a) ->let Q:=Yn1 z0 h0 bs prior in Yh7 z0 h0 oldOwn bs oldTx arr previous prior ->oldOwn(n2w 88:word 64)(w2n bs+80-88) -> (forall b k,YxA bs prev b k ->oldOwn b k) ->w2n h0<=w2n tx ->YtT z0 h0 bs tx previous prior ->memaddrs sys=memaddrs z0 ->be sys=be z0 ->account_snapshot z0 sys bs tx ->account_snapshot sys en bs tx ->Ycf Q z0 en -> (forall c l,Q c l ->w2n buf+64<=w2n c/\Ydp en dir(Yij c l) /\ forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->forall p k,YV ix p k ->YU c l p k) -> (forall b final,reached YaY en Ybb b ->Yj b=Yj en ->evaluate(Ybb,b)=(None,final) ->lower<=clock final/\Ye3 b bs arr/\Yb7 b tx/\ YRH sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prev Q) -> (forall b q c len,Yj b=Yj en ->target_clear sys bs tx arr q ->YV q c len ->Y7 b bs tx msg fence first(fun p k=>owns p k \/(p=c/\k=len))) ->exists h,Yn mark h/\ forall t:S,(exists top,Yn t top/\aligned 3 top/\w2n h<=w2n top/\w2n top<=w2n Yy) ->memaddrs t=memaddrs mark ->be t=be mark ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals mark)(strlit "ws") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals mark)(strlit "bal_accounts") -> (forall flag,FLOOKUP(globals t)(Yag flag)=FLOOKUP(globals mark)(Yag flag)) ->FLOOKUP(globals t)Ybm=FLOOKUP(globals mark)Ybm -> (forall a,w2n a+8<=w2n h ->a<>(packet+n2w 40)%w ->memory t a=memory mark a) ->forall i,(forall mid last rv,reached YaY en Ybf mid ->evaluate(Ybf,mid)=(Some(panSem.Return rv),last) ->Yu1 last i) ->Yu1 t i.
Proof.
intros owns D start Base Root To Seen Output Inc Cache0 KeyDir DirBuf Ord Low PL BO BOend Msg KB Nib lo L F I Before Hi Align U P BoArr88 ArrBuf ArrFloor Order Packet Size Entry Bands Cache SourcePub Limits Published Iterator OldCache Move Limit Old PLName FitPacket Key Time InputOrder Sponge DirFloor Words Q Top Low88 More H0 Inners Dom0 Byte0 ZSys SysEn KeptZ QSeg Builder Owned0.
pose proof(reached_trans _ _ _ _ _ _ Root To)as RootSys.
assert(ToEn:reached body sys YaY en).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YG)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS&world&q0&_&WorkS& (NameS&_) &_).
pose proof Entry as(ws&item&_&Place&LiveEntry&_).
assert(Work:Ya1 start ws).
{ pose proof LiveEntry as(_&_&_&_&_&KeyW&_).
rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)Seen)),NameS in KeyW.
injection KeyW as<-;exact WorkS. }
destruct(YXM en mark(YN _ _ Code _ _ Seen)Inc)as(b&final&s&z&ret&Build&Run&Frame&Site&Fe&Done&Exit&Clock).
destruct(Builder b final Build Frame Run)as(Cut&Rb&Fields&initialX&Cb&Warm&Pair&Origin&Index&Workspace&Input).
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
  assert(Stable:YbA b msg).
{ pose proof(Yti en b dir(w2n tx)Frame(proj1 Limits))as(h&parts&records&zones& (H&_) &_&Reads).
pose proof Input as((h1&os&fs&ws1&_&_&_&_&TxEnd&Fence&_) &_).
intros hp index Ptr Nm Ri a len Seg.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(Yxf b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(Ymk b _ r p k R Piece);lia. }
pose proof(YdV b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
assert(QClear:forall c l,Q c l ->w2n buf+64<=w2n c/\exists q,target_clear sys bs tx arr q/\YV q c l).
{ intros c l J;split;[exact(proj1(QSeg c l J))|];destruct J as(q&Iq&_&Rq&_&Seg).
exists q;split;[|exact Seg].
exact(YNr z0 sys h0 oldOwn bs oldTx arr previous prior tx v prev q Top Low88 OldCache More H0 ZSys Iq Rq). }
assert(ReadsB:forall c l,Q c l ->Ydp b dir(Yij c l)).
{ intros c l J;exact(YWH en b dir(Yij c l)Frame(proj1(proj2(QSeg c l J)))). }
assert(ReadsAll:Ydp b dir(Ymo Q)).
{ pose proof Tabs as(_&hp1&parts&records&zones&_&_&_&_&Cat&_).
exact(Ys9 b hp1 dir parts records zones Q Cat ReadsB). }
pose proof(YiyW input ctxt s0 fuel sys out en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin prev v initialX Q D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Iterator OldCache Move Pair Origin Limit Old Fields Index Workspace Input PLName FitPacket Run RootSys ToEn Key Time InputOrder Sponge DirFloor Words QClear ReadsAll(fun h ix Ptr Nm Rd c k Piece p0 k0 J=>proj2(proj2(QSeg p0 k0 J))h ix Ptr Nm Rd c k Piece) (fun c l J=>match QClear c l J with conj _(ex_intro _ q(conj Cl Seg))=>YUJ b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c l Tabs(Owned0 b q c l Frame Cl Seg)(ReadsB c l J)end))as Finished.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Build))as Rb0.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Sys Site))as Rs.
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(Ms:mapped s)by exact(path_mapped _ _ _ _ M0 Rs).
pose proof(reached_trans _ _ _ _ _ _ ToEn Site)as SysS.
assert(WsLow:sourceBase<=w2n ws).
{ pose proof(proj1 Work)as W0;assert(Mn:sourceBase<=w2n YG)by(vm_compute;discriminate);lia. }
assert(Fs:account_snapshot z0 b bs tx).
{ exact(Yej z0 en b bs tx Frame(Ych z0 sys en bs tx ZSys SysEn)). }
assert(Ks:Ycf Q z0 b).
{ intros c l a J Cw;exact(eq_trans(f_equal(fun u=>memory u a)Frame)(KeptZ c l a J Cw)). }
pose proof(proj1 Ord)as BsKey.
destruct(Ymo7 start b final s z z0 ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first ws(N.max(w2n nib+64)(w2n YG))h0 previous prior oldTx oldOwn M0 Rb0 ltac:(lia)ArrFloor Small ltac:(lia)BOend ltac:(lia)ltac:(lia)ArrBuf ltac:(lia)Hi Packet ltac:(lia)ltac:(change(w2n YG)with 2701132496 in*;lia)Order WsLow Fields FitPacket Size Finished Fe Rs Top Low88 H0 Inners(eq_trans(YbH _ _ _ _ SysS)Dom0)(eq_trans(QUd.reached_byte_order _ _ _ _ SysS)Byte0)Fs Ks(fun c l J=>proj1(QSeg c l J))Done)as(item1&h&_&Hz&Refresh).
destruct merge_keeps_names as(Cws&Cba&Cbk&Cix).
pose proof(Yao _ _(proj1 decoder_keeps_ws)(Yh guestFn_merge_tx_into_block,s)(proj1 Ms)Cws _ _ Done)as Kws.
pose proof(Yao _ _(proj1 accounts_key_preserved)(Yh guestFn_merge_tx_into_block,s)(proj1 Ms)Cba _ _ Done)as Kba.
pose proof(Yao _ _(proj1 builder_key_checks)(Yh guestFn_merge_tx_into_block,s)(proj1 Ms)Cbk _ _ Done)as Kbk.
assert(Kix:forall flag,FLOOKUP(globals z)(Yag flag)=FLOOKUP(globals s)(Yag flag)).
{ intros flag;exact(Yao _ _(index_names_closed flag)(Yh guestFn_merge_tx_into_block,s)(proj1 Ms) (Cix flag)_ _ Done). }
cbn[snd]in Kws,Kba,Kbk.
assert(Gz:globals mark=globals z)by exact(f_equal(@globals 64 HostMemory.HostMemory)Exit).
assert(Gs:globals s=globals final)by exact(f_equal(@globals 64 HostMemory.HostMemory)Fe).
assert(BufF:FLOOKUP(globals final)Ybm=Some(ValWord buf)).
{ rewrite(Yao _ _(proj1 builder_key_checks)(Ybb,b)(proj1(path_mapped _ _ _ _ M0 Rb0))builder_keeps_buffer _ _ Run);cbn[snd];now rewrite G. }
exists h;split;[change(Yn(Yj mark)h);rewrite Exit;exact Hz|].
intros t Heap DomT ByteT WsT BalT IdxT KeyT Mark i Scan.
refine(Refresh t Heap _ _ _ _ _ _ _ i _).
- exact(eq_trans DomT(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit)).
- exact(eq_trans ByteT(f_equal(@be 64 HostMemory.HostMemory)Exit)).
- now rewrite WsT,Gz,Kws,Gs.
- now rewrite BalT,Gz,Kba,Gs.
- intros flag;now rewrite IdxT,Gz,Kix,Gs.
- now rewrite KeyT,Gz,Kbk,Gs.
- intros a Cap Ne;exact(eq_trans(Mark a Cap Ne)(f_equal(fun u=>memory u a)Exit)).
- destruct Finished as(mid&last&rv&hp0&outer&sources&Rm&_&_&_&_&_&Tail&ExitS&_).
refine(Ymnu last final i ExitS(Scan mid last rv _ Tail)).
eapply reached_trans;[exact Build|exact Rm].
Qed.
End QerZ.
Module Qera.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T Qla QlT QdB Qazg QaT QciE QaP Q5S QaR QgQ Qek Qjx Qbp QtP QlC Qat QciI QciJ Qcfd Qcfc QcfT Qac QcP QBs QZ QeN Qti Qc9j Q2N.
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
Import SourceSemantics Parameters.
Import panLang.
Import QcC QQf Q3L QciK Q2M QaD QcD Qb8 Qb5 Qev Qas QT QU Qdv Qcb Qaw Qb3 Qan Qaa Qa3 Qah QaI QzC Qyo Qcd QQ QbF QaH Qba Qc1 QSq Qai Qaf QJ Qab QeF Qcid Qcim QM1 QC6 QGa Q9P QDm QcJ Qi4 Qjx QcG QbL QfF QY QN Qau Qat QG Qa2 Qaz Qt5 QfA Qcv QcI4 QbU Qae Qcnv QY9 Q7r.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Import QcjD QIe QTJ Q3k QpH.
Import QcjL QcjR QcjS Qc9j Qcj.
Import QcjW QcjM QcjP QcjJ QtP Q9P Qla QlT QBj Qae Qcjd Qcjc QR3 Qyp Qe5 Qgo QmO QKs Qq5 Q7a Qcnt Qcnu QctV Qcpt Qcpu Qcpv QctW Qcta Qctb QaX Qb9 Qb8 Qbw Qb6T QnJ QkS Qcja Qctc.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Import QerW QerZ.
Theorem YmoU input ctxt s0 k beacon sys fin high bs pl rows n bo arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in reached QG.entry_call start YaM beacon ->Ya beacon(strlit "pl")pl ->reached YaM beacon(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start high ->YB QG.entry_call start high ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n bs+80<=w2n(YE bs) ->w2n cell+8<=w2n bs ->Yzl sys ->YbI start high ->YcB sys bs ->Yin sys(Yc0(YhD sys)) -> (forall key,FLOOKUP(globals sys)Ybm=Some(ValWord key) ->forall w q,Yay sys w q ->YhB bs key q) ->YMk sys bs arr ->YmoP sys.
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry BufOrder RegistryArchive.
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut(evaluate_clock _ _ _ _ Run)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(Yas _ _ _ _ Hist);lia).
pose proof(YxD input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached QG.entry_call start Yaq out/\Ya out(strlit "pl")pl/\ reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys).
{ destruct beacon_payload_route as(Route&Slot).
destruct(YeX _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o&Visit&Path).
exists o;split;[exact Visit|split].
- pose proof(YJo _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold Ya in*;rewrite<-Keep;exact Pl.
- exact(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Path)Hist). }
destruct ToOut as(out&Out&PLName&To).
destruct(Ymg input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)as(pl0&_&_&_&_&Nib&Sponge&Pl0&_).
unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as<-.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(YCe start sys bs arr Map(Qaw.Yaa _ _ _ D)Root Cache)as(v&prev&OldCache).
destruct(Ycd _ _ _ U0 P0)as(U&P).
assert(SpongeBs:w2n YG<=w2n bs).
{ pose proof Prior as((_&_&PlBound&_) &_);lia. }
destruct(Yis9 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)as(after&launch&launched&child&head&before&mark&reservation&tx&log&buf&dir&floor&msg&fence&first&stop&Log&Tail&Msg&At&Call&Active&Quiet&Group&Head&Seen&Output&Inc&Geometry&Room&Size&Tables&Catalog& (WarmHead&Reg) &Stack&Empty&Link&Recipient&Links& (ready&AtReady&HeadRows&HeadKeep&Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in*.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(YisB input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,Yn sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yn in HP,H;rewrite HP in H;injection H as<-;lia. }
destruct(later_ready_links input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks&PreparedRows).
destruct(PreparedRows tx HP)as(Seed&PreTargets).
pose proof(Ych sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_&L1&L2&_);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->Ycf(YV q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L&Size0&End0).
exact(eq_trans(HeadKeep b len x ltac:(lia)Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp&os&fs&ws&_&_&Cap&_&_&_&Sz&Top&_).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(YVR head bs msg owns Link Recipient Fit Area)as(Query&Initial&Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len H;now left).
assert(KeyDir:w2n(YE bs)+52<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
destruct Geometry as[BufKey[Lo BoundTx]KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs&_&PL&_) & (idx&h&key&j&block&tab&_&Sk&J&Cap&_&KeyEnd&LogEnd&BoArr&_) &_).
destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Addr in Sk;injection Sk as<-.
rewrite Log in J;injection J as<-.
assert(Journal:forall x,reached driver head Yce x ->YbC x log).
{ intros x Visit.
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Head Visit))))as Path.
destruct(YM3 start out x sys _ _(proj1 Map)Out Path To)as(Name&Capacity).
unfold YbC;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_&_&_&_& (_&Name&_) &_).
destruct(YXj input ctxt s0 k beacon sys high driver head dir buf D Beacon Hist Root ltac:(lia)U0 P0(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))Name BufKey)as(DirBuf&IndexBound).
destruct(Yixj _ _ _ RegistryArchive)as(wa&itemA&bufA&last&hp0&oldDir&prior&oldPacket&registry&regions&records&zones&oldX&LiveA&KeyA&Header&Saved&Sources&ClearA&Registry).
rewrite BufKey in KeyA;injection KeyA as<-.
destruct(live_cache_unique sys wa itemA v prev LiveA OldCache)as(EqV&EqI);subst wa itemA.
assert(OldIndex:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix) /\Yau(YV ix)prev).
{ intros hp ix Ptr Ix I;pose proof(IndexBound _ Ix)as(Bd&_);split;[lia|].
intros b len c count Seg CacheSeg.
pose proof(YtX sys hp ix b len(YaQ sys hp ix I)Seg)as Above.
destruct(BufOrder buf BufKey v prev OldCache c count CacheSeg)as[LowPiece|HighPiece].
- right;lia.
- exact(YhbE sys bs buf Header ltac:(lia)v prev OldCache hp ix Ptr Ix I b len c count Seg CacheSeg HighPiece). }
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(YE bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)Ybm=Some(ValWord buf)).
{ rewrite(YNy sys before _(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)Seen);exact BufKey. }
pose proof Cache as(_&_&_&_& (_&_&_&nib&K&_) &_).
assert(Nibble:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out before _ D Out(reached_trans _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&R&W).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(protected:=Yyo sys bs tx arr owns).
pose proof(YSe sys head bs tx arr msg fence first owns ltac:(lia)SeedRows Caller WarmHead Tables)as FullGroup.
pose proof(conj(conj(conj(Yzj head bs tx msg fence first protected FullGroup) (proj2 Reg))Caller)Stack)as FullInit.
assert(Extend:forall q,Ycg 20 owns q ->Ycg 20 protected q).
{ intros q(FitQ&R);split;[exact FitQ|intros a X].
destruct(R a X)as(b&len&O&InCell);exists b,len;exact(conj(or_introl O)InCell). }
assert(FullTarget:Yny protected head).
{ intros ev Act;destruct(Target ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached QG.entry_call start driver head).
{ exact(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:YbW bs tx log bo arr floor)by exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(YjMM input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor D Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor Seeds Digit Nib Sponge Low(fun b len R=>or_introl(Sub b len R))Journal(fun q Eq=>Extend q(Query q Eq))Initial Links Empty FullInit(or_introl Own)Room FullTarget AreaEntry BufOrder(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg))) (fun wide IncWide LiveWide ReadWide=>YDX bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead(YDZ bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D Map Driver eq_refl(fun b len R=>IncWide b len(or_introl R))Room JBounds Journal(YDY bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high D Map Driver U0 P0(YDW bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D(ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head)))))U0 P0 Nib Sponge Low JBounds eq_refl Room(fun b len R=>IncWide b len(or_introl R)) (YW5 head msg owns wide Query(fun b len R=>IncWide b len(or_introl R)))))))KeyEnd Seen Output Size)as(tailfin&x&TailRun&PrefixX&OnX&TimeX&PastX&_&_& (PassX&RootRows& (OldSegment&TxFields) &LiveX&PriorLoop) &Entry&Bands&Move&Fit&Source&Published&Iterator&FinishWarm&PacketBefore&Layout&Limits&AtArea&BuilderBound).
pose proof Group as(_&_&_&_&_&_&_&_&Tx&Fence&_).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
assert(Min:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Ord:Yaj bs tx)by(unfold Yaj;lia).
pose proof(Ych sys head tailfin bs tx SeedRows RootRows)as DriverRows.
pose proof(YirZ tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop Source Room Size)as Pub.
assert(ThroughWords:YvY sys sys before bs tx arr).
{ intros q Clear c len Seg LowC a Inside.
destruct(proj1 Clear c len Seg)as(Early&SizeC&EndC).
refine(eq_trans _(eq_trans(OldSegment c len a ltac:(lia)SizeC EndC Inside) (eq_trans(PriorLoop q Clear c len Seg LowC a Inside)(HeadTargets q Clear c len a Seg Inside)))).
destruct Source as(_&_&_&Write&_).
apply Write;intros i Off Alias;subst a;unfold YD in Inside.
rewrite Yq in Inside by(pose proof(w2n_lt stop);lia);lia. }
pose proof FinishWarm as WarmBefore.
pose proof(ClearA tx HP)as Clear.
assert(AtBuilder:forall b,reached YaY before Ybb b ->Yj b=Yj before ->YinQ sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev/\ forall Q0:word 64->N->Prop,(forall p0 k0,Q0 p0 k0 ->forall c0 l0,Ynj last hp0 oldDir registry regions oldX c0 l0 ->YU p0 k0 c0 l0) ->YRH sys b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev Q0).
{ intros b Site Frame.
refine(Yizo sys before b last prior Yec bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first prev hp0 registry regions oldPacket oldX oldDir records zones Saved Clear HP ltac:(lia)ltac:(lia)ltac:(lia) (YN _ _(proj1 Map)_ _ Root)Seen Frame Room Size ThroughWords _).
intros Keep.
assert(DirSys:exists dSys,FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dSys)).
{ exists oldDir;destruct Saved as(ws1&pl1&msg1&_&_&_&_&_&DName&_);exact DName. }
destruct DirSys as(dSys&DName).
pose proof(YjMN sys x tailfin before b last prior bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first hp0 oldDir prev oldPacket registry regions records zones oldX(proj1(proj1 LiveX))PassX Source Frame BsFloor KeyLo ltac:(lia)ltac:(lia)Room Size HP Saved Sources Clear(YjMO sys before b Yec bs pl rows n bo arr tx v prev dSys(YN _ _(proj1 Map)_ _ Root)Seen Frame HP(proj1(proj2(proj2 Prior)))OldCache DName AreaEntry KeyLo ltac:(lia)ThroughWords)ltac:(change(YbF(Yj b)msg);now rewrite Frame) (proj2(YgR before b bs pl rows n bo arr tx log buf cell dir floor reservation bytes msg fence first owns Frame(conj(proj1(Yith sys x tailfin before before bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation stop(Ynj last hp0 oldDir registry regions oldX) (proj1(proj1 LiveX))PassX Source eq_refl Room Size ltac:(lia)ltac:(lia)Clear))PacketBefore))))as remaining.
pose proof(Yiti sys x tailfin before b Yec Yce bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first hp0(YA6(Ynj last hp0 oldDir registry regions oldX))protected HP(YN _ _(proj1 Map)_ _ Root)Seen(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Head(Yck head x PrefixX))))Frame ThroughWords ltac:(pose proof Sources as(partsA&_&_&_&_&_&_&_&_&_&IndexAt);destruct(IndexAt tx HP Header)as(i&N&Sz&Ri&Cl&Fl&Cov);exists i;refine(conj N(conj Sz(conj Ri(conj Cl(conj Fl _)))));pose proof Saved as(wsA&plB&msgB&Group0&Ac0&_);intros c len Piece d k0 Part;exact(proj2(proj2(proj2(YTw oldX prior last hp0 registry regions oldPacket oldDir Group0 Ac0 d k0 Part)))c len(Cov c len Piece)))ltac:(lia)ltac:(lia)Size(proj1(proj1 LiveX))OldSegment Source(Yej sys before b bs tx Frame(Ych sys tailfin before bs tx DriverRows Pub))ltac:(refine(Yic tailfin b tx TxFields _);intros spec In;pose proof(YMI spec In)as Small;change(Yl(Yj b)tx(record_offset spec)=Yl tailfin tx(record_offset spec));rewrite Frame;unfold Yl;refine(proj2(proj2 Published)tx 72 _ _ _); [left;lia|unfold YD;rewrite Yq by(pose proof(w2n_lt stop);lia);lia])AtArea ltac:(intros ix KeyI ReadyI;pose proof Sources as(ps&_&_&Pair0&Free0&Directory0&Carry0&Orig0&Back0&Named0&_);exact(Yj7r last sys prior bs arr prev hp0 oldDir oldPacket registry regions records zones oldX ps tx ix buf Saved Directory0 Pair0 Free0 Named0 Carry0 Orig0 Back0 HP KeyI ReadyI))Limits Room remaining)as obligations.
exact(YitM sys x tailfin before b bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first hp0(YA6(Ynj last hp0 oldDir registry regions oldX))registry regions(Yj7p last sys prior bs arr prev hp0 oldDir oldPacket registry regions records zones oldX buf tx Saved Sources HP)AtArea OldSegment Source Frame ltac:(lia)Size obligations). }
pose proof(fun b Site Frame=>proj1(AtBuilder b Site Frame))as Builder.
unfold lo in L.
pose proof Registry as RegistryB.
destruct Registry as(z0&h0&previous&peers&oldOwn&oldTx&Top&Low88&More&Inners&Below&Dom0&Byte0&Slots&Kept&Each).
pose proof Top as(_&_&_&_&_&RowsZ&_&ReadyZ&_).
pose proof(YTu z0 sys bs tx h0 previous RowsZ ReadyZ Slots(fun r I=>Kept r(in_or_app _ _ _(or_introl I))(ReadyZ r I)))as ZSys.
pose proof(Below tx HP)as H0.
assert(Path:reached(Yh guestFn_process_unchecked_system_transaction)sys YaY before).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(YmoT input ctxt s0 k sys out before mark bs pl rows n bo arr tx log buf cell dir floor reservation stop msg fence first lower nib tailfin prev v z0 h0 previous peers oldOwn oldTx D Base Out To Seen Output Inc Cache KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(pose proof(w2n_lt arr);lia)ltac:(lia)KB Nibble L ltac:(lia)ltac:(lia)ltac:(lia)BufEnd Align U P BoArr BufStart CatalogFloor ltac:(lia)ltac:(lia)Size Entry Bands Layout Source Limits Published Iterator OldCache Move Limit OldIndex PLName Fit BufKey ltac:(rewrite Run;exact Cut)Nib Sponge ltac:(lia)Words Top Low88 More H0(Inners tx H0)Dom0 Byte0 ZSys(Ych sys tailfin before bs tx DriverRows Pub))as(hm&Hm&Refresh).
- intros c l a(q&Iq&Wq&Rq&Tq&Seg)Inside.
pose proof(Each q Iq Wq Rq Tq)as(Parts&_&_).
destruct(Parts c l Seg)as(HighC&_&_).
pose proof(YNr z0 sys h0 oldOwn bs oldTx arr previous peers tx v prev q Top Low88 OldCache More H0 ZSys Iq Rq)as ClearQ.
exact(eq_trans(ThroughWords q ClearQ c l Seg HighC a Inside)(Kept q(in_or_app _ _ _(or_intror Iq))Rq c l a Seg Inside)).
- intros c l(q&Iq&Wq&Rq&Tq&Seg).
pose proof(Each q Iq Wq Rq Tq)as(Parts&_&Index).
destruct(Parts c l Seg)as(_&BufLow&SeedC).
split;[exact BufLow|split;[exact(BuilderBound(Yij c l)SeedC)|]].
intros hh ix Ptr0 Name0 Ready0 p l0 Piece.
destruct(Index hh ix Ptr0 Name0 Ready0 p l0 c l Piece Seg)as[Z|Z];[now right|now left].
- intros b final Site Frame Eval;split.
2:{ split.
2:{ split.
- refine(Yic tailfin b tx TxFields _).
intros spec In;pose proof(YMI spec In)as Small.
change(Yl(Yj b)tx(record_offset spec)=Yl tailfin tx(record_offset spec)).
rewrite Frame;unfold Yl.
refine(proj2(proj2 Published)tx 72 _ _ _).
+left;lia.
+unfold YD;rewrite Yq by(pose proof(w2n_lt stop);lia);lia.
- refine(proj2(AtBuilder b Site Frame)_ _).
intros p0 k0(q&Iq&Wq&Rq&Tq&Seg)c0 l0 Piece.
pose proof(Each q Iq Wq Rq Tq)as(_&Private&_).
destruct(Private c0 l0 p0 k0 Piece Seg)as[Z|Z];[now right|now left]. }
exact(YQV sys b bs tx arr _ _ RegistryB Arr(Yej sys before b bs tx Frame(Ych sys tailfin before bs tx DriverRows Pub))). }
exact(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Path Site)Run Eval)).
- intros b q c len Eq Clear0 Seg.
destruct Source as(_&Db&Bb&WriteB&KeysB).
exact(YirV x tailfin before b bs pl rows n bo arr tx log buf msg fence first reservation stop(fun p k=>exists r,target_clear sys bs tx arr r/\YV r p k)c len(proj1(proj1(proj1 LiveX)))PassX Db Bb WriteB KeysB Eq Room Size(ex_intro _ q(conj Clear0 Seg))).
- exists before,mark,reservation,hm.
exact(conj Seen(conj Output(conj Inc(conj Hm Refresh)))).
Qed.
End Qera.
Module Qerb.
Import QbU QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW Qhy QaX QhI Qb8 QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Import Parameters.
Import QG QQ QY.
Import SourceSemantics.
Import Qah.
Import lemmas.
Import Qaw.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QbY QdO Qab QaQ QT QQ Qaf QJ QN QED Qat QiN Qas QG QY Qa9 Qai QaT QDm Qqh.
Import HostMemory.
Import Qt5 QNq.
Import QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb QcqP QG QJ QN QT QQ QY Qaw Qah Qaf Qai QbY Qh5.
Import QPz Qq2 QY9 QcqI.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
  Import Qer8 QA2.
Import QfA QKn Qcpr QXq QPz QcqK Qsj.
Import panSem.
Import Qq2 Q7r.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q5P.
Import Q9C Qhv QSB QbY.
Local Opaque evaluate.
Import QbU QkP Qhv QcvS QcvU Qctd QcJ Q5j QC6 Q5P.
Open Scope N_scope.
Import QbF QerW QerY Qera Qer8 QTO.
Theorem YmoV input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let high:=lower+1 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->Yfe start(high+1) ->forall bo arr pl rows n bs cell sys fin rv idx,YkN start bo pl bs cell ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->high+1<=clock fin ->Ylr start sys bo arr pl rows n bs cell ->w2n idx<=8191 -> (forall inc,reached body sys Yec inc ->FLOOKUP(globals inc)(strlit "bal_index")=Some(ValWord idx) /\Yu1 inc(w2n idx)) ->Yu1 fin(w2n idx).
Proof.
intros D start high U P Seeds Txs bo arr pl rows n bs cell sys fin rv idx Places Root Run Cut State Bound Prior.
pose proof(YjMz input ctxt s0 k high D U P bo arr pl rows n bs cell sys fin rv Places Root Run Cut State)as Miss.
destruct Places as(b&Rb&Pl&_&_&Sponge&Low&_&KeyLo&_).
pose proof State as((Cat&Cache&Link&Seed&Order) &Arch&Addr).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Hist:reached YaM b body sys)by(destruct(YTr sys fin rv(YN _ _(proj1 M)_ _ Root)Run)as(target&Target);destruct(YU1 input ctxt s0 k sys high target D Root Target ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)U P)as(b1&B1&Path&_);pose proof(YeT start b b1(proj1 M)Rb B1)as<-;exact Path).
destruct(YCe start sys bs arr M(Yaa _ _ _ D)Root Cache)as(v&prev&hp&H&Al&_).
pose proof(Arch hp H Al)as Archive.
destruct(YjMn input ctxt s0 k b sys fin high bs pl rows n bo arr cell rv D Rb Pl Hist U P Cut Run Cat Cache KeyLo Low Miss Seeds Link Seed Order Archive)as(Join&After&LowKept).
pose proof(YmoU input ctxt s0 k b sys fin high bs pl rows n bo arr cell rv D Rb Pl Hist U P Cut Run Cat Cache KeyLo Low Miss Seeds Link Seed Order Archive)as Refresh.
refine(YmoQ start sys fin rv high bs pl rows n bo arr cell M(Yaa _ _ _ D)U P Root Run ltac:(lia)ltac:(lia)Join Refresh(w2n idx)_).
intros before mid last v0 At Path Tail Time.
destruct(Prior before At)as(Bal&Lists).
assert(T:high+1<=clock last).
{ refine(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ _ Run Tail)).
eapply reached_trans;[|exact Path].
rewrite system_incorporate_shape in At;eapply reached_child;[exact At|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Tail)as Ev.
exact(YmoS input ctxt s0 k lower D U P Seeds Txs before mid idx(reached_trans _ _ _ _ _ _ Root At)Path ltac:(lia)Bal Bound Lists last v0 Tail Time).
Qed.
End Qerb.
Module Qerc.
Import QbU QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW Qhy QaX QhI Qb8 QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Import Parameters.
Import QG QQ.
Import SourceSemantics.
Import Qah.
Import lemmas.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QbY QaI QdO Qab Qlf QaQ QT QU QQ Qaf QJ QN QED Qat QiN Qas QG QqB Qa9 Qai QaT QDm Qqh.
Import HostMemory.
Import Qt5 QNq.
Import QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb QcqP QG QJ QN QT QU QQ Qah Qaf Qai QaI QbY Qh5.
Import QPz QY9 QcqI.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
  Import Qer8 QA2.
Import Qyo QfA QKn Qcpr QXq QPz QcqK Qsj.
Import panSem.
Import Q7r.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q5P.
Import Q9C Qhv QSB QbY QSa.
Local Opaque evaluate.
Local Lemma open_binding {F} mark target(u s:state 64 F)k sh e q:mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Import QerS Qer8.
Import QerT Qerb QbU QcJ.
Definition YmoW(start:state 64 HostMemory.HostMemory):=forall b h args sys inc,reached QG.entry_call start YaM b ->QUh.history_cache_origin b h args ->Yvc args h sys ->reached QG.entry_call start body sys ->reached body sys Yec inc ->FLOOKUP(globals inc)(strlit "bal_index")=Some(ValWord(n2w 0)) /\Yu1 inc 0.
Theorem YmoX input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->Yfe start(lower+1+1) ->YmoW start ->history_lists start(lower+1+1).
Proof.
intros D start U P Seeds Txs Early b h args sys mid rv At Origin Entry Rsys Body Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(evaluate_clock _ _ _ _ Body)as Tb.
pose proof(proj1 Origin)as Bh.
assert(Sh:clock sys<=clock h)by(destruct Entry as(vs&p&ls&rt&_&_& ->);cbn;lia).
destruct(YjAV input ctxt s0 k b h args sys(lower+1)D U P At Origin Entry Rsys ltac:(lia) (YTr sys mid rv(YN _ _(proj1 M)_ _ Rsys)Body))as(bo&arr&pl&rows&n&bs&cell&Pl&Ws&Bs&Sw&Low&KeyLo&BoLo&Sponge&Cat& (St&Zero)).
destruct(Ymg input ctxt s0 k b(lower+1)D U P ltac:(pose proof(Yas _ _ _ _ Bh);lia)At)as(pl0&_&_&_&_&Order&SpPl&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
assert(Places:YkN start bo pl bs cell)by(exists b;exact(conj At(conj Pl(conj Ws(conj Bs(conj Sw(conj Low(conj SpPl(conj KeyLo BoLo)))))))) ).
exact(YmoV input ctxt s0 k lower D U P Seeds Txs bo arr pl rows n bs cell sys mid rv(n2w 0)Places Rsys Body Time St(N.le_0_l _) (fun inc Route=>Early b h args sys inc At Origin Entry Rsys Route)).
Qed.
End Qerc.
Module Qerd.
Import QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal Qhy QaX QhI Qi5 Qb8 QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QG QaA QQ.
Import SourceSemantics.
Import Qac.
Import lemmas.
Import QaB.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QbY Qak Qac QaI QdO Qab Qlf QaQ QT QQ QJ QN QaA QED Qat QiN Qas QG QqB Qa9 Qai QaT QDm Qqh.
Import HostMemory.
Import Qt5 QNq.
Import QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb QcqP QG QJ QN QT QQ Qac Qai QaI Qak QbY Qh5.
Import QPz QY9 QcqI.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
  Import Qer8 QA2.
Import Qyo QfA QKn Qcpr QXq QPz QcqK Qsj.
Import panSem.
Import Q7r.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q5P.
Import Q9C Qhv QSB QbY.
Local Opaque evaluate.
Local Lemma open_binding {F} mark target(u s:state 64 F)k sh e q:mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Import Qak QaA QerS Qer8.
Import Qb8 QfS.
Lemma YmoY {F}(en t:state 64 F)rv:evaluate(Yh guestFn_bal_init,en)=(Some(panSem.Return rv),t) ->FLOOKUP(globals t)(strlit "bal_index")=Some(ValWord(n2w 0)).
Proof.
intro Run;unfold Yh in Run;cbn[guestFn_bal_init panLang.body]in Run.
do 4(let u:=fresh in lazymatch type of Run with evaluate((Seq ?a ?b),_)=_=>destruct(YaG a b _ _ _ eq_refl Run)as(u&_&Tail);clear Run;rename Tail into Run end).
lazymatch type of Run with evaluate((Seq ?a ?b),?st)=_=>set(last:=st)in*;destruct(YaG a b _ _ _ eq_refl Run)as(z&Assign&End)end.
rewrite evaluate_eqn in Assign;cbn[evaluate_body eval]in Assign;destruct(is_valid_value _ _ _ _)in Assign;[injection Assign as<-|discriminate Assign].
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
change(FLOOKUP(globals last|+ (strlit "bal_index",ValWord(n2w 0))) (strlit "bal_index")=Some(ValWord(n2w 0)));rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem YmoZ(start site:state 64 HostMemory.HostMemory)lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock site ->reached QG.entry_call start YaM site ->FLOOKUP(globals site)(strlit "bal_index")=Some(ValWord(n2w 0)) /\Yu1 site 0.
Proof.
intros M Base Prior Saved Cut Root.
destruct(YeX _ _ _ _ _ _ first_beacon_builder_route(proj1 M)Root)as(s&Visit&q&b& [= <-] &E&q2&u& [= <-] &Sk&_& <-).
assert(Skip:evaluate(panLang.Skip,b)=(None,u))by(inversion Sk;subst;assumption);rewrite evaluate_eqn in Skip;injection Skip as<-.
assert(Path:reached YwC s YaM b)by(eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact Sk]).
assert(Time:lower<=clock s)by(pose proof(Yas _ _ _ _ Path);lia).
destruct(Yctu start s lower M Base Prior Saved Visit Time)as(hp&fp&sp&Ptr&Low&Hi&_&_&_&Al&_).
pose proof(path_mapped _ _ _ _ M Visit)as Ms.
assert(Run:evaluate(YPr,s)=(None,b))by(inversion E;subst;assumption).
destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&rv&mid&Args&Look&RunB&_& ->).
assert(Fn:FLOOKUP Yi(strlit "bal_init")=Some([],(Yh guestFn_bal_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as Eq;subst pc.
lazymatch type of RunB with evaluate(_,?st)=_=>set(en:=st)in*end.
split;[exact(YmoY en mid rv RunB)|].
destruct(Yctt en mid hp rv Ms(proj1 Ptr)Low Hi Al RunB)as(buf&top&_&_&_&_&_&_&Rows&_).
destruct Rows as(bound&Name&_&Empty&_).
refine(Ymnu mid _ 0 eq_refl _).
intros dir Key h H;change(FLOOKUP(globals mid)(strlit "bal_accounts")=Some(ValWord hp))in Name;rewrite Name in Key;injection Key as<-.
destruct Empty as(ks&ns&ord&half&L&N&_).
destruct L as(_&_&_&_&_&_&_&_&Nodes&_).
exists ns,(n2w 1);split;[exact Nodes|split;[exact(N 64 _(or_intror(or_introl eq_refl)))|]].
intros i v Range;change(0<w2n i<1)in Range;lia.
Qed.
End Qerd.
Module Qere.
Import QbU QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW Qhy QaX QhI Qb8 QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag.
Import Parameters.
Import QG QQ.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QM4 QYB QfA QYO QbY QdO Qab Qd5 Qlf QaQ QT Qag QQ Qaf QJ QN QED Qat QiN Qas QG QqB Qa9 Qai QaT QDm Qqh.
Import HostMemory.
Import Qt5 QNq.
Import QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb QcqP QG QJ QN QT QQ Qaf Qai QbY Qh5.
Import QPz QY9 QcqI.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
  Import Qer8 QA2.
Import QfA QKn Qcpr QXq QPz QcqK Qsj.
Import panSem.
Import Q7r.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Q5P.
Import Q9C Qhv QSB Qd5 QbY QSa.
Local Opaque evaluate.
Local Lemma open_binding {F} mark target(u s:state 64 F)k sh e q:mark(Dec k sh e q)=false ->caller_path mark target u(Dec k sh e q)s ->exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target u q(set_var k v s).
Proof. intros No Path;inversion Path;subst;try congruence;eauto. Qed.
Import QerS Qer8.
Import QerT Qerb QbU QcJ.
Import Qerc Qerd Qer1 Qag.
Example sys_keeps_index:keeps_key(strlit "bal_index")YmnZ YjF=true/\ keeps_key(strlit "bal_index")YmnZ body=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition Ymoa(start:state 64 HostMemory.HostMemory):=forall b h args sys inc,reached QG.entry_call start YaM b ->QUh.history_cache_origin b h args ->Yvc args h sys ->reached QG.entry_call start body sys ->reached body sys Yec inc ->Yu1 b 0 ->Yu1 inc 0.
Theorem Ymob start:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ymoa start ->YmoW start.
Proof.
intros M B U P Step b h args sys inc At Origin Entry Root Route.
destruct(YmoZ start b 0 M B U P(N.le_0_l _)At)as(Zero&Old).
split;[|exact(Step b h args sys inc At Origin Entry Root Route Old)].
destruct Origin as(_&_&ret&Call&_&Frame).
destruct Entry as(vs&p&ls&rt&_&_&E).
destruct sys_keeps_index as(BC&SC).
rewrite(proj2(Yaf _ _(proj1 checked_index)_ _ _ _(YN _ _(proj1 M)_ _ Root)SC Route)).
rewrite E;change(FLOOKUP(globals h)(strlit "bal_index")=Some(ValWord(n2w 0))).
assert(G:globals h=globals ret)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame);rewrite G.
rewrite(Yao _ _(proj1 checked_index)(YjF,b)(YN _ _(proj1 M)_ _ At)BC _ _ Call).
exact Zero.
Qed.
End Qere.
Module Qerf.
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
Import QT QJ QbY Qdc Qak QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM Qak QG QT QJ Qow QOD QaQ Qcy Qha Qef QhA Qkb QzZ QaH Qab Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qti QmH QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QbL QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QJ Qaw Qcy Qb6 Qak Qem QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Qak QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QepN QdTm Qept Qepv Qepw.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import words.
Import finite_map.
Import Qeqz QerC QerD QerG.
Import QerI QerH QerO QerP Qer8 QerR Qer9.
Import QerT QerU.
Import QerV Qerc QcJ.
Theorem Ymoc:covered_starts(fun _ _ s0 k=>YmoW(set_clock(k+2)s0) ->YmoL(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ YmoO(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei))))).
intros input ctxt s0 k(First&D&Facts&Meter&Runs&_)Early.
set(start:=set_clock(k+2)s0).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa start M Base(Yfb start(proj1 M)Sites))as(U0&P0).
destruct(Ycd QG.entry_call start 0 U0 P0)as(U1&P1).
assert(Seeds:YbI start(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
exact(First(YmoX input ctxt s0(k+2)0 D U1 P1 Seeds Txs Early)).
Qed.
Theorem Ymod:covered_starts(fun _ _ s0 k=>YmoW(set_clock(k+1+2)s0) ->Ymny(set_clock(k+2)s0) ->forall p sys z,p=Yae \/p=sys_body ->reached QG.entry_call(set_clock k s0)p sys ->reached p sys Ybf z ->list_sites z).
Proof.
refine(Ya8 _ _ _(Yab _ _(Yi9 1 _ Ymoc)YmoN)).
intros input ctxt s0 k(Seed&Writers)Early.
exact(Writers(Seed Early)).
Qed.
End Qerf.
Module Qerg.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T QaT QciE QaP Q5S QaR QgQ Qek Qbp QlC QciI QciJ Qcfd Qcfc QcfT Qac QcP QBs QeN Qti Q2N.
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
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import QcC QQf Q3L QciK Q2M QaD QcD Qb5 Qev Qas QT QU Qdv Qcb Qaw Qb3 Qan Qaa Qa3 Qah QaI QzC Qyo Qcd QQ QbF QaH Qba Qc1 QSq Qai Qaf QJ Qab QeF Qcid Qcim QM1 QC6 QGa QDm QcJ Qi4 Qjx QcG QbL QfF QY QN Qau Qat QG Qa2 Qaz Qt5 QfA QcI4 QbU Qcnv QY9 Q7r QcjD QIe QTJ Q3k QpH QcjL QcjR QcjS Qc9j QcjW QcjM QcjP QcjJ QtP Q9P Qla QlT QBj Qae Qcjd Qcjc QR3 Qyp Qe5 Qgo QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta Qctb QaX Qb9 Qb8 Qbw Qb6T Qcja Qctc Qctd QcvT QcvS Qco3 Qcpr QKn Qd0s QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import Qd1b.OpusSystemCutAreaPublication.
Import Qd1c.OpusSystemCutLaterReady.
Import Qd1d.OpusSystemCutHistoryDriverTables.
Import Qd1d.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdJ8.
Local Definition scratchStart:N:=2952790016.
Import Qer8 Qeqy Qag Qcnu QES Qbb Q4l.
Theorem Ymoe input ctxt s0 k beacon sys fin high bs pl rows n bo arr cell ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in reached QG.entry_call start YaM beacon ->Ya beacon(strlit "pl")pl ->reached YaM beacon(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start high ->YB QG.entry_call start high ->lower<=clock fin ->Ykk(Yh guestFn_process_unchecked_system_transaction)sys ret fin ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n bs+80<=w2n(YE bs) ->w2n cell+8<=w2n bs ->Yzl sys ->YbI start high ->YcB sys bs ->Yin sys(Yc0(YhD sys)) -> (forall key,FLOOKUP(globals sys)Ybm=Some(ValWord key) ->forall w q,Yay sys w q ->YhB bs key q) ->YMk sys bs arr ->forall idx,Yu1 sys idx ->exists before,reached body sys Yec before/\Yu1 before idx.
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry BufOrder RegistryArchive.
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut ltac:(let H:=fresh in first[pose proof(evaluate_clock _ _ _ _ Run)as H|pose proof(Yv1 _ _ _ _ Run)as H];exact H)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(Yas _ _ _ _ Hist);lia).
pose proof(YxD input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached QG.entry_call start Yaq out/\Ya out(strlit "pl")pl/\ reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys).
{ destruct beacon_payload_route as(Route&Slot).
destruct(YeX _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o&Visit&Path).
exists o;split;[exact Visit|split].
- pose proof(YJo _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold Ya in*;rewrite<-Keep;exact Pl.
- exact(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Path)Hist). }
destruct ToOut as(out&Out&PLName&To).
destruct(Ymg input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)as(pl0&_&_&_&_&Nib&Sponge&Pl0&_).
unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as<-.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(YCe start sys bs arr Map(Qaw.Yaa _ _ _ D)Root Cache)as(v&prev&OldCache).
destruct(Ycd _ _ _ U0 P0)as(U&P).
assert(SpongeBs:w2n YG<=w2n bs).
{ pose proof Prior as((_&_&PlBound&_) &_);lia. }
destruct(Yjcy input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)as(after&launch&launched&child&head&before&mark&reservation&tx&log&buf&dir&floor&msg&fence&first&stop&Log&Tail&Msg&At&Call&Active&Quiet&Group&Head&Seen&Output&Inc&Geometry&Room&Size&Tables&Catalog& (WarmHead&Reg) &Stack&Empty&Link&Recipient&Links& (ready&AtReady&HeadRows&HeadKeep&Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in*.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Yjcz input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,Yn sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yn in HP,H;rewrite HP in H;injection H as<-;lia. }
destruct(Yjcl input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks&PreparedRows).
destruct(PreparedRows tx HP)as(Seed&PreTargets).
pose proof(Ych sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_&L1&L2&_);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->Ycf(YV q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L&Size0&End0).
exact(eq_trans(HeadKeep b len x ltac:(lia)Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp&os&fs&ws&_&_&Cap&_&_&_&Sz&Top&_).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(YVR head bs msg owns Link Recipient Fit Area)as(Query&Initial&Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len H;now left).
assert(KeyDir:w2n(YE bs)+52<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
destruct Geometry as[BufKey[Lo BoundTx]KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs&_&PL&_) & (idx&h&key&j&block&tab&_&Sk&J&Cap&_&KeyEnd&LogEnd&BoArr&_) &_).
destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Addr in Sk;injection Sk as<-.
rewrite Log in J;injection J as<-.
assert(Journal:forall x,reached driver head Yce x ->YbC x log).
{ intros x Visit.
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Head Visit))))as Path.
destruct(YM3 start out x sys _ _(proj1 Map)Out Path To)as(Name&Capacity).
unfold YbC;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_&_&_&_& (_&Name&_) &_).
destruct(YXj input ctxt s0 k beacon sys high driver head dir buf D Beacon Hist Root ltac:(lia)U0 P0(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))Name BufKey)as(DirBuf&IndexBound).
destruct RegistryArchive as(wa&itemA&bufA&last&hp0&oldDir&prior&oldPacket&registry&regions&records&zones&oldX&LiveA&KeyA&Header&Saved&Sources&ClearA&Registry).
rewrite BufKey in KeyA;injection KeyA as<-.
destruct(live_cache_unique sys wa itemA v prev LiveA OldCache)as(EqV&EqI);subst wa itemA.
assert(OldIndex:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix) /\Yau(YV ix)prev).
{ intros hp ix Ptr Ix I;pose proof(IndexBound _ Ix)as(Bd&_);split;[lia|].
intros b len c count Seg CacheSeg.
pose proof(YtX sys hp ix b len(YaQ sys hp ix I)Seg)as Above.
destruct(BufOrder buf BufKey v prev OldCache c count CacheSeg)as[LowPiece|HighPiece].
- right;lia.
- exact(YhbE sys bs buf Header ltac:(lia)v prev OldCache hp ix Ptr Ix I b len c count Seg CacheSeg HighPiece). }
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(YE bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)Ybm=Some(ValWord buf)).
{ rewrite(YNy sys before _(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)Seen);exact BufKey. }
pose proof Cache as(_&_&_&_& (_&_&_&nib&K&_) &_).
assert(Nibble:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out before _ D Out(reached_trans _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&R&W).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(protected:=Yyo sys bs tx arr owns).
pose proof(YSe sys head bs tx arr msg fence first owns ltac:(lia)SeedRows Caller WarmHead Tables)as FullGroup.
pose proof(conj(conj(conj(Yzj head bs tx msg fence first protected FullGroup) (proj2 Reg))Caller)Stack)as FullInit.
assert(Extend:forall q,Ycg 20 owns q ->Ycg 20 protected q).
{ intros q(FitQ&R);split;[exact FitQ|intros a X].
destruct(R a X)as(b&len&O&InCell);exists b,len;exact(conj(or_introl O)InCell). }
assert(FullTarget:Yny protected head).
{ intros ev Act;destruct(Target ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached QG.entry_call start driver head).
{ exact(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:YbW bs tx log bo arr floor)by exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(Yjcc input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor D Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor Seeds Digit Nib Sponge Low(fun b len R=>or_introl(Sub b len R))Journal(fun q Eq=>Extend q(Query q Eq))Initial Links Empty FullInit(or_introl Own)Room FullTarget AreaEntry BufOrder(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg))) (fun wide IncWide LiveWide ReadWide=>YDX bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead(YDZ bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D Map Driver eq_refl(fun b len R=>IncWide b len(or_introl R))Room JBounds Journal(YDY bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high D Map Driver U0 P0(YDW bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D(ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head)))))U0 P0 Nib Sponge Low JBounds eq_refl Room(fun b len R=>IncWide b len(or_introl R)) (YW5 head msg owns wide Query(fun b len R=>IncWide b len(or_introl R)))))))KeyEnd Seen Output Size)as(tailfin&x&TailRun&PrefixX&OnX&TimeX&PastX&_&_& (PassX&RootRows& (OldSegment&TxFields) &LiveX&PriorLoop) &Entry&Bands&Move&Fit&Source&Published&Iterator&FinishWarm&PacketBefore&Layout&Limits&AtArea&BuilderBound).
pose proof Group as(_&_&_&_&_&_&_&_&Tx&Fence&_).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
assert(Min:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Ord:Yaj bs tx)by(unfold Yaj;lia).
pose proof(Ych sys head tailfin bs tx SeedRows RootRows)as DriverRows.
pose proof(YirZ tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop Source Room Size)as Pub.
assert(ThroughWords:YvY sys sys before bs tx arr).
{ intros q Clear c len Seg LowC a Inside.
destruct(proj1 Clear c len Seg)as(Early&SizeC&EndC).
refine(eq_trans _(eq_trans(OldSegment c len a ltac:(lia)SizeC EndC Inside) (eq_trans(PriorLoop q Clear c len Seg LowC a Inside)(HeadTargets q Clear c len a Seg Inside)))).
destruct Source as(_&_&_&Write&_).
apply Write;intros i Off Alias;subst a;unfold YD in Inside.
rewrite Yq in Inside by(pose proof(w2n_lt stop);lia);lia. }
pose proof FinishWarm as WarmBefore.
pose proof Saved as(_&_&_&_&qqAc&_).
pose proof(YiwW _ _ _ _ _ _ _ _ _ _ _ qqAc(ClearA tx HP))as Clear.
intros boundIndex Given;exists before;split;[exact Seen|].
pose proof(Yit1 sys sys before bs tx arr _ ltac:(lia)ltac:(lia)Clear ThroughWords)as Cells.
assert(Same:FLOOKUP(globals before)(strlit "bal_accounts")=FLOOKUP(globals sys)(strlit "bal_accounts")).
{ exact(proj2(Yaf _ _(proj1 accounts_key_preserved)_ _ _ _(YN _ _(proj1 Map)_ _ Root)ProofBatch0138.Qcnu.history_keeps_directory Seen)). }
intros d Nd qqh qqHp;rewrite Same in Nd.
refine(YmnV sys before bs arr prev hp0 registry regions(Ynj last hp0 oldDir registry regions oldX)tx qqh d boundIndex _ Cells HP _(YbH _ _ _ _ Seen)Nd(Given d Nd tx HP)).
- exists last,oldDir,prior,oldPacket,records,zones,oldX;exact(conj Saved(conj eq_refl ClearA)).
- destruct Entry as(qqw0&qqitem0&_&_&_&qqh1&_&_&_&qqH1&_&_&_&qqL1&qqL2&qqL3&qqL4&_).
unfold Yn in qqH1,qqHp;rewrite qqHp in qqH1;injection qqH1 as<-;lia.
Qed.
End Qerg.
Module Qerh.
Import Classical.
Import Ast HostMemory.
Import QvG QvP Q3p Q38 QY6 QIB Q0x Q2Y Q4k QCB QDX Q37 QJs QkM Q26 QTg Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QkY Q5e QVz Q6d QBb Qxs QBc Q5W Q51 QFu Q5V Q2F Q5s QXz QJ3.
Import Q6r Q6G Q5R Q4z QGI QAi QRa QTV QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH.
Import SourceSemantics.
Import finite_map.
Import QZ7 Q6R Q8B QYL QaBh QaYI Qasc Q53 Qa0Z QZH Qa0x QasV QpE Qaa1 QaYF QaoR.
Import words alignment.
Import QciB Qcj4 Q8k Qcj5 QcjD Qcnt Qcnu.
Import Base.
Import Qb8U QVC Qchz Qcqg QaiF Q9v Qazy Qazz Q5r QgI QtU QQf Qb1F QcYc QcYd QZg Qcoi QNI Qceo Qcep Qq1 QqG Q6T Qcfd Qcfc Qcfb QcfT QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl QcWv Q60 QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QcYI QcYv Q7R QcZT QYX QcYH Qwz QbES QbBM QbBJ QbBL Q8R QbR5 QQi QZE Q8x QbBr QbBs QbBu QbBz QVF QbR0 QbR1 QbR2 QbR3 QbR4 QPT QAa Q4J Q17 Q0u QHK QyN Q8y QdH QoT Qpy QMs QKr QCO Qsx Qhj Qem QSF Qf0 QmZ MessageFields QG2 QHj QR7 QV0 QBh QXc Qar1 QIY Q4G QAw Qww QP5 QEx QwK Q8G QA1 QbOs Qbgz Qbse Qbst QE1 QbRq Q5Q QUa QXY Qwa QOD QzZ QfF QUk Qr7 QcZW Qbsv Qbsg Qbh0 Q9a QbjE QbS4 QPW Q9o Qbsu Qbsh QcX0 Qbh1 QcQv Q9b Q7X QhV QpI QyS Qb5y Q9X Q9y Qb5z Qb60 Qgk Qjc Q2V.
Import QRp QUo Qlc RunInvCont QLM QhA QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtV QtT QOF QNV QOp QOL QxR QeQ QBR QFE QKJ QLB QEr RmdEffect ShaEffect QPe QJ7 QOR QDq QJf Qke Qkm Qwr QD2 QME QC5 QwW Qmz FirstDirectRows QnC Qhl QEH QTA QjJ QRY QSu QcK Qdx Qby QbM Qum QF4 SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2 Qf9 QJ0 LinDom LinRel QFt QP2 SiteTracker QbRO QRk QhD Q7l QbRy QPP QQh Qow Quj QbX QCu QtL Qkz QVW QF7 Qadj QeG Qqb QaMp QAJ QCJ QzL QbLt QcZX Qup Qap Qvj Qgp Q2X QAv Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qkh QfW Qfp Ql5 QoP Qjv BBPc BBJump BBSwap Qee Qj5 Qgr Qsm Qgs QoX QmN QS7 QcoA QcoB QrQ QcoD QcoE FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4 QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol BBCopy QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG Q4Z Q7Y.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3z QSB QJc QqO QuY QcII QXX QcIL QcIP Q6K Qc3y QkV Qh5 Q5d QUh Qcpk Qcpl QYj QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW Qhy QaX QhI Qb8 QfS Qbe QCf QiF Qnj Qha QgV Qkb QiP QKL QXL QX6 QYm QM4 QYB QYO QbY QaI Qd5 QaQ QED QiN Qt5 QNq QWZ QYJ QUL QPq QWm Q0D Q0M Qyj Qqh QQb Qchn QJK QaH QKn Qcpr QXq QPz QcqK Qsj Q7r QcvS Qctd QcI4 QcJ QC6 Q5P QcvM Q1J.
Import panProps.
Import QBZ QWk QmO QEc QWc QmH QlO QVm QUK QV2 QJ9 QVt QWD Q7m QTJ Q2B Q2O QdO QciA Qcj6 Qcng Qac Qcnr Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N QlT Q4x Qti Qq5 Q9B Q0C Qa9 Qas QeN QT QU QH9 Qai QJ Qab QpH QqH QBj QGa QQj QBs QN Qat QG QAW QfA Q69 Qag Qah QQ QaT QDm QM1 QtP QPv QUQ QKs QTs Qcnv.
Import Qcnw QY9 Qco0 Qcnc Qc6C Qcnd Qcnf Qaw Qd0o Qd0p Qd0s QUM Q4c Q5j QTO QcvZ Qhv Qcqh Qq2 QdK QkP QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutExtTarget.
Import QI9.OpusSystemCutEntry.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T QaT QciE QaP Q5S QgQ Qbp QciI Qcfd Qcfc QcfT Qac QBs QeN Qti Q2N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import QQf QciK Qas QT QU QdK Qaw Qa3 Qah QaI QQ QbF QaH Qai QJ Qab Qcid Qcim QM1 QC6 QGa QDm QcJ Qi4 QcG QfF QN Qat QG Qa2 Q5j Qt5 QfA QcI4 QkP Qcnv QY9 Q7r Q4c QcjD QTJ Q3k QpH QcjL QcjR QcjS Qc9j QcjW QcjM QcjP QcjJ QtP QlT QBj Qcjd Qcjc QR3 Qyp QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta Qctb QaX Qb8 Qcja Qctc Qctd QcvT QcvS Qco3 Qcpr QKn Qd0s QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import Qd1b.OpusSystemCutAreaPublication.
Import Qd1c.OpusSystemCutLaterReady.
Import Qd1d.OpusSystemCutHistoryDriverTables.
Import Qd1d.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Import QfS.
Import Qd1d.OpusSystemCutFirstScan.
Import Qd1d.OpusSystemCutFirstSeed.
Import Qd1d.OpusSystemCutFirstMark.
Import QI9.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdJ8 QdJ9 QdJA.
  Import Qerg Qere Qer8 Qer1.
Definition YCG(s:S):=exists idx,FLOOKUP(globals s)(strlit "bal_index")=Some(ValWord idx) /\w2n idx<=8191/\Yu1 s(w2n idx).
Definition Ymof(start:S)cutoff:=forall b first sys,reached QG.entry_call start YaM b ->reached YaM b body first ->Y09 Yk2 b Yof first sys ->reached QG.entry_call start body sys ->cutoff<=clock sys ->(exists target,Ya sys(strlit "target")target) ->YCG sys.
Lemma Ymog input ctxt s0 k lower inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->Yfe start(lower+1+1) ->lower+1+1<=clock inc ->YjaR start inc ->Ymof start(lower+1+1) ->YCG inc.
Proof.
intros D start U P Seeds Txs Time(b&first&sys&Rb&First&After&Rs&Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(Yas _ _ _ _ Seen)as Down.
destruct(cut_raised start(lower+1)U P)as(U2&P2).
assert(Late:Ykk body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
assert(Target:exists target,Ya sys(strlit "target")target)by exact(YjaP sys inc _(proj1 Ms)Late).
destruct(YjaO input ctxt s0 k(lower+1)D U2 P2(Yvd input ctxt s0 k(lower+1)D U P Seeds)Txs sys b first Rs ltac:(lia)Rb First After Target)as(bo&arr&pl&rows&n&bs&cell&Places&State).
destruct Places as(b1&Rb1&Pl&_&_&_&Low&_&KeyLo&_).
pose proof(YeT start b b1(proj1 M)Rb Rb1)as<-.
pose proof State as((Cat&Cache&Link&Seed&Order) &Arch&Addr).
assert(Hist:reached YaM b body sys).
{ destruct Target as(target&Target);destruct(YU1 input ctxt s0 k sys(lower+1)target D Rs Target ltac:(lia)U P)as(b2&B2&Path&_).
pose proof(YeT start b b2(proj1 M)Rb B2)as<-;exact Path. }
destruct(YCe start sys bs arr M(Yaa _ _ _ D)Rs Cache)as(v&prev&hp&H&Al&_).
pose proof(Arch hp H Al)as Archive.
assert(Miss:Yzl sys)by exact(YjAT input ctxt s0 k b sys(lower+1)pl bs D Rb Pl Rs(proj1(proj1 Cat))ltac:(lia)U P Addr).
intro Bound.
destruct(Bound b first sys Rb First After Rs ltac:(lia)Target)as(idx&Id&Cap&L).
destruct(Ymoe input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ D Rb Pl Hist U P ltac:(lia)Late Cat Cache KeyLo Low Miss Seeds Link Seed Order Archive(w2n idx)L)as(inc2&Seen2&Scan).
pose proof(YCf sys inc inc2(proj1 Ms)Seen Seen2)as<-.
exists idx;split;[|exact(conj Cap Scan)].
exact(eq_trans(proj2(Yaf _ _(proj1 checked_index)_ _ _ _(proj1 Ms)(proj2 sys_keeps_index)Seen))Id).
Qed.
End Qerh.
Module Qeri.
Import Classical.
Import Ast HostMemory.
Import QvG QvP Q3p Q38 QY6 QIB Q0x Q2Y Q4k QCB QDX Q37 QJs QkM Q26 QTg Qnu Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y Q3F QkY QZ9 Q47 QZ2 Q48 Q5e QVz Q6d QBb Qxs QBc Q5W Q51 QFu Q5V Q2F Q5s QXz QJ3.
Import Q6r Q6G Q5R Q4z QGI QAi QRa QTV QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH.
Import SourceSemantics.
Import finite_map.
Import QZ7 Q6R Q8B QYL QaBh QaYI Qasc Q53 Qa0Z QZH Qa0x QasV QpE Qaa1 QaYF QaoR.
Import words alignment.
Import QciB Qcj4 Q8k Qcj5 QcjD Q9P Qcnt Qcnu.
Import Base.
Import Qb8U QVC Qc40 Qchz Qcqg QaiF Q9v Qazy Qazz Q5r QgI QtU QQf Qb1F QcYc QcYd QZg Qcoi QNI Qceo Qcep Qq1 QqG Q6T Qcfd Qcfc Qcfb QcfT QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl QcWv Q60 QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QcYI QcYv Q7R QcZT QYX QcYH Qwz QbES QbBM QbBJ QbBL Q8R QbR5 QQi QZE Q8x QbBr QbBs QbBu QbBz QVF QbR0 QbR1 QbR2 QbR3 QbR4 QPT QAa Q4J Qot Q17 Q0u QHK QyN Q8y QdH QoT Qpy QMs QKr QCO Qsx Qhj Qem QSF Qf0 QmZ MessageFields QG2 QHj QR7 QV0 QBh QXc Qar1 QIY Q4G QAw Qww QP5 QEx QwK Q8G QA1 QbOs Qbgz Qbse Qbst QE1 QbRq Q5Q QUa QXY Qwa QOD QzZ QfF QUk Qr7 QcZW Qbsv Qbsg Qbh0 Q9a QbjE QbS4 QPW Q9o QoL Qbsu Qbsh QcX0 Qbh1 QcQv Q9b Q7X QhV QpI QyS Qb5y Q9X Q9y Qb5z Qb60 Qgk Qjc Q2V.
Import QRp QUo Qlc RunInvCont QHk QLM QhA QH5 QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QBR QFE QKJ QLB QEr RmdEffect ShaEffect QPe QJ7 QOR QDq QJf Qke Qkm Qwr QD2 QME QC5 QwW Qmz FirstDirectRows QnC Qhl QEH QTA QjJ QRY QSu QcK Qdx Qby QbM Qum QF4 SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2 Qf9 QJ0 LinDom LinRel QFt QP2 SiteTracker QbRO QRk QhD Q7l QbRy QPP QQh Qow Quj QbX QCu QtL Qkz QVW QF7 Qadj QeG Qqb QaMp QAJ QCJ QzL QbLt QcZX Qup Qap Qvj Qgp Q2X QAv Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qiq Qkh QfW Qfp Ql5 QfY QoP Qjv BBPc BBJump BBSwap Qee Qj5 Qgr Qsm Qgs QoX QmN QS7 QtW QcoA QcoB QrQ QcoD QcoE Qdv FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4 QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol BBCopy QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp Q2M Q3L QfI Qjx QcG Q4Z Q7Y.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3z QSB QJc QqO QuY QcII QXX QcIL QcIP Q6K Qc3y QkV Qh5 QbL Q5d QUh Qcpk Qcpl QYj QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal Qbw QgW QaX QhI Qb8 QgT QfS Qeg Qbe QCf QiF Qnj Qha QgV Qkb QiP Qek Qcd QKL QXL QX6 QYm QM4 QYB QYO QbY QaI Qlf QaQ Qcb QED QiN QqB Qt5 QNq QWZ QYJ QUL QPq QWm Q0D Q0M Qyj Qqh QQb Qchn QJK QaH Qyo QKn Qcpr QXq QPz QcqK Qsj Q7r QcvS Qctd QcI4 QcJ QC6 Q5P QcvM Q1J.
Import panProps.
Import QBZ QWk QmO QEc QWc QmH QlO QVm QUK QV2 QcC QJ9 QVt QWD Q7m QTJ Q2B Q2O QdO QciA Qcj6 Qcng Qac Qcnr Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N QlT Q4x Qti Qbb Qq5 Q9B QcP Qaa Q0C Qa9 QaR QaD QcD Qb9 Qb5 Qev Qas QeN QT QU Qb3 Qan QH9 QzC Qba Qc1 Qai QJ Qab QpH QqH QBj QGa QQj QBs QN Qau Qat QG Qaz QAW QfA QbU QEj Qae Q69 Qag Qaf QY Qah QQ Qbi QlC QaT QDm QeF QM1 QtP Qla QPv QUQ QKs QTs Qcnv.
Import Qcnw QY9 Qco0 Qcnc Qc6C Qgo Qcnd Qcnf Qaw Qd0o Qd0p Qd0s QUM QTO QcvZ Qhv Qcqh Qq2 QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutExtTarget.
Import QI9.OpusSystemCutEntry.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T QaT QciE QaP Q5S QaR QgQ Qek Qbp QlC QciI QciJ Qcfd Qcfc QcfT Qac QcP QBs QeN Qti Q2N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import QcC QQf Q3L QciK Q2M QaD QcD Qb5 Qev Qas QT QU Qdv Qcb Qaw Qb3 Qan Qaa Qa3 Qah QaI QzC Qyo Qcd QQ QbF QaH Qba Qc1 QSq Qai Qaf QJ Qab QeF Qcid Qcim QM1 QC6 QGa QDm QcJ Qi4 Qjx QcG QbL QfF QY QN Qau Qat QG Qa2 Qaz Qt5 QfA QcI4 QbU Qcnv QY9 Q7r QcjD QTJ Q3k QpH QcjL QcjR QcjS Qc9j QcjW QcjM QcjP QcjJ QtP Q9P Qla QlT QBj Qae Qcjd Qcjc QR3 Qyp Qgo QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta QEj Qctb QaX Qb9 Qb8 Qbw Qb6T Qcja Qctc Qctd QcvT QcvS Qco3 Qcpr QKn Qd0s QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import Qd1b.OpusSystemCutAreaPublication.
Import Qd1c.OpusSystemCutLaterReady.
Import Qd1d.OpusSystemCutHistoryDriverTables.
Import Qd1d.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Import Qc41 QHk QEj QfS.
Import Qd1d.OpusSystemCutFirstScan.
Import Qd1d.OpusSystemCutFirstSeed.
Import Qd1d.OpusSystemCutFirstMark.
Import QI9.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdJ8.
Local Definition scratchStart:N:=2952790016.
Import Qer8.
Theorem Ymoh input ctxt s0 k beacon sys fin high bs pl rows n bo arr cell ret lo0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let lower:=high+1 in reached QG.entry_call start YaM beacon ->Ya beacon(strlit "pl")pl ->reached YaM beacon(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start high ->YB QG.entry_call start high ->lower<=clock fin ->Ykk(Yh guestFn_process_unchecked_system_transaction)sys ret fin ->YbR sys bo arr pl rows n bs cell ->YdM start sys bs arr ->w2n bs+80<=w2n(YE bs) ->w2n cell+8<=w2n bs ->Yzl sys ->YbI start high ->YcB sys bs ->Yin sys(Yc0(YhD sys)) -> (forall w q,Yay sys w q ->forall c l,YV q c l ->w2n c+l<=w2n bs) ->YsL sys bs ->sourceBase<=w2n lo0 -> (forall key,FLOOKUP(globals sys)Ybm=Some(ValWord key) ->initialized_builder_tables sys lo0 key builder_rows) ->exists before,reached body sys Yec before/\Yu1 before 0.
Proof.
intros D start lower Beacon Pl Hist U0 P0 Cut Run Prior Cache KeyLo Cell Miss Seeds SysLinks AreaEntry LowCache InitBlock LoLow Slab0.
assert(BufOrder:forall key,FLOOKUP(globals sys)Ybm=Some(ValWord key) ->forall w q,Yay sys w q ->YhB bs key q).
{ intros key _ w q Live c l Seg;left;exact(LowCache w q Live c l Seg). }
assert(SysTime:high+1<=clock sys)by exact(N.le_trans _ _ _ Cut ltac:(let H:=fresh in first[pose proof(evaluate_clock _ _ _ _ Run)as H|pose proof(Yv1 _ _ _ _ Run)as H];exact H)).
assert(Map0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
assert(BeaconTime:high<=clock beacon)by(pose proof(Yas _ _ _ _ Hist);lia).
pose proof(YxD input ctxt s0 k beacon high pl D U0 P0 Beacon BeaconTime Pl)as Digit.
assert(ToOut:exists out,reached QG.entry_call start Yaq out/\Ya out(strlit "pl")pl/\ reached Yaq out(Yh guestFn_process_unchecked_system_transaction)sys).
{ destruct beacon_payload_route as(Route&Slot).
destruct(YeX _ _ _ _ start beacon Route(proj1 Map0)Beacon)as(o&Visit&Path).
exists o;split;[exact Visit|split].
- pose proof(YJo _ _ _ _ _ _ _ Route Slot(proj1(path_mapped _ _ _ _ Map0 Visit))Path)as Keep.
unfold Ya in*;rewrite<-Keep;exact Pl.
- exact(reached_trans _ _ _ _ _ _(YdD _ _ _ _ _ Path)Hist). }
destruct ToOut as(out&Out&PLName&To).
destruct(Ymg input ctxt s0 k beacon high D U0 P0 BeaconTime Beacon)as(pl0&_&_&_&_&Nib&Sponge&Pl0&_).
unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as<-.
pose proof(reached_trans _ _ _ _ _ _ Out To)as Root.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
destruct(YCe start sys bs arr Map(Qaw.Yaa _ _ _ D)Root Cache)as(v&prev&OldCache).
destruct(Ycd _ _ _ U0 P0)as(U&P).
assert(SpongeBs:w2n YG<=w2n bs).
{ pose proof Prior as((_&_&PlBound&_) &_);lia. }
destruct(Yjcy input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret D Out To U P Cut Run Prior Cell Cache KeyLo SpongeBs Miss)as(after&launch&launched&child&head&before&mark&reservation&tx&log&buf&dir&floor&msg&fence&first&stop&Log&Tail&Msg&At&Call&Active&Quiet&Group&Head&Seen&Output&Inc&Geometry&Room&Size&Tables&Catalog& (WarmHead&Reg) &Stack&Empty&Link&Recipient&Links& (ready&AtReady&HeadRows&HeadKeep&Advance)).
set(bytes:=w2n stop-w2n reservation).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop)in*.
pose proof Group as(_&_&_&_&_&_&_&_&_&_&_&_&_&Ts&_).
pose proof(Yjcz input ctxt s0 k out sys fin lower bs pl rows n bo arr cell ret after launch tx D Out To U P Cut Run Prior Cell Tail At Ts)as HP.
assert(Limit:forall h,Yn sys h ->w2n h<=w2n tx).
{ intros h H;unfold Yn in HP,H;rewrite HP in H;injection H as<-;lia. }
destruct(Yjcl input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell ret after ready D Beacon Pl SysLinks Out To U P Cut Run Prior Cell Tail AtReady)as(ReadyLinks&PreparedRows).
destruct(PreparedRows tx HP)as(Seed&PreTargets).
pose proof(Ych sys ready head bs tx Seed HeadRows)as SeedRows.
assert(BsFloor:88<=w2n bs)by(pose proof(proj1 Prior)as(_&L1&L2&_);lia).
assert(HeadTargets:forall q,target_clear sys bs tx arr q ->Ycf(YV q)sys head).
{ intros q Clear b len x Seg Inside.
destruct(proj1 Clear b len Seg)as(L&Size0&End0).
exact(eq_trans(HeadKeep b len x ltac:(lia)Size0 End0 Inside)(PreTargets q Clear b len x Seg Inside)). }
pose proof(Advance ReadyLinks)as Caller.
assert(Area:owns(n2w 88:word 64)(w2n bs+80-88)).
{ left;left;left;do 5 right;split;reflexivity. }
assert(Fit:w2n msg+40<=scratchStart).
{ pose proof Group as(hp&os&fs&ws&_&_&Cap&_&_&_&Sz&Top&_).
change(w2n hp<=scratchStart)in Cap;lia. }
destruct(YVR head bs msg owns Link Recipient Fit Area)as(Query&Initial&Target).
clear Fit.
pose proof(conj(conj Reg Caller)Stack)as Init.
assert(Own:owns reservation bytes)by exact(or_intror(conj eq_refl eq_refl)).
assert(Sub:forall x len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first x len ->owns x len)by(intros x len H;now left).
assert(KeyDir:w2n(YE bs)+52<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
assert(ArrDir:w2n arr+128<=w2n dir).
{ pose proof Catalog as(_&_&_&_&_&_&_& (Low&_) &_).
destruct Geometry;lia. }
pose proof Geometry as Geo.
destruct Geometry as[BufKey[Lo BoundTx]KeyBound BufStart Align BufEnd CatalogFloor].
pose proof Prior as((Bs&_&PL&_) & (idx&h&key&j&block&tab&_&Sk&J&Cap&_&KeyEnd&LogEnd&BoArr&_) &_).
destruct(Ym5 input ctxt s0 k sys _ sys D Root(reached_root _ _))as(bs0&Bs0&Addr).
rewrite Bs in Bs0;injection Bs0 as<-;rewrite Addr in Sk;injection Sk as<-.
rewrite Log in J;injection J as<-.
assert(Journal:forall x,reached driver head Yce x ->YbC x log).
{ intros x Visit.
pose proof(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Head Visit))))as Path.
destruct(YM3 start out x sys _ _(proj1 Map)Out Path To)as(Name&Capacity).
unfold YbC;rewrite Name,Capacity;exact(conj Log Cap). }
pose proof Catalog as(_&_&_&_& (_&Name&_) &_).
destruct(YXj input ctxt s0 k beacon sys high driver head dir buf D Beacon Hist Root ltac:(lia)U0 P0(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))Name BufKey)as(DirBuf&IndexBound).
assert(OldIndex:forall h ix,Yn sys h ->FLOOKUP(globals sys)(Yag true)=Some(ValWord(Yo ix)) ->YaB sys h ix ->w2n dir<=w2n(Yo ix) /\Yau(YV ix)prev).
{ intros hp ix Ptr Ix I;pose proof(IndexBound _ Ix)as(Bd&_);split;[lia|].
intros b len c count Seg CacheSeg.
pose proof(YtX sys hp ix b len(YaQ sys hp ix I)Seg)as Above.
destruct(BufOrder buf BufKey v prev OldCache c count CacheSeg)as[LowPiece|HighPiece].
- right;lia.
- pose proof(LowCache v prev OldCache c count CacheSeg);lia. }
assert(Before:w2n bs+80<=w2n log)by lia.
assert(Arr:w2n arr+128<=w2n tx)by lia.
assert(Low:w2n pl<=w2n bs)by lia.
assert(BO:w2n(YE bs)+52<=w2n bo)by lia.
assert(KB:FLOOKUP(globals before)Ybm=Some(ValWord buf)).
{ rewrite(YNy sys before _(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Root)Seen);exact BufKey. }
pose proof Cache as(_&_&_&_& (_&_&_&nib&K&_) &_).
assert(Nibble:FLOOKUP(globals before)YaF=Some(ValWord nib)).
{ rewrite(YiY input ctxt s0 k out before _ D Out(reached_trans _ _ _ _ _ _ To Seen));exact K. }
pose proof(Nib nib K)as N0.
set(lo:=N.max(w2n nib+64)(w2n YG)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
set(region:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)reservation stop).
assert(Words:forall a,Yf6 pl bo a ->Yew region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YvX bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p&len&R&W).
assert(Cover:exists p len,region p len/\YD p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
unfold lo;change(w2n YG)with 2701132496 in*.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yew;rewrite Yq by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
set(protected:=Yyo sys bs tx arr owns).
pose proof(YSe sys head bs tx arr msg fence first owns ltac:(lia)SeedRows Caller WarmHead Tables)as FullGroup.
pose proof(conj(conj(conj(Yzj head bs tx msg fence first protected FullGroup) (proj2 Reg))Caller)Stack)as FullInit.
assert(Extend:forall q,Ycg 20 owns q ->Ycg 20 protected q).
{ intros q(FitQ&R);split;[exact FitQ|intros a X].
destruct(R a X)as(b&len&O&InCell);exists b,len;exact(conj(or_introl O)InCell). }
assert(FullTarget:Yny protected head).
{ intros ev Act;destruct(Target ev Act)as(pm&tgt&Size0&L1&L2&Q).
exists pm,tgt;exact(conj Size0(conj L1(conj L2(Extend tgt Q)))). }
assert(Driver:reached QG.entry_call start driver head).
{ exact(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head))). }
pose proof(path_mapped _ _ _ _ Map Driver)as MappedHead.
assert(JBounds:YbW bs tx log bo arr floor)by exact(conj Before(conj LogEnd(conj BoArr(conj Arr CatalogFloor)))).
destruct(Yjcc input ctxt s0 k out sys fin high bs pl rows n bo arr cell ret after launch launched head child tx log buf msg fence first protected cell dir reservation stop before floor D Out To U0 P0 Cut Run Prior Cache BufStart BufEnd BufKey Lo Tail Msg Log At Call Active Quiet Group Head Cell Before Arr CatalogFloor Seeds Digit Nib Sponge Low(fun b len R=>or_introl(Sub b len R))Journal(fun q Eq=>Extend q(Query q Eq))Initial Links Empty FullInit(or_introl Own)Room FullTarget AreaEntry BufOrder(fun q Clear c len Seg=>or_intror(ex_intro _ q(conj Clear Seg))) (fun wide IncWide LiveWide ReadWide=>YDX bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide start head high MappedHead(YDZ bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D Map Driver eq_refl(fun b len R=>IncWide b len(or_introl R))Room JBounds Journal(YDY bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high D Map Driver U0 P0(YDW bs pl rows n bo arr tx log buf cell dir floor msg fence first reservation bytes wide input ctxt s0 k head high stop D(ex_intro _ out(conj Out(reached_trans _ _ _ _ _ _ To(reached_trans _ _ _ _ _ _ Tail(reached_trans _ _ _ _ _ _ At Head)))))U0 P0 Nib Sponge Low JBounds eq_refl Room(fun b len R=>IncWide b len(or_introl R)) (YW5 head msg owns wide Query(fun b len R=>IncWide b len(or_introl R)))))))KeyEnd Seen Output Size)as(tailfin&x&TailRun&PrefixX&OnX&TimeX&PastX&_&_& (PassX&RootRows& (OldSegment&TxFields) &LiveX&PriorLoop) &Entry&Bands&Move&Fit&Source&Published&Iterator&FinishWarm&PacketBefore&Layout&Limits&AtArea&BuilderBound).
pose proof Group as(_&_&_&_&_&_&_&_&Tx&Fence&_).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yaa _ _ _ D).
assert(Min:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(Ord:Yaj bs tx)by(unfold Yaj;lia).
pose proof(Ych sys head tailfin bs tx SeedRows RootRows)as DriverRows.
pose proof(YirZ tailfin before bs pl rows n bo arr tx log buf msg fence first reservation stop Source Room Size)as Pub.
assert(ThroughWords:YvY sys sys before bs tx arr).
{ intros q Clear c len Seg LowC a Inside.
destruct(proj1 Clear c len Seg)as(Early&SizeC&EndC).
refine(eq_trans _(eq_trans(OldSegment c len a ltac:(lia)SizeC EndC Inside) (eq_trans(PriorLoop q Clear c len Seg LowC a Inside)(HeadTargets q Clear c len a Seg Inside)))).
destruct Source as(_&_&_&Write&_).
apply Write;intros i Off Alias;subst a;unfold YD in Inside.
rewrite Yq in Inside by(pose proof(w2n_lt stop);lia);lia. }
pose proof FinishWarm as WarmBefore.
assert(BaseBs:sourceBase<=w2n bs)by lia.
pose proof(YN _ _(proj1 Map)_ _ Root)as CodeSys.
pose proof(Ych sys tailfin before bs tx DriverRows Pub)as Whole.
destruct(Yjd4 sys bs BaseBs InitBlock)as(old0&Rows0&Ready0).
destruct(YhSH sys bs arr BaseBs InitBlock)as(Based0&tab0& (Slot0&Zero0&_)).
assert(OuterEmpty:Qc40.YvI before bs).
{ refine(Yjd5 sys before bs tx _ old0 Rows0 Ready0 Whole _).
intros bw Cw;rewrite Slot0 in Cw;injection Cw as<-;exact Zero0. }
destruct(YeNf sys before _ CodeSys Seen)as(NameS&NameD).
pose proof(proj2(Yaf _ _(proj1 system_account_index_name)_ _ _ _ CodeSys(proj2 system_account_index_name)Seen))as NameA.
assert(DirB:FLOOKUP(globals before)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof PacketBefore as(_&_&_&_&_&_&_&_& (_&DirB&_) &_);exact DirB. }
pose proof(Slab0 buf BufKey)as Slab.
assert(lo0=dir).
{ pose proof Slab as(_&N1&_);change(FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord lo0))in N1.
rewrite NameD,N1 in DirB;now injection DirB. }
subst lo0.
assert(ClearSlab:forall q,(forall c l,YV q c l ->w2n dir<=w2n c/\24<=l/\w2n c+l<=w2n buf) ->target_clear sys bs tx arr q).
{ intros q Span;exact(Yjd7 sys bs tx arr dir buf v prev q BaseBs InitBlock OldCache(LowCache v prev OldCache)ltac:(lia)ltac:(lia)ArrDir BufEnd Span). }
exists before;split;[exact Seen|].
assert(SlabB:initialized_builder_tables before dir buf builder_rows).
{ apply(Yjd1 sys before builder_rows dir buf Slab(YbH _ _ _ _ Seen)).
- intros r I;cbn[builder_rows List.In]in I.
destruct I as[<-|[<-|[<-|[]]]];[exact NameD|exact NameA|exact NameS].
- intros q Span a Ca.
pose proof(Span _ _(or_introl(conj eq_refl eq_refl)))as(Hi&_).
exact(ThroughWords q(ClearSlab q Span)_ _(or_introl(conj eq_refl eq_refl))ltac:(lia)a Ca).
- intros r I;cbn[builder_rows List.In]in I.
destruct I as[<-|[<-|[<-|[]]]];unfold YP3,YlI;cbn[record_key_size record_stride builder_size builder_stride];intuition(vm_compute;congruence).
- exact LoLow. }
intros d Nd qqh qqHp.
destruct SlabB as(qqbound&qqNdir&_&qqEmpty&_).
change(FLOOKUP(globals before)(strlit "bal_accounts")=Some(ValWord dir))in qqNdir;rewrite qqNdir in Nd;injection Nd as<-.
destruct qqEmpty as(qqks&qqns&qqord&qqhalf&qqL0&qqN0&_).
destruct qqL0 as(_&_&_&_&_&_&_&_&qqNodes&_).
exists qqns,(n2w 1);split;[exact qqNodes|split;[exact(qqN0 64 _(or_intror(or_introl eq_refl)))|]].
intros qqi qqw qqRange;change(0<w2n qqi<1)in qqRange;lia.
Qed.
End Qeri.
Module Qerj.
Import Classical.
Import Ast HostMemory.
Import QvG QvP Q3p Q38 QY6 QIB Q0x Q2Y Q4k QCB QDX Q37 QJs QkM Q26 QTg Qnu Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y Q3F QkY Q5e QVz Q6d QBb Qxs QBc Q5W Q51 QFu Q5V Q2F Q5s QXz QJ3.
Import Q6r Q6G Q5R Q4z QGI QAi QRa QTV QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH.
Import SourceSemantics.
Import finite_map.
Import QZ7 Q6R Q8B QYL QaBh QaYI Qasc Q53 Qa0Z QZH Qa0x QasV QpE Qaa1 QaYF QaoR.
Import words alignment.
Import QciB Qcj4 Q8k Qcj5 QcjD Qcnt Qcnu.
Import Base.
Import Qb8U QVC Qchz Qcqg QaiF Q9v Qazy Qazz Q5r QgI QtU QQf Qb1F QcYc QcYd QZg Qcoi QNI QLd QO9 Qb1E Qceo Qcep Qq1 QqG Q6T Qcfd Qcfc Qcfb QcfT QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl QcWv Q60 QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QcYI QcYv Q7R QcZT QYX QcYH Qwz QbES QbBM QbBJ QbBL Q8R QbR5 QQi QZE Q8x QbBr QbBs QbBu QbBz QVF QbR0 QbR1 QbR2 QbR3 QbR4 QPT QAa Q4J Q17 Q0u QHK QyN Q8y QdH QoT Qpy QMs QKr QCO Qsx Qhj Qem QSF Qf0 QmZ MessageFields QG2 QHj QR7 QV0 QBh QXc Qar1 QIY Q4G QAw Qww QP5 QEx QwK Q8G QA1 QbOs Qbgz Qbse Qbst QE1 QbRq Q5Q QUa QXY Qwa QOD QzZ QfF QUk Qr7 QcZW Qbsv Qbsg Qbh0 Q9a QbjE QbS4 QPW Q9o QoL Qbsu Qbsh QcX0 Qbh1 QcQv Q9b Q7X QhV QpI QyS Qb5y Q9X Q9y Qb5z Qb60 Qgk Qjc Q2V.
Import QRp QUo Qlc RunInvCont QLM QhA QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QvW QFD QEC QMa QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QnI QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtV QtT QOF QNV QOp QOL QxR QeQ QBR QFE QKJ QLB QEr RmdEffect ShaEffect QPe QJ7 QOR QDq QJf Qke Qkm Qwr QD2 QME QC5 QwW Qmz FirstDirectRows QnC Qhl QEH QTA QjJ QRY QSu QcK Qdx Qby QbM Qum QF4 SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2 QJ0 LinDom LinRel QFt QP2 SiteTracker QbRO QRk QhD Q7l QbRy QPP QQh Qow Quj QbX QCu QtL Qkz QVW QF7 Qadj QeG Qqb QaMp QAJ QCJ QzL QbLt QcZX Qup Qap Qvj Qgp Q2X QAv Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qiq Qkh QfW Qfp Ql5 QfY QoP Qjv BBPc BBJump BBSwap Qee Qj5 Qgr Qsm Qgs QoX QmN QS7 QcoA QcoB QrQ QcoD QcoE FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4 QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol BBCopy QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG QLe Q4Z Q7Y.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3z QSB QJc QqO QuY QcII QXX QcIL QcIP Q6K Qc3y QkV Qh5 Q5d QUh QTY Q5m Qcpk Qcpl QYj QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW Qhy QaX Qdf QhI QgP Qb8 QgT Qgg QfS Qbe QCf QiF Qnj Qha QgV Qkb QiP QKL QXL QX6 QYm QM4 QYB QYO QbY QaI QaQ Qcb QED QiN Qt5 QNq QWZ QYJ QUL QPq QWm Q0D Q0M Qyj Qqh QQb Qchn QJK QaH QKn Qcpr QXq QPz QcqK Qsj Q7r QcvS Qctd QcI4 QcJ QC6 Q5P QcvM Q1J.
Import panProps.
Import QBZ QWk QmO QEc QWc QmH QlO QVm QUK QV2 QcC QJ9 QVt QcF QWD Q7m QTJ Q2B Q2O QdO QciA Qcj6 Qcng Qac Qcnr Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N QlT Q4x Qti Qq5 Q9B Q0C Qa9 QcD Qev Qas QeN QT QU QH9 Qai QJ Qab QpH QqH QBj QGa QQj QBs QN Qat QG Qaz QAW QfA QbU Q69 Qag Qah QQ QZ QaT QDm QeF QM1 QtP QPv QUQ QKs QTs Qcnv.
Import Qcnw QY9 Qco0 Qcnc Qc6C Qcnd Qcnf Qaw Qd0o Qd0p Qd0s QUM Q4c QTO QcvZ Qhv Qcqh Qq2 QkP QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutExtTarget.
Import QI9.OpusSystemCutEntry.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T QaT QciE QaP Q5S QgQ Qbp QciI Qcfd Qcfc QcfT Qac QBs QZ QeN Qti Q2N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import QcC QQf QciK QcD Qev Qas QT QU Qcb Qaw Qa3 Qah QaI QQ QbF QaH Qai QJ Qab QeF Qcid Qcim QM1 QC6 QGa QDm QcJ Qi4 QcG QfF QN Qat QG Qa2 Qaz Qt5 QfA QcI4 QbU QkP Qcnv QY9 Q7r Q4c QcjD QTJ Q3k QpH QcjL QcjR QcjS Qc9j QcjW QcjM QcjP QcjJ QtP QlT QBj Qcjd Qcjc QR3 Qyp QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta Qctb QaX Qb8 Qcja Qctc Qctd QcvT QcvS Qco3 Qcpr QKn Qd0s QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import Qd1b.OpusSystemCutAreaPublication.
Import Qd1c.OpusSystemCutLaterReady.
Import Qd1d.OpusSystemCutHistoryDriverTables.
Import Qd1d.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Import QfS Qb8X.
Import Qd1d.OpusSystemCutFirstScan.
Import Qd1d.OpusSystemCutFirstSeed.
Import Qd1d.OpusSystemCutFirstMark.
Import QI9.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdJ8 QdJ9 QdJA.
  Import Qerh Qeri Qere Qerd Qer8 Qer1.
Lemma Ymoi input ctxt s0 k lower inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->lower+1+1<=clock inc ->YjaS start inc ->YCG inc.
Proof.
intros D start U P Seeds Time(b&sys&Rb&Entry&Hist&Rs&Seen).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(path_mapped _ _ _ _ M Rb)as Mb.
pose proof(Yas _ _ _ _ Seen)as Down.
assert(Tsys:lower+1<=clock sys)by lia.
assert(Fr:Yj sys=Yj b)by(destruct Entry as(vs&bd&ls&rt&_&_& ->);reflexivity).
assert(Late:Ykk body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
destruct(Yhnq input ctxt s0 k b sys(lower+1)D Rb Hist Tsys U P)as(bo&arr&pl&rows&n&bs&cell&_&PlB&_&CellFit&CatB).
pose proof(proj1(proj1 CatB))as Bs.
pose proof(Qcb.Yx6 b sys bo arr pl rows n bs cell Mb Fr CatB)as Cat.
assert(Cache:YdM start sys bs arr).
{ change(YdM start(Yj sys)bs arr);rewrite Fr.
exact(YiqZ input ctxt s0 k b sys(lower+1)bs arr D U P Rb Hist Tsys Bs). }
assert(KeyLo:w2n bs+80<=w2n(YE bs)).
{ destruct(YedW input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b2&f2&bo2&B2&R2&_& (bs2&_&_&_&_&_&Bs2&_&_&Lo&_) &_).
pose proof(YeT start b b2(proj1 M)Rb B2)as<-.
pose proof(Yaf _ _(proj1 Qdf.block_pointer_after_init)YaM b _ f2(proj1 Mb)ltac:(vm_compute;reflexivity)R2)as(_&Kb).
rewrite Kb,Bs in Bs2;injection Bs2 as<-;exact Lo. }
assert(Ready:system_entry_ready start sys).
{ exists bo,arr,pl,rows,n,bs,cell;split;[exact Cat|split;[exact Cache|split;[exact KeyLo|split;[exact CellFit|]]]].
intros b2 pl0 B2 Pl0;pose proof(YeT start b b2(proj1 M)Rb B2)as<-.
unfold Ya in PlB,Pl0;rewrite PlB in Pl0;injection Pl0 as E0;exact(eq_sym E0). }
destruct(Yj6p input ctxt s0 k b sys(lower+1)D U P Rb Hist Fr Tsys Ready)as(_&Seed&Linked).
assert(BsSys:FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals(Yj sys))(strlit "bs")=Some(ValWord bs));rewrite Fr;exact Bs. }
assert(Miss:Yzl sys).
{ apply(Yhqb input ctxt s0 k sys(lower+1)D Rs U P Tsys).
intros b1 f1 target B1 _ F1 _ _;pose proof(YeT start b b1(proj1 M)Rb B1)as<-.
exact(f_equal(fun u=>memory u target)(eq_trans Fr(eq_sym F1))). }
assert(LowCache:forall w q,Yay sys w q ->forall c l,YV q c l ->w2n c+l<=w2n bs).
{ destruct(placed_cache_at_beacon input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b0&hp&ws&bs0&bo0&item&At0&_&H&Hi&Bs0&Early&Work&CacheB&_).
pose proof(YeT start b b0(proj1 M)Rb At0)as<-.
rewrite Bs in Bs0;injection Bs0 as<-.
intros w q Live c l Seg;change(Yay(Yj sys)w q)in Live;rewrite Fr in Live.
destruct Live as(h&P1&_&_&_&W& (_&Ptr) &_&_&R).
change(YaB b h q)in R.
destruct CacheB as(W0& (_&Ptr0) &_&_&R0).
change(FLOOKUP(globals b)(strlit "ws")=Some(ValWord w))in W;rewrite W0 in W;injection W as<-.
assert(Eq:q=item).
{ refine(Yba b h hp q item(YaQ _ _ _ R)(YaQ _ _ _ R0)_).
change(Yl b ws 32=Word(Yo q))in Ptr;rewrite Ptr0 in Ptr;now injection Ptr. }
subst q;exact(Early c l Seg). }
assert(Block:YsL sys bs).
{ destruct(Ycxw input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b1&f1&hdr&bo1&arr1&pl1&rows1&n1&bs1&B1&_&F1&_&_& (_&Bs1&_) &_&_&Init&_).
pose proof(YeT start b b1(proj1 M)Rb B1)as<-.
rewrite Bs in Bs1;injection Bs1 as<-.
change(YsL(Yj sys)bs);rewrite Fr,<-F1;exact Init. }
destruct(Yezn input ctxt s0 k sys(lower+1)D Rs Tsys U P)as(b1&f1&bs1&pl1&rows1&n1&bo1&arr1&lo&buf&hp&B1&_&F1&_&_&_&_&_&_&Slab&Buf&_&LoLow&_).
pose proof(YeT start b b1(proj1 M)Rb B1)as<-.
assert(SlabSys:forall key,FLOOKUP(globals sys)Ybm=Some(ValWord key) ->initialized_builder_tables sys lo key builder_rows).
{ intros key K;change(FLOOKUP(globals(Yj sys))(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Fr,<-F1 in K;change(FLOOKUP(globals f1)(strlit "bal_key_buf")=Some(ValWord key))in K.
rewrite Buf in K;injection K as<-.
change(initialized_builder_tables(Yj sys)lo buf builder_rows);rewrite Fr,<-F1;exact Slab. }
destruct(Ymoh input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ lo D Rb PlB Hist U P ltac:(lia)Late Cat Cache KeyLo CellFit Miss Seeds(Linked bs BsSys)Seed LowCache Block LoLow SlabSys)as(inc2&Seen2&Scan).
pose proof(YCf sys inc inc2(proj1 Ms)Seen Seen2)as<-.
exists(n2w 0);split;[|exact(conj(N.le_0_l _)Scan)].
rewrite(proj2(Yaf _ _(proj1 checked_index)_ _ _ _(proj1 Ms)(proj2 sys_keeps_index)Seen)).
assert(G:globals sys=globals b)by exact(f_equal(@globals 64 HostMemory.HostMemory)Fr);rewrite G.
exact(proj1(YmoZ start b(lower+1)M(Qaw.Yaa _ _ _ D)U P ltac:(pose proof(Yas _ _ _ _ Hist);lia)Rb)).
Qed.
Theorem Ymoj input ctxt s0 k lower inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->Yfe start(lower+1+1) ->reached QG.entry_call start Yec inc ->lower+1+1<=clock inc ->Ymof start(lower+1+1) ->YCG inc.
Proof.
intros D start U P Seeds Txs At Time Prior.
destruct(YjaV input ctxt s0 k(lower+1)inc D U P At ltac:(lia))as[First|Later].
- exact(Ymoi input ctxt s0 k lower inc D U P Seeds Time First).
- exact(Ymog input ctxt s0 k lower inc D U P Seeds Txs Time Later Prior).
Qed.
End Qerj.
Module Qerk.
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
Import QT QJ QbY Qdc Qak QG.
Import alignment.
Import QPM QaP Qag QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM Qak QG QT QJ Qaf Qow QOD QaQ Qcy Qha Qef QhA Qkb QzZ QaH Qab Qaw Qap QfF.
Import finite_map alist.
Import QT Qag Qqh Qaf QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK Qaf QaM QbF QJ QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qti QmH QRP QGg QFF Qag QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QJ Qaw Qcy Qb6 Qak Qem QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0 Qag.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR.
Import Qab Qak Qaf QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl QcR QdQA QdTl QXS QepN QdTm Qept Qepv Qepw.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import words.
Import finite_map.
Import Qeqz QerC QerD QerG.
Import QerI QerH QerO QerP Qer8 QerR Qer9.
Import QerT QerU.
Import QerV Qerc QcJ.
Import Qere Qerf Qag Qer1 Qd5.
Theorem Ymok:covered_starts(fun _ _ s0 k=>Ymny(set_clock(k+1+2)s0) ->forall p sys z,p=Yae \/p=sys_body ->reached QG.entry_call(set_clock k s0)p sys ->reached p sys Ybf z ->list_sites z).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ymod(Yab _ _ Ye5(Yi9(1+2)_ Ycn)))).
intros input ctxt s0 k(Writers&D&Facts)Prior.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Base.
replace(k+1+2)with(k+(1+2))in Prior by lia.
pose proof(Yfa _ M Base(Yfb _(proj1 M)Sites))as(U&P).
refine(Writers _ _).
- replace(k+1+2)with(k+(1+2))by lia.
refine(Ymob _ M Base U P _).
intros b h args sys inc At Origin Entry Root Route Old.
destruct(Prior sys inc Root Route)as(idx&Name&_&L).
destruct Origin as(_&_&ret&Call&_&Frame).
destruct Entry as(vs&p&ls&rt&_&_&E).
destruct sys_keeps_index as(BC&SC).
rewrite(proj2(Yaf _ _(proj1 checked_index)_ _ _ _(YN _ _(proj1 M)_ _ Root)SC Route))in Name.
rewrite E in Name;change(FLOOKUP(globals h)(strlit "bal_index")=Some(ValWord idx))in Name.
assert(G:globals h=globals ret)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
rewrite G,(Yao _ _(proj1 checked_index)(YjF,b)(YN _ _(proj1 M)_ _ At)BC _ _ Call)in Name.
change(FLOOKUP(globals b)(strlit "bal_index")=Some(ValWord idx))in Name.
rewrite(proj1(Qerd.YmoZ _ _ 0 M Base U P(N.le_0_l _)At))in Name.
injection Name as<-;exact L.
- intros sys inc Root Route.
replace(k+(1+2))with(k+2+1)in Prior by lia.
destruct(Prior _ _(Yg3 1 _ _ _ _ Root)(Yg3 1 _ _ _ _ Route))as(idx&Name&Small&L).
exists idx;exact(conj Name(conj Small(Ymnu(Ycw 1 inc)inc _ eq_refl L))).
Qed.
End Qerk.
Module Qerl.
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
Import QT QJ QbY Qdc Qak QY QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM Qak QG QT QJ Qow QOD QaQ Qcy Qha Qef QhA Qkb QY QzZ QaH Qab Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qti QmH QY QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QbL QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QJ QY Qaw Qcy Qb6 Qak Qem QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QY QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Qak QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QepN QdTm Qept Qepv Qepw.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import words.
Import finite_map.
Import Qeqz QerC QerD QerG.
Import QerI QerH QerO QerP Qer8 QerR Qer9.
Import QerT QerU.
Import QerV Qerc QcJ.
Import Qere Qerf.
Import Qerh Qerj Qerk.
Theorem Ymol:covered_starts(fun _ _ s0 k=>Ymof(set_clock(k+2)s0)2 ->Ymny(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late sys inc Root Visit.
set(start:=set_clock(k+2)s0).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa start M Base(Yfb start(proj1 M)Sites))as(U0&P0).
destruct(Ycd QG.entry_call start 0 U0 P0)as(U1&P1).
assert(Seeds:YbI start(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
destruct(Ymoj input ctxt s0(k+2)0(Ycw 2 inc)D U1 P1 Seeds Txs(Yg3 2 _ _ _ _(reached_trans _ _ _ _ _ _ Root Visit))(N.le_add_l _ _)Late)as(idx&Name&Small&L).
exists idx;exact(conj Name(conj Small(Ymnu(Ycw 2 inc)inc _ eq_refl L))).
Qed.
Theorem Ymom:covered_starts(fun _ _ s0 k=>Ymof(set_clock(k+1+2+2)s0)2 ->forall p sys z,p=Yae \/p=sys_body ->reached QG.entry_call(set_clock k s0)p sys ->reached p sys Ybf z ->list_sites z).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ymok(Yi9 3 _ Ymol))).
intros input ctxt s0 k(Writers&Prior)Late.
replace(k+1+2)with(k+3)in Writers,Late by lia;exact(Writers(Prior Late)).
Qed.
End Qerl.
Module Qerm.
  Import mlstring.
Import string.
Import lemmas.
Import panLang.
Import extra.
Import alignment words.
Import QaiF.
Import option.
Import Q9v Qazy Qazz Q5r QgI.
Import ffi.
Import QtU QKL QQf.
Import finite_map alist.
Import panSem panProps.
Import QYN Qb1F.
Import Base.
Import QcYc QcYd.
Import pan_commonProps.
Import Qcoi QNI Qceo Qcep Qq1 QqG Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj Q8h Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl QcWv Q60 QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QcYI QcYv Q7R QcZT QqH QYX QcYH Qwz QbES QbBM QbBJ QbBL Q8R QbR5 QQi QZE Q8x QbBr QbBs QbBu QbBz QVF QbR0 QbR1 QbR2 QbR3 QbR4 QPT Q4J Q17 Q0u QHK QyN Q8y QdH QoT Qpy QMs QKr QCO Qsx Qhj Qem QSF Qf0 QmZ MessageFields QG2 QHj QR7 QV0 QBh QXc Qar1 QIY Q4G QAw Qww QP5 QEx QwK Q8G QA1 QbOs Qbgz Qbse Qbst QE1 QbRq Q5Q QUa QXY Qwa QOD QzZ QfF QUk Qr7 QcZW Qbsv Qbsg Qbh0 Q9a QbjE QbS4 QPW Q9o Qbsu Qbsh QcX0 Qbh1 QcQv Q9b Q7X QhV QpI Qb5y Q9X Q9y Qb5z Qb60 Qgk Qjc Q2V.
Import QRp QUo Qlc RunInvCont QLM QhA QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QBR QFE QKJ QLB QEr RmdEffect ShaEffect QPe QJ7 QOR QDq QJf Qke Qkm Qwr QD2 QME QC5 QwW Qmz FirstDirectRows QnC Qhl QEH QTA QjJ QRY QSu QcK Qdx Qby QbM Qum QF4 SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2 QJ0 LinDom LinRel QFt QP2 SiteTracker QbRO QRk QhD Q7l QbRy QPP QQh Qow Quj QbX QCu QtL Qkz QVW QF7 Qadj QeG Qqb QaMp QAJ QCJ QzL QbLt QcZX Qup Qap Qvj Qgp Q2X QAv Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qkh QfW Qfp Ql5 QoP Qjv BBPc BBJump BBSwap Qee Qj5.
Import GasLimit.
Import Submission.
Import Relations ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import asm.
Import Classical_Prop.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr Qsm Qgs QoX QmN QS7 QcoA QcoB QrQ QcoD QcoE FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4 QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol BBCopy QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG Q4Z Q7Y Qc3z QSB QJc QqO QuY QcII QXX QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh Qcpk QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW QaX QhI Qb8 QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP QXL QX6 QYm QM4 QYB QYO QbY Qac QdO Qab QdK Qe8 Qd5 QaQ QT QQ QJ QN QED Qat QiN Qas QG QY QaT QDm Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH QfA QKn Qcpr QXq QPz QcqK Qsj Q9C Qq2 Q7r Q5P QcvZ QTO QcJ QZg QcyS QMn QSa QNp QkP Qcpl QTT Qhv QbU.
Import panSem.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Example merge_site_checks:forallb(YdDF YGU(strlit "process_unchecked_system_transaction"))(functions guestAst)=true/\ YdDE YGU QG.entry_call=true/\YGU Yec=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example system_body_lookup:exists ps sh,FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some(ps,(body,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Theorem merge_site_owner {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start Yec s ->exists sys,reached QG.entry_call start body sys/\reached body sys Yec s.
Proof.
intros C R;destruct merge_site_checks as(All&Root&Mark);destruct system_body_lookup as(ps&sh&Look).
exact(YdDJ _ _ _ _ _ All Look _ _ _ _ C Root R Mark).
Qed.
Local Opaque guestAst Yi.
Import Qerh.
Definition Ymon(start:state 64 HostMemory.HostMemory)lower:=forall b h args sys,reached QG.entry_call start YaM b ->QUh.history_cache_origin b h args ->Yvc args h sys ->reached QG.entry_call start body sys ->lower<=clock sys ->YCG sys.
Definition Ymoo(start:state 64 HostMemory.HostMemory)lower:=forall b h args en sys,reached QG.entry_call start YaM b ->reached QG.entry_call start Yja h ->QUh.history_cache_origin b h args ->Yvc args h en ->reached QG.entry_call start body en ->reached QG.entry_call start body sys ->lower<=clock sys ->Y09 args h Yhd en sys ->YCG sys.
Theorem Ymop start lower:mapped start ->Ymon start lower ->Ymoo start lower ->Ymof start lower.
Proof.
intros M Early Late b first sys B First(rv&mid&t&Run&Eq&Cl&Tail&Path)Rs Time Target.
pose proof(path_mapped _ _ _ _ M B)as Mb.
pose proof(path_mapped _ _ _ _ Mb Tail)as Mt.
destruct(Ycu8 t sys Mt Path)as(h&ToH&Hs&_).
assert(BH:reached YaM b Yja h).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);exact(reached_trans _ _ _ _ _ _ Tail ToH). }
pose proof(reached_trans _ _ _ _ _ _ B BH)as Rh.
pose proof(path_mapped _ _ _ _ M Rh)as Mh.
destruct history_call_is_system as(args&Args).
assert(Hs':reached(Seq(panLang.Call(Some(None,None))(strlit "process_unchecked_system_transaction")args)Yhd)h(Yh guestFn_process_unchecked_system_transaction)sys)by(rewrite<-Args;exact Hs).
destruct(Yfza args Yhd h sys Mh Hs')as(en&Ren&Fen&Entry&Cases).
destruct Cases as[->|Later].
2:{ assert(Rc:reached QG.entry_call start Ygk h).
{ refine(reached_trans _ _ _ _ _ _ Rh _);change(reached(Seq Ygk Yhd)h Ygk h).
eapply reached_child;[apply reached_root|apply seq_left_run]. }
destruct(YSJ start h M Rc)as(b1&ret&B1&Beacon&_&FrameH&Th&_).
pose proof(YeT start b b1(proj1 M)B B1)as<-.
assert(Origin:QUh.history_cache_origin b h args).
{ split;[exact BH|split;[exact Args|exists ret;exact(conj Beacon(conj Th FrameH))]]. }
assert(RenRoot:reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)en).
{ refine(reached_trans _ _ _ _ _ _ Rh _);change Yja with(Seq Ygk Yhd);rewrite Args;exact Ren. }
exact(Late b h args en sys B Rh Origin Entry RenRoot Rs Time Later). }
assert(Rc:reached QG.entry_call start Ygk h).
{ refine(reached_trans _ _ _ _ _ _ Rh _);change(reached(Seq Ygk Yhd)h Ygk h).
eapply reached_child;[apply reached_root|apply seq_left_run]. }
destruct(YSJ start h M Rc)as(b1&ret&B1&Beacon&_&FrameH&Th&_).
pose proof(YeT start b b1(proj1 M)B B1)as<-.
assert(Origin:QUh.history_cache_origin b h args).
{ split;[exact BH|split;[exact Args|exists ret;exact(conj Beacon(conj Th FrameH))]]. }
exact(Early b h args sys B Origin Entry Rs Time).
Qed.
End Qerm.
Module Qern.
Import Classical.
Import Ast HostMemory.
Import QvG QvP Q3p Q38 QY6 QIB Q0x Q2Y Q4k QCB QDX Q37 QJs QkM Q26 QTg Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QkY Q5e QVz Q6d QBb Qxs QBc Q5W Q51 QFu Q5V Q2F Q5s QXz QJ3.
Import Q6r Q6G Q5R Q4z QGI QAi QRa QTV QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH.
Import SourceSemantics.
Import finite_map.
Import QZ7 Q6R Q8B QYL QaBh QaYI Qasc Q53 Qa0Z QZH Qa0x QasV QpE Qaa1 QaYF QaoR.
Import words alignment.
Import QciB Qcj4 Q8k Qcj5 QcjD Qcnt Qcnu.
Import Base.
Import Qb8U QVC Qchz Qcqg QaiF Q9v Qazy Qazz Q5r QgI QtU QQf Qb1F QcYc QcYd QZg Qcoi QNI Qceo Qcep Qq1 QqG Q6T Qcfd Qcfc Qcfb QcfT QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl QcWv Q60 QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QcYI QcYv Q7R QcZT QYX QcYH Qwz QbES QbBM QbBJ QbBL Q8R QbR5 QQi QZE Q8x QbBr QbBs QbBu QbBz QVF QbR0 QbR1 QbR2 QbR3 QbR4 QPT QAa Q4J Q17 Q0u QHK QyN Q8y QdH QoT Qpy QMs QKr QCO Qsx Qhj Qem QSF Qf0 QmZ MessageFields QG2 QHj QR7 QV0 QBh QXc Qar1 QIY Q4G QAw Qww QP5 QEx QwK Q8G QA1 QbOs Qbgz Qbse Qbst QE1 QbRq Q5Q QUa QXY Qwa QOD QzZ QfF QUk Qr7 QcZW Qbsv Qbsg Qbh0 Q9a QbjE QbS4 QPW Q9o Qbsu Qbsh QcX0 Qbh1 QcQv QcQM Q5F QcQk Q9b Q7X QcQN QhV QpI QyS Qb5y Q9X Q9y Qb5z Qb60 Qgk Qjc Q2V.
Import QRp QUo Qlc RunInvCont QLM QhA QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QBR QFE QKJ QLB QEr RmdEffect ShaEffect QPe QJ7 QOR QDq QJf Qke Qkm Qwr QD2 QME QC5 QwW Qmz FirstDirectRows QnC Qhl QEH QTA QjJ QRY QSu QcK Qdx Qby QbM Qum QF4 SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2 Qf9 QJ0 LinDom LinRel QFt QP2 SiteTracker QbRO QRk QhD Q7l QbRy QPP QQh Qow Quj QbX QCu QtL Qkz QVW QF7 Qadj QeG Qqb QaMp QAJ QCJ QzL QbLt QcZX Qup Qap Qvj Qgp Q2X QAv Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qkh QfW Qfp Ql5 QoP Qjv BBPc BBJump BBSwap Qee Qj5 Qgr Qsm Qgs QoX QmN QS7 QcoA QcoB QrQ QcoD QcoE QcXW FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4 QpX Qo7 Qn4 Qoz QcQK Qpn QcRB QgQ Qbu Qa2 QAZ Qrs Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol BBCopy QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG Q4Z Q7Y.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3z QSB QJc QqO QuY QcII QXX QcIL QcIP Q6K Qc3y QkV Qh5 Q5d QUh Qcpk Qcpl QYj QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW QaX QhI Qb8 QfS Qbe QCf QiF Qnj Qha QgV Qkb QiP QKL QXL QX6 QYm QM4 QYB QYO QbY QaI Qd5 QaQ QED QiN Qt5 QNq QWZ QYJ QUL QPq QWm Q0D Q0M Qyj Qqh QQb Qchn QJK QaH QKn Qcpr QXq QPz QcqK Qsj Q7r QcvS Qctd QcJ QC6 Q5P QcvM Q1J.
Import panProps.
Import QBZ QWk QmO QEc QWc QmH QlO QVm QUK QV2 QJ9 QVt QWD Q7m QTJ Q2B Q2O QdO QciA Qcj6 Qcng Qac Qcnr Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N QlT Q4x Qti Qq5 Q9B Q0C Qa9 Qas QeN QT QH9 Qai QJ Qab QpH QqH QBj QGa QQj QBs QN Qat QG QAW QfA QbU Q69 Qag QY Qah QQ QaT QDm QM1 QtP QPv QUQ QKs QTs Qcnv.
Import Qcnw QY9 Qco0 Qcnc Qc6C Qcnd Qcnf Qaw Qd0o Qd0p Qd0s QUM QTO QcvZ Qhv Qcqh Qq2 QSa QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutExtTarget.
Import QI9.OpusSystemCutEntry.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T QaT QciE QaP Q5S QgQ Qbp QciI Qcfd Qcfc QcfT Qac QBs QeN Qti Q2N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import QQf QciK Qas QT Qaw Qa3 Qah QaI QQ QbF QaH Qai QJ Qab Qcid Qcim QM1 QC6 QGa QDm QcJ Qi4 QcG QfF QY QN Qat QG Qa2 Qt5 QSa QfA QbU Qcnv QY9 Q7r QcjD QTJ Q3k QpH QcjL QcjR QcjS Qc9j QcjW QcjM QcjP QcjJ QtP QlT QBj Qcjd Qcjc QR3 Qyp QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta Qctb QaX Qb8 Qcja Qctc Qctd QcvT QcvS Qco3 Qcpr QKn Qd0s QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import Qd1b.OpusSystemCutAreaPublication.
Import Qd1c.OpusSystemCutLaterReady.
Import Qd1d.OpusSystemCutHistoryDriverTables.
Import Qd1d.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Import QfS.
Import Qd1d.OpusSystemCutFirstScan.
Import Qd1d.OpusSystemCutFirstSeed.
Import Qd1d.OpusSystemCutFirstMark.
Import QI9.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdJ8 QdJ9 QdJA.
  Import Qerh Qeri Qere Qerd Qer1.
Import Qerj QerY Qer8 QbF.
Lemma Ymoq input ctxt s0 k lower b sys rv fin:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->Yfe start(lower+1+1) ->reached QG.entry_call start YaM b ->Yvc Yk2 b sys ->reached YaM b body sys ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower+1+1<=clock fin ->forall before mid last v0,reached body sys Yec before ->reached YaY before Ybf mid ->evaluate(Ybf,mid)=(Some(panSem.Return v0),last) ->Yu1 last 0.
Proof.
intros D start U P Seeds Txs Rb Entry Hist Root Run Cut before mid last v0 At Path Tail.
set(high:=lower+1).
assert(T:high+1<=clock last).
{ refine(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ _ Run Tail)).
eapply reached_trans;[|exact Path].
rewrite system_incorporate_shape in At;eapply reached_child;[exact At|apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Tail)as Ev.
assert(Reach:reached body sys Ybf mid).
{ eapply reached_trans;[|exact Path];rewrite system_incorporate_shape in At;eapply reached_child;[exact At|apply seq_left_run]. }
pose proof(Yas _ _ _ _ Reach)as Tsys.
pose proof(Yas _ _ _ _ Hist)as Tb.
assert(Ti:lower+1+1<=clock before).
{ pose proof(Yas _ _ _ _ Path);unfold high in T;lia. }
destruct(Ymoi input ctxt s0 k lower before D U P Seeds Ti(ex_intro _ b(ex_intro _ sys(conj Rb(conj Entry(conj Hist(conj Root At)))))))as(idx&Bal&Bound&Lists).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Fr:Yj sys=Yj b)by(destruct Entry as(vs&bd&ls&rt&_&_& ->);reflexivity).
assert(Zero:FLOOKUP(globals before)(strlit "bal_index")=Some(ValWord(n2w 0))).
{ rewrite(proj2(Yaf _ _(proj1 checked_index)_ _ _ _(proj1 Ms)(proj2 sys_keeps_index)At)).
assert(G:globals sys=globals b)by exact(f_equal(@globals 64 HostMemory.HostMemory)Fr);rewrite G.
exact(proj1(YmoZ start b(lower+1)M(Qaw.Yaa _ _ _ D)U P ltac:(unfold high in T;lia)Rb)).
}
rewrite Zero in Bal;injection Bal as<-.
unfold high in T.
exact(YmoS input ctxt s0 k lower D U P Seeds Txs before mid(n2w 0) (reached_trans _ _ _ _ _ _ Root At)Path ltac:(lia)Zero Bound Lists last v0 Tail ltac:(lia)).
Qed.
End Qern.
Module Qero.
Import QZv QpH.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau Qat QZ Qae QJ Qaf QQ QbY Qab Qh5 Qaz QhN QN QT QaX QvP QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa9 Qkk QuJ Qau Qbm Qaz Qaa QaT Qat QhN QJ Qef.
Import alignment.
Import Q2U QuJ.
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
Import QN QT QQ QaQ Qaa QiF Qef QJ Qaf Qnj QG Qha QgV Qdr Qae Qkb Qab.
Import alignment.
Import QiP QmI Qpi Qpj QZ.
Import QrA Qau QZ4 QZI QaNF Qok Qkb QNJ QpZ Qa0 Qa9 Qat Qbm QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qwm QdB QhN Qaz.
Import Qr3 Qc63 QuJ.
Import QJG Qb9j Qc64 Qtz Qdr.
Import Qc65 Qpl Qae.
Import Qc5p QB8 QvS Qa9 Qc6A Qc4w Qya QuN Qab Qaa QH9.
  Import QaD Qb3 Qas Qc9i Qc9u Qbq7 Q4x QF5 Qeqy QeqH QlC Qcns QqU QtM QIe Qer8.
Theorem Ymor(initial b last en z t:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in w2n msg+176<=w2n packet ->mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)en ->Yj en=Yj last ->evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->Yj t=Yj z -> (exists Z,Yj9 last bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\ Yh2t last bs pl tx msg fence first(Yhbr Z sources) /\ Yhf last hp0 sources Z/\Yhu last tx hp0 outer sources/\ Yc3 last bs tx buf arr msg owns Z/\YX4 last bs tx sources/\ Yll last bs bo buf(Yc9 sources)) ->YnK b bs bo arr tx buf lo last -> (forall a,YD tx 72 a ->memory last a=memory b a) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->88<=w2n(YE bs) ->w2n(YE bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yb7 b tx -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yo r)) -> (forall r q,List.In r sources ->List.In q sources ->Yo r<>Yo q ->Yau(YV r)q) -> (forall r,List.In r sources ->Yaw r=32 ->w2n packet+96<=w2n(Yo r)) ->96<=w2n stop-w2n packet -> (forall bw,Yl last bs 32=panSem.Word bw ->YeB last bw) ->w2n packet+96<=dimword 64 ->w2n buf+64<=w2n tx ->YkY last dir/\YlA last msg/\Yhat last bs ->Yu1 last 0 ->forall sys top,Yn t top ->FLOOKUP(globals sys)(strlit "bal_accounts")=FLOOKUP(globals t)(strlit "bal_accounts") -> (forall h,Yn sys h ->w2n top<=w2n h) ->memaddrs sys=memaddrs t ->be sys=be t -> (forall a,w2n a+8<=w2n top ->a<>(packet+n2w 40)%w ->memory sys a=memory t a) ->Yu1 sys 0.
Proof.
intros owns Room M At E Run Exit(X&Loop& (Lpl&ws0&item&W0&Data&Runtime0) &R&D&W&St&Peer) (Protected&Rows&_)Tx Order Front Low Before Fit K L T Fields Floor Pair Late SizePacket Empty Limit BufEnd((Layout&Zones) &Headers&Storage).
intros Old sys h Htop NameSys Grow DomSys ByteSys Write.
pose proof Loop as((Runtime&hp&parts&records&zones&old&fresh&index&A&Directory&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_& (origin&registry&regions&Group&Accounts&Private) &Named) &IX) &Covered&_).
pose proof(YYZ last en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as En.
pose proof(proj1(proj1 En))as(hp1&os&fs&ws&_&_&_&_&TF&_&_&_&_&Ts&_).
assert(FieldsE:Yb7 en tx).
{ apply(Yic b en tx Fields).
intros spec I;pose proof(YDh spec I).
transitivity(Yl last tx(record_offset spec));[exact(f_equal(fun x=>Yl x tx(record_offset spec))E)|].
unfold Yl;apply Tx;unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia. }
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
assert(EmptyEn:forall bw,Yl en bs 32=panSem.Word bw ->YeB en bw).
{ change(forall bw,Yl(Yj en)bs 32=panSem.Word bw ->YeB(Yj en)bw);now rewrite E. }
assert(Ac:YgV en hp dir registry regions X)by(change(YgV(Yj en)hp dir registry regions X);now rewrite E).
pose proof(proj1 En)as(Reg&_).
pose proof(Yisv X origin en hp registry regions packet dir bs tx msg fence first owns(Yl0 X origin last en hp registry regions packet E Group)Ac Reg(proj2(proj2(proj2(proj2(Yvh last en bs tx buf arr msg owns X E W))))))as Scan.
assert(Away:forall r,List.In r sources ->Yaw r=32 ->Yau(Ynj en hp dir registry regions X)r).
{ intros r I Width c k p len PrivatePart Part.
change(Ynj(Yj en)hp dir registry regions X c k)in PrivatePart;rewrite E in PrivatePart.
destruct(YTw X origin last hp registry regions packet dir Group Accounts c k PrivatePart)as(_&_&_&Apart).
pose proof(Apart p len(proj2(R r I Width)p len Part));unfold YU in*;tauto. }
destruct(Yhaq initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources X(Ynj en hp dir registry regions X)Room M At(proj1 En) (Yvh last en bs tx buf arr msg owns X E W) (YhUe last en bs tx sources E St)(YWN last en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YqR last en bs _ E Rows)FieldsE(YME last en tx hp0 outer sources D(YER last last en tx E(YQ7 last tx))Ts) (YTC last en hp0 sources X E R)Floor Pair EmptyEn Run Scan Away)as(_& (region&Inc&Keep&_) &_&_&_&CatalogResult&Carry&_).
assert(Kept:Ycf(Ynj en hp dir registry regions X)en z).
{ intros loc k a Part Word;exact(Keep loc k a(Inc loc k(or_intror(or_intror Part)))Word). }
assert(Key:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ rewrite NameSys.
change(FLOOKUP(globals(Yj t))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite Exit.
pose proof CatalogResult as(_&_&_&_&_&_&_&_&_& (_&NameAfter&_) &_).
exact NameAfter. }
assert(He:Yn en hp)by(change(Yn(Yj en)hp);rewrite E;exact(proj1 Directory)).
assert(Hz:Yn z h)by(change(Yn(Yj t)h)in Htop;rewrite Exit in Htop;exact Htop).
intros actual Bind heapEnd HEnd.
rewrite Key in Bind;injection Bind as<-.
refine(YmmQ sys h heapEnd dir 0 0(Grow heapEnd HEnd)(N.le_refl _)_).
refine(YmnW X origin last en z sys sys hp h registry regions packet dir 0 Group Accounts E _ eq_refl _ _ _(Old dir(proj1 Accounts)hp(proj1 Directory))).
- intros c k a Part Word;apply(Kept c k a);[change(Ynj(Yj en)hp dir registry regions X c k);rewrite E;exact Part|exact Word].
- destruct Runtime0 as(p&os0&fs0&warm&Ptr&A0&Cap&_).
assert(Ph:Yn last hp)by exact(proj1 Directory).
assert(Pp:Yn last p)by exact Ptr.
assert(hp=p)by(unfold Yn in Pp,Ph;rewrite Ph in Pp;now injection Pp).
subst p;exact(merge_heap_growth en z hp h ret(YN _ _(proj1 M)_ _ At)He Cap Run Hz).
- exact(eq_trans DomSys(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Exit) (eq_trans(proj1(evaluate_invariants _ _ _ _ Run))(f_equal(@memaddrs 64 HostMemory.HostMemory)E)))).
- intros a Bound Ne;exact(eq_trans(Write a Bound Ne)(f_equal(fun x=>memory x a)Exit)).
Qed.
End Qero.
Module Qerp.
Import Base Classical.
Import list.
Import extra.
Import string.
Import mlstring.
Import words alignment.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaQ Qu5 Qcv Qap.
Import Qef.
Local Opaque evaluate Yi.
Local Abbreviation Yid:= (Yh guestFn_merge_tx_into_block).
Local Abbreviation YcTh:= (Yh guestFn_update_builder_from_tx).
Import Qki QED QNZ QeN QGx.
Import Qwv Qer8 QatF Qd0.
Lemma Ymos(s t:state 64 HostMemory.HostMemory)i:code s=Yi ->evaluate(Ybb,s)=(None,t) -> (forall mid last rv,reached Ybb s Ybf mid ->evaluate(Ybf,mid)=(Some(panSem.Return rv),last) ->Yu1 last i) ->Yu1 t i.
Proof.
intros C Run Scan.
destruct(YeAv s t(strlit "update_builder_from_tx")YhQ ltac:(rewrite C;exact builder_decl)Run)as(final&ret&At&Eval&Last&Time).
rewrite builder_entry_shape in At,Eval;unfold YKn in At,Eval.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ At Eval)as(ix&u&_&A1&R1& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A1 R1)as(aw&v&_&A2&R2& ->).
rewrite account_scan_shape in A2,R2;unfold Y08 in A2,R2.
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A2 R2)as(cap&z&_&A3&R3& ->).
destruct(returning_input_decl _ _ _ _ _ _ _ _ _ A3 R3)as(iter&last&_&A4&R4& ->).
lazymatch type of R4 with evaluate(_,?st)=_=>set(b:=st)in*end.
rewrite evaluate_eqn in R4;cbn[evaluate_body]in R4;rewrite fix_clock_evaluate in R4.
destruct(evaluate(While outer_guard YbX,b))as[[r|]mid]eqn:Loop in R4.
{ pose proof(YfU(While outer_guard YbX)eq_refl _ _ _ Loop)as Bad;injection R4 as -> <-;exact(False_rect _ Bad). }
assert(Tail:reached Ybb s Ybf mid)by(eapply reached_child;[exact A4|apply seq_right_run;exact Loop]).
exact(Ymnu last t i Last(Scan mid last ret Tail R4)).
Qed.
End Qerp.
Module Qerq.
Import Q2B Qti QpH QcD Qbq7 Qb7s Qboq Qev QU QF5 QnJ Qawn QvS QVC Qb7v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QQ QG QY Qab QT Qaf QJ Qr5 Qb9 Qaz Qef Qba Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4W Qb7k QaD QZ Qas Qb3 QU QbU QeN Qcv QfA Qaf SiteTracker QJ.
Import alignment.
Import Qc4X QzC Qht Qb6r Qboj QTG QauY Qev Qc1 Qan Qai QaU.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4Y Qc4Z.
Import panLang.
Import Qc4a Qf0 QzC QaT.
Local Abbreviation scan_loop:=(While outer_guard YbX).
Import QBZ QKV Qat Qae.
Import Qc4s Qc4t Qyq QCP QvS Qb6r QaR.
  Import Qboq QB8 QuN Qt5 Qah Qev Qai Qya.
Import list.
Import pan_commonProps.
Import Qaz Qan Qe2 Qat QfS Qae QBX QaD QaT Qa9 QU QY QQ QT Qaf QJ QZ QaQ QaR QiN QdO Qas.
Import Base.
Import words alignment.
Import QT QU QiN QQ Qab QJ Qae Qa9 Qayi.
Import Qb3 QaD ProtectedGlobal.
Import QaQ QG Qb6r Qht QeN Qas QvS QbpG QaU Qb7s Qyq QbpC QaR.
Import QH9 QuJ Qaz Qya QzC QuN Qtz Qr3.
Import Qc5o QB8 Qat QZ.
  Import Qc5p Qc5s Qc40 Qc61 QVt Qwv Qlx QnJ QMz Qb7v QBX QdB Qyg Qc99 QMu QbqN QbqM Qc6C Qc9v QcA2 QcA0 QbR Q2N.
Definition mark_cache_ready(start sys t:state 64 HostMemory.HostMemory)bs arr packet:= (forall ws,FLOOKUP(globals t)(strlit "ws")=Some(ValWord ws) ->Ya1 start ws) ->YhcD start t bs arr packet/\exists dir,YkY t dir/\YGk t bs/\YhbO t bs arr packet/\ forall buf,FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->YhbI t bs arr packet buf/\forall w q,Yay t w q ->YhB bs buf q.
Import Qero Qerp Qer8.
Theorem Ymot input ctxt s0 k out(sys en t tailfin:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address(wanted:word 64->Prop):let seed:=YSQ en dir buf packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out YaY en ->w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yaj bs tx ->w2n(YE bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Yf6 pl bo a) ->sourceBase<=w2n msg ->Tables en ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA en msg -> (forall a,wanted a ->Yew owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->Yjp en bs tx buf arr ->Ye3 en bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaY en ->FLOOKUP(globals sys)Ybm=Some(ValWord buf) ->w2n bs+80<=w2n(YE bs) ->w2n bo+72<=floor ->let P:=fun t=>Yh3Q bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)t(w2n packet+96)in((exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil) \/P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoO,ep)=(None,fin) /\Yj tailfin=Yj fin) ->let bytes:=w2n stop-w2n packet in Y7 tailfin bs tx msg fence first owns ->96<=bytes ->w2n msg+176<=w2n packet ->memaddrs en=memaddrs tailfin ->be en=be tailfin -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory en a=memory tailfin a) -> (forall k,List.In k Ysi ->FLOOKUP(globals en)k=FLOOKUP(globals tailfin)k) ->YFP en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yl en dir 24=Word(n2w 0) ->YbF tailfin msg ->Yb7 tailfin tx ->YvI tailfin bs ->evaluate(YaY,en)=(None,t) ->exists b final hp0 outer sources,reached YaY en Ybb b/\ evaluate(Ybb,b)=(None,final) /\Yj b=Yj en/\ Yhu b tx hp0 outer sources/\ ((exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil) ->sources=nil) /\ (forall r,List.In r sources ->Yaw r=32 ->cache_safe_row tailfin r) /\ ( (wanted(pl+n2w 48)%w/\ Yh2t b bs pl tx msg fence first seed/\ forall(_:exists v,YgF sources v),YhZZ b bs pl msg sources/\ forall mid,reached Ybb b Ybf mid ->let Loop:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\Yjp u bs tx buf arr) /\YbA u msg) /\Ymf b u tx wanted/\YjN mid u tx in(forall s X,reached Ybf mid(Yh guestFn_idx_start_storage)s ->Done s ->YlA s msg ->Loop X s ->Yc3 s bs tx buf arr msg owns X ->YOa mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)Ybm=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->Ynr s tx addr) ->YP5 start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuN s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Loop(Ygb s t X)t ->Yc3 t bs tx buf arr msg owns(Ygb s t X) ->Yhf t hp0 sources(Ygb s t X) ->YOa mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygb s t X)sources)) -> (forall mid last rv,reached YaY en Ybf mid ->evaluate(Ybf,mid)=(Some(panSem.Return rv),last) ->Yu1 last 0) -> (forall a,Yf6 pl bo a ->wanted a) ->YOQ bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)t/\ forall target top,Yn t top ->FLOOKUP(globals target)(strlit "bal_accounts")=FLOOKUP(globals t)(strlit "bal_accounts") -> (forall h,Yn target h ->w2n top<=w2n h) ->memaddrs target=memaddrs t ->be target=be t -> (forall a,w2n a+8<=w2n top ->a<>(packet+n2w 40)%w ->memory target a=memory t a) ->Yu1 target 0).
Proof.
intros seed owns Reg Tables D start Base Root Sys KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg(X&Ext&RegE&Work)KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor Live Ret bytes Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Run.
destruct(YhUi tailfin en bs tx msg fence first owns packet bytes Rt(or_intror(conj eq_refl eq_refl))Len Packet Keep Fields0 Em0)as(Fields&Em).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Sys)as At.
destruct(YXM en t(YN _ _(proj1 M)_ _ At)Run)as(b&final&x&z&rv&Build&BRun&Frame&Merge&Ex&Eval&Exit&Time).
destruct(YhUu tailfin en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address(cache_safe_row tailfin)Ret Rt Len Packet Hi Dom Byte Keep Keys Cat Zero Warm Frame)as(hp0&outer&sources&HeapB&WarmB&FitB&Nil&SafeRows&Floor&Pair&Dir&Rows&Inside&Seed).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Frame|split;[exact Dir|split;[exact Nil|split;[exact(fun r I B=>proj1(SafeRows r I B))|]]]]]].
intros Sites.
pose proof(YaP _ _ _ _ Build)as Ct;rewrite Run,BRun in Ct;cbn[snd]in Ct.
assert(Init:Tables b).
{ exists X;split;[exact Ext|split;[exact(Yf02 en b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Frame RegE)|exact(Yvh en b bs tx buf arr msg owns X Frame Work)]]. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
destruct(Yhbu input ctxt s0 k out sys en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed hp0 outer sources(w2n hp0-w2n fence)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align(YmU en b msg Frame Stable)Words U P(N.le_trans _ _ _ Cut Ct) (YKS en b bs tx buf arr Frame Cb)(YqR en b bs _ Frame Rb)BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor(YhSE en b bs Frame Em)Dir Rows Inside WarmB FitB Seed(Yh2x en b bs pl rows n bo arr tx log buf cell dir floor fence Frame Cat)ltac:(intros q Q;unfold Yn in Q,HeapB;rewrite HeapB in Q;injection Q as<-;lia)Sites BRun)as(Post&Link&Carry&Tx&Obs&ScanLayout).
assert(Empty:YvI final bs).
{ destruct Post as(Z&_&_&_&_&_&St&_);exact(YhUa final bs tx sources St). }
assert(FB:Yb7 b tx).
{ change(Yb7(Yj b)tx);now rewrite Frame. }
unfold lo in L;change(w2n YG)with 2701132496 in L.
intros Scan All.
destruct(YhcH start b final x z t rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo Packet M(reached_trans _ _ _ _ _ _ At Merge)Ex Eval Exit Post Carry Tx ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)BOend ltac:(lia)ltac:(lia)ltac:(lia)FB Floor Pair(fun r I B=>proj2(SafeRows r I B))Len Empty ltac:(unfold bytes in Len;pose proof(w2n_lt stop);lia)Hi ScanLayout)as(Cache&Result&Gap&MergeIndex&End&Rest).
split;[exact(Y7J z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit End)|].
assert(Old:Yu1 final 0).
{ refine(Ymos b final 0(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ At Build))BRun _).
intros mid last rv0 Rm Tail;exact(Scan mid last rv0(reached_trans _ _ _ _ _ _ Build Rm)Tail). }
exact(Ymor start b final x z t rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo Packet M(reached_trans _ _ _ _ _ _ At Merge)Ex Eval Exit Post Carry Tx ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)BOend ltac:(lia)ltac:(lia)ltac:(lia)FB Floor Pair(fun r I B=>proj2(SafeRows r I B))Len Empty ltac:(unfold bytes in Len;pose proof(w2n_lt stop);lia)Hi ScanLayout Old).
Qed.
End Qerq.
Module Qerr.
Import Q3C QnM QzC Qbq7 Qaa Qb7s Qboq Qev QU QF5 QnJ QN Qaf Qbr9 QbrA Qb5X Qaw9 QfF Qb8 QvS Qb7v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaR QQ QG QY Qab QT QJ Qb9 Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import QaD QZ Qas Qb3 QU QbU QeN Qcv QfA Qaa QJ.
Import alignment.
Import QzC Qht Qev Qan Qai QaU.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import panLang.
Import QzC.
Local Abbreviation scan_loop:=(While outer_guard YbX).
Import QKV Qat Qau Qae.
Import Qyq QCP QvS QaR.
  Import QB8 QuN Qt5 Qah Qev Qaw Qai Qya.
Import list.
Import pan_commonProps.
Import Qan Qat Qau Qae QBX QaD QU QY QQ QT QJ QZ QaR Qas.
Import Base.
Import words alignment.
Import QT QU QQ Qab QJ Qau Qae.
Import Qb3 QaD QG Qht QeN Qas QvS QbpG.
Import Qyq QaR QuJ Qya QzC QuN Qtz Qr3 QB8 Qat QZ Qc40 QzU Qlx QnJ Qb7v QBX QdB Qyg Qaa Qc6W Qc6C QKn QaCw QbU Qt5 QaU Qah.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qbq9 Qc99 QMu QbqN QbqM QcA3 QaY Qgo QaU Qah QawB QZ.
Definition linked_beacon_return {F}(en returned:state 64 F)bs:=w2n YG<=w2n bs ->YcB en bs ->YcB returned bs.
Import Qerq Qer8 Qc39 Q7r Qex QES Qag.
Theorem Ymou input ctxt s0 k out beacon(sys en t tailfin last returned after:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower livefloor kbuf address target rv child:let wanted:=scan_words(set_clock k s0)pl bo in let seed:=YSQ en dir buf packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YNV u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Yc3 u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out sys_body sys ->reached QG.entry_call start YaM beacon ->Ya beacon(strlit "pl")pl ->reached YaM beacon sys_body sys ->Yj sys=Yj beacon ->Ya sys(strlit "target")target ->Y8v sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->system_builder_geometry sys bs tx arr buf floor ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->evaluate(sys_body,sys)=(Some(panSem.Return rv),returned) ->lower<=clock returned ->reached sys_body sys Yec en ->Ya en(strlit "out")packet ->evaluate(YaY,en)=(None,t) ->evaluate(Yn5,t)=(Some(panSem.Return rv),last) ->Yj returned=Yj last ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Tables en ->Yjp en bs tx buf arr ->Ye3 en bs arr ->reached sys_body sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) ->let P:=fun t=>Yh3Q bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)t(w2n packet+96)in((exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil) \/P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoO,ep)=(None,fin) /\Yj tailfin=Yj fin) ->let bytes:=w2n stop-w2n packet in 96<=bytes ->w2n msg+176<=w2n packet ->YFP en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yl en dir 24=Word(n2w 0) ->YbF tailfin msg ->Yb7 tailfin tx ->YvI tailfin bs ->exists b final hp0 outer sources,reached YaY en Ybb b/\ evaluate(Ybb,b)=(None,final) /\Yj b=Yj en/\ Yhu b tx hp0 outer sources/\ ((exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil) ->sources=nil) /\ (forall r,List.In r sources ->Yaw r=32 ->cache_safe_row tailfin r) /\ ((wanted(pl+n2w 48)%w/\ Yh2t b bs pl tx msg fence first seed/\ forall(_:exists v,YgF sources v),YhZZ b bs pl msg sources/\ forall mid,reached Ybb b Ybf mid ->let Loop:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\Yjp u bs tx buf arr) /\YbA u msg) /\Ymf b u tx wanted/\YjN mid u tx in(forall s X,reached Ybf mid(Yh guestFn_idx_start_storage)s ->Done s ->YlA s msg ->Loop X s ->Yc3 s bs tx buf arr msg owns X ->YOa mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)Ybm=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->Ynr s tx addr) ->YP5 start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuN s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Loop(Ygb s t X)t ->Yc3 t bs tx buf arr msg owns(Ygb s t X) ->Yhf t hp0 sources(Ygb s t X) ->YOa mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygb s t X)sources)) -> (forall mid endscan val,reached YaY en Ybf mid ->evaluate(Ybf,mid)=(Some(panSem.Return val),endscan) ->Yu1 endscan 0) ->Yu1 returned 0).
Proof.
intros wanted seed owns Reg Tables D start Out Site Beacon Local First Frame Target Pair Cell Geo Journal Run Cut Tail Name Inc Mark Last U P Init Cb Rb After Child Live Ret bytes Len Packet Cat Zero Warm Fields0 Em0.
pose proof(YetH sys bo arr pl rows n bs cell Pair)as Prior.
destruct(YeFG input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv en packet D Out Site U P Cut Run Prior Cell Tail Name)as(Early&_).
destruct(Yh4U input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv D Out Site U P Cut Run Pair Cell)as(a2&f2&c2&b2&p2&A2&T2&B2&O2&D2&E2&K2&G2).
destruct(Yh4X sys after tailfin en a2 f2 b2 child c2 packet p2(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Out Site))After Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(Dom&Byte&Keep&Keys).
  assert(Rt:Y7 tailfin bs tx msg fence first owns).
{ destruct Init as(X&_& ((TablesE&_) &_) &_).
pose proof TablesE as(_&_&_&_&_&_&_&BL0&TL0&MF0&_).
refine(Yh31 en tailfin bs tx msg fence first owns packet bytes TablesE(or_intror(conj eq_refl eq_refl))Len ltac:(lia)ltac:(lia)Packet ltac:(unfold bytes in Len;pose proof(w2n_lt stop);lia)_ _ _(eq_sym Dom) (eq_sym Byte) (fun a Outside=>eq_sym(Keep a Outside))).
all:symmetry;apply Keys;cbn;tauto. }
assert(Stable:YbA en msg/\w2n dir<=w2n buf).
{ destruct Init as(X&_& ((TablesE&Catalog) &Span&_) &_).
split.
- assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(W:YbF en msg).
{ refine(Ysb tailfin en msg ltac:(lia)_ Warm).
intros a Within;apply Keep;intros i I E;subst a.
unfold YD in Within;rewrite Yq in Within by lia;lia. }
exact(YenZ en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns Cat TablesE(proj1 W)(proj2 W)).
- destruct Catalog as(h&parts&records&zones&old&fresh&index&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&_&ix&Nix&_&Ready&_) &_).
pose proof(Span h ix H Nix Ready(Yo ix)88(or_introl(conj eq_refl eq_refl)));lia. }
destruct Stable as(Stable&DirBuf).
assert(Here:reached sys_body sys YaY en).
{ eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Run)as FirstTime.
pose proof(YaP _ _ _ _ Here)as Time;rewrite Run,Inc in Time;cbn[snd]in Time.
destruct(YhVr input ctxt s0 k beacon sys en lower bs pl rows n bo arr tx log buf cell floor fence first packet stop target D Beacon Local First Frame ltac:(lia)U P Target Here Prior Geo)as(nib&Ni&PL&BO&BOend&Fields).
assert(KB:FLOOKUP(globals en)Ybm=Some(ValWord buf)).
{ rewrite(YNy sys en _(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Out Site))Here).
exact(system_builder_key _ _ _ _ _ _ Geo). }
destruct Geo as[BufKey Ord Bound Buf Align Bend Floor].
pose proof(proj1 Ord)as O.
pose proof Prior as((BsG&_) & (idx&hp&key&j&bl&tab&_&_&_&_&_&_&_&Arr&_&BG&_&Sp&_) &_).
rewrite BsG in BG;injection BG as<-.
assert(DirLow:floor<=w2n dir).
{ destruct Cat as(hc&pts&rs&zs&os0&fs0&ix&Hc&Dir&Blocks&Trans&GroupC&StrongC&Apart&N0&Width0&Low0&Ready0&Area&Scratch0&Spec&Floors&_);exact(proj1 Floors). }
assert(Ms:sourceBase<=w2n msg).
{ pose proof Rt as(_&_&_&_&_&_&_&BL&TL&MF&_).
assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia. }
pose proof(proj1(proj2(Fields(pl+n2w 48)%w(or_introl eq_refl))))as Low.
rewrite Yq in Low by(pose proof(w2n_lt bs);lia).
assert(Wide:forall a,wanted a ->(104<=w2n a/\w2n a+8<=floor) /\ Yew owns(N.max(w2n nib+64)(w2n YG))bs arr buf a).
{ intros a[Old|(L&S&Nib)];[exact(Fields a Old)|].
specialize(Nib nib).
rewrite<-(YjX input ctxt s0 k sys YaY en D(reached_trans _ _ _ _ _ _ Out Site)Here)in Nib.
specialize(Nib Ni).
assert(104<=w2n YG)by(vm_compute;discriminate).
unfold Yew;split;[lia|].
split;[lia|split;[lia|split;[left;lia|split;[left;lia|]]]].
exists(n2w 88:word 64),(w2n bs+80-88);split.
- left;left;left;right;right;right;right;right;split;reflexivity.
- unfold YD;change(w2n(n2w 88:word 64))with 88;lia. }
assert(Selected:forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Yf6 pl bo a).
{ intros a W;pose proof(proj1(Wide a W));destruct W as[H0|[H0 _]];[right;exact H0|left;lia]. }
destruct(Ymot input ctxt s0 k out sys en t tailfin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address wanted D(Yaa _ _ _ D)Out(reached_trans _ _ _ _ _ _ Site Here)ltac:(lia)DirBuf Ord ltac:(lia)PL BO BOend(fun a W=>proj1(Wide a W))Selected Ms Init KB Ni ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Bend Align Stable(fun a W=>proj2(Wide a W))U P ltac:(lia)Cb Rb Arr Buf Floor(reached_trans _ _ _ _ _ _ Out Site)Here BufKey O ltac:(lia)Ret Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Inc)as(b&final&hp0&outer&sources&Build&BRun&Fr&Dir&Nil&SafeRows&End).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Fr|split;[exact Dir|split;[exact Nil|split;[exact SafeRows|]]]]]].
intros Sites ScanEnd.
destruct(End Sites ScanEnd(fun _ W=>or_introl W))as((Gr&_) &Carry).
assert(Visit:reached sys_body sys Yn5 t)by(eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya t(strlit "out")packet)by(unfold Ya;rewrite(Yil _ _ _ _ Inc);exact Name).
pose proof(YaP _ _ _ _ Visit)as VisitTime;rewrite Run,Mark in VisitTime;cbn[snd]in VisitTime.
assert(EntryMap:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site Visit))as RM.
pose proof Gr as(hmark&osX&fsX&wsX&Hx&AlX&MaxX&BHx&THx&FenceX&MHx&FirstH&_).
assert(Valid:Yt2 hmark).
{ unfold Yt2;change(w2n hmark<=scratchStart)in MaxX;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj MaxX AlX)]. }
destruct(YhQO start t last lower packet hmark rv EntryMap(Yaa _ _ _ D)U P RM OutM Hx Valid Mark ltac:(lia))as(top&Top&AlTop&Span&DomLast&ByteLast&_&Write).
refine(Ymnu last returned 0 Last(Carry last hmark Hx _ _ DomLast ByteLast Write)).
- exact(Yao _ _(proj1 accounts_key_preserved)(Yn5,t)(YN _ _(proj1 EntryMap)_ _ RM) (proj1(proj2 Yj9K))_ _ Mark).
- intros h Hh;unfold Yn in Hh,Top;rewrite Top in Hh;injection Hh as<-;exact(proj1 Span).
Qed.
End Qerr.
Module Qers.
Import Qb8r Qb8q Qan Q3C QzC Qbq7 Qaa Qb7s Qb7v Qboq QU QF5 QnJ Qee Q8h Qj5 QbD Qb6B QbSH QbRL Qno Qc30 Qb8k QEj QHk Qag Qev Qb5 Q1J Qc98 Qb8m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qb3 Qdw Qas Qd8 Qck Qai QbU QfF QZ QaH QU QaG Qab QN QT QJ QG Qt5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbqw QaH Qck Q80 Q6E.
Import Qc30 QzU FrameIterationWork QaF Qlx Qb63.
Import QN Qb5X QfF Qb8 QvS Qb7v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qab QT QJ.
Open Scope N_scope.
Import QaD QZ Qas Qb3 QU QbU QeN Qcv QJ.
Import alignment.
Import QzC Qht Qai.
Import panLang.
Import QzC Qae.
Import Qyq QCP QvS.
  Import QB8 QuN Qt5 Qai Qya.
Import list.
Import pan_commonProps.
Import Qae QaD QU QT QJ QZ Qas.
Import Base.
Import words alignment.
Import QT QU Qab QJ Qae.
Import Qb3 QaD QG Qht QeN Qas QvS QbpG.
Import Qyq QuJ Qya QzC QuN Qtz Qr3 QB8 QZ Qc40 QzU Qlx QnJ Qb7v QdB Qyg QaCw QbU Qt5.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import QaB Qc6U Qc6Y.
  Import Qc43 Qaf QSa Qd5 Qaid Q5P Qcb Qan QG QY Qac Qah Qb4 QoP QaU Qc6a Qayo Qbr9 QbrA Qwm QaT Qaa Qau Qc6b QHk Qb8Y Qc6P Qc99 QMu QbqN QbqM Qat QcA5 Qlx QQ Qab Qerr Qer8.
Theorem Ymov input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM beacon ->Ya beacon(strlit "pl")pl ->Yvc Yk2 beacon sys ->reached QG.entry_call start sys_body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->YbR beacon bo arr pl rows n bs cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->exists after tailfin child msg before mark last packet tx log buf dir floor fence first target stop address,YNN after tx log address/\fresh_keep_h sys after tx/\ Ya after(strlit "msg")msg/\YbF after msg/\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached sys_body sys YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ reached sys_body sys Yec before/\Ya before(strlit "out")packet/\ evaluate(YaY,before)=(None,mark) /\evaluate(Yn5,mark)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ Ya sys(strlit "target")target/\system_builder_geometry sys bs tx arr buf floor/\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let wanted:=scan_words start pl bo in let FrameOK:=slab_kept dir buf sys before \/Yezo start sys lower dir buf in let Shared:=(FrameOK \/slab_kept dir buf sys tailfin) /\Ye3 tailfin bs arr/\YvI tailfin bs in let Common:=Shared/\YbF tailfin msg in let Inv:=YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor owns in let Goal:=(forall mid endscan val,reached YaY before Ybf mid ->evaluate(Ybf,mid)=(Some(panSem.Return val),endscan) ->Yu1 endscan 0) ->Yu1 fin 0 in(exists launch launched head endrun ret,reached YaA after Ycj launch/\ evaluate(Ycj,launch)=(Some(panSem.Return(ValWord child)),launched) /\ YkC launch child/\YF launch child/\YaV launch bs tx msg fence first owns/\ reached Ycj launch driver head/\evaluate(driver,head)=(Some(panSem.Return ret),endrun) /\ Yj tailfin=Yj endrun/\YHc head tx log address/\ YaV head bs tx msg fence first owns/\Inv head/\(Ycs head/\(forall ev,YF head ev ->Yad head ev) /\Y4h head/\((forall ev,YF head ev ->YdU head ev) /\YJF head) /\(forall ev,YF head ev ->Yl head ev 112=panSem.Word msg)) /\Ysm msg tx head/\YhVg head tx/\lower<=clock endrun/\ (forall parent,packet_live head head parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)) /\ let Live:=Yh2 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in((forall x y,reached driver head Ybo x ->Ya x(strlit "done")(n2w 1) ->evaluate(Ybo,x)=(None,y) ->lower<=clock y ->Yeum head x y ->~Yev3 x ->Inv x ->Ycs x ->driver_orders bs pl bo msg tx head x ->Live x ->((Inv y/\driver_orders bs pl bo msg tx head y) /\Yeuf bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)y) /\(Ya y(strlit "go")(n2w 0) \/Ycs y/\Live y)) -> (forall x y(op:word 8),reached driver head Yz x ->eval x Yar=Some(ValWord(w2w op)) ->~Ye6 x op ->evaluate(Yz,x)=(None,y) ->lower<=clock y ->Inv x ->Ycs x ->driver_orders bs pl bo msg tx head x ->Live x ->(Inv y/\driver_orders bs pl bo msg tx head y) /\Ycs y/\(~YeuU x ->Live y)) ->Inv tailfin/\Inv before/\Ysm msg tx tailfin/\Yf0S sys lower pl bo/\ (forall a,Yf0k head bs pl bo a ->memory endrun a=memory head a) /\ Yeuf bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)tailfin) /\ ((exists ep fin0,mapped ep/\Yh3Q bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)ep(w2n packet+96) /\evaluate(YoO,ep)=(None,fin0) /\Yj tailfin=Yj fin0) ->Inv tailfin ->Inv before ->Common ->Yb7 tailfin tx ->exists b final hp0 outer sources,reached YaY before Ybb b/\ evaluate(Ybb,b)=(None,final) /\Yj b=Yj before/\ Yhu b tx hp0 outer sources/\ ((exists h0 o,Yn tailfin h0/\Yhu tailfin tx h0 o nil) ->sources=nil) /\ (forall r,List.In r sources ->Yaw r=32 ->cache_safe_row tailfin r) /\ ((wanted(pl+n2w 48)%w/\ Yh2t b bs pl tx msg fence first(YSQ before dir buf packet) /\ forall(_:exists v,YgF sources v),YhZZ b bs pl msg sources/\ forall mid,reached Ybb b Ybf mid ->let Loop:=fun X u=>Yj9 u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Yc3 u bs tx buf arr msg owns X/\Yhf u hp0 sources X/\Yll u bs bo buf(Yc9 sources) /\Yjp u bs tx buf arr) /\YbA u msg) /\Ymf b u tx wanted/\YjN mid u tx in(forall s X,reached Ybf mid(Yh guestFn_idx_start_storage)s ->Done s ->YlA s msg ->Loop X s ->Yc3 s bs tx buf arr msg owns X ->YOa mid s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->FLOOKUP(globals s)Ybm=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->Ynr s tx addr) ->YP5 start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuN s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Loop(Ygb s t X)t ->Yc3 t bs tx buf arr msg owns(Ygb s t X) ->Yhf t hp0 sources(Ygb s t X) ->YOa mid t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygb s t X)sources)) ->Goal))).
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell.
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YhSN input ctxt s0 k beacon sys lower bo arr pl rows n bs cell D Beacon Local Root Entry Cut U P Prior Sp Cell)as(First&Frame&Pair).
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YTr sys fin rv(YN _ _ C0 _ _ Root)Run)as(ptr&Operand).
destruct(YdZZ input ctxt s0 k sys lower ptr D Root Operand Cut U P)as(out&si&pl' &bs' &hp&_&_&Out&Site&_).
destruct(YhVp input ctxt s0 k out beacon sys fin lower bs pl rows n bo arr cell rv D Beacon First Frame Out Site U P Time Run Pair Cell)as(after&tailfin&child&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&address&AF&TA&MsgA&WarmA&Journal&At&Child&Tail&Name&Both&End&Clock&Target&Geo&Packet&Span96&Publish&TxKeep&Branch).
assert(Len:96<=w2n stop-w2n packet)by lia.
rewrite system_incorporate_shape in Both.
destruct(YaG YaY Yn5 _ _ _ eq_refl Both)as(mark&Inc&Mark).
exists after,tailfin,child,msg,before,mark,last,packet,tx,log,buf,dir,floor,fence,first,target,stop,address.
split;[exact AF|];split;[exact TA|];split;[exact MsgA|];split;[exact WarmA|].
split;[exact Journal|split;[exact At|split;[exact Child|]]].
split;[exact Tail|split;[exact Name|split;[exact Inc|split;[exact Mark|]]]].
split;[exact End|split;[exact Clock|split;[exact Target|split;[exact Geo|]]]].
split;[exact Packet|split;[exact Span96|]].
intros owns wanted FrameOK Shared Common Inv Goal.
destruct(Yh4U input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Time Run Pair Cell)as(a2&f2&c2&b2&p2&A2&T2&B2&O2&D2&E2&K2&G2).
destruct(Yh4X sys after tailfin before a2 f2 b2 child c2 packet p2(YN _ _ C0 _ _ Root)At Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(Dom&Byte&Keep&Keys).
assert(Build:Inv before ->FrameOK ->Yl before dir 24=Word(n2w 0) /\YeNb(fun _ _=>False)buf dir buf before/\YzB before).
{ intros(_& (hpB&parts&recs&zones&os&fs&ix&_& (_&Acc&_) &_) &_)Ok.
exact(YhVw input ctxt s0 k beacon sys before fin rv lower dir buf D Beacon Entry Root U P Time Run Tail(system_builder_key _ _ _ _ _ _ Geo)Acc Ok). }
assert(M0:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(InitScan:Inv before ->Yb7 tailfin tx ->YbF tailfin msg ->Yl before dir 24=Word(n2w 0) ->YeNb(fun _ _=>False)buf dir buf before ->YzB before ->let X:=YSQ before dir buf packet in YNV before bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X/\ Yc3 before bs tx buf arr msg owns X).
{ intros Published Fields Warm Zero Slab Pairs.
pose proof(proj1 Published)as(_&_&_&_&_&_&_&_&TF&_).
assert(Bs:88<=w2n bs)by(pose proof Prior as((_&PlLow&Lo&_) &_);lia).
apply(YhVv sys before bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Published Pairs Geo Bs(or_intror(conj eq_refl eq_refl))Len Packet);[| |exact Zero|exact Slab].
- apply(Yic tailfin before tx Fields).
intros spec I;pose proof(YDh spec I).
unfold Yl;apply TxKeep;unfold YD;rewrite Yq by(pose proof(w2n_lt fence);lia);lia.
- pose proof(w2n_lt stop).
refine(Ysb tailfin before msg ltac:(lia)_ Warm).
intros a Within;apply Keep;intros i I E;subst a.
unfold YD in Within;rewrite Yq in Within by lia;lia. }
destruct Branch as(launch&launched&head&endrun&ret&Visit&Launch&Quiet&Active&Group&Head&Drive&E&Seed&Joint&Placed&Orders&Marks&_).
pose proof(Yf0L head bs pl rows n bo arr tx log buf cell dir msg fence first floor owns Joint)as Initial.
exists launch,launched,head,endrun,ret.
split;[exact Visit|split;[exact Launch|split;[exact Quiet|split;[exact Active|split;[exact Group|]]]]].
split;[exact Head|split;[exact Drive|split;[exact E|split;[exact Seed|split;[exact(proj1 Joint)|split;[exact Initial|]]]]]].
assert(EndTime:lower<=clock endrun).
{ pose proof(YaP _ _ _ _ At)as T;rewrite Run,Child in T;cbn[snd]in T.
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Visit Head))as R.
rewrite Child,Drive in R;cbn[snd]in R;lia. }
split;[exact Placed|split;[exact Orders|split;[exact Marks|split;[exact EndTime|]]]].
assert(Low:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YG)with 2701132496 in Sp;lia).
pose proof(Yg9X bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)head owns(proj1 Joint)(fun _ _ W=>or_introl W)Low Seed)as Packets.
split;[exact Packets|].
intros Live;split.
{ intros Done Step.
assert(B80:w2n bs+80<=w2n log)by exact(YhQ8 input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log D Out Site Cut U P Pair Geo Journal).
pose proof Seed as(_&Addr&AfterLog&_).
assert(LS:Live head).
{ destruct(Packets child)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as Seen.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(Yf0P head endrun ret lower bs pl rows n bo arr tx log buf cell dir floor msg fence first owns address(w2n packet+96) (driver_orders bs pl bo msg tx head)Low B80 AfterLog Addr LS(fun _ _ W=>or_introl W) (path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root Seen))Initial(conj Orders(fun _ _=>eq_refl)) (proj1 Placed) (Yf0n bs pl bo msg tx head) (fun x y hp _ _ H Keep G=>Yf0o head x y bs pl rows n bo arr tx log buf msg fence first packet stop hp H Keep(proj1 G))Done Step Drive EndTime)as((EndInv&EndOrders&Early) &Returned).
pose proof(Yf0N endrun tailfin bs pl rows n bo arr tx log buf cell dir msg fence first floor owns E EndInv)as Final.
assert(Cs:code sys=Yi)by exact(YN _ _ C0 _ _ Root).
assert(Kt:keeps_key(Yag true)Yht YaA=true)by(vm_compute;reflexivity).
assert(St:FLOOKUP(globals before)(Yag true)=FLOOKUP(globals tailfin)(Yag true)).
{ rewrite(proj1(YeNf sys before _ Cs Tail)).
rewrite(Yao _ _(proj1 system_keeps_builder_globals)(YaA,after)(YN _ _ Cs _ _ At)Kt _ _ Child).
symmetry;exact(proj1(YeNf sys after _ Cs At)). }
assert(Mt:mapped tailfin)by exact(YI _ _ _ _ Child(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)At)).
pose proof(YhZX tailfin before bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Mt Final Packet(or_intror(conj eq_refl eq_refl))Len Dom Byte Keep Keys St)as Published.
split;[exact Final|split;[exact Published|split;[exact(Y8f msg tx endrun tailfin(f_equal(@memory _ _)E)EndOrders)|]]].
split;[|split;[exact Early|];exact(Yeug bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)endrun tailfin E Returned)].
exact(Yf0U input ctxt s0 k beacon out sys fin lower bs pl rows n bo arr cell rv head endrun ret D Beacon First Frame Out Site U P Time Run(YetH sys bo arr pl rows n bs cell Pair)Cell Seen Drive(fun a W=>Early a(or_introl W))). }
intros Result Final Pub((SlabCase&Rows&Em) &Warm)Fields.
pose proof(YhZW tailfin before bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(proj1 Final)(proj1(proj2 Final))Packet(or_intror(conj eq_refl eq_refl))Dom Byte ltac:(intros h H a _ Ap;apply Keep;intros i I E0;subst a;pose proof(w2n_lt stop);rewrite Yq in Ap by lia;lia)Rows)as Rb.
assert(Ok:FrameOK).
{ destruct SlabCase as[Ok|Old];[exact Ok|left].
pose proof(proj1 Final)as(_&_&_&_&_&_&_&_&TxEnd&Fence&_).
pose proof(w2n_lt stop);pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo).
intros a Lo Hi;rewrite Keep;[exact(Old a Lo Hi)|].
intros i I E0;subst a;rewrite Yq in Hi by lia;lia. }
destruct(Build Pub Ok)as(Zero&Slab&Pairs).
pose proof(InitScan Pub Fields Warm Zero Slab Pairs)as Scan.
destruct Pub as(_&Cat& (Cb&_)).
exact(Ymou input ctxt s0 k out beacon sys before mark tailfin last fin after bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower first(n2w 0)address target rv child D Out Site Beacon Local First Frame Target Pair Cell Geo Journal Run Time Tail Name Inc Mark End U P(ex_intro _ _(conj(fun _ _ I=>I)Scan))Cb Rb At Child(or_intror(or_intror Result))Len Packet Cat Zero Warm Fields Em).
Qed.
End Qers.
Module Qert.
Import QnM QbYP Q1X Qb8r Qb8q Qb8p Qan Qbo6 Qaxc QbnA QbnB QboS QbqN QbqA Qbr9 QbrA Qbq7 Qaa QNk Qo3 Qayc Qc2y Qbc7 QaI QzF QbYO QfY Qbs9 QmW QbSs QoL QbRJ QaP Qiq Qc2z Q8h QeJ QbSr QbSq QbSp QbSo QcE QbRK QbSm QbSi QbSl QbSk Qb7 Qb6B QbSK QmB Qa3 QbSH Qc30 Qb8k QEj Qag Qb5 Q4Z Qc3z Qc3y Q1J Qc41 QJc Qc43 Qb5X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qb3 Qas Qai QbU QfF QaH QU Qab QN QT QJ QG Qt5 QbXY Qc48 Qc49 Qbz9 QbzF Qc4A Qc4B Qc4C Qc4F.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaH.
Import Qc30 QzU FrameIterationWork QaF Qlx Qb63.
Import QN Qb5X QfF Qb8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qab QT QJ.
Open Scope N_scope.
Import QaD Qas Qb3 QU QbU QeN QJ.
Import alignment.
Import Qai.
Import panLang.
Import Qae.
  Import Qt5 Qai.
Import list.
Import pan_commonProps.
Import Qae QaD QU QT QJ Qas.
Import Base.
Import words alignment.
Import QT QU Qab QJ Qae.
Import Qb3 QaD QG QeN Qas.
Import QuJ QzU Qlx QbU Qt5.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qc6Y.
  Import Qc43 Qaf QSa Qd5 Qcb Qan QQ QG QY Qab Qac Qah Qb4 QoP Qaw Qbr9 QbrA QaT Qaa Qc6b Qb8Y QbSF Qc30.
  Import QbU7 QeD BBCopy Qc6c Qf3 Qyp QbW7 Qc6d QbW0 Qb56 QtD Qb5.
Import Qc6e QbTL Qc6l Qyo QfY QU.
Import Qbby QZl Qc6q Qc6u QE5 QbWs QA1 Qiq Qup Qe5 QbWy Qbij Qbik Qbil Qbin Qbiq Qbir Qbis Qc7C QbcD Qc7D QbWz QbmQ Qc7E QbmR Qc7I Qc87 Qc88 Qc89 QbWv QbgI QbWx QbWw QbzG QH8 Qc8A QbmT Qba QfK Qc8D QbvG Qbw7 Qc8O QbvH QbvS Qc8R QbvF Qov QbnE QbU8.
Definition dispatch_snapshot(start:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo(a:state 64 HostMemory.HostMemory):Prop:=Yfn bs tx msg fence first a/\ Yge a bs pl rows n bo arr tx log buf address msg fence first lo/\ exists kb,w2n kb+128<=w2n pl/\FLOOKUP(globals a)YeE=Some(ValWord kb) /\ storage_layout start a bs pl rows n bo arr tx log buf address msg fence first lo kb.
Import Qc8T QbqD Qbru Qc8W Qc8c QbyM Qc8d Qbzg QbzU Qbza Qc8Q Qc8e QbsJ QbsX QbsY Qbt4 Qbt5 QbvE.
Lemma after_storage_cases n:List.In n YhWH ->~(160<=n<=164) ->n<>71 ->n<>84 ->n<>85 ->n<>255 ->~(n=244 \/n=250) ->~(n=241 \/n=242) ->(n=240 \/n=245).
Proof.
intros I No NS NL NW ND NQ NP;unfold YhWH in I;cbn[List.In]in*.
repeat destruct I as[<-|I];try contradiction;first[tauto|lia].
Qed.
Import QbvF Qbvo Qc8f Qbvn Qbvm Qc97 Qbw8 Qc6r Qbph Q3C QcA6 QcAG Qc99 QbqM Qlx Qio QcAf QcAl QcAv QcB6 QcBL QcBW QcBf QcC3 QcC7 QcCF QcCK QcCV QcCW QcCX QcAZ QcAS Qb7 QcAR QcCY QcAI QcCb Qb1c QcCs Qaz QcAH QcAK QaE Qc6p QcD3 QcA5 QcD4 QcD5 Qgo QcA3.
Definition beacon_mark_cache(start sys:state 64 HostMemory.HostMemory)bs arr:=exists before mark packet,reached sys_body sys Yec before/\ Ya before(strlit "out")packet/\evaluate(YaY,before)=(None,mark) /\ mark_cache_ready start sys mark bs arr packet.
Import Qers Qer8.
Theorem Ymow input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell env rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaM beacon ->Ya beacon(strlit "pl")pl ->Yvc Yk2 beacon sys ->reached QG.entry_call start sys_body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,sys)=(Some(panSem.Return rv),fin) ->YbR beacon bo arr pl rows n bs cell ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n(YE bs)+64<=w2n env ->w2n env+8<=w2n bo -> (forall j,FLOOKUP(globals sys)(strlit "journal")=Some(ValWord j) ->w2n j+YP<=w2n env) ->Yf0S sys lower pl bo/\ (forall h z r,reached sys_body sys driver h ->evaluate(driver,h)=(Some(panSem.Return r),z) ->forall a,Yf0k h bs pl bo a ->memory z a=memory h a) /\ ((forall site mid endscan val,reached sys_body sys Yec site ->reached YaY site Ybf mid ->evaluate(Ybf,mid)=(Some(panSem.Return val),endscan) ->Yu1 endscan 0) -> (Yu1 fin 0/\ (YNk start sys lower(bo+n2w 24)%w/\YNk start sys lower(bo+n2w 32)%w) /\YNk start sys lower env)).
Proof.
intros D start Beacon Local Entry Root U P Time Run Prior Sp Cell Band Room JournalBound.
destruct(Ymov input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv D Beacon Local Entry Root U P Time Run Prior Sp Cell)as(after&tailfin&child&msg&before&mark&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&address&AF&TA&Msg&Warm&Journal&At&Child&Tail&Name&Inc&Mark&End&Clock&Target&Geo&Fit&Len&Cases).
assert(Cut:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YhSN input ctxt s0 k beacon sys lower bo arr pl rows n bs cell D Beacon Local Root Entry Cut U P Prior Sp Cell)as(First&EntryFrame&Pair).
destruct(Y9u input ctxt s0 k sys lower beacon sys bs pl rows n bo arr cell D Root Cut U P Beacon EntryFrame(YetH sys bo arr pl rows n bs cell Pair))as(Low&Initial&_).
destruct(YhSH sys bs arr Low Initial)as(Rows&tab&Empty).
destruct(Yhgb after input ctxt s0 k beacon sys fin lower bs bo arr pl rows n cell tx log buf tab floor rv D Beacon Entry Root U P Time Run Pair Initial Empty Journal Geo Cell At)as(InitBand&BandSnap).
destruct Cases as(launch&launched&head&endrun&ret&Visit&Call&Quiet&Active&Group&Head&Drive&E&Seed&HeadGroup&Joint& (Placed&BufHead&Place& (Aligned&RootFields) &SlotHead) &Orders&Marks&TimeH&Packets&Restore&Build).
pose proof(YhQ6 input ctxt s0 k beacon sys fin rv lower bs tx msg fence first _ head D Beacon First EntryFrame U P Run Time(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)) (proj1 Joint)BufHead SlotHead)as ReadSeed.
assert(Mstart:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ Mstart Root)as Msys.
pose proof(path_mapped _ _ _ _ Msys At)as Ma.
pose proof(path_mapped _ _ _ _ Ma Visit)as Ml.
pose proof(path_mapped _ _ _ _ Ml Head)as Mh.
pose proof(Yg9v head lower bs pl rows n bo arr tx log buf msg fence first packet address Mh Placed(proj1 Orders)BufHead Packets ReadSeed)as SeededReads.
pose proof(YgBj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first input ctxt s0 k head lower D(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))))as ToSteps.
pose(ReadHead:=fun residual=>SeededReads(ToSteps residual)).
assert(Fences:w2n pl+64<=w2n fence/\w2n bo+72<=w2n fence).
{ pose proof Prior as((_&_&PL&_) & (idx&h&key&j&hdr&t0&_&_&_&_&_&_&_&BA&_) &_).
pose proof(proj1 Joint)as(_&_&_&_&_&_&_&BT&TX&_).
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo).
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo);lia. }
destruct(YOn start sys sys_body(evaluate_decls_functions _ guestAst s0 D)eq_refl eq_refl Root)as(out&Out&Site).
assert(B80:w2n bs+80<=w2n log)by exact(YhQ8 input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log D Out Site Cut U P Pair Geo Journal).
pose proof Seed as(_&Addr&AfterLog&_).
assert(LogLow:88<=w2n log)by(pose proof Prior as((_&PLow&PL&_) &_);lia).
pose(Inv:=YDm bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=HostMemory.HostMemory)).
pose(Live:=fun x:state 64 HostMemory.HostMemory=>Yks x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))as Seen.
pose proof(YetH _ _ _ _ _ _ _ _ Pair)as((SysBs&_) &_).
pose proof(YgAy input ctxt s0 k sys lower bs log D Root Cut U P SysBs Journal)as KeyGap.
assert(Sponge:w2n YG<=w2n bs)by lia.
pose proof(Yfzr input ctxt s0 k beacon sys fin lower rv head D Beacon Entry Root U P Time Run(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))as Meter.
assert(CutHead:lower<=clock head)by(pose proof(evaluate_clock _ _ _ _ Drive);lia).
pose proof(Yfzt input ctxt s0 k lower head bs tx msg fence first _ D U P Seen CutHead Meter Place(proj1 Joint)RootFields)as Base.
pose proof(Yfzs start head Meter BufHead(proj1(proj1 Base)))as SeedB.
assert(PathAt:forall cut,lower<=cut ->YgBZ start head cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) ->forall pre,Qbp.driver_prefix head pre ->Yam Yap pre=true ->cut<=clock pre ->Ygn start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre/\Yb4 start pre).
{ intros cut Le WriterSteps.
assert(Uc:YC QG.entry_call start cut)by(intros p u f args q ls sh Full R0 Here E0 T A;exact(U p u f args q ls sh Full R0 Here E0 ltac:(lia)A)).
assert(Pc:YB QG.entry_call start cut)by(intros tag u sp fp R0 T;exact(P tag u sp fp R0 ltac:(lia))).
pose proof(YgBa input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D B80 AfterLog Seen WriterSteps)as ShortSteps.
pose proof(YgBS input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc B80 AfterLog Seen ShortSteps)as CopySteps.
pose proof(YgBO input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc Sponge B80 AfterLog Seen CopySteps)as OutSteps.
pose proof(YgBK input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc B80 AfterLog Seen OutSteps)as MemSteps.
pose proof(YgBG input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc B80 AfterLog Seen MemSteps)as Steps.
pose proof(YgB8 input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D B80 AfterLog KeyGap Seen(fun a z j H On Run Next Cut Bh Bx W Rest=>proj1(Steps a z j H On Run Next Cut Bh Bx W Rest)))as Div.
pose proof(Yg9g input ctxt s0 k cut bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Uc Pc B80 AfterLog head Seen Base Packets SeedB(fun a z j H On Run Next Cut Bh Bx W Short=>proj2(Steps a z j H On Run Next Cut Bh Bx W(Yg6J _ _ _ Short))Short) (YgB2 input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D B80 AfterLog Seen(YgB4 input ctxt s0 k cut head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D B80 AfterLog Seen Div)) )as PrefixesAt.
exact PrefixesAt. }
pose proof(YgDX start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower PathAt(fun cut _ RR=>Yg9v head cut bs pl rows n bo arr tx log buf msg fence first packet address Mh Placed(proj1 Orders)BufHead Packets ReadSeed(YgBj bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first input ctxt s0 k head cut D Seen RR)))as CoupledAt.
pose proof(YgEb start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower input ctxt s0 k sys D eq_refl Sponge Mstart(Qaw.Yaa guestAst _ s0 D)Seen U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time))as Memory.
pose proof(YhWG input ctxt s0 k lower beacon sys fin rv after launch launched head endrun ret child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group)as CacheBase.
pose(Coupled:=fun Steps0=>CoupledAt(Memory(Yh6U start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower input ctxt s0 k sys D eq_refl Mstart(Qaw.Yaa guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)U P Meter Aligned Journal AfterLog B80 KeyGap Sponge CacheBase Steps0))).
pose(Funded:=Yh6R start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower).
assert(FundedPast:Funded ->YAK start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower/\Yrj head lower).
{ intro Steps.
destruct(Coupled(or_intror Steps))as(Pack&Reads).
assert(Past:YAK start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower).
{ intros pre Prefix On High.
destruct(PathAt lower(N.le_refl _)Pack pre Prefix On ltac:(lia))as(Sep&Bank).
exact(conj Sep(conj Bank(Yg9w start pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(ReadHead Reads pre Prefix On ltac:(lia))Bank))). }
split;[exact Past|].
exact(Yh6T start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower input ctxt s0 k sys D eq_refl Mstart(Qaw.Yaa guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)U P Meter Aligned Journal AfterLog B80 KeyGap Sponge CacheBase Steps lower(N.le_refl _)Past). }
pose(Snapshot:=dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
pose(LocalDispatch:=fun x y:state 64 HostMemory.HostMemory=>YvN start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\ YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first y).
assert(FullLocal:forall x y,reached driver head Yz x ->evaluate(Yz,x)=(None,y) ->Funded ->LocalDispatch x y).
{ intros x y Hit RunD Steps.
destruct(FundedPast Steps)as(Past&Credit).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(Yh3C start sys head x y endrun ret(proj1 Mstart)Root SelfPath Drive Hit RunD)as(z&Trace&On&Eq&ClockY).
pose proof(Yh3D head z lower ltac:(rewrite Drive;exact TimeH)Trace On)as Strict.
pose proof(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock z)y(eq_sym Eq) (proj2(proj2(Past z Trace On Strict))))as JointY.
split;[|exact JointY].
destruct(YgHK start sys head x lower Mstart Root SelfPath Hit ltac:(rewrite Run;exact Time))as(pre&Prefix&OnPre&Before&FramePre).
exists lower,pre;exact(conj(N.le_refl _)(conj Prefix(conj OnPre(conj Before(conj FramePre(conj Past Credit)))))). }
assert(FullDispatch:(forall x y(op:word 8),reached driver head Yz x ->eval x Yar=Some(ValWord(w2w op)) ->~Ye6 x op ->evaluate(Yz,x)=(None,y) ->lower<=clock y ->Inv x ->Ycs x ->driver_orders bs pl bo msg tx head x ->Live x ->LocalDispatch x y ->Snapshot x ->Inv y/\driver_orders bs pl bo msg tx head y)).
{ intros x y op Hit Fetch No RunD TimeD Ix Sx Ox Lx LocalAt SnapshotAt.
destruct(classic((w2n op=71 \/w2n op=49 \/w2n op=63 \/w2n op=59 \/w2n op=60)))as[Kind|NotSelf].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(YVW start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct Kind as[Code|Kind].
- rewrite Code in Fetch.
destruct(YhYd input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead JointX SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)Fetch RunD(conj Ix Ox)Lx(proj1 SnapshotAt))as(Post&Sy&Ly).
exact Post.
- destruct(YhWB input ctxt s0 k(w2n op)lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead JointX SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kind Fetch RunD(conj Ix Ox)Lx)as(Post&Sy&Ly).
exact Post. }
destruct(classic(w2n op=84))as[Code|NotStorage].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(YVW start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
rewrite Code in Fetch.
destruct SnapshotAt as(ReadX&_&kb&Kpl&StableX&LayoutX).
destruct(YhSS input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead JointX SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kpl Fetch RunD(conj Ix Ox)StableX ReadX LayoutX)as(Post&Sy&Ly&_).
exact Post. }
destruct(classic(w2n op=85))as[Code|NotWrite].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(YVW start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
rewrite Code in Fetch.
destruct SnapshotAt as(ReadX&_&kb&Kpl&StableX&LayoutX).
destruct(YhST input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead JointX SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kpl Fetch RunD(conj Ix Ox)StableX Addr ltac:(lia)Len ReadX LayoutX)as(Post&Sy&Ly&_).
exact Post. }
destruct(classic(w2n op=255))as[Code|Not255].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(YVW start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
rewrite Code in Fetch.
destruct SnapshotAt as(ReadX&LogsX&kb&Kpl&StableX&LayoutX).
exact(Yh5o cell dir floor packet stop input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead Sponge Fetch RunD AfterLog B80 JointX(proj1 Ox)ReadX LogsX LayoutX eq_refl PL LogEnd BA ltac:(lia)SP Nib(proj1 Fences) (proj2 Fences) (conj Ix Ox)). }
destruct(classic((w2n op=240 \/w2n op=245)))as[Code|NotCreateLaunch].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(YVW start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof(proj2(YhIS input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local))as InputFloor.
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct SnapshotAt as(ReadX&LogsX&kb&Kpl&StableX&LayoutX).
refine(YhKU cell dir floor packet stop(w2n op)input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap Code Fetch RunD AfterLog B80 JointX(proj1 Ox)ReadX LayoutX LogsX SP PL ltac:(lia)ltac:(lia)BA(proj2 Fences)Nib(conj Ix Ox)_).
pose proof(proj1 Ix)as(hpX&_&_&_&_&_&LimX&BtX&TfX&FmX&MfX&FhX&_).
assert(DispatchOrder:Yaj bs tx)by(split;[apply Yk3|];lia).
pose proof(reached_trans _ _ _ _ _ _ SelfPath Hit)as PathX.
refine(YhYo head cell dir floor packet stop(w2n op)input ctxt s0 k sys x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root PathX ltac:(rewrite Run;exact Time)Sponge DispatchOrder B80 AfterLog LayoutX KeyGap eq_refl PL LogEnd BA ltac:(lia)Nib(YjX input ctxt s0 k sys _ head D Root SelfPath)SP(proj2 Fences)_).
refine(YhKM head cell dir floor packet stop(w2n op)input ctxt s0 k sys x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root PathX ltac:(rewrite Run;exact Time)Sponge DispatchOrder B80 AfterLog LayoutX KeyGap eq_refl PL LogEnd BA ltac:(lia)Nib(YjX input ctxt s0 k sys _ head D Root SelfPath)SP(proj2 Fences)_).
exact(YhKF head cell dir floor packet stop input ctxt s0 k sys x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D U P Root PathX ltac:(rewrite Run;exact Time)Sponge SP B80 AfterLog LayoutX LogsX Sx eq_refl PL LogEnd BA ltac:(lia)Nib(YjX input ctxt s0 k sys _ head D Root SelfPath) (ex_intro _ _ SelfPath)InputFloor(proj1 Fences) (proj2 Fences)). }
destruct(classic((w2n op=241 \/w2n op=242)))as[Code|NotPaidLaunch].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(YVW start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof(proj2(YhIS input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local))as InputFloor.
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct SnapshotAt as(ReadX&LogsX&kb&Kpl&StableX&LayoutX).
exact(YhYg cell dir floor packet stop(w2n op)input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap Code Fetch RunD AfterLog B80 JointX(proj1 Ox)ReadX LayoutX LogsX SP eq_refl PL LogEnd BA ltac:(lia)Nib InputFloor(proj1 Fences) (proj2 Fences) (conj Ix Ox)). }
destruct(classic((w2n op=244 \/w2n op=250)))as[Code|NotQuietLaunch].
{ pose proof(proj1 LocalAt)as AtHead.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))as SelfPath.
destruct(YVW start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof(proj2(YhIS input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local))as InputFloor.
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
unfold w2w in Fetch.
destruct SnapshotAt as(ReadX&LogsX&kb&Kpl&StableX&LayoutX).
pose proof(proj2 LocalAt)as JointY.
destruct JointY as(_& (evY&rY&aaY&akY&_&_&_&_&LY) &_).
destruct(proj1 LY)as(stopB&_&_&_&HpB&AlB&LimB&_).
exact(YhYn cell dir floor packet stop(w2n op)input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root SelfPath Hit ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap Code Fetch RunD AfterLog B80 JointX(proj1 Ox)ReadX LayoutX SP(ex_intro _ stopB(conj HpB(conj AlB LimB)))PL InputFloor ltac:(lia)ltac:(lia)BA(proj2 Fences)Nib(conj Ix Ox)). }
destruct(classic(160<=w2n op<=164/\ YgDl x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)))as[(Range&LogReady)|NotLog].
{ pose proof(proj1 LocalAt)as AtHead.
destruct(YhVz start sys head x y lower(w2n op)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(w2n packet+96)Mstart(Qaw.Yaa guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))Hit ltac:(rewrite Run;exact Time)AtHead Range Fetch RunD AfterLog(proj1 Fences)(proj2 Fences)Ix Sx Ox Lx LogReady)as(Post&Sy&Ly).
exact Post. }
destruct(N.eq_dec(w2n op)64)as[Hash|NotHash].
{ unfold w2w in Fetch;rewrite Hash in Fetch.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
destruct(YhVx start head x y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(w2n packet+96) (path_mapped _ _ _ _ Mh Hit)PL B80 AfterLog LogEnd BA ltac:(lia)Mstart(reached_trans _ _ _ _ _ _ Seen Hit)Fetch RunD Ix Sx Ox Lx)as(Post&Sy&Ly).
exact Post. }
destruct(N.eq_dec(w2n op)93)as[Code|Other].
2:{ destruct(classic((Ylf op \/w2n op=92) \/Ynd x(w2n op)))as[Kind|Rest].
2:{ assert(Case:YIE(w2n op))by exact(YgBh x op ltac:(tauto)NotHash ltac:(tauto)No).
exfalso.
pose proof(proj1 LocalAt)as AtHead.
destruct(YVW start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)AtHead)as(JointX&Copy&Safe).
assert(NoMem:~Ynd x(w2n op))by(intro Rmem;exact(Rest(or_intror Rmem))).
assert(NoLog:~(160<=w2n op<=164)).
{ intro Range;apply NotLog;refine(conj Range _).
exact(YgLu x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (proj1(proj1(proj2 SnapshotAt)))). }
apply NotCreateLaunch.
exact(after_storage_cases _(YhWI _(YgHM x _ Other(YgEY x _ NoMem Case)Safe) (fun Kind=>NotSelf(or_intror Kind)))NoLog(fun Self=>NotSelf(or_introl Self)) (fun LoadOp=>NotStorage LoadOp) (fun StoreOp=>NotWrite StoreOp) (fun SD=>Not255 SD) (fun Qop=>NotQuietLaunch Qop) (fun Pop=>NotPaidLaunch Pop)). }
pose proof(YxD input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local)as Digits.
destruct(Y4W input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local)as(Payload&KeyFloor).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head Hit)))as PathX.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
assert(Interval:Ycs y/\ (forall key,List.In key Yjt ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) /\ FLOOKUP(globals y)(Yag true)=FLOOKUP(globals x)(Yag true) /\ (forall key,List.In key Qb56.rollback_counter_keys ->FLOOKUP(globals y)key=FLOOKUP(globals x)key) /\ forall top a,Yn x top ->(w2n pl<=w2n a \/(w2n a+16<=w2n pl/\w2n YG<=w2n a/\Yf0g head a)) ->w2n a+8<=w2n top ->YgKD bs log a ->memory y a=memory x a).
{ pose proof(proj1 Ix)as(top&_&_&_&Ptr&_&Max&_).
destruct Kind as[Ar|MemoryCode].
- destruct(YgKR input ctxt s0 k sys x y op bs pl tx msg fence first _ log D Mstart Root PathX Ar Fetch RunD Digits KeyFloor PL KeyGap(proj1 Ix)Sx)as(Sy&Keys&Index&Counters&Mem).
refine(conj Sy(conj Keys(conj Index(conj Counters _)))).
intros h a H L Z Safe;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct L as[L|(Gap&Frontier&Work)];[exact(Mem a L(N.le_trans _ _ _ Z Max)Safe)|].
destruct(proj1(Yf0i input ctxt s0 k sys driver head a D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))Work)as(Da&Ka).
destruct(YgKR input ctxt s0 k sys x y op bs a tx msg fence first _ log D Mstart Root PathX Ar Fetch RunD Da Ka ltac:(lia)KeyGap(proj1 Ix)Sx)as(_&_&_&_&MemA).
exact(MemA a(N.le_refl _) (N.le_trans _ _ _ Z Max)Safe).
- destruct(YhYa input ctxt s0 k sys head x y lower(w2n op)top bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Mstart U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))Hit ltac:(rewrite Run;exact Time) (proj1 LocalAt)Ptr Max Sx MemoryCode Fetch RunD)as(Sy&Keys&Index&Counters&Mem).
refine(conj Sy(conj Keys(conj Index(conj Counters _)))).
intros h a H L Z Safe;unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct L as[L|(_&L&_)];apply Mem;lia. }
destruct Interval as(Sy&Keys&Index&Counters&Mem).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
destruct(evaluate_invariants _ _ _ _ RunD)as(Dom&_&Byte&_).
destruct(YhVy head x y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(w2n packet+96) (path_mapped _ _ _ _ Msys PathX)PL B80 AfterLog LogEnd BA ltac:(lia)Keys Index Counters Dom Byte Mem Ix Ox Lx)as(Post&Ly).
exact Post. }
unfold w2w in Fetch;rewrite Code in Fetch.
destruct(YgPj input ctxt s0 k sys x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first lower first(n2w 0)address(w2n packet+96)D Mstart(Qaw.Yaa guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head Hit)))Cut U P AfterLog Sx(proj2(proj1 Ox)) (proj1(proj1 Ox))Lx Fetch RunD)as(Ly&PairD&Saved&Sy&Fy&Wy).
assert(Iy:Inv y).
{ pose proof Pair as(_& (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
exact(PairD buf cell dir floor packet stop eq_refl ltac:(lia)ltac:(lia)Ix). }
destruct(Y4W input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local)as(Payload&KeyFloor).
pose proof(YgPk input ctxt s0 k driver sys head x y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first cell D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))KeyFloor Pair Journal(proj2 Ox)Saved)as Ky.
exact(conj Iy(conj(conj Wy Fy)Ky)). }
assert(PrefixReady:forall edge,lower<=edge ->YAK start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)edge ->Yrj head edge -> (forall z,Qbp.driver_prefix head z ->Yam Yap z=true ->edge<clock z ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ Snapshot z/\ YPa start(Yj z)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\ (edge=lower ->((forall x,reached driver head Yz x ->Snapshot x) /\ (forall z,Qbp.driver_prefix head z ->Yam Yap z=true ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\Live z)) /\ (forall x y,reached driver head Yz x ->evaluate(Yz,x)=(None,y) ->Ycs y/\Live y))).
{ intros edge LeEdge Past Credit.
destruct(YgNC input ctxt s0 k beacon sys fin rv lower bs head msg D Beacon First EntryFrame SysBs U P Run Time(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))SlotHead)as(dst&ToDst&DstEnd&MsgFit).
assert(L0:Live head).
{ destruct(Packets child)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
pose proof(YxD input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local)as Digits.
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
refine(YhWM input ctxt s0 k lower edge beacon sys fin rv after launch launched head endrun ret child bs pl rows n bo arr tx log buf msg fence first packet stop address cell dir floor dst Snapshot D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group Local PL B80 AfterLog ltac:(lia) (proj2 Fences)L0 ToDst DstEnd MsgFit LeEdge Past Credit SP Nib Digits ltac:(lia)BA ltac:(lia)Addr ltac:(lia)Len KeyGap(conj Joint(conj Orders(fun _ _=>eq_refl)))_).
intros kb Kpl Stable C A SeedC.
assert(Recovered:forall a b,edge<=clock b ->YgLg head(fun x=>C x/\YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x)a b ->C a ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop a ->Yaj bs tx/\Yfn bs tx msg fence first a/\ Yge a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) /\ YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first a/\(edge<clock b ->Yya a msg)).
{ intros a b Later History Ca Ga.
pose proof Ca as(_&_&_&_&_&_&_&_&_&_& (_&_&_&_&_& (hpL&_&_&_&_&_&Limit&Bt&Tf&Fm&Mf&Fh&BsL&TsL&_) &_) &_).
assert(DispatchOrder:Yaj bs tx)by(split;[apply Yk3|];lia).
destruct(YhY5 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)head a b C(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop) (fun x y Frame Cx Gx=>conj(Yj6 start x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb B80 AfterLog Frame Cx) (Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Frame Gx))Ca Ga(YgLz head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Placed RootFields L0)History)as[(pre&PathPre&OnPre&FramePre&LtPre&All)|(traceCut&TraceBound&PriorStates&PriorLogs&Loss)].
{ pose proof(YhY6 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys head lower edge(clock pre)kb(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop)dst D U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)Sponge KeyGap Seen LeEdge ltac:(lia)Credit B80 AfterLog Past(fun z Pz Lz=>proj1(All z Pz Lz)) (fun z Pz Lz=>proj2(All z Pz Lz)) (fun x Gx=>proj2(proj1(proj2 Gx))) (fun x Gx=>proj1(proj1(proj2 Gx))) (proj1 Fences) (proj2 Fences)ltac:(intros z Gz;exists cell,dir,floor,packet,stop;split;[reflexivity|split;[exact Fit|]];split;[exact Len|];split;[lia|split;[exact BA|split;[lia|exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(dec_clock z)eq_refl Gz)]]])ltac:(intros z Gz;exists head,cell,dir,floor,packet,stop;split; [exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(dec_clock z)eq_refl Gz)|split;[lia|split;[exact BA|split;[lia|exact Addr]]]])SP Nib Kpl PL Stable ToDst DstEnd SlotHead Marks(match Meter with ex_intro _ depth Hdepth=>YgXX head depth(proj1 Hdepth)end) (match Meter with ex_intro _ depth Hdepth=>YgXD bs tx msg fence first head depth(proj1 Hdepth)end)DispatchOrder)as ReadAll.
pose proof(ReadAll pre PathPre OnPre(N.le_refl _))as ReadPre.
pose proof(Yox bs tx msg fence first(dec_clock pre)a FramePre ReadPre)as ReadA.
pose proof(Yw3 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre a FramePre(proj2(All pre PathPre(N.le_refl _))))as GoodA.
destruct(Past pre PathPre OnPre ltac:(lia))as(_&_&JointPre).
pose proof(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)a FramePre JointPre)as JointA.
refine(conj DispatchOrder(conj ReadA(conj GoodA(conj JointA _)))).
intro StrictAfter.
refine(YhY7 pre a msg FramePre _).
refine(YhY3 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb(clock pre-1)input ctxt s0 k sys lower Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib ltac:(lia)BA ltac:(lia)DispatchOrder Len ltac:(lia) (match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_(proj1 Fences) (proj2 Fences)Fit B80 AfterLog LogLow Addr pre PathPre OnPre ltac:(lia)).
{ intros z Pz Onz Tz;destruct(All z Pz ltac:(lia))as((Cz&Gz) &GoodZ).
refine(conj Cz(conj Gz(conj GoodZ(conj(Past z Pz Onz ltac:(lia)) (conj(Yox bs tx msg fence first(dec_clock z)z eq_refl(ReadAll z Pz Onz ltac:(lia)))_))))).
pose proof(Qcj.Yck head z Pz)as LoopZ.
split;[|exact(conj(Credit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qcc.Yme start z Yce lower Mstart(Qaw.Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen LoopZ)ltac:(lia)). }
}
exfalso.
assert(EarlierBound:edge<traceCut)by lia.
assert(Filtered:Ygp4 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)head traceCut C(YhWd bs pl tx msg head)).
2:{ destruct(Ygvf bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys head lower edge traceCut traceCut kb(YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop) (YhWd bs pl tx msg head)dst D U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)Sponge KeyGap Seen LeEdge EarlierBound(N.le_refl _)Credit B80 AfterLog Past PriorStates PriorLogs(fun x Gx=>proj2(proj1(proj2 Gx))) (fun x Gx=>proj1(proj1(proj2 Gx))) (proj1 Fences) (proj2 Fences)ltac:(intros z Gz;exists cell,dir,floor,packet,stop;split;[reflexivity|split;[exact Fit|]];split;[exact Len|];split;[lia|split;[exact BA|split;[lia|exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(dec_clock z)eq_refl Gz)]]])ltac:(intros z Gz;exists head,cell,dir,floor,packet,stop;split; [exact(Ycz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z(dec_clock z)eq_refl Gz)|split;[lia|split;[exact BA|split;[lia|exact Addr]]]])SP Nib Kpl PL Stable ToDst DstEnd SlotHead Marks(match Meter with ex_intro _ depth Hdepth=>YgXX head depth(proj1 Hdepth)end) (match Meter with ex_intro _ depth Hdepth=>YgXD bs tx msg fence first head depth(proj1 Hdepth)end)DispatchOrder Filtered)as(ReadAll&Between).
refine(YhY4 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb(clock b)traceCut input ctxt s0 k sys lower Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib ltac:(lia)BA ltac:(lia)DispatchOrder Len ltac:(lia) (N.lt_le_incl _ _ TraceBound) (match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_(proj1 Fences) (proj2 Fences)Fit B80 AfterLog LogLow Addr _).
{ intros z Pz Onz Tz;destruct(PriorStates z Pz ltac:(lia))as(Cz&Gz).
refine(conj Cz(conj Gz(conj(PriorLogs z Pz Tz) (conj(Past z Pz Onz ltac:(lia)) (conj(ReadAll z Pz Onz Tz)_))))).
pose proof(Qcj.Yck head z Pz)as LoopZ.
split;[|exact(conj(Credit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qcc.Yme start z Yce lower Mstart(Qaw.Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen LoopZ)ltac:(lia)). }
refine(YhWl start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb traceCut Mh Fit B80 AfterLog LogLow Addr _).
refine(Ygvh bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start head traceCut edge C _ Mh EarlierBound Past _).
apply YhWg;exact Between. }
refine(YhWe bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys head lower edge traceCut kb cell dir floor packet stop dst D U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)ltac:(lia)KeyGap B80 AfterLog LeEdge EarlierBound Past Credit Kpl PL Stable SP Nib(proj2(Y4W input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local))ltac:(lia)BA ltac:(lia)Addr ltac:(lia)Len ToDst DstEnd MsgFit(fun x Px E=>proj2(PriorStates x Px(N.lt_le_incl _ _ E)))_).
refine(YgpK bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k head lower edge traceCut kb D U P Seen SP PL B80 AfterLog LeEdge EarlierBound Past Credit _).
refine(YgpF bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k head lower edge traceCut kb YgpC YgpG D U P Seen B80 AfterLog LeEdge EarlierBound Past(YgpH input ctxt s0 k D)_).
refine(YgpD bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k head edge traceCut kb D Seen Stable KeyGap B80 AfterLog EarlierBound(fun x Pr On Lt=>proj1(Past x Pr On Lt))_).
refine(Ygp8 bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k head edge traceCut kb D Seen Digits PL Mh B80 AfterLog EarlierBound(fun x Pr On Lt=>proj1(Past x Pr On Lt))_).
exact Loss. }
split.
{ intros a b q SiteA Later History Ca Ga.
destruct(Recovered a b Later History Ca Ga)as(_&ReadA&GoodA&_).
exact(conj ReadA(conj GoodA(ex_intro _ kb(conj Kpl(conj(Stable _ _ SiteA)Ca))))). }
split;[|split].
3:{ intros a b op LogDispatchSite Fetch LogDispatchBody LogDispatchBound Orig Test Pending LogDispatchSelf Missing History Ca Ga.
pose proof(YgxX start head a b lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)LeEdge(N.lt_le_incl _ _ LogDispatchBound)Orig Past Credit)as AtHead.
destruct(Recovered a b(N.lt_le_incl _ _ LogDispatchBound)History Ca Ga)as(DispatchOrder&ReadA&GoodA&JointA&_).
destruct(classic(w2n op=255))as[SelfDestruct|OtherOpcode].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite SelfDestruct in Fetch.
exact(YhSU input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA GoodA Ca). }
destruct(classic(w2n op=71))as[SelfBalance|NotSelf].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite SelfBalance in Fetch.
exact(YhSX input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca). }
destruct(classic(w2n op=84))as[Code84|Not84].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite Code84 in Fetch.
exact(proj2(proj2(proj2(YhSS input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead JointA SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kpl Fetch LogDispatchBody Ga(Stable _ _ LogDispatchSite)ReadA Ca)))). }
destruct(classic(w2n op=85))as[Code85|Not85].
{ intros _ _ _ _ _.
unfold w2w in Fetch;rewrite Code85 in Fetch.
exact(proj2(proj2(proj2(YhST input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead JointA SP Nib PL B80 AfterLog ltac:(lia)BA ltac:(lia)KeyGap Kpl Fetch LogDispatchBody Ga(Stable _ _ LogDispatchSite)Addr ltac:(lia)Len ReadA Ca)))). }
intros ActiveA Gb Not93 _ _.
destruct(classic(w2n op=244 \/w2n op=250))as[QuietOp|NotQuiet].
{ destruct(proj1(proj1 Gb))as(stopB&_&_&_&HpB&AlB&LimB&_).
exact(YhSQ(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap QuietOp Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca SP(ex_intro _ stopB(conj HpB(conj AlB LimB)))). }
destruct(classic(w2n op=241 \/w2n op=242))as[PaidOp|NotPaid].
{ exact(YhSR(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap PaidOp Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca GoodA SP). }
enough(Cases:w2n op=240 \/w2n op=245).
{ refine(YhJe(w2n op)input ctxt s0 k sys head a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart(Qaw.Yaa guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite ltac:(rewrite Run;exact Time)AtHead Sponge KeyGap Cases Fetch LogDispatchBody AfterLog B80 JointA(proj1(proj2 Ga))ReadA Ca GoodA SP _).
refine(YhJn(w2n op)input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite)ltac:(rewrite Run;exact Time)Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
refine(YhJp(w2n op)input ctxt s0 k sys a b lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D Mstart U P Root(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite)ltac:(rewrite Run;exact Time)Sponge DispatchOrder B80 AfterLog Ca KeyGap _).
exact(YhJq input ctxt s0 k sys a lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb D U P Root(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))LogDispatchSite)ltac:(rewrite Run;exact Time)Sponge SP B80 AfterLog Ca GoodA(proj1 ActiveA)). }
assert(NoLog:~(160<=w2n op<=164)).
{
intro Range;destruct(Missing Range)as[Heap Bad].
pose proof(YgLs start a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Ca Heap Bad)as Obs.
exact(YgLw a bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (proj1 GoodA)(proj1(proj2 GoodA))Obs). }
pose proof(proj2 Pending)as Bytes.
clear - Bytes Not84 Not85 Not93 NotSelf OtherOpcode NoLog NotQuiet NotPaid.
change(List.In(w2n op) (71::84::85::93::160::161::162::163::164::240::241::242::244::245::250::255::nil)%list)in Bytes.
cbn[List.In]in Bytes;repeat destruct Bytes as[CodeByte|Bytes];try contradiction;lia. }
- intros x y Ax Done R T Orig FOrigin Other Go History Cx(Ix&Ox) (Sx&Lx).
destruct(Recovered x y(N.lt_le_incl _ _ T)History Cx(conj Ix Ox))as(KeyOrderX&ReadX&LogsX&_&ClearX).
pose proof FOrigin as(pre&Pr&On&FrameFin&CutFin&BeforeFin).
pose proof(Past pre Pr On ltac:(lia))as Earlier.
pose proof(YhYE input ctxt s0 k lower sys head pre x bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb D Mstart Root(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))Ax)U P ltac:(rewrite Run;exact Time)PL B80 AfterLog ltac:(lia)BA ltac:(lia)SP Nib(YjX input ctxt s0 k sys _ head D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))KeyOrderX(proj1 Fences) (proj2 Fences)Fit LogLow Addr FrameFin BeforeFin(conj Ix Ox)Lx Cx Earlier ReadX(ClearX T)LogsX y)as Create.
assert(RetSites:YhYY head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y).
{ destruct(Yg9s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x start(Y35 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre)x FrameFin(conj(proj1(proj2(proj2 Earlier))) (proj1(proj2(proj2(proj2 Earlier)))))) (YtZ start pre x FrameFin BeforeFin(proj1(proj2 Earlier))))as(J&Links).
exact(YhYq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y ReadX(YRL x bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)Links(YhYr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start kb x y Create)). }
destruct Orig as(z0&z&Pz0&Oz0&IterZ&Oz&_&ZFrame&ZTime&_).
pose proof(Qbp.prefix_next head z0 z Pz0 Oz0 IterZ)as Pz.
destruct(Past z Pz Oz ltac:(lia))as(SepZ&BankZ&_).
pose proof(YtZ start pre x FrameFin BeforeFin(proj1(proj2 Earlier)))as SelX.
destruct(Yg9U head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y(path_mapped _ _ _ _ Mh Ax)Sx Lx Fit B80 AfterLog LogLow Addr(proj1 Fences)(proj2 Fences)(conj Ix Ox)Done R(Yg9l head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start pre x y FrameFin SelX Sx(proj1(proj1 Ox))Lx(proj1 Earlier) (YhYb head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y z Pz Oz ZFrame ZTime SepZ BankZ RetSites)))as((Gy&_) & [Stop|Ay]).
{ contradiction. }
split;[|exact Gy].
exact(YgWo start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y(path_mapped _ _ _ _ Mh Ax)(conj Ix Ox)Lx Fit B80 AfterLog LogLow Addr Done R Go(proj1 Fences)(proj2 Fences) (ex_intro _ pre(conj FrameFin(conj BeforeFin Earlier))) (proj1 Ay)Cx(YhY9 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y ReadX(ClearX T)Create)).
- intros x y op Hit Fetch RunD TimeD Origin No SnapshotX Cx(Ix&Ox) (Sx&Lx).
assert(LocalXY:LocalDispatch x y).
{ split.
- exact(YgxX start head x y lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)LeEdge ltac:(lia)Origin Past Credit).
- destruct Origin as(pre&next&Pr&On&Iter&OnNext&_&FrameY&ClockY&_).
exact(YpY bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock next)y FrameY(proj2(proj2(Past next(Qbp.prefix_next head pre next Pr On Iter)OnNext ltac:(lia))))). }
exact(FullDispatch x y op Hit Fetch No RunD ltac:(lia)Ix Sx Ox Lx LocalXY SnapshotX). }
  assert(ByCut:YhD5 start head bs pl rows n bo arr tx log buf msg fence first packet address(fun z=>YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ Snapshot z)lower).
{ intros edge LeEdge Past Credit;split.
2:{ intro Snap.
assert(OrderX:Yaj bs tx).
{ pose proof(proj1 Joint)as(hpX&_&_&_&_&_&LimX&BtX&TfX&FmX&MfX&FhX&_).
split;[apply Yk3|];lia. }
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
pose proof(YxD input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local)as Digits.
assert(L0:Live head).
{ destruct(Packets child)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
destruct(YhWJ input ctxt s0 k lower beacon sys fin rv after launch launched head endrun ret child bs pl rows n bo arr tx log buf msg fence first packet stop address D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group Local PL B80 AfterLog ltac:(lia) (proj2 Fences)L0)as(kb&Kpl&Stable&_).
pose proof(proj2(YhIS input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local))as InputFloor.
  assert(BothSteps:YhEN start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)YhDs/\ YhD7 bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first YhDs head edge).
{ refine(YhQ5 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address edge input ctxt s0 k sys lower D eq_refl Mstart Mh U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)SP Nib(YjX input ctxt s0 k sys _ head D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))PL B80 AfterLog LogEnd BA ltac:(lia)KeyGap Addr ltac:(lia)Len OrderX Fit LogLow(proj1 Fences) (proj2 Fences)LeEdge InputFloor Past Credit(match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_).
intros z Pz Onz Tz;destruct(Snap z Pz Onz Tz)as(Gz&ReadZ&GoodZ&KeysZ).
refine(conj Gz(conj(Past z Pz Onz Tz)(conj ReadZ(conj _(conj(Credit z Pz Onz Tz)(conj GoodZ KeysZ)))))).
exact(Qcc.Yme start z Yce lower Mstart(Qaw.Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen(Qcj.Yck head z Pz))ltac:(lia)). }
destruct BothSteps as(PacketStep&Reads).
pose proof(YhEO start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower cell dir floor packet stop D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)SP Nib LogEnd BA ltac:(lia)KeyGap B80 AfterLog eq_refl(proj1 Fences) (proj2 Fences)LeEdge Past Credit Snap PL PacketStep)as Post255.
assert(Packet84:YhEK start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)YhDM).
{ refine(YhZV start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower cell dir floor packet stop D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)SP Nib ltac:(lia)BA ltac:(lia)KeyGap B80 AfterLog Addr ltac:(lia)Len LeEdge Past Credit _ PL Post255).
intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&Pack&KeysX).
refine(conj Gx(conj Targets(conj Pack(conj _ KeysX)))).
intro Tick.
refine(YhY3 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb(clock x-1)input ctxt s0 k sys lower Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib ltac:(lia)BA ltac:(lia)OrderX Len ltac:(lia) (match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_(proj1 Fences) (proj2 Fences)Fit B80 AfterLog LogLow Addr x Pr On ltac:(lia)).
intros z Pz Onz Tz;destruct(Snap z Pz Onz ltac:(lia))as(Gz&ReadZ&GoodZ&kbZ&_&KeyZ&Cz).
pose proof(Qcj.Yck head z Pz)as LoopZ.
rewrite(Stable _ _ LoopZ)in KeyZ;injection KeyZ as<-.
refine(conj Cz(conj Gz(conj GoodZ(conj(Past z Pz Onz ltac:(lia)) (conj ReadZ _))))).
split;[|exact(conj(Credit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qcc.Yme start z Yce lower Mstart(Qaw.Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen LoopZ)ltac:(lia)). }
clear kb Kpl Stable.
assert(PacketsAt:YhD2 start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
{ pose proof(YhYW start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)Sponge B80 AfterLog LeEdge Past Credit ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&KeysX);exact(conj(proj2(proj1(proj2 Gx)))KeysX)) (proj1(proj2(proj2(proj1 Pair))))Packet84)as PacketRest.
refine(YhEL start head edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)input ctxt s0 k sys lower D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)Sponge B80 AfterLog LeEdge Past Credit _ PacketRest).
intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&kb&_&_&Layout).
exact(conj(proj2(proj1(proj2 Gx))) (conj Targets(ex_intro _ kb Layout))). }
split;[exact PacketsAt|].
pose proof(YhYt start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)lower input ctxt s0 k sys edge D eq_refl Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)U P AfterLog B80 KeyGap Sponge LeEdge Past Credit(fun x Pr On Lt=>proj1(proj2(proj2(Snap x Pr On Lt))))PacketsAt)as WritersAt.
pose proof(YhDu input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)B80 AfterLog SP Nib PL LogEnd BA ltac:(lia)eq_refl(proj1 Fences) (proj2 Fences) (fun y Pr On T=>proj2(PathAt edge LeEdge WritersAt y Pr On T))LeEdge Past Credit Snap Reads)as Read255.
pose proof(YhDr input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)B80 AfterLog SP Nib PL ltac:(lia)BA ltac:(lia)Addr ltac:(lia)Len KeyGap LeEdge Past Credit ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&KeysX);exact(conj Gx(conj Targets KeysX)))Read255)as Read85.
pose proof(YhDo input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)B80 AfterLog SP Nib PL ltac:(lia)BA ltac:(lia)KeyGap LeEdge Past Credit ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&KeysX);exact(conj Gx(conj Targets KeysX)))Read85)as Read84.
pose proof(YhDO input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)B80 AfterLog LeEdge Past Credit ltac:(intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_&kb&_&_&Layout);exact(conj(proj2(proj1(proj2 Gx))) (ex_intro _ kb Layout)))Read84)as ReadRest.
refine(YhD9 input ctxt s0 k sys head lower edge bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)Sponge OrderX LeEdge Past Credit _ ReadRest).
intros x Pr On Lt;destruct(Snap x Pr On Lt)as(Gx&Targets&_).
exact(conj(proj2(proj1(proj2 Gx)))Targets). }
intros z Pr On Lt.
destruct(proj1(PrefixReady edge LeEdge Past Credit)z Pr On Lt)as(Gz&Sn&_).
exact(conj Gz Sn). }
assert(Paid:Funded).
{
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hp&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
assert(MsgLow:w2n msg+176<=scratchStart).
{ destruct(proj1 Joint)as(h&o&f&w&_&_&Cap&_&_&_&MF&FH&_).
change(w2n h<=scratchStart)in Cap;lia. }
pose proof(proj1 Joint)as(hpX&_&_&_&_&_&LimX&BtX&TfX&FmX&MfX&FhX&_).
assert(DispatchOrder:Yaj bs tx)by(split;[apply Yk3|];lia).
pose proof(YhD6 start head bs pl rows n bo arr tx log buf msg fence first packet address(fun z=>YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower cell dir floor stop(fun z Data=>Data)ByCut)as PaidCut.
pose proof(YhCy start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(fun z=>YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower input ctxt s0 k sys D eq_refl Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)PL B80 AfterLog SP KeyGap DispatchOrder ltac:(intros z(Gz&ReadZ&LogZ&keyZ&_&_&LayoutZ);exact(conj Gz(conj ReadZ(conj LogZ(ex_intro _ keyZ LayoutZ)))))PaidCut)as LaunchSteps.
pose proof(Yh89 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(fun z=>YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower input ctxt s0 k sys D eq_refl Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)PL B80 AfterLog SP DispatchOrder ltac:(intros z(Gz&ReadZ&LogZ&keyZ&_&_&LayoutZ);exact(conj Gz(conj ReadZ(conj LogZ(ex_intro _ keyZ LayoutZ)))))LaunchSteps)as WriterSteps.
pose proof(Yh86 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(fun z=>YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower input ctxt s0 k sys D eq_refl Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)PL B80 AfterLog ltac:(lia)BA ltac:(lia)SP Nib DispatchOrder Fit LogLow Addr(proj1 Fences)(proj2 Fences) (fun z Data=>conj(proj1 Data)(conj(proj1(proj2 Data))(proj1(proj2(proj2 Data)))))WriterSteps)as CleanupSteps.
pose proof(Yh7A start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address(fun z=>YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\ dispatch_snapshot start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)z)lower Fit MsgLow B80 AfterLog LogLow Addr(fun z Pr Data=>conj(path_mapped _ _ _ _ Mstart(reached_trans _ _ _ _ _ _ Seen(Qcj.Yck head z Pr))) (conj(proj1 Data)(proj1(proj2(proj2 Data)))))CleanupSteps)as StoreSteps.
refine(Yh74 start head bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)_ lower input ctxt s0 k sys D eq_refl Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))ltac:(rewrite Run;exact Time)SP Nib PL B80 KeyGap AfterLog ltac:(lia)BA U P _ StoreSteps).
intros z(Gz&Readable&_&Layout).
split;[exact(proj1(proj2 Readable))|split;[|exact Layout]].
exists cell,dir,floor,packet,stop;split;[exact Gz|lia]. }
assert(Resolve:(forall x y,reached driver head Ybo x ->Ya x(strlit "done")(n2w 1) ->evaluate(Ybo,x)=(None,y) ->lower<=clock y ->Yeum head x y ->~Yev3 x ->Inv x ->Ycs x ->driver_orders bs pl bo msg tx head x ->Live x ->(Funded ->YhYY head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y) ->Yg9T head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y)).
{ intros x y Ax Done R TimeY Origin Other Ix Sx Ox Lx SnapshotAt.
destruct(Coupled(or_intror Paid))as(Pack&_).
pose proof(PathAt lower(N.le_refl _)Pack)as Prefixes.
pose proof Origin as(pre&Prefix&On&Frame&Cl&CutX).
destruct(Prefixes pre Prefix On(N.le_trans _ _ _ TimeY Cl))as(Sep&Bank).
pose proof(YtZ start pre x Frame CutX Bank)as Selected.
exact(Yg9l head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start pre x y Frame Selected Sx(proj1(proj1 Ox))Lx Sep(YhYZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y endrun ret lower(proj1 Mh)Drive Ax Done R TimeH Prefixes(SnapshotAt Paid))). }
assert(Ready:Funded ->((forall x,reached driver head Yz x ->Snapshot x) /\ (forall z,Qbp.driver_prefix head z ->Yam Yap z=true ->YbG head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z/\Live z)) /\ (forall x y,reached driver head Yz x ->evaluate(Yz,x)=(None,y) ->Ycs y/\Live y)).
{ intro Steps;destruct(FundedPast Steps)as(Past&Credit).
exact(proj2(PrefixReady lower(N.le_refl _)Past Credit)eq_refl). }
assert(Complete:forall x y(op:word 8),reached driver head Yz x ->eval x Yar=Some(ValWord(w2w op)) ->~Ye6 x op ->evaluate(Yz,x)=(None,y) ->lower<=clock y ->Inv x ->Ycs x ->driver_orders bs pl bo msg tx head x ->Live x -> (Inv y/\driver_orders bs pl bo msg tx head y) /\Ycs y/\(~YeuU x ->Live y)).
{ intros x y op Hit Fetch No RunD TimeD Ix Sx Ox Lx.
split;[exact(FullDispatch x y op Hit Fetch No RunD TimeD Ix Sx Ox Lx(FullLocal x y Hit RunD Paid) (proj1(proj1(Ready Paid))x Hit))|].
destruct(proj2(Ready Paid)x y Hit RunD)as(Sy&Ly);exact(conj Sy(fun _=>Ly)). }
destruct(Restore(fun x y Ax Done R TimeY Origin Other Ix Sx Ox Lx=>Yg9U head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x y(path_mapped _ _ _ _ Mh Ax)Sx Lx Fit B80 AfterLog LogLow Addr(proj1 Fences)(proj2 Fences)(conj Ix Ox)Done R(Resolve x y Ax Done R TimeY Origin Other Ix Sx Ox Lx(fun Steps=>YhYs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start x y(proj2(proj1(Ready Steps))))))Complete)as(EndInv&Pub& (Order&Fields) &Early&Observed&Returned).
split;[exact Early|split].
{ intros h z r SeenH CallH.
assert(h=head)by exact(YYb sys h head(proj1 Msys)SeenH(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))).
subst h;rewrite Drive in CallH;injection CallH as _<-;exact Observed. }
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo)as ArrBufPrep.
pose proof Prior as(_& (iP&hP&kP&jP&hdP&tP&_&_&_&_&_&_&_&BAP&_) &_).
pose proof(JournalBound log Journal)as EnvLogPrep.
pose proof(Yhgp input ctxt s0 k beacon sys fin lower bs pl rows n bo arr cell rv after msg tx log buf floor tab D Beacon First EntryFrame U P Time Run Pair Cell At Msg Warm Journal Geo Sponge ltac:(pose proof Prior as((_&PLow&PL&_) &_);lia)KeyGap ltac:(lia) (YyX _ _ _ _ _ _ Empty InitBand)BandSnap)as PrepBand.
assert(Below:w2n buf<=scratchStart).
{ destruct Group as(h&os&fs&ws&_&_&Max&_&TxEnd&Gap&MsgEnd&FEnd&_).
change(w2n h<=scratchStart)in Max;pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo);lia. }
assert(Tlaunch:lower<=clock launch)by(pose proof(Y34 _ _ _ _ Head);pose proof(evaluate_clock _ _ _ _ Drive);lia).
destruct(FundedPast Paid)as(ScanPast&ScanCredit).
pose proof(proj1(PrefixReady lower(N.le_refl _)ScanPast ScanCredit))as ScanReady.
assert(BandReady:YgA head bs tab ->Ye3 head bs(YCW buf) ->YpH head endrun bs tab log buf/\Ye3 endrun bs(YCW buf)).
{ intros Em Snap.
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo)as ArrBuf.
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo)as BufTx.
pose proof Prior as(_& (i0&h0&k0&j0&hd0&t0&_&_&_&_&_&_&_&BA&_) &_).
pose proof(JournalBound log Journal)as EnvLog.
assert(BsLow:88<=w2n bs)by(pose proof Prior as((_&PLow&PL&_) &_);lia).
pose proof(Yhcd head bs tx msg fence first _ buf HeadGroup Orders ltac:(pose proof Em as(_&_&Bt&Tk);lia)ltac:(lia)ltac:(lia)Snap)as Extra.
apply(YhgB head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab endrun ret lower Mh Drive TimeH Fit BsLow ltac:(lia)ltac:(lia)ltac:(lia)AfterLog Addr Em Extra).
- intros x Pr On Lt;exact(proj2(proj1(Ready Paid))x Pr On).
- intros x y Pr On Step Again Lt Ix.
pose proof(evaluate_clock _ _ _ _ Step)as Txy;change(clock y<=clock x-1)in Txy.
destruct(ScanPast x Pr On ltac:(lia))as(_&_&JointX).
destruct JointX as(_& (ev&rec&_&_&Fr&Bound&Gap&St&_) &_).
assert(Plx:Ycs x)by(exists ev,rec;exact(conj Fr(conj Bound(conj Gap St)))).
destruct(Yfo x On)as(w&Enter&Pos&Cl).
pose proof(Qcj.Yck head x Pr)as Loop.
pose proof(reached_child _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Seen Loop) (while_body_run _ _ _ w Enter Pos Cl))as Inside.
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as InDriver.
pose proof(YxD input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local)as DigitsBand.
destruct(Y4W input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local)as(_&KeyFloorBand).
pose proof Pair as((_&_&PLBand&_) &_).
assert(FundingBand:YvN start head x lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
{ exists lower,x;split;[lia|split;[exact Pr|split;[exact On|split;[lia|exact(conj eq_refl(conj ScanPast ScanCredit))]]]]. }
destruct(ScanReady x Pr On ltac:(lia))as((_& (WarmX&FieldsX) &_) & (ReadBandX&GoodLogX&kbX&LowX&KeyX&LayoutX) &_).
destruct(ScanPast x Pr On ltac:(lia))as(SepX&BankX&LiveX).
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&NibBand&SPBand&LocalPl&_).
unfold Ya in LocalPl,Local;rewrite Local in LocalPl;injection LocalPl as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
pose proof(proj1(ScanReady y(Qbp.prefix_next _ _ _ Pr On Step)Again Lt))as PostBand.
destruct(proj1(proj1 PostBand))as(stopB&_&_&_&HpB&AlB&LimB&_).
destruct(ScanPast y(Qbp.prefix_next _ _ _ Pr On Step)Again Lt)as(_&_&JointY).
destruct JointY as(_& (evY&recY&_&_&FrY&BoundY&GapY&StY&_) &_).
assert(Ply:Ycs y)by(exists evY,recY;exact(conj FrY(conj BoundY(conj GapY StY)))).
destruct(proj2(proj1(Ready Paid))x Pr On)as(GxBand&LiveBand).
assert(OrderBand:Yaj bs tx)by(pose proof(proj1(proj1 GxBand))as(hpX&_&_&_&_&_&MaxBand&LimX&BtX&TfX&FmX&MfX&FhX&_);split;[apply Yk3|];lia).
assert(SafeBand:Yya x msg).
{ assert(L0:Live head).
{ destruct(Packets child)as(prior&R&Fl&_);exists prior;exact(conj R Fl). }
destruct(YhWJ input ctxt s0 k lower beacon sys fin rv after launch launched head endrun ret child bs pl rows n bo arr tx log buf msg fence first packet stop address D U P Beacon First EntryFrame Time Run At Visit Call Head Drive Active Quiet Group Local PLBand B80 AfterLog ltac:(lia) (proj2 Fences)L0)as(kb0&Kpl&Stable&_).
rewrite(Stable _ _ Loop)in KeyX;injection KeyX as<-.
refine(YhY3 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb0(clock x-1)input ctxt s0 k sys lower Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart DigitsBand PLBand SPBand Kpl NibBand ltac:(lia)BA ltac:(lia)OrderBand Len ltac:(lia) (match Meter with ex_intro _ depth Hdepth=>ex_intro _ depth(proj1 Hdepth)end)_(proj1 Fences) (proj2 Fences)Fit B80 AfterLog LogLow Addr x Pr On ltac:(lia)).
intros z Pz Onz Tz;destruct(ScanReady z Pz Onz ltac:(lia))as(Gz& (ReadZ&GoodZ&kbZ&_&KeyZ&Cz) &_).
pose proof(Qcj.Yck head z Pz)as LoopZ.
rewrite(Stable _ _ LoopZ)in KeyZ;injection KeyZ as<-.
refine(conj Cz(conj Gz(conj GoodZ(conj(ScanPast z Pz Onz ltac:(lia)) (conj ReadZ _))))).
split;[|exact(conj(ScanCredit z Pz Onz ltac:(lia)) (Stable _ _ LoopZ))].
exact(Qcc.Yme start z Yce lower Mstart(Qaw.Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen LoopZ)ltac:(lia)). }
pose proof(Yhfn input ctxt s0 k lower sys head x y bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kbX tab D Mstart Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)PLBand B80 AfterLog ltac:(lia)BA ltac:(lia)SPBand NibBand(YjX input ctxt s0 k sys _ head D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))OrderBand(proj1 Fences) (proj2 Fences)Fit LogLow Addr GxBand LiveBand LayoutX(ScanPast x Pr On ltac:(lia))ReadBandX SafeBand GoodLogX Em ltac:(lia)ltac:(lia) (Yhg4 input ctxt s0 k lower sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kbX tab D Mstart(Qaw.Yaa guestAst _ s0 D)Root U P ltac:(rewrite Run;exact Time)PLBand B80 AfterLog ltac:(lia)BA ltac:(lia)SPBand NibBand(YjX input ctxt s0 k sys _ head D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head)))OrderBand Em BsLow KeyGap ltac:(lia)ltac:(lia)Fit Addr))as FinishBand.
pose proof(YhfS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab x y(path_mapped _ _ _ _ Mh Loop)GxBand LiveBand Ply Fit BsLow ltac:(lia)KeyGap ltac:(lia)ltac:(lia)AfterLog Addr Em(Yhff head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address tab start x y(path_mapped _ _ _ _ Mh Loop)GxBand LiveBand Fit BsLow ltac:(lia)KeyGap ltac:(lia)ltac:(lia)AfterLog Addr(proj1 Fences) (proj2 Fences)Em SepX BankX LiveX ReadBandX FinishBand))as CleanupBand.
pose proof(YhfM input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Mstart(Qaw.Yaa guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver U P ltac:(rewrite Run;exact Time)Sponge(conj WarmX FieldsX)SPBand FundingBand GoodLogX ltac:(lia)ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX ltac:(lia)Em KeyGap ltac:(lia)ltac:(lia)CleanupBand)as NoCreate.
pose proof(Yhek input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Mstart(Qaw.Yaa guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver U P ltac:(rewrite Run;exact Time)Sponge(conj WarmX FieldsX)SPBand FundingBand GoodLogX ltac:(lia)ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX ltac:(lia)Em KeyGap ltac:(lia)ltac:(lia)NoCreate)as NoPaid.
pose proof(YheZ input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Mstart(Qaw.Yaa guestAst _ s0 D)Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver U P ltac:(rewrite Run;exact Time)Sponge(conj WarmX FieldsX)SPBand FundingBand(ex_intro _ stopB(conj HpB(conj AlB LimB)))ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX ltac:(lia)Em KeyGap ltac:(lia)ltac:(lia)NoPaid)as NoQuiet.
pose proof(YheK input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)Sponge(conj WarmX FieldsX)GoodLogX ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX BsLow Em KeyGap ltac:(lia)ltac:(lia)NoQuiet)as NoDestruct.
pose proof(Yhe0 input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)SPBand NibBand(ex_intro _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))) (proj1(ScanReady x Pr On ltac:(lia)))ltac:(lia)BA ltac:(lia)Addr ltac:(lia)Len KeyX LowX PLBand ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX(ScanCredit x Pr On ltac:(lia))Em KeyGap ltac:(lia)ltac:(lia)NoDestruct)as NoSstore.
pose proof(Yhdm input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab cell dir floor packet stop D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)SPBand NibBand(ex_intro _ _(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))) (proj1(ScanReady x Pr On ltac:(lia)))ltac:(lia)BA ltac:(lia)KeyX LowX PLBand ReadBandX ltac:(lia)AfterLog LayoutX SepX BankX LiveX(ScanCredit x Pr On ltac:(lia))Em KeyGap ltac:(lia)ltac:(lia)NoSstore)as NoSload.
pose proof(Yhda input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)Sponge WarmX ltac:(lia)AfterLog LayoutX SepX BankX LiveX(ScanCredit x Pr On ltac:(lia))BsLow Em KeyGap ltac:(lia)ltac:(lia)NoSload)as NoCopy.
pose proof(YhdP input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)Sponge WarmX ltac:(lia)AfterLog LayoutX SepX BankX LiveX BsLow Em KeyGap ltac:(lia)ltac:(lia)NoCopy)as NoBalance.
pose proof(Yhg6 input ctxt s0 k sys lower x y bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kbX head(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P ltac:(rewrite Run;exact Time)Sponge FieldsX ltac:(lia)AfterLog LayoutX SepX BankX LiveX ReadBandX Em KeyGap ltac:(lia)ltac:(lia)NoBalance)as NoSelf.
pose proof(Yhg9 start sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab Mstart(Qaw.Yaa guestAst _ s0 D)U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver ltac:(rewrite Run;exact Time)FundingBand ltac:(lia) (proj1(proj1 GoodLogX))Em ltac:(lia)NoSelf)as NoLogs.
pose proof(YhdF input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab kbX D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit(reached_trans _ _ _ _ _ _ Head InDriver)))U P Cut ltac:(lia)AfterLog FieldsX KeyX LowX PLBand LayoutX SepX BankX LiveX(ScanCredit x Pr On ltac:(lia))Em ltac:(lia)NoLogs)as RestBand.
pose proof(Yhd6 input ctxt s0 k sys head x y lower bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96) (Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab D Mstart U P Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))InDriver ltac:(rewrite Run;exact Time)FundingBand DigitsBand KeyFloorBand PLBand Sponge Plx Em KeyGap ltac:(lia)ltac:(lia)ltac:(left;left;left;right;right;right;right;right;split;reflexivity)ltac:(left;left;apply active_key_region)RestBand)as WritersBand.
exact(Yhd1 input ctxt s0 k head x y bs tx msg fence first(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)tab log buf D Inside(path_mapped _ _ _ _ Mh Loop)Plx Em ltac:(lia)ltac:(lia)ltac:(lia)ltac:(left;left;left;right;right;right;right;right;split;reflexivity)Step Ix WritersBand). }
destruct(YhgF input ctxt s0 k lower sys after tailfin launch launched child head endrun bs tab log buf D U P Root At Child Visit Call Active Quiet Head Tlaunch E ltac:(pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo);destruct Prior as(_& (i0&h0&k0&j0&hd0&t0&_&_&_&_&_&_&_&BA&_) &_);lia)Below(YyX _ _ _ _ _ _ Empty InitBand)PrepBand BandReady)as(KeptBand&RowBand).
pose proof Pair as(_& (idxB&hpB&kbB&jB&hdrB&tabB&_&_&_&_&_&_&_&BAend&_) &_).
destruct(Yhcg sys after tailfin bs pl rows n bo arr tx log buf cell dir floor msg fence first _ env tab Geo BAend(JournalBound log Journal)Room Empty EndInv InitBand KeptBand RowBand)as(K24&Kenv&Slab&Bound&Em).
pose proof(YhS8 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv after tailfin child msg D Out Site U P Time Run Pair Cell At Msg Child)as PM.
assert(LowBo:w2n bo+88<=w2n msg).
{ pose proof Prior as(_& (idx&h&key&j&hdr&t0&_&_&_&_&_&_&_&BA&_) &_).
pose proof(proj1 EndInv)as(_&_&_&_&_&_&_&_&TX&FM&_).
pose proof(system_builder_buffer_bound _ _ _ _ _ _ Geo).
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo);lia. }
assert(K32:memory tailfin(bo+n2w 32)%w=memory after(bo+n2w 32)%w).
{ apply KeptBand;left.
pose proof(JournalBound log Journal).
pose proof(system_builder_buffer_order _ _ _ _ _ _ Geo).
rewrite Yq by(pose proof(w2n_lt msg);lia);lia. }
intros EndScan;split;[|split;[split|exact(PM env ltac:(lia)Kenv)]].
2:{ exact(PM(bo+n2w 24)%w ltac:(rewrite Yq by(pose proof(w2n_lt msg);lia);lia)K24). }
2:{ exact(PM(bo+n2w 32)%w ltac:(rewrite Yq by(pose proof(w2n_lt msg);lia);lia)K32). }
assert(Clear:forall x,Qbp.driver_prefix head x ->Yam Yap x=true ->lower<clock x ->YgxK x packet).
{ apply(YgxN start head bs pl rows n bo arr tx log buf address msg fence first(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop lower);[|exact Len| |].
- destruct(YhWF after head(proj1 Ma)(reached_trans _ _ _ _ _ _ Visit Head))as(post&Prepared).
destruct(Ygzq input ctxt s0 k lower beacon sys fin rv after post launch launched head endrun ret child bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first packet stop D U P Beacon First EntryFrame Time Run At Prepared Visit Call Head Drive Active Quiet Group)as(ws&lo&hi&item&_&_&_&_&Cache&_).
pose proof(proj1 Joint)as(_&_&_&_&_&_&_&BT&TF&FM&_).
exact(YgxL head bs packet ws item Cache ltac:(lia)).
- intros x Pr On Lt;destruct(ScanReady x Pr On Lt)as(Gx& (_&_&kb&_&_&Layout) &_).
exact(conj(path_mapped _ _ _ _ Mh(Qcj.Yck head x Pr)) (conj(proj1(proj1 Gx))(ex_intro _ kb Layout))).
- intros x y Pr On Step Again Lt.
pose proof(evaluate_clock _ _ _ _ Step)as Ck;change(clock y<=clock x-1)in Ck.
destruct(ScanReady x Pr On ltac:(lia))as(Gx&Sx&_).
destruct(ScanReady y(Qbp.prefix_next _ _ _ Pr On Step)Again Lt)as(Gy&Sy&_).
intros ClearX Header NoCache.
destruct Sx as(ReadX&GoodX&kb&Kpl&KeyX&LayoutX).
destruct Sy as(_&_&kb2&_&KeyY&LayoutY).
pose proof(Yao _ _(proj1(proj2(proj2 evm_startup_checks))) (YR,dec_clock x) (YN _ _(proj1 Mh)_ _(Qcj.Yck head x Pr))eq_refl _ _ Step)as StableKey.
change(FLOOKUP(globals y)YeE=FLOOKUP(globals x)YeE)in StableKey.
rewrite StableKey,KeyX in KeyY;injection KeyY as<-.
pose proof(YxD input ctxt s0 k beacon lower pl D U P Beacon ltac:(pose proof(Yas _ _ _ _ First);lia)Local)as Digits.
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof Pair as((_&_&PL&_) & (idx&hpScan&key&j&hdr&tab0&_&_&J&_&_&_&LogEnd&BA&_) &_).
rewrite Journal in J;injection J as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
pose proof(proj1 Joint)as(hpX&_&_&_&_&_&LimX&BtX&TfX&FmX&MfX&FhX&_).
assert(OrderScan:Yaj bs tx)by(split;[apply Yk3|];lia).
refine(YgzO start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb input ctxt s0 k sys lower x y Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit Head))U P ltac:(rewrite Run;exact Time)KeyGap D eq_refl Seen Mh Mstart Digits PL SP Kpl Nib LogEnd BA ltac:(lia)OrderScan Len Fit B80 AfterLog Addr Pr On Step Again _ LayoutY(ScanPast y(Qbp.prefix_next _ _ _ Pr On Step)Again Lt)LogLow(proj1 Fences)(proj2 Fences)ltac:(lia)ScanPast ScanCredit Gy ClearX NoCache).
refine(conj LayoutX(conj Gx(conj GoodX(conj(ScanPast x Pr On ltac:(lia))(conj ReadX(conj _(conj(ScanCredit x Pr On ltac:(lia))KeyX))))))).
exact(Qcc.Yme start x Yce lower Mstart(Qaw.Yaa guestAst _ s0 D)U P eq_refl(reached_trans _ _ _ _ _ _ Seen(Qcj.Yck head x Pr))ltac:(lia)). }
assert(BothExit:Yh32 tailfin bs pl rows n bo arr tx log buf msg fence first packet/\ exists ep fin0,mapped ep/\Yh3Q bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(cache_safe_row tailfin)ep(w2n packet+96) /\ evaluate(YoO,ep)=(None,fin0) /\Yj tailfin=Yj fin0).
{ apply(Yh3U start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address endrun tailfin ret lower Mh Drive E TimeH Fit B80 AfterLog LogLow Addr);[|intros x Pr On Lt ws item C b0 len(Seg&_);exact(Clear x Pr On Lt ws item C b0 len Seg)].
intros x Pr On Lt;destruct(FundedPast Paid)as(Past&Credit).
destruct(proj1(PrefixReady lower(N.le_refl _)Past Credit)x Pr On Lt)as(Gx& (_&_&kb&_&_&Layout) &_).
exact(conj Gx(conj(proj2(proj2(proj1(Ready Paid))x Pr On))(ex_intro _ kb Layout))). }
destruct BothExit as(ExitCache&Selected).
destruct(Build Selected EndInv Pub(conj(conj(or_intror Slab)(conj Bound Em))Order)Fields)as(b&final&hp&outer&sources&R&Done&Frame&Dir&Nil&SafeRows&Close).
destruct(Yh4U input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Time Run Pair Cell)as(a2&f2&c2&b2&p2&A2&T2&B2&O2&D2&E2&K2&G2).
destruct(Yh4X sys after tailfin before a2 f2 b2 child c2 packet p2(proj1 Msys)At Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(DomPub&BytePub&KeepPub&KeysPub).
assert(ExitIndex:YcB tailfin bs).
{ apply(Yhgq head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address endrun tailfin ret lower Mh Drive E TimeH Fit B80 AfterLog LogLow Addr).
intros x Pr On Lt.
exact(conj(proj1(ScanReady x Pr On Lt))(conj(proj2(proj2(proj1(Ready Paid))x Pr On))(proj2(proj2(ScanPast x Pr On Lt))))). }
pose proof(Yhgr tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop(proj1 EndInv) (proj1(proj2(proj1 Prior))) (system_builder_buffer_bound _ _ _ _ _ _ Geo)Fit Len DomPub BytePub KeepPub KeysPub ExitIndex)as AtBuilder.
refine(Close _ _).
2:{ intros u0 last0 val0 Rm Rv;exact(EndScan before u0 last0 val0 Tail Rm Rv). }
pose proof(Yh33 tailfin before bs pl rows n bo arr tx log buf msg fence first packet stop dir(proj1 EndInv) (proj1(proj2(proj1 Prior))) (system_builder_buffer_bound _ _ _ _ _ _ Geo)Fit Len DomPub BytePub KeepPub KeysPub(Yh34 sys after tailfin before child Msys At Child Tail)ExitCache)as SeedData.
split;[left;left;reflexivity|].
split;[exact(Yh2w before b bs pl tx msg fence first _ Frame SeedData)|].
intros Registered.
split;[exact(YhZa tailfin before b bs pl rows n bo arr tx log buf msg fence first packet sources ExitCache SafeRows(proj1(proj2(proj1 Prior)))ltac:(pose proof(proj1 EndInv)as(h0&_&_&_&_&_&_&Bt&Tf&Fm&_);lia)ltac:(pose proof(w2n_lt stop);lia)DomPub BytePub KeepPub(Yh34 sys after tailfin before child Msys At Child Tail)Frame)|].
intros mid Mid Loop Good.
intros u X Hit State Headers LoopU Workspace Cache ScanKB ScanIx.
assert(Here:reached sys_body sys YaY before).
{ eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_left_run]. }
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Here(reached_trans _ _ _ _ _ _ R Mid)))as ToMid.
destruct(proj1(proj1 State))as(Y&_&_&_&SourcePeers&Prot).
destruct(Ymg input ctxt s0 k beacon lower D U P ltac:(pose proof(Yas _ _ _ _ First);lia)Beacon)as(payload&hdr0&out0&cnt&_&Nib&SP&LocalPl&_).
pose proof Local as Lpl;unfold Ya in LocalPl,Lpl;rewrite Lpl in LocalPl;injection LocalPl as<-.
pose proof(YetH sys bo arr pl rows n bs cell Pair)as((_&_&PL&_) & (idx2&h2&key2&j2&hdr2&tab2&_&_&J2&_&_&_&EndLog&BA&_) &_).
rewrite Journal in J2;injection J2 as<-.
pose proof(system_builder_floor _ _ _ _ _ _ Geo).
destruct(YeN1 start mid u(proj1 Mstart)ToMid Hit)as(call0&addr0&slot0&_&_&_&Addr0&_).
destruct Cache as(LowPl&ws&item&W&Data&High).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaf _ _(proj1 decoder_keeps_ws)Ybf mid _ _(YN _ _(proj1 Mstart)_ _ ToMid)ltac:(vm_compute;reflexivity)Hit));exact W. }
pose proof(Yh4Z u ws bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources item LoopU Data World(fun _=>High))as BodyData.
split.
2:{ intros dst val RunIdx Post Wt RowsT.
exact(YhcX input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item val dst D Root(reached_trans _ _ _ _ _ _ Here(reached_trans _ _ _ _ _ _ R(reached_trans _ _ _ _ _ _ Mid Hit)))ltac:(rewrite Run;exact Time)U P Nib SP PL ltac:(lia)ltac:(lia) (system_builder_buffer_order _ _ _ _ _ _ Geo) (system_builder_buffer_bound _ _ _ _ _ _ Geo)ltac:(lia) (system_builder_storage_key _ _ _ _ _ _ Geo) (system_builder_buffer_alignment _ _ _ _ _ _ Geo)Workspace ScanKB(ex_intro _ addr0(conj Addr0(ScanIx addr0 Addr0)))Prot SourcePeers LoopU Headers Data World BodyData RunIdx High Post mid W). }
refine(Yh22 start mid u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(scan_words start pl bo)X sources(proj1 Mstart)ToMid Hit ltac:(change(w2n YG)with 2701132496 in Sp;lia)LoopU Prot _).
exact(Yh28 input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources D Root(reached_trans _ _ _ _ _ _ Here(reached_trans _ _ _ _ _ _ R(reached_trans _ _ _ _ _ _ Mid Hit)))ltac:(rewrite Run;exact Time)U P Nib SP PL ltac:(lia)ltac:(lia) (system_builder_buffer_order _ _ _ _ _ _ Geo) (system_builder_buffer_bound _ _ _ _ _ _ Geo)ltac:(lia) (system_builder_storage_key _ _ _ _ _ _ Geo) (system_builder_storage_key_bound _ _ _ _ _ _ Geo)Workspace ScanKB(ex_intro _ addr0(conj Addr0(ScanIx addr0 Addr0)))Prot SourcePeers LoopU(conj Headers BodyData)).
Qed.
End Qert.
Module Qeru.
Import Classical.
Import Ast HostMemory.
Import QvG QvP Q3p Q38 QY6 QIB Q0x Q2Y Q4k QCB QDX Q37 QJs QkM Q26 QTg Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QkY Q5e QVz Q6d QBb Qxs QBc Q5W Q51 QFu Q5V Q2F Q5s QXz QJ3.
Import Q6r Q6G Q5R Q4z QGI QAi QRa QTV QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH.
Import SourceSemantics.
Import finite_map.
Import QZ7 Q6R Q8B QYL QaBh QaYI Qasc Q53 Qa0Z QZH Qa0x QasV QpE Qaa1 QaYF QaoR.
Import words alignment.
Import QciB Qcj4 Q8k Qcj5 QcjD Qcnt Qcnu.
Import Base.
Import Qb8U QVC Qchz Qcqg QaiF Q9v Qazy Qazz Q5r QgI QtU QQf Qb1F QcYc QcYd QZg Qcoi QNI Qceo Qcep Qq1 QqG Q6T Qcfd Qcfc Qcfb QcfT QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl QcWv Q60 QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QcYI QcYv Q7R QcZT QYX QcYH Qwz QbES QbBM QbBJ QbBL Q8R QbR5 QQi QZE Q8x QbBr QbBs QbBu QbBz QVF QbR0 QbR1 QbR2 QbR3 QbR4 QPT QAa Q4J Q17 Q0u QHK QyN Q8y QdH QoT Qpy QMs QKr QCO Qsx Qhj Qem QSF Qf0 QmZ MessageFields QG2 QHj QR7 QV0 QBh QXc Qar1 QIY Q4G QAw Qww QP5 QEx QwK Q8G QA1 QbOs Qbgz Qbse Qbst QE1 QbRq Q5Q QUa QXY Qwa QOD QzZ QfF QUk Qr7 QcZW Qbsv Qbsg Qbh0 Q9a QbjE QbS4 QPW Q9o Qbsu Qbsh QcX0 Qbh1 QcQv Q9b Q7X QhV QpI QyS Qb5y Q9X Q9y Qb5z Qb60 Qgk Qjc Q2V.
Import QRp QUo Qlc RunInvCont QLM QhA QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QBR QFE QKJ QLB QEr RmdEffect ShaEffect QPe QJ7 QOR QDq QJf Qke Qkm Qwr QD2 QME QC5 QwW Qmz FirstDirectRows QnC Qhl QEH QTA QjJ QRY QSu QcK Qdx Qby QbM Qum QF4 SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2 QJ0 LinDom LinRel QFt QP2 SiteTracker QbRO QRk QhD Q7l QbRy QPP QQh Qow Quj QbX QCu QtL Qkz QVW QF7 Qadj QeG Qqb QaMp QAJ QCJ QzL QbLt QcZX Qup Qap Qvj Qgp Q2X QAv Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qkh QfW Qfp Ql5 QoP Qjv BBPc BBJump BBSwap Qee Qj5 Qgr Qsm Qgs QoX QmN QS7 QcoA QcoB QrQ QcoD QcoE FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4 QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol BBCopy QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG QLe Q4Z Q7Y.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import QbYN QcCt Qc3z QSB Q9n QJc QqO QuY QcII QXX QcIL QcIP Q6K Qc3y QkV Qh5 QbL Q5d QUh Qcpk Qcpl QYj QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW QaX QhI Qb8 QfS Qbe QCf QiF Qnj Qha QgV Qkb QiP QKL QXL QX6 QYm QM4 QYB QYO QbY QaI Qd5 QaQ QED QiN QH7 Qt5 QNq QWZ QYJ QUL QPq QWm Q0D Q0M Qyj Qqh QQb Qchn QJK QaH QKn Qcpr QXq QPz QcqK Qsj Q7r QcvS Qctd QcJ QC6 Q5P QcvM Q1J.
Import panProps.
Import QBZ QWk QmO QEc QWc QmH QlO QVm QUK QV2 QJ9 QVt QWD Q7m QTJ Q2B Q2O QdO QciA Qcj6 Qcng Qac Qcnr Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N QlT Q4x Qti Qq5 Q9B Q0C Qa9 Qas QeN QT QH9 Qai QJ Qab QpH QqH QBj QGa QQj QBs QN Qat QG QAW QfA Q69 Qag Qaf QY Qah QQ QaT QDm QM1 QtP QPv QUQ QKs QTs Qcnv.
Import Qcnw QY9 Qco0 Qcnc Qc6C Qcnd Qcnf Qaw Qd0o Qd0p Qd0s QUM QTO QcvZ Qhv Qcqh Qq2 QSa QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutExtTarget.
Import QI9.OpusSystemCutEntry.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T QaT QciE QaP Q5S QgQ Qbp QciI Qcfd Qcfc QcfT Qac QBs QeN Qti Q2N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import QQf QciK Qas QT Qaw Qa3 Qah QaI QQ QbF QaH Qai Qaf QJ Qab Qcid Qcim QM1 QC6 QGa QDm QcJ Qi4 QcG QbL QfF QY QN Qat QG Qa2 Qt5 QSa QfA Qcnv QY9 Q7r QcjD QTJ Q3k QpH QcjL QcjR QcjS Qc9j QcjW QcjM QcjP QcjJ QtP QlT QBj Qcjd Qcjc QR3 Qyp QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta Qctb QaX Qb8 Qcja Qctc Qctd QcvT QcvS Qco3 Qcpr QKn Qd0s QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import Qd1b.OpusSystemCutAreaPublication.
Import Qd1c.OpusSystemCutLaterReady.
Import Qd1d.OpusSystemCutHistoryDriverTables.
Import Qd1d.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Import QfS.
Import Qd1d.OpusSystemCutFirstScan.
Import Qd1d.OpusSystemCutFirstSeed.
Import Qd1d.OpusSystemCutFirstMark.
Import QI9.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdJ8 QdJ9 QdJA.
  Import Qerh Qeri Qere Qerd Qer1.
Import Qern Qert Qer8 QcIL Qc3z QbYN QH7 Q9n QcCt QbL QUh.
Theorem Ymox input ctxt s0 k b h args sys low:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(low+1) ->YB QG.entry_call start(low+1) ->YbI start(low+1) ->Yfe start(low+1+1) ->let lower:=low+1+1 in reached QG.entry_call start YaM b ->QUh.history_cache_origin b h args ->Yvc args h sys ->reached QG.entry_call start body sys ->lower<=clock sys ->YCG sys.
Proof.
intros D start U0 P0 Seeds Txs lower Rb Origin Entry Root1 Time.
destruct(Ycd QG.entry_call start(low+1)U0 P0)as(U&P).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yaa _ _ _ D)as B.
pose proof Origin as(Hist&_&z0&RunB&Thz&FrameH).
assert(FrameS:Yj sys=Yj h)by(destruct Entry as(vs&fn&ls&rt&_&_& ->);reflexivity).
assert(Th:lower<=clock h)by(destruct Entry as(vs&fn&ls&rt&_&_& ->);change(lower<=clock h-1)in Time;lia).
rename h into hc;rename args into hargs0;rename sys into cur;rename Entry into EntryCur;rename Time into TimeCur.
rewrite(proj2 beacon_call_shape)in RunB.
destruct(Y1P b z0 Yk2(proj1(path_mapped _ _ _ _ M Rb))RunB)as(ls0&rv0&fin0&Done0&Z0&Reach0&EntryB).
assert(Tfin:lower<=clock fin0)by(subst z0;change(clock hc<=clock fin0)in Thz;lia).
set(sys:=set_locals ls0(dec_clock b))in*.
assert(Tfirst:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Done0);lia).
assert(First:reached YaM b body sys).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);eapply reached_trans;[|exact Reach0].
eapply reached_child;[apply reached_root|apply seq_left_run]. }
destruct(Yhnq input ctxt s0 k b sys lower D Rb First Tfirst U P)as(bo&arr&pl&rows&n&bs&ws&Wsn&Pl&Sw&Low&Cat).
assert(Rsys:reached YaM b body sys).
{ rewrite(proj1 beacon_call_shape),(proj2 beacon_call_shape);eapply reached_trans;[|exact Reach0].
eapply reached_child;[apply reached_root|apply seq_left_run]. }
assert(Tsys:lower<=clock sys)by(pose proof(evaluate_clock _ _ _ _ Done0);lia).
assert(Gsys:globals sys=globals b)by reflexivity.
assert(Tb:lower<=clock b)by(pose proof(Yas _ _ _ _ Rsys);lia).
pose proof(reached_trans _ _ _ _ _ _ Rb Rsys)as Root.
destruct(YYp start b lower M B U P Rb Tb)as(before&Rbefore&ToB&BeB&Entry).
pose proof(Yas _ _ _ _ ToB)as Tbb.
destruct(YYO input ctxt s0 k lower D U P before Rbefore ltac:(lia))as(be&hpE&Be&Hp&Room&Digit&Loc).
assert(BeAtB:FLOOKUP(globals b)(strlit "be")=Some(ValWord be))by(rewrite BeB;exact Be).
pose proof(YhS9 input ctxt s0 k b lower bo arr pl rows n bs ws be D U P Rb Tb Cat BeAtB)as RoomB.
pose proof(YgPg Yk2 sys input ctxt s0 k b lower bo arr pl rows n bs ws be D U P Rb Tb Cat BeAtB EntryB Root)as Band.
destruct(Ymow input ctxt s0 k b sys fin0 lower bs pl rows n bo arr ws(be+n2w 32)%w rv0 D Rb Pl EntryB Root U P Tfin Done0 Cat Sw Low Band RoomB(fun j=>Yhgc Yk2 sys j input ctxt s0 k b lower bo arr pl rows n bs ws be D U P Rb Tb Cat BeAtB EntryB Root))as(_&_&Transfer).
pose proof(proj1(Transfer(Ymoq input ctxt s0 k low b sys rv0 fin0 D U0 P0 Seeds Txs Rb EntryB First Root Done0 Tfin)))as L.
assert(Fr:Yj cur=Yj fin0)by(rewrite FrameS,FrameH,Z0;reflexivity).
exists(n2w 0);split;[|exact(conj(N.le_0_l _)(Ymnu fin0 cur 0 Fr L))].
assert(G:globals cur=globals z0)by exact(f_equal(@globals 64 HostMemory.HostMemory)(eq_trans FrameS FrameH)).
rewrite G;rewrite<- (proj2 beacon_call_shape)in RunB.
rewrite(Yao _ _(proj1 checked_index)(YjF,b)(YN _ _(proj1 M)_ _ Rb) (proj1 sys_keeps_index)_ _ RunB).
exact(proj1(YmoZ start b lower M B U P Tb Rb)).
Qed.
End Qeru.
Module Qerv.
Import Classical.
Import Ast HostMemory.
Import QvG QvP Q3p Q38 QY6 QIB Q0x Q2Y Q4k QCB QDX Q37 QJs QkM Q26 QTg Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QkY Q5e QVz Q6d QBb Qxs QBc Q5W Q51 QFu Q5V Q2F Q5s QXz QJ3.
Import Q6r Q6G Q5R Q4z QGI QAi QRa QTV QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH.
Import SourceSemantics.
Import finite_map.
Import QZ7 Q6R Q8B QYL QaBh QaYI Qasc Q53 Qa0Z QZH Qa0x QasV QpE Qaa1 QaYF QaoR.
Import words alignment.
Import QciB Qcj4 Q8k Qcj5 QcjD Qcnt Qcnu.
Import Base.
Import Qb8U QVC Qchz Qcqg QaiF Q9v Qazy Qazz Q5r QgI QtU QQf Qb1F QcYc QcYd QZg Qcoi QNI Qceo Qcep Qq1 QqG Q6T Qcfd Qcfc Qcfb QcfT QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl QcWv Q60 QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QcYI QcYv Q7R QcZT QYX QcYH Qwz QbES QbBM QbBJ QbBL Q8R QbR5 QQi QZE Q8x QbBr QbBs QbBu QbBz QVF QbR0 QbR1 QbR2 QbR3 QbR4 QPT QAa Q4J Q17 Q0u QHK QyN Q8y QdH QoT Qpy QMs QKr QCO Qsx Qhj Qem QSF Qf0 QmZ MessageFields QG2 QHj QR7 QV0 QBh QXc Qar1 QIY Q4G QAw Qww QP5 QEx QwK Q8G QA1 QbOs Qbgz Qbse Qbst QE1 QbRq Q5Q QUa QXY Qwa QOD QzZ QfF QUk Qr7 QcZW Qbsv Qbsg Qbh0 Q9a QbjE QbS4 QPW Q9o Qbsu Qbsh QcX0 Qbh1 QcQv Q9b Q7X QhV QpI QyS Qb5y Q9X Q9y Qb5z Qb60 Qgk Qjc Q2V.
Import QRp QUo Qlc RunInvCont QLM QhA QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtV QtT QOF QNV QOp QOL QxR QeQ QBR QFE QKJ QLB QEr RmdEffect ShaEffect QPe QJ7 QOR QDq QJf Qke Qkm Qwr QD2 QME QC5 QwW Qmz FirstDirectRows QnC Qhl QEH QTA QjJ QRY QSu QcK Qdx Qby QbM Qum QF4 SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2 Qf9 QJ0 LinDom LinRel QFt QP2 SiteTracker QbRO QRk QhD Q7l QbRy QPP QQh Qow Quj QbX QCu QtL Qkz QVW QF7 Qadj QeG Qqb QaMp QAJ QCJ QzL QbLt QcZX Qup Qap Qvj Qgp Q2X QAv Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qkh QfW Qfp Ql5 QoP Qjv BBPc BBJump BBSwap Qee Qj5 Qgr Qsm Qgs QoX QmN QS7 QcoA QcoB QrQ QcoD QcoE FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4 QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol BBCopy QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG Q4Z Q7Y.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3z QSB QJc QqO QuY QcII QXX QcIL QcIP Q6K Qc3y QkV Qh5 Q5d QUh Qcpk Qcpl QYj QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW Qhy QaX QhI Qb8 QfS Qbe QCf QiF Qnj Qha QgV Qkb QiP QKL QXL QX6 QYm QM4 QYB QYO QbY QaI Qd5 QaQ QED QiN Qt5 QNq QWZ QYJ QUL QPq QWm Q0D Q0M Qyj Qqh QQb Qchn QJK QaH QKn Qcpr QXq QPz QcqK Qsj Q7r QcvS Qctd QcI4 QcJ QC6 Q5P QcvM Q1J.
Import panProps.
Import QBZ QWk QmO QEc QWc QmH QlO QVm QUK QV2 QJ9 QVt QWD Q7m QTJ Q2B Q2O QdO QciA Qcj6 Qcng Qac Qcnr Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N QlT Q4x Qti Qq5 Q9B Q0C Qa9 Qas QeN QT QU QH9 Qai QJ Qab QpH QqH QBj QGa QQj QBs QN Qat QG QAW QfA QbU Q69 Qag Qaf Qah QQ QaT QDm QM1 QtP QPv QUQ QKs QTs Qcnv.
Import Qcnw QY9 Qco0 Qcnc Qc6C Qcnd Qcnf Qaw Qd0o Qd0p Qd0s QUM Q4c Q5j QTO QcvZ Qhv Qcqh Qq2 QSa QkP QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutExtTarget.
Import QI9.OpusSystemCutEntry.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T QaT QciE QaP Q5S QgQ Qbp QciI Qcfd Qcfc QcfT Qac QBs QeN Qti Q2N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import QQf QciK Qas QT QU Qaw Qa3 Qah QaI QQ QbF QaH Qai Qaf QJ Qab Qcid Qcim QM1 QC6 QGa QDm QcJ Qi4 QcG QfF QN Qat QG Qa2 Q5j Qt5 QSa QfA QcI4 QbU QkP Qcnv QY9 Q7r Q4c QcjD QTJ Q3k QpH QcjL QcjR QcjS Qc9j QcjW QcjM QcjP QcjJ QtP QlT QBj Qcjd Qcjc QR3 Qyp QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta Qctb QaX Qb8 Qcja Qctc Qctd QcvT QcvS Qco3 Qcpr QKn Qd0s QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import Qd1b.OpusSystemCutAreaPublication.
Import Qd1c.OpusSystemCutLaterReady.
Import Qd1d.OpusSystemCutHistoryDriverTables.
Import Qd1d.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Import QfS.
Import Qd1d.OpusSystemCutFirstScan.
Import Qd1d.OpusSystemCutFirstSeed.
Import Qd1d.OpusSystemCutFirstMark.
Import QI9.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdJ8 QdJ9 QdJA.
  Import Qerg Qer8 Qer1 Qerh Qeru Qere Qerd.
Lemma Ymoy input ctxt s0 k lower b h args sys inc:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YbI start(lower+1) ->Yfe start(lower+1+1) ->lower+1+1<=clock inc ->reached QG.entry_call start YaM b ->QUh.history_cache_origin b h args ->Yvc args h sys ->reached QG.entry_call start body sys ->reached body sys Yec inc ->FLOOKUP(globals inc)(strlit "bal_index")=Some(ValWord(n2w 0)) /\Yu1 inc 0.
Proof.
intros D start U P Seeds Txs Time Rb Origin Entry Rs Seen.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Rs)as Ms.
pose proof(Yas _ _ _ _ Seen)as Down.
destruct(cut_raised start(lower+1)U P)as(U2&P2).
assert(Late:Ykk body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
assert(Target:exists target,Ya sys(strlit "target")target)by exact(YjaP sys inc _(proj1 Ms)Late).
destruct(YjaN input ctxt s0 k b h args sys(lower+1+1)D U2 P2 Rb Origin Entry Rs ltac:(lia)Target)as(bo&arr&pl&rows&n&bs&cell&Places&State).
destruct Places as(b1&Rb1&Pl&_&_&_&Low&_&KeyLo&_).
pose proof(YeT start b b1(proj1 M)Rb Rb1)as<-.
pose proof State as((Cat&Cache&Link&Seed&Order) &Arch&Addr).
assert(Hist:reached YaM b body sys).
{ destruct Target as(target&Target);destruct(YU1 input ctxt s0 k sys(lower+1)target D Rs Target ltac:(lia)U P)as(b2&B2&Path&_).
pose proof(YeT start b b2(proj1 M)Rb B2)as<-;exact Path. }
destruct(YCe start sys bs arr M(Yaa _ _ _ D)Rs Cache)as(v&prev&hp&H&Al&_).
pose proof(Arch hp H Al)as Archive.
assert(Miss:Yzl sys)by exact(YjAT input ctxt s0 k b sys(lower+1)pl bs D Rb Pl Rs(proj1(proj1 Cat))ltac:(lia)U P Addr).
destruct(Ymox input ctxt s0 k b h args sys lower D U P Seeds Txs Rb Origin Entry Rs ltac:(lia))as(idx&Id&Cap&L).
destruct(Ymoe input ctxt s0 k b sys inc(lower+1)bs pl rows n bo arr cell _ D Rb Pl Hist U P ltac:(lia)Late Cat Cache KeyLo Low Miss Seeds Link Seed Order Archive(w2n idx)L)as(inc2&Seen2&Scan).
pose proof(YCf sys inc inc2(proj1 Ms)Seen Seen2)as<-.
assert(Zero:FLOOKUP(globals sys)(strlit "bal_index")=Some(ValWord(n2w 0))).
{ destruct Origin as(_&_&ret&Call&_&Frame).
destruct Entry as(vs&p&ls&rt&_&_&E).
rewrite E;change(FLOOKUP(globals h)(strlit "bal_index")=Some(ValWord(n2w 0))).
assert(G:globals h=globals ret)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
rewrite G,(Yao _ _(proj1 checked_index)(YjF,b)(YN _ _(proj1 M)_ _ Rb) (proj1 sys_keeps_index)_ _ Call).
exact(proj1(YmoZ start b(lower+1)M(Yaa _ _ _ D)U P ltac:(pose proof(Yas _ _ _ _ Hist);lia)Rb)). }
rewrite Zero in Id;injection Id as<-.
exact(conj(eq_trans(proj2(Yaf _ _(proj1 checked_index)_ _ _ _(proj1 Ms)(proj2 sys_keeps_index)Seen))Zero)Scan).
Qed.
End Qerv.
Module Qerw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QbY Qdo QU QaP QT.
Open Scope N_scope.
Import QPM QnE QazM QjJ QaXK.
Lemma Ymoz {F}(s t:state 64 F):evaluate(Yeb,s)=(None,t) ->exists j,earlier_transactions s t j/\eval t tx_guard=Some(ValWord(n2w 0)).
Proof.
intro Run.
destruct(QazM.while_exit tx_guard YdC s t(fun x y E=>YaiB x y _ E)Run)as(Trace&End).
enough(exists j,earlier_transactions s t j)as(j&H)by(exists j;auto).
clear Run End.
induction Trace as[|w wv r u Trace IH G Pos Time Step Rep];[exists O;constructor|].
destruct IH as(j&Prev).
exists(Datatypes.S j);eapply next_transaction;[exact Prev| |].
- unfold Yam;rewrite G;apply Bool.andb_true_iff;split;apply Bool.negb_true_iff;[unfold bool_decide;destruct(decide _);congruence|apply N.eqb_neq;assumption].
- destruct Rep as[->| ->];[exact Step|exact(False_rect _(YaiB _ _ _ Step))].
Qed.
Lemma Ymp0 {F}(s t:state 64 F)j n:earlier_transactions s t j ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "ntx")(n2w n) ->n<9223372036854775808 ->Ya t(strlit "ntx")(n2w n) /\N.of_nat j<=n.
Proof.
intros P I Ntx Cap;induction P;[split;[exact Ntx|apply N.le_0_l]|].
destruct(IHP I Ntx)as(Name&Bound).
pose proof(YhI(strlit "ntx")YdC 0 eq_refl(dec_clock prior) (n2w n)Name)as B.
rewrite H0,(proj1 WORD_ADD_0)in B.
split;[exact B|].
pose proof(Ycoj prior _ n Bound Cap(YcpU _ _ _ P I)Name)as G.
change Ycof with tx_guard in G.
unfold Yam in H;rewrite G in H;destruct(N.ltb_spec(N.of_nat j)n);[lia|discriminate H].
Qed.
Theorem Ymp1 {F}(s t:state 64 F)n:evaluate(Yeb,s)=(None,t) ->Ya s(strlit "i")(n2w 0) ->Ya s(strlit "ntx")(n2w n) ->n<9223372036854775808 ->Ya t(strlit "ntx")(n2w n) /\exists j,earlier_transactions s t j/\N.of_nat j=n.
Proof.
intros Run I Name Cap.
destruct(Ymoz s t Run)as(j&P&End).
destruct(Ymp0 s t j n P I Name Cap)as(K&Bound).
split;[exact K|exists j;split;[exact P|]].
pose proof(Ycoj t _ n Bound Cap(YcpU _ _ _ P I)K)as G.
change Ycof with tx_guard in G.
rewrite G in End;destruct(N.ltb_spec(N.of_nat j)n);[discriminate End|lia].
Qed.
End Qerw.
Module Qerx.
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
Import QT QJ QbY Qdc QG.
Import alignment.
Import QnE QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM QG QT QJ QU Qow QOD QaQ Qcy Qha Qef QhA Qkb QzZ QaH Qab Qaw Qap QfF.
Import finite_map alist.
Import QT QU Qqh QJ Qat QG.
Import HostMemory.
Import Qlf Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QG QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qti QmH QRP QFF QqH QGs QnE QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QJ Qaw Qcy Qb6 Qem QeN Qcl Qcn Qfl Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QU QT QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR.
Import Qab QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QsZ Qcn Qcl QcR QdQA QdTl QXS QepN QdTm Qept Qepv Qepw.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import words.
Import finite_map.
Import Qeqz QerC Qer6 QerD QerG.
Import QerI QerH QerO QerP Qer8 QerR Qer9.
Import QerU Qerw QnE.
Definition Ymp2(start:state 64 HostMemory.HostMemory):=forall init fin n,reached QG.entry_call start(Seq Yeb Yfs)init ->Ya init(strlit "ntx")(n2w n) ->n<9223372036854775808 ->evaluate(Yeb,init)=(None,fin) ->Ya fin(strlit "ntx")(n2w n) /\n<=8171/\Yu1 fin n.
Theorem Ymp3:covered_starts(fun _ _ s0 k=>YmoL(set_clock k s0) ->Ymp2(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn(Yab _ _ YmoC Ymo4)))).
intros input ctxt s0 k(D&Facts&Merge&Archive)Seed.
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as B.
destruct(Yfa(set_clock k s0)M B(Yfb _(proj1 M)Sites))as(U&P).
intros init fin n Site Name Cap Run.
destruct(Ymp1 init fin n Run(YcpT _ _ M Site)Name Cap)as(K&j&Hist& <-).
pose proof(Ymns input ctxt s0 k init fin j D M B U P Site Hist)as J.
split;[exact K|split;[exact J|]].
refine(proj1(YmoG(set_clock k s0)M B U P Seed _ init fin j Site Hist J)).
intros u v rv i Root Ix Small Call Prior.
split;[|exact(Archive u v rv Root Call)].
refine(YmoF _ _ _ _ _ M Root Call _).
intros inc mark Path Ev;exact(Merge u inc i mark Root Path Ix Small Prior Ev).
Qed.
End Qerx.
Module Qery.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaf Qah QQw Qe0 QnG QJ SiteTracker QU QG QQ QN QT Qaw Qcy Qb6 Qax.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QbW Qac QaQ.
Local Definition pending_publication(p:prog 64):=match p with|Seq(Store _(Var Local k))_=>bool_decide(k=strlit "rcs")|_=>false end.
Local Example unique_publication_parent:Yq5 pending_publication YuL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qagk QbBd QbBe QHj QbN.
Import lemmas.
Import QbY QPM QaP QaX.
Lemma Ymp4 input ctxt s0 k initial:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->reached QG.entry_call start(Seq Yeb Yfs)initial ->exists n,Ya initial(strlit "ntx")(n2w n) /\n<9223372036854775808.
Proof.
intros D start Sites Init.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YeX _ _ _ _ start initial publication_loop_checked(proj1 M)Init)as(rows&At&Route).
pose proof(Yaa _ _ _ D)as Base.
destruct(YkM _ _ _ _ _ unique_publication_parent(proj1 M)At eq_refl)as(u&Pub&Edge).
destruct(Yfa start M Base(Yfb _(proj1 M)Sites))as[Pr Sv].
destruct(Ycpd start u M Base Sites Pub)as(b&tx&w&rc&_&Tx&N&_&_&_&_&_&H&Limit).
pose proof(YdTf input ctxt s0 k 0 D Pr Sv u w Pub(N.le_0_l _)N)as Fit.
assert(C:code u=Yi)by exact(YN _ _(proj1 M)_ _ Pub).
inversion Edge;subst.
- match goal with X:QJ.entry_call _ _ _ _ _ _|- _=>destruct X as(vs&Args&Look&Tick)end.
unfold lookup_code in Look;rewrite C,Yey in Look;destruct(_&&_)%bool in Look;discriminate Look.
- match goal with X:QJ.entry_call _ _ _ _ _ _|- _=>destruct X as(vs&Args&Look&Tick)end.
destruct(YcpS u vs Args)as(n&Read& ->);unfold Ya in Read;rewrite N in Read;injection Read as<-.
destruct(Yo1 u _ _ _ _ _ _ _ _ _ C Yey(ex_intro _ _(conj Args(conj Look Tick)))Args)as(Sh&Ls).
unfold lookup_code in Look;rewrite C,Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate].
exists(w2n w);split;[|change(dimword 64)with 18446744073709551616 in Fit;lia].
rewrite n2w_w2n;unfold Ya.
rewrite(YnB _ _ _ _(strlit "ntx")_ initial publication_loop_checked eq_refl(proj1(path_mapped _ _ _ _ M At))Route).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N.
Qed.
End Qery.
Module Qerz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics.
Import QbY QU QaP QT.
Open Scope N_scope.
Import extra.
Import Qerh Qer8 Qerx QeqH Qp1 Qae QG QJ Qb6 Qery.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ymp5(s t:S)n:Ya s(strlit "ntx")(n2w n) ->n<=8171 ->Yu1 s n ->evaluate(YDJ,s)=(None,t) ->YCG t.
Proof.
intros Name Bound Old Write.
change YDJ with(Assign Global(strlit "bal_index")(Op asm.Add[Var Local(strlit "ntx");panLang.Const(n2w 1)]):prog 64)in Write.
rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write.
assert(V:eval s(Op asm.Add[Var Local(strlit "ntx");Const(n2w 1)])=Some(ValWord(n2w n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Name;reflexivity).
rewrite V,word_add_n2w in Write.
repeat match type of Write with context[if ?b then _ else _]=>destruct b eqn:? in Write;try discriminate Write end.
injection Write as<-.
exists(n2w(n+1));split.
- cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- assert(E:w2n(n2w(n+1):word 64)=n+1).
{ change((n+1)mod 18446744073709551616=n+1);apply N.mod_small;lia. }
rewrite E;split;[lia|].
intros dir D hp H;unfold Yn in H.
cbn[set_global set_globals globals]in D,H;rewrite FLOOKUP_UPDATE in D,H.
exact(YmmQ s hp hp dir n(n+1)(N.le_refl _)ltac:(lia)(Old dir D hp H)).
Qed.
Theorem Ymp6 start init fin t n:Ymp2 start ->reached QG.entry_call start(Seq Yeb Yfs)init ->Ya init(strlit "ntx")(n2w n) ->n<9223372036854775808 ->evaluate(Yeb,init)=(None,fin) ->evaluate(YDJ,fin)=(None,t) ->YCG t.
Proof.
intros Done Site Name Bound Run Write.
destruct(Done init fin n Site Name Bound Run)as(Ntx&Small&L).
exact(Ymp5 fin t n Ntx Small L Write).
Qed.
Corollary Ymp7 input ctxt s0 k init fin t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yhl start ->Ymp2 start ->reached QG.entry_call start(Seq Yeb Yfs)init ->evaluate(Yeb,init)=(None,fin) ->evaluate(YDJ,fin)=(None,t) ->YCG t.
Proof.
intros D start Sites Full Init Run Write.
destruct(Ymp4 input ctxt s0 k init D Sites Init)as(n&Ntx&Small).
exact(Ymp6 start init fin t n Full Init Ntx Small Run Write).
Qed.
End Qerz.
Module Qes0.
Import Classical.
Import Ast HostMemory.
Import QvG QvP Q3p Q38 QY6 QIB Q0x Q2Y Q4k QCB QDX Q37 QJs QkM QlS Q26 QTg Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y Q3F QkY QfZ Q5e QVz Q6d QBb Qxs QBc Q5W Q51 QFu Q5V Q2F Q5s QXz QJ3.
Import Q6r Q6G Q5R Q4z QGI QAi QRa QTV QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH.
Import SourceSemantics.
Import finite_map.
Import QZ7 Q6R Q8B QYL QaBh QaYI Qasc Q53 Qa0Z QZH Qa0x QasV QpE Qaa1 QaYF QaoR.
Import words alignment.
Import QciB Qcj4 Q8k Qcj5 QcjD Qcnt Qcnu.
Import Base.
Import Qb8U QVC Qchz Qcqg QaiF Q9v Qazy Qazz Q5r QgI QtU QQf QYN Qb1F QcYc QcYd QZg Qcoi QNI Qceo Qcep Qq1 QqG Q6T Qcfd Qcfc Qcfb QcfT QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl QcWv Q60 QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QcYI QcYv Q7R QcZT QYX QcYH Qwz QbES QbBM QbBJ QbBL Q8R QbR5 QQi QZE Q8x QbBr QbBs QbBu QbBz QVF QbR0 QbR1 QbR2 QbR3 QbR4 QPT Q4J Q17 Q0u QHK QyN Q8y QdH QoT Qpy QMs QKr QCO Qsx Qhj Qem QSF Qf0 QmZ MessageFields QG2 QHj QR7 QV0 QBh QXc Qar1 QIY Q4G QAw Qww QP5 QEx QwK Q8G QA1 QbOs Qbgz Qbse Qbst QE1 QbRq Q5Q QUa QXY Qwa QOD QzZ QfF QUk Qr7 QcZW Qbsv Qbsg Qbh0 Q9a QbjE QbS4 QPW Q9o Qbsu Qbsh QcX0 Qbh1 QcQv Q9b Q7X QhV QpI Qb5y Q9X Q9y Qb5z Qb60 Qgk Qjc Q2V.
Import QRp QUo Qlc RunInvCont QLM QhA QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QBR QFE QKJ QLB QEr RmdEffect ShaEffect QPe QJ7 QOR QDq QJf Qke Qkm Qwr QD2 QME QC5 QwW Qmz FirstDirectRows QnC Qhl QEH QTA QjJ QRY QSu QcK Qdx Qby QbM Qum QF4 SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2 QJ0 LinDom LinRel QFt QP2 SiteTracker QbRO QRk QhD Qcy Q7l QbRy QPP QQh Qow Quj QbX QCu QtL Qkz QVW QF7 Qadj QeG Qqb QaMp QAJ QCJ QzL QbLt QcZX Qup Qap Qvj Qgp Q2X QAv Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qkh QfW Qfp Ql5 QoP Qjv BBPc BBJump BBSwap Qee Qj5 Qgr Qsm Qb6 Qgs QoX QmN QS7 QcoA QcoB QrQ QcoD QcoE FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4 QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol BBCopy QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG Q4Z Q7Y.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3z QSB QJc QqO QuY QcII QXX QcIL QcIP Q6K Qc3y QkV Qh5 QbL Q5d QUh Qcpk Qcpl QYj QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW QaX QhI QfS Qbe QCf QiF Qnj Qha QgV Qkb QiP QKL QXL QX6 QYm QM4 QYB QYO Qp1 QbY QaQ QED QiN Qt5 QNq QWZ QYJ QUL QPq QWm Q0D Q0M Qyj Qqh QQb Qchn QJK QaH QKn Qcpr QXq QPz QcqK Qsj Q7r QcvS Qctd QcJ QC6 Q5P QcvM Q1J.
Import panProps.
Import QBZ QWk QmO QEc QWc QmH QlO QVm QUK QV2 QJ9 QVt QWD Q7m QTJ Q2B Q2O QdO QciA Qcj6 Qcng Qcnr Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N QlT Q4x Qti Qq5 Q9B Q0C Qa9 Qas QeN QT QH9 QJ Qab QpH QqH QBj QGa QQj QBs QN Qat QG QAW QfA QbU Q69 Qaf QaT QDm QM1 QtP QPv QUQ QKs QTs Qcnv.
Import Qcnw QY9 Qco0 Qcnc Qc6C Qcnd Qcnf Qaw Qd0o Qd0p Qd0s QUM QTO QcvZ Qhv Qcqh Qq2 QSa QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutExtTarget.
Import QI9.OpusSystemCutEntry.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T QaT QciE QaP Q5S QgQ Qbp QciI Qcfd Qcfc QcfT QBs QeN Qti Q2N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import QQf QciK Qas QT Qaw Qa3 QbF QaH Qaf QJ Qab Qcid Qcim QM1 QC6 QGa QDm QcJ Qi4 QcG QbL QfF QN Qat QG Qa2 Qt5 QSa QfA QbU Qcnv QY9 Q7r QcjD QTJ Q3k QpH QcjL QcjR QcjS Qc9j QcjW QcjM QcjP QcjJ QtP QlT QBj Qcjd Qcjc QR3 Qyp QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta Qctb QaX Qcja Qctc Qctd QcvT QcvS Qco3 Qcpr QKn Qd0s QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import Qd1b.OpusSystemCutAreaPublication.
Import Qd1c.OpusSystemCutLaterReady.
Import Qd1d.OpusSystemCutHistoryDriverTables.
Import Qd1d.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Import QfS.
Import Qd1d.OpusSystemCutFirstScan.
Import Qd1d.OpusSystemCutFirstSeed.
Import Qd1d.OpusSystemCutFirstMark.
Import QI9.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdJ9 QdJA.
  Import Qerg Qdc QPM QaX QWA Qas QET Qow QOD Qha Qef QhA Qkb QzZ QaH Qap QfF Qa9 QaQ.
Import QvP Qh5 QyK.
Import Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 QC6 Qti QmH QRP QGg QFF QfA Qyp QqH QGs QH1 QEL QEQ Q7Z QUM QCD QaT Qat Q3Y Q3l QdIm QBf QdIw Q7s Qhv.
Import QG Qaw Qcy Qb6 QbL Qso Qwq QPV.
Import QT QN QbM.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0 Qsy Qaso QaM QeN Qcg QdPw.
Import Qfl IRBackCapBuilderShift.
Import Qab Qaf QdPy QdQ9 QdPz QdJE QdJC QdJB QdJ8 QdJD QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QepN QdTm QdgU Qept Qepv Qepw Qeqz QerC QerD QerG QerI QerH QerO QerP Qer8 QerR Qer9 QerT QerV QcJ Qere QbU Qerj Qerk.
Import Qerh QbY Qp1 Qnx QanS QrC Qerv Qerc Qerf Qerx QerU Qerz.
Lemma Ymp8 args(b h sys inc:S)c:code sys=Yi ->QUh.history_cache_origin b h args ->Yvc args h sys ->reached body sys Yec inc ->QUh.history_cache_origin(Ycw c b) (Ycw c h)args/\ Yvc args(Ycw c h) (Ycw c sys).
Proof.
intros C(Visit&Eq&ret&Call&Time&Fr)Entry Seen.
split.
- split;[exact(Yg3 c _ _ _ _ Visit)|split;[exact Eq|exists(Ycw c ret)]].
split;[exact(YHf c _ _ _ _ Call ltac:(discriminate))|split;[unfold Ycw;cbn;lia|exact Fr]].
- assert(Late:Ykk(YSp true)sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
rewrite checked_transaction_fresh_prefix in Late.
destruct(Yja9 Late C eq_refl ltac:(vm_compute;reflexivity))as(mid&Fresh&Rest).
pose proof(Y2O _ _ _ _ _ Fresh)as Live.
destruct Entry as(vs&bd&ls&rt&A&L&E).
assert(Tick:clock h<>0)by(rewrite E in Live;change(clock h-1<>0)in Live;lia).
exists vs,bd,ls,rt;split;[|split;[exact L|rewrite E,YN2 by exact Tick;reflexivity]].
rewrite<-A;clear;induction args as[|a args IH];[reflexivity|].
cbn[extra.OPT_MMAP];rewrite IH;unfold Ycw;rewrite eval_set_clock;reflexivity.
Qed.
Theorem history_lists:covered_starts(fun _ _ s0 k=>YmoW(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _(Yi9 2 _ Ycn)(Yi9 2 _ Yei)))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)b h args sys inc Rb Origin Entry Root Visit.
set(start:=set_clock(k+2)s0).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa start M Base(Yfb start(proj1 M)Sites))as(U0&P0).
destruct(Ycd QG.entry_call start 0 U0 P0)as(U1&P1).
assert(Seeds:YbI start(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros height G;exact(Seeds height ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
destruct(Ymp8 args b h sys inc 2(YN _ _(proj1 M)_ _(Yg3 2 _ _ _ _ Root))Origin Entry Visit)as(O&E).
destruct(Ymoy input ctxt s0(k+2)0(Ycw 2 b)(Ycw 2 h)args(Ycw 2 sys)(Ycw 2 inc)D U1 P1 Seeds Txs(N.le_add_l _ _)(Yg3 2 _ _ _ _ Rb)O E(Yg3 2 _ _ _ _ Root)(Yg3 2 _ _ _ _ Visit))as(Key&L).
exact(conj Key(Ymnu(Ycw 2 inc)inc 0 eq_refl L)).
Qed.
Theorem Ymp9:covered_starts(fun _ _ s0 k=>Ymp2(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ymp3(Yab _ _ Ymoc(Yi9 2 _ history_lists)))).
intros input ctxt s0 k(Loop&Init&History);exact(Loop(Init History)).
Qed.
Definition YmpA(start:S):=forall init fin t,reached QG.entry_call start(Seq Yeb Yfs)init ->evaluate(Yeb,init)=(None,fin) ->evaluate(YDJ,fin)=(None,t) ->YCG t.
Theorem YmpB:covered_starts(fun _ _ s0 k=>YmpA(set_clock k s0)).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn Ymp9))).
intros input ctxt s0 k(D&Facts&Full)init fin t Site Run Write.
unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(_&Sites&_).
exact(Ymp7 input ctxt s0 k init fin t D Sites Full Site Run Write).
Qed.
End Qes0.
Module Qes1.
Import QeN Qef QaM Qdc ProtectedGlobal QgW QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Qaz Qai.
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
Import QG QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw QZ Qan QeP.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import Qc1.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QYB QYO QT4 QtR Qp1 QbY Qak Qc0 Qac QaI QeV QeP QdO Qab Qbs QdK Qe8 Qd5 QaQ QT QU Qan QlG QQ Qc4 QJ QN QED Qat QiN QZ Qas QG QY Qa9 Qai QaT Qd4 Qav Qr1 Qqh Qtp.
Import HostMemory.
Import Qt5 QNq.
Import QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QQb QcqP QcqQ QG QJ QN QT QU QQ Qac QY Qaw Qah Qbs Qai Qc0 QaI Qak QdK QbY Qp1 QlG Qc4 QtR QAV QZ QeV Qav QxA Qh5 QcqL QcqM.
Import QPz Qd4 Qc4 QAV QtR Qp1 Qq2 QcqI.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
  Definition count_state(start s:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:=Ylr start s bo arr pl rows n bs cell/\Yl s bo 64=panSem.Word(n2w 0).
Import Qsj Qes0 Qerh Qer8.
Definition YmpC(start:state 64 HostMemory.HostMemory)lower:Prop:=forall u v bo arr pl rows n bs cell nibu,reached QG.entry_call start Yh8 u ->evaluate(Yh8,u)=(None,v) ->lower<=clock v ->Ya u(strlit "pl")pl ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->FLOOKUP(globals u)YaF=Some(ValWord nibu) ->w2n nibu+64<=w2n cell ->w2n YG<=w2n pl ->w2n nibu+64<=w2n pl ->w2n bs+80<=w2n(YE bs) ->Ylr start u bo arr pl rows n bs cell ->Ylr start v bo arr pl rows n bs cell ->YCG u ->YCG v.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
  Theorem YmpD input ctxt s0 k s sys lower bo arr pl rows n bs cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n(YE bs) ->w2n YG<=w2n cell ->w2n cell+8<=w2n bs ->w2n YG<=w2n pl ->w2n bs+80<=w2n bo -> (exists nib,FLOOKUP(globals(YcC start))YaF=Some(ValWord nib) /\w2n nib+64<=w2n cell/\w2n nib+64<=w2n pl) -> (forall en last v,reached QG.entry_call start Yae en ->evaluate(Yae,en)=(Some(panSem.Return v),last) ->lower<=clock last ->count_state start en bo arr pl rows n bs cell ->count_state start last bo arr pl rows n bs cell) ->lower<=clock sys ->reached QG.entry_call start Yhd s ->reached Yhd s sysbody sys ->Ya s(strlit "pl")pl ->count_state start s bo arr pl rows n bs cell ->YmpA start ->YmpC start lower ->exists w,reached QG.entry_call start request_site w/\reached request_site w sysbody sys/\ YCG w/\count_state start w bo arr pl rows n bs cell.
Proof.
intros D start U P KeyLo CSp CellBs SpPl BlockLow Nib Tx Cut At R PlS Cat Full Keep.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yaa _ _ _ D).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YZv s sys panLang.Skip _ ltac:(discriminate)eq_refl Ms R)as(u0&SkipRun&Ru&Au).
rewrite evaluate_eqn in SkipRun;injection SkipRun as<-.
pose proof(reached_trans _ _ _ _ _ _ At Au)as Root1.
destruct(YZv s sys Qc4.fresh_tx_call(Seq YpM YtN)ltac:(discriminate)eq_refl Ms Ru)as(v&Fresh&Rv&Av).
pose proof(reached_trans _ _ _ _ _ _ Root1 Av)as Root2.
assert(FreshAt:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact Root1|apply seq_left_run]).
pose proof(Yj9y start bo arr pl rows n bs cell BlockLow KeyLo lower M B U P s v ltac:(pose proof(Yas _ _ _ _ Rv);lia)FreshAt Fresh Cat)as Cv.
assert(PlV:Ya v(strlit "pl")pl).
{ unfold Ya in*;exact(eq_trans(YeO(strlit "pl")(Qc4.fresh_tx_call,s)eq_refl _ _ Fresh(or_introl eq_refl))PlS). }
destruct(YZv v sys YpM YtN ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M Root2)Rv)as(t&Anc&Rt&Last).
pose proof(Yj9x start bo arr pl rows n bs cell BlockLow KeyLo v t(path_mapped _ _ _ _ M Root2)Anc Cv)as Ct.
assert(PlT:Ya t(strlit "pl")pl).
{ unfold Ya in*;exact(eq_trans(YeO(strlit "pl")(YpM,v)eq_refl _ _ Anc(or_introl eq_refl))PlV). }
pose proof(reached_trans _ _ _ _ _ _ Root2 Last)as Root.
destruct(Ya3 _ _ _ _ Rt)as[(Bad&_)|(p&u1&E&N)];[discriminate Bad|].
change(YtN)with(Dec(strlit "ptxs")One(panLang.Load One(Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 32)]))(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yeb Yfs)))in E.
inversion E;subst.
destruct(Ya3 _ _ _ _ N)as[(Bad&_)|(q&w0&E2&Next)];[discriminate Bad|];inversion E2;subst.
lazymatch type of Next with reached _ ?st _ _=>set(en:=st)in*end.
assert(LoopAt:reached QG.entry_call start(Seq Yeb Yfs)en)by(eapply reached_child;[eapply reached_child;[exact Root|exact E]|exact E2]).
assert(PlE:Ya en(strlit "pl")pl)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact PlT).
pose proof(count_frame start bo arr pl rows n bs cell BlockLow KeyLo t en(path_mapped _ _ _ _ M Root)eq_refl Ct)as Cen.
destruct(YZv en sys Yeb Yfs ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M LoopAt)Next)as(fin&Run&Rest&Visit).
assert(Loop:reached QG.entry_call start Yeb en)by(eapply reached_child;[exact LoopAt|apply seq_left_run]).
pose proof(reached_trans _ _ _ _ _ _ LoopAt Visit)as RootF.
pose proof(YjA0 start bo arr pl rows n bs cell BlockLow KeyLo lower M B U P en fin Tx Loop Run ltac:(pose proof(Yas _ _ _ _ Rest);lia)Cen)as Cfin.
assert(PlF:Ya fin(strlit "pl")pl).
{ unfold Ya in*;exact(eq_trans(YeO(strlit "pl")(Yeb,en)eq_refl _ _ Run(or_introl eq_refl))PlE). }
set(wsite:=Seq Yh8(Seq panLang.Skip request_site)).
destruct(YZv fin sys YDJ(Seq panLang.Skip wsite)ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M RootF)Rest)as(u&SetIndex&Ru' &Au').
pose proof(Yj9w start bo arr pl rows n bs cell BlockLow KeyLo fin u(path_mapped _ _ _ _ M RootF)SetIndex Cfin)as Cu.
assert(PlU:Ya u(strlit "pl")pl).
{ unfold Ya in*;exact(eq_trans(YeO(strlit "pl")(YDJ,fin)eq_refl _ _ SetIndex(or_introl eq_refl))PlF). }
pose proof(reached_trans _ _ _ _ _ _ RootF Au')as Uroot.
destruct(YZv u sys panLang.Skip wsite ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M Uroot)Ru')as(v1&Sk&Rv1&Av1);rewrite evaluate_eqn in Sk;injection Sk as<-.
pose proof(reached_trans _ _ _ _ _ _ Uroot Av1)as Vroot.
destruct(YZv u sys Yh8(Seq panLang.Skip request_site)ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M Vroot)Rv1)as(w&Withdraw&Rw&Aw).
assert(Wroot:reached QG.entry_call start Yh8 u)by(eapply reached_child;[exact Vroot|apply seq_left_run]).
destruct Nib as(nibu&Nib0&NibC&NibPl).
assert(Nu:FLOOKUP(globals u)YaF=Some(ValWord nibu))by(rewrite(ProofBatch0139.QcqO.Yj9o input ctxt s0 k u w sys D Wroot Withdraw Rw(reached_trans _ _ _ _ _ _ At R));exact Nib0).
destruct Cu as(StateU&ZeroU).
assert(Arr:w2n bs+80<=w2n arr)by(pose proof(proj1(proj1 StateU))as(_& (i2&h2&k2&l2&o2&t2&_&_&_&_&_&_&_&G2&_) &_);lia).
destruct(Yj9s start u bo arr pl rows n bs cell Arr StateU)as(_&Cat48&Cat56).
destruct(Yj9I input ctxt s0 k u w lower bo arr pl rows n bs cell nibu D U P Wroot Withdraw ltac:(pose proof(Yas _ _ _ _ Rw);lia)PlU CSp CellBs Nu Nib0 NibC SpPl NibPl KeyLo Cat48 Cat56 StateU)as(Cw&Count&_).
pose proof(reached_trans _ _ _ _ _ _ Vroot Aw)as TailRoot.
destruct(YZv w sys panLang.Skip request_site ltac:(discriminate)eq_refl(path_mapped _ _ _ _ M TailRoot)Rw)as(x&Sk&Rx&Ax);rewrite evaluate_eqn in Sk;injection Sk as<-.
assert(Index:YCG u)by exact(Full en fin u LoopAt Run SetIndex).
pose proof(Keep u w bo arr pl rows n bs cell nibu Wroot Withdraw ltac:(pose proof(Yas _ _ _ _ Rw);lia)PlU CSp CellBs Nu NibC SpPl NibPl KeyLo StateU Cw Index)as End.
exists w;split;[eapply reached_trans;[exact TailRoot|exact Ax]|split;[exact Rx|exact(conj End(conj Cw(eq_trans Count ZeroU)))]].
Qed.
  Lemma YmpE(start s sys:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:w2n bs+80<=w2n(YE bs) ->mapped s ->reached request_site s sysbody sys ->count_state start s bo arr pl rows n bs cell ->YCG s ->exists en,reached request_site s Yg5 en/\reached Yg5 en sysbody sys/\YCG en/\count_state start en bo arr pl rows n bs cell.
Proof.
intros KeyLo M R(Cat&Z)Limit;destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(p&u&E&Next)];[discriminate Bad|].
change request_site with(Seq Yuh YuT)in E;inversion E;subst.
- destruct(Ya3 _ _ _ _ Next)as[(Bad&_)|(q&v&In&Rest)];[discriminate Bad|].
unfold Yuh in In;inversion In;subst.
match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Clock)end.
assert(Fn:FLOOKUP Yi(strlit "process_general_purpose_requests")=Some([],(Yg5,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
eexists;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact E]|exact In]|].
split;[exact Rest|split;[exact Limit|split;[|exact Z]]].
exact(request_state_frame start u(set_locals ls(dec_clock u))bo arr pl rows n bs cell KeyLo M eq_refl Cat).
- pose proof(YaR _ _(proj1 header_excludes_system)YuT _ _ _(proj1(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _(reached_root _ s)E)))eq_refl Next)as Bad;discriminate Bad.
Qed.
End Qes1.
Module Qes2.
  Import mlstring.
Import string.
Import lemmas.
Import panLang.
Import extra.
Import alignment words.
Import QaiF.
Import option.
Import Q9v Qazy Qazz Q5r QgI.
Import ffi.
Import QtU QKL QQf.
Import finite_map alist.
Import panSem panProps.
Import QYN Qb1F.
Import Base.
Import QcYc QcYd.
Import pan_commonProps.
Import Qcoi QNI Qceo Qcep Qq1 QqG Q6T QtP QM1 Qcfd Qcfc Qcfb QcfT Qti QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd QBs QBj Q8h Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl QcWv Q60 QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QcYI QcYv Q7R QcZT QqH QYX QcYH Qwz QbES QbBM QbBJ QbBL Q8R QbR5 QQi QZE Q8x QbBr QbBs QbBu QbBz QVF QbR0 QbR1 QbR2 QbR3 QbR4 QPT QAa Q4J Q17 Q0u QHK QyN Q8y QdH QoT Qpy QMs QKr QCO Qsx Qhj Qem QSF Qf0 QmZ MessageFields QG2 QHj QR7 QV0 QBh QXc Qar1 QIY Q4G QAw Qww QP5 QEx QwK Q8G QA1 QbOs Qbgz Qbse Qbst QE1 QbRq Q5Q QUa QXY Qwa QOD QzZ QfF QUk Qr7 QcZW Qbsv Qbsg Qbh0 Q9a QbjE QbS4 QPW Q9o Qbsu Qbsh QcX0 Qbh1 QcQv QcQM Q5F QcQk Q9b Q7X QcQN QhV QpI QyS Qb5y Q9X Q9y Qb5z Qb60 Qgk Qjc Q2V.
Import QRp QUo Qlc RunInvCont QLM QhA QH5 QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtT QOF QNV QOp QOL QxR QeQ QBR QFE QKJ QLB QEr RmdEffect ShaEffect QPe QJ7 QOR QDq QJf Qke Qkm Qwr QD2 QME QC5 QwW Qmz FirstDirectRows QnC Qhl QEH QTA QjJ QRY QSu QcK Qdx Qby QbM Qum QF4 SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2 Qf9 QJ0 LinDom LinRel QFt QP2 SiteTracker QbRO QRk QhD Q7l QbRy QPP QQh Qow Quj QbX QCu QtL Qkz QVW QF7 Qadj QeG Qqb QaMp QAJ QCJ QzL QbLt QcZX Qup Qap Qvj Qgp Q2X QAv Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qkh QfW Qfp Ql5 QoP Qjv BBPc BBJump BBSwap Qee Qj5.
Import GasLimit.
Import Submission.
Import Relations ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import asm.
Import Classical_Prop.
Import Parameters.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qgr Qsm Qgs QoX QmN QS7 QcoA QcoB QrQ QcoD QcoE QcXW FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4 QpX Qo7 Qn4 Qoz QcQK Qpn QcRB QgQ Qbu Qa2 QAZ Qrs Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol BBCopy QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG Q4Z Q7Y Qc3z QSB QJc QqO QuY QcII QXX Qaz QcIL QcIP Q6K Q1J Qc3y QkV Qh5 Q5d QUh Qcpk QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW QaX QhI QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP Qah Qc1 QXL QX6 QYm QM4 QYB QYO QbY Qac QaI QdO Qab QdK Qe8 QaQ QT QU Qan QQ Qaf QJ QN QED Qat QiN QZ Qas QG QY Qai QaT Qd4 QDm Qt5 QNq QWZ QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qa9 Qqh QQb Qchn QmO QpH QJK QmH QaH Qcpq Qb22 Qyo QfA QKn Qcpr QXq QPz QcqK Qsj Q9C Qq2 Q7r Q5P QcvZ QTO QcJ QZg QcyS Qcpl QTT Qhv QbU.
Import panSem.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Example merge_site_checks:forallb(YdDF YGU(strlit "process_unchecked_system_transaction"))(functions guestAst)=true/\ YdDE YGU QG.entry_call=true/\YGU Yec=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example system_body_lookup:exists ps sh,FLOOKUP Yi(strlit "process_unchecked_system_transaction")=Some(ps,(body,sh)).
Proof. do 2 eexists;vm_compute;reflexivity. Qed.
Theorem merge_site_owner {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start Yec s ->exists sys,reached QG.entry_call start body sys/\reached body sys Yec s.
Proof.
intros C R;destruct merge_site_checks as(All&Root&Mark);destruct system_body_lookup as(ps&sh&Look).
exact(YdDJ _ _ _ _ _ All Look _ _ _ _ C Root R Mark).
Qed.
Local Opaque guestAst Yi.
Import Qes1 Qerh Qes0 Qerm.
Definition YmpF(start:state 64 HostMemory.HostMemory)lower:Prop:=forall entry dest bo arr pl rows n bs cell,reached QG.entry_call start(Yh guestFn_process_general_purpose_requests)entry ->reached(Yh guestFn_process_general_purpose_requests)entry body dest ->lower<=clock dest ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl -> (forall nib,FLOOKUP(globals(YcC start))YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl) ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n(YE bs) ->YkN start bo pl bs cell ->Yl entry bo 64=panSem.Word(n2w 0) ->Ylr start entry bo arr pl rows n bs cell ->YCG entry ->YCG dest.
Theorem YmpG input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ymw start lower ->Yfe start lower ->YmpA start ->YmpC start lower ->YmpF start lower ->Ymoo start lower.
Proof.
intros D start U P Systems Txs Full WD Request b h args en sys Rb Rh Origin Entry Ren Rsys Cut(rv&mid&t&Run&Frame&Clock&Tail&Path).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yas _ _ _ _ Path)as Tt;pose proof(evaluate_clock _ _ _ _ Run)as Tr.
assert(Tmid:lower<=clock mid)by lia.
destruct(YjAV input ctxt s0 k b h args en lower D U P Rb Origin Entry Ren ltac:(lia)(YTr en mid rv(YN _ _(proj1 M)_ _ Ren)Run))as(bo&arr&pl&rows&n&bs&cell&Pl&Ws&Bs&Sw&Low&KeyLo&BoLo&Sponge&BeaconCatalog& (St&Zero)).
destruct(Yei6 input ctxt s0 k b sys lower cell bs D Rb Rsys Cut U P Ws Bs)as(_&_&nib&Nib&NibC).
assert(Tb:lower<=clock b).
{ destruct Origin as(_&_&z&RunB&Thz&_);pose proof(evaluate_clock _ _ _ _ RunB).
destruct Entry as(vs&fn&ls&rt&_&_& ->);change(clock mid<=clock h-1)in Tr;lia. }
destruct(Ymg input ctxt s0 k b lower D U P Tb Rb)as(pl0&_&_&_&_&Order&SpPl&Pl0&_).
assert(pl0=pl)by(unfold Ya in Pl,Pl0;rewrite Pl in Pl0;injection Pl0 as E;exact(eq_sym E));subst pl0.
assert(Places:YkN start bo pl bs cell)by(exists b;exact(conj Rb(conj Pl(conj Ws(conj Bs(conj Sw(conj Low(conj SpPl(conj KeyLo BoLo)))))))) ).
assert(Step:forall q fin v,reached QG.entry_call start body q ->evaluate(body,q)=(Some(panSem.Return v),fin) ->lower<=clock fin ->Ylr start q bo arr pl rows n bs cell ->Ylr start fin bo arr pl rows n bs cell/\Yl fin bo 64=Yl q bo 64).
{ intros q fin v Rq Rv Tq Sq.
destruct(Systems bo arr pl rows n bs cell q fin v Places Rq Rv Tq Sq)as(Early&Join&Mark&Link&Refresh&Passed).
exact(Yj9M input ctxt s0 k b q fin v lower bs pl rows n bo arr cell D U P Rb Pl Rq Rv Tq Sponge Low KeyLo Early Join Mark Link(proj1(proj1 Sq))Refresh Passed(proj2(proj2 Sq))). }
destruct(Step en mid rv Ren Run Tmid St)as(Smid&Zmid).
assert(Rt:reached QG.entry_call start Yhd t).
{ refine(reached_trans _ _ _ _ _ _ Rh _);change Yja with(Seq Ygk Yhd).
rewrite(proj1(proj2 Origin));exact Tail. }
pose proof(path_mapped _ _ _ _ M Rt)as Mt.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Run(path_mapped _ _ _ _ M Ren)).
assert(Ct:count_state start t bo arr pl rows n bs cell).
{ split;[exact(request_state_frame start mid t bo arr pl rows n bs cell KeyLo Mm Frame Smid)|].
change(Yl(Yj t)bo 64=panSem.Word(n2w 0));rewrite Frame.
exact(eq_trans Zmid Zero). }
destruct(YmpD input ctxt s0 k t sys lower bo arr pl rows n bs cell D U P KeyLo Sw Low SpPl BoLo(ex_intro _ nib(conj Nib(conj NibC(Order nib Nib)))) (fun u v r At Ev T C=>Txs bo arr pl rows n bs cell u v r(conj Places(ex_intro _ b(conj Rb BeaconCatalog)))At Ev T C)Cut Rt Path(Yj7f start b t pl M Rb Pl Rt)Ct Full WD)as(w&Rw&Pw&Iw&Cw).
destruct(YmpE start w sys bo arr pl rows n bs cell KeyLo(path_mapped _ _ _ _ M Rw)Pw Cw Iw)as(q&Rq&Pq&Iq& (Sq&Zq)).
pose proof(reached_trans _ _ _ _ _ _ Rw Rq)as Rootq.
exact(Request q sys bo arr pl rows n bs cell Rootq Pq Cut U P SpPl Order Low KeyLo Places Zq Sq Iq).
Qed.
End Qes2.
Module Qes3.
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
Import QT QJ QbY Qdc Qak QG.
Import alignment.
Import QPM QaP QaX QWA QaM.
Import words alignment.
Import SourceSemantics.
Import QbY Qh5 Qas QET QaM Qak QG QT QJ Qow QOD QaQ Qcy Qha Qef QhA Qkb QzZ QaH Qab Qaw Qap QfF.
Import finite_map alist.
Import QT Qqh QJ Qat QG.
Import HostMemory.
Import Qa9 QaQ Qab QvP Qh5 QyK QaM QbF QJ QG Qak QUY Qsj QQu QA2 QmO QpH QlT Qq2 Qyj Qq5 Qaw Qti QmH QRP QGg QFF QqH QGs QH1 QEL QEQ Q7Z QUM QCD QeN QaT Qat Q3Y Qso Q3l QdIm QBf QdIw Q7s QcJ QbL QsZ QPV QdJ8 QdJB QdJC QdJD.
Import Basic Ast HostMemory.
Import QT QG QJ Qaw Qcy Qb6 Qak Qem QbL QeN Qcl Qcn Qfl QrC Qso Qwq QsZ QPV QdJE.
Import panSem.
Import panProps.
Import QT QbM.
Import list.
Import Qsx QoT Qhj Qem QJ QeQ Qg2 QaP Qm0.
Import Classical.
Import Qsy Qaso QaM QeN Qcg QXS QdPw.
Import Qcl Qcn Qfl IRBackCapBuilderShift QcR Qej.
Import Qab Qak QdPy QdQ9 QdPx QdPz QdJF QdJE QdJC QdJB QdJ8 QdJD QrC QsZ Qcn Qcl Qej QcR QdQA QdTl QXS QepN QdTm Qept Qepv Qepw.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import words.
Import finite_map.
Import Qeqz QerC QerD QerG.
Import QerI QerH QerO QerP Qer8 QerR Qer9.
Import QerT QerU.
Import QerV Qerc QcJ.
Import Qere Qerf.
Import Qerh Qerj Qerk.
Import Qerl Qerm Qeru.
Theorem YmpH:covered_starts(fun _ _ s0 k=>Ymoo(set_clock k s0)2 ->Ymof(set_clock k s0)2).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ye5(Yab _ _ Ycn Yei))).
intros input ctxt s0 k(D&Facts&Meter&Runs&_)Late.
set(start:=set_clock k s0).
unfold start_setup in D;unfold Yef in Facts;cbv zeta in Facts;destruct Facts as(M&Sites&_).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yfa start M Base(Yfb start(proj1 M)Sites))as(U0&P0).
destruct(Ycd QG.entry_call start 0 U0 P0)as(U1&P1).
assert(Seeds:YbI start(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_&Facts) &_);destruct(Facts(N.le_0_l _))as((Seeds&_) &_).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs&_).
refine(Ymop start 2 M _ Late).
intros b h args sys B Origin Entry Root Time.
exact(Ymox input ctxt s0 k b h args sys 0 D U1 P1 Seeds Txs B Origin Entry Root Time).
Qed.
Theorem YmpI:covered_starts(fun _ _ s0 k=>Ymoo(set_clock(k+5)s0)2 ->forall p sys z,p=Yae \/p=sys_body ->reached QG.entry_call(set_clock k s0)p sys ->reached p sys Ybf z ->list_sites z).
Proof.
refine(Ya8 _ _ _(Yab _ _ Ymom(Yi9 5 _ YmpH))).
intros input ctxt s0 k(Writers&Prior)Late.
replace(k+1+2+2)with(k+5)in Writers by lia;exact(Writers(Prior Late)).
Qed.
End Qes3.
Module Qes4.
Import Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import Qae.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import Qab Qat Qa0.
Import alignment.
Import Qcx.
Import extra.
Import option.
Import Qe2 Qas.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL Qki QdO Qgq Qkv QED QM4 QGx QeN QYj QBZ Qwv QXQ QYr QTm QYs.
Import QV6 Qef.
Import QDG Qa9 Qdq Qbm QpZ QeO QKI QWS QWW Qkt Qc7 QWr QW7 QWX QYk QTG QXB QWe QGd QUI QVv QaM Qdc ProtectedGlobal QaX Qfq Qcq QeZ Qde Qdn QhI QbY QfS Qfi Qbe QaQ.
Import QY8 QZq QZS QYT Qe2 QJq QlC Qcj4 QEZ QAW QNB QYU Qcpx.
Open Scope N_scope.
Local Opaque Yi guestAst.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Local Abbreviation Yid:=(Yh guestFn_merge_tx_into_block).
  Import Qcq1 QeqH QeqO.
Theorem YmpJ {F} (bound:N)(Y:word 64->N->Prop)out(s t:state 64 F)hp top dir parts more records zones bs pl rows n bo arr tx log buf X:let builder:=BuilderKeyBuffer buf in 88<=w2n bs ->YcW s hp dir parts records zones ->Ymp s hp bs pl rows n bo arr tx log builder parts records zones ->Yrl s bs pl rows n bo arr tx log builder buf parts records zones ->Yj89 Y s bs pl rows n bo arr tx log buf X ->YyT X s dir out hp parts records zones ->YcW t top dir more records zones ->Ymp t top bs pl rows n bo arr tx log builder more records zones ->Ya6 t bs pl rows n bo arr tx log builder ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s -> (forall X0:word 64->N->Prop,(forall b k,X0 b k ->w2n arr+128<=w2n b) ->YtV X0(memory s)s bs pl rows n bo arr tx log buf ->YtV X0(memory s)t bs pl rows n bo arr tx log buf) ->steps_now s dir bound ->steps_now t dir bound.
Proof.
intros builder Low Dir Snap Ix(In&Held&Buf&Front)(origin&registry&R&Group&Acc&Private)DirT SnapT Act Grow Dom Byte Step.
destruct(Yj7y X origin s hp dir registry R out bs pl rows n bo arr tx log buf parts records zones Group Acc(proj1 Dir)Held Buf Front Low Snap Ix)as(Beside&High).
pose proof(Step _ High Beside)as After.
pose proof Act as(h&_&_&Hh&Al&Limit&_).
pose proof(proj1 DirT)as Top;unfold Yn in Hh,Top;rewrite Top in Hh;injection Hh as<-.
intros S ptr Hp;unfold Yn in Hp;rewrite Top in Hp;injection Hp as<-.
refine(YmmQ t hp top dir bound bound Grow(N.le_refl _)(YmmV X origin s t hp registry R out dir bound Group Acc Dom _(S hp(proj1 Dir)))).
intros b k a Piece W;refine(proj1 After b k a _ W).
destruct Piece as[[ [J _] | (ad&r&J&Piece)]|Piece].
- left;left;exact J.
- left;right;right;exists ad,r;tauto.
- right;exact Piece.
Qed.
End Qes4.
Module Qes5.
Import Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Import Parameters.
Import QG QQ QY.
Import SourceSemantics.
Import QaT.
Import lemmas.
Import QZ Qab Qat Qa0.
Import alignment.
Import QbE Qcx.
Import extra.
Import option.
Import Qe2 Qas.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL Qki QdO Qkv QED QM4 QGx QeN QYj QBZ Qwv QKV QXQ QYr QTm QYs.
Import QV6 Qef.
Import QDG Qa9 Qdq Qbm QpZ QeO QKI QWS QWW Qkt Qc7 QWr QW7 QWX QYk QTG QXB QWe QGd QUI QVv QaB QaM Qdc ProtectedGlobal Qhy QaX Qfq Qcq QeZ Qde Qdn QhI QbY QfS Qfi Qbe QaQ.
Import QYU QY8 QZq QZS QYT Qe2 QJq QPq Qcpx QcqB Qcq1.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Local Abbreviation Yid:=(Yh guestFn_merge_tx_into_block).
Import QcqC Qes4 QeqO.
Lemma YmpK {F} (s t:state 64 F)dir bound:Yj t=Yj s ->steps_now s dir bound ->steps_now t dir bound.
Proof.
intros Same;change(steps_now(Yj s)dir bound ->steps_now(Yj t)dir bound);now rewrite Same.
Qed.
Theorem YmpL {F} (bound:N)Y pk(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor off:let builder:=BuilderKeyBuffer buf in mapped initial ->reached QG.entry_call initial(YNB off)s ->88<=w2n bs ->List.In off[24;8;40;16;48] ->Ya6 s bs pl rows n bo arr tx log builder ->Yj8A Y pk s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(YNB off,s)=(None,t) ->steps_now s directory bound ->steps_now t directory bound.
Proof.
intros builder M At Low In G Cat Front Prior Run.
pose proof G as(hp&old&fresh&Ptr&A&Max&BFit&TFit&B&T&Block&Tx&ND&Rest).
destruct(YeGX off In)as(br&tr&Br&Tr&Bo&To&Width).
assert(Brow:List.In br(block_rows++[YaL]))by(apply in_or_app;auto).
destruct(Ybv s bs _ _ br Block Brow)as(pre&target&post&_& (DS&_)).
destruct(Ybv s tx _ _ tr Tx Tr)as(pre1&source&post1&_& (SS&_)).
rewrite Bo in DS;rewrite To in SS.
destruct(YcQW s t off bs tx(Yo source)(Yo target)(YN _ _(proj1 M)_ _ At)B T DS SS Run)as(en&end_&val&Edge&Dst&Src&Entry&Body&Exit).
assert(Ge:Ya6 en bs pl rows n bo arr tx log builder)by(change(Ya6(Yj en)bs pl rows n bo arr tx log builder);rewrite Entry;exact G).
assert(De:Yl en bs(record_offset br)=Word(Yo target))by(change(Yl(Yj en)bs(record_offset br)=Word(Yo target));rewrite Entry,Bo;exact(proj2 DS)).
assert(Se:Yl en tx(record_offset tr)=Word(Yo source))by(change(Yl(Yj en)tx(record_offset tr)=Word(Yo source));rewrite Entry,To;exact(proj2 SS)).
pose proof(Yj8C Y pk s en bs pl rows n bo arr tx log buf cell directory floor Entry Cat)as(h&parts&records&zones&Dir&Snap&Ix&Floor&Bound&Regions&X&Res&Own).
destruct(YeGV initial en end_ h bs pl rows n bo arr tx log builder buf br tr _ _ val directory parts records zones M(reached_child _ _ _ _ _ _ At Edge)Ge Dir Snap Ix Brow Tr Width De Se Dst Src Body)as(top&more&Grow&Growth&Final&New&Snap' &Ix' &Words).
intros Steps;apply(YmpK end_ t directory bound Exit).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
refine(YmpJ bound Y pk en end_ h top directory parts more records zones bs pl rows n bo arr tx log buf X Low Dir Snap Ix Res Own Final Snap' New ltac:(lia)Dom Byte _(YmpK s en directory bound Entry Steps)).
intros X0 _ Be.
exact(Yiwq X0 _ initial en end_ bs pl rows n bo arr tx log buf br tr _ _ val Low M(reached_child _ _ _ _ _ _ At Edge)Ge Brow Tr Width De Se Dst Src Body Be).
Qed.
Theorem YmpM {F}(bound:N)Y pk(initial s t:state 64 F)bs pl rows n bo arr tx log buf cell directory floor rv:let builder:=BuilderKeyBuffer buf in 88<=w2n bs ->mapped initial ->reached QG.entry_call initial Yid s ->Ya6 s bs pl rows n bo arr tx log builder ->Yj8A Y pk s bs pl rows n bo arr tx log buf cell directory floor ->88<=w2n cell ->w2n cell+8<=w2n bs ->evaluate(Yid,s)=(Some(panSem.Return rv),t) ->steps_now s directory bound ->exists mid,steps_now mid directory bound/\reached Yid s YTb mid/\ evaluate(YTb,mid)=(Some(panSem.Return rv),t) /\ Ya6 mid bs pl rows n bo arr tx log builder/\ Yj8A Y pk mid bs pl rows n bo arr tx log buf cell directory floor/\memory mid cell=memory s cell/\ (Ypx s ->Ypx mid).
Proof.
intros builder Low M Root G C Front Prior R Steps.
assert(Start:reached Yid s Yid s)by(apply reached_root).
assert(Word:memory s cell=memory s cell)by reflexivity.
assert(Empty:Ypx s ->Ypx s)by auto.
do 5(let mid:=fresh "mid" in lazymatch type of R with evaluate(?pg,?st)=_=>let h:=eval hnf in pg in lazymatch h with Seq ?p0 ?q0=>destruct(YaG p0 q0 _ _ _ eq_refl R)as(mid&Run&Rest)end end;lazymatch type of Run with evaluate((panLang.Call _ _ ?args),?st)=_=>lazymatch args with context[panLang.Const(n2w ?off)]=>assert(At:reached Yid s(YNB off)st)by(eapply reached_child;[exact Start|apply seq_left_run]);pose proof(YmpL bound Y pk initial st mid bs pl rows n bo arr tx log buf cell directory floor off M(reached_trans _ _ _ _ _ _ Root At)Low ltac:(cbn[List.In];tauto)G C Front Prior Run Steps)as StepNext;clear Steps;rename StepNext into Steps;destruct(Yj93 Y pk initial st mid bs pl rows n bo arr tx log buf cell directory floor off M(reached_trans _ _ _ _ _ _ Root At)Low ltac:(cbn[List.In];tauto)G C Front Prior Run)as(New&Layout&K);assert(E:Ypx s ->Ypx mid)by(intro Begin;exact(Yg10 initial st mid bs pl rows n bo arr tx log builder cell off M(reached_trans _ _ _ _ _ _ Root At)ltac:(cbn[List.In];tauto)G Front Prior Run(Empty Begin)));clear Empty;rename E into Empty;assert(W:memory mid cell=memory s cell)by(exact(eq_trans K Word));clear Word G C K At;rename W into Word,New into G,Layout into C end end;lazymatch type of Rest with evaluate(?q,mid)=_=>assert(Next:reached Yid s q mid)by(eapply reached_child;[exact Start|apply seq_right_run;exact Run])end;clear Start R Run;rename Next into Start,Rest into R).
lazymatch type of R with evaluate(_,?u)=_=>exists u;split;[exact Steps|]end.
exact(conj Start(conj R(conj G(conj C(conj Word Empty))))).
Qed.
End Qes5.
Module Qes6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDG Qat Qa9 Qau Qc2 QbO Qa0 Qdq QaT Qbm QQ QG QJ QY Qab QU QT QpZ.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import Parameters.
Import Qas8 QM4 Qef QaQ QG Qcv QbU Qaue Qas Qav8 Qkv Qgq QdO QavI QTm QEZ.
Import Qeql QeqO QatG QOQ QKI Qcpx.
Theorem YmpN {F} (bound:N) (X:word 64->N->Prop)out(start en b u z:state 64 F)bs pl rows n bo arr tx log buf hp directory segments records zones f cmd rv:let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YaY en ->List.In(f,cmd)Yqi ->reached YaY en Ybb b ->reached Ybb b cmd u ->evaluate(cmd,u)=(Some(panSem.Return rv),z) ->YcW u hp directory segments records zones ->YyT X u directory out hp segments records zones ->Ymp u hp bs pl rows n bo arr tx log builder segments records zones ->Yj7v u bs tx(YdP(YbE bs pl rows n log bo arr builder tx)tx)X -> (forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxz u bs pl rows n bo arr tx log builder key 20) ->steps_now u directory bound ->steps_now z directory bound.
Proof.
intros builder M Base Root Target B Under Run Dir Own(old&fresh&Bl&Tx&All&Apart)Held Query Steps.
assert(Body:List.In cmd YZB)by(change(List.In cmd(map snd Yqi));apply in_map_iff;exists(f,cmd);auto).
refine(YmnI bound start en u z cmd hp directory segments records zones rv X out Body M Base Root(reached_trans _ _ _ _ _ _ B Under)Own Dir _ Run _ Steps).
- intros key K;destruct(Query key K)as(Fit&Words);split;[|exact Fit].
intros a A;destruct(Words hp old fresh Bl Tx All a A)as(r&p&l&I&S&W).
destruct(proj1(Apart r(in_or_app _ _ _(or_intror I))p l S))as(c&n0&Cover&Low&High).
exists c,n0;split;[exact Cover|unfold YD in*;lia].
- intros key K a A;destruct(proj2(Query key K)hp old fresh Bl Tx All a A)as(r&p&l&I&S&W).
exists p,l;split;[exact(proj1 Held hp old fresh(proj1 Dir)Bl Tx All r(in_or_app _ _ _(or_intror I))p l S)|exact W].
Qed.
End Qes6.
Module Qes7.
Import Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QbU QU Qcv.
Import Parameters.
Import QG QQ QY Qae.
Import SourceSemantics.
Import Qac Qah QaT QaL.
Import lemmas.
Import Qaw QZ Qan Qab Qat Qa0.
Import alignment.
Import QbE Qcx.
Import extra.
Import option.
Import Qe2 Qas.
Import asm.
Import list.
Import alist.
Import Qc1.
Import ffi.
Import QKL Qki QdO QeH QcC QcF Qgq Qkv QED Qev QM4 QU5 QUP QGx QeN QYq QTW Qfc QYj QBZ Qwv QKV Qx6 QXQ QYr QTm QYs QOQ.
Import QV6 Qef.
Import QDG Qa9 Qau Qdq Qbm QpZ QeO QKI QWS QUC QWW Qkt Qc7 QWr QW7 QWX QYk QTG QXB QWe QGd QUI QVv QaM Qdc ProtectedGlobal QaX Qfq Qcq QeZ Qde Qdn QhI QbY QfS Qfi Qbe QaQ.
Import QYU QY8 QZq QZS QYT Qe2 QJq QiL QEZ QPq Qcpx QcqB Qcq1.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Local Abbreviation Yid:=(Yh guestFn_merge_tx_into_block).
Import QcqC Qes5 Qes4 Qes6 QeqO QKI.
Theorem YmpO(bound:N)(Y:word 64->N->Prop)pk input ctxt s0 k body en fin w pl rows n bo arr idx buf(cell:word 64)pins(nib:word 64)lower directory floor:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_withdrawals)body ->reached(Yh guestFn_process_withdrawals)body YaY en ->withdrawal_tables en bo arr idx w ->FLOOKUP(globals en)Ybm=Some(ValWord buf) ->w2n arr+128<=w2n buf ->aligned 3 buf ->w2n buf+64<=w2n(w_ts w) ->w2n YG<=w2n cell ->w2n cell+8<=w2n(w_bs w) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n cell ->map fst pins=[24;32;48] ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(YaY,en)=(None,fin) ->lower<=clock fin ->Ya6 en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)(BuilderKeyBuffer buf) ->Yvp en(w_ts w)pins ->Yj8A Y pk en(w_bs w)pl rows n bo arr(w_ts w)(w_log w)buf cell directory floor ->w2n nib+64<=floor ->w2n YG<=floor ->steps_now en directory bound ->steps_now fin directory bound.
Proof.
intros D start Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut Group Pin Catalog NibFloor SpongeFloor Initial.
set(bs:=w_bs w)in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*;set(builder:=BuilderKeyBuffer buf)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Root At)as ToMerge.
pose proof(YN _ _(proj1 M)_ _ ToMerge)as C.
assert(Low:88<=w2n cell)by(change(w2n YG)with 2701132496 in Floor;lia).
assert(Low88:88<=w2n bs)by(change(w2n YG)with 2701132496 in Floor;lia).
destruct(YXM en fin C Merge)as(b&next&tail&z&val&B&Build&B0&E&E0&TailRun&Last&Clock).
pose proof(YN _ _ C _ _ B)as Cb.
destruct(YeAx b next Cb Build)as(first&mid&Here&Entry&Loop&Tail&Exit).
pose proof Group as(hp0&old&fresh&_&_&_&_&_&_&Ts&Bl&Tx&_&Gr&_).
destruct(Ybv en tx tx_rows fresh(Build_record_table 16 20 24 32)Tx(or_intror(or_introl eq_refl)))as(pre&item&post&Row&Slot&Width&_).
assert(Tb:FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx))by(change(FLOOKUP(globals(Yj b))(strlit "ts")=Some(ValWord tx));rewrite B0;exact Ts).
assert(SlotB:Yan b tx 16(Yo item))by(change(Yan(Yj b)tx 16(Yo item));rewrite B0;exact Slot).
assert(Peer:YNF en bs pl rows n bo arr tx log builder item).
{ split;[exact(proj2 Slot)|exists hp0,old,fresh;split;[exact Bl|split;[exact Tx|split;[exact Gr|]]]].
rewrite Row;apply in_or_app;right;left;reflexivity. }
assert(FrameId:forall x:state 64 HostMemory.HostMemory,Yj(Yj x)=Yj x)by(intros[];reflexivity).
destruct(Y2G en bo arr idx w W(YIt input ctxt s0 k body _ en D Root At))as(KeyId&KeyLow&KeyEnd).
change(w2n bs+80<=w2n(YE bs))in KeyLow.
change(w2n(YE bs)+64<=w2n tx)in KeyEnd.
assert(KeyEarly:w2n(YE bs)+64<=w2n arr+128).
{ pose proof W as(_&_&_&_&_&_&_&_&_&_&_&_&_&Bound&Log&Out&_).
change(w_buf w=YE bs)in KeyId;rewrite<-KeyId;lia. }
set(Q:=fun y:state 64 HostMemory.HostMemory=>Ya6 y bs pl rows n bo arr tx log builder/\Yvp y tx pins/\ YNF y bs pl rows n bo arr tx log builder item/\memory y cell=memory en cell/\ steps_now y directory bound/\Yj8A Y pk y bs pl rows n bo arr tx log buf cell directory floor).
assert(Start:Q(Yj first)).
{ rewrite Entry,B0;split;[exact Group|split;[exact Pin|split;[exact Peer|split;[reflexivity|]]]].
split;[exact Initial|].
exact(Yj8C Y pk en(Yj en)bs pl rows n bo arr tx log buf cell directory floor(FrameId en)Catalog). }
assert(Step:YHg Ybb b Q YbX).
{ intros x out r It Body Good Init.
pose proof Init as(Gx&_&Px&_&_).
assert(Aw:forall aw,Ya x(strlit "aw")aw ->Yl x tx 16=Word aw).
{ pose proof(YeBY b x tx(Yo item)Cb Tb SlotB It)as Saved.
intros aw Loc;unfold Ya in Loc,Saved;rewrite Saved in Loc;injection Loc as<-;exact(proj1 Px). }
pose proof(YN _ _ Cb _ _ It)as Cx.
refine(YNH YbX x Q Cx(fun _=>false)account_scan_writer(YeAy _ x Q Cx _)ltac:(intros q X9;discriminate X9)YbX ltac:(vm_compute;reflexivity)x out r(reached_root _ _)Body Good Init).
intros f vs cmd ls rt Check Lookup u result v Visit Run(Gu&Pu&Present&Cell&Steps&Current).
unfold Ysy in Check;apply existsb_exists in Check as(name&Inside&Id);apply bool_decide_spec in Id;subst name.
pose proof(reached_trans _ _ _ _ _ _ It Visit)as Under.
destruct(Yj8C Y pk(Yj u)u bs pl rows n bo arr tx log buf cell directory floor(eq_sym(FrameId u))Current)as(h&parts&records&zones&Dir&Snapshot&Iu&HeapFloor&FloorBound&Regions&XX&Res&Own).
pose proof Regions as(BlockOwned&TxOwned&CellOwned&BufOwned&CodeOwned).
pose proof Gu as(h' &_&_&Ptr&_&_&_&FitTx&BsU&_).
unfold Yn in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(Change:exists top more rs zs,w2n h<=w2n top/\YpJ h parts records zones more rs zs/\ YcW result top directory more rs zs/\Ymp result top bs pl rows n bo arr tx log builder more rs zs/\ Ya6 result bs pl rows n bo arr tx log builder/\ Yrl result bs pl rows n bo arr tx log builder buf more rs zs/\ (forall a,YFf tx cell pins a ->memory result a=memory u a) /\YKN u result bs pl rows n bo arr tx log builder/\ steps_now result directory bound/\exists X1,Yj89 Y result bs pl rows n bo arr tx log buf X1/\YyT X1 result directory pk top more rs zs).
{ destruct(evaluate_invariants _ _ _ _ Run)as(DomR&_&ByteR&_).
assert(FarBs:w2n bs<=w2n arr+128)by lia. destruct(classical_dec(f=strlit "get_code"))as[->|NCode].
- lookup_merge_table_body Lookup(Yh guestFn_get_code).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)Under))as Mu.
destruct(YIt input ctxt s0 k body _ u D Root(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ B Under)))as(bs' &Name&Key).
change(FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs))in BsU.
rewrite BsU in Name;injection Name as<-.
destruct(YeC9 u result h directory parts records zones bs pl rows n bo arr tx log builder buf v Mu Dir Gu Iu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)Run)as(top&more&Grow&Progress&Final&Tables&GroupResult&Ix&Write).
pose proof(YeBl input ctxt s0 k body en bo arr idx w pl rows n builder cell pins b u result v buf D Root At W Low Before Off B Under Run Gu Pu(Y8O u bs pl rows n bo arr tx log builder buf parts records zones Iu))as(_&_&Keep).
exists top,more,records,zones;refine(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep(conj Write _)))))))).
split;[refine(YmpJ bound Y pk u result h top directory parts more records zones bs pl rows n bo arr tx log buf XX Low88 Dir Snapshot Iu Res Own Final Tables GroupResult Grow DomR ByteR _ Steps)|refine(Yj8D Y pk u result h top directory parts more records zones bs pl rows n bo arr tx log buf XX Low88 Dir Snapshot Iu Res Own Final Tables GroupResult Grow DomR ByteR _)].
all:intros X0 Far Be0.
all:exact(Yiwo X0 _ u result h directory parts records zones bs pl rows n bo arr tx log buf v Low88 Mu Dir Gu Snapshot Key KeyLow KeyEnd KeyEarly(proj1 CodeOwned)(proj2 CodeOwned)ltac:(intros b7 k7 I7;pose proof(Far b7 k7 I7);unfold YU;lia)Run Be0).
- destruct(classical_dec(f=strlit "idx_start_account"))as[->|NIdx].
+lookup_merge_table_body Lookup(Yh guestFn_idx_start_account).
destruct(YeDS input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor)as(top&more&Grow&Progress&GroupResult&Ix&Final&Tables&Keep&Write).
exists top,more,records,zones;refine(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep(conj Write _)))))))).
split;[refine(YmpJ bound Y pk u result h top directory parts more records zones bs pl rows n bo arr tx log buf XX Low88 Dir Snapshot Iu Res Own Final Tables GroupResult Grow DomR ByteR _ Steps)|refine(Yj8D Y pk u result h top directory parts more records zones bs pl rows n bo arr tx log buf XX Low88 Dir Snapshot Iu Res Own Final Tables GroupResult Grow DomR ByteR _)].
all:intros X0 Far Be0.
all:exact(Yiwt X0 _ input ctxt s0 k body en fin w pl rows n bo arr idx buf cell pins nib lower b x u result v h directory parts records zones floor ltac:(intros b7 k7 I7;pose proof(Far b7 k7 I7);lia)Be0 D Root At W KB Arr Align Hi Floor Before Nib NL Off U P Merge Cut B It Visit Aw Run Gu Pu Iu Dir Snapshot BufOwned HeapFloor NibFloor SpongeFloor).
+assert(Names:List.In f(map strlit["add_balance_change";"add_nonce_change";"add_code_change";"bal_remove_change"]))by(cbn[YLL map List.In]in*;intuition congruence).
assert(Target:List.In(f,cmd)Yqi).
{ destruct Names as[<-|[<-|[<-|[<-|[]]]]];first[lookup_merge_table_body Lookup(Yh guestFn_add_balance_change)|lookup_merge_table_body Lookup(Yh guestFn_add_nonce_change)|lookup_merge_table_body Lookup(Yh guestFn_add_code_change)|lookup_merge_table_body Lookup(Yh guestFn_bal_remove_change)];cbn[Yqi List.In];tauto. }
assert(Operand:forall key,Ya u(strlit "addr")key ->w2n key+20<=dimword 64/\Yxz u bs pl rows n bo arr tx log builder key 20).
{ intros key Key.
refine(YeDj start x u f cmd key bs pl rows n bo arr tx log builder(proj1 M) (reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ ToMerge B)It)Target Visit Key Aw Gx _).
intros h0 xs ys q X9 Y9 All Member SlotQ WidthQ.
assert(EqAddr:Yo q=Yo item).
{ pose proof(proj1 Px)as SlotI;change(Yl x tx 16=Word(Yo item))in SlotI.
rewrite SlotQ in SlotI;injection SlotI;auto. }
assert(InI:List.In item ys)by(exact(YeAE x h0 bs pl rows n bo arr tx log builder xs ys item Px X9 Y9 All)).
pose proof(proj1(proj1 All q(in_or_app _ _ _(or_intror Member))))as Qready.
pose proof(proj1(proj1 All item(in_or_app _ _ _(or_intror InI))))as Iready.
pose proof(Yba x h0 h0 q item(YaQ x h0 q Qready) (YaQ x h0 item Iready)EqAddr)as ->.
exact(proj2 Present). }
pose proof(YmpN bound XX pk start en b u result bs pl rows n bo arr tx log buf h directory parts records zones f cmd v M(Yaa _ _ _ D)ToMerge Target B Under Run Dir Own Snapshot(proj1(proj2 Res))Operand Steps)as StepV.
destruct(Yj92 XX pk start en b u result bs pl rows n bo arr tx log buf cell pins h directory parts records zones f vs cmd ls rt v M(Yaa _ _ _ D)ToMerge Floor Before(Ye4t pins Off)Names Lookup B Under Run Gu Iu Pu Dir Own Snapshot BlockOwned TxOwned CellOwned Operand)as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write&Own1&Held1&_);exists top,more,rs,zs;refine(conj Grow(conj Progress(conj Final(conj Tables(conj GroupResult(conj Ix(conj Keep(conj Write _))))))));split;[exact StepV|];destruct Res as(R1&R2&R3);exists XX;exact(conj(conj R1(conj(Held1 XX R2)R3))Own1).
}
destruct Change as(top&more&rs&zs&Grow&Progress&Final&Tables&GroupResult&Ix&Keep&Write&Steps1&X1&Res1&Own1).
split;[exact GroupResult|split;[exact(Ye4q u result tx cell pins Pu(proj1(evaluate_invariants _ _ _ _ Run))Keep)|split]].
- exact(Write item Present).
- split;[change(memory result cell=memory en cell);rewrite(Keep _(or_introl eq_refl));exact Cell|].
split;[exact Steps1|].
apply(Yj8C Y pk result(Yj result)bs pl rows n bo arr tx log buf cell directory floor(FrameId result)).
exists top,more,rs,zs;split;[exact Final|split;[exact Tables|split;[exact Ix|split]]].
+exact(YeA1 h directory parts records zones more rs zs floor HeapFloor FloorBound Progress).
+split;[lia|]. split;[|exists X1;exact(conj Res1 Own1)].
exact(YeDk h parts records zones more rs zs bs tx buf cell Progress ltac:(lia)FitTx ltac:(lia)ltac:(lia)ltac:(lia)Regions). }
pose proof(Ybl8 Ybb b Q outer_guard YbX Step first mid None Here Loop Logic.I Start)as Out.
destruct Out as(Gm&Pins&_&Value&StepsM&Sm).
assert(Outer:List.In 32(map fst pins))by(rewrite Off;cbn[List.In];tauto).
apply in_map_iff in Outer as([off tab] &Eq&Inside);cbn in Eq;subst off.
destruct(Pins 32 tab Inside)as(Slot32&Zero).
assert(Empty:Ypx mid).
{ destruct Gm as(h&xs&ys&_&_&_&_&_&_&T&_);exists tx,tab;exact(conj T(Pins 32 tab Inside)). }
pose proof(eq_trans E0(Exit Empty))as EqTail.
assert(Gt:Ya6 tail bs pl rows n bo arr tx log builder)by(change(Ya6(Yj tail)bs pl rows n bo arr tx log builder);rewrite EqTail;exact Gm).
pose proof(Yj8C Y pk(Yj mid)tail bs pl rows n bo arr tx log buf cell directory floor ltac:(rewrite EqTail;exact(eq_sym(FrameId mid)))Sm)as St.
assert(Et:Ypx tail)by(change(Ypx(Yj tail));rewrite EqTail;exact Empty).
assert(Vt:memory tail cell=memory en cell)by(change(memory(Yj tail)cell=memory en cell);rewrite EqTail;exact Value).
destruct(YmpM bound Y pk start tail z bs pl rows n bo arr tx log buf cell directory floor val Low88 M(reached_trans _ _ _ _ _ _ ToMerge E)Gt St Low Before TailRun(YmpK mid tail directory bound EqTail StepsM))as(m2&Steps2&_&Eval2&G2&S2&K2&EI).
pose proof(Ye4g m2 z val(EI Et)Eval2)as Ez.
apply(YmpK m2 fin directory bound);[|exact Steps2].
rewrite<-Ez;change(Yj(Yj fin)=Yj z);rewrite Last;reflexivity.
Qed.
End Qes7.
Module Qes8.
Import QJ9 QtP.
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
Import QBZ.
Import QUQ QWk.
Import QmO QEc.
Import QWc.
Import QmH QlO QVm QUK QV2 QJ9.
Import QVt QWD Q7m.
Import Q9B.
Import Qa9.
Import Qev Qas QeN QT Qan QH9 Qai QJ Qab QpH QqH QPv QBj QGa QQj QBs QN QG QAW QfA QbU Qae Q69 Qag Qaf QY QaT QDm QTJ Q2B Q2O Qti QdO Q0C QciA QtP QM1 Qcj6 Qat Qcng Qe5 Qcnr Qcno QTs Qq5 Q3k QcjB Qcj9 QR3 QVQ Q2N QKs QlT Q4x.
Import QbU QeN QYj QBZ QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QmH QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import QKL.
Import QXL Qev QX6.
Import QYm.
Import QM4 QYB QfA QYO Qp1 QbY QdO Qab QaQ QT Qag Qan Qaf QJ QN QED Qat QiN Qas QG QY Qae Qai QaT QDm QNq QWZ QmO QYJ QWm Q0M Qa9 Qqh QQb.
Import Qcps Qcno Qcpv Qcpt Qcpu.
Import Qcpy Qcq0 QTs QEc QUL Qcq4 Qcpz Q4l QcjD Qcq5 Qq5 Qcns Qyj QcjB Qti QKs QVC Qcq6 QcqA QcqC Q0D QPq Qt5.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QcqD Qes7 Qes5 Qerh Qer8 Qer1 Qes1 QeqO QeqH Qag.
Theorem YmpP input ctxt s0 kk lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock kk s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmpC start lower.
Proof.
intros D start U P u v bo arr pl rows n bs cell nibu At Run Cut Pl Sp Fit Nib NL SpPl NibPl BsKey((Cat&Cache&Link&Seed&BufO) &Arch&_)_(ix&Index&Cap&L).
assert(Cs:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ Cs _ _ At)as Cu.
destruct(Yj88 input ctxt s0 kk u v lower bo arr pl rows n bs cell nibu D U P At Run Cut Pl Sp Fit Nib NL SpPl NibPl BsKey Cat Cache Link Seed(fun buf Name=>Yj7W u bs buf(Yj7V u bo arr pl rows n bs cell buf BsKey Cat Name)(BufO buf Name)))as(en&fin&idx&w&buf&pins&dir1&floor&Edge&Merge&Frame&Time&Bs&Ready&CacheR&KeyU&Back&Within&KeyW&Ptr&AlU&DomE&ByteE&KeysE&BlockE&Six&Any).
assert(Body:exists body,reached QG.entry_call start(Yh guestFn_process_withdrawals)body/\ reached(Yh guestFn_process_withdrawals)body YaY en).
{ destruct(Yj7a u en Cu Edge)as(body&A&B);exists body;split;[exact(reached_trans _ _ _ _ _ _ At A)|exact B]. }
destruct Body as(body&Root&Inn).
destruct(Yj7T input ctxt s0 kk body en fin w pl rows n bo arr idx buf cell pins nibu lower dir1 floor D Root Inn Sp ltac:(rewrite Bs;exact Fit)NL U P Merge Time Ready CacheR)as(world&item&LiveEn&LiveF&CacheF&Gf&GuardC&BeC).
pose proof Ready as(Wt&Geo&Active&Pin&Off&Scan&NibE&NibF&SpF&CacheE&LinkE).
pose proof Geo as[Gk _ KeyArr BufArr BufAl BufTx FloorArr].
pose proof Wt as(hw&aw&dw&ew&_&_&_&_&_&_&_&_&_&KeyLog&LogBo&BoArr&ArrTx&_).
rewrite KeyW in KeyLog.
pose proof CacheR as(WithinE&_&Fields&_).
rewrite Bs in*;set(tx:=w_ts w)in*;set(log:=w_log w)in*.
assert(Sb:128<=w2n YG)by(vm_compute;discriminate).
assert(Bs88:128<=w2n bs)by lia.
  destruct(Arch _ Ptr AlU)as(ws&item0&buf0&last&hp&dir&origin&packet&registry&regions&records&zones&X&Live&KeyA&Header&Saved&Facts&Clear&Regy).
assert(buf0=buf)by(change(FLOOKUP(globals u)Ybm=Some(ValWord buf))in KeyU;rewrite KeyU in KeyA;now injection KeyA);subst buf0.
destruct(live_cache_unique u ws item0 world item Live(Back world item LiveEn))as(<- & <-).
specialize(Clear tx Ptr).
destruct Regy as(z&h&rowsz&peers0&own&oldTx&Top&Prefix&Extra&InnersZ&Grow&DomZ&ByteZ&Slots&KeptZ&Each).
specialize(Grow tx Ptr).
destruct(Yj96(Yj97 z h bs)peers0)as(peers&Mem&NdM).
set(PP:=scan_reserved last hp dir registry regions X packet)in*.
pose proof(Yj85 u bs arr tx buf item0 last hp dir origin packet registry regions records zones X Ptr Saved Facts Clear z h rowsz peers0 own oldTx Top Grow DomZ ByteZ Slots KeptZ)as ClearP.
destruct(Yj86 u bs arr tx buf item0 last hp dir origin packet registry regions records zones X Ptr Header Saved Facts z h rowsz peers0 own oldTx Top Grow DomZ ByteZ Slots KeptZ Each)as(st&NameS&WidthS&ReadyS&TargetS&StX&ClearQ&SeedQ&TarP).
set(Q:=Y5V z h bs peers0 st)in*.
assert(Kc:Yj8Q u en bs log tx)by exact Any.
pose proof(merge_entry_above u en bs arr log tx ltac:(lia)ltac:(lia)Kc)as Kept.
destruct(Yj8V u en bo arr pl rows n bs cell tx log buf dir1 floor item0 last hp dir origin packet registry regions records zones X z h peers0 st Cat Ptr Kept DomE ByteE KeysE Active Scan Fields Bs88 Within Saved Facts ClearP ClearQ StX SeedQ TarP)as(Ed&BeQ&GuardQ&Reg0).
pose proof(Yj8U u en bo arr pl rows n bs cell tx log buf dir1 floor Cat Ptr Kept DomE ByteE KeysE Active Scan Fields Bs88 _ ClearP)as BeP.
subst dir1.
set(Y:=fun b k=>X b k \/Yn1 z h bs peers0 b k)in*.
pose proof Saved as(ws0&pl0&msg0&Group&Accounts&Private&_&X88&Bal&GrowS&DomS&ByteS&KeptS).
pose proof(GrowS tx Ptr)as Span.
assert(Se:steps_now en dir(w2n ix)).
{ intros p Hp;pose proof Active as(te&_&_&Hte&_&_&_&TxT&_).
unfold Yn in Hte,Hp;rewrite Hte in Hp;injection Hp as<-.
pose proof(YmmW X origin last u hp tx registry regions packet dir(w2n ix)Group Accounts DomS KeptS Span(L dir Bal tx Ptr))as Old.
refine(YmmQ en hp te dir(w2n ix)(w2n ix)ltac:(lia)(N.le_refl _)(YmmV X origin last en hp registry regions packet dir(w2n ix)Group Accounts(eq_trans DomE DomS)_ Old)).
intros c l a J W;exact(eq_trans(proj1 BeP c l a(or_introl J)W)(KeptS c l a J W)). }
destruct(Yj95 Y packet input ctxt s0 kk body en fin w pl rows n bo arr idx buf cell pins nibu lower dir floor D Root Inn Wt Gk BufArr BufAl BufTx Sp ltac:(rewrite Bs;exact Fit)NibE NL Off U P Merge Time ltac:(rewrite Bs;exact Active)Pin ltac:(rewrite Bs;exact Reg0)NibF SpF)as(_&RegF&_).
pose proof(YmpO(w2n ix)Y packet input ctxt s0 kk body en fin w pl rows n bo arr idx buf cell pins nibu lower dir floor D Root Inn Wt Gk BufArr BufAl BufTx Sp ltac:(rewrite Bs;exact Fit)NibE NL Off U P Merge Time ltac:(rewrite Bs;exact Active)Pin ltac:(rewrite Bs;exact Reg0)NibF SpF Se)as Sf.
exists ix;split;[|split;[exact Cap|]].
- exact(eq_trans(Yao _ _(proj1 checked_index)(Yh8,u)Cu ltac:(vm_compute;reflexivity)_ _ Run)Index).
- intros acc Name;destruct RegF as(hf&ps&rs&zs&Dir&_).
change(FLOOKUP(globals(Yj v))(strlit "bal_accounts")=Some(ValWord acc))in Name;rewrite Frame in Name.
change(FLOOKUP(globals fin)(strlit "bal_accounts")=Some(ValWord acc))in Name.
rewrite(proj1(proj2 Dir))in Name;injection Name as<-.
exact(YmpK fin v dir(w2n ix)Frame Sf).
Qed.
End Qes8.
Module Qes9.
Import Classical.
Import Ast HostMemory.
Import QvG QvP Q3p Q38 QY6 QIB Q0x Q2Y Q4k QCB QDX Q37 QJs QkM Q26 QTg Q5J ReceiptHistoryRelocationStep ReceiptHistoryCoveredDestroy Q4y QkY Q5e QVz Q6d QBb Qxs QBc Q5W Q51 QFu Q5V Q2F Q5s QXz QJ3.
Import Q6r Q6G Q5R Q4z QGI QAi QRa QTV QlZ QoQ QWG Qmv QLN Q4v Q0s QTC Q1r QFH.
Import SourceSemantics.
Import finite_map.
Import QZ7 Q6R Q8B QYL QaBh QaYI Qasc Q53 Qa0Z QZH Qa0x QasV QpE Qaa1 QaYF QaoR.
Import words alignment.
Import QciB Qcj4 Q8k Qcj5 QcjD Qcnt Qcnu.
Import Base.
Import Qb8U QVC Qchz Qcqg QaiF Q9v Qazy Qazz Q5r QgI QtU QQf Qb1F QcYc QcYd QZg Qcoi QNI Qceo Qcep Qq1 QqG Q6T Qcfd Qcfc Qcfb QcfT QcY3 Qcfg Qcff Qcfa QrO QcfY QrK QcfX QrJ QcfW QrB QcTd Q8h Qcfk Qcd4 Qcd1 Qcd2 Qcd3 Qcd6 Qcfl QcWv Q60 QcXB Qcft Qcfs Qcg1 Qcg9 QcgG QcYI QcYv Q7R QcZT QYX QcYH Qwz QbES QbBM QbBJ QbBL Q8R QbR5 QQi QZE Q8x QbBr QbBs QbBu QbBz QVF QbR0 QbR1 QbR2 QbR3 QbR4 QPT QAa Q4J Q17 Q0u QHK QyN Q8y QdH QoT Qpy QMs QKr QCO Qsx Qhj Qem QSF Qf0 QmZ MessageFields QG2 QHj QR7 QV0 QBh QXc Qar1 QIY Q4G QAw Qww QP5 QEx QwK Q8G QA1 QbOs Qbgz Qbse Qbst QE1 QbRq Q5Q QUa QXY Qwa QOD QzZ QfF QUk Qr7 QcZW Qbsv Qbsg Qbh0 Q9a QbjE QbS4 QPW Q9o Qbsu Qbsh QcX0 Qbh1 QcQv Q9b Q7X QhV QpI QyS Qb5y Q9X Q9y Qb5z Qb60 Qgk Qjc Q2V.
Import QRp QUo Qlc RunInvCont QLM QhA QiB QJZ QLT QLE QtK QEM Qx4 QEg QIQ QBf LowCells QKU QLq QMj QLA QFD QEC QMa QMb Qr5 QLL QL8 QMN QNy QN3 QN4 QNH QOg QOq Qg2 QMA QgM Qwt QCF QAR QCl QCy QDk QOb QOo QtV QtT QOF QNV QOp QOL QxR QeQ QBR QFE QKJ QLB QEr RmdEffect ShaEffect QPe QJ7 QOR QDq QJf Qke Qkm Qwr QD2 QME QC5 QwW Qmz FirstDirectRows QnC Qhl QEH QTA QjJ QRY QSu QcK Qdx Qby QbM Qum QF4 SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qq3 CoreSites3 Qs9 Qk2 Qf9 QJ0 LinDom LinRel QFt QP2 SiteTracker QbRO QRk QhD Q7l QbRy QPP QQh Qow Quj QbX QCu QtL Qkz QVW QF7 Qadj QeG Qqb QaMp QAJ QCJ QzL QbLt QcZX Qup Qap Qvj Qgp Q2X QAv Qil QiK QnN QmD Qn2 QbF QmV QjF Qna Qng Qpd Qkh QfW Qfp Ql5 QoP Qjv BBPc BBJump BBSwap Qee Qj5 Qgr Qsm Qgs QoX QmN QS7 QcoA QcoB QrQ QcoD QcoE FrameIterationWork Qa3 QaP Qqt QhK Qn6 QqK Qi4 QpX Qo7 Qoz Qpn QgQ Qbu Qa2 QAZ Qrs Q1a Qlj QnZ QcSW Q0O Qne Qh4 QcU5 QpB Qcs QrG Qoo Qlp Qol BBCopy QoF QqC Qn8 QgZ Qbp QnK Qoi QoJ Qq6 QiV QhO Qrn Qrk Qrt Qqc Qp7 Qp5 Qp6 Qyp QfI QcG Q4Z Q7Y.
Import ffi.
Import GasLimit.
Import Submission.
Import Relations.
Import alist.
Import option.
Import ZArith.
Import SourceAllocation Challenge NatE Observations SubmissionModel.
Import Classical_Prop.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qc3z QSB QJc QqO QuY QcII QXX QcIL QcIP Q6K Qc3y QkV Qh5 Q5d QUh Qcpk Qcpl QYj QKV QV6 Qef QYk QXB QUI QaM Qdc ProtectedGlobal QgW Qhy QaX QhI Qb8 QfS Qbe QCf QiF Qnj Qha QgV Qkb QiP QKL QXL QX6 QYm QM4 QYB QYO QbY QaU QaQ QED QiN Qt5 QNq QWZ QYJ QUL QPq QWm Q0D Q0M Qyj Qqh QQb Qchn QJK QaH QKn Qcpr QXq QPz QcqK Qsj Q7r QcvS Qctd QcJ QC6 Q5P QcvM Q1J.
Import panProps.
Import QBZ QWk QmO QEc QWc QmH QlO QVm QUK QV2 QJ9 QVt QWD Q7m QTJ Q2B Q2O QdO QciA Qcj6 Qcng Qac Qcnr Q3k QcjB Qcj9 QR3 Qcns QVQ Q2N QlT Q4x Qti Qq5 Q9B Q0C Qa9 Qas QeN QT QH9 Qai QJ Qab QpH QqH QBj QGa QQj QBs QN Qat QG QAW QfA QbU Q69 Qag Qaf Qah QQ QaT QDm QM1 QtP QPv QUQ QKs QTs Qcnv.
Import Qcnw QY9 Qco0 Qcnc Qc6C Qcnd Qcnf Qaw Qd0o Qd0p Qd0s QUM Q4c Q5j QTO QcvZ Qhv Qcqh Qq2 QkP QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutExtTarget.
Import QI9.OpusSystemCutEntry.
Import Qqc Qp7 Qp6 Qp5 QhO Q2B Q2O QciB QciD Q6T QaT QciE QaP Q5S QgQ Qbp QciI Qcfd Qcfc QcfT Qac QBs QeN Qti Q2N.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import alignment.
Import HostMemory.
Import asm.
Import extra.
Import list.
Import pan_commonProps.
Import SourceSemantics.
Import QQf QciK Qas QT Qaw Qa3 Qah QQ QbF QaH Qai Qaf QJ Qab Qcid Qcim QM1 QC6 QGa QDm QcJ Qi4 QcG QfF QN Qat QG Qa2 Q5j Qt5 QfA QbU QkP Qcnv QY9 Q7r Q4c QcjD QTJ Q3k QpH QcjL QcjR QcjS Qc9j QcjW QcjM QcjP QcjJ QtP QlT QBj Qcjd Qcjc QR3 Qyp QmO QKs Qq5 Q7a Qcnt Qcnu Qcpt Qcpu Qcpv QctW Qcta Qctb QaX Qb8 Qcja Qctc Qctd QcvT QcvS Qco3 Qcpr QKn Qd0s QcvU.
Import QI9.OpusSystemCutRun.
Import QI9.OpusSystemCutLate.
Import QI9.OpusSystemCutBind.
Import Qd1b.OpusSystemCutAreaPublication.
Import Qd1c.OpusSystemCutLaterReady.
Import Qd1d.OpusSystemCutHistoryDriverTables.
Import Qd1d.OpusSystemCutHistoryLaunchHeap.
Import QaX.
Import panLang.
Import QfS.
Import Qd1d.OpusSystemCutFirstScan.
Import Qd1d.OpusSystemCutFirstSeed.
Import Qd1d.OpusSystemCutFirstMark.
Import QI9.OpusSystemCutLater.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import QdJ8 QdJ9 QdJA.
  Import Qerg Qere Qer8 Qer1.
Import Qerh Qerb.
Definition YmpQ(start:S)cutoff:=forall bo arr pl rows n bs cell sys fin rv,YkN start bo pl bs cell ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->cutoff<=clock fin ->Ylr start sys bo arr pl rows n bs cell ->YCG sys ->YCG fin.
Theorem YmpR input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let high:=lower+1 in YC QG.entry_call start high ->YB QG.entry_call start high ->YbI start high ->Yfe start(high+1) ->YmpQ start(high+1).
Proof.
intros D start high U P Seeds Txs bo arr pl rows n bs cell sys fin rv Places Root Run Cut State(idx&Bal&Bound&L).
pose proof(YjMz input ctxt s0 k high D U P bo arr pl rows n bs cell sys fin rv Places Root Run Cut State)as Miss.
pose proof Places as(b&Rb&Pl&_&_&Sponge&Low&_&KeyLo&_).
pose proof State as((Cat&Cache&Link&Seed&Order) &Arch&Addr).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Hist:reached YaM b body sys)by(destruct(YTr sys fin rv(YN _ _(proj1 M)_ _ Root)Run)as(target&Target);destruct(YU1 input ctxt s0 k sys high target D Root Target ltac:(pose proof(evaluate_clock _ _ _ _ Run);lia)U P)as(b1&B1&Path&_);pose proof(YeT start b b1(proj1 M)Rb B1)as<-;exact Path).
destruct(YCe start sys bs arr M(Yaa _ _ _ D)Root Cache)as(v&prev&hp&H&Al&_).
pose proof(Arch hp H Al)as Archive.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
exists idx;split.
- exact(eq_trans(Yao _ _(proj1 checked_index)(body,sys)(proj1 Ms)(proj2 sys_keeps_index)_ _ Run)Bal).
- split;[exact Bound|].
refine(YmoV input ctxt s0 k lower D U P Seeds Txs bo arr pl rows n bs cell sys fin rv idx Places Root Run Cut State Bound _).
intros inc Seen.
assert(Late:Ykk body sys(ValWord(n2w 0))inc)by(right;split;[vm_compute;reflexivity|exact Seen]).
assert(Time:high+1<=clock inc).
{ pose proof(YaP _ _ _ _ Seen)as Ct;rewrite Run in Ct.
destruct(evaluate(Yec,inc))as[r last]eqn:E;cbn[snd]in Ct;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Ymoe input ctxt s0 k b sys inc high bs pl rows n bo arr cell _ D Rb Pl Hist U P Time Late Cat Cache KeyLo Low Miss Seeds Link Seed Order Archive(w2n idx)L)as(inc2&Seen2&Scan).
pose proof(YCf sys inc inc2(proj1 Ms)Seen Seen2)as<-.
exact(conj(eq_trans(proj2(Yaf _ _(proj1 checked_index)_ _ _ _(proj1 Ms)(proj2 sys_keeps_index)Seen))Bal)Scan).
Qed.
End Qes9.
Module QesA.
Import QJ9 QtP QlC.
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
Import QUQ QWk.
Import QmO QEc.
Import QWc.
Import QmH QlO QVm QUK QV2 QJ9.
Import QWD Q7m.
Import Qa9.
Import Qas QeN QT QJ Qab QpH QqH QPv QBj QQj QBs QN Qaz QAW Qae Q69 QaT QTJ Q2B Q2O Qti QdO Q0C QciA QtP QM1 Qcj6 QlC Qat Qcng Qcnr QTs Qq5 Q3k QcjB Qcj9 QR3 QVQ Q2N QKs QlT Q4x.
Import QeN Qef QaM Qdc ProtectedGlobal QaX QhI QfS Qbe QmH QlT QJK QCf QlO QiF Qnj Qha QgV Qkb QiP.
Import Qaz.
Import QKL.
Import QXL QX6.
Import QYm.
Import QYB QYO QbY QdO Qab QaQ QT QJ QN QED Qat QiN Qas Qae QaT QNq QWZ QmO QYJ QWm Q0M Qa9.
Import Qcb.
Import Qcpv Qcpt Qcpu.
Import Qcpy Qcq0 QTs QEc QUL Qcq4 Q4l QcjD Qcns QcjB Qti QKs Qcq6 QcqA QcqC Q0D QPq Qt5 QcqD Qcps Qcq5 Qcpz Qq5 Q7a QQb Qyj Qqh QtP QTJ Q3k.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Import QcqG Qerh Qer8 QeqH.
Theorem YmpS(s t:S)bo arr pl rows n bs cell hp top:Yn s hp ->Yn t top ->w2n hp<=w2n top ->w2n bs+80<=w2n(YE bs) ->memaddrs t=memaddrs s ->FLOOKUP(globals t)(strlit "bal_index")=FLOOKUP(globals s)(strlit "bal_index") ->FLOOKUP(globals t)(strlit "bal_accounts")=FLOOKUP(globals s)(strlit "bal_accounts") ->YbR s bo arr pl rows n bs cell ->Yj9T s t bs hp arr ->YMk s bs arr ->YCG s ->YCG t.
Proof.
intros H T Span KeyLo Dom Id Bal Cat Tar(ws&item&buf&last&hp0&dir&origin&packet&registry&regions&records&zones&X&Live&KeyB&Header&Saved&Sources&Clear&Registry).
pose proof Saved as(ws0&pl0&msg0&Group&Accounts&Private&Data&X88&BalS&GrowS&DomS&ByteS&KeptS).
set(P:=scan_reserved last hp0 dir registry regions X packet)in*.
pose proof Cat as(_&_&_&h1&d1&p1&r1&z1&kb1&fl1&_&_&_&ArrF&_&KeyEnd&_).
assert(KeepP:Ycf P s t).
{ refine(Yit1 s s t bs hp arr P ltac:(lia)ltac:(lia)(Clear hp H)_).
intros q Cq p k Sq _ x Wx;exact(Tar q Cq p k x Sq Wx). }
intros(idx&Key&Cap&L);exists idx;split;[now rewrite Id|split;[exact Cap|]].
intros acc Name ptr Hptr;rewrite Bal,BalS in Name;injection Name as<-.
assert(ptr=top)by(unfold Yn in Hptr,T;rewrite T in Hptr;now injection Hptr);subst ptr.
pose proof(GrowS hp H)as Hp0.
pose proof(YmmW X origin last s hp0 hp registry regions packet dir(w2n idx)Group Accounts DomS KeptS Hp0(L dir BalS hp H))as Old.
refine(YmmQ t hp0 top dir(w2n idx) (w2n idx)ltac:(lia)(N.le_refl _)(YmmV X origin last t hp0 registry regions packet dir(w2n idx)Group Accounts(eq_trans Dom DomS)_ Old)).
intros c l a J W;exact(eq_trans(KeepP c l a(or_introl J)W)(KeptS c l a J W)).
Qed.
End QesA.
Module QesB.
Import QeN Qef QaM Qdc ProtectedGlobal Qhy QaX QhI QfS Qbe QlT QCf QlO QZ1 QiF Qnj Qha QgV Qkb QiP QPq.
Import Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU.
Import Parameters.
Import QG QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw Qan.
Import alignment.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import Qc1.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QYB QYO QbY Qac QaI QdO Qab QaQ QT Qag QU Qcb Qan QQ Qaf Qc4 QJ QN QjP QED Qat Qau QiN Qb9 Qas QG QY Qa9 Qae Qai QaT Qd4 Qqh.
Import HostMemory.
Import Qt5 QNq.
Import QmO QYJ QUL QPq QEc Q0D Q0M Qyj Qa9 Qqh QdO QfL Qb9 QFD Qc3w Qc3a Qc3r QaYp Qc3s Qcb QcIE Qayp Qd4 Qc1 QWm QcYC QlT Qla QjP Qcp QQb Qq2 QcqG Qc3v QcXY QcP QciS QciM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
Import QcqI QesA Qerh Qer8 Qer1.
Theorem YmpT input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell nib target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out checked s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl -> (forall q,FLOOKUP(globals(YcC start))YaF=Some(ValWord q) ->w2n q+64<=w2n pl) ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n(YE bs) ->Ya s(strlit "target")target ->FLOOKUP(globals e)YaF=Some(ValWord nib) ->w2n nib+64<=w2n target ->aligned 3 target ->YI2 s e ->reached checked s ext e ->evaluate(ext,e)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ylr start s bo arr pl rows n bs cell ->YCG s ->YCG t.
Proof.
intros D start Out Site U P SpPl NibPl CellBs KeyLo Tg Nib NibT AlT Direct Visit Run Cut((Cat&Cache&Link&Seed&Buffer) &Arch&AddrK).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as ExtAt.
pose proof(evaluate_clock _ _ _ _ Run)as Ct;pose proof(Yas _ _ _ _ Visit)as Ce.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YhRu start s e lower bo arr pl rows n bs cell M Base U P ltac:(lia)Root Direct Cat CellBs)as(tx&log&buf&dir&floor&target' &J&BufName&Floor&ArrBuf&AlB&High&Target&Addr&Ge&Ce0).
unfold Ya in Tg,Target;rewrite Tg in Target;injection Target as<-.
pose proof(YhRw start s target M Base Root Tg)as Sp.
destruct(Ycvo input ctxt s0 k s target D Root Tg)as(hdr&Name&Near).
pose proof(proj1(proj1 Cat))as Bs;rewrite Bs in Name;injection Name as<-.
assert(Spm:sourceBase<=w2n YG)by(vm_compute;discriminate).
assert(S96:96<=sourceBase)by(vm_compute;discriminate).
pose proof Cat as(_&_&_&h9&d9&parts9&records9&zones9&keybuf9&top9&_&_&_&_&_&KeyEnd&_).
pose proof(YhS2 s e t rv Ms Direct Run)as Globs.
destruct Direct as(mid&ls&rt&Fresh&Ent& ->).
set(e:=set_locals ls(dec_clock mid))in*.
assert(Ts0:lower<=clock s)by lia.
assert(FreshAt:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(YHA bs pl rows n bo arr tx log buf cell dir floor e mid eq_refl(conj Ge Ce0))as(Gm&Cm).
pose proof(YhaK start s mid lower bs pl rows n bo arr tx log buf cell dir floor(Yc0(YhD s))Seed M Base FreshAt U P Ts0 Fresh Cat Gm Cm)as Early.
destruct(YicD bs pl rows n bo arr tx log buf cell dir floor(Yc0(YhD s)tx)CellBs High ltac:(lia)KeyEnd ltac:(lia)input ctxt s0 k out e t target lower rv(fun _=>True)D Out ExtAt(Yic9 bs pl rows n bo arr tx log buf cell dir floor(Yc0(YhD s)tx)mid e eq_refl(conj Gm Early))ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Addr U P(fun _ _ _ _=>Logic.I)Logic.I(fun _ _ _ _ _ _ _ _=>Logic.I)Run Cut)as((Gt&WithinT) &_).
pose proof Gt as(ht&oldt&fresht&Ht&Alt&Hit&_&TxT&BsT&TsT&BlT&TxRows&_&GrT&_).
assert(Gmbs:FLOOKUP(globals e)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx))by(pose proof Gm as(_&_&_&_&_&_&_&_&B9&T9&_);exact(conj B9 T9)).
  assert(Links:Yav mid).
{ apply(Yhqr start s mid lower M Base FreshAt U P Ts0 Fresh);intros block h1 Bg Hh;rewrite Bs in Bg;injection Bg as<-.
split;[lia|split;[|exact Link]].
destruct(Ys3 start s mid lower M Base FreshAt U P Ts0 Fresh)as(base&H&TsMid&_).
pose proof Gm as(_&_&_&_&_&_&BsEnd0&_&_&Tm&_).
unfold Yn in H,Hh;rewrite H in Hh;injection Hh as<-;rewrite Tm in TsMid;injection TsMid as<-;exact BsEnd0. }
assert(LinksT:Yav t).
{ exact(Yirm input ctxt s0 k out e t target lower rv bs pl rows n bo arr tx log buf cell dir floor nib D Out ExtAt Ge Ce0 ltac:(lia)Nib NibT Sp CellBs High KeyEnd ltac:(lia)AlT ltac:(lia)Near Addr U P(Ycc mid e eq_refl Links)Run Cut). }
pose proof(proj2(proj2(LinksT bs tx BsT TsT)))as LinkT.
pose proof Gm as(_&_&_&_&_&_&_&_&_&TsM&_).
pose proof Gm as(hm&_&_&_&_&_&_&TxHm&_).
destruct(Ys3 start s mid lower M Base FreshAt U P Ts0 Fresh)as(base&Hb&TsMid&_&DomM&ByteM&KeepM).
rewrite TsM in TsMid;injection TsMid as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(DomT&_&ByteT&_).
pose proof(proj1(proj1 Cat))as _.
assert(Low:88<=w2n bs)by lia.
assert(BsTx:w2n bs+80<=w2n tx)by lia.
assert(TxHt:w2n tx<=w2n ht)by(pose proof Gt as(h7&_&_&P7&_&_&_&F7&_);unfold Yn in P7,Ht;rewrite Ht in P7;injection P7 as<-;lia).
pose proof(YiaC s mid bs pl rows n bo arr tx(proj1(proj2(proj2 Cat)))Hb Low BsTx DomM ByteM KeepM)as SnapM.
pose proof(Yej s mid e bs tx eq_refl SnapM)as SnapE.
assert(Tar:Yj9T s t bs tx arr).
{ intros q Clear c len x Seg Cell.
pose proof(target_ext_code s q input ctxt s0 k out e t target lower rv bs pl rows n bo arr tx log buf cell dir floor nib D Out ExtAt(Yirk e bs pl rows n bo arr tx log buf target Ge ltac:(lia)Near)Ce0 ltac:(lia)Nib ltac:(lia)ltac:(lia)NibT Sp CellBs High KeyEnd ltac:(lia)AlT ltac:(pose proof(w2n_lt bs);lia)Addr U P Clear SnapE(proj1(Ycc mid e eq_refl Links bs tx(proj1 Gmbs)(proj2 Gmbs)))Run Cut c len x Seg Cell)as Same.
pose proof(proj1 Clear c len Seg);unfold YD in Cell.
exact(eq_trans Same(KeepM x ltac:(lia)ltac:(lia))). }
assert(AlTx:aligned 3 tx)by(destruct(fresh_tx_site_heap start s Qc4.fresh_tx_call M Base eq_refl FreshAt)as(h8&P8&_&_&A8);unfold Yn in Hb,P8;rewrite Hb in P8;injection P8 as<-;exact A8).
refine(YmpS s t bo arr pl rows n bs cell tx ht Hb Ht TxHt KeyLo(eq_trans DomT DomM)_ _ Cat Tar(Arch tx Hb AlTx)).
- refine(eq_trans(Yao _ _(proj1 checked_index)(ext,e)(YN _ _(proj1 M)_ _(reached_trans _ _ _ _ _ _ Out ExtAt))ltac:(vm_compute;reflexivity)_ _ Run)_).
exact(Yao _ _(proj1 checked_index)(Qc4.fresh_tx_call,s)(proj1 Ms)ltac:(vm_compute;reflexivity)_ _ Fresh).
- destruct(Globs(strlit "bal_accounts")ltac:(unfold Yha;cbn[List.In];tauto))as(A&B);congruence.
Qed.
End QesB.
Module QesC.
Import QeN Qef Qkt Qc7 QaM Qdc ProtectedGlobal QaX QhI QfS QhJ Qbe QlT QCf QlO Qb5 QiF Qnj Qha QgV Qkb QiP QPq.
Import Qaz Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QaA QQ.
Import SourceSemantics.
Import lemmas.
Import QZ Qan QcM.
Import alignment.
Import extra.
Import option.
Import Qcb Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QYB QYO QbY Qak QdO Qab QbE Qqm QaQ QT Qcb Qan QQ QJ QN QaA QED Qat Qau QcC Qbm Qbi QiN QcM QZ Qaa Qas Qcr QeF Qa9 Qae QaT QbV QcD QnY QbO Qad Qqh.
Import HostMemory.
Import Qt5 QNq Qfu QlN.
Import QmO QeB QcF QYJ QUL QPq QEc QWm Q0D Q0M Qyj QsY Qld QxT QeF QcD Qqm Qa9 Qqh QQb QPt QUW Qc3n Qc3b QhJ Qagh Qc3c QeH QcC QbE Qcb QnY Qgo Qq2.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Lemma request_state_frame(start s t:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:w2n bs+80<=w2n(YE bs) ->mapped s ->Yj t=Yj s ->Ylr start s bo arr pl rows n bs cell ->Ylr start t bo arr pl rows n bs cell.
Proof.
intros KeyLo M E C;pose proof C as((Cat&_) &_).
pose proof Cat as(_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_).
destruct Journal as(h&key&log&owner&tab&_&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof(proj1 Dir)as H;unfold Yn in H;rewrite H in Alloc;injection Alloc as<-.
assert(G:globals t=globals s)by exact(f_equal(@globals _ _)E).
refine(Yj9H start s t bo arr pl rows n bs cell hp hp M H _(conj(N.le_refl _)(proj2 Range))(fun A=>A)KeyLo(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E)_ _ C).
- unfold Yn;rewrite G;exact H.
- intros a _ _ _;exact(f_equal(fun z=>memory z a)E).
- intros k _;now rewrite G.
Qed.
  Theorem append_block_state(start s t:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell rv:mapped s ->w2n pl+64<=w2n bo ->w2n bs+80<=w2n bo -> (forall idx,YE9 s bo arr idx ->w2n idx<8) ->(forall hp,Yn s hp ->aligned 3 hp) ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->Yj7X start s bo arr pl rows n bs cell ->Yj7X start t bo arr pl rows n bs cell.
Proof.
intros M PlBefore BsBo Bound Al0 Run(Cat&Cache&Link&Seed&Buf).
pose proof(YhRp s t bo arr pl rows n bs cell rv M PlBefore Bound Cat Run)as CatT.
pose proof Cat as((Bs&_) & (idx&Journal) &Indexed&hp&directory&parts&records&zones&keybuf&floor&Dir&_&Address&Arr&KbName&KeyEnd&Block&_&Keybuf&_).
pose proof(proj1 Dir)as H;pose proof(Al0 hp H)as Alhp;pose proof(Bound idx Journal)as Small.
pose proof(Ycxt _ _ _ _ Journal)as Output.
pose proof Journal as(h0&key0&log0&bs0&tab0&Old&_&_&_&_&_&_&BoArr&Out&_).
unfold Yn in Old;rewrite H in Old;injection Old as<-.
destruct Out as(_&_& (q0&Q0&Fit&Hi) &_);rewrite H in Q0;injection Q0 as<-.
destruct(YeeD s t hp bo arr idx rv M H Output Small Run)as(top&Gl&Grow&_&_).
pose proof(YeeF s t hp bo arr idx rv M H Output Small Run)as Keep.
assert(T:Yn t top)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Span:w2n hp<=w2n top<=w2n Yy)by lia.
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite Gl,FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(Names:forall k,List.In k Yha ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;apply Keys;intros ->;revert In;vm_compute;intuition discriminate. }
assert(Below:forall b len,w2n b+len<=w2n bo ->w2n b+len<=w2n hp ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len B1 B2;apply(Keep b len B2);unfold YU;left;lia. }
assert(Safe:forall b len,w2n arr+128<=w2n b ->w2n b+len<=w2n hp ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len B1 B2;apply(Keep b len B2);unfold YU;right;lia. }
pose proof Indexed as(h4&log4&bk&items&r4&P4&_&_&_&_&_&Bind&Group&_&Bounds&_).
unfold Yn in P4;rewrite H in P4;injection P4 as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl)))as HB.
assert(BoR:YDn bs pl rows n log4 bo arr bk bo 72)by(unfold YDn,YbE,journal_output_regions,YLt;auto 12).
assert(ArrR:YDn bs pl rows n log4 bo arr bk arr 128)by(unfold YDn,YbE,journal_output_regions,YLt;auto 12).
assert(ItemKeep:forall q,List.In q items ->forall b len,YV q b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros q In b len Sg;pose proof(Ydw s hp q b len(proj1(proj1 Group q In))Sg)as(_&Roof).
pose proof(proj2(proj1 Group q In)bo 72 b len BoR Sg)as A1;pose proof(proj2(proj1 Group q In)arr 128 b len ArrR Sg)as A2.
apply(Keep b len Roof);unfold YU in*;tauto. }
assert(BindT:List.Forall2(YaU t bs)(block_rows++[YaL])items)by(exact(ProofBatch0075.QUW.YeeH s t bs hp items ltac:(lia)Dom(Below bs 80 BsBo ltac:(lia))Bind)).
assert(ItemReady:forall q,List.In q items ->YaB t top q).
{ intros q In;pose proof(proj1(proj1 Group q In))as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Ygu s t hp top _ _ _(table_lanes q)_ Content(proj1 Span)Width eq_refl Dom Byte _).
intros b n0 a Sg;exact(ItemKeep q In b n0 Sg a). }
assert(LinkT:YcB t bs).
{ destruct Link as(h1&item&P&Cell&R&Width).
unfold Yn in P;rewrite H in P;injection P as<-.
assert(In0:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ _ _ Bind In0)as(pre&q&post&ListEq&Sq&_).
assert(In:List.In q items)by(rewrite ListEq;apply in_elt).
pose proof(YaQ s hp q(proj1(proj1 Group q In)))as Ready.
assert(E:item=q).
{ apply(Yba s hp hp item q(proj1 R)Ready).
pose proof(proj2 Cell)as C1;pose proof(proj2 Sq)as Q;cbn[YaL record_offset]in Q;congruence. }
subst item;exists top,q;split;[exact T|split;[split;[rewrite Dom;exact(proj1 Cell)|]|split;[|exact Width]]].
- unfold Yl;rewrite(Below bs 80 BsBo ltac:(lia));[exact(proj2 Cell)|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(YrR t hp top q(proj1 Span));apply(Yfc s t hp q R Dom Byte).
intros b len x Sg C;exact(ItemKeep q In b len Sg x C). }
destruct Cache as(h1&world&item&Ptr&Work&Wc&Place&Gap).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Wlo:sourceBase<=w2n world).
{ pose proof(proj1 Work);assert(sourceBase<=w2n YG)by(vm_compute;discriminate);lia. }
pose proof(Yl7 s hp world item Wlo Wc)as CFit.
pose proof Wc as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yl in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(CFit world 40(or_introl(conj eq_refl eq_refl)))as WFit.
assert(WcT:YbY t top world item).
{ refine(Yjd s t hp top world item Wc(proj1 Span)(Keys(strlit "ws")ltac:(discriminate))Dom Byte _).
intros b len a Reg C;specialize(CFit b len Reg).
destruct Reg as[(-> & ->)|Sg];[refine(Below world 40 _ _ a C);lia|].
destruct(Gap b len Sg)as[Early|[Late _]];[refine(Below b len _ _ a C)|refine(Safe b len _ _ a C)];lia. }
assert(CacheT:YdM start t bs arr).
{ exists top,world,item;refine(conj T(conj Work(conj WcT(conj _ _)))).
- exists lo,hi;split;[exact Min|].
apply(Yr7 s t world bs lo hi(Yo item)Forest Eq Room).
intros a L R;refine(Below a 8 _ _ a _);[lia|lia|unfold YD;lia].
- intros b len Sg;destruct(Gap b len Sg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
intros z xs Slots Ready.
assert(E:xs=items)by(exact(Yv9 t z top bs _ xs items Slots BindT Ready ItemReady)).
subst xs;exact(Sep hp items Bind(fun q I=>proj1(proj1 Group q I))). }
assert(LiveS:Yay s world item)by(exists hp;split;[exact H|split;[exact Alhp|split;[lia|exact(conj Wlo Wc)]]]).
assert(LiveT:aligned 3 top ->Yay t world item)by(intro Altop;exists top;split;[exact T|split;[exact Altop|split;[lia|exact(conj Wlo WcT)]]]).
assert(OutT:forall b len,YhD s b len ->YhD t b len).
{ intros b len O w q Lq;pose proof Lq as(h3&P3&Altop&_).
unfold Yn in P3,T;rewrite T in P3;injection P3 as<-.
exact(Yj6u s t world item b len LiveS(LiveT Altop)O w q Lq). }
assert(Sub:forall b len,Yc0(YhD s)hp b len ->Yc0(YhD t)top b len)by(intros b len(L&O);split;[lia|exact(OutT b len O)]).
split;[exact CatT|split;[exact CacheT|split;[exact LinkT|split]]].
- intros h2 dir H2 Name;unfold Yn in H2,T;rewrite T in H2;injection H2 as<-.
rewrite Names in Name by(unfold Yha;cbn[List.In];tauto).
destruct(Seed hp dir H Name)as(h3&ps&rs&zs&D&Pieces&Ix&Ls).
pose proof(proj1 D)as P3;unfold Yn in P3;rewrite H in P3;injection P3 as<-.
assert(dir=directory)by(pose proof(proj1(proj2 Dir))as Q;rewrite Name in Q;injection Q;auto);subst dir.
destruct Indexed as(h5&log5&bk5&items5&r&P5&_&_&_&_&_&_&_&_&_&Nr&_&Late&Rr&_&_).
unfold Yn in P5;rewrite H in P5;injection P5 as<-.
set(need:=Yud s hp directory).
assert(PieceKeep:forall b len,YeW s hp directory ps need zs b len ->forall a,YD b len a ->memory t a=memory s a).
{ intros b len Pc;pose proof(YHR s hp directory ps parts records zs zones b len Dir Pc)as Q.
destruct(Yon s hp directory parts records zones Dir b len Q)as(_&_&Last).
pose proof(Ywb s hp directory parts records zones floor(proj2(proj2(proj2(proj2(proj2 Dir)))))Address b len Q)as Begin.
refine(Safe b len _ Last);lia. }
pose proof(YNb s hp directory ps rs zs D)as Dm.
assert(RowsKeep:YhZq s hp directory ps need zs(Yc0(YhD s)hp)).
{ split;[|split;[exact Ix|]].
- intros b len Pc;exact(Pieces b len(YHR s hp directory ps ps rs zs zs b len D Pc)).
- intros ad R k;exact(Ls ad(R _ _ _ D)k). }
assert(IxT:YaB t top r).
{ pose proof Rr as(Base&Width&Wide&Content).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
refine(Ygu s t hp top _ _ _(table_lanes r)_ Content(proj1 Span)Width eq_refl Dom Byte _).
intros b n0 a Sg;pose proof(Ydw s hp r b n0 Rr Sg)as(Lo&Hi2);refine(Safe b n0 _ Hi2 a);lia. }
exists top,ps,need,zs;split.
+refine(YqC s t hp top directory ps ps need zs Dm M Dom Byte T(proj1 Span)(or_introl eq_refl)_ PieceKeep).
apply Names;unfold Yha;cbn[List.In];tauto.
+destruct(YhZr s t hp top directory ps ps need zs _ r Dm RowsKeep PieceKeep Nr(Names(Yag false)ltac:(unfold Yha;cbn[List.In];tauto))Rr IxT)as(A&B&C).
split;[intros b len Pc;exact(Sub b len(A b len Pc))|split].
*intros q Nq Rq b len Seg;exact(Sub b len(B q Nq Rq b len Seg)).
*intros ad R j;exact(YEL t _ _ ad _ _ Sub(C ad R j)).
- intros buf Name w q Lq;rewrite Names in Name by(unfold Yha;cbn[List.In];tauto).
pose proof Lq as(h3&P3&Altop&_);unfold Yn in P3,T;rewrite T in P3;injection P3 as<-.
destruct(live_cache_unique t world item w q(LiveT Altop)Lq)as(<- & <-);exact(Buf buf Name world item LiveS).
Qed.
  Import Qerh Qer8 Qeqx.
Theorem YmpU(start s t:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell rv:mapped s ->w2n pl+64<=w2n bo ->w2n(YE bs)<=w2n bo ->w2n bs+80<=w2n(YE bs) -> (forall idx,YE9 s bo arr idx ->w2n idx<8) ->(forall hp,Yn s hp ->aligned 3 hp) ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->Ylr start s bo arr pl rows n bs cell ->YCG s ->YCG t.
Proof.
intros M PlBefore KeyBo KeyLo Bound Al0 Run(Base&Arch&Addr).
pose proof Base as(Cat&Cache&_).
pose proof Cat as((Bs&_) & (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_&_&_&_&KeyEnd&_).
pose proof(proj1 Dir)as H;pose proof(Bound idx Journal)as Small.
pose proof(Ycxt _ _ _ _ Journal)as Output.
pose proof Journal as(h0&key0&log0&bs0&tab0&Old&_&_&_&_&_&_&BoArr&Out&_).
unfold Yn in Old;rewrite H in Old;injection Old as<-.
destruct Out as(_&_& (q0&Q0&Fit&Hi) &_);rewrite H in Q0;injection Q0 as<-.
destruct(YeeD s t hp bo arr idx rv M H Output Small Run)as(top&Gl&Grow&_&_).
pose proof(YeeF s t hp bo arr idx rv M H Output Small Run)as Keep.
assert(T:Yn t top)by(unfold Yn;rewrite Gl,FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
intros(idx0&Bal&Limit&L);exists idx0;split;[rewrite Gl,FLOOKUP_UPDATE;exact Bal|split;[exact Limit|]].
intros acc Name ptr Hptr.
assert(E:ptr=top)by(unfold Yn in Hptr,T;rewrite T in Hptr;now injection Hptr).
subst ptr;rewrite Gl,FLOOKUP_UPDATE in Name.
assert(Nm:FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc))by exact Name.
refine(YmnU s t bs arr hp top acc(w2n idx0)H ltac:(lia)Dom _ Nm(Arch hp H(Al0 hp H))(L acc Nm hp H)).
intros a Low E W;refine(Keep a 8 E _ _ a _);[| |unfold YD;lia].
all:unfold YU;lia.
Qed.
Theorem YmpV(start s t:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell cap g args:let call:=panLang.Call(Some(None,None))(strlit "requests_append")args in mapped s ->w2n pl+64<=w2n bo ->w2n(YE bs)<=w2n bo ->w2n bs+80<=w2n(YE bs) ->cap<8 ->YrF s bo arr cap -> (forall hp,Yn s hp ->aligned 3 hp) ->Ylr start s bo arr pl rows n bs cell ->evaluate(If g call panLang.Skip,s)=(None,t) ->YCG s ->YCG t.
Proof.
intros call M Before KeyBo KeyLo Cap Count Al State Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:Flag;[|rewrite evaluate_eqn in Run;injection Run as<-;auto].
unfold call in Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "requests_append")=Some([(strlit "type_byte",One);(strlit "data",One);(strlit "n",One)],(Yh guestFn_requests_append,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(EnCount:YrF en bo arr cap)by(exact(counted_same bo arr s en cap eq_refl eq_refl eq_refl eq_refl Count)).
assert(Bound:forall idx,YE9 en bo arr idx ->w2n idx<8)by(intros idx J;pose proof(YhRq en bo arr cap idx EnCount J);lia).
intro Limits.
exact(YmpU start en z bo arr pl rows n bs cell rv M Before KeyBo KeyLo Bound Al Body(request_state_frame start s en bo arr pl rows n bs cell KeyLo M eq_refl State)Limits).
Qed.
End QesC.
Module QesD.
Import QeN Qef QaM Qdc ProtectedGlobal QgW QaX Qax QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Qaz.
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
Import QG QQ QY.
Import SourceSemantics.
Import Qac.
Import lemmas.
Import QeP.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QYB QYO QT4 QtR Qp1 QbY Qac QeV QeP QdO Qab Qbs QdK Qe8 Qd5 QaQ QT QU QlG QQ QJ QN QED Qat QiN Qas QG QY Qa9 Qae QaT Qav Qad Qr1 Qqh Qtp.
Import HostMemory.
Import Qt5 QNq.
Import QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh.
Import Qc3m QdO Qc3o.
Import QaYw Qp1 Qc3k QaZc QiE QaYF QeP Qc3l Qc3j.
Import Qaay.
Import QN QT QJ QaM ProtectedGlobal Qav.
Import QQ QY QgW Qae Qad QaT QG QU Qax Qbs Qac QaX Qb8 QeV Qd5 Qe8 Qab QdK QaYc QaYu QlG Qc3W Qc3T Qc3Y Qc3X Qc3a Qc3b Qc3c Qc3q Qf7 Qlc Qdc QxW Q4Z Qc3x Qr5 Qc3p QQb QPz QcqJ Qq2.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Definition request_heap_site(p:prog 64):=match p with|DecCall v _ f _ _=>bool_decide(v=strlit "dep")&&bool_decide(f=strlit "alloc") |If _(panLang.Call(Some(None,None))f _)panLang.Skip=>bool_decide(f=strlit "requests_append") |_=>false end.
Example request_heap_writers:forallb(YaD request_heap_site writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example request_heap_init:forallb(YaD request_heap_site Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma request_heap_aligned {F}(start s:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->request_heap_site p=true ->reached QG.entry_call start p s ->forall hp,Yn s hp ->aligned 3 hp.
Proof.
intros M B Mark At hp H.
destruct(YCP request_heap_site request_heap_writers request_heap_init ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)start s p M B Mark At)as(q&Hq&_&_&Al).
unfold Yn in H;rewrite H in Hq;injection Hq as<-;exact Al.
Qed.
Definition keeps_request_count {F}(s t:state 64 F)bo arr:=forall cap,YrF s bo arr cap ->YrF t bo arr cap.
Import Qerh Qer8 Qeqx.
Theorem YmpW(start s sys:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:let alloc:=DecCall(strlit "dep")One(strlit "alloc")[panLang.Const(n2w 8)]YhRi in w2n bs+80<=w2n(YE bs) ->base_addr start=n2w sourceBase ->mapped start ->reached QG.entry_call start alloc s ->reached alloc s sysbody sys ->Ylr start s bo arr pl rows n bs cell ->exists t,reached alloc s YqX t/\reached YqX t sysbody sys/\ Ylr start t bo arr pl rows n bs cell/\ (YCG s ->YCG t) /\ keeps_request_count s t bo arr.
Proof.
intros alloc KeyLo Base M Site R Catalog;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Ycw7 BlockAllocate(strlit "dep")[panLang.Const(n2w 8)]YhRi s sys Ms eq_refl R)as(pc&ls&sh&value&fin&Ent&Body&At&Rest).
destruct Ent as(vs&Args&Look&Tick);change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Ms)in Look;change(YPt BlockAllocate)with(strlit "alloc")in Look;rewrite Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Yd8 entry fin(n2w 8)(ValWord value)(proj1 Ms)eq_refl Body)as(hp&H&Grow&Hi&Eq&Mem&G)end;injection Eq as<-.
pose proof Catalog as(((_& (idx&Journal) &_) &_) &_).
destruct Journal as(old&key&log&owner&tab&Ptr&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (base&Pb&End&Lim) &_).
change(Yn s value)in H;unfold Yn in H,Ptr;rewrite H in Ptr,Pb;injection Ptr as<-;injection Pb as<-;specialize(Grow Lim).
set(b:=set_var(strlit "dep")(ValWord value)(set_locals(locals s)fin))in*.
destruct(YhRj _ _ b sys Rest)as(A&R1).
destruct(YhRj _ _ _ sys R1)as(B&R2).
destruct(YhRj _ _ _ sys R2)as(C&R3).
lazymatch type of R3 with reached _ ?st _ _=>set(en:=st)in*end.
pose proof(reached_trans _ _ _ _ _ _ Site At)as E0;pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ E0 A)B)C)as E.
assert(Men:mapped en)by(exact(path_mapped _ _ _ _ M E)).
assert(Inv:Yd3F s en value).
{ exists value,(n2w 0),(n2w 0),(Yac value(n2w 8)).
split;[unfold en,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split;[unfold en,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|split]]].
- constructor;change(w2n(n2w 0:word 64))with 0 in*;lia.
- split;[exact G|intros a _;exact(f_equal(fun m=>m a)Mem)]. }
destruct(YZv en sys QaYw.request_loop YqX ltac:(discriminate)eq_refl Men R3)as(t&Run&Sub&Visit).
destruct(YhRg HostMemory.HostMemory s en t value Men Inv Run)as(d&used&cap&next&_&_&_&Bounds&Frame).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists t;split.
- exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ A(reached_trans _ _ _ _ _ _ B(reached_trans _ _ _ _ _ _ C Visit)))).
- split;[exact Sub|].
assert(Count:keeps_request_count s t bo arr).
{ intros limit(j&Small&State);exists j;split;[exact Small|].
apply(Yd3G s t bo arr j value next H State Frame);[destruct Bounds;lia| |].
- rewrite Dom,(proj2 Men);symmetry;exact(proj2 Ms).
- rewrite Byte;change(be fin=be s);exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))). }
destruct Frame as(Globals&Keep).
assert(Top:Yn t next)by(unfold Yn;rewrite Globals,FLOOKUP_UPDATE;reflexivity).
assert(Alv:aligned 3 value)by exact(request_heap_aligned start s alloc M Base ltac:(vm_compute;reflexivity)Site value H).
split;[|split;[|exact Count]].
2:{ intros(idxL&KeyL&SmallL&OldL);exists idxL;split.
- rewrite Globals,FLOOKUP_UPDATE;exact KeyL.
- split;[exact SmallL|].
intros dir Named hp PtrL.
rewrite Globals,FLOOKUP_UPDATE in Named.
assert(EhpL:hp=next)by(unfold Yn in PtrL,Top;rewrite Top in PtrL;now injection PtrL).
subst hp.
assert(NameL:FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord dir))by exact Named.
refine(YmnU s t bs arr value next dir(w2n idxL)H _ _ _ NameL(proj1(proj2 Catalog)value H Alv)(OldL dir NameL value H)).
+destruct Bounds;lia.
+rewrite Dom,(proj2 Men);symmetry;exact(proj2 Ms).
+intros a _ Below _;exact(Keep a Below). }
apply(Yj9H start s t bo arr pl rows n bs cell value next Ms H Top).
+destruct Bounds;lia.
+intros _;exact Alv.
+exact KeyLo.
+rewrite Dom,(proj2 Men);symmetry;exact(proj2 Ms).
+rewrite Byte;change(be fin=be s);exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Body)))).
+intros a _ Below _;exact(Keep a Below).
+intros name Member;rewrite Globals,FLOOKUP_UPDATE.
assert(name<>strlit "heap_ptr").
{ revert Member;clear;intros J ->;revert J;vm_compute;intuition discriminate. }
destruct(decide _);congruence.
+exact Catalog.
Qed.
Local Lemma YmpX(start:state 64 HostMemory.HostMemory)k sh expr q bo arr pl rows n bs cell:w2n bs+80<=w2n(YE bs) ->mapped start -> (forall s sys,reached QG.entry_call start q s ->reached q s sysbody sys ->Ylr start s bo arr pl rows n bs cell ->exists t,reached q s YqX t/\reached YqX t sysbody sys/\ Ylr start t bo arr pl rows n bs cell/\ (YCG s ->YCG t) /\ keeps_request_count s t bo arr) ->forall s sys,reached QG.entry_call start(Dec k sh expr q)s ->reached(Dec k sh expr q)s sysbody sys ->Ylr start s bo arr pl rows n bs cell ->exists t,reached(Dec k sh expr q)s YqX t/\reached YqX t sysbody sys/\ Ylr start t bo arr pl rows n bs cell/\ (YCG s ->YCG t) /\ keeps_request_count s t bo arr.
Proof.
intros KeyLo M Tail s sys At R Cat.
destruct(Ya3 _ _ _ _ R)as[(Bad&_)|(part&u&Edge&Next)];[discriminate Bad|].
inversion Edge;subst.
destruct(Tail _ _(reached_child _ _ _ _ _ _ At Edge)Next(request_state_frame start s(set_var k val s)bo arr pl rows n bs cell KeyLo(path_mapped _ _ _ _ M At)eq_refl Cat))as(t&To&Rest&Ct&Lim&Keep).
exists t;split;[|split;[exact Rest|split;[exact Ct|split;[exact Lim|]]]].
2: { intros cap C;apply Keep;exact(counted_same bo arr s(set_var k val s)cap eq_refl eq_refl eq_refl eq_refl C). }
eapply reached_trans;[eapply reached_child;[apply reached_root|exact Edge]|exact To].
Qed.
Theorem YmpY(start s sys:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:w2n bs+80<=w2n(YE bs) ->base_addr start=n2w sourceBase ->mapped start ->reached QG.entry_call start Yg5 s ->reached Yg5 s sysbody sys ->Ylr start s bo arr pl rows n bs cell ->exists t,reached Yg5 s YqX t/\reached YqX t sysbody sys/\ Ylr start t bo arr pl rows n bs cell/\ (YCG s ->YCG t) /\ keeps_request_count s t bo arr.
Proof.
intros KeyLo B M;revert s sys.
do 3(apply YmpX;[exact KeyLo|exact M|]).
intros s sys;apply(YmpW start s sys bo arr pl rows n bs cell KeyLo B M).
Qed.
End QesD.
Module QesE.
Import QeN Qef QaM Qdc ProtectedGlobal QgW QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QG QQ.
Import SourceSemantics.
Import Qac.
Import lemmas.
Import QeP.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QYB QYO QT4 QtR Qp1 QbY Qac QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT QlG QQ QJ QN QED Qat QiN Qas QG Qa9 Qae QaT Qr1 Qqh Qtp.
Import HostMemory.
Import Qt5 QNq.
Import QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh.
Import Qc3m QdO Qc3o.
Import QaYw Qp1 Qc3k QaZc QiE QaYF QeP Qc3l.
Import QN QT QJ QaM ProtectedGlobal.
Import QQ QgW Qae QaT QG Qac QaX Qb8 QeV Qd5 Qe8 Qab QdK QaYc QaYu QlG Qc3W Qc3T Qc3Y Qc3X Qc3a Qc3b Qc3c Qc3q Qlc Qdc Q4Z Qc3x Qr5 Qc3p QQb QPz QcqJ Qq2.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import QesC QesD Qerh Qer8.
Lemma YmpZ(s t:state 64 HostMemory.HostMemory):memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->YCG s ->YCG t.
Proof.
intros M G A(idx&I&Cap&L);exists idx;split;[now rewrite G|split;[exact Cap|]].
intros acc Name hp H;unfold Yn in H;rewrite G in Name,H.
specialize(L acc Name hp H).
destruct s,t;cbn in M,A;subst;exact L.
Qed.
Section RequestSuffix.
Local Abbreviation F:=HostMemory.HostMemory.
Context(start:state 64 F)(lower:N)(bo arr pl rows n bs cell:word 64).
Local Definition catalog(s:state 64 F):= (Ylr start s bo arr pl rows n bs cell/\YCG s).
Hypothesis KeyLo:w2n bs+80<=w2n(YE bs).
Hypothesis BlockLow:w2n(YE bs)<=w2n bo.
Hypothesis Base:base_addr start=n2w sourceBase.
Local Abbreviation counted s cap:=(YrF s bo arr cap).
Local Definition inv(s:state 64 F)cap:=forall t:state 64 F,memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->counted t cap/\catalog t.
Local Lemma use_inv s cap:inv s cap ->counted s cap/\catalog s.
Proof. intro I;exact(I s eq_refl eq_refl eq_refl eq_refl). Qed.
Local Lemma put_inv s cap:mapped s ->counted s cap ->catalog s ->inv s cap.
Proof.
intros M Count(Cat&Limits)t W G A B;assert(M0:mapped s)by exact M;split;[exact(counted_same bo arr s t cap W G A B Count)|].
pose proof Cat as(((_& (idx&Journal) &_&hp&directory&parts&records&zones&keybuf&floor&Dir&_) &_) &_).
destruct Journal as(h&key&log&owner&tab&H&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
pose proof(proj1 Dir)as H';unfold Yn in H,H';rewrite H' in H,Alloc;injection Alloc as<-.
split;[|exact(YmpZ s t W G A Limits)].
refine(Yj9H start s t bo arr pl rows n bs cell hp hp M H' ltac:(unfold Yn;now rewrite G) (conj(N.le_refl _)(proj2 Range)) (fun A=>A)KeyLo A B _ _ Cat).
- intros a _ _ _;now rewrite W.
- intros nm _;now rewrite G.
Qed.
Theorem Ympa:mapped start ->w2n pl+64<=w2n bo -> (forall s sys,reached QG.entry_call start checked_body s ->reached checked_body s sysbody sys ->lower<=clock sys ->catalog s ->catalog sys) -> (forall cap s t rv,cap<=4 ->reached QG.entry_call start checked_body s ->evaluate(checked_body,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->counted s cap ->catalog s ->counted t cap/\catalog t) ->forall s sys,reached QG.entry_call start YqX s ->reached YqX s sysbody sys ->lower<=clock sys ->counted s 0 ->catalog s ->catalog sys.
Proof.
intros M Earlier Inside Returned.
assert(Stable:forall s t cap,memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->inv s cap ->inv t cap).
{ intros s t cap W G A B I z Wz Gz Az Bz;apply I;congruence. }
assert(Checked:forall cap key args q,cap<=4 ->YhRl start lower inv catalog cap q ->YhRl start lower inv catalog cap(DecCall key One(strlit "process_checked_system_transaction")args q)).
{ intros cap key args q Bound Tail.
apply(YhRn start lower inv Stable M catalog _ _ _ _ _ _[(strlit "target",One)]checked_body One).
- vm_compute;reflexivity.
- intros s sys At Reach Cut I;exact(Inside s sys At Reach Cut(proj2(use_inv s cap I))).
- intros s ls sh t rv e _ _ At Run Cut I;destruct(use_inv e cap I)as(C&V).
destruct(Returned cap e t rv Bound At Run Cut C V)as(Ct&Vt).
exact(put_inv t cap(YI _ _ _ _ Run(path_mapped _ _ _ _ M At))Ct Vt).
- exact Tail. }
assert(Guard:forall cap g args,cap<8 ->YhRk start lower inv cap(cap+1)(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)).
{ intros cap g args Bound s t At Run Cut I;destruct(use_inv s cap I)as(C&V).
pose proof(path_mapped _ _ _ _ M At)as Ms;apply(put_inv t(cap+1)(YI _ _ _ _ Run Ms)).
- exact(YhR7 s t bo arr cap g args Ms Bound C Run).
- destruct V as(V&Ix);split.
2:{ exact(YmpV start s t bo arr pl rows n bs cell cap g args Ms Earlier BlockLow KeyLo Bound C(request_heap_aligned start s(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)M Base ltac:(vm_compute;reflexivity)At)V Run Ix). }
exact(Yj9O start s t bo arr pl rows n bs cell cap g args Ms Earlier BlockLow KeyLo Bound C(request_heap_aligned start s(If g(panLang.Call(Some(None,None))(strlit "requests_append")args)panLang.Skip)M Base ltac:(vm_compute;reflexivity)At)V Run). }
assert(Tail:YhRl start lower inv catalog 0 YqX).
{ repeat first[eapply(YhRm start lower inv M catalog);[discriminate|reflexivity|apply Guard;lia|] |apply Checked;[lia|]].
apply(YhRo start lower inv M catalog);reflexivity. }
intros s sys At Reach Cut C V;exact(Tail s sys At Reach Cut(put_inv s 0(path_mapped _ _ _ _ M At)C V)).
Qed.
End RequestSuffix.
End QesE.
Module QesF.
Import QeN Qef QaM Qdc ProtectedGlobal Qbw QgW Qhy QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QZ1 QiF Qnj Qha QgV Qkb QiP QPq.
Import Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU.
Import Parameters.
Import QG QQ.
Import SourceSemantics.
Import Qac.
Import lemmas.
Import QeP.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import Qc1.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QYB QYO QT4 QtR Qp1 QbY Qak Qac QaI QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT Qag QU QlG QQ Qaf Qc4 QJ QN QED Qat QiN Qas QG Qa9 Qae Qai QaT QkH Qad Qr1 Qqh Qtp.
Import HostMemory.
Import Qt5 QNq.
Import QYJ QUL QPq QEc Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QdO QFD QaYc Qc3w Qc3a Qc3T QaYu Qc3r Qc3Y Qc3W Qc3q Qc3s Qayp QaX Qc1 QWm QPz QvK QcYC QlT Qc3Z Qc3X QkH QtT QaNd QtV Qak Qad QQb QcqI Qc3c Qq2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=checked.
Local Abbreviation sysbody:=unchecked.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
  Example post_fork_keeps_nibble:keeps_key YaF YsS YEb=true.
Proof. vm_compute;reflexivity. Qed.
Import QcqJ QesE Qerh Qer8 Qeqx.
Lemma Ympb(s t:state 64 HostMemory.HostMemory):Yj t=Yj s ->YCG s ->YCG t.
Proof. intro F;exact(YmpZ s t(f_equal memory F)(f_equal globals F)(f_equal memaddrs F)). Qed.
Section Geometry.
Context(start:state 64 HostMemory.HostMemory)(bo arr pl rows n bs cell:word 64).
Hypothesis KeyLo:w2n bs+80<=w2n(YE bs).
Local Abbreviation R s:=(Ylr start s bo arr pl rows n bs cell).
Local Abbreviation level s:=(forall hp,Yn s hp ->aligned 3 hp).
Lemma Ympc s t rv:mapped s ->Ya s(strlit "n")(n2w 8) ->level s ->evaluate(Yh guestFn_alloc,s)=(Some(panSem.Return rv),t) ->R s ->YCG s ->YCG t.
Proof.
intros M Arg Al Run Cat.
pose proof Cat as(((_& (idx&Journal) &_) &_) &_).
destruct Journal as(h&key&log&hdr&tab&H&_&_&_&_&_&_&_& (_&_& (q&Q&Fit&Hi) &_) &_).
unfold Yn in H;rewrite H in Q;injection Q as<-.
destruct(Yd8 s t(n2w 8)rv(proj1 M)Arg Run)as(p&Ptr&Grow&Limit&Out&Mem&G).
rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
intros(i&Id&Cap&L);exists i;split;[rewrite G,FLOOKUP_UPDATE;exact Id|split;[exact Cap|]].
intros acc Name ptr Hptr;rewrite G,FLOOKUP_UPDATE in Name.
assert(ptr=Yac h(n2w 8))by(unfold Yn in Hptr;rewrite G,FLOOKUP_UPDATE in Hptr;now injection Hptr).
subst ptr;specialize(Grow Hi).
assert(Nm:FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc))by exact Name.
refine(YmnU s t bs arr h(Yac h(n2w 8))acc(w2n i)H ltac:(lia)D _ Nm(proj1(proj2 Cat)h H(Al h H))(L acc Nm h H)).
intros a _ _ _;now rewrite Mem.
Qed.
Lemma Ympd ready wrapper:mapped ready ->level ready ->follows_route Y7b YL1 ready YT9 wrapper ->R ready ->YCG ready ->YCG wrapper.
Proof.
intros M Al Route Cat Ix;pose proof(proj1 M)as C.
destruct Route as(p&mid& [= <-] &Step&q&after& [= <-] &Entry&_& ->).
change(child_run(Seq Ycvz Ycw0)ready Ycw0 mid)in Step;inversion Step;subst.
match goal with H:evaluate(Ycvz,_)=(None,_) |- _=>apply Ycw1 in H;subst end.
change(child_run(DecCall(strlit "empty")One(strlit "alloc")[panLang.Const(n2w 8)]YOD)ready YOD wrapper)in Entry.
inversion Entry;subst;match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&Args&Look&Tick)end.
all:change(Some[ValWord(n2w 8)]=Some vs)in Args;injection Args as<-.
all:assert(Fn:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity);unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look].
- injection Look as Bad _ _;discriminate Bad.
- injection Look as BodyEq LocEq RtEq;subst.
lazymatch goal with Run:evaluate(_,?en)=(Some(panSem.Return ?rv),?fin) |- _=>change(evaluate(Yh guestFn_alloc,en)=(Some(panSem.Return rv),fin))in Run;assert(Se:R en)by(exact(request_state_frame start ready en bo arr pl rows n bs cell KeyLo M eq_refl Cat));pose proof(Ympc en fin rv M eq_refl Al Run Se(Ympb ready en eq_refl Ix))as Last;eapply(Ympb fin _);[reflexivity|exact Last]end.
Qed.
Theorem Ympe s sys lower:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yj9f start bo arr pl rows n bs cell s lower -> (forall e fin rv,YI2 s e ->reached checked s ext e ->evaluate(ext,e)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->R s ->YCG s ->YCG fin) ->reached QG.entry_call start checked s ->reached checked s unchecked sys ->lower<=clock sys ->R s ->YCG s ->YCG sys.
Proof.
intros M B U P Ext Keep At Visit Cut Cat Ix.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YhQt s sys Ms Visit)as(wrapper&Way&Last).
pose proof(YhR6 wrapper sys(YN _ _(proj1 Ms)_ _(YdD _ _ _ _ _ Way))Last)as Exit.
pose proof(Yas _ _ _ _ Last)as Cw.
rewrite<-forward_site_shape in Way.
change(follows_route(seq_second::binding_tail::Y7b) (Seq Qq9.fresh_tx_call Ycv0)s YT9 wrapper)in Way.
destruct Way as(b&mid& [= <-] &First&q&z& [= <-] &Binding&Rest).
pose proof(reached_child _ _ _ _ _ _(reached_root checked s)First)as MidPath.
inversion First;subst.
change(child_run(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]YL1)mid YL1 z)in Binding.
pose proof(path_mapped _ _ _ _ Ms MidPath)as Mm.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ext,Comb[One;One])))by(vm_compute;reflexivity).
assert(FreshAt:reached QG.entry_call start Qc4.fresh_tx_call s)by(eapply reached_child;[exact At|apply seq_left_run]).
assert(MidCut:lower<=clock mid).
{ pose proof(YdD _ _ _ _ _ Rest)as W.
pose proof(Yas _ _ _ _ W);pose proof(Yas _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ mid)Binding));lia. }
inversion Binding;subst;match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof E as Ent;destruct E as(vs&Args&Look&Tick)end.
all:pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mm)Fn Look)as Eq.
- discriminate Eq.
- subst.
lazymatch goal with Run:evaluate(ext,?en)=(Some(panSem.Return ?rv),?fin) |- _=>assert(EAt:reached checked s ext en)by(eapply reached_child;[exact MidPath|eapply bound_run;exact Ent]);pose proof(Yas _ _ _ _(YdD _ _ _ _ _ Rest))as Time;change(clock wrapper<=clock fin)in Time;assert(Direct:YI2 s en)by(unfold YI2;eexists mid,_,_;split;[eassumption|split;[exact Ent|reflexivity]]);destruct(Ext en fin rv Direct EAt Run ltac:(lia)Cat)as(Done&Level);pose proof(YI _ _ _ _ Run(path_mapped _ _ _ _ Ms EAt))as Mf;lazymatch type of Rest with follows_route _ _ ?ready _ _=>assert(Rc:R ready)by(exact(request_state_frame start fin ready bo arr pl rows n bs cell KeyLo Mf eq_refl Done));assert(Mr:mapped ready)by(exact Mf);pose proof(Keep en fin rv Direct EAt Run ltac:(lia)Cat Ix)as Ifin;pose proof(Ympd ready wrapper Mr Level Rest Rc(Ympb fin ready eq_refl Ifin))as Wc;exact(Ympb wrapper sys Exit Wc)end end.
Qed.
End Geometry.
End QesF.
Module QesG.
Import QeN Qef QaM Qdc ProtectedGlobal Qhy QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QiF Qnj Qha QgV Qkb QiP QPq.
Import Qaz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Import Parameters.
Import QG QQ QY.
Import SourceSemantics.
Import Qah.
Import lemmas.
Import Qaw QZ Qan QeP.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import Qc1.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QYB QYO QT4 QtR Qp1 QbY QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT Qan QlG QQ QJ QN QED Qat QiN QZ Qas QG QY Qa9 QaT Qd4 Qr1 Qqh Qtp.
Import HostMemory.
Import Qt5 QNq.
Import QYJ QUL QPq QEc QWm Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh.
Import Qc3m QdO Qc3o.
Import QaYw Qp1 Qc3k QaZc QiE QaYF QeP Qc3l.
Import QN QT QJ QaM ProtectedGlobal.
Import QQ QY Qhy Qah QaT QG Qaw QaX Qb8 QeV Qd5 Qe8 Qab QdK QaYc QaNd QaYu QlG Qc3W Qc3T Qc3Y Qc3X Qc3a Qc3b Qc3c Qc3q Qc3w Qan Qc1 QZ Qlc Qdc Q4Z Qc3x Qr5 Qc3p Qd4 QQb QPz QcqJ Qq2.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation Yg5:=(Yh guestFn_process_general_purpose_requests).
Import Qes2 QesE QesD Qerh QcqK Qhv QXq QxA.
Definition Ympf(start:state 64 HostMemory.HostMemory)lower:Prop:=forall bo arr pl rows n bs cell,YkN start bo pl bs cell ->w2n YG<=w2n pl -> (forall nib,FLOOKUP(globals(YcC start))YaF=Some(ValWord nib) ->w2n nib+64<=w2n pl) ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n(YE bs) -> (forall e dest,reached QG.entry_call start checked_body e ->reached checked_body e sysbody dest ->lower<=clock dest ->Ylr start e bo arr pl rows n bs cell ->YCG e ->YCG dest) /\ (forall cap e t rv,cap<=4 ->reached QG.entry_call start checked_body e ->evaluate(checked_body,e)=(Some(panSem.Return rv),t) ->lower<=clock t ->YrF e bo arr cap ->Ylr start e bo arr pl rows n bs cell ->YCG e ->YCG t).
Theorem Ympg input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Ymw start lower ->Ympf start lower ->YmpF start lower.
Proof.
intros D start Systems Checked entry dest bo arr pl rows n bs cell Root Reach Cut U P Sponge Order Cell KeyLo Places Word C L.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
destruct(Yj9m input ctxt s0 k entry dest lower bo arr pl rows n bs cell D Root Reach Cut U P KeyLo(proj1(proj1 C)))as(Pl&Low).
assert(Ext:forall checked,reached QG.entry_call start checked_body checked ->Yj9f start bo arr pl rows n bs cell checked lower).
{ intros checked At e fin rv Direct Visit Run Time Cc.
destruct(YOn start checked checked_body(evaluate_decls_functions _ guestAst s0 D)eq_refl eq_refl At)as(out&Out&Site).
exact(Yj9c input ctxt s0 k out checked e fin lower rv bo arr pl rows n bs cell D Out Site U P Sponge Order Cell KeyLo Direct Visit Run Time Cc). }
destruct(YmpY start entry dest bo arr pl rows n bs cell KeyLo Base M Root Reach C)as(t&To&Rest&Cat&Lim&Count).
destruct(Checked bo arr pl rows n bs cell Places Sponge Order Cell KeyLo)as(Inside&Ret).
refine(proj2(Ympa start lower bo arr pl rows n bs cell KeyLo Low Base M Pl _ _ t dest(reached_trans _ _ _ _ _ _ Root To)Rest Cut(Count 0(YhS4 entry bo arr pl rows n bs cell(n2w 0) (proj1(proj1 C))Word))(conj Cat(Lim L)))).
- intros checked target At Site Time(Table&K);split;[|exact(Inside checked target At Site Time Table K)].
exact(Yj9g start bo arr pl rows n bs cell KeyLo checked target lower M Base U P(Ext checked At)At Site Time Table).
- intros cap checked z rv Small At Eval Time Ct(Table&K).
enough(YrF z bo arr cap/\Ylr start z bo arr pl rows n bs cell)as(A&B)by exact(conj A(conj B(Ret cap checked z rv Small At Eval Time Ct Table K))).
refine(Yj9h input ctxt s0 k checked z lower rv bo arr pl rows n bs cell cap D KeyLo At Eval Time U P(Ext checked At)_ Ct Table).
intros en fin v Visit Ev Te(idx&Bound&Out)Se.
assert(Step:Ylr start fin bo arr pl rows n bs cell/\Yl fin bo 64=Yl en bo 64).
{ pose proof Places as(b&Rb&PlB&Ws&Bs&Sw&LowCell&SpPl&Key&BoLo).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Rq.
destruct(Systems bo arr pl rows n bs cell en fin v Places Rq Ev Te Se)as(Early&Join&Mark&Link&Refresh&Passed).
exact(Yj9M input ctxt s0 k b en fin v lower bs pl rows n bo arr cell D U P Rb PlB Rq Ev Te ltac:(lia)LowCell KeyLo Early Join Mark Link(proj1(proj1 Se))Refresh Passed(proj2(proj2 Se))). }
destruct Step as(Sf&Gf).
split;[exists idx;split;[exact Bound|]|exact Sf].
exact(YPv fin bo arr pl rows n bs cell idx(proj1(proj1 Sf))(eq_trans Gf(YeeM en bo arr idx Out))).
Qed.
End QesG.
Module QesH.
Import QeN Qef QaM Qdc ProtectedGlobal Qbw Qhy QaX QhI Qi7 QiW Qi5 Qb8 QiE QjQ QjT QjC QgC QfS Qbe QlT QCf QlO QZ1 QiF Qnj Qha QgV Qkb QiP QPq.
Import Qaz Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qag.
Import Parameters.
Import QG QQ QY.
Import SourceSemantics.
Import Qac Qah.
Import lemmas.
Import Qaw Qan QeP.
Import alignment.
Import extra.
Import option.
Import Qas Qt5.
Import asm.
Import list.
Import alist.
Import Qc1.
Import ffi.
Import QKL.
Import QXL QX6.
Import QYm.
Import QNq QYB QYO QT4 QtR Qp1 QbY Qac QaI QeV QeP QdO Qab QdK Qe8 Qd5 QaQ QT Qag Qan QlG QQ QJ QN QED Qat QiN Qb9 Qas QG QY Qa9 Qai QaT Qd4 QkH Qr1 Qqh Qtp.
Import HostMemory.
Import Qt5 QNq.
Import QYJ QUL QPq QEc Q0D Q0M Qyj Qr1 Q0U Qa9 Qqh QdO Qb9 QFD QaYc Qc3w Qc3a Qc3T QaYu Qc3r Qc3Y Qc3W Qc3q Qd4 QaX Qc1 QWm QPz QvK QcYC QlT Qc3Z Qc3X QkH QaNd QtV QQb QcqI Qc3c Qq2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Strategy opaque[Yo0 sys_allowed].
Local Abbreviation checked:=(Yh guestFn_process_checked_system_transaction).
Local Abbreviation unchecked:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation checked_body:=checked.
Local Abbreviation sysbody:=unchecked.
Local Abbreviation ext:=(Yh guestFn_ext_code_of).
  Example post_fork_keeps_nibble:keeps_key YaF YsS YEb=true.
Proof. vm_compute;reflexivity. Qed.
Import Q4Z QcqJ Qes9 QesB QesF QesG Qerh Qer8.
Theorem Ymph input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yaq out ->reached Yaq out checked s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl -> (forall q,FLOOKUP(globals(YcC start))YaF=Some(ValWord q) ->w2n q+64<=w2n pl) ->w2n cell+8<=w2n bs ->w2n bs+80<=w2n(YE bs) ->YI2 s e ->reached checked s ext e ->evaluate(ext,e)=(Some(panSem.Return rv),t) ->lower<=clock t ->Ylr start s bo arr pl rows n bs cell ->YCG s ->YCG t.
Proof.
intros D start Out Site U P SpPl NibPl CellBs KeyLo Direct Visit Run Cut R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yaa _ _ _ D)as Base.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as Root.
pose proof(evaluate_clock _ _ _ _ Run);pose proof(Yas _ _ _ _ Visit).
destruct(YhRu start s e lower bo arr pl rows n bs cell M Base U P ltac:(lia)Root Direct(proj1(proj1 R))CellBs)as(tx&log&buf&dir&floor&target&_&_&_&_&_&_&Tg&_).
destruct(Yj9b start s target M Base Root Tg)as(Al&Nibs).
destruct(Nibs _ _ Visit)as(nib&Nib&Low).
exact(YmpT input ctxt s0 k out s e t lower rv bo arr pl rows n bs cell nib target D Out Site U P SpPl NibPl CellBs KeyLo Tg Nib Low Al Direct Visit Run Cut R).
Qed.
Theorem Ympi input ctxt s0 k lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->YmpQ start lower ->Ympf start lower.
Proof.
intros D start U P Inside bo arr pl rows n bs cell Places Sponge Order Cell KeyLo.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Ext:forall checked,reached QG.entry_call start checked_body checked ->Yj9f start bo arr pl rows n bs cell checked lower).
{ intros checked At e fin rv Direct Visit Run Time Cc.
destruct(YOn start checked checked_body(evaluate_decls_functions _ guestAst s0 D)eq_refl eq_refl At)as(out&Out&Site).
exact(Yj9c input ctxt s0 k out checked e fin lower rv bo arr pl rows n bs cell D Out Site U P Sponge Order Cell KeyLo Direct Visit Run Time Cc). }
assert(Keep:forall entry en,reached QG.entry_call start checked entry ->reached checked entry unchecked en ->lower<=clock en ->Ylr start entry bo arr pl rows n bs cell ->YCG entry ->YCG en).
{ intros entry en Root Reach Time.
refine(Ympe start bo arr pl rows n bs cell KeyLo entry en lower M(Yaa _ _ _ D)U P(Ext entry Root)_ Root Reach Time).
intros e t rv Direct Visit Run Cut C.
destruct(YOn start entry checked(evaluate_decls_functions _ guestAst s0 D)eq_refl eq_refl Root)as(out&Out&Site).
exact(Ymph input ctxt s0 k out entry e t lower rv bo arr pl rows n bs cell D Out Site U P Sponge Order Cell KeyLo Direct Visit Run Cut C). }
split;[exact Keep|].
intros cap entry t v Small Root Run Cut Count C L.
destruct(YhR1 entry t v Run)as(w&last&Way&Body&Frame&Clock).
pose proof(YdD _ _ _ _ _ Way)as WayR.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root WayR))as Mw.
destruct(YhRt w last v Mw Body)as(en&fin&rv&Local&Eval&EntryFrame&FinFrame&SameClock).
pose proof(reached_trans _ _ _ _ _ _ WayR Local)as Reach.
pose proof(evaluate_clock _ _ _ _ Eval)as Time.
assert(Ce:Ylr start en bo arr pl rows n bs cell).
{ exact(Yj9g start bo arr pl rows n bs cell KeyLo entry en lower M(Yaa _ _ _ D)U P(Ext entry Root)Root Reach ltac:(lia)C). }
assert(Final:Yj t=Yj fin)by(now rewrite Frame).
exact(Ympb fin t Final(Inside bo arr pl rows n bs cell en fin rv Places(reached_trans _ _ _ _ _ _ Root Reach)Eval ltac:(lia)Ce(Keep entry en Root Reach ltac:(lia)C L))).
Qed.
End QesH.
