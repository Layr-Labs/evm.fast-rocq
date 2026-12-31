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
Module QaGN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qaa Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaD QhC QtE QnV Qaz Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaY Qaa QU.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Lemma YbxV {F}(s t:state 64 F)ret:evaluate(Yh guestFn_ssz_fail,s)<>(Some(panSem.Return ret),t).
Proof.
intro E;change(evaluate(Seq(Raise(strlit "SszErr")(loc "code"))(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(FLOOKUP(eshapes s)_),(eval s(loc "code"));try discriminate;destruct(_&&_)%bool;discriminate.
Qed.
Definition YbxW:prog 64:=If(Cmp Lower(loc "len")(panLang.Const(n2w 540)))(discard "ssz_fail"[panLang.Const(n2w 50)])panLang.Skip.
Lemma YbxX {F}(s t:state 64 F)ret n:code s=Yi ->Ya s(strlit "len")n ->evaluate(decoder,s)=(Some(panSem.Return ret),t) ->540<=w2n n.
Proof.
intros C Len Run;set(tail:=match decoder with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq YbxW tail,s)=(Some(panSem.Return ret),t))in Run.
destruct(YaE YbxW tail s t ret eq_refl Run)as(u&Gate&_).
unfold YbxW,loc in Gate;rewrite evaluate_eqn in Gate;cbn[evaluate_body eval]in Gate;rewrite Len in Gate;cbn[ValWord word_cmp]in Gate;rewrite word_lo_w2n in Gate;change(w2n(n2w 540:word 64))with 540 in Gate.
destruct(N.ltb_spec(w2n n)540)as[Low|Good]in Gate;[|lia].
change(evaluate(discard "ssz_fail"[panLang.Const(n2w 50)],s)=(None,u))in Gate.
destruct(YbM _ _ _ _ _ Gate Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Body&_).
assert(Fn:FLOOKUP Yi(strlit "ssz_fail")=Some([(strlit "code",One)],(Yh guestFn_ssz_fail,One)))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
exfalso;eapply YbxV;exact Body.
Qed.
Lemma YbxY {F}(s t:state 64 F)ret(raw n bound:word 64):code s=Yi ->Ya s(strlit "len")n ->evaluate(decoder,s)=(Some(panSem.Return ret),t) ->w2n raw+w2n n<=w2n bound ->w2n(raw+n2w 32)%w+27<=w2n bound.
Proof. intros C L E Fit;pose proof(YbxX s t ret n C L E);rewrite Yo by(pose proof(w2n_lt bound);lia);lia. Qed.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import Qw4 Qgv.
Import list.
Import option.
Definition YbxZ(bits:N)(e:exp 64):=forall F(s:state 64 F)v,eval s e=Some v ->exists w,v=ValWord w/\w2n w<2^bits.
Lemma Ybxa x y bits:0<bits ->x<2^bits ->y<2^bits ->N.lor x y<2^bits.
Proof.
intros B X Y;destruct(N.eq_dec x 0)as[->|Nx];[rewrite N.lor_0_l;exact Y|].
destruct(N.eq_dec y 0)as[->|Ny];[rewrite N.lor_0_r;exact X|].
destruct(N.eq_dec(N.lor x y)0)as[->|Nz];[lia|].
apply(proj2(N.log2_lt_pow2(N.lor x y)bits ltac:(lia)));rewrite N.log2_lor;apply N.max_lub_lt;[apply(proj1(N.log2_lt_pow2 x bits ltac:(lia))),X|apply(proj1(N.log2_lt_pow2 y bits ltac:(lia))),Y].
Qed.
Lemma Ybxb e:YbxZ 8(LoadByte e).
Proof.
intros F s v V;cbn[eval]in V;destruct(eval s e)as[[[a]| | ]|]in V;try discriminate V.
destruct(mem_load_byte _ _ _ _)as[x|]in V;try discriminate V;injection V as<-.
exists(w2w x);split;[reflexivity|unfold w2w;rewrite w2n_n2w;pose proof(w2n_lt x)as X;change(w2n x<256)in X;rewrite N.mod_small;[exact X|change(w2n x<18446744073709551616);lia]].
Qed.
Lemma Ybxc e bits shift:shift<64 ->YbxZ bits e ->YbxZ(bits+shift)(panLang.Shift ast.Lsl e(panLang.Const(n2w shift))).
Proof.
intros Small Bound F s v V;cbn[eval]in V;destruct(eval s e)as[x|]eqn:First in V;try discriminate V.
destruct(Bound F s x First)as(w& -> &Fit);change(option.OPTION_MAP ValWord(wordLang.word_sh ast.Lsl w(w2n(n2w shift:word 64)))=Some v)in V;rewrite w2n_n2w,N.mod_small in V by(change(shift<18446744073709551616);lia).
unfold wordLang.word_sh in V;change(dimindex 64)with 64 in V;rewrite(proj2(N.leb_gt _ _)Small)in V;rewrite andb_false_r in V;injection V as<-.
exists(word_lsl w shift);split;[reflexivity|unfold word_lsl;change(dimindex 64-1)with 63;destruct(N.ltb_spec 63 shift);[lia|]].
rewrite w2n_n2w,N.pow_add_r;eapply N.le_lt_trans;[apply N.mod_le;discriminate|apply N.mul_lt_mono_pos_r;[pose proof(N.pow_nonzero 2 shift ltac:(discriminate));lia|exact Fit]].
Qed.
Lemma Ybxd small big e:small<=big ->YbxZ small e ->YbxZ big e.
Proof. intros Le B F s v V;destruct(B F s v V)as(w& -> &W);exists w;split;[reflexivity|eapply N.lt_le_trans;[exact W|apply N.pow_le_mono_r;lia]]. Qed.
Lemma Ybxe {F}(s:state 64 F)bits es:0<bits ->List.Forall(YbxZ bits)es ->forall ws,extra.OPT_MMAP(eval s)es=Some ws ->exists words0,ws=map ValWord words0/\ w2n(FOLDR word_or(n2w 0)words0:word 64)<2^bits.
Proof.
intros B All;induction All as[|e es E Rest IH];intros ws V;cbn[extra.OPT_MMAP]in V.
- injection V as<-;exists[];split;[reflexivity|change(0<2^bits);pose proof(N.pow_nonzero 2 bits ltac:(discriminate));lia].
- destruct(eval s e)as[v|]eqn:Ev in V;try discriminate V;destruct(extra.OPT_MMAP(eval s)es)as[tail|]eqn:T in V;try discriminate V;injection V as<-.
destruct(E F s v Ev)as(w& -> &W);destruct(IH tail T)as(words0& -> &Fold).
exists(w::words0);split;[reflexivity|cbn[FOLDR];unfold word_or at 1;rewrite w2n_n2w;eapply N.le_lt_trans;[apply N.mod_le;discriminate|apply Ybxa;assumption]].
Qed.
Lemma Ybxf es bits:0<bits ->List.Forall(YbxZ bits)es ->YbxZ bits(Op Or es).
Proof.
intros B All F s v V;cbn[eval]in V;destruct(extra.OPT_MMAP(eval s)es)as[ws|]eqn:E in V;try discriminate V.
destruct(Ybxe s bits es B All ws E)as(words0& -> &W).
destruct(EVERY _ _)in V;try discriminate V.
assert(Ids:MAP(fun x:panSem.v 64=>match x with Val(Word w)=>w|_=>ARB end)(map ValWord words0)=words0)by(clear -words0;induction words0 as[|w ws IH];[reflexivity|cbn[MAP map ValWord];f_equal;exact IH]).
rewrite Ids in V;injection V as<-;eexists;split;[reflexivity|exact W].
Qed.
End QaGO.
Module Q5y.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN Qdb QaX QaO Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qbc Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QU.
Import asm.
Import Qw4 Qgv.
Import list.
Import QaGO.
Definition Ybxg:=Yh guestFn_ssz_split_var_list.
Definition Ybxh:=match declaration_named(strlit "first")Ybxg with Some p=>p|_=>panLang.Skip end.
Definition Ybxi:=match Ybxh with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition Ybxj:=match Ybxh with Dec _ _ _ b=>b|_=>panLang.Skip end.
Example installed_split_first:YbxZ 32 Ybxi.
Proof.
apply Ybxf;[reflexivity|].
constructor;[apply(Ybxd 8 32);[lia|apply Ybxb]|].
constructor;[apply(Ybxd(8+8)32);[lia|apply Ybxc;[reflexivity|apply Ybxb]]|].
constructor;[apply(Ybxd(8+16)32);[lia|apply Ybxc;[reflexivity|apply Ybxb]]|].
constructor;[apply(Ybxd(8+24)32);[lia|apply Ybxc;[reflexivity|apply Ybxb]]|constructor].
Qed.
Definition Ybxk:=match declaration_named(strlit "count")Ybxj with Some(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition Ybxl:=match find_binding(strlit "arr")Ybxk with Some p=>p|_=>panLang.Skip end.
Definition Ybxm(p:prog 64):=match p with DecCall k _ f[Panop Mul[Var Local n;panLang.Const stride]] (Dec i _ _(Dec prev _ _ _))=>bool_decide(k=strlit "arr")&&bool_decide(f=strlit "alloc")&&bool_decide(n=strlit "count")&&(w2n stride=?16)&&bool_decide(prev=strlit "prev")|_=>false end.
Lemma Ybxn:unique_route[declaration_tail;seq_second;declaration_tail;seq_second]Ybxm Ybxh Ybxl.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ybxo {F}(start last:state 64 F):code start=Yi ->reached QG.entry_call start Ybxl last ->exists count,Ya last(strlit "count")count/\w2n count<1073741824.
Proof.
intros C At;destruct(YeO _ _ _ _ _ _ Ybxn C At)as(s&Site&q1&u& [= <-] &D1&q2&v& [= <-] &Guard&q3&w& [= <-] &D2&q4&z& [= <-] &Lim&_& ->).
inversion D1;subst;inversion Guard;subst;inversion D2;subst;inversion Lim;subst.
lazymatch goal with V:eval s _=Some ?v|-_=>destruct(installed_split_first F s v V)as(first& -> &Small)end.
lazymatch goal with V:eval ?st(panLang.Shift _ _ _)=Some ?v|-_=>assert(I:Ya st(strlit "first")first)by(unfold Ya;lazymatch goal with G:evaluate(?guard,?u)=(None,st)|-_=>rewrite(QaO.Ybf(strlit "first")guard eq_refl u st _ G Logic.I);apply YaT end);cbn[eval]in V;rewrite I in V;injection V as<- end.
exists(word_lsr first 2);split.
- unfold Ya;lazymatch goal with E:evaluate(?guard,_)=(None,?st)|-FLOOKUP(locals ?st)_=_=>rewrite(QaO.Ybf(strlit "count")guard eq_refl _ _ _ E Logic.I);apply YaT end.
- rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in Small;lia.
Qed.
End Q5y.
Module Q4L.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qad Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import Qdx QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QhI QaP Qaa QU.
Import asm.
Import Qw4 Qdx.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import QhI Qaa Qdx.
Definition Ybxp(k:mlstring):exp 64:=Op Add[loc "arr";Panop Mul[Op Sub[Var Local k;panLang.Const(n2w 1)];panLang.Const(n2w 16)];panLang.Const(n2w 8)].
Lemma Ybxq {F}(s:state 64 F)k arr j:Ya s(strlit "arr")arr ->Ya s k(n2w j) ->eval s(Ybxp k)=Some(ValWord((arr-n2w 8)+n2w(j*16))%w).
Proof.
intros A I;cbn[Ybxp loc eval extra.OPT_MMAP];rewrite A,I.
change(Some(ValWord(arr+(((n2w j-n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord((arr-n2w 8)+n2w(j*16))%w)).
rewrite<-word_mul_n2w;assert(W:(arr+(((n2w j-n2w 1)*n2w 16)+(n2w 8+n2w 0)))%w=((arr-n2w 8)+n2w j*n2w 16)%w)by stack_removeProof.wring;rewrite W;reflexivity.
Qed.
Definition Ybxr {F}(s t:state 64 F) (arr:word 64):=forall a,w2n a+16<=w2n arr ->memory t a=memory s a.
Lemma Ybxs {F}(s t:state 64 F)k e arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s k(n2w j) ->8<=w2n arr<=w2n Yy ->j<1073741824 ->evaluate(panLang.Store(Ybxp k)e,s)=(None,t) ->Ybxr s t arr.
Proof.
intros M A I Range J Run;pose proof(Ybxq s k arr j A I)as Addr.
assert(P:w2n(arr-n2w 8)%w=w2n arr-8)by(rewrite word_sub_w2n by(apply WORD_LS;exact(proj1 Range));reflexivity).
intros a Low;apply(YsW s t(Ybxp k)e _(w2n arr-8)M Addr);[rewrite Yo by(change(w2n Yy)with 2952790016 in Range;change(dimword 64)with 18446744073709551616;lia);lia|exact Run|lia].
Qed.
Lemma Ybxt {F}(s t:state 64 F)e arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->w2n arr<=w2n Yy ->j<1073741824 ->evaluate(panLang.Store(indexed_address(strlit "arr")(strlit "i")16)e,s)=(None,t) ->Ybxr s t arr.
Proof.
intros M A I Fit J Run;intros a Low;apply(YsW s t(indexed_address(strlit "arr")(strlit "i")16)e _(w2n arr)M(Yvc _ _ _ _ _ _ A I));[unfold YgW;rewrite word_mul_n2w,Yo by(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia);lia|exact Run|lia].
Qed.
End Q4L.
Module Q3t.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX QaO Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qbc Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QhI QaP QaZ QU QbB.
Import asm.
Import QaB Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN QfW Qbf Qa6m.
Import QhI QdB Q5y Q4L.
Definition Ybxu:=match Ybxl with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition split_row:=match Ybxu with Dec _ _ _(Dec _ _ _(Seq(While _ row)_))=>row|_=>panLang.Skip end.
Definition YV4:=Cmp Less(loc "i")(loc "count"):exp 64.
Definition Ybxv:=panLang.Store(Ybxp(strlit "i"))(Op Sub[loc "o";loc "prev"]).
Definition Ybxw:prog 64:=If(Cmp Less(panLang.Const(n2w 0))(loc "i"))Ybxv panLang.Skip.
Definition Ybxx:=panLang.Store(indexed_address(strlit "arr")(strlit "i")16)(Op Add[loc "p";loc "o"]).
Definition Ybxy:=match split_row with Dec _ _ _(Seq g _)=>g|_=>panLang.Skip end.
Definition Ybxz:=match split_row with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Lemma Yby0:split_row=Dec(strlit "o")One Ybxz(Seq Ybxy(Seq Ybxw(Seq Ybxx(Seq(panLang.Assign Local(strlit "prev")(loc "o"))(panLang.Assign Local(strlit "i")(increment(strlit "i")(n2w 1))))))).
Proof. reflexivity. Qed.
Lemma Yby1 {F}(s t:state 64 F)arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->8<=w2n arr<=w2n Yy ->j<1073741824 ->evaluate(Ybxw,s)=(None,t) ->Ybxr s t arr.
Proof.
intros M A I Fit J E;unfold Ybxw in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s(Cmp Less(panLang.Const(n2w 0))(loc "i")))as[[[w]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[exact(Ybxs s t _ _ arr j M A I Fit J E)|rewrite evaluate_eqn in E;injection E as<-;intros a _;reflexivity].
Qed.
Theorem Yby2 {F}(s t:state 64 F)arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->8<=w2n arr<=w2n Yy ->j<1073741824 ->evaluate(split_row,s)=(None,t) ->Ybxr s t arr/\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros M A I Fit J Run;pose proof Run as Orig;rewrite Yby0 in Run.
destruct(YdV _ _ _ _ _ _ Run)as(o&last&Ov&Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Ya1 _ _ _ _ Body)as(u&Check&Rest);destruct(Ya1 _ _ _ _ Rest)as(v&Maybe&R);destruct(Ya1 _ _ _ _ R)as(z&Put&Bumps).
assert(Me:mapped en)by exact M.
pose proof(YdA _(YtP 3)Ybxy eq_refl en u _(proj1 Me)Check)as Data.
assert(Ae:Ya en(strlit "arr")arr)by(apply Yat;[discriminate|exact A]);assert(Ie:Ya en(strlit "i")(n2w j))by(apply Yat;[discriminate|exact I]).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaO.Ybf _ Ybxy eq_refl _ _ _ Check Logic.I);exact Ae).
assert(Iu:Ya u(strlit "i")(n2w j))by(unfold Ya;rewrite(QaO.Ybf _ Ybxy eq_refl _ _ _ Check Logic.I);exact Ie).
assert(Av:Ya v(strlit "arr")arr)by(unfold Ya;rewrite(QaO.Ybf _ Ybxw eq_refl _ _ _ Maybe Logic.I);exact Au).
assert(Iv:Ya v(strlit "i")(n2w j))by(unfold Ya;rewrite(QaO.Ybf _ Ybxw eq_refl _ _ _ Maybe Logic.I);exact Iu).
pose proof(YI _ _ _ _ Check Me)as Mu;pose proof(Yby1 u v arr j Mu Au Iu Fit J Maybe)as P.
pose proof(Ybxt v z _ arr j(YI _ _ _ _ Maybe Mu)Av Iv(proj2 Fit)J Put)as W.
destruct(Ya1 _ _ _ _ Bumps)as(y&Prev&Next);destruct(YcZ _ _ _ _ Prev)as(pv&Pv& ->);destruct(YcZ _ _ _ _ Next)as(iv&Iv0& ->).
split.
- intros a Low;change(memory z a=memory s a);rewrite W,P by exact Low;pose proof(f_equal fst Data)as D;change(memory u=memory s)in D;rewrite D;reflexivity.
- pose proof(YhZ(strlit "i")split_row 1 eq_refl s _ I)as N;rewrite Orig in N;rewrite word_add_n2w in N;exact N.
Qed.
End Q3t.
Module Q6z.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX QaO Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QdM QfC QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t QdM.
Lemma Yby3 {F}(s:state 64 F)j n:Ya s(strlit "i")(n2w j) ->Ya s(strlit "count")(n2w n) ->j<=n ->n<1073741824 ->eval s YV4=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I C Le Small;cbn[YV4 loc eval];rewrite I,C;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem Yby4 {F} arr n:forall j(s t:state 64 F),mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "count")(n2w n) ->8<=w2n arr<=w2n Yy ->j<=n ->n<1073741824 ->evaluate(While YV4 split_row,s)=(None,t) ->Ybxr s t arr.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t M A I C Fit J N Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Yby3 s j n I C J N)in Run.
destruct(N.ltb_spec j n)as[Lt|Done]in Run.
2:{ cbn in Run;injection Run as<-;intros a _;reflexivity. }
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_row,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfQ split_row eq_refl _ _ _ Row)as Flow;destruct r;try discriminate;contradiction. }
destruct(Yby2(dec_clock s)u arr j M A I Fit ltac:(lia)Row)as(W&Id).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaO.Ybf(strlit "arr")split_row eq_refl _ _ _ Row Logic.I);exact A).
assert(Cu:Ya u(strlit "count")(n2w n))by(unfold Ya;rewrite(QaO.Ybf(strlit "count")split_row eq_refl _ _ _ Row Logic.I);exact C).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
pose proof(IH(clock u)ltac:(lia) (j+1)u eq_refl t(YI _ _ _ _ Row M)Au Id Cu Fit ltac:(lia)N Run)as Rest.
intros a L;exact(eq_trans(Rest a L)(W a L)).
Qed.
End Q6z.
Module QaGP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX QaO Qa3 Qax Qa6 Qad Qam Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import Qa1 QhC QtE QnV Qbc Qaz Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QdM QfC QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q5y Q4L Q3t QdM Q6z Qa1.
Definition Yby5:=panLang.Store(Ybxp(strlit "count"))(Op Sub[loc "len";loc "prev"]).
Definition Yby6:=panLang.Return(panLang.RStruct[loc "arr";loc "count"]).
Lemma Yby7:Ybxu=Dec(strlit "i")One(panLang.Const(n2w 0))(Dec(strlit "prev")One(loc "first")(Seq(While YV4 split_row)(Seq Yby5 Yby6))).
Proof. reflexivity. Qed.
Lemma Yby8 {F}(s t:state 64 F)ret arr n:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "count")(n2w n) ->8<=w2n arr<=w2n Yy ->n<1073741824 ->evaluate(Ybxu,s)=(Some(panSem.Return ret),t) ->Ybxr s t arr.
Proof.
intros M A C Fit N Run;rewrite Yby7 in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i&u& [= <-] &U& ->).
destruct(returned_decl _ _ _ _ _ _ _ U)as(prev&v&P&V& ->).
lazymatch type of V with evaluate(_,?st)=_=>set(en:=st)in V end.
assert(Ae:Ya en(strlit "arr")arr)by(apply Yat;[discriminate|apply Yat;[discriminate|exact A]]).
assert(Ce:Ya en(strlit "count")(n2w n))by(apply Yat;[discriminate|apply Yat;[discriminate|exact C]]).
assert(I:Ya en(strlit "i")(n2w 0))by(apply Yat;[discriminate|apply YaT]).
destruct(Qaz.YdE(While YV4 split_row)_ _ _ _(fun st fin r E=>YfQ(While YV4 split_row)eq_refl st fin(Some(panSem.Return r))E)V)as(z&Loop&Finish).
pose proof(Yby4 arr n 0 en z M Ae I Ce Fit(N.le_0_l _)N Loop)as Keep.
assert(Az:Ya z(strlit "arr")arr)by(unfold Ya;rewrite(QaO.Ybf(strlit "arr") (While YV4 split_row)eq_refl _ _ _ Loop Logic.I);exact Ae).
assert(Cz:Ya z(strlit "count")(n2w n))by(unfold Ya;rewrite(QaO.Ybf(strlit "count") (While YV4 split_row)eq_refl _ _ _ Loop Logic.I);exact Ce).
destruct(YcY _ _ _ _ _ _ Finish)as(last&Put&End).
pose proof(Ybxs z last _ _ arr n(YI _ _ _ _ Loop M)Az Cz Fit N Put)as W.
unfold Yby6 in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval last _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _<-|discriminate End];intros a L;change(memory last a=memory s a);exact(eq_trans(W a L)(Keep a L)).
Qed.
Theorem Yby9 {F}(s t:state 64 F)ret arr n:mapped s ->Yn s arr ->8<=w2n arr<=w2n Yy ->Ya s(strlit "count")(n2w n) ->n<1073741824 ->evaluate(Ybxl,s)=(Some(panSem.Return ret),t) ->Ybxr s t arr.
Proof.
intros M H Fit Count N Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&u&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Count in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdU st u _ val(proj1 M)eq_refl Call)as(h&Hp&_&_& -> &Mem&_)end.
change(Yn s h)in Hp;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in Tail end.
assert(Ce:Ya en(strlit "count")(n2w n))by(apply Yat;[discriminate|exact Count]).
pose proof(Yby8 en last ret arr n(YI _ _ _ _ Call M) (YaT _ _ _)Ce Fit N Tail)as W.
intros a L;change(memory last a=memory s a);rewrite W by exact L;exact(f_equal(fun mem=>mem a)Mem).
Qed.
End QaGP.
Module QaGQ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qad Qaj Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import Qfv QhC QtE Qbp Qcz QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QaZ.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN QfW Qbf Qa6m.
Import Q5y Q4L Q3t Q6z QaGP.
Definition YbyA:=match Ybxg with Seq g _=>g|_=>panLang.Skip end.
Definition YbyB:=match Ybxg with Seq _ p=>p|_=>panLang.Skip end.
Lemma YbyC:prefix_target Ybxm[]YbyB=Some Ybxl.
Proof. reflexivity. Qed.
Theorem YbyD {F}(start s t:state 64 F)ret arr:mapped start ->mapped s ->reached QG.entry_call start Ybxg s ->Yn s arr ->8<=w2n arr<=w2n Yy ->evaluate(Ybxg,s)=(Some(panSem.Return ret),t) ->Ybxr s t arr.
Proof.
intros Ms M Site H Fit Run;pose proof(proj1 Ms)as Cs;change(evaluate(Seq YbyA YbyB,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YbyA,s))as[r u]eqn:G in Run.
pose proof(YdA _(YtP 3)YbyA eq_refl s u r(proj1 M)G)as MG.
destruct r as[r|]in G,MG,Run.
{ injection Run as _<-;intros a _;exact(f_equal(fun obs=>fst obs a)MG). }
assert(Su:reached QG.entry_call start YbyB u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ G)]).
destruct(Yg9 _ _ _ _ YbyC _ _ _ _ _ Su Run)as(b&last&P&At&_&Body).
destruct(YfM _ _ _ _ _ P)as(pre&Cut&Before).
pose proof(YI _ _ _ _ G M)as Mu.
pose proof(YdA _(YtP 3) (before_mark Ybxm YbyB)eq_refl u pre _(proj1 Mu)Cut)as Clean.
assert(B:Yx b=Yx s)by(exact(eq_trans(eq_sym Before)(eq_trans Clean MG))).
assert(Hb:Yn b arr)by(unfold Yn;rewrite(f_equal snd B:globals b=globals s);exact H).
destruct(Ybxo start b Cs At)as(cnt&Count&Limit).
rewrite<-(n2w_w2n cnt)in Count.
assert(Mb:mapped b)by exact(path_mapped _ _ _ _ Ms At).
pose proof(Yby9 b last ret arr(w2n cnt)Mb Hb Fit Count Limit Body)as W.
destruct(Ysm _ _ _ _ _ P _ _ Body)as(z&R&Out);rewrite Run in R;injection R as<-.
intros a L;rewrite(f_equal fst Out:memory t=memory last),W by exact L;exact(f_equal(fun obs=>fst obs a)B).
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaZ.
Import asm.
Import Qw4 Qec.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN.
Definition YbyE(p:prog 64):=match p with Seq(panLang.Store(Op Add[Var Local k;panLang.Const off])(Var Local src))_=>bool_decide(k=strlit "pl") &&(w2n off=?0)&&bool_decide(src=strlit "p")|_=>false end.
Definition YbyF:=marked_tail YbyE decoder.
End QaGR.
Module Q3n.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qax Qa6 Qaj Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN QfW Qbf QcY Qa6m Qn1.
Lemma YbyG {F}(s t:state 64 F)r b:code s=Yi ->Ya s(strlit "b")b ->b<>n2w 0 ->evaluate(Yh guestFn_udivmod,s)=(r,t) ->Yx t=Yx s.
Proof.
intros C B NZ E;rewrite division_shape,evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Guard:evaluate(Yb4t,s)=(None,s)).
{ rewrite evaluate_eqn;cbn[Yb4t Yh guestFn_udivmod body evaluate_body eval];rewrite B.
cbn[word_cmp ValWord];rewrite(bool_decide_eq_false_2(b=n2w 0)NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite Guard in E;exact(Ygj no_reads YhD(Seq Yb4u Yb4s)eq_refl s t r C E).
Qed.
Lemma YbyH {F}:@Y3Z F(Yh guestFn_ssz_check_offsets).
Proof. apply(YdA _(YtP 3)_);vm_compute;reflexivity. Qed.
Definition YbyI:=match Yh guestFn_ssz_fixed_list_count with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Theorem YbyJ {F}(s t:state 64 F)ret size:code s=Yi ->Ya s(strlit "sz")size ->size<>n2w 0 ->evaluate(Yh guestFn_ssz_fixed_list_count,s)=(Some(panSem.Return ret),t) ->Yx t=Yx s.
Proof.
intros C Size Nonzero E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Body&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args;destruct(FLOOKUP(locals s)(strlit "len"))as[v|]eqn:L in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite C,udivmod_declaration in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of Body with evaluate(_,?entry)=_=>pose proof(YbyG entry z _ size C eq_refl Nonzero Body)as D end.
lazymatch type of Tail with evaluate(_,?st)=_=>pose proof(YdA _(YtP 3)YbyI eq_refl st last _(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)Tail)as Rem end.
exact(eq_trans Rem D).
Qed.
End Q3n.
Module QaGS.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX QaO Qa3 Qa6 Qam Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaM Qdx QhC QtE Qbp QnV Qbc Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QkN QaZ Qaa QU.
Import asm.
Import QaB Qw4 Qdx.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qbf Qa6m.
Import Qaa Qdx Q4L Q3t Q6z QaGQ QaGR Q3n QkN Qgv.
Definition YbyK {F}(s:state 64 F)(keys:list mlstring):=forall k,List.In k keys ->forall v,FLOOKUP(locals s)k=Some v ->exists w,v=ValWord w.
Definition YbyL keys(p:prog 64):=forall F(s t:state 64 F)pl scratch,mapped s ->Ya s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n pl ->w2n pl+136<dimword 64 ->YbyK s keys ->evaluate(p,s)=(None,t) ->globals t=globals s/\memory t pl=memory s pl.
Lemma payload_protects_upper keys off e:0<off<136 ->YbyL keys(panLang.Store(increment(strlit "pl")(n2w off))e).
Proof.
intros O F s t pl scratch M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybl _ _ _ _ Put))|].
eapply(YsW s t(increment(strlit "pl")(n2w off))e _(w2n pl+1)M(Ybh _ _ _ _ Pl));[rewrite Yo by lia;lia|exact Put|lia].
Qed.
Definition YbyM(off:N):exp 64:=if off=?0 then Var Global(strlit "ssz_offs")else Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w off)].
Lemma payload_scratch_store keys off k:off<32 ->List.In k keys ->YbyL keys(panLang.Store(YbyM off)(Var Local k)).
Proof.
intros Off InK F s t pl scratch M Pl Sc Below Fit Words Put;split;[exact(proj2(Ybl _ _ _ _ Put))|].
destruct(Yug _ _ _ _ Put)as(v&V);destruct(Words k InK v V)as(w& ->).
assert(D:eval s(YbyM off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold YbyM;destruct(N.eqb_spec off 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn[eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
apply(Yabu _ _ _ _ _ _ D V Put);intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia.
Qed.
Lemma payload_readonly keys p:arithmetic_read_only(arithmetic_reader 5)p=true ->YbyL keys p.
Proof. intros H F s t pl scratch M _ _ _ _ _ E;pose proof(YdA _(Yb2 5)p H s t None(proj1 M)E)as Eq;split;[exact(f_equal snd Eq)|exact(f_equal(fun obs=>fst obs pl)Eq)]. Qed.
Lemma payload_prefix_seq keys x y:(forall k,QaO.framed k x=true) ->YbyL keys x ->YbyL keys y ->YbyL keys(Seq x y).
Proof.
intros Frame X Y F s t pl scratch M P Sc Before Fit W E;destruct(Ya1 _ _ _ _ E)as(u&H&T).
destruct(X F s u pl scratch M P Sc Before Fit W H)as(G&Mem).
assert(L:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intro k;exact(QaO.Ybf k x(Frame k)_ _ _ H Logic.I)).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact P).
assert(Wu:YbyK u keys)by(intros k K v;rewrite L;apply W,K).
destruct(Y F u t pl scratch(YI _ _ _ _ H M)Pu ltac:(rewrite G;exact Sc)Before Fit Wu T)as(Gt&M2);split;congruence.
Qed.
Lemma payload_prefix_declare keys k sh op args body:k<>strlit "pl" ->YbyL(k::keys)body ->YbyL keys(Dec k sh(Op op args)body).
Proof.
intros Diff Inner F s t pl scratch M P Sc Below Fit W E;destruct(YdV _ _ _ _ _ _ E)as(v&u&Ev&Body& ->).
destruct(Yx1 s op args v Ev)as(w& ->).
assert(Wb:YbyK(set_var k(ValWord w)s)(k::keys)).
{ intros nm[<-|InK]v V;cbn[locals set_var set_locals]in V;rewrite FLOOKUP_UPDATE in V.
- destruct(decide(k=k))in V;[injection V as<-;exists w;reflexivity|congruence].
- destruct(decide(k=nm))as[->|Ne];[injection V as<-;eauto|exact(W nm InK v V)]. }
exact(Inner F(set_var k(ValWord w)s)u pl scratch M(Yat _ _ _ _ _ Diff P)Sc Below Fit Wb Body).
Qed.
Definition YbyN:=Yfu "txs".
Definition YbyO:=before_mark YbyN YbyF.
Theorem YbyP:YbyL[]YbyO.
Proof.
repeat first[apply payload_prefix_seq;[intro;reflexivity| |]|apply payload_prefix_declare;[discriminate|]|apply payload_protects_upper;lia|apply(payload_scratch_store _ 0);[lia|cbn;auto]|apply(payload_scratch_store _ 8);[lia|cbn;auto]|apply(payload_scratch_store _ 16);[lia|cbn;auto]|apply(payload_scratch_store _ 24);[lia|cbn;auto]|apply payload_readonly;vm_compute;reflexivity].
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN Qdb QaX Qa3 Qax Qa6 Qam Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import Qep QaM Qdx Qkl QhC QtE QnV Qbc Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaZ Qaa QU.
Import asm.
Import Qw4 Qdx.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Qaa Qdx Q4L Q3t Q6z QaGQ QaGR Q3n Qgv.
Definition YbyQ(p:prog 64):=forall F(s t:state 64 F)pl ret,mapped s ->Ya s(strlit "pl")pl ->w2n pl+136<dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\memory t pl=memory s pl.
Lemma payload_return_base:YbyQ(panLang.Return(loc "pl")).
Proof. intros F s t pl ret M P Fit E;pose proof(Yuw _ _ _ _ E)as V;change(FLOOKUP(locals s)(strlit "pl")=Some ret)in V;rewrite P in V;injection V as<-;apply YML in E;subst;auto. Qed.
Lemma payload_upper_step {F} off e(s t:state 64 F)pl:mapped s ->Ya s(strlit "pl")pl ->0<off<136 ->w2n pl+136<dimword 64 ->evaluate(panLang.Store(increment(strlit "pl")(n2w off))e,s)=(None,t) ->Ya t(strlit "pl")pl/\memory t pl=memory s pl.
Proof.
intros M P O Fit Put;split;[unfold Ya;rewrite(proj1(Ybl _ _ _ _ Put));exact P|].
apply(YsW s t(increment(strlit "pl")(n2w off))e _(w2n pl+1)M(Ybh _ _ _ _ P));[rewrite Yo by lia;lia|exact Put|lia].
Qed.
Lemma payload_upper_cons off e p:0<off<136 ->YbyQ p ->YbyQ(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)p).
Proof.
intros Off Tail F s t pl ret M P Fit E;destruct(YcY _ _ _ _ _ _ E)as(u&Put&End).
destruct(payload_upper_step off e s u pl M P Off Fit Put)as(Pu&W).
destruct(Tail F u t pl ret(YI _ _ _ _ Put M)Pu Fit End);split;congruence.
Qed.
Definition YbyR:=match find_binding(strlit "nwd")(Yh guestFn_decode_payload)with Some(DecCall _ _ _ _ p)=>p|_=>panLang.Skip end.
Example installed_payload_upper:YbyQ YbyR.
Proof. repeat first[apply payload_upper_cons;[lia|]|apply payload_return_base]. Qed.
Definition YbyS:=match find_binding(strlit "txs")(Yh guestFn_decode_payload)with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Lemma YbyT:YbyQ YbyS.
Proof.
intros F s t pl ret M P Fit E;destruct(YcY _ _ _ _ _ _ E)as(u&Put&Rest);destruct(YcY _ _ _ _ _ _ Rest)as(v&Put2&Bind).
destruct(payload_upper_step 32 _ s u pl M P ltac:(lia)Fit Put)as(Pu&Wu);pose proof(YI _ _ _ _ Put M)as Mu.
destruct(payload_upper_step 40 _ u v pl Mu Pu ltac:(lia)Fit Put2)as(Pv&Wv);pose proof(YI _ _ _ _ Put2 Mu)as Mv.
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs&pc&ls&rt&val&z&last&Args&Look&Body&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP]in Args;let e:=match type of Args with context[eval v ?e]=>e end in destruct(eval v e)as[x|]eqn:X in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 Mv),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(YbyJ st z val(n2w 44) (proj1 Mv)eq_refl ltac:(discriminate)Body)as MG end.
set(bound:=set_var(strlit "nwd")val(set_locals(locals v)z)).
change(evaluate(YbyR,bound)=(Some(panSem.Return ret),last))in Tail.
assert(Mb:mapped bound)by exact(YI _ _ _ _ Body Mv).
assert(Pb:Ya bound(strlit "pl")pl)by(apply Yat;[discriminate|exact Pv]).
destruct(installed_payload_upper F bound last pl ret Mb Pb Fit Tail)as(Eq&W).
split;[exact Eq|change(memory last pl=memory s pl);rewrite W;change(memory z pl=memory s pl);rewrite(f_equal fst MG:memory z=memory v);congruence].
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
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN Qdb QaX Qa3 Qax Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import Qfv QhC QtE Qcz QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q5y Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ.
Definition YbyU:=match find_binding(strlit "txs")(Yh guestFn_decode_payload)with Some p=>p|_=>panLang.Skip end.
Example payload_split_point:prefix_target YbyN[strlit "pl"]YbyF=Some YbyU.
Proof. reflexivity. Qed.
Theorem YbyV {F}(start s t:state 64 F)pl scratch hp ret:mapped start ->reached QG.entry_call start YbyF s ->Ya s(strlit "pl")pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n pl ->Yn s hp ->w2n pl+136<=w2n hp ->w2n hp<=w2n Yy ->evaluate(YbyF,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\memory t pl=memory s pl.
Proof.
intros M Site Pl Sc Below H Room Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yg9 _ _ _ _ payload_split_point _ _ _ _ _ Site E)as(b&last&Path&R&Slots&Run).
destruct(YfM _ _ _ _ _ Path)as(pre&Cut&Data).
assert(Small:w2n pl+136<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct(YbyP F s pre pl scratch Ms Pl Sc Below Small ltac:(intros k Bad;contradiction)Cut)as(G&W).
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as Gl;change(memory pre=memory b)in Mem;change(globals pre=globals b)in Gl.
assert(Hb:Yn b hp)by(unfold Yn;rewrite<-Gl,G;exact H).
assert(Pb:Ya b(strlit "pl")pl)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Pl).
pose proof(path_mapped _ _ _ _ M R)as Mb.
destruct(Yzo _ _ _ _ _ _ _ _ _ _ R Run)as(vs&pc&ls&rt&val&z&last2&Args&Look&Visit&Call&Rc&Body).
assert(Fn:FLOOKUP Yi(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(Ybxg,Comb[One;One])))by(vm_compute;reflexivity).
rewrite(proj1 Mb)in Look;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn Look)as Eq;subst pc.
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YbyD start st z val hp M Mb Visit Hb ltac:(lia)Call pl ltac:(lia))as Keep end.
lazymatch type of Body with evaluate(_,?bound)=_=>assert(P:Ya bound(strlit "pl")pl)by(apply Yat;[discriminate|exact Pb]);destruct(YbyT F bound last2 pl ret(path_mapped _ _ _ _ M Rc)P Small Body)as(Out&End)end.
destruct(Ysm _ _ _ _ _ Path _ _ Run)as(final&Run2&D);rewrite E in Run2;injection Run2 as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs2&pc2&ls2&rt2&v2&z2&last3&Args2&Look2&Call2&Body2& ->).
rewrite Args in Args2;injection Args2 as<-;rewrite(proj1 Mb),Look in Look2;injection Look2 as<- <- <-.
rewrite Call in Call2;injection Call2 as<- <-;rewrite Body in Body2;injection Body2 as<-.
split;[exact Out|pose proof(f_equal fst D)as Dt;change(memory t=memory last2)in Dt;rewrite Dt;rewrite End;change(memory z pl=memory s pl);rewrite Keep;change(memory b pl=memory s pl);rewrite<-Mem;exact W].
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
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX QaO Qa3 Qax Qa6 Qad Qam Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaM QaH QaD QhC QtE QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QU.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN QfW Qbf Qa6m.
Import Q4L Q3t Q6z Q3n Qgv QaGU QaGR QaGQ.
Theorem YbyW {F}(start s t:state 64 F)raw pl scratch ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_payload)s ->Ya s(strlit "p")raw ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n pl ->w2n pl<=w2n Yy ->evaluate(Yh guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\memory t pl=panSem.Word raw.
Proof.
intros M Site P Hp Sc Below Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
set(tail:=match Yh guestFn_decode_payload with Seq _ q=>q|_=>panLang.Skip end).
change(evaluate(Seq YbxW tail,s)=(Some(panSem.Return ret),t))in E.
destruct(YaE YbxW tail s t ret eq_refl E)as(a&Gate&Rest).
pose proof(YdA _(YtP 3)YbxW eq_refl s a _(proj1 Ms)Gate)as Data.
assert(Sa:reached QG.entry_call start tail a)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ Gate)]).
destruct(Yzo _ _ _ _ _ _ _ _ _ _ Sa Rest)as(vs&pc&ls&rt&val&z&end_&Args&Look&Visit&Alloc&Bound&Stores).
injection Args as<-;pose proof(YI _ _ _ _ Gate Ms)as Ma.
unfold lookup_code in Look;rewrite(proj1 Ma),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdU st z(n2w 136)val(proj1 Ma)eq_refl Alloc)as(h&Ptr&Room&Lim& -> &Mem&G)end.
change(Yn a h)in Ptr;unfold Yn in Ptr,Hp;rewrite(f_equal snd Data:globals a=globals s),Hp in Ptr;injection Ptr as<-.
specialize(Room Fit);change(w2n pl+136<=w2n(Yac pl(n2w 136)))in Room.
lazymatch type of Stores with evaluate(_,?st)=_=>set(b:=st)in Stores,Bound end.
assert(Pl:Ya b(strlit "pl")pl)by apply YaT.
assert(Raw:Ya b(strlit "p")raw)by(apply Yat;[discriminate|change(Ya a(strlit "p")raw);unfold Ya;rewrite(QaO.Ybf(strlit "p")YbxW eq_refl _ _ _ Gate Logic.I);exact P]).
destruct(YcY _ _ _ _ _ _ Stores)as(u&Put&End).
pose proof(Ybh b(strlit "pl")pl(n2w 0)Pl)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbS b u _(loc "p")pl raw Dest Raw Put)as(_&Cell&_).
destruct(Ybl _ _ _ _ Put)as(L&G2).
assert(Pu:Ya u(strlit "pl")pl)by(unfold Ya;rewrite L;exact Pl).
assert(Gu:globals u=globals s|+ (strlit "heap_ptr",ValWord(Yac pl(n2w 136))))by(rewrite G2;change(globals b)with(globals z);rewrite G;change(globals a|+ (strlit "heap_ptr",ValWord(Yac pl(n2w 136)))=globals s|+ (strlit "heap_ptr",ValWord(Yac pl(n2w 136))));rewrite(f_equal snd Data:globals a=globals s);reflexivity).
assert(Su:reached QG.entry_call start YbyF u)by(eapply reached_child;[exact Bound|exact(seq_right_run _ _ _ _ Put)]).
destruct(YbyV start u end_ pl scratch(Yac pl(n2w 136))ret M Su Pu ltac:(rewrite Gu,FLOOKUP_UPDATE;exact Sc)Below ltac:(unfold Yn;rewrite Gu,FLOOKUP_UPDATE;reflexivity)Room Lim End)as(Rv&W).
destruct(Ybd _ _ _ _ _ _ _ _ Rest)as(args2&body2&loc2&sh2&val2&end2&final&Args2&Look2&Call2&Tail2& ->).
injection Args2 as<-;unfold lookup_code in Look2;rewrite(proj1 Ma),Yex in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst body2 loc2 sh2|discriminate Look2].
rewrite Alloc in Call2;injection Call2 as<- <-;unfold b in Stores;rewrite Stores in Tail2;injection Tail2 as<-;split;[exact Rv|change(memory end_ pl=panSem.Word raw);rewrite W;exact Cell].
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX QaO QZ Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaD Qa1 QhC QtE QnV Qbc Qaz Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaY QhO QU.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qbf Qa6m.
Import Q4L Q3t Q6z Qa1 QaGR Q3n Qgv QaGS QaGT QaGQ Qa00 QUo.
Lemma YbyX {F}(s t:state 64 F)g err:code s=Yi ->evaluate(If g(discard "ssz_fail" [panLang.Const err])panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intros C G;rewrite evaluate_eqn in G;cbn[evaluate_body]in G.
destruct(eval s g)as[[[w]| | ]|]eqn:Test in G;try discriminate G.
destruct(decide(w=n2w 0))as[->|NZ];[exact Test|].
rewrite(bool_decide_eq_false_2 _ NZ)in G.
destruct(YbM _ _ _ _ _ G Logic.I)as(vs&pc&ls&rt&val&z&Args&Look&Body&_).
assert(Fn:FLOOKUP Yi(strlit "ssz_fail")=Some([(strlit "code",One)],(Yh guestFn_ssz_fail,One)))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
exfalso;eapply YbxV;exact Body.
Qed.
Lemma YbyY {F}(s t:state 64 F)offs fixed ret:code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->evaluate(Ya2c,s)=(Some(panSem.Return ret),t) ->memory s offs=panSem.Word fixed.
Proof.
intros C O Fv E.
set(g:=Cmp NotEqual(panLang.Load One(loc "offs"))(loc "fixed"):exp 64).
change(evaluate(Seq(If g(discard "ssz_fail"[panLang.Const(n2w 12)])panLang.Skip)(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaE(If g(discard "ssz_fail"[panLang.Const(n2w 12)])panLang.Skip)_ _ _ _ eq_refl E)as(u&Gate&_).
pose proof(YbyX _ _ _ _ C Gate)as Test.
destruct(eval s(panLang.Load One(loc "offs")))as[[[w]| | ]|]eqn:Read.
2-4:change(match eval s(panLang.Load One(loc "offs"))with Some(Val(Word w))=>match eval s(loc "fixed")with Some(Val(Word y))=>Some(ValWord(if word_cmp NotEqual w y then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(ValWord(n2w 0:word 64)))in Test;rewrite Read in Test;discriminate Test.
- pose proof(Yauh s _ _ _ Read Test)as Eq;change(Ya s(strlit "fixed")w)in Eq;unfold Ya in Eq,Fv;rewrite Fv in Eq;injection Eq as<-.
exact(Ym0 s(loc "offs")offs fixed O Read).
Qed.
Import Qi2 Qaz.
Definition YbyZ:=While(Cmp Less(loc "i")(loc "n"))Y77.
Theorem Ybya {F}(s t:state 64 F)offs fixed n ret:code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "n")n ->n<>n2w 0 ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->memory s offs=panSem.Word fixed.
Proof.
intros C O Fix N NZ E.
change(evaluate(Seq Ya2b(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YbyZ Ya2c)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:evaluate(Ya2b,s)=(None,s)).
{ change(evaluate(If(Cmp Equal(loc "n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip,s)=(None,s));rewrite evaluate_eqn;cbn[evaluate_body eval loc];rewrite N;cbn[word_cmp ValWord];rewrite(bool_decide_eq_false_2 _ NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite G in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&Init&Run&_).
set(en:=set_var(strlit "i")v s)in Run.
assert(No:@YaMh F(fun _=>False)YbyZ)by(apply YaMi;intros a b w R;exact(YuF Y77 eq_refl _ _ _ R)).
destruct(YdE _ _ _ _ _ No Run)as(u&Loop&Tail).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C)).
assert(Still:forall k,QaO.framed k YbyZ=true ->FLOOKUP(locals u)k=FLOOKUP(locals en)k)by(intros k Q;exact(QaO.Ybf _ _ Q _ _ _ Loop Logic.I)).
assert(Ou:Ya u(strlit "offs")offs)by(unfold Ya;rewrite Still by reflexivity;apply Yat;[discriminate|exact O]).
assert(Fu:Ya u(strlit "fixed")fixed)by(unfold Ya;rewrite Still by reflexivity;apply Yat;[discriminate|exact Fix]).
pose proof(YbyY _ _ _ _ _ Cu Ou Fu Tail)as Cell.
pose proof(YdA _(Yb2 3)YbyZ eq_refl en u _ C Loop)as Data.
rewrite(f_equal fst Data:memory u=memory s)in Cell;exact Cell.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX QZ Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qbc Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QhI QaP QaY QaZ QU.
Import asm.
Import QaB Qw4 Qc8.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import QhI Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ Qa00 QaGW.
Definition Ybyb:exp 64:=Cmp NotEqual(panLang.Const(n2w 0))(Op Or[Cmp Lower(loc "o")(loc "fixed");Cmp Lower(loc "len")(loc "o")]).
Lemma Ybyc {F}(s:state 64 F)o fixed len:Ya s(strlit "o")o ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->eval s Ybyb=Some(ValWord(n2w 0)) ->w2n fixed<=w2n o<=w2n len.
Proof.
intros O Fix L Test;cbn[Ybyb loc eval extra.OPT_MMAP]in Test;rewrite O,Fix,L in Test;cbn[ValWord word_cmp]in Test;rewrite !word_lo_w2n in Test.
destruct(N.ltb_spec(w2n o)(w2n fixed)),(N.ltb_spec(w2n len)(w2n o));try discriminate Test;lia.
Qed.
Definition Ybyd:=match Y77 with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem Ybye {F}(s t:state 64 F)offs i fixed len:code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "i")i ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->evaluate(Y77,s)=(None,t) ->exists o,memory s(YgW offs i 8)=panSem.Word o/\w2n fixed<=w2n o<=w2n len.
Proof.
intros C O I Fix L E.
change(evaluate(Dec(strlit "o")One(panLang.Load One(indexed_address(strlit "offs")(strlit "i")8))(Seq(If Ybyb(discard "ssz_fail"[panLang.Const(n2w 10)])panLang.Skip)Ybyd),s)=(None,t))in E.
destruct(YdV _ _ _ _ _ _ E)as(v&last&Read&Run&_).
destruct(Yhi _ _ _ Read)as(o& ->);pose proof(Yvc _ _ _ _ _ 8 O I)as Addr.
destruct(Ya1 _ _ _ _ Run)as(u&Gate&_).
set(en:=set_var(strlit "o")(ValWord o)s)in Gate.
pose proof(YbyX en u Ybyb(n2w 10)C Gate)as Good.
assert(Fen:Ya en(strlit "fixed")fixed)by(apply Yat;[discriminate|exact Fix]).
assert(Len:Ya en(strlit "len")len)by(apply Yat;[discriminate|exact L]).
exists o;split;[exact(Ym0 _ _ _ _ Addr Read)|exact(Ybyc en o fixed len ltac:(apply YaT)Fen Len Good)].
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX QaO Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QhI QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qbf Qa6m.
Import QhI QdB Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ Qa00 QaGW QaGX Qi2.
Lemma Ybyf {F}(s:state 64 F)j n:Ya s(strlit "i")(n2w j) ->Ya s(strlit "n")(n2w n) ->j<=n ->n<1073741824 ->eval s(Cmp Less(loc "i")(loc "n"))=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I C Le Small;cbn[loc eval];rewrite I,C;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Definition Ybyg {F}(s:state 64 F) (offs fixed len:word 64)k:=exists o,memory s(YgW offs(n2w k)8)=panSem.Word o/\w2n fixed<=w2n o<=w2n len.
Theorem Ybyh {F} offs fixed len n k:forall j(s t:state 64 F),code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w j) ->j<=k<n ->n<1073741824 ->evaluate(YbyZ,s)=(None,t) ->Ybyg s offs fixed len k.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t C O Fix L N I Bounds Small Run.
unfold YbyZ in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybyf s j n I N ltac:(lia)Small),(proj2(N.ltb_lt j n)ltac:(lia))in Run.
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y77,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YuF Y77 eq_refl _ _ _ Row)as Flow;destruct r;try discriminate Run;contradiction. }
destruct(N.eq_dec j k)as[->|Later];[exact(Ybye(dec_clock s)u offs(n2w k)fixed len C O I Fix L Row)|].
assert(Stay:forall key,QaO.framed key Y77=true ->FLOOKUP(locals u)key=FLOOKUP(locals s)key)by(intros key Q;exact(QaO.Ybf _ _ Q _ _ _ Row Logic.I)).
assert(Id:Ya u(strlit "i")(n2w(j+1)))by(pose proof(YhZ(strlit "i")Y77 1 eq_refl(dec_clock s)_ I)as Inc;rewrite Row,word_add_n2w in Inc;exact Inc).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Row)C)).
assert(Transfer:forall key w,QaO.framed key Y77=true ->Ya s key w ->Ya u key w)by(intros key w Frame;unfold Ya;rewrite(Stay key Frame);auto).
destruct(IH(clock u)ltac:(lia) (j+1)u eq_refl t Cu(Transfer(strlit "offs")_ eq_refl O) (Transfer(strlit "fixed")_ eq_refl Fix) (Transfer(strlit "len")_ eq_refl L) (Transfer(strlit "n")_ eq_refl N)Id ltac:(lia)Small Run)as(o&Read&Range).
pose proof(YdA _(Yb2 3)Y77 eq_refl(dec_clock s)u _ C Row)as D;exists o;split;[rewrite<-(f_equal fst D:memory u=memory s);exact Read|exact Range].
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import Qa1 QhC QtE QnV Qbc Qaz Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QhO QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z Qa1 QaGR Q3n Qgv QaGS QaGT QaGQ Qa00 QaGW QaGX Qi2 Qaz QaGY.
Theorem Ybyi {F}(s t:state 64 F)offs fixed len n k ret:code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w n) ->k<n ->n<1073741824 ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->Ybyg s offs fixed len k.
Proof.
intros C O Fix L N K Small E.
assert(NZ:(n2w n:word 64)<>n2w 0)by(intro Eq;apply(f_equal w2n)in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(n<18446744073709551616);lia);change(n=0)in Eq;lia).
change(evaluate(Seq Ya2b(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq YbyZ Ya2c)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(G:evaluate(Ya2b,s)=(None,s)).
{ change(evaluate(If(Cmp Equal(loc "n")(panLang.Const(n2w 0)))(panLang.Return(panLang.Const(n2w 0)))panLang.Skip,s)=(None,s));rewrite evaluate_eqn;cbn[evaluate_body eval loc];rewrite N;cbn[word_cmp ValWord];rewrite(bool_decide_eq_false_2 _ NZ);change(evaluate(panLang.Skip,s)=(None,s));rewrite evaluate_eqn;reflexivity. }
rewrite G in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last&Init&Run&_).
set(en:=set_var(strlit "i")v s)in Run.
assert(No:@YaMh F(fun _=>False)YbyZ)by(apply YaMi;intros a b w R;exact(YuF Y77 eq_refl _ _ _ R)).
destruct(YdE _ _ _ _ _ No Run)as(u&Loop&Tail).
injection Init as<-.
assert(Pass:forall key w,key<>strlit "i" ->Ya s key w ->Ya(set_var(strlit "i")(ValWord(n2w 0))s)key w)by(intros key w Ne H;apply Yat;congruence).
exact(Ybyh offs fixed len n k 0 en u C(Pass(strlit "offs")offs ltac:(discriminate)O) (Pass(strlit "fixed")fixed ltac:(discriminate)Fix) (Pass(strlit "len")len ltac:(discriminate)L) (Pass(strlit "n") (n2w n)ltac:(discriminate)N)ltac:(apply YaT)ltac:(lia)Small Loop).
Qed.
Theorem Ybyj {F}(s t:state 64 F)offs fixed len n ret(base high:word 64):code s=Yi ->Ya s(strlit "offs")offs ->Ya s(strlit "fixed")fixed ->Ya s(strlit "len")len ->Ya s(strlit "n")(n2w n) ->1<n<1073741824 ->evaluate(offsets,s)=(Some(panSem.Return ret),t) ->w2n base+w2n len<=w2n high ->exists lo hi,memory s offs=panSem.Word lo/\memory s(offs+n2w 8)%w=panSem.Word hi/\lo=fixed/\ w2n(base+lo)%w+w2n(hi-lo)%w<=w2n high.
Proof.
intros C O Fix L N Count E Fit.
assert(NZ:(n2w n:word 64)<>n2w 0)by(intro Eq;apply(f_equal w2n)in Eq;rewrite w2n_n2w,N.mod_small in Eq by(change(n<18446744073709551616);lia);change(n=0)in Eq;lia).
pose proof(Ybya s t offs fixed(n2w n)ret C O Fix N NZ E)as First.
destruct(Ybyi s t offs fixed len n 1 ret C O Fix L N ltac:(lia)ltac:(lia)E)as(hi&Read&Range).
exists fixed,hi;split;[exact First|];split;[exact Read|];split;[reflexivity|].
rewrite word_sub_w2n by(apply WORD_LS;lia);unfold word_add;rewrite w2n_n2w,N.mod_small by(pose proof(w2n_lt high);lia);lia.
Qed.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qaz Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaY.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ Qa00 QaGW QaGX Qaz QaGY QaGZ.
Theorem Ybyk {F}(s t:state 64 F)args offs fixed len n(base high:word 64):code s=Yi ->extra.OPT_MMAP(eval s)args=Some[ValWord offs;ValWord(n2w n);ValWord fixed;ValWord len] ->1<n<1073741824 ->evaluate(discard "ssz_check_offsets" args,s)=(None,t) ->w2n base+w2n len<=w2n high ->exists hi,memory t offs=panSem.Word fixed/\memory t(offs+n2w 8)%w=panSem.Word hi/\w2n(base+fixed)%w+w2n(hi-fixed)%w<=w2n high.
Proof.
intros C A Count Run Fit;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Call&_& ->).
rewrite A in Args;injection Args as<-;unfold lookup_code in Look;rewrite C,offsets_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls sh|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct(Ybyj en z offs fixed len n val base high C eq_refl eq_refl eq_refl eq_refl Count Call Fit)as(lo&hi&First&Second& -> &Bound).
pose proof(YbyH en z _ C Call)as Data;exists hi;change(memory z offs=panSem.Word fixed/\memory z(offs+n2w 8)%w=panSem.Word hi/\w2n(base+fixed)%w+w2n(hi-fixed)%w<=w2n high);rewrite(f_equal fst Data:memory z=memory en);tauto.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN Qdb QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV.
Definition Ybyl:list(exp 64):=[Op Add[loc "np";loc "o_pl"];Op Sub[loc "o_vh";loc "o_pl"]].
Definition Ybym:=panLang.Store(increment(strlit "si")(n2w 0))(loc "pl").
Definition Ybyn:=match find_binding(strlit "pl")(Yh guestFn_decode_stateless_input)with Some(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Definition YYi:=DecCall(strlit "pl")One(strlit "decode_payload")Ybyl(Seq Ybym Ybyn).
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
Import QN QT QJ QaI Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qaa Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaM QaH QhC QtE Qbp QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaY QaZ Qaa QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qbf Qa6m.
Import Qaa Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb.
Definition Ybyo:=match prefix_target(fun p=>match p with Dec k _ _ _=>bool_decide(k=strlit "o_rq")|_=>false end) [] (Yh guestFn_decode_stateless_input)with Some(Dec _ _ _ q)=>q|_=>panLang.Skip end.
Definition Ybyp:=before_mark(Yfu "pl")Ybyo.
Definition Ybyq off key:=panLang.Store(YbyM off)(Var Local key).
Definition Ybyr:=discard "ssz_check_offsets"[Var Global(strlit "ssz_offs");panLang.Const(n2w 3);panLang.Const(n2w 44);loc "nlen"].
Lemma Ybys:Ybyp=Seq(Ybyq 0(strlit "o_pl"))(Seq(Ybyq 8(strlit "o_vh"))(Seq(Ybyq 16(strlit "o_rq"))(Seq Ybyr panLang.Skip))).
Proof. reflexivity. Qed.
Lemma Ybyt {F}(s t:state 64 F)off key scratch w:FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s key w ->evaluate(Ybyq off key,s)=(None,t) ->locals t=locals s/\globals t=globals s/\memory t(scratch+n2w off)%w=panSem.Word w/\ (forall a,a<>(scratch+n2w off)%w ->memory t a=memory s a).
Proof.
intros Sc V Put;assert(A:eval s(YbyM off)=Some(ValWord(scratch+n2w off)%w)).
{ unfold YbyM;destruct(N.eqb_spec off 0)as[->|Nz];[rewrite(proj1 WORD_ADD_0);exact Sc|].
cbn[eval extra.OPT_MMAP];rewrite Sc;change(Some(ValWord(scratch+(n2w off+n2w 0))%w)=Some(ValWord(scratch+n2w off)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Ybl _ _ _ _ Put)as(L&G);destruct(YbS s t _(Var Local key)_ _ A V Put)as(_&Read&Other);tauto.
Qed.
Theorem Ybyu {F}(s t:state 64 F)scratch lo hi rq n base(limit:word 64):code s=Yi ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "o_pl")lo ->Ya s(strlit "o_vh")hi ->Ya s(strlit "o_rq")rq ->Ya s(strlit "nlen")n ->w2n scratch+16<dimword 64 ->w2n base+w2n n<=w2n limit ->evaluate(Ybyp,s)=(None,t) ->lo=n2w 44/\w2n(base+lo)%w+w2n(hi-lo)%w<=w2n limit.
Proof.
intros C Sc Lo Hi Rq Len Room Fits E;rewrite Ybys in E.
destruct(Ya1 _ _ _ _ E)as(a&S0&T0);destruct(Ya1 _ _ _ _ T0)as(b&S1&T1);destruct(Ya1 _ _ _ _ T1)as(c&S2&T2);destruct(Ya1 _ _ _ _ T2)as(d&Check&_).
destruct(Ybyt _ _ _ _ _ _ Sc Lo S0)as(La&Ga&Wa&_);rewrite(proj1 WORD_ADD_0)in Wa.
destruct(Ybyt a b 8(strlit "o_vh")scratch hi ltac:(rewrite Ga;exact Sc)ltac:(unfold Ya;rewrite La;exact Hi)S1)as(Lb&Gb&Wb&B).
destruct(Ybyt b c 16(strlit "o_rq")scratch rq ltac:(rewrite Gb,Ga;exact Sc)ltac:(unfold Ya;rewrite Lb,La;exact Rq)S2)as(Lc&Gc&Wc&D).
assert(A8:w2n(scratch+n2w 8)%w=w2n scratch+8)by(apply Yo;lia).
assert(A16:w2n(scratch+n2w 16)%w=w2n scratch+16)by(apply Yo;lia).
assert(R0:memory c scratch=panSem.Word lo)by(rewrite D,B by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Wa).
assert(R8:memory c(scratch+n2w 8)%w=panSem.Word hi)by(rewrite D by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Wb).
assert(Cc:code c=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ S2),(evaluate_code_invariant _ _ _ _ S1),(evaluate_code_invariant _ _ _ _ S0);exact C).
assert(Args:extra.OPT_MMAP(eval c)[Var Global(strlit "ssz_offs");panLang.Const(n2w 3);panLang.Const(n2w 44);loc "nlen"]=Some[ValWord scratch;ValWord(n2w 3);ValWord(n2w 44);ValWord n])by(cbn[extra.OPT_MMAP eval loc];rewrite Gc,Gb,Ga,Sc,Lc,Lb,La,Len;reflexivity).
destruct(Ybyk c d _ scratch(n2w 44)n 3 base limit Cc Args ltac:(lia)Check Fits)as(vh&X&Y&Bound).
pose proof(YdA _(Yb2 5)Ybyr eq_refl c d _ Cc Check)as Data.
rewrite(f_equal fst Data:memory d=memory c),R0 in X;injection X as ->;rewrite(f_equal fst Data:memory d=memory c),R8 in Y;injection Y as<-;auto.
Qed.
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
Import QN QT QJ QaI Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc.
Definition request_keys:=map strlit["si";"np";"o_pl";"o_vh"].
Lemma Ybyv:prefix_target(Yfu "pl")request_keys Ybyo=Some YYi.
Proof. reflexivity. Qed.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd.
Definition Y6b:=match prefix_target(fun p=>match p with Dec k _ _ _=>bool_decide(k=strlit "o_pl")|_=>false end) [] (Yh guestFn_decode_stateless_input)with Some p=>p|_=>panLang.Skip end.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK Qdc QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaY.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGe.
Definition Ybyw:=match prefix_target(fun p=>match p with Dec k _ _ _=>bool_decide(k=strlit "np")|_=>false end) [] (Yh guestFn_decode_stateless_input)with Some p=>p|_=>panLang.Skip end.
Definition Ybyx:=If(Cmp Lower(loc "nlen")(panLang.Const(n2w 44)))(discard "ssz_fail"[panLang.Const(n2w 81)])panLang.Skip.
End QaGf.
Module QaGg.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN Qdb QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe.
Definition Ybyy:=match find_binding(strlit "si")(Yh guestFn_decode_stateless_input)with Some q=>q|_=>panLang.Skip end.
End QaGg.
Module QaGh.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK Qdc QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaD QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaY.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg.
Definition Ybyz:=Yauk "ssz_check_offsets"(Yh guestFn_decode_stateless_input).
Definition Ybz0:=discard "ssz_check_offsets"[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"].
Definition Ybz1:=match Ybyz with Seq _ q=>q|_=>panLang.Skip end.
End QaGh.
Module Q3S.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaY.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Local Definition Ybz2:=Yh guestFn_decode_stateless_input.
Fixpoint skip_input_prefix(j:nat)(p:prog 64):prog 64:=match j,p with S k,Seq _ q=>skip_input_prefix k q|_,_=>p end.
Definition YJN j:=skip_input_prefix j Ybz2.
Definition Ybz3 j:=match YJN j with Seq x _=>x|_=>panLang.Skip end.
Lemma YYy {F}(s t:state 64 F)g e:code s=Yi ->evaluate(If g(discard "ssz_fail"[panLang.Const e])panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)) /\t=s.
Proof.
intros C E;pose proof(YbyX s t g e C E)as G;split;[exact G|];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E;auto.
Qed.
End Q3S.
Module QaGi.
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
Import Qa1h Qa0i Qa01 QU Qa1 Qaz QfC Qad QT QN Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qag Qtc Qaa.
Lemma Ybz4 {F}(s t:state 64 F)ret key:code s=Yi ->evaluate(copy_tail,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C E;exact(Yap key(fun _=>false)(Yb2B key)(copy_tail,s)C eq_refl _ _ E). Qed.
Theorem Ybz5 input base(s t:state 64 HostMemory)ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base) ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(blob,s)=(Some(panSem.Return ret),t) ->let next:=Yac base(n2w(LENGTH input)+n2w 8)%w in ret=panSem.RStruct[ValWord base;ValWord(n2w(LENGTH input))] /\YAE input<=YaMq/\ FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\ w2n base+YAE input+8<=w2n next/\w2n next<=w2n Yy/\ FLOOKUP(globals t)(strlit "ssz_offs")=FLOOKUP(globals s)(strlit "ssz_offs").
Proof.
intros C Hp BaseFit Align Oracle Host Domain E;cbv zeta.
destruct(YaMz input base s t ret C Hp Align Oracle Host Domain E)as(Result&Size&_).
split;[exact Result|];split;[exact Size|].
destruct(returned_decl _ _ _ _ _ _ _ E)as(len&fin& [= <-] &Main& ->).
lazymatch type of Main with evaluate(_,?a)=_=>set(start:=a)in*end.
destruct(YdE _ _ start fin ret(YaMu _ _ _)Main)as(u&LengthRead&Guard).
assert(D:sh_memaddrs start(n2w(inputStart+8)))by(change(sh_memaddrs s(n2w(inputStart+8)));rewrite Domain;exact YaMy).
destruct(YaC8 input Local(strlit "len")start Oracle Host D)as(read&Read& ->).
rewrite evaluate_eqn in LengthRead;cbn[evaluate_body eval lookup_kvar]in LengthRead.
assert(Z:Ya start(strlit "len")(n2w 0))by(unfold start,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite Z in LengthRead;change(sh_mem_load Local(strlit "len") (n2w(inputStart+8))0 start=(None,u))in LengthRead;rewrite Read in LengthRead;injection LengthRead as<-.
lazymatch type of Guard with evaluate(_,?a)=_=>set(after:=a)in*end.
apply Y4P in Guard;[destruct Guard as[_ Bind]|exact C].
destruct(Ybd _ _ _ _ _ _ _ _ Bind)as(vs&pc&ls&sh&val&mid&last&Args&L&Run&Tail& ->).
assert(Len:Ya after(strlit "len")(n2w(LENGTH input)))by(unfold after,Ya;cbn[set_ffi set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
change(extra.OPT_MMAP(eval after)[increment(strlit "len")(n2w 8)]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args;rewrite(Ybh after _ _(n2w 8)Len)in Args;injection Args as<-.
unfold lookup_code in L;rewrite(C:code after=Yi),Yex in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?a)=_=>set(entry:=a)in*end.
assert(Narg:Ya entry(strlit "n")(n2w(LENGTH input)+n2w 8)%w)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdU entry mid _ _ C Narg Run)as(p&At&Space&Ceiling& -> &_&G).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord p))in At;rewrite Hp in At;injection At as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Cm:code cont=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)).
assert(Obs:forall key,FLOOKUP(globals last)key=FLOOKUP(globals mid)key)by(intro key;exact(Ybz4 cont last ret key Cm Tail)).
change(w2n(n2w(LENGTH input):word 64)<=134217712)in Size.
specialize(Space BaseFit);rewrite Yo in Space by(change(dimword 64)with 18446744073709551616;lia).
split;[change(FLOOKUP(globals last)(strlit "heap_ptr")=Some(ValWord(Yac base(n2w(LENGTH input)+n2w 8)%w)));rewrite Obs,G,FLOOKUP_UPDATE;reflexivity|].
split;[unfold YAE;lia|];split;[exact Ceiling|].
change(FLOOKUP(globals last)(strlit "ssz_offs")=FLOOKUP(globals s)(strlit "ssz_offs"));rewrite Obs,G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QaGi.
Module QaGj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QQ Qaa Qax Qdx Qa1 QaN Q3n Qdb Qam QaM Qbc QaZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ybz6 key size(p:prog 64):=forall F(s t:state 64 F)ptr a ret,mapped s ->Ya s key ptr ->w2n ptr+size<dimword 64 ->w2n a<w2n ptr ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma Ybz7 key size e:Ybz6 key size(panLang.Return e).
Proof. intros F s t ptr a ret M P Fit Before E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as _<-;reflexivity. Qed.
Lemma Ybz8 key size off e q:off<size ->Ybz6 key size q ->Ybz6 key size(Seq(panLang.Store(increment key(n2w off))e)q).
Proof.
intros Off Tail F s t ptr a ret M P Fit Before E;destruct(YcY _ _ _ _ _ _ E)as(u&Put&Run).
assert(Pu:Ya u key ptr)by(unfold Ya;rewrite(proj1(Ybl _ _ _ _ Put));exact P).
rewrite(Tail F u t ptr a ret(YI _ _ _ _ Put M)Pu Fit Before Run).
apply(YsW s u(increment key(n2w off))e _(w2n ptr)M(Ybh _ _ _ _ P));[rewrite Yo by lia;lia|exact Put|exact Before].
Qed.
Lemma Ybz9 key size k sh e q:k<>key ->Ybz6 key size q ->Ybz6 key size(Dec k sh e q).
Proof.
intros Diff Tail F s t ptr a ret M P Fit Before E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&u&_&Run& ->).
exact(Tail F(set_var k v s)u ptr a ret M(Yat _ _ _ _ _ Diff P)Fit Before Run).
Qed.
Lemma YbzA key size k e sz lim q:k<>key ->sz<>n2w 0 ->Ybz6 key size q ->Ybz6 key size(DecCall k One(strlit "ssz_fixed_list_count")[e;panLang.Const sz;panLang.Const lim]q).
Proof.
intros Diff NZ Tail F s t ptr a ret M P Fit Before E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Call&Run& ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP]in Args;destruct(eval s e)as[v|]eqn:V in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(YbyJ st z val sz(proj1 M)eq_refl NZ Call)as Clean end.
lazymatch type of Run with evaluate(_,?st)=_=>pose proof(Tail F st last ptr a ret(YI _ _ _ _ Call M) (Yat _ _ _ _ _ Diff P)Fit Before Run)as W end.
exact(eq_trans W(f_equal(fun obs=>fst obs a)Clean)).
Qed.
Definition YbzB:=match find_binding(strlit "rq")(Yh guestFn_decode_requests)with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem YbzC:Ybz6(strlit "rq")80 YbzB.
Proof. repeat first[apply Ybz9;[discriminate|]|apply YbzA;[discriminate|discriminate|]|apply Ybz8;[lia|]|apply Ybz7]. Qed.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qam Qaa Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaM QhC QtE QnV Qbc Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QdM QfC QaP QkN QaZ Qaa QU QbB.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Qaa Q4L Q3t QdM Qgv QkN.
Definition scratch_index:exp 64:=Op Add[Var Global(strlit "ssz_offs");Panop Mul[loc "i";panLang.Const(n2w 8)]].
Definition scratch_row args:=Seq(panLang.Store scratch_index(Op Or args))(panLang.Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Lemma YbzD {F} args(s t:state 64 F)scratch a j:FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "i")(n2w j) ->w2n scratch+8*j<w2n a ->evaluate(scratch_row args,s)=(None,t) ->memory t a=memory s a/\globals t=globals s/\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros Sc I Before Run;destruct(Ya1 _ _ _ _ Run)as(u&Put&Assign).
assert(Addr:eval s scratch_index=Some(ValWord(scratch+n2w(j*8))%w)).
{ cbn[scratch_index loc eval extra.OPT_MMAP];rewrite Sc,I;change(Some(ValWord(scratch+(n2w j*n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w(j*8))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
destruct(Yug _ _ _ _ Put)as(v&V);destruct(Yx1 _ _ _ _ V)as(w& ->).
assert(Diff:a<>(scratch+n2w(j*8))%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(w2n_lt a);lia);lia).
pose proof(Yabu s u _ _ _ _ Addr V Put a Diff)as Safe.
destruct(Ybl _ _ _ _ Put)as(L&G).
assert(Iu:Ya u(strlit "i")(n2w j))by(unfold Ya;rewrite L;exact I).
destruct(YcZ _ _ _ _ Assign)as(v&V1& ->);rewrite(Ybh _ _ _ _ Iu),word_add_n2w in V1;injection V1 as<-.
split;[exact Safe|];split;[exact G|apply YaT].
Qed.
Lemma YbzE {F}(s:state 64 F)j n:Ya s(strlit "i")(n2w j) ->j<=n ->n<1073741824 ->eval s(Cmp Less(loc "i")(panLang.Const(n2w n)))=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros I Le Small;cbn[loc eval];rewrite I;cbn[ValWord word_cmp];rewrite word_lt_Zs;unfold Zs.
change(INT_MIN 64)with 9223372036854775808;rewrite !w2n_n2w;repeat rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
destruct(N.leb_spec 9223372036854775808 j);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem YbzF {F} args n scratch a:forall j(s t:state 64 F),FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "i")(n2w j) ->j<=n ->n<1073741824 ->w2n scratch+8*n<=w2n a ->evaluate(While(Cmp Less(loc "i")(panLang.Const(n2w n)))(scratch_row args),s)=(None,t) ->memory t a=memory s a/\globals t=globals s.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t Sc I J Small Fit Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(YbzE s j n I J Small)in Run.
destruct(N.ltb_spec j n)as[Next|Done]in Run;[|cbn in Run;injection Run as<-;auto].
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(scratch_row args,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfQ(scratch_row args)eq_refl _ _ _ Row)as Flow;destruct r;try discriminate Run;contradiction. }
destruct(YbzD args(dec_clock s)u scratch a j Sc I ltac:(lia)Row)as(Mem&G&Iu).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
destruct(IH(clock u)ltac:(lia) (j+1)u eq_refl t ltac:(rewrite G;exact Sc)Iu ltac:(lia)Small Fit Run)as(Mt&Gt).
split;[exact(eq_trans Mt Mem)|exact(eq_trans Gt G)].
Qed.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Qgv.
Import list.
Definition YbzG {F}(s:state 64 F)(ctx:list(mlstring*shape)):=forall k sh,ALOOKUP ctx k=Some sh ->forall v,FLOOKUP(locals s)k=Some v ->shape_of v=sh.
Lemma YbzH {F}(s:state 64 F)ctx k v sh:YbzG s ctx ->shape_of v=sh ->YbzG(set_var k v s)((k,sh)::ctx).
Proof.
intros Prev Shape key expected Look val Read;cbn[ALOOKUP]in Look;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read.
destruct(decide(k=key))as[->|Apart].
- injection Read as<-;injection Look as<-;exact Shape.
- exact(Prev key expected Look val Read).
Qed.
Definition YbzI ctx(e:exp 64):=forall F(s:state 64 F)v,YbzG s ctx ->eval s e=Some v ->exists w,v=Val w.
Lemma YbzJ ctx op args:YbzI ctx(Op op args).
Proof. intros F s v _ V;destruct(Yx1 _ _ _ _ V)as(w& ->);eexists;reflexivity. Qed.
Lemma YbzK ctx k:ALOOKUP ctx k=Some One ->YbzI ctx(Var Local k).
Proof. intros K F s v T V;pose proof(T k One K v V)as S;destruct v;[eauto|discriminate S|discriminate S]. Qed.
Lemma YbzL ctx k j:j<2 ->ALOOKUP ctx k=Some(Comb[One;One]) ->YbzI ctx(RField j(Var Local k)).
Proof.
intros J K F s v T V;cbn[eval]in V;destruct(FLOOKUP(locals s)k)as[x|]eqn:X in V;[|discriminate V].
pose proof(T k _ K x X)as Shape;destruct x as[w|vs|nm fs];try discriminate Shape.
destruct vs as[|v0[|v1 vs]];try discriminate Shape;destruct vs;try discriminate Shape;cbn[shape_of MAP]in Shape;injection Shape as S0 S1.
assert(J2:j=0 \/j=1)by lia;destruct J2 as[->| ->];injection V as<-.
- destruct v0;[eauto|discriminate S0|discriminate S0].
- destruct v1;[eauto|discriminate S1|discriminate S1].
Qed.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import Qdd QaS Qa2 Qfz Qbq QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaS QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ.
Definition YbzM name:=YM4 name||preserves_key(strlit "heap_ptr")3 name.
Lemma YbzN {F} floor:@Yta(YaK floor)F YbzM.
Proof.
intros f Test;apply Bool.orb_true_iff in Test as[Alloc|Frame];[exact(YbJD floor f Alloc)|].
intros vs p ls sh Look s t v M(hp&H&Limits)E;exists hp;split;[|exact Limits].
rewrite(YbL(strlit "heap_ptr")3 f Frame vs p ls sh Look(set_locals ls s)t _(proj1 M)E);exact H.
Qed.
Definition YbzO:=map strlit["trap_with";"udivmod";"ssz_fail";"ssz_check_offsets";"ssz_fixed_list_count";"ssz_split_var_list";"decode_bytes_list";"decode_requests";"decode_payload"].
Definition YbzP:=fold_left YqS YbzO YbzM.
Lemma decoder_heap_sound {F} floor:@Yta(YaK floor)F YbzP.
Proof. exact(Ypf YqS(@Yta(YaK floor)F) (@YDk(YaK floor)(Ytj floor)F)YbzO YbzM(YbzN floor)). Qed.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ.
Definition YbzQ:=match Yh guestFn_decode_bytes_list with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
End QaGn.
Module QaGo.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qax Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaD Qa1 QhC QtE QnV Qbc Qaz Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QhO.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qbf Qa6m.
Import Q4L Q3t Q6z Qa1 Q3n Qgv QaGU QaGR QaGQ QaGj QaGk Q3S QaGW Qi2 Qaz.
Definition YbzR:=Yh guestFn_decode_requests.
Definition YbzS:=match YbzR with Seq g _=>g|_=>panLang.Skip end.
Definition Yg4:=match YbzR with Seq _ q=>q|_=>panLang.Skip end.
Definition request_loop:=match Yg4 with Dec _ _ _(Seq l _)=>l|_=>panLang.Skip end.
Definition YbzT:=match request_loop with While _(Seq(panLang.Store _(Op Or args))_)=>args|_=>[]end.
Definition YbzU:=match Yg4 with Dec _ _ _(Seq _(Seq c _))=>c|_=>panLang.Skip end.
Definition YbzV:=DecCall(strlit "rq")One(strlit "alloc")[panLang.Const(n2w 80)]YbzB.
Lemma YbzW {F}(s t:state 64 F)ret a hp:mapped s ->Yn s hp ->w2n a<w2n hp ->w2n hp<=w2n Yy ->evaluate(YbzV,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M Hp Earlier Fit E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&Look&Alloc&Tail& ->).
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z(n2w 80)val(proj1 M)eq_refl Alloc)as(p&Ptr&Room&Cap& -> &Mem&G);pose proof(YI _ _ _ _ Alloc(M:mapped en))as Mz end.
change(Yn s p)in Ptr;unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-;specialize(Room Fit);change(w2n hp+80<=w2n(Yac hp(n2w 80)))in Room.
lazymatch type of Tail with evaluate(_,?en)=_=>pose proof(YbzC F en last hp a ret Mz ltac:(apply YaT)ltac:(pose proof(w2n_lt(Yac hp(n2w 80)));lia)Earlier Tail)as W end.
change(memory last a=memory s a);rewrite W;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
Theorem YbzX {F}(s t:state 64 F)scratch hp a ret:mapped s ->Yn s hp ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n a ->w2n a<w2n hp ->w2n hp<=w2n Yy ->evaluate(YbzR,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros M H Sc Low Earlier Fit E;destruct(YaE YbzS Yg4 s t ret eq_refl E)as(b&Gate&Rest).
destruct(YYy s b _ _(proj1 M)Gate)as(_& ->).
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(v&last&Init&Run& ->);injection Init as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in Run.
assert(No:@YaMh F(fun _=>False)request_loop)by(apply YaMi;intros x y v Run0;exact(YuF(scratch_row YbzT)eq_refl _ _ _ Run0)).
destruct(YdE request_loop(Seq YbzU YbzV)en last ret No Run)as(u&Scan&Rest2).
destruct(YbzF YbzT 5 scratch a 0 en u Sc ltac:(apply YaT)ltac:(lia)ltac:(lia)Low Scan)as(W&Gu).
pose proof(YI _ _ _ _ Scan(M:mapped en))as Mu.
destruct(YaE YbzU YbzV u last ret eq_refl Rest2)as(z&Check&Alloc).
pose proof(YdA _(Yb2 4)YbzU eq_refl u z _(proj1 Mu)Check)as Read.
assert(Hz:Yn z hp)by(unfold Yn;rewrite(f_equal snd Read:globals z=globals u),Gu;exact H).
pose proof(YbzW z last ret a hp(YI _ _ _ _ Check Mu)Hz Earlier Fit Alloc)as Result.
change(memory last a=memory s a);rewrite Result,(f_equal fst Read:memory z=memory u);exact W.
Qed.
End QaGo.
Module QaGp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qam Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaM QaS Qa1 QhC QtE QnV Qbc Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaS QaP QkN QaZ Qaa QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Qaa Q4L Q3t Q6z Qa1 Q3n QkN Qgv QaGU QaGR QaGQ QaGk Q3S QaGW QaGl QaGm QaGn QaGo.
Definition YbzY {F}(s:state 64 F) (si a scratch:word 64)ctx:=Ya s(strlit "si")si/\YbzG s ctx/\ FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) /\YaK(w2n a+8)(globals s).
Definition YbzZ first ctx(p:prog 64):=forall F(start s t:state 64 F)si a scratch ret,mapped start ->reached QG.entry_call start p s ->YbzY s si a scratch ctx ->w2n si+96<dimword 64 ->w2n scratch+40<=w2n a ->(w2n a<w2n si+first \/w2n si+96<=w2n a) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Lemma Ybza first ctx e:YbzZ first ctx(panLang.Return e).
Proof. intros F start s t si a scratch ret M R L Fit Low Sep E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(_<=?_)|];try discriminate E;injection E as _<-;reflexivity. Qed.
Lemma Ybzb {F}(s:state 64 F)si a scratch ctx k v sh:k<>strlit "si" ->shape_of v=sh ->YbzY s si a scratch ctx ->YbzY(set_var k v s)si a scratch((k,sh)::ctx).
Proof. intros Ne Sh(Si&T&Sc&Floor);split;[apply Yat;assumption|];split;[exact(YbzH s ctx k v sh T Sh)|auto]. Qed.
Lemma Ybzc first ctx k sh e q:k<>strlit "si" ->YbzZ first((k,sh)::ctx)q ->YbzZ first ctx(Dec k sh e q).
Proof.
intros Ne Rest F start s t si a scratch ret M R L Fit Low Sep E.
destruct(YC4 _ _ _ _ _ _ _ _ _ R E)as(v&last&V&Sh&At&Body).
destruct(returned_decl _ _ _ _ _ _ _ E)as(v2&last2&V2&Body2& ->).
rewrite V in V2;injection V2 as<-;rewrite Body in Body2;injection Body2 as<-.
exact(Rest F start(set_var k v s)last si a scratch ret M At(Ybzb s si a scratch ctx k v sh Ne Sh L)Fit Low Sep Body).
Qed.
Lemma Ybzd {F}(s u:state 64 F)si a scratch ctx:locals u=locals s ->globals u=globals s ->YbzY s si a scratch ctx ->YbzY u si a scratch ctx.
Proof. intros L G;unfold YbzY,Ya,YbzG;rewrite L,G;auto. Qed.
Lemma Ybze first ctx off e q:first<=off<96 ->YbzI ctx e ->YbzZ first ctx q ->YbzZ first ctx(Seq(panLang.Store(increment(strlit "si")(n2w off))e)q).
Proof.
intros Off Scalar Rest F start s t si a scratch ret M R L Fit Low Sep E;destruct(YcY _ _ _ _ _ _ E)as(u&Put&Body).
destruct(Ybl _ _ _ _ Put)as(Locs&Globs).
assert(At:reached QG.entry_call start q u)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Put)]).
rewrite(Rest F start u t si a scratch ret M At(Ybzd s u si a scratch ctx Locs Globs L)Fit Low Sep Body).
destruct(Yug _ _ _ _ Put)as(v&V);destruct(Scalar F s v(proj1(proj2 L))V)as(x& ->).
apply(Yabu s u _ _ _ x(Ybh _ _ _ _(proj1 L))V Put);intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia.
Qed.
End QaGp.
Module QMc.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaS Qa2 QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaS Qac QaP.
Import asm.
Import QaB Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z Q3n Qgv QaGU QaGR QaGQ QaGk Q3S QaGW QaGl QaGm QaGn QaGo QaGp.
Definition Ybzf f args:=forall F(start s:state 64 F)vs pc ls rt(z:state 64 F)val a scratch,mapped start ->mapped s ->extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,rt)) ->reached QG.entry_call start pc(set_locals ls(dec_clock s)) ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->YaK(w2n a+8)(globals s) ->w2n scratch+40<=w2n a ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->memory z a=memory s a.
Lemma Yr9 {F} k sh f args q root(start s t:state 64 F)ret:reached root start(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ reached root start b(set_locals ls(dec_clock s)) /\evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ shape_of val=sh/\reached root start q(set_var k val(set_locals(locals s)z)) /\ evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last) /\t=YcU s last k.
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
Lemma Ybzg first ctx k sh f args q:k<>strlit "si" ->YbzP f=true ->preserves_key(strlit "ssz_offs")6 f=true ->Ybzf f args ->YbzZ first((k,sh)::ctx)q ->YbzZ first ctx(DecCall k sh f args q).
Proof.
intros Diff KeepsHeap KeepsScratch Preserve Rest F start s t si a scratch ret M R L Fit Low Sep E.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Shape&At&Body& ->).
pose proof(path_mapped _ _ _ _ M R)as Ms;destruct L as(Si&Types&Sc&Floor).
pose proof(Preserve F start s vs pc ls rt z val a scratch M Ms Args Look Visit Sc Floor Low Call)as W.
rewrite(proj1 Ms)in Look.
pose proof(decoder_heap_sound(w2n a+8)f KeepsHeap vs pc ls rt Look(dec_clock s)z val Ms Floor Call)as Fz.
pose proof(YbL(strlit "ssz_offs")6 f KeepsScratch vs pc ls rt Look(set_locals ls(dec_clock s))z _(proj1 Ms)Call)as Sz.
assert(Base:YbzY(set_locals(locals s)z)si a scratch ctx)by(exact(conj Si(conj Types(conj(eq_trans Sz Sc)Fz)))).
lazymatch type of Body with evaluate(_,?st)=_=>exact(eq_trans(Rest F start st last si a scratch ret M At(Ybzb _ _ _ _ _ _ _ _ Diff Shape Base)Fit Low Sep Body)W)end.
Qed.
End QMc.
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
Import QN QT QU Qaa Qdx QaN Qdc Qbc QaO QJ QQ Qad Qbf QfW Q4L Q3t Q6z QdB QdM QbB QaB QaZ QhI QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ybzh {F}(s t:state 64 F)(arr:word 64):=forall a,w2n a<w2n arr ->memory t a=memory s a.
Lemma Ybzi {F}(s t:state 64 F)k e arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s k(n2w j) ->8<=w2n arr<=w2n Yy ->0<j<1073741824 ->evaluate(panLang.Store(Ybxp k)e,s)=(None,t) ->Ybzh s t arr.
Proof.
intros M A I Range J Run;pose proof(Ybxq s k arr j A I)as Addr.
assert(P:w2n(arr-n2w 8)%w=w2n arr-8)by(rewrite word_sub_w2n by(apply WORD_LS;exact(proj1 Range));reflexivity).
intros a Low;apply(YsW s t(Ybxp k)e _(w2n arr)M Addr);[rewrite Yo by(change(w2n Yy)with 2952790016 in Range;change(dimword 64)with 18446744073709551616;lia);lia|exact Run|exact Low].
Qed.
Lemma Ybzj {F}(s t:state 64 F)arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->8<=w2n arr<=w2n Yy ->j<1073741824 ->evaluate(Ybxw,s)=(None,t) ->Ybzh s t arr.
Proof.
intros M A I Fit J E;unfold Ybxw in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(N.eq_dec j 0)as[->|Pos].
- assert(Z:eval s(Cmp Less(panLang.Const(n2w 0))(loc "i"))=Some(ValWord(n2w 0)))by(cbn[eval loc];rewrite I;reflexivity).
rewrite Z in E;change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;intros a _;reflexivity.
- destruct(eval s(Cmp Less(panLang.Const(n2w 0))(loc "i")))as[[[w]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[exact(Ybzi s t _ _ arr j M A I Fit ltac:(lia)E)|rewrite evaluate_eqn in E;injection E as<-;intros a _;reflexivity].
Qed.
Lemma Ybzk {F}(s t:state 64 F)e arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->w2n arr<=w2n Yy ->j<1073741824 ->evaluate(panLang.Store(indexed_address(strlit "arr")(strlit "i")16)e,s)=(None,t) ->Ybzh s t arr.
Proof.
intros M A I Fit J Run;intros a Low;apply(YsW s t(indexed_address(strlit "arr")(strlit "i")16)e _(w2n arr)M(Yvc _ _ _ _ _ _ A I));[unfold YgW;rewrite word_mul_n2w,Yo by(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia);lia|exact Run|exact Low].
Qed.
Theorem Ybzl {F}(s t:state 64 F)arr j:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->8<=w2n arr<=w2n Yy ->j<1073741824 ->evaluate(split_row,s)=(None,t) ->Ybzh s t arr/\Ya t(strlit "i")(n2w(j+1)).
Proof.
intros M A I Fit J Run;pose proof Run as Orig;rewrite Yby0 in Run.
destruct(YdV _ _ _ _ _ _ Run)as(o&last&Ov&Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(Ya1 _ _ _ _ Body)as(u&Check&Rest);destruct(Ya1 _ _ _ _ Rest)as(v&Maybe&R);destruct(Ya1 _ _ _ _ R)as(z&Put&Bumps).
assert(Me:mapped en)by exact M.
pose proof(YdA _(YtP 3)Ybxy eq_refl en u _(proj1 Me)Check)as Data.
assert(Ae:Ya en(strlit "arr")arr)by(apply Yat;[discriminate|exact A]);assert(Ie:Ya en(strlit "i")(n2w j))by(apply Yat;[discriminate|exact I]).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaO.Ybf _ Ybxy eq_refl _ _ _ Check Logic.I);exact Ae).
assert(Iu:Ya u(strlit "i")(n2w j))by(unfold Ya;rewrite(QaO.Ybf _ Ybxy eq_refl _ _ _ Check Logic.I);exact Ie).
assert(Av:Ya v(strlit "arr")arr)by(unfold Ya;rewrite(QaO.Ybf _ Ybxw eq_refl _ _ _ Maybe Logic.I);exact Au).
assert(Iv:Ya v(strlit "i")(n2w j))by(unfold Ya;rewrite(QaO.Ybf _ Ybxw eq_refl _ _ _ Maybe Logic.I);exact Iu).
pose proof(YI _ _ _ _ Check Me)as Mu;pose proof(Ybzj u v arr j Mu Au Iu Fit J Maybe)as P.
pose proof(Ybzk v z _ arr j(YI _ _ _ _ Maybe Mu)Av Iv(proj2 Fit)J Put)as W.
destruct(Ya1 _ _ _ _ Bumps)as(y&Prev&Next);destruct(YcZ _ _ _ _ Prev)as(pv&Pv& ->);destruct(YcZ _ _ _ _ Next)as(iv&Iv0& ->).
split.
- intros a Low;change(memory z a=memory s a);rewrite W,P by exact Low;pose proof(f_equal fst Data)as D;change(memory u=memory s)in D;rewrite D;reflexivity.
- pose proof(YhZ(strlit "i")split_row 1 eq_refl s _ I)as N;rewrite Orig in N;rewrite word_add_n2w in N;exact N.
Qed.
Theorem Ybzm {F} arr n:forall j(s t:state 64 F),mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "count")(n2w n) ->8<=w2n arr<=w2n Yy ->j<=n ->n<1073741824 ->evaluate(While YV4 split_row,s)=(None,t) ->Ybzh s t arr.
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t M A I C Fit J N Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Yby3 s j n I C J N)in Run.
destruct(N.ltb_spec j n)as[Lt|Done]in Run.
2:{ cbn in Run;injection Run as<-;intros a _;reflexivity. }
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in Run.
destruct(evaluate(split_row,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfQ split_row eq_refl _ _ _ Row)as Flow;destruct r;try discriminate;contradiction. }
destruct(Ybzl(dec_clock s)u arr j M A I Fit ltac:(lia)Row)as(W&Id).
assert(Au:Ya u(strlit "arr")arr)by(unfold Ya;rewrite(QaO.Ybf(strlit "arr")split_row eq_refl _ _ _ Row Logic.I);exact A).
assert(Cu:Ya u(strlit "count")(n2w n))by(unfold Ya;rewrite(QaO.Ybf(strlit "count")split_row eq_refl _ _ _ Row Logic.I);exact C).
pose proof(evaluate_clock _ _ _ _ Row)as Time;change(clock u<=clock s-1)in Time.
pose proof(IH(clock u)ltac:(lia) (j+1)u eq_refl t(YI _ _ _ _ Row M)Au Id Cu Fit ltac:(lia)N Run)as Rest.
intros a L;exact(eq_trans(Rest a L)(W a L)).
Qed.
End QaGq.
Module QaGr.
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
Import QN QT QU QaN Qdc Qbc QaO QJ Q5y QaX Qa4 Q3S QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition first_offset_test:=match Ybxj with Seq(If g _ _)_=>g|_=>panLang.Const(n2w 0)end.
Lemma Ybzn {F}(s:state 64 F)first:Ya s(strlit "first")first ->eval s first_offset_test=Some(ValWord(n2w 0)) ->0<w2n(word_lsr first 2).
Proof.
intros V G;rewrite w2n_lsr;change(0<w2n first/4).
destruct(N.lt_ge_cases(w2n first)4)as[Small|Enough];[|lia].
assert(Cases:first=n2w 0 \/first=n2w 1 \/first=n2w 2 \/first=n2w 3).
{ rewrite<-(n2w_w2n first)at 1 2 3 4;assert(w2n first=0 \/w2n first=1 \/w2n first=2 \/w2n first=3)by lia;intuition congruence. }
change(eval s(Cmp NotEqual(panLang.Const(n2w 0))(Op Or[Cmp Equal(loc "first")(panLang.Const(n2w 0));Cmp NotEqual(Op And[loc "first";panLang.Const(n2w 3)])(panLang.Const(n2w 0));Cmp Lower(loc "len")(loc "first")]))=Some(ValWord(n2w 0)))in G.
cbn[eval loc extra.OPT_MMAP]in G;rewrite V in G;destruct Cases as[->|[->|[->| ->]]];destruct(FLOOKUP(locals s)(strlit "len"))as[[[len]| | ]|]in G;cbn[ValWord word_cmp]in G;try lazymatch type of G with context[(?a<+ ?b)%w]=>destruct(a<+b)%w in G end;discriminate G.
Qed.
Theorem Ybzo {F}(start last:state 64 F):code start=Yi ->reached QG.entry_call start Ybxl last ->exists count,Ya last(strlit "count")count/\0<w2n count<1073741824.
Proof.
intros C At;destruct(YeO _ _ _ _ _ _ Ybxn C At)as(s&Site&q1&u& [= <-] &D1&q2&v& [= <-] &Guard&q3&w& [= <-] &D2&q4&z& [= <-] &Lim&_& ->).
inversion D1;subst;inversion Guard;subst;inversion D2;subst;inversion Lim;subst.
lazymatch goal with V:eval s _=Some ?v|-_=>destruct(installed_split_first F s v V)as(first& -> &Small)end.
assert(Positive:0<w2n(word_lsr first 2)).
{ set(st:=set_var(strlit "first")(ValWord first)s).
apply(Ybzn st first(YaT _ _ _)).
assert(Cs:code st=Yi)by(exact(eq_trans(Ymf _ _ _ _ Site)C)).
lazymatch goal with G:evaluate(_,set_var _(ValWord first)s)=(None,?u)|-_=>exact(proj1(YYy st u first_offset_test(n2w 21)Cs G))end. }
lazymatch goal with V:eval ?st(panLang.Shift _ _ _)=Some ?v|-_=>assert(I:Ya st(strlit "first")first)by(unfold Ya;lazymatch goal with G:evaluate(?guard,?u)=(None,st)|-_=>rewrite(QaO.Ybf(strlit "first")guard eq_refl u st _ G Logic.I);apply YaT end);cbn[eval]in V;rewrite I in V;injection V as<- end.
exists(word_lsr first 2);split.
- unfold Ya;lazymatch goal with E:evaluate(?guard,_)=(None,?st)|-FLOOKUP(locals ?st)_=_=>rewrite(QaO.Ybf(strlit "count")guard eq_refl _ _ _ E Logic.I);apply YaT end.
- split;[exact Positive|rewrite w2n_lsr;change(w2n first/4<1073741824);change(w2n first<4294967296)in Small;lia].
Qed.
End QaGr.
Module QaGs.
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
Import QN QT QU QaN Qbc QaO Qam QJ QQ Qad Qbf QfW Q5y Q3t QdM QaZ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGq QaGr QaGP QaGQ QaGn Qa1 Qaz Qax Qac Qad Qae Qw4 Qbp Qcz Qfv Qaj Qbf.
Lemma Ybzp {F}(s t:state 64 F)ret arr n:mapped s ->Ya s(strlit "arr")arr ->Ya s(strlit "count")(n2w n) ->8<=w2n arr<=w2n Yy ->0<n<1073741824 ->evaluate(Ybxu,s)=(Some(panSem.Return ret),t) ->Ybzh s t arr.
Proof.
intros M A C Fit N Run;rewrite Yby7 in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i&u& [= <-] &U& ->).
destruct(returned_decl _ _ _ _ _ _ _ U)as(prev&v&P&V& ->).
lazymatch type of V with evaluate(_,?st)=_=>set(en:=st)in V end.
assert(Ae:Ya en(strlit "arr")arr)by(apply Yat;[discriminate|apply Yat;[discriminate|exact A]]).
assert(Ce:Ya en(strlit "count")(n2w n))by(apply Yat;[discriminate|apply Yat;[discriminate|exact C]]).
assert(I:Ya en(strlit "i")(n2w 0))by(apply Yat;[discriminate|apply YaT]).
destruct(Qaz.YdE(While YV4 split_row)_ _ _ _(fun st fin r E=>YfQ(While YV4 split_row)eq_refl st fin(Some(panSem.Return r))E)V)as(z&Loop&Finish).
pose proof(Ybzm arr n 0 en z M Ae I Ce Fit(N.le_0_l _) (proj2 N)Loop)as Keep.
assert(Az:Ya z(strlit "arr")arr)by(unfold Ya;rewrite(QaO.Ybf(strlit "arr") (While YV4 split_row)eq_refl _ _ _ Loop Logic.I);exact Ae).
assert(Cz:Ya z(strlit "count")(n2w n))by(unfold Ya;rewrite(QaO.Ybf(strlit "count") (While YV4 split_row)eq_refl _ _ _ Loop Logic.I);exact Ce).
destruct(YcY _ _ _ _ _ _ Finish)as(last&Put&End).
pose proof(Ybzi z last _ _ arr n(YI _ _ _ _ Loop M)Az Cz Fit N Put)as W.
unfold Yby6 in End;rewrite evaluate_eqn in End;cbn[evaluate_body]in End;destruct(eval last _)in End;try discriminate End;destruct(_<=?_)in End;[injection End as _<-|discriminate End];intros a L;change(memory last a=memory s a);exact(eq_trans(W a L)(Keep a L)).
Qed.
Theorem Ybzq {F}(s t:state 64 F)ret arr n:mapped s ->Yn s arr ->8<=w2n arr<=w2n Yy ->Ya s(strlit "count")(n2w n) ->0<n<1073741824 ->evaluate(Ybxl,s)=(Some(panSem.Return ret),t) ->Ybzh s t arr.
Proof.
intros M H Fit Count N Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&u&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Count in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(YdU st u _ val(proj1 M)eq_refl Call)as(h&Hp&_&_& -> &Mem&_)end.
change(Yn s h)in Hp;unfold Yn in Hp,H;rewrite H in Hp;injection Hp as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in Tail end.
assert(Ce:Ya en(strlit "count")(n2w n))by(apply Yat;[discriminate|exact Count]).
pose proof(Ybzp en last ret arr n(YI _ _ _ _ Call M) (YaT _ _ _)Ce Fit N Tail)as W.
intros a L;change(memory last a=memory s a);rewrite W by exact L;exact(f_equal(fun mem=>mem a)Mem).
Qed.
Theorem Ybzr {F}(start s t:state 64 F)ret arr:mapped start ->mapped s ->reached QG.entry_call start Ybxg s ->Yn s arr ->8<=w2n arr<=w2n Yy ->evaluate(Ybxg,s)=(Some(panSem.Return ret),t) ->Ybzh s t arr.
Proof.
intros Ms M Site H Fit Run;pose proof(proj1 Ms)as Cs;change(evaluate(Seq YbyA YbyB,s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YbyA,s))as[r u]eqn:G in Run.
pose proof(YdA _(YtP 3)YbyA eq_refl s u r(proj1 M)G)as MG.
destruct r as[r|]in G,MG,Run.
{ injection Run as _<-;intros a _;exact(f_equal(fun obs=>fst obs a)MG). }
assert(Su:reached QG.entry_call start YbyB u)by(eapply reached_child;[exact Site|exact(seq_right_run _ _ _ _ G)]).
destruct(Yg9 _ _ _ _ YbyC _ _ _ _ _ Su Run)as(b&last&P&At&_&Body).
destruct(YfM _ _ _ _ _ P)as(pre&Cut&Before).
pose proof(YI _ _ _ _ G M)as Mu.
pose proof(YdA _(YtP 3) (before_mark Ybxm YbyB)eq_refl u pre _(proj1 Mu)Cut)as Clean.
assert(B:Yx b=Yx s)by(exact(eq_trans(eq_sym Before)(eq_trans Clean MG))).
assert(Hb:Yn b arr)by(unfold Yn;rewrite(f_equal snd B:globals b=globals s);exact H).
destruct(Ybzo start b Cs At)as(cnt&Count&Limit).
rewrite<-(n2w_w2n cnt)in Count.
assert(Mb:mapped b)by exact(path_mapped _ _ _ _ Ms At).
pose proof(Ybzq b last ret arr(w2n cnt)Mb Hb Fit Count Limit Body)as W.
destruct(Ysm _ _ _ _ _ P _ _ Body)as(z&R&Out);rewrite Run in R;injection R as<-.
intros a L;rewrite(f_equal fst Out:memory t=memory last),W by exact L;exact(f_equal(fun obs=>fst obs a)B).
Qed.
Theorem Ybzs {F}(start s t:state 64 F)ret arr:mapped start ->reached QG.entry_call start(Yh guestFn_decode_bytes_list)s ->Yn s arr ->8<=w2n arr<=w2n Yy ->evaluate(Yh guestFn_decode_bytes_list,s)=(Some(panSem.Return ret),t) ->Ybzh s t arr.
Proof.
intros M R Hp Fit E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(Yzo _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Cont&Tail).
assert(Fn:FLOOKUP Yi(strlit "ssz_split_var_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One)],(Ybxg,Comb[One;One])))by(vm_compute;reflexivity).
rewrite(proj1 Ms)in Look;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn Look)as Eq;subst pc.
lazymatch type of Call with evaluate(_,?entry)=_=>pose proof(Ybzr start entry z val arr M Ms Visit Hp Fit Call)as Keep end.
lazymatch type of Tail with evaluate(_,?bound)=_=>pose proof(YdA _(Yb2 3)YbzQ eq_refl bound last _(proj1(path_mapped _ _ _ _ M Cont))Tail)as Clean end.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs2&pc2&ls2&rt2&v2&z2&last2&Args2&Look2&Call2&Tail2& ->).
rewrite Args in Args2;injection Args2 as<-;rewrite(proj1 Ms),Look in Look2;injection Look2 as<- <- <-.
rewrite Call in Call2;injection Call2 as<- <-;rewrite Tail in Tail2;injection Tail2 as<-.
intros a Earlier;change(memory last a=memory s a);rewrite(f_equal fst Clean:memory last=memory z);apply Keep,Earlier.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z Q3n Qgv QaGU QaGR QaGQ QaGk Q3S QaGW QaGl QaGm QaGn QaGo QaGp QMc QaGs.
Lemma Ybzt args:Ybzf(strlit "decode_requests")args.
Proof.
intros F start s vs pc ls rt z val a scratch M Ms A Look R Sc(hp&H&Earlier&Fit)Low E.
assert(Fn:FLOOKUP Yi(strlit "decode_requests")=Some([(strlit "p",One);(strlit "len",One)],(YbzR,One)))by(vm_compute;reflexivity).
rewrite(proj1 Ms)in Look;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
exact(YbzX(set_locals ls(dec_clock s))z scratch hp a val Ms H Sc Low ltac:(lia)Fit E).
Qed.
Lemma Ybzu args:Ybzf(strlit "decode_bytes_list")args.
Proof.
intros F start s vs pc ls rt z val a scratch M Ms A Look R Sc(hp&H&Earlier&Fit)Low E.
assert(Fn:FLOOKUP Yi(strlit "decode_bytes_list")=Some([(strlit "p",One);(strlit "len",One);(strlit "lim",One);(strlit "maxb",One)],(Yh guestFn_decode_bytes_list,Comb[One;One])))by(vm_compute;reflexivity).
rewrite(proj1 Ms)in Look;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
exact(Ybzs start(set_locals ls(dec_clock s))z val hp M R H ltac:(lia)E a ltac:(lia)).
Qed.
Lemma Ybzv e sz lim:sz<>n2w 0 ->Ybzf(strlit "ssz_fixed_list_count")[e;panLang.Const sz;panLang.Const lim].
Proof.
intros NZ F start s vs pc ls rt z val a scratch M Ms A Look R Sc Floor Low E.
assert(Fn:FLOOKUP Yi(strlit "ssz_fixed_list_count")=Some([(strlit "len",One);(strlit "sz",One);(strlit "lim",One)],(Yh guestFn_ssz_fixed_list_count,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP]in A;destruct(eval s e)as[v|]eqn:V in A;[injection A as<-|discriminate A].
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of E with evaluate(_,?st)=_=>exact(f_equal(fun obs=>fst obs a)(YbyJ st z val sz(proj1 Ms)eq_refl NZ E))end.
Qed.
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
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX QaO Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaD Qa1 QhC QtE QnV Qbc Qaz Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QhO QU.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qbf Qa6m.
Import Q4L Q3t Q6z Qa1 Q3n Qgv QaGU QaGR QaGQ QaGk Q3S QaGW QaGl QaGm QaGn QaGo QaGp Qi2 Qaz.
Lemma Ybzw first ctx p q:(forall k,QaO.framed k p=true) ->arithmetic_read_only(arithmetic_reader 5)p=true ->QcE.falls_through p=true ->YbzZ first ctx q ->YbzZ first ctx(Seq p q).
Proof.
intros Frame Safe Fall Rest F start s t si a scratch ret M R(Si&Types&Sc&Floor)Fit Low Sep E.
destruct(YaE p q s t ret Fall E)as(u&Read&Body).
pose proof(YdA _(Yb2 5)p Safe s u _(proj1(path_mapped _ _ _ _ M R))Read)as Data.
assert(At:reached QG.entry_call start q u)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Read)]).
assert(K:forall k,FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intro k;exact(QaO.Ybf k p(Frame k)_ _ _ Read Logic.I)).
assert(L:YbzY u si a scratch ctx).
{ split;[unfold Ya;rewrite K;exact Si|];split;[intros k sh A v;rewrite K;exact(Types k sh A v)|];rewrite(f_equal snd Data:globals u=globals s);auto. }
rewrite(Rest F start u t si a scratch ret M At L Fit Low Sep Body);exact(f_equal(fun obs=>fst obs a)Data).
Qed.
Definition witness_scan args:=While(Cmp Less(loc "i")(panLang.Const(n2w 3)))(scratch_row args).
Lemma Ybzx first ctx args q:ALOOKUP ctx(strlit "i")=None ->YbzZ first ctx q ->YbzZ first ctx(Dec(strlit "i")One(panLang.Const(n2w 0))(Seq(witness_scan args)q)).
Proof.
intros Fresh Rest F start s t si a scratch ret M R(Si&Types&Sc&Floor)Fit Low Sep E.
destruct(YC4 _ _ _ _ _ _ _ _ _ R E)as(v&last&Init&_&Rb&Run);injection Init as<-.
set(b:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
assert(No:@YaMh F(fun _=>False)(witness_scan args))by(apply YaMi;intros x y w Bad;exact(YuF(scratch_row args)eq_refl _ _ _ Bad)).
destruct(YdE(witness_scan args)q b last ret No Run)as(u&Loop&Body).
assert(Ru:reached QG.entry_call start q u)by(eapply reached_child;[exact Rb|exact(seq_right_run _ _ _ _ Loop)]).
destruct(YbzF args 3 scratch a 0 b u Sc ltac:(apply YaT)ltac:(lia)ltac:(lia)ltac:(lia)Loop)as(W&G).
assert(K:forall k,k<>strlit "i" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k).
{ intros k Ne;assert(Frame:QaO.framed k(witness_scan args)=true)by(change(negb(bool_decide(k=strlit "i"))=true);rewrite bool_decide_eq_false_2 by exact Ne;reflexivity).
rewrite(QaO.Ybf k _ Frame _ _ _ Loop Logic.I);unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence. }
assert(L:YbzY u si a scratch ctx).
{ split;[unfold Ya;rewrite K by discriminate;exact Si|];split.
- intros k sh A v;rewrite K by(intro Eq;subst k;congruence);exact(Types k sh A v).
- rewrite G;auto. }
pose proof(Rest F start u last si a scratch ret M Ru L Fit Low Sep Body)as End.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v2&final&Init&Run2& ->);injection Init as<-;unfold b in Run;rewrite Run in Run2;injection Run2 as<-;exact(eq_trans End W).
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN Qdb QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z Q3n Qgv QaGU QaGR QaGQ QaGk Q3S QaGW QaGl QaGm QaGn QaGo QaGp QMc QaGt QaGu QaGb.
Ltac verify_input_tail:=repeat first[apply Ybze;[lia|first[apply YbzJ|apply YbzK;reflexivity|apply YbzL;[lia|reflexivity]]|]|apply Ybzg;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity|first[apply Ybzt|apply Ybzu|apply Ybzv;discriminate]|]|apply Ybzx;[reflexivity|]|apply Ybzc;[discriminate|]|apply Ybzw;[intro;reflexivity|vm_compute;reflexivity|reflexivity|]|apply Ybza].
Theorem Ybzy:YbzZ 8[]Ybyn.
Proof. verify_input_tail. Qed.
Definition Ybzz:=match Qdb.find_binding(strlit "rq")Ybyn with|Some(DecCall _ _ _ _(Seq _ q))=>q|_=>panLang.Skip end.
Theorem Yc00:YbzZ 40[]Ybzz.
Proof. verify_input_tail. Qed.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qax Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaD Qdd QaS Qbq QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaS QaP.
Import asm.
Import Qw4 QaD Qec.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qbf Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGm.
Theorem Yc01 {F}(s t:state 64 F)name sh body bytes hp ret:arena_check YbzP body=true ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(DecCall name sh(strlit "alloc")[panLang.Const bytes]body,s)=(Some(panSem.Return ret),t) ->YaK(w2n hp+w2n bytes)(globals t).
Proof.
intros Safe M Hp Fit E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u&Args&Look&Alloc&Run& ->).
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z bytes v(proj1 M)eq_refl Alloc)as(p&H&Room&Cap& -> &_&G);pose proof(YI _ _ _ _ Alloc(M:mapped en))as Mz end.
change(Yn s p)in H;unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
assert(Floor:YaK(w2n hp+w2n bytes)(globals z))by(exists(Yac hp bytes);split;[rewrite G,FLOOKUP_UPDATE;reflexivity|split;auto]).
lazymatch type of Run with evaluate(_,?en)=_=>exact(Yql _(Ytj _)_(decoder_heap_sound _)body Safe en u _ Mz Floor Run Logic.I)end.
Qed.
Definition payload_fields_body:=match Yh guestFn_decode_payload with Seq _(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Theorem Yc02 {F}(s t:state 64 F)pl ret:mapped s ->Yn s pl ->w2n pl<=w2n Yy ->evaluate(Yh guestFn_decode_payload,s)=(Some(panSem.Return ret),t) ->YaK(w2n pl+136)(globals t).
Proof.
intros M H Fit E;destruct(YaE YbxW(DecCall(strlit "pl")One(strlit "alloc")[panLang.Const(n2w 136)]payload_fields_body)s t ret eq_refl E)as(a&Gate&Run).
pose proof(YdA _(Yb2 3)YbxW eq_refl s a _(proj1 M)Gate)as Clean.
exact(Yc01 a t _ _ payload_fields_body(n2w 136)pl ret eq_refl(YI _ _ _ _ Gate M)ltac:(unfold Yn;rewrite(f_equal snd Clean:globals a=globals s);exact H)Fit Run).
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
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qad Qam Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import Qep QaM QaH Qa2 QhC QtE QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN QAN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGb QaGv QMc QaGp QaGw.
Lemma Yc03 {F}(start s t:state 64 F)si ret:reached QG.entry_call start Ybyn s ->Ya s(strlit "si")si ->evaluate(Ybyn,s)=(Some(panSem.Return ret),t) ->ret=ValWord si.
Proof.
intros R Si E;assert(Site:prefix_target return_mark[strlit "si"]Ybyn=Some(panLang.Return(loc "si")))by reflexivity.
destruct(checked_prefix _ _ _ _ Site _ _ _ _ _ R E)as(b&last&At&Slots&Run).
apply Yuw in Run;change(FLOOKUP(locals b)(strlit "si")=Some ret)in Run;rewrite(Slots _(or_introl eq_refl)),Si in Run;congruence.
Qed.
Theorem Yc04 {F}(start s t:state 64 F)si pl scratch raw n ret:mapped start ->reached QG.entry_call start YYi s ->Ya s(strlit "si")si ->Yn s pl ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->extra.OPT_MMAP(eval s)Ybyl=Some[ValWord raw;ValWord n] ->evaluate(YYi,s)=(Some(panSem.Return ret),t) ->ret=ValWord si/\memory t si=panSem.Word pl/\memory t pl=panSem.Word raw/\ (forall bound:word 64,w2n raw+w2n n<=w2n bound ->w2n(raw+n2w 32)%w+27<=w2n bound).
Proof.
intros M Site Si Hp Sc Gap Order Fit A E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Call&Shape&Cont&Body& ->).
rewrite A in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_payload,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(entry:=x)in*end.
assert(P:Ya entry(strlit "p")raw)by reflexivity.
assert(L:Ya entry(strlit "len")n)by reflexivity.
destruct(YbyW start entry z raw pl scratch val M Visit P Hp Sc ltac:(lia)Fit Call)as(-> &Raw).
destruct(YcY _ _ _ _ _ _ Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?b)=_=>set(install:=b)in*end.
assert(SiB:Ya install(strlit "si")si)by(apply Yat;[discriminate|exact Si]).
assert(PlB:Ya install(strlit "pl")pl)by apply YaT.
pose proof(Ybh install(strlit "si")si(n2w 0)SiB)as Dest;rewrite(proj1 WORD_ADD_0)in Dest.
destruct(YbS install u _(loc "pl")si pl Dest PlB Put)as(_&W&Rest).
assert(At:reached QG.entry_call start Ybyn u)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
destruct(Ybl _ _ _ _ Put)as(Locs&G).
assert(Siu:Ya u(strlit "si")si)by(unfold Ya;rewrite Locs;exact SiB).
assert(Sz:FLOOKUP(globals z)(strlit "ssz_offs")=Some(ValWord scratch)).
{ rewrite(YbP(strlit "ssz_offs")_(YbL(strlit "ssz_offs")6) (Yh guestFn_decode_payload)eq_refl entry z _(proj1 Ms)Call);exact Sc. }
destruct(Yc02 entry z pl(ValWord pl)Ms Hp Fit Call)as(hp&Hz&Room&Cap).
assert(Hu:Yn u hp)by(unfold Yn;rewrite G;exact Hz).
assert(Su:FLOOKUP(globals u)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sz).
assert(Keep:forall a:word 64,w2n scratch+40<=w2n a ->w2n a+8<=w2n hp ->(a=si \/w2n si+96<=w2n a) ->memory last a=memory u a).
{ intros a Low Earlier Where;apply(Ybzy F start u last si a scratch ret M At);[|pose proof(w2n_lt pl);lia|exact Low|destruct Where as[->|];[left;lia|right;assumption]|exact Tail].
split;[exact Siu|];split;[intros k sh Bad;discriminate Bad|];split;[exact Su|exists hp;auto]. }
split;[exact(Yc03 start u last si ret At Siu Tail)|].
split;[change(memory last si=panSem.Word pl);rewrite(Keep si Gap ltac:(lia) (or_introl eq_refl));exact W|];split.
- change(memory last pl=panSem.Word raw);rewrite(Keep pl ltac:(lia)ltac:(lia) (or_intror Order)),Rest by(intro Eq;apply(f_equal w2n)in Eq;lia);exact Raw.
- intros bound Room0;exact(YbxY entry z _ raw n bound(proj1 Ms)L Call Room0).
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
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import Qfv Qa2 Qa1 QhC QtE Qcz QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z Qa1 QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGx.
Definition Yc05 {F}(t:state 64 F)ret si pl raw:=ret=ValWord si/\memory t si=panSem.Word pl/\memory t pl=panSem.Word raw.
Lemma Yc06 {F}(s t:state 64 F)ret si pl raw:memory t=memory s ->Yc05 s ret si pl raw ->Yc05 t ret si pl raw.
Proof. unfold Yc05;intros ->;auto. Qed.
Lemma Yc07 {F} k sh e q root(start s t:state 64 F)ret:reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->exists v u,eval s e=Some v/\reached root start q(set_var k v s) /\evaluate(q,set_var k v s)=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
intros At Run;destruct(YC4 _ _ _ _ _ _ _ _ _ At Run)as(v&u&Ev&Sh&R&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v2&u2&Ev2&Tail2& ->);rewrite Ev in Ev2;injection Ev2 as<-;rewrite Tail in Tail2;injection Tail2 as<-;exists v,u;auto.
Qed.
Theorem Yc08 {F}(start s t:state 64 F)scratch lo hi rq n base(limit si pl:word 64)ret:mapped start ->reached QG.entry_call start Ybyo s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s pl ->Ya s(strlit "si")si ->Ya s(strlit "np")base ->Ya s(strlit "o_pl")lo ->Ya s(strlit "o_vh")hi ->Ya s(strlit "o_rq")rq ->Ya s(strlit "nlen")n ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n base+w2n n<=w2n limit ->evaluate(Ybyo,s)=(Some(panSem.Return ret),t) ->Yc05 t ret si pl(base+n2w 44)%w/\w2n((base+n2w 44)+n2w 32)%w+27<=w2n limit.
Proof.
intros M Site Sc Hp Si Np Lo Hi Rq Len Gap Order Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
destruct(Yg9 _ _ _ _ Ybyv _ _ _ _ _ Site E)as(b&last&Path&At&Slots&Run).
destruct(YfM _ _ _ _ _ Path)as(pre&Cut&Data).
destruct(Ybyu s pre scratch lo hi rq n base limit C Sc Lo Hi Rq Len ltac:(pose proof(w2n_lt pl);lia)Room Cut)as(-> &Bound).
assert(Keys:forall k,List.In k request_keys ->forall w,Ya s k w ->Ya b k w)by(intros k InK w Word;unfold Ya;rewrite(Slots k InK);exact Word).
assert(Globals:forall key,call_global_check key(preserves_key key 5)Ybyp=true ->FLOOKUP(globals b)key=FLOOKUP(globals s)key).
{ intros key Check;rewrite<-(f_equal snd Data:globals pre=globals b);exact(YbP _ _(YbL _ 5)_ Check s pre None C Cut). }
assert(Args:extra.OPT_MMAP(eval b)Ybyl=Some[ValWord(base+n2w 44)%w;ValWord(hi-n2w 44)%w]).
{ cbn[Ybyl extra.OPT_MMAP loc eval].
rewrite(Keys(strlit "np")ltac:(cbn;auto)_ Np),(Keys(strlit "o_pl")ltac:(cbn;auto)_ Lo),(Keys(strlit "o_vh")ltac:(cbn;auto)_ Hi).
change(Some[ValWord(base+(n2w 44+n2w 0))%w;ValWord(hi-n2w 44)%w]=Some[ValWord(base+n2w 44)%w;ValWord(hi-n2w 44)%w]);rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(Yc04 start b last si pl scratch(base+n2w 44)%w(hi-n2w 44)%w ret M At(Keys(strlit "si")ltac:(cbn;auto)_ Si)ltac:(unfold Yn;rewrite Globals by reflexivity;exact Hp)ltac:(rewrite Globals by reflexivity;exact Sc)Gap Order Fit Args Run)as(Out&Obj&Raw&Range).
destruct(Ysm _ _ _ _ _ Path _ _ Run)as(z&Run2&Data2);rewrite E in Run2;injection Run2 as<-.
split;[apply(Yc06 last t _ _ _ _(f_equal fst Data2));exact(conj Out(conj Obj Raw))|exact(Range limit Bound)].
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
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX QaO Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaD QhC QtE QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QU.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qbf Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGy QaGe QaGf.
Theorem Yc09 {F}(start s t:state 64 F)scratch n base(limit si pl:word 64)ret:mapped start ->reached QG.entry_call start Y6b s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s pl ->Ya s(strlit "si")si ->Ya s(strlit "np")base ->Ya s(strlit "nlen")n ->w2n scratch+40<=w2n si ->w2n si+96<=w2n pl ->w2n pl<=w2n Yy ->w2n base+w2n n<=w2n limit ->evaluate(Y6b,s)=(Some(panSem.Return ret),t) ->Yc05 t ret si pl(base+n2w 44)%w/\w2n((base+n2w 44)+n2w 32)%w+27<=w2n limit.
Proof.
intros M Site Sc Hp Si Np Len Gap Order Fit Room E.
destruct(Yc07 _ _ _ _ _ _ _ _ _ Site E)as(v0&t0&Eval0&Site0&E0&Mem0).
destruct(Yx1 _ _ _ _ Eval0)as(lo& ->).
destruct(Yc07 _ _ _ _ _ _ _ _ _ Site0 E0)as(v1&t1&Eval1&Site1&E1&Mem1).
destruct(Yx1 _ _ _ _ Eval1)as(hi& ->).
destruct(Yc07 _ _ _ _ _ _ _ _ _ Site1 E1)as(v2&t2&Eval2&Site2&E2&Mem2).
destruct(Yx1 _ _ _ _ Eval2)as(rq& ->).
lazymatch type of E2 with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Old:forall k w,k<>strlit "o_rq" ->k<>strlit "o_vh" ->k<>strlit "o_pl" ->Ya s k w ->Ya b k w).
{ intros k w X Y Z H;unfold b;apply Yat;[congruence|apply Yat;[congruence|apply Yat;congruence]]. }
assert(Lo:Ya b(strlit "o_pl")lo)by(unfold b;apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]]).
assert(Hi:Ya b(strlit "o_vh")hi)by(unfold b;apply Yat;[discriminate|apply YaT]).
destruct(Yc08 start b t2 scratch lo hi rq n base limit si pl ret M Site2 Sc Hp(Old(strlit "si")_ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Si) (Old(strlit "np")_ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Np)Lo Hi ltac:(apply YaT) (Old(strlit "nlen")_ ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)Len)Gap Order Fit Room E2)as(Cells&Range);split;[eapply Yc06;[exact(eq_trans Mem0(eq_trans Mem1 Mem2))|exact Cells]|exact Range].
Qed.
Theorem Yc0A {F}(start s t:state 64 F)p wit si ret:reached QG.entry_call start Ybyw s ->code s=Yi ->Ya s(strlit "p")p ->Ya s(strlit "si")si ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->evaluate(Ybyw,s)=(Some(panSem.Return ret),t) ->exists u last,reached QG.entry_call start Y6b u/\ evaluate(Y6b,u)=(Some(panSem.Return ret),last) /\memory t=memory last/\globals u=globals s/\ Ya u(strlit "si")si/\Ya u(strlit "np")(p+n2w 16)%w/\Ya u(strlit "nlen")(wit-n2w 16)%w.
Proof.
intros Site C P Si O W E;destruct(Yc07 _ _ _ _ _ _ _ _ _ Site E)as(v&last&A&R&Run&M1).
cbn[eval extra.OPT_MMAP]in A;rewrite P,O in A;change(Some(ValWord(p+(n2w 16+n2w 0))%w)=Some v)in A;rewrite(proj1 WORD_ADD_0)in A;injection A as<-.
destruct(Yc07 _ _ _ _ _ _ _ _ _ R Run)as(n&last2&B&R2&Run2&M2).
lazymatch type of B with eval ?st _=_=>set(en:=st)in*end.
assert(Oe:Ya en(strlit "o_npr")(n2w 16))by(apply Yat;[discriminate|exact O]).
assert(We:Ya en(strlit "o_wit")wit)by(apply Yat;[discriminate|exact W]).
cbn[eval extra.OPT_MMAP]in B;rewrite We,Oe in B;change(Some(ValWord(wit-n2w 16)%w)=Some n)in B;injection B as<-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(bound:=st)in*end.
destruct(YaE Ybyx Y6b bound last2 ret eq_refl Run2)as(u&Gate&Tail).
pose proof(YdA _(Yb2 3)Ybyx eq_refl bound u None C Gate)as D.
assert(K:forall key w,Ya bound key w ->Ya u key w)by(intros key w;unfold Ya;rewrite(QaO.Ybf key Ybyx eq_refl _ _ _ Gate Logic.I);auto).
exists u,last2;split;[eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ Gate)]|];split;[exact Tail|];split;[exact(eq_trans M1 M2)|];split;[exact(f_equal snd D)|].
repeat split;apply K;unfold bound,en;repeat first[apply YaT|apply Yat;[discriminate|]|assumption].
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
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qax Qa6 Qad Qam Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaM QhC QtE QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGy QaGz QaGg QMc.
Theorem Yc0B {F}(start s t:state 64 F)scratch p wit si(limit:word 64)ret:mapped start ->reached QG.entry_call start Ybyy s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s si ->Ya s(strlit "p")p ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit ->evaluate(Ybyy,s)=(Some(panSem.Return ret),t) ->Yc05 t ret si(Yac si(n2w 96)) (p+n2w 60)%w/\w2n(p+n2w 92)%w+27<=w2n limit.
Proof.
intros M R Sc H P O W Low Fit Bound E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Alloc&_&Cont&Body& ->).
injection Args as<-;unfold lookup_code in Look;rewrite C,Yex in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z(n2w 96)val C eq_refl Alloc)as(h&Ptr&Room&Limit& -> &Mem&G)end.
change(Yn s h)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-;specialize(Room Fit).
change(w2n si+96<=w2n(Yac si(n2w 96)))in Room.
destruct(YcY _ _ _ _ _ _ Body)as(a&Put&Tail);destruct(Ybl _ _ _ _ Put)as(La&Ga).
assert(Ra:reached QG.entry_call start Ybyw a)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(Keep:forall key w,key<>strlit "si" ->Ya s key w ->Ya a key w)by(intros key w Ne V;unfold Ya;rewrite La;apply Yat;[congruence|exact V]).
assert(Si:Ya a(strlit "si")si)by(unfold Ya;rewrite La;apply YaT).
destruct(Yc0A start a last p wit si ret Ra(proj1(path_mapped _ _ _ _ M Ra)) (Keep(strlit "p")_ ltac:(discriminate)P)Si(Keep(strlit "o_npr")_ ltac:(discriminate)O) (Keep(strlit "o_wit")_ ltac:(discriminate)W)Tail)as(b&done_&Rb&Run&MemLast&Gb&Sb&Np&Len).
assert(Globals:globals b=globals s|+ (strlit "heap_ptr",ValWord(Yac si(n2w 96))))by(rewrite Gb,Ga;exact G).
destruct(Yc09 start b done_ scratch(wit-n2w 16)%w(p+n2w 16)%w limit si(Yac si(n2w 96))ret M Rb ltac:(rewrite Globals,FLOOKUP_UPDATE;exact Sc)ltac:(unfold Yn;rewrite Globals,FLOOKUP_UPDATE;reflexivity)Sb Np Len Low Room Limit Bound Run)as(Cells&Range).
rewrite<-WORD_ADD_ASSOC,word_add_n2w in Cells;rewrite<-WORD_ADD_ASSOC,word_add_n2w,<-WORD_ADD_ASSOC,word_add_n2w in Range.
split;[apply(Yc06 done_ _ _ _ _ _ MemLast);exact Cells|exact Range].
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
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX QaO QZ Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaD QhC QtE QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QU.
Import asm.
Import Qw4 QaD Qc8.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qbf Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaH0 QaGy.
Theorem Yc0C {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:mapped start ->reached QG.entry_call start Ybyz s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s si ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->w2n p+w2n n<=w2n limit ->evaluate(Ybyz,s)=(Some(panSem.Return ret),t) ->Yc05 t ret si(Yac si(n2w 96)) (p+n2w 60)%w/\w2n(p+n2w 92)%w+27<=w2n limit.
Proof.
intros M R Sc Hp P Len Low Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(YaE Ybz0 Ybz1 s t ret eq_refl E)as(a&Check&Run).
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord n])by(cbn[extra.OPT_MMAP eval loc];rewrite Sc,Len;reflexivity).
destruct(Ybyk s a _ scratch(n2w 16)n 2 p limit C Args ltac:(lia)Check Room)as(wit&F0&F1&Bound).
pose proof(YdA _(Yb2 5)Ybz0 eq_refl s a _ C Check)as Data.
assert(G:globals a=globals s)by exact(f_equal snd Data).
assert(Sca:FLOOKUP(globals a)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sc).
assert(Pa:Ya a(strlit "p")p)by(unfold Ya;rewrite(QaO.Ybf(strlit "p")Ybz0 eq_refl _ _ _ Check Logic.I);exact P).
assert(Ra:reached QG.entry_call start Ybz1 a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Check)]).
destruct(Yc07 _ _ _ _ _ _ _ _ _ Ra Run)as(v&last&Read&R1&Run1&M1).
destruct(Yhi _ _ _ Read)as(w& ->);pose proof(Ym0 a(Var Global(strlit "ssz_offs"))scratch w Sca Read)as First;rewrite F0 in First;injection First as<-.
destruct(Yc07 _ _ _ _ _ _ _ _ _ R1 Run1)as(val&last2&Read2&R2&Run2&M2).
lazymatch type of Read2 with eval ?st _=_=>set(b:=st)in*end.
destruct(Yhi _ _ _ Read2)as(w& ->).
assert(Addr:eval b(YbyM 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval b(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn[eval extra.OPT_MMAP];rewrite(Sca:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ym0 b _ _ _ Addr Read2)as Second;change(memory a(scratch+n2w 8)%w=panSem.Word w)in Second;rewrite F1 in Second;injection Second as<-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Pe:Ya en(strlit "p")p)by(unfold en,b;apply Yat;[discriminate|apply Yat;[discriminate|exact Pa]]).
assert(O:Ya en(strlit "o_npr")(n2w 16))by(unfold en,b;apply Yat;[discriminate|apply YaT]).
destruct(Yc0B start en last2 scratch p wit si limit ret M R2 Sca ltac:(change(Yn a si);unfold Yn;rewrite G;exact Hp)Pe O ltac:(apply YaT)Low Fit Bound Run2)as(Cells&Range);split;[exact(Yc06 last2 t _ _ _ _(eq_trans M1 M2)Cells)|exact Range].
Qed.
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
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qad Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaM QaD QhC QtE QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP Qaa QU QbB.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Qaa Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW Q3S QaH1 QaGy.
Theorem Yc0D {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_stateless_input)s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s si ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->w2n p+w2n n<=w2n limit ->evaluate((Yh guestFn_decode_stateless_input),s)=(Some(panSem.Return ret),t) ->Yc05 t ret si(Yac si(n2w 96)) (p+n2w 62)%w/\w2n(p+n2w 94)%w+27<=w2n limit.
Proof.
intros M R0 Sc Hp P Len Low Fit Room E0;pose proof(proj1(path_mapped _ _ _ _ M R0))as C.
destruct(YaE(Ybz3 0) (YJN 1)s t ret eq_refl E0)as(s1&H0&E1).
assert(R1:reached QG.entry_call start(YJN 1)s1)by(eapply reached_child;[exact R0|exact(seq_right_run _ _ _ _ H0)]).
destruct(YaE(Ybz3 1) (YJN 2)s1 t ret eq_refl E1)as(s2&H1&E2).
assert(R2:reached QG.entry_call start(YJN 2)s2)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ H1)]).
destruct(YaE(Ybz3 2) (YJN 3)s2 t ret eq_refl E2)as(s3&H2&E3).
assert(R3:reached QG.entry_call start(YJN 3)s3)by(eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ H2)]).
destruct(YaE(Ybz3 3) (YJN 4)s3 t ret eq_refl E3)as(s4&H3&E4).
assert(R4:reached QG.entry_call start(YJN 4)s4)by(eapply reached_child;[exact R3|exact(seq_right_run _ _ _ _ H3)]).
destruct(YaE(Ybz3 4) (YJN 5)s4 t ret eq_refl E4)as(s5&H4&E5).
assert(R5:reached QG.entry_call start(YJN 5)s5)by(eapply reached_child;[exact R4|exact(seq_right_run _ _ _ _ H4)]).
destruct(YaE(Ybz3 5) (YJN 6)s5 t ret eq_refl E5)as(s6&H5&E6).
assert(R6:reached QG.entry_call start(YJN 6)s6)by(eapply reached_child;[exact R5|exact(seq_right_run _ _ _ _ H5)]).
destruct(YaE(Ybz3 6) (YJN 7)s6 t ret eq_refl E6)as(s7&H6&E7).
assert(R7:reached QG.entry_call start(YJN 7)s7)by(eapply reached_child;[exact R6|exact(seq_right_run _ _ _ _ H6)]).
destruct(YYy _ _ _ _ C H0)as(G& ->);destruct(YYy _ _ _ _ C H1)as(_& ->).
assert(Big:2<=w2n n).
{ change(eval s(Cmp Lower(loc "len")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))in G;cbn[eval loc]in G;rewrite Len in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 2:word 64))with 2 in G;destruct(N.ltb_spec(w2n n)2);[discriminate G|lia]. }
destruct(YcZ _ _ _ _ H2)as(v&V& ->);pose proof(Ybh s(strlit "p")p(n2w 2)P)as Val;change(eval s(increment(strlit "p")(n2w 2))=Some v)in V;rewrite Val in V;injection V as<-.
set(a:=set_var(strlit "p")(ValWord(p+n2w 2)%w)s)in*.
assert(La:Ya a(strlit "len")n)by(apply Yat;[discriminate|exact Len]).
destruct(YcZ _ _ _ _ H3)as(v&V& ->);cbn[eval extra.OPT_MMAP]in V;rewrite La in V;change(Some(ValWord(n-n2w 2)%w)=Some v)in V;injection V as<-.
set(b:=set_var(strlit "len")(ValWord(n-n2w 2)%w)a)in*.
destruct(YYy b _ _ _ C H4)as(_& ->).
destruct(Ybl _ _ _ _ H5)as(L6&G6);destruct(Ybl _ _ _ _ H6)as(L7&G7).
assert(Lb:Ya s7(strlit "len")(n-n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply YaT).
assert(Pb:Ya s7(strlit "p")(p+n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply Yat;[discriminate|apply YaT]).
assert(Bound:w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit)by(rewrite Yo by(pose proof(w2n_lt limit);lia);rewrite word_sub_w2n by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64))with 2;lia).
destruct(Yc0C start s7 t scratch(p+n2w 2)%w(n-n2w 2)%w si limit ret M R7 ltac:(rewrite G7,G6;exact Sc)ltac:(unfold Yn;rewrite G7,G6;exact Hp)Pb Lb Low Fit Bound E7)as(Cells&Range).
rewrite<-WORD_ADD_ASSOC,word_add_n2w in Cells,Range;auto.
Qed.
End QaH2.
Module QaH3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S.
Definition Y1p:=match Yh guestFn_decode_host_input with Seq _ q=>q|_=>panLang.Skip end.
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
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK Qdc QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaGi QfZ Qa01 QaH2 QaGy QaH3 QMc.
Lemma returning_tail_memory {F}(s t:state 64 F)f args ret:evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\memory t=memory u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption||reflexivity.
Qed.
Theorem Yc0E input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start Y1p s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Y1p,s)=(Some(panSem.Return ret),t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Yc05 t ret si(Yac si(n2w 96)) (base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros M R Hp Sc Low Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&sh&val&z&last&Args&Look&Visit&Call&_&Cont&Body& ->).
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ybz5 input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&Hnew&Space&Limit&Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Cb:code b=Yi)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_memory _ _ _ _ _ Body)as(args&pc2&ls2&sh2&end_&Args2&Look2&Run&Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>destruct(Yc0D start entry end_ scratch base(n2w(LENGTH input)) (Yac base(n2w(LENGTH input)+n2w 8)%w) (Yac base(n2w(LENGTH input)+n2w 8)%w)ret M EndR(eq_trans Snew Sc)Hnew eq_refl eq_refl ltac:(lia)Limit ltac:(unfold YAE in Space;lia)Run)as(Cells&Range)end.
split;[exact(Yc06 end_ last _ _ _ _ Mem Cells)|exact Range].
Qed.
End QaH4.
Module QaH5.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QQ QhC Qbq.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import ffi.
Import HostMemory.
Import SourceSemantics.
Import list.
Definition Yc0F host(st:ffi_state HostMemory):=ffi_state_oracle st=sourceOracle/\ffi_state_ffi_state st=host.
Lemma Yc0G host st config bytes next response:Yc0F host st ->call_FFI st(SharedMem MappedRead)config bytes=FFI_return next response ->Yc0F host next.
Proof.
intros(Oracle&Data)Read;unfold call_FFI in Read;rewrite Oracle,Data in Read;cbn[sourceOracle sharedOracle]in Read.
change(negb(bool_decide(SharedMem MappedRead=ExtCall(strlit[]))))with true in Read;cbn iota in Read.
destruct(readHost _ _)in Read;[|discriminate Read];destruct(_=?_)in Read;[injection Read as<- <-;split;reflexivity|discriminate Read].
Qed.
Lemma Yc0H host vk key addr nb(s t:state 64 HostMemory)r:Yc0F host(panSem.ffi s) ->sh_mem_load vk key addr nb s=(r,t) ->Yc0F host(panSem.ffi t).
Proof.
intros H E;unfold sh_mem_load in E;destruct(nb=?0)in E;destruct(classical_dec _)in E;try solve[injection E as<- <-;exact H].
all:destruct(call_FFI _ _ _ _)eqn:Read in E;injection E as<- <-;first[exact H|eapply Yc0G;[exact H|exact Read]].
Qed.
Definition Yc0I(initial:HostMemory)p:=forall(s t:state 64 HostMemory)r,mapped s ->Yc0F initial(panSem.ffi s) ->evaluate(p,s)=(r,t) ->successful r ->Yc0F initial(panSem.ffi t).
Definition Yc0J(initial:HostMemory)f:=forall(vs:list(panSem.v 64))p ls sh,lookup_code Yi f vs=Some(p,(ls,sh)) ->forall(s t:state 64 HostMemory)v,mapped s ->Yc0F initial(panSem.ffi s) ->evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) ->Yc0F initial(panSem.ffi t).
Definition read_env initial allow:=forall f,allow f=true ->Yc0J initial f.
Import finite_map.
Import string.
Definition Yc0K(p:prog 64) :=match p with|ShMemLoad _ _ _ _|Assign _ _ _|panLang.Skip|panLang.Primitive _ _ _|panLang.Store _ _|panLang.Store32 _ _|panLang.StoreByte _ _|panLang.Return _|Raise _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Fixpoint Yc0L(allow:mlstring->bool) (p:prog 64) :=match p with|Seq a b|If _ a b=>Yc0L allow a&&Yc0L allow b|Dec _ _ _ b|While _ b=>Yc0L allow b|DecCall _ _ f _ b=>allow f&&Yc0L allow b|panLang.Call(Some(None,None))f _|panLang.Call None f _=>allow f|panLang.Call(Some(Some(k,key),None))f _=>allow f|_=>Yc0K p end.
Lemma Yc0M initial p:Yc0K p=true ->Yc0I initial p.
Proof.
destruct p;cbn[Yc0K];try discriminate;intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;try solve[repeat match type of E with context[match eval _ _ with _=>_ end]=>destruct(eval _ _)as[[[addr]| | ]|]eqn:V in E;try solve[injection E as<- <-;exact A]end;destruct(lookup_kvar _ _ _)as[[[w]| | ]|]in E;try solve[injection E as<- <-;exact A];eapply Yc0H;[exact A|exact E]];repeat first[solve[injection E as<- <-;exact A]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
all:injection E as<- <-;destruct v;exact A.
Qed.
Lemma Yc0N initial g b:Yc0I initial b ->Yc0I initial(While g b).
Proof.
intros P s;remember(clock s)as fuel eqn:K;revert s K;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as<- <-;exact A].
destruct(bool_decide _);[injection E as<- <-;exact A|].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;exact A|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[dec_clock clock set_clock]in Le.
destruct o as[exit|];[destruct exit|];try solve[injection E as<- <-;eapply(P(dec_clock s)_ _ M A B);exact Ok||exact I];try solve[injection E as<- <-;contradiction].
all:exact(IH(clock u)ltac:(lia)u eq_refl t r(YI _ _ _ _ B M) (P(dec_clock s)_ _ M A B I)E Ok).
Qed.
Lemma Yc0O initial allow:read_env initial allow ->forall p,Yc0L allow p=true ->Yc0I initial p.
Proof.
intros Env p;induction p;cbn[Yc0L];try apply Yc0M;try apply IHp;try(intros Check;apply Yc0N,IHp,Check).
all:intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as<- <-;exact A];destruct(bool_decide _);[|injection E as<- <-;exact A].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;match type of B with evaluate(_,?u0)=_=>exact(IHp Check u0 _ _ M A B Ok)end.
- apply Bool.andb_true_iff in Check as[CL CR];destruct(evaluate(p1,st))as[[r1|]u]eqn:B;[injection E as<- <-;exact(IHp1 CL _ _ _ M A B Ok)|].
exact(IHp2 CR _ _ _(YI _ _ _ _ B M) (IHp1 CL _ _ _ M A B I)E Ok).
- apply Bool.andb_true_iff in Check as[CL CR];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;exact A].
destruct(negb _);[exact(IHp1 CL _ _ _ M A E Ok)|exact(IHp2 CR _ _ _ M A E Ok)].
- destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;exact A];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact A].
destruct(clock st=?0);[injection E as<- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as[[[[kind key]|] [handler|]]|];try destruct handler as[tag[slot handler]];cbn[Yc0K]in Check;try discriminate Check.
all:destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
all:pose proof(Env _ Check _ _ _ _ L(dec_clock st)u _ M A B)as Post;destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as<- <-;first[exact Post|destruct kind;exact Post].
- apply Bool.andb_true_iff in Check as[C1 C2];destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;exact A].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact A].
destruct(clock st=?0);[injection E as<- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact(IHp C2 tail_state _ _(YI _ _ _ _ B M) (Env _ C1 _ _ _ _ L(dec_clock st)_ _ M A B)Tail Ok)end.
Qed.
Import finite_map.
Import string.
Definition Yc0P(allow:mlstring->bool)f:=match FLOOKUP Yi f with|Some(_,(p,_))=>if Yc0L allow p then fun name=>if decide(name=f)then true else allow name else allow|None=>allow end.
Lemma Yc0Q initial allow f:read_env initial allow ->read_env initial(Yc0P allow f).
Proof.
intros Env;unfold Yc0P;destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:Decl;[|exact Env].
destruct(Yc0L allow body)eqn:Check;[|exact Env].
intros name;destruct(decide(name=f))as[->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact(Yc0O initial allow Env body Check st t _ M A Run I)end.
Qed.
Definition Yc0R:=map strlit["ssz_fail";"ssz_check_offsets";"host_input_byte";"host_input_le32";"precheck_host_ssz_header"].
Definition Yc0S:=fold_left Yc0P Yc0R(fun _=>false).
Lemma Yc0T host:read_env host Yc0S.
Proof. apply(Ypf Yc0P(read_env host) (Yc0Q host));intros f Bad;discriminate Bad. Qed.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH5 Qa39 Qag.
Definition Yc0U f:=existsb(fun k=>bool_decide(f=k))Yc0R.
Lemma Yc0V key:forallb(entry_ok key Yc0U)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc0W {F}(s t:state 64 F)key:code s=Yi ->evaluate(Yacm,s)=(None,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof. intros C E;exact(Yap key Yc0U(Yc0V key)(Yacm,s)C eq_refl _ _ E). Qed.
Theorem Yc0X host(s t:state 64 HostMemory):mapped s ->Yc0F host(panSem.ffi s) ->evaluate(Yacm,s)=(None,t) ->Yc0F host(panSem.ffi t).
Proof. intros M Matches E;exact(Yc0O host _(Yc0T host)Yacm eq_refl s t None M Matches E Logic.I). Qed.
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
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaD QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 Qa39.
Theorem Yc0Y input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Yc05 t ret si(Yac si(n2w 96)) (base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros M R Hp Sc Gap Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaE Yacm Y1p s t ret eq_refl E)as(a&Pre&Tail).
assert(Ra:reached QG.entry_call start Y1p a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc0X(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa&Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
exact(Yc0E input start a t base scratch ret M Ra ltac:(unfold Yn;rewrite(Yc0W s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(Yc0W s a _(proj1 Ms)Pre);exact Sc)Gap Fit Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
End QaH7.
Module QaH8.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QrZ QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaF2 Qkj Qlv QrZ.
Theorem Yc0Z input(start s t:state 64 HostMemory)base scratch:mapped start ->reached QG.entry_call start YgX s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YgX,s)=(None,t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Ya t(strlit "si")si/\memory t si=panSem.Word(Yac si(n2w 96)) /\ memory t(Yac si(n2w 96))=panSem.Word(base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros M Site Hp Sc Gap Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold YgX in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Ybqt L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>destruct(Yc0Y input start en u base scratch rv M At Hp Sc Gap Fit Al O H Dom Run)as((Eq&Obj&Raw) &Bound);subst rv end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
split;[apply YaT|exact(conj Obj(conj Raw Bound))].
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exfalso;eapply(Y9E Ya1a);[reflexivity|exact E].
Qed.
End QaH8.
Module QaH9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaD Qdd QaS Qfz QhC QtE QnV Qh8.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfC QaS QaP Qcm.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qbf Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGm.
Definition Yc0a {F}(s:state 64 F):=exists scratch,FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) /\YaK(w2n scratch+32)(globals s).
Definition Yc0b:=match Yh guestFn_ssz_init with Seq g _=>g|_=>panLang.Skip end.
Definition Yc0c:=match Yh guestFn_ssz_init with Seq _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Definition Yc0d f:=bool_decide(f=strlit "alloc" \/f=strlit "trap_with").
Lemma Yc0e:forallb(entry_ok(strlit "ssz_offs")Yc0d)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc0f {F}(s t:state 64 F)ret:mapped s ->Yc0a s ->evaluate(Yh guestFn_ssz_init,s)=(Some(panSem.Return ret),t) ->Yc0a t.
Proof.
intros M(old&S&hp&H&Gap&Fit)E.
change(evaluate(Seq Yc0b(Seq(Yl8(strlit "ssz_len_chunk")32)(Seq(Yl8(strlit "ssz_offs")64)Yc0c)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yc0b,s))as[r a]eqn:Guard in E.
pose proof(YdA _(Yb2 2)Yc0b eq_refl s a r(proj1 M)Guard)as Data.
destruct r as[r|]in E,Guard,Data.
{ injection E as _<-;exists old;rewrite(f_equal snd Data:globals a=globals s);split;[exact S|exists hp;auto]. }
pose proof(YI _ _ _ _ Guard M)as Ma;destruct(YaE(Yl8(strlit "ssz_len_chunk")32)_ a t ret eq_refl E)as(b&First&E1).
destruct(YaE(Yl8(strlit "ssz_offs")64)_ b t ret eq_refl E1)as(c&Second&Tail).
destruct(Ytl a b _ 32 hp(proj1 Ma)ltac:(rewrite(f_equal snd Data:globals a=globals s);exact H)Fit eq_refl First)as(Room1&Hi1&_&G1).
set(scratch:=Yac hp(n2w 32))in*;pose proof(YI _ _ _ _ First Ma)as Mb.
destruct(Ytl b c _ 64 scratch(proj1 Mb)ltac:(rewrite G1,!FLOOKUP_UPDATE;reflexivity)Hi1 eq_refl Second)as(Room2&Hi2&_&G2).
pose proof(YI _ _ _ _ Second Mb)as Mc.
assert(Floor:YaK(w2n scratch+32)(globals c))by(exists(Yac scratch(n2w 64));split;[rewrite G2,!FLOOKUP_UPDATE;reflexivity|lia]).
exists scratch;split.
- rewrite(Yap _ _ Yc0e(Yc0c,c) (proj1 Mc)eq_refl _ _ Tail);change(FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord scratch));rewrite G2,FLOOKUP_UPDATE;reflexivity.
- exact(Yql _(Ytj _)YM4(YbJD _)Yc0c eq_refl c t _ Mc Floor Tail Logic.I).
Qed.
End QaH9.
Module QaHA.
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
Lemma Yc0g {F} key ds(s t:state 64 F)prior: (forall w,prior=Some w ->FLOOKUP(globals s)key=Some(ValWord w)) ->evaluate_decls s ds=Some t ->forall w,declared_literal key prior ds=Some w ->FLOOKUP(globals t)key=Some(ValWord w).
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
Theorem Yc0h {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->FLOOKUP(globals t)(strlit "ssz_offs")=Some(ValWord(n2w 0)).
Proof. intro E;refine(Yc0g _ guestAst s t None _ E _ _);[intros w Bad;discriminate Bad|vm_compute;reflexivity]. Qed.
End QaHA.
Module QaHB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Qaz.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QaY Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qbo QlJ Qlq QG QbH Qke Qaq Qcg.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qcg Qaq QbH Qav Qad Qfa.
Import alignment.
Import QlJ Qak QoF QaH9 Qfm QdR.
Definition Yc0i:prog 64:=discard "ssz_init" [].
Definition Yc0j:=match YE8 with Seq _ tail=>tail|_=>panLang.Skip end.
Definition decode_mark:=invokes_name(strlit "decode_host_input").
Definition Yc0k f:=existsb(fun k=>bool_decide(f=k))(map strlit["mem_init";"sha256_init";"keccak_init";"alloc";"trap_with"]).
Definition Yc0l f:=bool_decide(f=strlit "ssz_init")||Yc0k f.
Definition Yc0m(f:funname):=negb(bool_decide(f=strlit "main")||bool_decide(f=strlit "ssz_init")).
Example workspace_path_checks:forallb(YaG decode_mark Yc0l)(functions guestAst)=true/\ forallb(entry_ok(strlit "ssz_offs")Yc0k)(functions guestAst)=true/\ forallb(entry_ok(strlit "ssz_offs")Yc0m)(functions guestAst)=true/\ keeps_key(strlit "ssz_offs")Yc0m Yc0j=true/\ forallb(YaG decode_mark Qc4.writer_family)(functions guestAst)=true/\ excludes_site YmN YmT Yc0j=true/\ check_marks[]Yc0j=true/\Yg2 Yc0j=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yc0n {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site decode_mark Yc0l a=true ->decode_mark p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C X Mark Visit;destruct(Ya4 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;[pose proof(YaS _ _(proj1 workspace_path_checks)_ _ _ _ C X Tail);congruence|eauto].
Qed.
Theorem Yc0o {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord(n2w 0)) ->decode_mark p=true ->reached QG.entry_call s p u ->Yc0a u.
Proof.
intros M Base Initial Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Yc0n Ygu _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem)C)as Ca.
destruct(Yc0n Yne _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha)Ca)as Cb.
destruct(Yc0n YnI _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)as Cc.
destruct(Yc0n Yc0i Yc0j c u p Cc eq_refl Mark T3)as(d&SSZ&T4).
destruct workspace_path_checks as(_&Pre&Post&PostSafe&Ex&NoInit&Marks&Pure).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_offs")=Some(ValWord(n2w 0))).
{ pose proof(Yap _ _ Pre(YnI,b)Cb eq_refl _ _ Sponge)as Z3.
pose proof(Yap _ _ Pre(Yne,a)Ca eq_refl _ _ Sha)as Z2.
pose proof(Yap _ _ Pre(Ygu,entry)C eq_refl _ _ Mem)as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(Ybwq entry a b c M Base Mem Sha Sponge)as(hp&Hp&Lo&Hi).
assert(Old:Yc0a c)by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(32<=w2n hp<=w2n Yy);change(2701132496<=w2n hp)in Lo;lia]]).
destruct(YbM _ _ _ _ _ SSZ Logic.I)as(vs2&pc&ls2&sh2&rv&z&Args2&Look&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_init")=Some([],(Yh guestFn_ssz_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cc Fn Look)as ->.
assert(Mc:mapped c)by(exact(YI _ _ _ _ Sponge(YI _ _ _ _ Sha(YI _ _ _ _ Mem M)))).
destruct(Yc0f(set_locals ls2(dec_clock c))z rv Mc Old Run)as(scratch&Sc&Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc)as Cz.
set(d:=set_locals(locals c)z)in T4.
exists scratch;split;[rewrite(proj2(Yaj _ _ Post Yc0j d p u Cz PostSafe T4));exact Sc|].
refine(YnV Yc0j d(w2n scratch+32)Cz _ decode_mark Ex Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(YaS _ _(proj1 permanent_sponge_checks)Yc0j d q y Cz NoInit Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
End QaHB.
Module QaHC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qav QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QhK QaN QaX Qa3 Qax Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QfZ QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 Qkj Qlv QaHB QaF4 QaF3 Qfm Qbo.
Definition Yc0p:=forallb(YaG decode_mark YmT)(functions guestAst)=true.
Lemma Yc0q:Yc0p.
Proof. vm_compute;reflexivity. Qed.
Lemma decoder_excluded {F} p(s u:state 64 F):code s=Yi ->excludes_site decode_mark YmT p=true ->reached p s YgX u ->False.
Proof. intros C X R;pose proof(YaS _ _ Yc0q _ _ _ _ C X R)as Bad;discriminate Bad. Qed.
Definition Yc0r(p:prog 64):=forall F(s u:state 64 F),mapped s ->reached p s YgX u ->panSem.ffi u=panSem.ffi s.
Lemma Yc0s p q:excludes_site decode_mark YmT p=true ->host_check Ybr5 p=true ->Yc0r q ->Yc0r(Seq p q).
Proof.
intros X Safe Tail F s u M R;destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(b&t&Edge&More)];[discriminate Bad|].
inversion Edge;subst;[exfalso;eapply decoder_excluded;[exact(proj1 M)|exact X|exact More]|].
match goal with Run:evaluate(p,s)=(None,?a) |- _=>exact(eq_trans(Tail F a u(YI _ _ _ _ Run M)More)(Ybr2 _ _(Ybr6(panSem.ffi s))p Safe s a None M eq_refl Run Logic.I))end.
Qed.
Lemma Yc0t k sh e q:Yc0r q ->Yc0r(Dec k sh e q).
Proof.
intros Tail F s u M R;destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(b&t&Edge&More)];[discriminate Bad|].
inversion Edge;subst;lazymatch type of More with reached _ ?st _ _=>exact(Tail F st u M More)end.
Qed.
Lemma Yc0u k sh args q:Yc0r q ->Yc0r(DecCall k sh(strlit "alloc")args q).
Proof.
intros Tail F s u M R;destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(b&t&Edge&More)];[discriminate Bad|].
inversion Edge;subst.
- match goal with En:QJ.entry_call s _ _ _ _ _|- _=>exfalso;lazymatch type of More with reached ?body ?en _ _=>exact(decoder_excluded body en u(proj1 M) (YeL _ _ Yc0q _ _ _ _ _ _(proj1 M)En eq_refl)More)end end.
- lazymatch goal with En:QJ.entry_call s _ _ ?pc _ _|- _=>destruct En as(vs&Args&Look&_);rewrite(proj1 M)in Look;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Yex Look)as Eq;subst pc end.
lazymatch goal with Run:evaluate(Yh guestFn_alloc,?st)=(Some(panSem.Return ?v),?z) |- _=>lazymatch type of More with reached _ ?bound _ _=>exact(eq_trans(Tail F bound u(YI _ _ _ _ Run M)More)(YaMx st z v(proj1 M)Run))end end.
Qed.
Lemma Yc0v:Yc0r YgX.
Proof.
intros F s u M R;destruct(Ya4 _ _ _ _ R)as[(_& <-)|(p&t&Edge&More)];[reflexivity|].
inversion Edge;subst.
- match goal with En:QJ.entry_call s _ _ _ _ _|- _=>exfalso;lazymatch type of More with reached ?body ?en _ _=>exact(decoder_excluded body en u(proj1 M) (YeL _ _ Yc0q _ _ _ _ _ _(proj1 M)En eq_refl)More)end end.
- exfalso;eapply decoder_excluded;[|exact(eq_refl:excludes_site decode_mark YmT Ya1a=true)|exact More].
exact(YJ _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root YgX s)Edge)).
Qed.
Lemma Yc0w:Yc0r(Seq YgX Yom).
Proof.
intros F s u M R;destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(p&t&Edge&More)];[discriminate Bad|];inversion Edge;subst.
- exact(Yc0v F _ u M More).
- exfalso;eapply decoder_excluded;[|exact(eq_refl:excludes_site decode_mark YmT Yom=true)|exact More].
exact(YJ _ _(proj1 M)_ _(reached_child _ _ _ _ _ _(reached_root(Seq YgX Yom)s)Edge)).
Qed.
Theorem Yc0x:Yc0r(Yh guestFn_main).
Proof. repeat first[exact Yc0w|apply Yc0s;[reflexivity|vm_compute;reflexivity|]|apply Yc0u|apply Yc0t]. Qed.
End QaHC.
Module QaHD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qbo Qlq QG QcS Qke QaJ Qci QgF QfT.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qci.
Import Parameters.
Import QaJ Qav QPU.
Import alignment.
Import QaHB.
Example decoder_init_exclusion:forallb(YaG decode_mark YjP)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example decoder_writer_exclusion:forallb(YaG decode_mark Qke.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc0y {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->decode_mark p=true ->reached QG.entry_call s p u ->YgD u.
Proof.
intros M Base Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Ygu YoI)x p u)in Tail end.
destruct(Ya4 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaS decode_mark YjP decoder_init_exclusion Ygu(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(Ygu,?st)=(None,?a) |- _=>pose proof(YyQ st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgD a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YVO YoI a 0)by(apply(Yb2H YoI a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbL3 YoI a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybcy YoI a 0 C B Rel decode_mark decoder_writer_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End QaHD.
Module Qgh.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QKd.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 Qkj QaH8 QaHC QaH9 Qbo QKd.
Definition outside_array_callers f:=negb(existsb(fun k=>bool_decide(f=k))(map strlit["main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"process_transaction"])).
Example array_excluded_callers:forallb(YaG transaction_array_mark outside_array_callers)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition crosses_decoder(q:prog 64):=forall F root(start s u:state 64 F)p,mapped start ->reached root start q s ->reached q s p u ->transaction_array_mark p=true ->exists d c,reached root start YgX d/\evaluate(YgX,d)=(None,c) /\reached Yom c p u.
Lemma crosses_sequence a b:excludes_site transaction_array_mark outside_array_callers a=true ->crosses_decoder b ->crosses_decoder(Seq a b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaS _ _ array_excluded_callers _ _ _ _(proj1(path_mapped _ _ _ _ M At))X Tail);congruence.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_declaration k sh e b:crosses_decoder b ->crosses_decoder(Dec k sh e b).
Proof.
intros T F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_allocation k sh args b:transaction_array_mark(DecCall k sh(strlit "alloc")args b)=false ->crosses_decoder b ->crosses_decoder(DecCall k sh(strlit "alloc")args b).
Proof.
intros X T F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst.
- pose proof(proj1(path_mapped _ _ _ _ M At))as C.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as No end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaS _ _ array_excluded_callers q en p u C No Tail);congruence end.
- exact(T F root start _ u p M(reached_child _ _ _ _ _ _ At Edge)Tail Mark).
Qed.
Lemma crosses_input:crosses_decoder(Seq YgX Yom).
Proof.
intros F root start s u p M At Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- pose proof(YaS _ _ array_excluded_callers YgX _ p u(proj1(path_mapped _ _ _ _ M At))eq_refl Tail);congruence.
- eexists _,_;split;[eapply reached_child;[exact At|apply seq_left_run]|];split;eassumption.
Qed.
Theorem main_crosses_decoder:crosses_decoder(Yh guestFn_main).
Proof. repeat first[exact crosses_input|apply crosses_sequence;[reflexivity|]|apply crosses_allocation;[reflexivity|]|apply crosses_declaration]. Qed.
End Qgh.
Module QaHE.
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
Import QN QT QU QaN Qbc QJ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGe Qaj QaGc QaN Qgv Qa1.
Lemma Yc0z {F} k sh e q root(start s t:state 64 F)ret:reached root start(Dec k sh e q)s ->evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->exists v u,eval s e=Some v/\reached root start q(set_var k v s) /\evaluate(q,set_var k v s)=(Some(panSem.Return ret),u) /\Yx t=Yx u.
Proof.
intros R Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Ev&Body& ->).
destruct(YC4 _ _ _ _ _ _ _ _ _ R Run)as(v2&u2&Ev2&Sh&At&Body2).
rewrite Ev in Ev2;injection Ev2 as<-;exists v,u;auto.
Qed.
Lemma Yc10 {F}(start s t:state 64 F)si np len ret:reached QG.entry_call start Y6b s ->Ya s(strlit "si")si ->Ya s(strlit "np")np ->Ya s(strlit "nlen")len ->evaluate(Y6b,s)=(Some(panSem.Return ret),t) ->exists u last lo vh rq,reached QG.entry_call start Ybyo u/\evaluate(Ybyo,u)=(Some(panSem.Return ret),last) /\ Yx t=Yx last/\globals u=globals s/\Ya u(strlit "si")si/\Ya u(strlit "np")np/\Ya u(strlit "nlen")len/\ Ya u(strlit "o_pl")lo/\Ya u(strlit "o_vh")vh/\Ya u(strlit "o_rq")rq.
Proof.
intros Site Si Np Len E;destruct(Yc0z _ _ _ _ _ _ _ _ _ Site E)as(v0&t0&V0&R0&E0&D0);destruct(Yx1 _ _ _ _ V0)as(lo& ->).
destruct(Yc0z _ _ _ _ _ _ _ _ _ R0 E0)as(v1&t1&V1&R1&E1&D1);destruct(Yx1 _ _ _ _ V1)as(vh& ->).
destruct(Yc0z _ _ _ _ _ _ _ _ _ R1 E1)as(v2&t2&V2&R2&E2&D2);destruct(Yx1 _ _ _ _ V2)as(rq& ->).
lazymatch type of E2 with evaluate(_,?u)=_=>exists u,t2,lo,vh,rq end.
split;[exact R2|];split;[exact E2|];split;[exact(eq_trans D0(eq_trans D1 D2))|];split;[reflexivity|].
repeat split;repeat first[apply YaT|apply Yat;[discriminate|]|assumption].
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
Import QN QT QU Qaa QaN Qdc Qbc QJ QQ QbB QaX Q3S QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qac QaD QaM Qae QaGh Qaa QbB Q3S.
Definition Yc11:=Yh guestFn_decode_stateless_input.
Theorem Yc12 {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:mapped start ->reached QG.entry_call start Yc11 s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s si ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n p+w2n n<=w2n limit ->evaluate(Yc11,s)=(Some(panSem.Return ret),t) ->exists u,reached QG.entry_call start Ybyz u/\evaluate(Ybyz,u)=(Some(panSem.Return ret),t) /\globals u=globals s/\ Ya u(strlit "p")(p+n2w 2)%w/\Ya u(strlit "len")(n-n2w 2)%w/\w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit.
Proof.
intros M R0 Sc Hp P Len Room E0;pose proof(proj1(path_mapped _ _ _ _ M R0))as C.
destruct(YaE(Ybz3 0) (YJN 1)s t ret eq_refl E0)as(s1&H0&E1).
assert(R1:reached QG.entry_call start(YJN 1)s1)by(eapply reached_child;[exact R0|exact(seq_right_run _ _ _ _ H0)]).
destruct(YaE(Ybz3 1) (YJN 2)s1 t ret eq_refl E1)as(s2&H1&E2).
assert(R2:reached QG.entry_call start(YJN 2)s2)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ H1)]).
destruct(YaE(Ybz3 2) (YJN 3)s2 t ret eq_refl E2)as(s3&H2&E3).
assert(R3:reached QG.entry_call start(YJN 3)s3)by(eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ H2)]).
destruct(YaE(Ybz3 3) (YJN 4)s3 t ret eq_refl E3)as(s4&H3&E4).
assert(R4:reached QG.entry_call start(YJN 4)s4)by(eapply reached_child;[exact R3|exact(seq_right_run _ _ _ _ H3)]).
destruct(YaE(Ybz3 4) (YJN 5)s4 t ret eq_refl E4)as(s5&H4&E5).
assert(R5:reached QG.entry_call start(YJN 5)s5)by(eapply reached_child;[exact R4|exact(seq_right_run _ _ _ _ H4)]).
destruct(YaE(Ybz3 5) (YJN 6)s5 t ret eq_refl E5)as(s6&H5&E6).
assert(R6:reached QG.entry_call start(YJN 6)s6)by(eapply reached_child;[exact R5|exact(seq_right_run _ _ _ _ H5)]).
destruct(YaE(Ybz3 6) (YJN 7)s6 t ret eq_refl E6)as(s7&H6&E7).
assert(R7:reached QG.entry_call start(YJN 7)s7)by(eapply reached_child;[exact R6|exact(seq_right_run _ _ _ _ H6)]).
destruct(YYy _ _ _ _ C H0)as(G& ->);destruct(YYy _ _ _ _ C H1)as(_& ->).
assert(Big:2<=w2n n).
{ change(eval s(Cmp Lower(loc "len")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))in G;cbn[eval loc]in G;rewrite Len in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 2:word 64))with 2 in G;destruct(N.ltb_spec(w2n n)2);[discriminate G|lia]. }
destruct(YcZ _ _ _ _ H2)as(v&V& ->);pose proof(Ybh s(strlit "p")p(n2w 2)P)as Val;change(eval s(increment(strlit "p")(n2w 2))=Some v)in V;rewrite Val in V;injection V as<-.
set(a:=set_var(strlit "p")(ValWord(p+n2w 2)%w)s)in*.
assert(La:Ya a(strlit "len")n)by(apply Yat;[discriminate|exact Len]).
destruct(YcZ _ _ _ _ H3)as(v&V& ->);cbn[eval extra.OPT_MMAP]in V;rewrite La in V;change(Some(ValWord(n-n2w 2)%w)=Some v)in V;injection V as<-.
set(b:=set_var(strlit "len")(ValWord(n-n2w 2)%w)a)in*.
destruct(YYy b _ _ _ C H4)as(_& ->).
destruct(Ybl _ _ _ _ H5)as(L6&G6);destruct(Ybl _ _ _ _ H6)as(L7&G7).
assert(Lb:Ya s7(strlit "len")(n-n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply YaT).
assert(Pb:Ya s7(strlit "p")(p+n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply Yat;[discriminate|apply YaT]).
assert(Bound:w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit)by(rewrite Yo by(pose proof(w2n_lt limit);lia);rewrite word_sub_w2n by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64))with 2;lia).
exists s7;split;[exact R7|];split;[exact E7|];split;[rewrite G7,G6;reflexivity|];auto.
Qed.
End QaHF.
Module QaHG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaGi QfZ Qa01 QaH2 QaGy QaH3 QMc QaH4 QaHF Qg4.
Definition Yc13 input(start final:state 64 HostMemory)base scratch:=let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in exists entry last ret,reached QG.entry_call start Yc11 entry/\ evaluate(Yc11,entry)=(Some(panSem.Return ret),last) /\memory final=memory last/\ Ya entry(strlit "p")base/\Ya entry(strlit "len")(n2w(LENGTH input)) /\ FLOOKUP(globals entry)(strlit "ssz_offs")=Some(ValWord scratch) /\Yn entry si/\ YaC1 entry base input 0(YAE input) /\ w2n scratch+32<=w2n base/\w2n base+YAE input+8<=w2n si/\w2n si<=w2n Yy/\YAE input<=134217712.
Theorem Yc14 input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start Y1p s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->be s=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Y1p,s)=(Some(panSem.Return ret),t) ->Yc13 input start t base scratch.
Proof.
intros M R Hp Sc Low Fit BE Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&sh&val&z&last&Args&Look&Visit&Call&_&Cont&Body& ->).
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(proj2(YaN0 input base en z val C Hp Al BE Oracle Host Dom Call))as Bytes;destruct(Ybz5 input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&Hnew&Space&Limit&Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Cb:code b=Yi)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(returning_tail_memory _ _ _ _ _ Body)as(args&pc2&ls2&sh2&end_&Args2&Look2&Run&Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
lazymatch type of Run with evaluate(_,?entry)=_=>exists entry,end_,ret end.
split;[exact EndR|];split;[exact Run|];split;[exact Mem|];split;[reflexivity|];split;[reflexivity|].
split;[exact(eq_trans Snew Sc)|];split;[exact Hnew|];split;[exact Bytes|];repeat split;assumption.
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
Import QN QT QU Qaa QaN Qdc Qbc Qam QJ QQ Qbf QbB QaX Q3S QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaN Qgv Qac QaD QaM QaGh QaGa Qaa QaGS QbB Q3S QaHF Qg4 Qg1 Qam QrT QaH.
Import GasLimit.
Theorem Yc15 {F} input(start s t:state 64 F)scratch p n(limit:word 64)ret:mapped start ->reached QG.entry_call start Yc11 s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+8<dimword 64 ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n p+w2n n<=w2n limit ->YaC1 s p input 0(w2n n) ->evaluate(Yc11,s)=(Some(panSem.Return ret),t) ->Y6c input=18/\ exists u,reached QG.entry_call start Ybyz u/\ evaluate(Ybyz,u)=(Some(panSem.Return ret),t) /\ globals u=globals s/\Ya u(strlit "p")(p+n2w 2)%w/\Ya u(strlit "len")(n-n2w 2)%w/\ w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit/\ (forall a,a<>scratch ->a<>(scratch+n2w 8)%w ->memory u a=memory s a).
Proof.
intros M R0 Sc Scratch P Len Room Bytes E0;pose proof(proj1(path_mapped _ _ _ _ M R0))as C.
destruct(YaE(Ybz3 0) (YJN 1)s t ret eq_refl E0)as(s1&H0&E1).
assert(R1:reached QG.entry_call start(YJN 1)s1)by(eapply reached_child;[exact R0|exact(seq_right_run _ _ _ _ H0)]).
destruct(YaE(Ybz3 1) (YJN 2)s1 t ret eq_refl E1)as(s2&H1&E2).
assert(R2:reached QG.entry_call start(YJN 2)s2)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ H1)]).
destruct(YaE(Ybz3 2) (YJN 3)s2 t ret eq_refl E2)as(s3&H2&E3).
assert(R3:reached QG.entry_call start(YJN 3)s3)by(eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ H2)]).
destruct(YaE(Ybz3 3) (YJN 4)s3 t ret eq_refl E3)as(s4&H3&E4).
assert(R4:reached QG.entry_call start(YJN 4)s4)by(eapply reached_child;[exact R3|exact(seq_right_run _ _ _ _ H3)]).
destruct(YaE(Ybz3 4) (YJN 5)s4 t ret eq_refl E4)as(s5&H4&E5).
assert(R5:reached QG.entry_call start(YJN 5)s5)by(eapply reached_child;[exact R4|exact(seq_right_run _ _ _ _ H4)]).
destruct(YaE(Ybz3 5) (YJN 6)s5 t ret eq_refl E5)as(s6&H5&E6).
assert(R6:reached QG.entry_call start(YJN 6)s6)by(eapply reached_child;[exact R5|exact(seq_right_run _ _ _ _ H5)]).
destruct(YaE(Ybz3 6) (YJN 7)s6 t ret eq_refl E6)as(s7&H6&E7).
assert(R7:reached QG.entry_call start(YJN 7)s7)by(eapply reached_child;[exact R6|exact(seq_right_run _ _ _ _ H6)]).
destruct(YYy _ _ _ _ C H0)as(G& ->);destruct(YYy _ _ _ _ C H1)as(_& ->).
assert(Big:2<=w2n n).
{ change(eval s(Cmp Lower(loc "len")(panLang.Const(n2w 2)))=Some(ValWord(n2w 0)))in G;cbn[eval loc]in G;rewrite Len in G;cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;change(w2n(n2w 2:word 64))with 2 in G;destruct(N.ltb_spec(w2n n)2);[discriminate G|lia]. }
destruct(YcZ _ _ _ _ H2)as(v&V& ->);pose proof(Ybh s(strlit "p")p(n2w 2)P)as Val;change(eval s(increment(strlit "p")(n2w 2))=Some v)in V;rewrite Val in V;injection V as<-.
set(a:=set_var(strlit "p")(ValWord(p+n2w 2)%w)s)in*.
assert(La:Ya a(strlit "len")n)by(apply Yat;[discriminate|exact Len]).
destruct(YcZ _ _ _ _ H3)as(v&V& ->);cbn[eval extra.OPT_MMAP]in V;rewrite La in V;change(Some(ValWord(n-n2w 2)%w)=Some v)in V;injection V as<-.
set(b:=set_var(strlit "len")(ValWord(n-n2w 2)%w)a)in*.
destruct(YYy b _ _ _ C H4)as(Size& ->).
destruct(Ybl _ _ _ _ H5)as(L6&G6);destruct(Ybl _ _ _ _ H6)as(L7&G7).
assert(Lb:Ya s7(strlit "len")(n-n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply YaT).
assert(Pb:Ya s7(strlit "p")(p+n2w 2)%w)by(unfold Ya;rewrite L7,L6;apply Yat;[discriminate|apply YaT]).
assert(Bound:w2n(p+n2w 2)%w+w2n(n-n2w 2)%w<=w2n limit)by(rewrite Yo by(pose proof(w2n_lt limit);lia);rewrite word_sub_w2n by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64))with 2;lia).
assert(Nb:Ya b(strlit "len")(n-n2w 2)%w)by apply YaT.
destruct(YP7 _ _ _ Size)as(short&fixed&Ns&Fixed&Enough).
change(Ya b(strlit "len")short)in Ns;unfold Ya in Nb,Ns;rewrite Nb in Ns;injection Ns as<-;injection Fixed as<-.
change(w2n(n2w 16:word 64))with 16 in Enough;rewrite word_sub_w2n in Enough by(apply WORD_LS;exact Big);change(w2n(n2w 2:word 64))with 2 in Enough.
assert(Bp:Ya b(strlit "p")(p+n2w 2)%w)by(unfold b,a;apply Yat;[discriminate|apply YaT]).
assert(Read:eval b(YaC0(strlit "p"))=Some(ValWord(n2w(le32 input 2))))by(apply(YaC2 b _ _ input 2 Bp);exact(YaC3 s p input 0(w2n n)2 4 Bytes ltac:(lia))).
destruct(YbS _ _ _ _ _ _(Sc:eval b(Var Global(strlit "ssz_offs"))=Some(ValWord scratch))Read H5)as(_&First&Miss).
assert(A8:eval s6(YbyM 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval s6(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn[eval extra.OPT_MMAP];rewrite G6,(Sc:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));(change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity). }
destruct(Yug _ _ _ _ H6)as(v&V);destruct(Yx1 _ _ _ _ V)as(w& ->).
destruct(YbS _ _ _ _ _ _ A8 V H6)as(_&_&Other).
destruct(YaE Ybz0 Ybz1 s7 t ret eq_refl E7)as(u&Check&_).
assert(Args:extra.OPT_MMAP(eval s7)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord(n-n2w 2)%w])by(cbn[extra.OPT_MMAP eval loc];rewrite G7,G6,(Sc:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch)),Lb;reflexivity).
pose proof(proj1(path_mapped _ _ _ _ M R7))as C7.
destruct(Ybyk s7 u _ scratch(n2w 16) (n-n2w 2)%w 2(p+n2w 2)%w limit C7 Args ltac:(lia)Check Bound)as(_&F0&_).
pose proof(YdA _(Yb2 5)Ybz0 eq_refl s7 u _ C7 Check)as Data.
assert(Ne:scratch<>(scratch+n2w 8)%w)by(intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by exact Scratch;lia).
rewrite(f_equal fst Data:memory u=memory s7),Other,First in F0 by exact Ne.
injection F0 as Eq;rewrite N.mod_small in Eq by(pose proof(YaBu input 2);change(le32 input 2<18446744073709551616);lia).
split;[unfold Y6c;change(16 mod dimword 64)with 16 in Eq;lia|].
exists s7;split;[exact R7|];split;[exact E7|];split;[rewrite G7,G6;reflexivity|];split;[exact Pb|];split;[exact Lb|];split;[exact Bound|].
intros addr Off0 Off8;rewrite Other,Miss by assumption;reflexivity.
Qed.
Theorem Yc16 {F} input(start s t:state 64 F)scratch p n(limit:word 64)ret:mapped start ->reached QG.entry_call start Yc11 s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+8<dimword 64 ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n p+w2n n<=w2n limit ->YaC1 s p input 0(w2n n) ->evaluate(Yc11,s)=(Some(panSem.Return ret),t) ->Y6c input=18.
Proof. intros M At Sc Space P Len Room Bytes Run;exact(proj1(Yc15 input start s t scratch p n limit ret M At Sc Space P Len Room Bytes Run)). Qed.
End QaHH.
Module QT2.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaD QhC QtE QrZ QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC Qac QaP.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QfZ QaH2 QaGy QaH3 QMc QaH4 QaH6 Qa39 QaH7 QaF2 Qkj Qlv QrZ QaH8 QaHC QaHD QaHB QaH9 QaHA Qah Qaw Qv3 Qpq QvI Qbo QaHG QaHH Qg4.
Lemma reached_byte_order {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intros R;induction R;[reflexivity|];rewrite<-IHR;destruct H;try reflexivity;match goal with E:evaluate(_,?st)=(_,?z) |- _=>destruct(evaluate_invariants _ _ _ _ E)as(_&_&Endian&_);exact Endian end.
Qed.
Lemma Yc17 {F} ds(s t:state 64 F):evaluate_decls s ds=Some t ->be t=be s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as<-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
Theorem Yc18 input(start s t:state 64 HostMemory)base scratch ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->Yc13 input start t base scratch.
Proof.
intros M R Hp Sc Gap Fit BE Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaE Yacm Y1p s t ret eq_refl E)as(a&Pre&Tail).
assert(Ra:reached QG.entry_call start Y1p a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc0X(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa&Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
exact(Yc14 input start a t base scratch ret M Ra ltac:(unfold Yn;rewrite(Yc0W s a _(proj1 Ms)Pre);exact Hp)ltac:(rewrite(Yc0W s a _(proj1 Ms)Pre);exact Sc)Gap Fit(eq_trans(reached_byte_order _ _ _ _ Ra)BE)Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem Yc19 input(start s t:state 64 HostMemory)base scratch:mapped start ->reached QG.entry_call start YgX s ->Yn s base ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->w2n scratch+32<=w2n base ->w2n base<=w2n Yy ->be start=false ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YgX,s)=(None,t) ->Yc13 input start t base scratch.
Proof.
intros M Site Hp Sc Gap Fit BE Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold YgX in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Ybqt L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(Yc18 input start en u base scratch rv M At Hp Sc Gap Fit BE Al O H Dom Run)as Bytes end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
exact Bytes.
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exfalso;eapply(Y9E Ya1a);[reflexivity|exact E].
Qed.
Theorem Yc1A input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YgX s ->evaluate(YgX,s)=(None,t) ->exists base scratch,Yn s base/\ Yc13 input(set_clock k s0)t base scratch.
Proof.
intros D At Run;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yab _ _ _ D).
destruct(Yc0o start s YgX M Base(Yc0h _ _ D)eq_refl At)as(scratch&Sc&base&Hp&Low&Fit).
destruct(Yc0y start s YgX M Base eq_refl At)as(hp&Ptr&_&_&Align).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya4 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc0x HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(YbrE _ _ _ D))).
exists base,scratch;split;[exact Hp|].
exact(Yc19 input start s t base scratch M At Hp Sc Low Fit(Yc17 _ _ _ D)Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity) (eq_trans(YajD _ _ _ _ At)(Yall guestAst _ s0 D))Run).
Qed.
Theorem Yc1B input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YgX s ->evaluate(YgX,s)=(None,t) ->Y6c input=18.
Proof.
intros D At Run;destruct(Yc1A input ctxt s0 k s t D At Run)as(base&scratch&_&en&last&ret&Visit&Ev&Mem&P&Len&Sc&Hp&Bytes&Low&Room&Cap&Size).
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
exact(Yc16 input _ en last scratch base(n2w(LENGTH input))si ret M Visit Sc ltac:(change(w2n Yy)with 2952790016 in Cap;change(dimword 64)with 18446744073709551616;lia)P Len ltac:(unfold YAE in Room;lia)Bytes Ev).
Qed.
Corollary Yc1C input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YgX s ->evaluate(YgX,s)=(None,t) ->YAE input<=134217712.
Proof.
intros D At Run;destruct(Yc1A input ctxt s0 k s t D At Run)as(base&scratch&_&en&last&ret&Visit&Ev&Mem&P&Len&Sc&Hp&Bytes&Low&Room&Cap&Size);exact Size.
Qed.
End QT2.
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
Import QN QT QU QaN Qdc Qbc QJ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgh QKd Qav Qw4 Qbo QbE.
Definition attempt_body:=Yh guestFn_run_attempt.
Definition forwards_attempt_input(q:prog 64):=forall F(s u:state 64 F)p si,code s=Yi ->Ya s(strlit "si")si ->reached q s p u ->transaction_array_mark p=true ->exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Lemma forwards_attempt_here:forwards_attempt_input attempt_body.
Proof. intros F s u p si C Si Path _;exists s;repeat split;assumption. Qed.
Lemma forwards_decl k sh e q:k<>strlit "si" ->forwards_attempt_input q ->forwards_attempt_input(Dec k sh e q).
Proof.
intros Ne Next F s u p si C Si Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst;lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C ltac:(apply Yat;assumption)Tail Mark)end.
Qed.
Lemma forwards_left q rest:excludes_site transaction_array_mark outside_array_callers rest=true ->forwards_attempt_input q ->forwards_attempt_input(Seq q rest).
Proof.
intros Ex Next F s u p si C Si Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply YfB;eassumption).
inversion Edge;subst;[eapply Next;eassumption|].
pose proof(YaS _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence.
Qed.
Lemma forwards_entry {F} f child sh(s u:state 64 F)si pc ls rt p:FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->code s=Yi ->Ya s(strlit "si")si ->QJ.entry_call s f[loc "si"]pc ls rt ->reached pc(set_locals ls(dec_clock s))p u ->transaction_array_mark p=true ->exists b,reached attempt_body b p u/\Ya b(strlit "si")si/\memory b=memory s/\globals b=globals s/\code b=code s/\ memaddrs b=memaddrs s.
Proof.
intros Fn Next C Si(vs&Args&Look&_)Tail Mark;cbn[extra.OPT_MMAP loc eval]in Args;rewrite Si in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body L S;subst pc ls rt|discriminate].
lazymatch type of Tail with reached _ ?en _ _=>exact(Next F en u p si C eq_refl Tail Mark)end.
Qed.
Lemma forwards_handler dst tag key handler f child sh:FLOOKUP Yi f=Some([(strlit "si",One)],(child,sh)) ->forwards_attempt_input child ->excludes_site transaction_array_mark outside_array_callers handler=true ->forwards_attempt_input(panLang.Call(Some(dst,Some(tag,(key,handler))))f[loc "si"]).
Proof.
intros Fn Next Ex F s u p si C Si Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[discriminate Mark|].
assert(Cz:code z=Yi)by(eapply YfB;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaS _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
Lemma forwards_binding key sh f child rt q:FLOOKUP Yi f=Some([(strlit "si",One)],(child,rt)) ->forwards_attempt_input child ->transaction_array_mark(DecCall key sh f[loc "si"]q)=false ->excludes_site transaction_array_mark outside_array_callers q=true ->forwards_attempt_input(DecCall key sh f[loc "si"]q).
Proof.
intros Fn Next NotHere Ex F s u p si C Si Path Mark;destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(x&z&Edge&Tail)];[congruence|].
assert(Cz:code z=Yi)by(eapply YfB;eassumption).
inversion Edge;subst;[eapply forwards_entry;eassumption|pose proof(YaS _ _ array_excluded_callers _ _ _ _ Cz Ex Tail);congruence].
Qed.
End QaHI.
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
Import QN QT QU QaN Qbc QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QKd Qw4 Qbo QaHI QZ Qc8 QUo.
Definition attempt_validation:=match attempt_body with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Lemma attempt_validation_prefix:attempt_body=Dec(strlit "pl")One(Ykf(strlit "si")0)(Seq panLang.Skip attempt_validation).
Proof. reflexivity. Qed.
Lemma attempt_reads_payload {F}(s u:state 64 F)p si pl:reached attempt_body s p u ->transaction_array_mark p=true ->Ya s(strlit "si")si ->memory s si=panSem.Word pl ->let v:=set_var(strlit "pl")(ValWord pl)s in reached attempt_validation v p u/\Ya v(strlit "pl")pl/\Ya v(strlit "si")si.
Proof.
intros Path Mark Si M v;rewrite attempt_validation_prefix in Path.
destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with H:eval _ _=Some ?w|-_=>destruct(Yhi _ _ _ H)as(ptr& ->);pose proof(Ym0 _ _ _ _(Ybh _ _ _(n2w 0)Si)H)as X;rewrite(proj1 WORD_ADD_0),M in X;injection X as<- end.
split;[|split;[apply YaT|apply Yat;[discriminate|exact Si]]].
destruct(Ya4 _ _ _ _ Tail)as[(<- &_)|(a&t&Step&More)];[discriminate Mark|].
inversion Step;subst.
- destruct(Ya4 _ _ _ _ More)as[(<- &_)|(q&z&Impossible&_)];[discriminate Mark|inversion Impossible].
- match goal with H:evaluate(panLang.Skip,_)=_|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;injection H as<- end;exact More.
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
Import QN QT QU QaN Qam QJ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgh QKd Qav Qw4 Qbo QZ Qc8 QUo QaHJ QrT.
Definition headers_body:=Yh guestFn_validate_headers.
Definition headers_result_shape:=Comb[One;One].
Definition headers_after:=match attempt_validation with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Example headers_prefix:attempt_validation=DecCall(strlit "vh")headers_result_shape(strlit "validate_headers") [Ykf(strlit "si")72;Ykf(strlit "si")80]headers_after.
Proof. reflexivity. Qed.
Lemma returning_header_count {F}(s t:state 64 F)ret:evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->exists n,Ya s(strlit "n")n/\w2n n<=256.
Proof.
intro E;destruct(YNV _ _ _ _ _ _ _ E)as(Test&_).
destruct(YP7 _ _ _ Test)as(x&n&X&N&Le).
cbn[eval]in X;injection X as<-;exists n;split;[exact N|exact Le].
Qed.
Lemma headers_source_lookup(arr n:word 64)pc ls rt:lookup_code Yi(strlit "validate_headers")[ValWord arr;ValWord n]=Some(pc,(ls,rt)) ->pc=headers_body/\ls=(FEMPTY|+ (strlit "arr",ValWord arr) |+ (strlit "n",ValWord n)) /\rt=headers_result_shape.
Proof.
unfold lookup_code;assert(H:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,headers_result_shape)))by(vm_compute;reflexivity).
rewrite H;destruct(_&&_)%bool;[intros E;injection E as<- <- <-;repeat split;reflexivity|discriminate].
Qed.
Theorem attempt_passes_headers {F}(s u:state 64 F)p si:code s=Yi ->Ya s(strlit "si")si ->reached attempt_validation s p u ->transaction_array_mark p=true ->exists arr n en mid ret,Yj s si 72=panSem.Word arr/\Yj s si 80=panSem.Word n/\w2n n<=256/\ code en=code s/\memaddrs en=memaddrs s/\memory en=memory s/\globals en=globals s/\Ya en(strlit "arr")arr/\Ya en(strlit "n")n/\ evaluate(headers_body,en)=(Some(panSem.Return ret),mid) /\ reached headers_after(set_var(strlit "vh")ret(set_locals(locals s)mid))p u.
Proof.
intros C Si Path Mark;rewrite headers_prefix in Path.
destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&z&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeL _ _ array_excluded_callers _ _ _ _ _ _ C E eq_refl)as X end.
lazymatch type of Tail with reached _ ?en _ _=>pose proof(YaS _ _ array_excluded_callers _ en p u C X Tail);congruence end.
- match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Look&_)end.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(Ykf(strlit "si")72))as[a|]eqn:A;[|discriminate Args].
destruct(eval s(Ykf(strlit "si")80))as[b|]eqn:B;[|discriminate Args].
destruct(Yhi _ _ _ A)as(arr& ->);destruct(Yhi _ _ _ B)as(n& ->);injection Args as<-.
rewrite C in Look;apply headers_source_lookup in Look as(-> & -> &Shape).
match goal with E:evaluate(headers_body,?en)=(Some(panSem.Return ?ret),?mid)|-_=>exists arr,n,en,mid,ret;destruct(returning_header_count _ _ _ E)as(v&V&Le);change(Some(ValWord n)=Some(ValWord v))in V;injection V as<- end.
split;[exact(Ym0 _ _ _ _(Ybh _ _ _ _ Si)A)|].
split;[exact(Ym0 _ _ _ _(Ybh _ _ _ _ Si)B)|].
repeat split;assumption||reflexivity.
Qed.
End QaHK.
Module QEk.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qrd Qdx Qaa QT QU QQ.
Open Scope N_scope.
  Fixpoint stores_at_offsets(key:mlstring) (limit:N) (p:prog 64) :bool:=match p with|Seq(Store addr _)tail=>match Yzh key addr with|Some off=> (off<=? limit) &&stores_at_offsets key limit tail|None=>false end|panLang.Return _=>true|_=>false end.
Theorem Yc1D {F} key limit p:stores_at_offsets key limit p=true ->forall(s t:state 64 F)base r,mapped s ->Ya s key base ->w2n base+limit<dimword 64 ->evaluate(p,s)=(r,t) ->forall a,w2n a<w2n base ->memory t a=memory s a.
Proof.
induction p;intros Q st t base r M K Room E a Low;try discriminate Q.
- destruct p1;try discriminate Q;cbn[stores_at_offsets]in Q.
destruct(Yzh key e)as[off|]eqn:Addr;[|discriminate Q].
apply andb_true_iff in Q as(Le&Tail);apply N.leb_le in Le.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Store e e0,st))as[res u]eqn:Store.
assert(Frame:locals u=locals st/\ memory u a=memory st a).
{ rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store.
rewrite(YaeB _ _ _ _ _ Addr K)in Store.
destruct(eval st e0);[|injection Store as<- <-;auto].
cbn[ValWord]in Store;rewrite(proj2 M)in Store;destruct(mem_stores _ _ _ _)as[m|]eqn:W; [|injection Store as<- <-;auto].
injection Store as<- <-;split;[reflexivity|].
assert(B:w2n base<=w2n(base+n2w off)%w)by(rewrite Yo by lia;lia).
exact(stores_above _ _ _ _ _ B W a Low).
}
destruct Frame as(Loc&Mem);destruct res;[injection E as<- <-;exact Mem|].
rewrite(IHp2 Tail u t base r(YI _ _ _ _ Store M)ltac:(unfold Ya;rewrite Loc;exact K)Room E a Low);exact Mem.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;reflexivity.
Qed.
Definition Yc1E p:=p=Yh guestFn_ec_set_infinity \/p=Yh guestFn_ec_set_affine.
Corollary Yc1F {F} p(s t:state 64 F)pt r:Yc1E p ->mapped s ->Ya s(strlit "pt")pt ->w2n pt+96<=dimword 64 ->evaluate(p,s)=(r,t) ->forall a,w2n a<w2n pt ->memory t a=memory s a.
Proof.
intros Init M P Room;apply(Yc1D(strlit "pt")64 p);try assumption;[destruct Init as[->| ->];reflexivity|lia].
Qed.
End QEk.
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
Import QN QT QU Qaa Qdx QaN QJ QQ Qbf QaZ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qw4 Qrd Qdx Qaj Qbf QQ.
Definition Yc1G key size p:=forall F(s t:state 64 F)r(base a:word 64),mapped s ->Ya s key base ->w2n base+size<=dimword 64 ->w2n a<w2n base ->evaluate(p,s)=(r,t) ->memory t a=memory s a/\globals t=globals s.
Lemma Yc1H key size p:arithmetic_read_only(arithmetic_reader 8)p=true ->Yc1G key size p.
Proof.
intros Q F s t r base a M H Fit Low E.
pose proof(YdA _(Yb2 8)p Q s t r(proj1 M)E)as D.
unfold Yx in D;injection D as Mem G;rewrite Mem;auto.
Qed.
Lemma record_store key size addr e off:Yzh key addr=Some off ->off<size ->Yc1G key size(panLang.Store addr e).
Proof.
intros A O F s t r base a M K Fit Low E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(YaeB _ _ _ _ _ A K)in E.
destruct(eval s e);[|injection E as<- <-;auto];cbn[ValWord]in E;rewrite(proj2 M)in E.
destruct(mem_stores _ _ _ _)eqn:W;[|injection E as<- <-;auto].
injection E as<- <-;split;[|reflexivity];eapply stores_above;[|exact W|exact Low];rewrite Yo by lia;lia.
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
Import QN QT QaN QJ Qbf QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qw4 Qbf QtE.
Ltac header_field_program callee:=first[apply YaF3;apply(YdA _(Yb2 5));vm_compute;reflexivity|apply YaF9;[first[exact callee|apply YaF4;apply(Yb2 5);vm_compute;reflexivity]|header_field_program callee] |apply YaF6;header_field_program callee|apply YaF7;header_field_program callee|apply YaF8;header_field_program callee|apply YaFA;header_field_program callee].
Lemma Yc1I {F}:@frame_call F(strlit "hdr_uint_field").
Proof.
apply(YaFC _[(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_hdr_uint_field) (Comb[One;One]));[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_hdr_uint_field body];header_field_program(@YYk F).
Qed.
Lemma Yc1J {F}:@frame_call F(strlit "hdr_bytes_field").
Proof.
apply(YaFC _[(strlit "arr",One);(strlit "i",One);(strlit "width",One)] (Yh guestFn_hdr_bytes_field) (One));[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_hdr_bytes_field body];header_field_program(@YYk F).
Qed.
Lemma Yc1K {F}:@frame_call F(strlit "hdr_raw_field").
Proof.
apply(YaFC _[(strlit "arr",One);(strlit "i",One)] (Yh guestFn_hdr_raw_field) (Comb[One;One]));[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_hdr_raw_field body];header_field_program(@YYk F).
Qed.
Lemma Yc1L {F}:@frame_call F(strlit "hdr_word_field").
Proof.
apply(YaFC _[(strlit "arr",One);(strlit "i",One)] (Yh guestFn_hdr_word_field) (One));[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_hdr_word_field body];header_field_program(@Yc1I F).
Qed.
Lemma Yc1M {F}:@frame_call F(strlit "hdr_u256_field").
Proof.
apply(YaFC _[(strlit "arr",One);(strlit "i",One);(strlit "maxb",One)] (Yh guestFn_hdr_u256_field) (Comb[One;One;One;One]));[vm_compute;reflexivity|].
unfold Yh;cbn[guestFn_hdr_u256_field body];header_field_program(@Yc1I F).
Qed.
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
Import QN QT QU QaN Qbc QaO QJ QQ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qw4 QaO QQ QaHL QtE Qas QaHM QhC.
Definition Yc1N key size p:=forall F(s t:state 64 F)r(base hp fp sp a:word 64),mapped s ->Ya s key base ->YaH s hp fp sp ->YbA hp fp sp ->w2n base+size<=w2n hp ->w2n a<w2n base ->evaluate(p,s)=(r,t) ->successful r ->YaH t hp fp sp/\memory t a=memory s a.
Lemma Yc1O key size p:Yc1G key size p ->Yc1N key size p.
Proof.
intros Keep F s t r base hp fp sp a M K Ptr O Room Low E Ok.
destruct(Keep F s t r base a M K ltac:(pose proof(w2n_lt hp);lia)Low E)as(Mem&Gl).
split;[unfold YaH;rewrite Gl;exact Ptr|exact Mem].
Qed.
Lemma Yc1P {F} f(vs:list(panSem.v 64))pc ls rt(s t:state 64 F)ret hp fp sp: @frame_call F f ->lookup_code Yi f vs=Some(pc,(ls,rt)) ->mapped s ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(pc,s)=(Some(panSem.Return ret),t) ->YaH t hp fp sp/\forall a,w2n a<w2n hp ->memory t a=memory s a.
Proof.
intros Cal L M P O E;assert(Pre:QtE.framed s s hp fp sp)by(split;[exact M|split;[exact O|split;[exact P|split;repeat split;reflexivity]]]).
destruct(Cal vs pc ls rt L s s t hp fp sp ret Pre E)as(_&_&Pt& (_&_&Below) &_).
split;[exact Pt|];intros a Low;apply Below;destruct O as(_&B&B' &_);lia.
Qed.
Lemma Yc1Q key size dst f args:(forall F,@frame_call F f) ->Yc1N key size(panLang.Call(Some(Some(Local,dst),None))f args).
Proof.
intros Cal F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;contradiction];rewrite(proj1 M)in E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:C;[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(negb _)eqn:Sh;[injection E as<- <-;contradiction|];destruct(is_valid_value _ _ _ _);injection E as<- <-;try contradiction.
lazymatch type of C with evaluate(_,?en)=_=>destruct(Yc1P _ _ _ _ _ en z _ hp fp sp(Cal F)L M P O C)as(Pt&Below)end.
split;[exact Pt|apply Below;lia].
Qed.
Lemma Yc1R key size dst sh f args q:dst<>key ->(forall F,@frame_call F f) ->Yc1N key size q ->Yc1N key size(DecCall dst sh f args q).
Proof.
intros Ne Cal Rest F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;contradiction];rewrite(proj1 M)in E.
destruct(lookup_code _ _ _)as[[pc[ls rt]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z]eqn:C;[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(q,_))as[o last]eqn:Body;injection E as<- <-.
lazymatch type of C with evaluate(_,?en)=_=>destruct(Yc1P _ _ _ _ _ en z _ hp fp sp(Cal F)L M P O C)as(Pz&Below);pose proof(YI _ en _ _ C M)as Mz end.
lazymatch type of Body with evaluate(_,?b)=_=>destruct(Rest F b last o base hp fp sp a Mz(Yat _ _ _ _ _ Ne K)Pz O Room Low Body Ok)as(Pl&Mem)end.
split;[exact Pl|exact(eq_trans Mem(Below a ltac:(lia)))].
Qed.
Lemma Yc1S key size x y:QaO.framed key x=true ->Yc1N key size x ->Yc1N key size y ->Yc1N key size(Seq x y).
Proof.
intros Frame X Y F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(x,s))as[o z]eqn:A;destruct o;[injection E as<- <-;exact(X _ _ _ _ _ _ _ _ _ M K P O Room Low A Ok)|].
destruct(X _ _ _ _ _ _ _ _ _ M K P O Room Low A Logic.I)as(Pz&Mem).
assert(Kz:Ya z key base)by(unfold Ya;rewrite(QaO.Ybf _ _ Frame _ _ _ A Logic.I);exact K).
destruct(Y _ _ _ _ _ _ _ _ _(YI _ _ _ _ A M)Kz Pz O Room Low E Ok)as(Pt&End);split;[exact Pt|exact(eq_trans End Mem)].
Qed.
Lemma Yc1T key size g x y:Yc1N key size x ->Yc1N key size y ->Yc1N key size(If g x y).
Proof.
intros X Y F s t r base hp fp sp a M K P O Room Low E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[eapply X|eapply Y];eassumption.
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
Import QN QT QaN QaO QJ Qbf QaZ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qw4 Qrd Qbf QaO QaHL Qdb Qmr QtE QaHM QhC QaHN.
Fixpoint arena_record_check key size(allow:mlstring->bool)(p:prog 64):=match p with|panLang.Store a _=>match Yzh key a with Some off=>off<?size|None=>false end|Seq x y=>QaO.framed key x&&arena_record_check key size allow x&&arena_record_check key size allow y|If _ x y=>arena_record_check key size allow x&&arena_record_check key size allow y|DecCall k _ f _ q=>bool_decide(k<>key) &&allow f&&arena_record_check key size allow q|panLang.Call(Some(Some(Local,_),None))f _=>allow f|_=>arithmetic_read_only(arithmetic_reader 8)p end.
Theorem Yc1U key size allow: (forall f,allow f=true ->forall F,@frame_call F f) ->forall p,arena_record_check key size allow p=true ->Yc1N key size p.
Proof.
intros Env p;induction p;cbn[arena_record_check];intro Q;try solve[apply Yc1O,Yc1H;exact Q].
- destruct(Yzh key e)as[off|]eqn:A;[|discriminate Q];apply Yc1O;apply(record_store _ _ _ _ off A),N.ltb_lt,Q.
- apply andb_true_iff in Q as(Both&R);apply andb_true_iff in Both as(Frame&L);apply Yc1S;auto.
- apply andb_true_iff in Q as(L&R);apply Yc1T;auto.
- destruct o as[[[[kind dst]|][h|]]|];try destruct kind;try solve[apply Yc1O,Yc1H;exact Q].
apply Yc1Q,Env,Q.
- apply andb_true_iff in Q as(Both&Body);apply andb_true_iff in Both as(Ne&Read);apply bool_decide_spec in Ne;apply Yc1R;auto.
Qed.
Definition Yc1V(f:mlstring):=bool_decide(f=strlit "hdr_uint_field" \/f=strlit "hdr_bytes_field" \/f=strlit "hdr_raw_field" \/f=strlit "hdr_word_field" \/f=strlit "hdr_u256_field").
Lemma Yc1W f:Yc1V f=true ->forall F,@frame_call F f.
Proof.
unfold Yc1V;intro Q;apply bool_decide_spec in Q;destruct Q as[->|[->|[->|[->| ->]]]];intro F;first[apply Yc1I|apply Yc1J|apply Yc1K|apply Yc1L|apply Yc1M].
Qed.
Definition Yc1X:=match find_binding(strlit "h")(Yh guestFn_decode_header)with Some q=>q|_=>panLang.Skip end.
Definition Yc1Y:=YbCy Yc1X.
Example actual_header_fields:Yc1X=DecCall(strlit "h")One(strlit "alloc")[panLang.Const(n2w 248)]Yc1Y/\ arena_record_check(strlit "h")248 Yc1V Yc1Y=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yc1Z:Yc1N(strlit "h")248 Yc1Y.
Proof. apply(Yc1U _ _ _ Yc1W), (proj2 actual_header_fields). Qed.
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
Import QN QT QaN Qbc QJ QQ Qad Qbf Qi2 QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qw4 Qaj Qbf QQ QtE Qaz QaHM QhC QaHO QhP Qa1 Qas Qax.
Import Parameters.
Definition Yc1a p:=forall F(s t:state 64 F)hp fp sp ret,mapped s ->YaH s hp fp sp ->YbA hp fp sp ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists hp',w2n hp<=w2n hp' /\YaH t hp' fp sp/\YbA hp' fp sp/\ forall a,w2n a<w2n hp ->memory t a=memory s a.
Lemma Yc1b:Yc1a Yc1X.
Proof.
intros F s t hp fp sp ret M P O E;rewrite(proj1 actual_header_fields)in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&A&L&Call&Body& ->).
injection A as<-;rewrite(proj1 M)in L.
destruct(YAp(n2w 248)pc ls rt(dec_clock s)z hp fp sp val(proj1 M)P O L Call)as(-> &Room&Ptr&Ord&Mem).
set(hp':=Yac hp(n2w 248))in*;change(w2n hp+248<=w2n hp')in Room.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YI _ en _ _ Call M)as Mz end.
lazymatch type of Body with evaluate(_,?b)=_=>pose proof(fun a Low=>Yc1Z F b last _ hp hp' fp sp a Mz(YaT _ _ _)Ptr Ord Room Low Body Logic.I)as Keep end.
assert(Pos:0<w2n hp)by(destruct O as(H&_);change(2701131776<=w2n hp)in H;lia).
exists hp';split;[lia|];split;[exact(proj1(Keep(n2w 0)ltac:(change(0<w2n hp);lia)))|];split;[exact Ord|].
intros a Low;exact(eq_trans(proj2(Keep a Low))(f_equal(fun m=>m a)Mem)).
Qed.
Lemma Yc1c k sh e q:Yc1a q ->Yc1a(Dec k sh e q).
Proof.
intros Q F s t hp fp sp r M P O E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&u&_&Body& ->).
exact(Q F(set_var k v s)u hp fp sp r M P O Body).
Qed.
Lemma Yc1d g q:ordinary_or_raise g=true ->arithmetic_read_only(arithmetic_reader 5)g=true ->Yc1a q ->Yc1a(Seq g q).
Proof.
intros Fall Read Q F s t hp fp sp r M P O E;destruct(YdE _ _ _ _ _(fun a b v R=>YuF g Fall a b _ R)E)as(u&Guard&Body).
pose proof(YdA _(Yb2 5)_ Read _ _ _(proj1 M)Guard)as Eq.
unfold Yx in Eq;injection Eq as Mu Gu.
assert(Pu:YaH u hp fp sp)by(unfold YaH;rewrite Gu;exact P).
destruct(Q F u t hp fp sp r(YI _ _ _ _ Guard M)Pu O Body)as(h&L&Pt&Ot&Frame).
exists h;split;[exact L|];split;[exact Pt|];split;[exact Ot|];intros a B;rewrite Frame,Mu by assumption;reflexivity.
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
Import QN QT QaN QJ QQ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qw4 QQ QtE QaHM QhC QaHN Q52 Qa1C Qax.
Import Parameters.
Import QaHP Qak.
Definition Yc1e f:=forall(vs:list(panSem.v 64))pc ls rt,lookup_code Yi f vs=Some(pc,(ls,rt)) ->Yc1a pc.
Lemma Yc1f f:(forall F,@frame_call F f) ->Yc1e f.
Proof.
intros Fr vs pc ls rt L F s t hp fp sp ret M P O E.
destruct(Yc1P _ _ _ _ _ s t ret hp fp sp(Fr F)L M P O E)as(Pt&Mem).
exists hp;split;[lia|auto].
Qed.
Lemma Yc1g:Yc1e(strlit "rlp_list_to_slices").
Proof.
intros vs pc ls rt L F s t hp fp sp ret M P O E.
assert(Fn:FLOOKUP Yi(strlit "rlp_list_to_slices")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_to_slices,Comb[One;One])))by(vm_compute;reflexivity).
rewrite<-(proj1 M)in L;pose proof(Yak s _ _ _ _ _ pc ls rt(proj1 M)Fn L)as BP;rewrite BP in E.
destruct(YbBD _ _ _ _ _ _ M P O E)as(n&_&_&Room&Pt&Ot& (_&_&Low) &_).
eexists;split;[|split;[exact Pt|auto]];eapply N.le_trans;[|exact Room];lia.
Qed.
Lemma Yc1h k sh f args q:Yc1e f ->Yc1a q ->Yc1a(DecCall k sh f args q).
Proof.
intros Fn Q F s t hp fp sp ret M P O E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&A&L&Run&Body& ->).
rewrite(proj1 M)in L.
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Fn vs pc ls rt L F en mid hp fp sp val M P O Run)as(h&Room&Ph&Oh&Below);pose proof(YI _ en _ _ Run M)as Mm end.
lazymatch type of Body with evaluate(_,?b)=_=>destruct(Q F b last h fp sp ret Mm Ph Oh Body)as(fin&Space&Pt&Ot&Saved)end.
exists fin;split;[lia|];split;[exact Pt|];split;[exact Ot|].
intros a Low;exact(eq_trans(Saved a ltac:(lia))(Below a Low)).
Qed.
Theorem Yc1i:Yc1a(Yh guestFn_decode_header).
Proof.
apply Yc1h;[apply Yc1f;intro;apply YaHW|].
apply Yc1d;[reflexivity|vm_compute;reflexivity|].
apply Yc1h;[exact Yc1g|].
do 3 apply Yc1c.
apply Yc1d;[reflexivity|vm_compute;reflexivity|exact Yc1b].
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
Import QN QT QU QaN Qdc Qbc Qam QJ Qad QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qw4 QaHK Qax Qae Qaj.
Definition Yc1j(stride:N):exp 64:=Op Add[Panop Mul[loc "n";panLang.Const(n2w stride)];panLang.Const(n2w stride)].
Lemma Yc1k {F}(s:state 64 F)n stride:Ya s(strlit "n")(n2w n) ->eval s(Yc1j stride)=Some(ValWord(n2w(n*stride+stride))).
Proof.
intro N;cbn[Yc1j loc eval extra.OPT_MMAP];rewrite N.
change(Some(ValWord(((n2w n*n2w stride)+(n2w stride+n2w 0))%w:word 64))=Some(ValWord(n2w(n*stride+stride)))).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Lemma Yc1l {F}(s t:state 64 F)key q n stride hp ret:code s=Yi ->Ya s(strlit "n")(n2w n) ->Yn s hp ->w2n hp<=w2n Yy ->n*stride+stride<dimword 64 ->evaluate(DecCall key One(strlit "alloc")[Yc1j stride]q,s)=(Some(panSem.Return ret),t) ->let next:=Yac hp(n2w(n*stride+stride))in exists(b last:state 64 F),evaluate(q,b)=(Some(panSem.Return ret),last) /\ code b=Yi/\memaddrs b=memaddrs s/\memory b=memory s/\globals b=globals s|+ (strlit "heap_ptr",ValWord next) /\ Ya b key hp/\(forall k w,k<>key ->Ya s k w ->Ya b k w) /\ w2n hp+(n*stride+stride)<=w2n next/\w2n next<=w2n Yy/\Yx t=Yx last.
Proof.
intros C N H Fit Size E next.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&mid&last&Args&L&Call&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Yc1k _ _ _ N)in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en mid _ val C eq_refl Call)as(h&Ptr&Room&Cap& -> &Mem&Gl)end.
change(Yn s h)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Size.
lazymatch type of Body with evaluate(_,?b)=_=>exists b,last end.
split;[exact Body|];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)|].
split;[exact(proj1(evaluate_invariants _ _ _ _ Call))|];split;[exact Mem|];split;[exact Gl|];split;[apply YaT|].
split;[intros k w Ne Hw;apply Yat;[congruence|exact Hw]|].
auto.
Qed.
Definition Yc1m:=match headers_body with Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q))=>q|_=>panLang.Skip end.
Theorem Yc1n {F}(s t:state 64 F) (n hp:word 64)ret:code s=Yi ->Ya s(strlit "n")n ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(headers_body,s)=(Some(panSem.Return ret),t) ->let count:=w2n n in let hashes:=Yac hp(n2w(count*8+8))in let end_:=Yac hashes(n2w(count*32+32))in exists(b last:state 64 F),evaluate(Yc1m,b)=(Some(panSem.Return ret),last) /\memory b=memory s/\ Ya b(strlit "hs")hp/\Ya b(strlit "hashes")hashes/\Ya b(strlit "n")n/\ Yn b end_/\count<=256/\w2n hp+count*8+8<=w2n hashes/\w2n hashes+count*32+32<=w2n end_/\ w2n end_<=w2n Yy/\code b=Yi/\memaddrs b=memaddrs s/\ globals b=(globals s|+ (strlit "heap_ptr",ValWord hashes)) |+ (strlit "heap_ptr",ValWord end_) /\Yx t=Yx last.
Proof.
intros C N H Fit E count hashes end_.
destruct(returning_header_count _ _ _ E)as(v&V&Cap).
unfold Ya in V;rewrite N in V;injection V as<-.
destruct(YNV _ _ _ _ _ _ _ E)as(_&Body).
assert(Nc:Ya s(strlit "n")(n2w count))by(unfold count;rewrite n2w_w2n;exact N).
assert(Sz:count*8+8<dimword 64/\count*32+32<dimword 64)by(unfold count;change(dimword 64)with 18446744073709551616;lia).
destruct(Yc1l s t(strlit "hs")_ count 8 hp ret C Nc H Fit(proj1 Sz)Body)as(a&z&Tail&Ca&Da&Ma&Ga&Ha&Ka&Ra&Ba&Mz).
assert(Ptr:Yn a hashes)by(unfold Yn;rewrite Ga,FLOOKUP_UPDATE;reflexivity).
destruct(Yc1l a z(strlit "hashes")Yc1m count 32 hashes ret Ca(Ka(strlit "n") (n2w count)ltac:(discriminate)Nc)Ptr Ba(proj2 Sz)Tail)as(b&last&Run&Cb&Db&Mb&Gb&Hb&Kb&Rb&Bb&Ml).
exists b,last;split;[exact Run|];split;[exact(eq_trans Mb Ma)|];split;[apply Kb;[discriminate|exact Ha]|].
split;[exact Hb|];split;[apply Kb;[discriminate|apply Ka;[discriminate|exact N]]|].
split;[unfold Yn;rewrite Gb,FLOOKUP_UPDATE;reflexivity|].
fold hashes in Ra;fold end_ in Rb,Bb;fold hashes in Ga;fold end_ in Gb;repeat split;try lia;try assumption;congruence.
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
Import QN QT QU Qaa Qdx QaN Qdc Qbc QJ QQ QbB QaZ QhI QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qw4 Qc8 Qdx QQ QaM QtE Qaz QaHM QhC.
Import Parameters.
Import Qaa.
Import QYn QaHR Qdc Qa2 ProtectedGlobal Qaz QaY.
Import alignment.
Definition Yc1o:=match Yc1m with Dec _ _ _(Seq lp _)=>lp|_=>panLang.Skip end.
Definition Yc1p:=match Yc1o with While _ b=>b|_=>panLang.Skip end.
Definition Yc1q:=panLang.Load One(indexed_address(strlit "arr")(strlit "i")16).
Definition Yc1r:=Op Add[loc "arr";Panop Mul[loc "i";panLang.Const(n2w 16)];panLang.Const(n2w 8)]:exp 64.
Definition Yc1s:=panLang.Load One Yc1r.
Definition Yc1t:=indexed_address(strlit "hs")(strlit "i")8.
Definition Yc1u:=indexed_address(strlit "hashes")(strlit "i")32.
Definition Yc1v:=discard "keccak256"[Yc1q;Yc1s;Yc1u].
Definition Yc1w:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)):prog 64.
Definition header_writes:=Seq(panLang.Store Yc1t(loc "h"))(Seq Yc1v Yc1w).
Example header_iteration_shape:Yc1p=DecCall(strlit "h")One(strlit "decode_header")[Yc1q;Yc1s]header_writes.
Proof. reflexivity. Qed.
Definition Yc1x:=map strlit["keccak_st";"keccak_pad"].
Definition Yc1y:=map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr"].
Example header_global_checks:forallb(fun k=>call_global_check k(preserves_key k 12)Yc1p)Yc1x=true/\ forallb(fun k=>call_global_check k(preserves_key k 8)header_writes)Yc1y=true/\ forallb(fun k=>call_global_check k(preserves_key k 12)(Yh guestFn_decode_header))Yc1x=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Yc1z {F} ks depth p(s t:state 64 F)r:forallb(fun k=>call_global_check k(preserves_key k depth)p)ks=true ->code s=Yi ->evaluate(p,s)=(r,t) ->forall k,In k ks ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof. intros Q C E k InK;rewrite forallb_forall in Q;exact(YbP k _(@YbL F k depth)p(Q _ InK)s t r C E). Qed.
Lemma Yc20 ptr i stride:w2n ptr+i*stride<dimword 64 ->w2n(YgW ptr(n2w i)stride)=w2n ptr+i*stride.
Proof. intro Fit;unfold YgW;rewrite word_mul_n2w,Yo by lia;reflexivity. Qed.
Lemma Yc21 {F}(s t:state 64 F)st pad out a:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s Yc1u=Some(ValWord out) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n out ->w2n out+32<=dimword 64 ->evaluate(Yc1v,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D As Ap S P Sep Room E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&val&z&Args&_).
change(extra.OPT_MMAP(eval s)[Yc1q;Yc1s;Yc1u]=Some vs)in Args;cbn[extra.OPT_MMAP]in Args.
destruct(eval s Yc1q);[|discriminate Args];destruct(eval s Yc1s)as[w|]eqn:Len;[|discriminate Args].
destruct(Yhi _ _ _ Len)as(n& ->).
exact(Ybmq s t Yc1q Yc1s Yc1u st pad out n a C St Pad D Len As Ap S P Sep Room E).
Qed.
Theorem Yc22 {F}(s t:state 64 F)hs hashes i st pad a:mapped s ->Ya s(strlit "hs")hs ->Ya s(strlit "hashes")hashes ->Ya s(strlit "i")(n2w i) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->w2n hs+i*8+8<=w2n hashes ->w2n hashes+i*32+32<=dimword 64 ->evaluate(header_writes,s)=(None,t) ->memory t a=memory s a/\Ya t(strlit "i")(n2w(i+1)).
Proof.
intros M Hs Hashes I St Pad As Ap S P Sep Hroom Droom E.
destruct(Ya1 _ _ _ _ E)as(v&Store&Rest);destruct(Ya1 _ _ _ _ Rest)as(z&Hash&Inc).
destruct(Ybl _ _ _ _ Store)as(Lv&Gv).
assert(Mem:memory v a=memory s a).
{ refine(YsW s v Yc1t(loc "h") (YgW hs(n2w i)8) (w2n hs)M(Yvc _ _ _ _ _ _ Hs I)_ Store a ltac:(lia)).
rewrite Yc20 by(pose proof(w2n_lt hashes);lia);lia. }
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite Lv;exact I).
assert(Hv:Ya v(strlit "hashes")hashes)by(unfold Ya;rewrite Lv;exact Hashes).
assert(Dpos:w2n(YgW hashes(n2w i)32)=w2n hashes+i*32)by(apply Yc20;lia).
pose proof(Yc21 v z st pad(YgW hashes(n2w i)32)a(eq_trans(evaluate_code_invariant _ _ _ _ Store)(proj1 M))ltac:(rewrite Gv;exact St)ltac:(rewrite Gv;exact Pad) (Yvc _ _ _ _ _ _ Hv Iv)As Ap S P ltac:(lia)ltac:(lia)Hash)as Kept.
assert(Iz:Ya z(strlit "i")(n2w i))by(unfold Ya;rewrite(Yh8 _ _ _ _ Hash);exact Iv).
destruct(YcZ _ _ _ _ Inc)as(w&V& ->);rewrite(Ybh _ _ _ _ Iz),word_add_n2w in V;injection V as<-.
split;[exact(eq_trans Kept Mem)|apply YaT].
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
Import QN QT QU QaN Qbc QJ QQ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qw4 QQ QtE QaHM QhC Qas.
Import Parameters.
Import QaHQ ProtectedGlobal Qak.
Import alignment.
Import QaHS QYC QaB.
Theorem Yc23 {F}(s t:state 64 F)hs hashes hp fp sp i st pad a:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "hs")hs ->Ya s(strlit "hashes")hashes ->Ya s(strlit "i")(n2w i) ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->w2n hs+i*8+8<=w2n hashes ->w2n hashes+i*32+32<=w2n hp ->evaluate(Yc1p,s)=(None,t) ->exists end_,w2n hp<=w2n end_/\YaH t end_ fp sp/\YbA end_ fp sp/\ memory t a=memory s a/\Ya t(strlit "i")(n2w(i+1)).
Proof.
intros M P O Hs Hashes I St Pad As Ap S B Low Room Fit E;rewrite header_iteration_shape in E.
destruct(Yhl _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&last&Args&L&Call&Body& ->).
assert(Fn:FLOOKUP Yi(strlit "decode_header")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_header,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn L)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Yc1i F en z hp fp sp val M P O Call)as(end_&Grow&Pz&Oz&Kept);pose proof(YI _ en _ _ Call M)as Mz;pose proof(Yc1z Yc1x 12 _ en z _(proj2(proj2 header_global_checks)) (proj1 M)Call)as Gl end.
lazymatch type of Body with evaluate(_,?b)=_=>set(bound:=b)in*end.
assert(K:forall key w,key<>strlit "h" ->Ya s key w ->Ya bound key w)by(intros key w Ne H;unfold bound;apply Yat;[congruence|exact H]).
assert(Stb:FLOOKUP(globals bound)(strlit "keccak_st")=Some(ValWord st))by(change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord st));rewrite(Gl(strlit "keccak_st")ltac:(cbn;auto));exact St).
assert(Padb:FLOOKUP(globals bound)(strlit "keccak_pad")=Some(ValWord pad))by(change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord pad));rewrite(Gl(strlit "keccak_pad")ltac:(cbn;auto));exact Pad).
destruct(Yc22 bound last hs hashes i st pad a Mz(K(strlit "hs")_ ltac:(discriminate)Hs) (K(strlit "hashes")_ ltac:(discriminate)Hashes) (K(strlit "i")_ ltac:(discriminate)I)Stb Padb As Ap S B Low Room ltac:(pose proof(w2n_lt hp);lia)Body)as(Saved&It).
pose proof(Yc1z Yc1y 8 header_writes bound last None(proj1(proj2 header_global_checks)) (proj1 Mz)Body)as Keys.
exists end_;split;[exact Grow|];split.
- change(YaH last end_ fp sp);unfold YaH in*;destruct Pz as(H&Fp&Sp);repeat split;rewrite Keys by(cbn;auto);assumption.
- split;[exact Oz|];split;[exact(eq_trans Saved(Kept a ltac:(lia)))|].
unfold Ya;rewrite Yb0b by discriminate;exact It.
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
Import QN QT QU QaN Qdc QaO QJ QQ Qi2 QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qw4 QaO QQ QtE QaHM QhC Qas.
Import Parameters.
Import Qdc ProtectedGlobal QaO.
Import alignment.
Import QaHS QaHT.
Definition Yc24:exp 64:=Cmp Less(loc "i")(loc "n").
Lemma Yc25:Yc1o=While Yc24 Yc1p.
Proof. reflexivity. Qed.
Lemma Yc26 {F}(s:state 64 F)i n:i<=n ->n<=256 ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->eval s Yc24=Some(ValWord(if i<?n then n2w 1 else n2w 0)).
Proof.
intros Le Cap I N;cbn[Yc24 loc eval];rewrite I,N;cbn[word_cmp ValWord];rewrite word_lt_Zs;unfold Zs.
rewrite !w2n_n2w,!N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808;destruct(N.leb_spec 9223372036854775808 i);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N i)(Z.of_N n)),(N.ltb_spec i n);lia||reflexivity.
Qed.
Theorem Yc27 {F}(s t:state 64 F)hs hashes hp fp sp i n st pad a:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "hs")hs ->Ya s(strlit "hashes")hashes ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->i<=n ->n<=256 ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->w2n hs+n*8+8<=w2n hashes ->w2n hashes+n*32+32<=w2n hp ->evaluate(Yc1o,s)=(None,t) ->exists end_,w2n hp<=w2n end_/\YaH t end_ fp sp/\YbA end_ fp sp/\ memory t a=memory s a/\Ya t(strlit "i")(n2w n).
Proof.
remember(n-i)as left eqn:Rank;revert s hp i Rank;induction left as[left IH]using(well_founded_induction N.lt_wf_0).
intros s hp i ->M P O H D I N Le Cap St Pad As Ap S B Sep Room Fit E;rewrite Yc25,evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Yc26 _ _ _ Le Cap I N)in E;destruct(N.ltb_spec i n)as[More|Done].
2:{ injection E as<-;replace n with i by lia;exists hp;split;[lia|auto]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(Yc1p,dec_clock s))as[[res|]z]eqn:Step.
{ pose proof(YuF Yc1p eq_refl _ _ _ Step)as Flow;destruct res;contradiction||discriminate E. }
destruct(Yc23(dec_clock s)z hs hashes hp fp sp i st pad a M P O H D I St Pad As Ap S B Sep ltac:(lia)ltac:(lia)Step)as(end_&Grow&Pz&Oz&Mem&Iz).
assert(K:forall key w,QaO.framed key Yc1p=true ->Ya s key w ->Ya z key w)by(intros key w Check Init;unfold Ya;rewrite(QaO.Ybf key Yc1p Check _ _ _ Step Logic.I);exact Init).
pose proof(Yc1z Yc1x 12 _(dec_clock s)z _(proj1 header_global_checks) (proj1 M)Step)as G.
destruct(IH(n-(i+1))ltac:(lia)z end_(i+1)eq_refl(YI _(dec_clock s)_ _ Step M)Pz Oz(K(strlit "hs")hs eq_refl H) (K(strlit "hashes")hashes eq_refl D)Iz(K(strlit "n")_ eq_refl N)ltac:(lia)Cap ltac:(rewrite G by(cbn;auto);exact St)ltac:(rewrite G by(cbn;auto);exact Pad)As Ap S B Sep Room ltac:(lia)E)as(fin&Bigger&Pf&Of&Saved&Ifin).
exists fin;split;[lia|];split;[exact Pf|];split;[exact Of|];split;[exact(eq_trans Saved Mem)|exact Ifin].
Qed.
End QaHU.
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
Import QN QT QU QaN Qbc QJ QQ Qbf Qi2 QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qw4 Qaj Qbf QQ QtE Qaz QaHM QhC Qa1 Qas.
Import Parameters.
Import QaHR ProtectedGlobal Qaz.
Import alignment.
Import QaHS QaHU Qaj.
Definition Yc28:=match Yc1m with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Example header_passes:Yc1m=Dec(strlit "i")One(panLang.Const(n2w 0))(Seq Yc1o Yc28) /\ ordinary_or_raise Yc1o=true/\arithmetic_read_only(arithmetic_reader 5)Yc28=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yc29 {F}(s t:state 64 F)hs hashes hp fp sp n st pad a ret:mapped s ->YaH s hp fp sp ->YbA hp fp sp ->Ya s(strlit "hs")hs ->Ya s(strlit "hashes")hashes ->Ya s(strlit "n")(n2w n) ->n<=256 ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n a ->w2n pad+136<=w2n a ->w2n a+8<=w2n hs ->w2n hs+n*8+8<=w2n hashes ->w2n hashes+n*32+32<=w2n hp ->evaluate(Yc1m,s)=(Some(panSem.Return ret),t) ->exists end_,w2n hp<=w2n end_/\YaH t end_ fp sp/\YbA end_ fp sp/\memory t a=memory s a.
Proof.
intros M P O H D N Cap St Pad As Ap S B Sep Span Fit E.
destruct header_passes as(Shape&Ordinary&Read);rewrite Shape in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(val&last& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YdE Yc1o Yc28 entry last ret(fun s t v R=>YuF _ Ordinary s t _ R)Body)as(z&Scan&Link).
assert(K:forall key w,key<>strlit "i" ->Ya s key w ->Ya entry key w)by(intros key w Ne V;apply Yat;[congruence|exact V]).
destruct(Yc27 entry z hs hashes hp fp sp 0 n st pad a M P O(K(strlit "hs")hs ltac:(discriminate)H) (K(strlit "hashes")hashes ltac:(discriminate)D) (YaT _ _ _) (K(strlit "n")_ ltac:(discriminate)N)ltac:(lia)Cap St Pad As Ap S B Sep Span Fit Scan)as(end_&Room&Pz&Oz&Mem&_).
pose proof(YdA _(Yb2 5)_ Read _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ Scan)(proj1 M))Link)as Eq.
unfold Yx in Eq;injection Eq as Ml Gl.
exists end_;split;[exact Room|];split;[change(YaH last end_ fp sp);unfold YaH;rewrite Gl;exact Pz|].
split;[exact Oz|exact(eq_trans(f_equal(fun m=>m a)Ml)Mem)].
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
Import QN QT QU QaN Qdc QJ QQ QdB QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qw4 QQ QtE QaHM QhC.
Import Parameters.
Import Qdc ProtectedGlobal.
Import alignment.
Import QaHS QaHU QaHV Qa0U Qa0T Qa0J QrT QeQ Qm3 Qmg Qbe Qbu Qap QaA QdB QU.
Definition Yc2A:=match FLOOKUP(Ya9J Ya9Q)(strlit "rlp_item_total")with|Some ticks=>Ya9D((2+ticks)*18446744073709551616)|None=>FEMPTY end.
Lemma Yc2B {F}:@YNQ F Yc2A.
Proof.
destruct(Ya9L Ya9Q)as(i&Q);unfold Yc2A;rewrite Q.
apply(Ya9E _(Ya7r i(Ya9K _(@Ya9U F)_ _ Q)Ya8U)).
Qed.
Definition Yc2C:=match Yc28 with Seq _(Seq(While _ b)_)=>b|_=>panLang.Skip end.
Definition Yc2D p:=Ydr(YamO Yc2A)p.
Definition Yc2E:=Eval vm_compute in match Yc2D Yc1p with Some n=>n|_=>0 end.
Definition Yc2F:=Eval vm_compute in match Yc2D Yc2C with Some n=>n|_=>0 end.
Example header_body_quotes:Yc2D Yc1p=Some Yc2E/\Yc2D Yc2C=Some Yc2F.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Yc2G {F} p price:Yc2D p=Some price ->@Yb9 F YF p price.
Proof. apply(YeF _(YamP _(@Yc2B F))). Qed.
Definition Yc2H p price n:=YF(While Yc24 p)+(YF(While Yc24 p)+price)*n.
Lemma Yc2I {F} p price:nested_stride(strlit "i")p=Some 1 ->nested_stride(strlit "n")p=Some 0 -> @Yb9 F YF p price ->forall(s t:state 64 F)i n r k,mapped s ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->i<=257 ->n<=256 ->evaluate(While Yc24 p,s)=(r,t) ->r<>Some TimeOut ->source_work YF(While Yc24 p)s=Some k ->k<=Yc2H p price(n-i).
Proof.
intros Inc Const Price s t i n r k M I N Small Cap E Nt W.
refine(YnU YF Yc24 p(fun st j=>mapped st/\Ya st(strlit "n")(n2w n) /\ exists x,x<=257/\Ya st(strlit "i")(n2w x) /\j=n-x)price _(n-i)s r t _ E Nt k W).
2:{ split;[exact M|];split;[exact N|exists i;auto]. }
intros st j w res u(Map&Count&x&Bnd&Ix& ->)G NZ Clock Body Ok;split;[intros h H;exact(Price(dec_clock st)res u h Map Body Ok H)|].
assert(Lt:x<n).
{ cbn[Yc24 loc eval]in G;rewrite Ix,Count in G;cbn[word_cmp ValWord]in G;rewrite word_lt_Zs in G;unfold Zs in G.
rewrite !w2n_n2w,!N.mod_small in G by(change(dimword 64)with 18446744073709551616;lia).
change(INT_MIN 64)with 9223372036854775808 in G;destruct(N.leb_spec 9223372036854775808 x);[lia|];destruct(N.leb_spec 9223372036854775808 n);[lia|].
destruct(Z.ltb_spec(Z.of_N x)(Z.of_N n));[lia|injection G as<-;contradiction]. }
pose proof(YhZ _ _ _ Inc(dec_clock st)_ Ix)as D.
pose proof(YhZ _ _ _ Const(dec_clock st)_ Count)as Stay.
rewrite Body in D,Stay;destruct res as[rr|];[destruct rr|];try solve[lia|contradiction].
all:rewrite(proj1 WORD_ADD_0)in Stay;rewrite word_add_n2w in D;exists(n-(x+1));split;[lia|];split;[exact(YI _(dec_clock st)_ _ Body Map)|];split;[exact Stay|exists(x+1);split;[lia|auto]].
Qed.
Example header_step_counters:nested_stride(strlit "i")Yc1p=Some 1/\nested_stride(strlit "n")Yc1p=Some 0/\ nested_stride(strlit "i")Yc2C=Some 1/\nested_stride(strlit "n")Yc2C=Some 0.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaHW.
Module Qyf.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QaA QbY Qap QT QN.
Open Scope N_scope.
Import Qb5.
Import Ast.
Import Qv2.
Local Opaque Yi.
Import QJ.
Lemma YyC {F} p q(s:state 64 F)a b:Ybr s p a -> (forall u,evaluate(p,s)=(None,u) ->Ybr u q b) ->Ybr s(Seq p q) (1+(a+b)).
Proof.
intros left right r t k E good W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite<-?YaW in W;destruct(YaD YF p s)as[j J];rewrite J in W.
- injection E as<- <-;pose proof(left _ _ _ L good J);injection W as<-;change(1+j<=1+(a+b));lia.
- destruct(YaD YF q u)as[h H];rewrite H in W.
pose proof(left _ _ _ L ltac:(discriminate)J);pose proof(right _ eq_refl _ _ _ E good H).
injection W as<-;change(1+(j+h)<=1+(a+b));lia.
Qed.
Lemma Yc2J {F} key e q(s:state 64 F)b: (forall v,eval s e=Some v ->evaluate(Assign Local key e,s)=(None,set_var key v s) ->Ybr(set_var key v s)q b) ->Ybr s(Seq(Assign Local key e)q) (1+(YF(Assign Local key e)+b)).
Proof.
intros After;apply YyC.
- intros r t j _ _ W;rewrite YaW in W;cbn[work_layer]in W;injection W as<-;rewrite N.add_0_r;reflexivity.
- intros u Run;pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate];destruct(is_valid_value _ _ _ _);[|discriminate];injection E as<-;exact(After _ eq_refl Run).
Qed.
Lemma YZY {F} root(start:state 64 F)key sh e p(s t:state 64 F)r k n:reached root start(Dec key sh e p)s -> (forall v,eval s e=Some v ->reached root start p(set_var key v s) ->forall u o h,evaluate(p,set_var key v s)=(o,u) ->o<>Some TimeOut ->source_work YF p(set_var key v s)=Some h ->h<=n) ->evaluate(Dec key sh e p,s)=(r,t) ->r<>Some TimeOut ->source_work YF(Dec key sh e p)s=Some k ->k<=(1+operand_steps e)+n.
Proof.
intros R step E ok W;rewrite YaW in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[destruct(bool_decide _)eqn:Sh|];try solve[injection W as<-;cbn[YF];lia].
destruct(YaD YF p(set_var key v s))as[h H].
rewrite<-YaW in W;change(YiW(YF(Dec key sh e p)) (source_work YF p(set_var key v s))=Some k)in W;rewrite H in W;destruct(evaluate(p,set_locals(locals s|+ (key,v))s))as[res u]eqn:B.
injection E as<- _;pose proof(step v eq_refl(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V(proj1(bool_decide_spec _)Sh)))_ _ _ B ok H);injection W as<-;apply N.add_le_mono_l;assumption.
all:injection W as<-;change((1+operand_steps e)+0<=(1+operand_steps e)+n);apply N.add_le_mono_l;lia.
Qed.
End Qyf.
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
Import QN QT QU QaN Qdc Qbc QaO QJ QQ QbB QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qw4 QaO QQ QtE QaHM QhC.
Import Parameters.
Import QaHR Qdc ProtectedGlobal QaO.
Import alignment.
Import QaHS QaHU QaHV QrT Qbe Qbu Qap QaA QU QaHW Qb5 Qq5 Qyf Qmz.
Definition Yc2K:=Assign Local(strlit "i")(panLang.Const(n2w 1)):prog 64.
Definition Yc2L:=panLang.Return(panLang.RStruct[loc "hs";loc "hashes"]):prog 64.
Definition Yc2M:=While Yc24 Yc2C.
Example header_links_exact:Yc28=Seq Yc2K(Seq Yc2M Yc2L).
Proof. reflexivity. Qed.
Definition small_quote:=Ydr(fun _=>None).
Lemma Yc2N {F} p price:small_quote p=Some price ->@Yb9 F YF p price.
Proof. apply(YeF(fun _=>None));intros f ps b sh n D H;discriminate H. Qed.
Definition Yc2O p:=match small_quote p with Some price=>price|_=>0 end.
Definition Yc2P:=1+(Yc2O Yc2K+(1+(Yc2H Yc2C Yc2F 255+Yc2O Yc2L))).
Definition Yc2Q:=(1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(Yc2H Yc1p Yc2E 256+Yc2P)).
Lemma Yc2R {F}(s:state 64 F)n:mapped s ->Ya s(strlit "n")(n2w n) ->n<=256 ->Qb5.Ybr s Yc28 Yc2P.
Proof.
intros M N Cap;rewrite header_links_exact;unfold Yc2P;apply YyC.
- exact(fun r t k=>@Yc2N F Yc2K(Yc2O Yc2K)eq_refl s r t k M).
- intros u Assigned;destruct(YcZ _ _ _ _ Assigned)as(w&V& ->);injection V as<-.
eapply YGP;[exact M| |exact(@Yc2N F Yc2L(Yc2O Yc2L)eq_refl)].
intros r t k E Good W;destruct header_step_counters as(_&_&Inc&Stay).
eapply N.le_trans;[exact(Yc2I _ _ Inc Stay(@Yc2G F _ _(proj2 header_body_quotes)) (set_var(strlit "i")(ValWord(n2w 1))s)t 1 n r k M(YaT _ _ _) (Yat s(strlit "i")_(strlit "n")_ ltac:(discriminate)N)ltac:(lia)Cap E Good W)|].
unfold Yc2H;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
Qed.
Lemma Yc2S {F}(s:state 64 F)n:mapped s ->Ya s(strlit "n")(n2w n) ->n<=256 ->Qb5.Ybr s Yc1m Yc2Q.
Proof.
intros M N Cap;rewrite(proj1 header_passes);intros r t k E Nt W.
eapply YpU;[|exact E|exact Nt|exact W];intros v V;injection V as<-.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s).
assert(Nen:Ya en(strlit "n")(n2w n))by(apply Yat;[discriminate|exact N]).
intros z0 out0 j0 Run0 Good0 Work0;refine(YyC Yc1o Yc28 en _ _ _ _ out0 z0 j0 Run0 Good0 Work0).
- intros out z j Run Good Work;rewrite Yc25 in Run,Work;destruct header_step_counters as(Inc&Stay&_).
eapply N.le_trans;[exact(Yc2I _ _ Inc Stay(@Yc2G F _ _(proj1 header_body_quotes))en z 0 n out j M(YaT _ _ _)Nen ltac:(lia)Cap Run Good Work)|].
unfold Yc2H;apply N.add_le_mono_l,N.mul_le_mono_l;lia.
- intros z Pass;apply(Yc2R z n(YI _ en _ _ Pass M));[|exact Cap].
unfold Ya;rewrite(QaO.Ybf(strlit "n")Yc1o eq_refl _ _ _ Pass Logic.I);exact Nen.
Qed.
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
Import QN QT QU QaN Qdc Qbc QJ QQ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qw4 QaHK QQ QtE QaHM QhC.
Import Parameters.
Import QaHR Qdc ProtectedGlobal.
Import alignment.
Import QrT Qmg Qbu Qap QaA QU QaHW Qb5 Qyf QAS QaHK QaHX.
Definition Yc2T:=match headers_body with Seq g _=>g|_=>panLang.Skip end.
Definition header_allocation k stride q:=DecCall k One(strlit "alloc")[Yc1j stride]q.
Definition Yc2U:=header_allocation(strlit "hashes")32 Yc1m.
Definition Yc2V:=header_allocation(strlit "hs")8 Yc2U.
Definition Yc2W:=Eval vm_compute in match YamO Yc2A(strlit "alloc")with Some x=>x|_=>0 end.
Example header_alloc_price:YamO Yc2A(strlit "alloc")=Some Yc2W.
Proof. vm_compute;reflexivity. Qed.
Definition Yc2X k stride tail n:=YF(header_allocation k stride tail)+(Yc2W+n).
Lemma Yc2Y {F}(s:state 64 F)key stride q grade n:key<>strlit "n" ->mapped s ->Ya s(strlit "n")(n2w n) -> (forall u:state 64 F,mapped u ->Ya u(strlit "n")(n2w n) ->Qb5.Ybr u q grade) ->Qb5.Ybr s(header_allocation key stride q)(Yc2X key stride q grade).
Proof.
intros Ne M N Q;apply(Yai1 _ _ _ _ _ _ _ s(fun _ _=>True));[exact M| |].
- intros ps b rt ls Decl;split;[|auto].
intros r t k;exact(YamP _(@Yc2B F)_ _ _ _ _ Decl header_alloc_price(set_locals ls(dec_clock s))r t k M).
- intros u v Mu _;apply Q;[exact Mu|apply Yat;[exact Ne|exact N]].
Qed.
Lemma Yc2Z {F}(s u:state 64 F):evaluate(Yc2T,s)=(None,u) ->exists n,u=s/\Ya s(strlit "n")(n2w n) /\n<=256.
Proof.
change(Yc2T)with(If(Cmp Lower(panLang.Const(n2w 256))(loc "n"))(Raise(strlit "BlockErr")(panLang.Const(n2w 1)))panLang.Skip).
rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval s(Cmp Lower(panLang.Const(n2w 256))(loc "n")))as[[[w]| |]|]eqn:G;try discriminate.
destruct(negb(bool_decide(w=n2w 0)))eqn:Z.
- rewrite evaluate_eqn;cbn[evaluate_body eval];destruct(FLOOKUP _ _);try discriminate;destruct(_&&_)%bool;discriminate.
- rewrite evaluate_eqn;cbn[evaluate_body];intros[= <-];apply Bool.negb_false_iff in Z;apply bool_decide_spec in Z;subst w.
destruct(YP7 _ _ _ G)as(x&y&X&Y&Size);injection X as<-.
exists(w2n y);rewrite n2w_w2n;auto.
Qed.
Definition Yc2a:=1+(Yc2O Yc2T+Yc2X(strlit "hs")8 Yc2U(Yc2X(strlit "hashes")32 Yc1m Yc2Q)).
Theorem Yc2b {F}:@Yb9 F YF headers_body Yc2a.
Proof.
intros s r t k M E Nt W;change headers_body with(Seq Yc2T Yc2V)in E,W.
refine(YyC Yc2T Yc2V s _ _ _ _ r t k E Nt W).
- exact(fun r t k=>@Yc2N F Yc2T(Yc2O Yc2T)eq_refl s r t k M).
- intros u G;destruct(Yc2Z _ _ G)as(n& -> &N&Cap).
apply(Yc2Y _ _ _ _ _ n);[discriminate|exact M|exact N|].
intros a Ma Na;apply(Yc2Y _ _ _ _ _ n);[discriminate|exact Ma|exact Na|].
intros b Mb Nb;exact(Yc2S b n Mb Nb Cap).
Qed.
End QaHY.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QeH Qdf Qbu Qap.
Lemma Yc2c {F}:@YtL F YRg 64.
Proof.
intros s r t M E Nt;destruct(FLOOKUP(locals s)(strlit "cap"))as[[[cap]| | ]|]eqn:C.
1:exact(Ya4W Ya4a(strlit "cap")64 s cap r t C ltac:(apply LSL_LIMIT;reflexivity)E Nt).
all:change(evaluate(While Ya4a(Ya4T(strlit "cap")),s)=(r,t))in E;rewrite(evaluate_eqn(While _ _))in E;cbn[evaluate_body]in E;cbn[Ya4a YRg Yh guestFn_nodedb_build body eval]in E;rewrite C in E;injection E as<- <-;lia.
Qed.
Definition Yc2d:=Ym9 YRg 64.
Lemma Yc2e {F}:@Yb9 F YF YRg Yc2d.
Proof. exact(Yaj5 YRg 64 eq_refl Yc2c). Qed.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qmg Qap Qbe Qfy QaEY QaEZ QaHZ Qbu.
Definition Yc2f(g:exp 64)(b:prog 64):=match g with Cmp _(Var Local k)_=>Some(if bool_decide(k=strlit "cap")then Yc2d else(YF(While g b)+row_work)*YjW 16)|_=>None end.
Definition Yc2g f:=if bool_decide(f=strlit "htab_new")then Some 163065 else None.
Definition Yc2h:=normal_quote_using Yc2f Yc2g(Yh guestFn_nodedb_build).
Definition Yc2i:=Eval vm_compute in match Yc2h with Some n=>n|None=>0 end.
Lemma Yc2j {F}:@Ydp F Yc2g.
Proof.
intros f ps p sh n D;unfold Yc2g;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;subst f|discriminate].
intros[= <-];apply(YamU _ _ _ _ _ D);vm_compute;reflexivity.
Qed.
Theorem Yc2k {F}:@Yb9 F YF(Yh guestFn_nodedb_build)Yc2i.
Proof.
apply(@YBz F Yc2f Yc2g Yc2j); [|vm_compute;reflexivity].
unfold Yh;cbn[guestFn_nodedb_build body loop_obligations];split.
- intros extra[= <-]s r t k M E Nt W;pose proof(@Yc2e F s r t k M E Nt W)as Cost.
eapply N.le_trans;[exact Cost|apply N.le_add_l].
- split;[|exact Logic.I];intros extra[= <-];exact Ybmx.
Qed.
End QaHa.
Module Qzp.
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
Import QT Qbe QN QbY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import QJ Qmg QtU Qa4y QaHY QaHK Qa0B QaHa.
Definition Yc2l f:=if bool_decide(f=strlit "validate_headers")then Some Yc2a else if bool_decide(f=strlit "nodedb_build")then Some Yc2i else YamT f.
Lemma Yc2m {F}:@Ydp F Yc2l.
Proof.
intros f args p sh n D;unfold Yc2l;destruct(bool_decide(f=strlit "validate_headers"))eqn:B.
2:{ destruct(bool_decide(f=strlit "nodedb_build"))eqn:Db;[|exact(YamU _ _ _ _ _ D)].
apply bool_decide_spec in Db;subst f;intros[= <-].
rewrite(proj2(proj2 database_declarations))in D;injection D as _<- _;apply Yc2k. }
apply bool_decide_spec in B;subst f;intros[= <-].
assert(L:FLOOKUP Yi(strlit "validate_headers")=Some([(strlit "arr",One);(strlit "n",One)],(headers_body,Comb[One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;apply Yc2b.
Qed.
Definition Yc2n si ph eb f:=if bool_decide(f=strlit "execute_block")then Some eb else if bool_decide(f=strlit "payload_header")then Some ph else if bool_decide(f=strlit "state_init")then Some si else if bool_decide(f=strlit "is_valid_versioned_hashes")then Some YamA else Yc2l f.
Definition Yc2o si ph eb:=Ydr(Yc2n si ph eb) (Yh guestFn_run_attempt).
Definition Yc2p f:=if bool_decide(f=strlit "execute_block") ||bool_decide(f=strlit "payload_header") ||bool_decide(f=strlit "state_init")then Some(0,[f])else option_map Y4u(if bool_decide(f=strlit "is_valid_versioned_hashes")then Some YamA else Yc2l f).
Definition Yc2q:=Eval vm_compute in match fine_open_quote Yc2p(Yh guestFn_run_attempt)with|Some(n,_)=>n|None=>0 end.
Example capped_structure:fine_open_quote Yc2p(Yh guestFn_run_attempt)=Some(Yc2q,map strlit["state_init";"payload_header";"execute_block"]).
Proof. vm_compute;reflexivity. Qed.
Lemma Yc2r si ph eb f:YVH(YamV si ph eb) (Yc2p f) (Yc2n si ph eb f).
Proof.
unfold Yc2p,Yc2n;destruct(bool_decide(f=strlit "execute_block"))eqn:E, (bool_decide(f=strlit "payload_header"))eqn:P,(bool_decide(f=strlit "state_init"))eqn:S;try apply YamG;intros t[= <-];unfold open_value,YamV;rewrite ?E,?P;cbn[fst snd map fold_right];rewrite ?E,?P,!N.add_0_r;reflexivity.
Qed.
Theorem Yc2s si ph eb:Yc2o si ph eb=Some(Yc2q+si+ph+eb).
Proof.
pose proof(YamL _ _ _(Yc2r si ph eb)_ _ capped_structure)as Eq;unfold Yc2o.
rewrite Eq;change(Some(Yc2q+(si+(ph+(eb+0))))=Some(Yc2q+si+ph+eb));f_equal;lia.
Qed.
Local Opaque guestAst Yi Yc2q Yc2l.
Theorem Yc2t {F} root(start:state 64 F)si ph eb:Yb0 root start(Yh guestFn_state_init)si ->Yb0 root start(Yh guestFn_payload_header)ph ->Yb0 root start(Yh guestFn_execute_block)eb ->Yb0 root start(Yh guestFn_run_attempt) (Yc2q+si+ph+eb).
Proof.
intros Si Ph Eb;refine(YND root start _(Yc2n si ph eb)_ _ _(YSo _) (Yc2s si ph eb)).
intros f ps p sh n D;unfold Yc2n;destruct attempt_decls as(S&P&E&V).
destruct(bool_decide(f=strlit "execute_block"))eqn:B0.
{ apply bool_decide_spec in B0;subst f;intros[= <-];rewrite E in D;injection D as _<- _;exact Eb. }
destruct(bool_decide(f=strlit "payload_header"))eqn:B1.
{ apply bool_decide_spec in B1;subst f;intros[= <-];rewrite P in D;injection D as _<- _;exact Ph. }
destruct(bool_decide(f=strlit "state_init"))eqn:B2.
{ apply bool_decide_spec in B2;subst f;intros[= <-];rewrite S in D;injection D as _<- _;exact Si. }
destruct(bool_decide(f=strlit "is_valid_versioned_hashes"))eqn:B3.
{ apply bool_decide_spec in B3;subst f;intros[= <-];rewrite V in D;injection D as _<- _;apply YdP;exact(Yam9 _ versioned_scan_checked). }
intros Price;apply YdP;exact(Yc2m _ _ _ _ _ D Price).
Qed.
End Qzp.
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
Import QN QT QU QaN Qbc QaO Qam QJ QQ Qad Qbf QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGe Qaj QaN Qgv Qax QaHE QaGf QaGg Qac QaD QMc Qad QaM Qae.
Theorem Yc2u {F}(start s t:state 64 F)p wit si ret:reached QG.entry_call start Ybyw s ->code s=Yi ->Ya s(strlit "p")p ->Ya s(strlit "si")si ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->evaluate(Ybyw,s)=(Some(panSem.Return ret),t) ->exists u last,reached QG.entry_call start Y6b u/\ evaluate(Y6b,u)=(Some(panSem.Return ret),last) /\Yx t=Yx last/\globals u=globals s/\ Ya u(strlit "si")si/\Ya u(strlit "np")(p+n2w 16)%w/\Ya u(strlit "nlen")(wit-n2w 16)%w.
Proof.
intros Site C P Si O W E;destruct(Yc0z _ _ _ _ _ _ _ _ _ Site E)as(v&last&A&R&Run&M1).
cbn[eval extra.OPT_MMAP]in A;rewrite P,O in A;change(Some(ValWord(p+(n2w 16+n2w 0))%w)=Some v)in A;rewrite(proj1 WORD_ADD_0)in A;injection A as<-.
destruct(Yc0z _ _ _ _ _ _ _ _ _ R Run)as(n&last2&B&R2&Run2&M2).
lazymatch type of B with eval ?st _=_=>set(en:=st)in*end.
assert(Oe:Ya en(strlit "o_npr")(n2w 16))by(apply Yat;[discriminate|exact O]).
assert(We:Ya en(strlit "o_wit")wit)by(apply Yat;[discriminate|exact W]).
cbn[eval extra.OPT_MMAP]in B;rewrite We,Oe in B;change(Some(ValWord(wit-n2w 16)%w)=Some n)in B;injection B as<-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(bound:=st)in*end.
destruct(YaE Ybyx Y6b bound last2 ret eq_refl Run2)as(u&Gate&Tail).
pose proof(YdA _(Yb2 3)Ybyx eq_refl bound u None C Gate)as D.
assert(K:forall key w,Ya bound key w ->Ya u key w)by(intros key w;unfold Ya;rewrite(QaO.Ybf key Ybyx eq_refl _ _ _ Gate Logic.I);auto).
exists u,last2;split;[eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ Gate)]|];split;[exact Tail|];split;[exact(eq_trans M1 M2)|];split;[exact(f_equal snd D)|].
repeat split;apply K;unfold bound,en;repeat first[apply YaT|apply Yat;[discriminate|]|assumption].
Qed.
Theorem Yc2v {F}(start s t:state 64 F)scratch p wit si ret:mapped start ->reached QG.entry_call start Ybyy s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s si ->Ya s(strlit "p")p ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->evaluate(Ybyy,s)=(Some(panSem.Return ret),t) ->exists b last,reached QG.entry_call start Y6b b/\evaluate(Y6b,b)=(Some(panSem.Return ret),last) /\ Yx t=Yx last/\globals b=globals s|+ (strlit "heap_ptr",ValWord(Yac si(n2w 96))) /\ w2n si+96<=w2n(Yac si(n2w 96)) /\w2n(Yac si(n2w 96))<=w2n Yy/\Ya b(strlit "si")si/\ Ya b(strlit "np")(p+n2w 16)%w/\Ya b(strlit "nlen")(wit-n2w 16)%w.
Proof.
intros M R Sc H P O W Low Fit E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Alloc&_&Cont&Body& ->).
injection Args as<-;unfold lookup_code in Look;rewrite C,Yex in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z(n2w 96)val C eq_refl Alloc)as(h&Ptr&Room&Limit& -> &Mem&G)end.
change(Yn s h)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-;specialize(Room Fit).
change(w2n si+96<=w2n(Yac si(n2w 96)))in Room.
destruct(YcY _ _ _ _ _ _ Body)as(a&Put&Tail);destruct(Ybl _ _ _ _ Put)as(La&Ga).
assert(Ra:reached QG.entry_call start Ybyw a)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(Keep:forall key w,key<>strlit "si" ->Ya s key w ->Ya a key w)by(intros key w Ne V;unfold Ya;rewrite La;apply Yat;[congruence|exact V]).
assert(Si:Ya a(strlit "si")si)by(unfold Ya;rewrite La;apply YaT).
destruct(Yc2u start a last p wit si ret Ra(proj1(path_mapped _ _ _ _ M Ra)) (Keep(strlit "p")_ ltac:(discriminate)P)Si(Keep(strlit "o_npr")_ ltac:(discriminate)O) (Keep(strlit "o_wit")_ ltac:(discriminate)W)Tail)as(b&done_&Rb&Run&MemLast&Gb&Sb&Np&Len).
assert(Globals:globals b=globals s|+ (strlit "heap_ptr",ValWord(Yac si(n2w 96))))by(rewrite Gb,Ga;exact G).
exists b,done_;split;[exact Rb|];split;[exact Run|];split;[exact MemLast|];split;[exact Globals|];auto.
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
Import asm.
Import Ast.
Import lemmas.
Import QN QT QU Qaa QaN Qdc Qbc QaO Qam QJ QQ Qad Qbf QaX Q3S QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGe Qaj QaN Qgv Qax QaHE QaGf QaGg Qac QaD QMc Qad QaM Qae Qc8 QZ QaGh QaGa Qaa QaGS QaH.
Theorem Yc2w {F}(start s t:state 64 F)scratch p n si(limit:word 64)ret:mapped start ->reached QG.entry_call start Ybyz s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s si ->Ya s(strlit "p")p ->Ya s(strlit "len")n ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->w2n p+w2n n<=w2n limit ->evaluate(Ybyz,s)=(Some(panSem.Return ret),t) ->exists u last wit,reached QG.entry_call start Ybyy u/\evaluate(Ybyy,u)=(Some(panSem.Return ret),last) /\ Yx t=Yx last/\globals u=globals s/\Ya u(strlit "p")p/\Ya u(strlit "o_npr")(n2w 16) /\ Ya u(strlit "o_wit")wit/\w2n(p+n2w 16)%w+w2n(wit-n2w 16)%w<=w2n limit/\memory u=memory s.
Proof.
intros M R Sc Hp P Len Low Fit Room E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(YaE Ybz0 Ybz1 s t ret eq_refl E)as(a&Check&Run).
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "ssz_offs");panLang.Const(n2w 2);panLang.Const(n2w 16);loc "len"]=Some[ValWord scratch;ValWord(n2w 2);ValWord(n2w 16);ValWord n])by(cbn[extra.OPT_MMAP eval loc];rewrite Sc,Len;reflexivity).
destruct(Ybyk s a _ scratch(n2w 16)n 2 p limit C Args ltac:(lia)Check Room)as(wit&F0&F1&Bound).
pose proof(YdA _(Yb2 5)Ybz0 eq_refl s a _ C Check)as Data.
assert(G:globals a=globals s)by exact(f_equal snd Data).
assert(Sca:FLOOKUP(globals a)(strlit "ssz_offs")=Some(ValWord scratch))by(rewrite G;exact Sc).
assert(Pa:Ya a(strlit "p")p)by(unfold Ya;rewrite(QaO.Ybf(strlit "p")Ybz0 eq_refl _ _ _ Check Logic.I);exact P).
assert(Ra:reached QG.entry_call start Ybz1 a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Check)]).
destruct(Yc0z _ _ _ _ _ _ _ _ _ Ra Run)as(v&last&Read&R1&Run1&M1).
destruct(Yhi _ _ _ Read)as(w& ->);pose proof(Ym0 a(Var Global(strlit "ssz_offs"))scratch w Sca Read)as First;rewrite F0 in First;injection First as<-.
destruct(Yc0z _ _ _ _ _ _ _ _ _ R1 Run1)as(val&last2&Read2&R2&Run2&M2).
lazymatch type of Read2 with eval ?st _=_=>set(b:=st)in*end.
destruct(Yhi _ _ _ Read2)as(w& ->).
assert(Addr:eval b(YbyM 8)=Some(ValWord(scratch+n2w 8)%w)).
{ change(eval b(Op Add[Var Global(strlit "ssz_offs");panLang.Const(n2w 8)])=Some(ValWord(scratch+n2w 8)%w));cbn[eval extra.OPT_MMAP];rewrite(Sca:FLOOKUP(globals b)(strlit "ssz_offs")=Some(ValWord scratch));change(Some(ValWord(scratch+(n2w 8+n2w 0))%w)=Some(ValWord(scratch+n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ym0 b _ _ _ Addr Read2)as Second;change(memory a(scratch+n2w 8)%w=panSem.Word w)in Second;rewrite F1 in Second;injection Second as<-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Pe:Ya en(strlit "p")p)by(unfold en,b;apply Yat;[discriminate|apply Yat;[discriminate|exact Pa]]).
assert(O:Ya en(strlit "o_npr")(n2w 16))by(unfold en,b;apply Yat;[discriminate|apply YaT]).
exists en,last2,wit;split;[exact R2|];split;[exact Run2|];split;[exact(eq_trans M1 M2)|];split;[exact G|].
split;[exact Pe|];split;[exact O|];split;[apply YaT|split;[exact Bound|exact(f_equal fst Data)]].
Qed.
Import QrT Q3S Qam QaH.
Theorem Yc2x {F}(start s t:state 64 F)p wit si ret:reached QG.entry_call start Ybyw s ->code s=Yi ->Ya s(strlit "p")p ->Ya s(strlit "si")si ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->evaluate(Ybyw,s)=(Some(panSem.Return ret),t) ->exists u last,reached QG.entry_call start Y6b u/\ evaluate(Y6b,u)=(Some(panSem.Return ret),last) /\Yx t=Yx last/\globals u=globals s/\ Ya u(strlit "si")si/\Ya u(strlit "np")(p+n2w 16)%w/\Ya u(strlit "nlen")(wit-n2w 16)%w/\memory u=memory s/\44<=w2n(wit-n2w 16)%w.
Proof.
intros Site C P Si O W E;destruct(Yc0z _ _ _ _ _ _ _ _ _ Site E)as(v&last&A&R&Run&M1).
cbn[eval extra.OPT_MMAP]in A;rewrite P,O in A;change(Some(ValWord(p+(n2w 16+n2w 0))%w)=Some v)in A;rewrite(proj1 WORD_ADD_0)in A;injection A as<-.
destruct(Yc0z _ _ _ _ _ _ _ _ _ R Run)as(n&last2&B&R2&Run2&M2).
lazymatch type of B with eval ?st _=_=>set(en:=st)in*end.
assert(Oe:Ya en(strlit "o_npr")(n2w 16))by(apply Yat;[discriminate|exact O]).
assert(We:Ya en(strlit "o_wit")wit)by(apply Yat;[discriminate|exact W]).
cbn[eval extra.OPT_MMAP]in B;rewrite We,Oe in B;change(Some(ValWord(wit-n2w 16)%w)=Some n)in B;injection B as<-.
lazymatch type of Run2 with evaluate(_,?st)=_=>set(bound:=st)in*end.
destruct(YaE Ybyx Y6b bound last2 ret eq_refl Run2)as(u&Gate&Tail).
pose proof(YdA _(Yb2 3)Ybyx eq_refl bound u None C Gate)as D.
assert(K:forall key w,Ya bound key w ->Ya u key w)by(intros key w;unfold Ya;rewrite(QaO.Ybf key Ybyx eq_refl _ _ _ Gate Logic.I);auto).
exists u,last2;split;[eapply reached_child;[exact R2|exact(seq_right_run _ _ _ _ Gate)]|];split;[exact Tail|];split;[exact(eq_trans M1 M2)|];split;[exact(f_equal snd D)|].
assert(EnLen:Ya bound(strlit "nlen")(wit-n2w 16)%w)by apply YaT.
destruct(YYy bound u _ _ C Gate)as(Test&Same).
destruct(YP7 _ _ _ Test)as(x&y&X&Y&Enough).
change(Ya bound(strlit "nlen")x)in X;unfold Ya in X,EnLen;rewrite EnLen in X;injection X as<-;injection Y as<-.
split;[|split;[|split;[|split;[exact(f_equal fst D)|exact Enough]]]];apply K;unfold bound,en;repeat first[apply YaT|apply Yat;[discriminate|]|assumption].
Qed.
Theorem Yc2y {F}(start s t:state 64 F)scratch p wit si ret:mapped start ->reached QG.entry_call start Ybyy s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Yn s si ->Ya s(strlit "p")p ->Ya s(strlit "o_npr")(n2w 16) ->Ya s(strlit "o_wit")wit ->w2n scratch+40<=w2n si ->w2n si<=w2n Yy ->evaluate(Ybyy,s)=(Some(panSem.Return ret),t) ->exists b last,reached QG.entry_call start Y6b b/\evaluate(Y6b,b)=(Some(panSem.Return ret),last) /\ Yx t=Yx last/\globals b=globals s|+ (strlit "heap_ptr",ValWord(Yac si(n2w 96))) /\ w2n si+96<=w2n(Yac si(n2w 96)) /\w2n(Yac si(n2w 96))<=w2n Yy/\Ya b(strlit "si")si/\ Ya b(strlit "np")(p+n2w 16)%w/\Ya b(strlit "nlen")(wit-n2w 16)%w/\44<=w2n(wit-n2w 16)%w/\ (forall addr,w2n addr<w2n si ->memory b addr=memory s addr).
Proof.
intros M R Sc H P O W Low Fit E;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&rt&val&z&last&Args&Look&Visit&Alloc&_&Cont&Body& ->).
injection Args as<-;unfold lookup_code in Look;rewrite C,Yex in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z(n2w 96)val C eq_refl Alloc)as(h&Ptr&Room&Limit& -> &Mem&G)end.
change(Yn s h)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-;specialize(Room Fit).
change(w2n si+96<=w2n(Yac si(n2w 96)))in Room.
destruct(YcY _ _ _ _ _ _ Body)as(a&Put&Tail);destruct(Ybl _ _ _ _ Put)as(La&Ga).
assert(Ra:reached QG.entry_call start Ybyw a)by(eapply reached_child;[exact Cont|exact(seq_right_run _ _ _ _ Put)]).
assert(Keep:forall key w,key<>strlit "si" ->Ya s key w ->Ya a key w)by(intros key w Ne V;unfold Ya;rewrite La;apply Yat;[congruence|exact V]).
assert(Si:Ya a(strlit "si")si)by(unfold Ya;rewrite La;apply YaT).
destruct(Yc2x start a last p wit si ret Ra(proj1(path_mapped _ _ _ _ M Ra)) (Keep(strlit "p")_ ltac:(discriminate)P)Si(Keep(strlit "o_npr")_ ltac:(discriminate)O) (Keep(strlit "o_wit")_ ltac:(discriminate)W)Tail)as(b&done_&Rb&Run&MemLast&Gb&Sb&Np&Len&Same&Min).
assert(Globals:globals b=globals s|+ (strlit "heap_ptr",ValWord(Yac si(n2w 96))))by(rewrite Gb,Ga;exact G).
exists b,done_;split;[exact Rb|];split;[exact Run|];split;[exact MemLast|];split;[exact Globals|];split;[exact Room|];split;[exact Limit|];split;[exact Sb|];split;[exact Np|];split;[exact Len|];split;[exact Min|].
lazymatch type of Put with evaluate(_,?bound)=_=>pose proof(Ybh bound(strlit "si")si(n2w 88)ltac:(apply YaT))as Dest;destruct(Yug _ _ _ _ Put)as(v&Read);destruct(Yx1 _ _ _ _ Read)as(word& ->);destruct(YbS bound a _ _ _ _ Dest Read Put)as(_&_&Other)end.
intros addr Small;rewrite Same,Other by(intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(change(w2n Yy)with 2952790016 in Fit;change(dimword 64)with 18446744073709551616;lia);lia);exact(f_equal(fun m=>m addr)Mem).
Qed.
End QaHc.
Module QaHd.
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
Import QN QT QU QaN Qbc QJ QQ QaX QG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaGe QaN Qgv QaHE Qac QaGc Qg4 Qg1 QrT.
Import GasLimit.
Import Qcz QaGd.
Theorem Yc2z {F} input(start s t:state 64 F)scratch np len(limit:word 64)ret:mapped start ->reached QG.entry_call start Y6b s ->FLOOKUP(globals s)(strlit "ssz_offs")=Some(ValWord scratch) ->Ya s(strlit "np")np ->Ya s(strlit "nlen")len ->w2n scratch+16<dimword 64 ->w2n np+w2n len<=w2n limit ->YaC1 s np input(Y6c input)4 ->evaluate(Y6b,s)=(Some(panSem.Return ret),t) ->YUi input=Y6c input+44.
Proof.
intros M Site Sc Np Len Gap Room Bytes E.
destruct(Yc0z _ _ _ _ _ _ _ _ _ Site E)as(v0&t0&V0&R0&E0&_).
pose proof(YaC2 s(strlit "np")np input(Y6c input)Np Bytes)as First.
change(eval s(YaC0(strlit "np"))=Some v0)in V0;rewrite First in V0;injection V0 as<-.
destruct(Yc0z _ _ _ _ _ _ _ _ _ R0 E0)as(v1&t1&V1&R1&E1&_);destruct(Yx1 _ _ _ _ V1)as(hi& ->).
destruct(Yc0z _ _ _ _ _ _ _ _ _ R1 E1)as(v2&t2&V2&R2&E2&_);destruct(Yx1 _ _ _ _ V2)as(rq& ->).
lazymatch type of E2 with evaluate(_,?en)=_=>set(b:=en)in*end.
destruct(Yg9 _ _ _ _ Ybyv _ _ _ _ _ R2 E2)as(after&last&Path&At&Slots&Run).
destruct(YfM _ _ _ _ _ Path)as(pre&Cut&Data).
pose proof(proj1(path_mapped _ _ _ _ M R2))as C.
destruct(Ybyu b pre scratch(n2w(le32 input(Y6c input)))hi rq len np limit C Sc ltac:(unfold b;apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]])ltac:(unfold b;apply Yat;[discriminate|apply YaT])ltac:(apply YaT)ltac:(unfold b;repeat(apply Yat;[discriminate|]);exact Len)Gap Room Cut)as(Eq&_).
apply(f_equal w2n)in Eq;rewrite w2n_n2w,N.mod_small in Eq by(pose proof(YaBu input(Y6c input));change(le32 input(Y6c input)<18446744073709551616);lia).
change(w2n(n2w 44:word 64))with 44 in Eq;rewrite YaC4,Eq;reflexivity.
Qed.
End QaHd.
Module QaHe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaa QaN Qgv QaM Qdc QkN Qam QaGT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yc30 low(p:prog 64):=forall F(s t:state 64 F)pl wd ret,Ya s(strlit "pl")pl ->Ya s(strlit "nwd")wd ->w2n pl+136<dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->ret=ValWord pl/\globals t=globals s/\ forall a,w2n a<w2n pl+low \/w2n pl+136<=w2n a ->memory t a=memory s a.
Lemma Yc31 low:Yc30 low(panLang.Return(loc "pl")).
Proof. intros F s t pl wd ret P W Fit E;rewrite evaluate_eqn in E;cbn[loc evaluate_body eval]in E;rewrite P in E;destruct(_<=?_)in E;[injection E as<- <-;auto|discriminate]. Qed.
Definition Yc32(e:exp 64):=forall F(s:state 64 F)wd v,Ya s(strlit "nwd")wd ->eval s e=Some v ->exists w,v=Val w.
Lemma Yc33 op args:Yc32(Op op args).
Proof. intros F s wd v W V;destruct(Yx1 _ _ _ _ V)as(w& ->);eexists;reflexivity. Qed.
Lemma Yc34:Yc32(loc "nwd").
Proof. intros F s wd v W V;change(FLOOKUP(locals s)(strlit "nwd")=Some v)in V;rewrite W in V;injection V as<-;eexists;reflexivity. Qed.
Lemma Yc35 low off e q:low<=off<136 ->Yc32 e ->Yc30 low q ->Yc30 low(Seq(panLang.Store(increment(strlit "pl")(n2w off))e)q).
Proof.
intros Range Scalar Tail F s t pl wd ret P W Fit E;destruct(YcY _ _ _ _ _ _ E)as(u&Put&Run).
destruct(Ybl _ _ _ _ Put)as(Loc&Gl);destruct(Yug _ _ _ _ Put)as(v&V);destruct(Scalar F s wd v W V)as(x& ->).
destruct(Tail F u t pl wd ret ltac:(unfold Ya;rewrite Loc;exact P)ltac:(unfold Ya;rewrite Loc;exact W)Fit Run)as(Out&G&Keep).
split;[exact Out|];split;[congruence|];intros a Apart;rewrite Keep by exact Apart.
apply(Yabu s u _ _ _ x(Ybh _ _ _ _ P)V Put);intro Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by lia;lia.
Qed.
Definition Yc36:=match YbyR with Seq _(Seq _(Seq _(Seq _ q)))=>q|_=>panLang.Skip end.
Theorem Yc37:Yc30 80 Yc36.
Proof. repeat first[apply Yc35;[lia|apply Yc33|]|apply Yc31]. Qed.
Theorem Yc38:Yc30 48 YbyR.
Proof. repeat first[apply Yc35;[lia|first[apply Yc33|apply Yc34]|]|apply Yc31]. Qed.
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
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 Qkj QaH8 QaHC QaHD QaHB QaH9 QaHA Qah Qaw Qv3 Qpq QvI Qbo.
Theorem Yc39 input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YgX s ->evaluate(YgX,s)=(None,t) ->exists base,Yn s base/\ let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Ya t(strlit "si")si/\memory t si=panSem.Word(Yac si(n2w 96)) /\ memory t(Yac si(n2w 96))=panSem.Word(base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n si.
Proof.
intros D At Run;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yab _ _ _ D).
destruct(Yc0o start s YgX M Base(Yc0h _ _ D)eq_refl At)as(scratch&Sc&base&Hp&Low&Fit).
destruct(Yc0y start s YgX M Base eq_refl At)as(hp&Ptr&_&_&Align).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya4 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc0x HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(YbrE _ _ _ D))).
exists base;split;[exact Hp|].
exact(Yc0Z input start s t base scratch M At Hp Sc Low Fit Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity) (eq_trans(YajD _ _ _ _ At)(Yall guestAst _ s0 D))Run).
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
Import QN QT QJ QaI Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qax Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import Qfv Qdd QaS Qa2 QhC QtE Qbp Qcz QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaS Qac QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGb QaGv QMc QaGp QaGg QaGm QaGw.
Definition Yc3A(floor:word 64->N)(p:prog 64):=forall F(s t:state 64 F)hp ret,mapped s ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaK(floor hp)(globals t).
Lemma Yc3B mark p target floor:prefix_target mark[]p=Some target ->call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")5)(before_mark mark p)=true ->Yc3A floor target ->Yc3A floor p.
Proof.
intros Found Clean Quot F s t hp ret M H Fit E;destruct(Yg9 _ _ _ _ Found _ _ _ _ _(reached_root p s)E)as(b&last&Path&At&_&Run).
destruct(YfM _ _ _ _ _ Path)as(u&Cut&Data).
assert(Hb:Yn b hp)by(unfold Yn;rewrite<-(f_equal snd Data:globals u=globals b),(YbP _ _(YbL _ 5)_ Clean s u _(proj1 M)Cut);exact H).
pose proof(Quot F b last hp ret(path_mapped _ _ _ _ M At)Hb Fit Run)as Floor.
destruct(Ysm _ _ _ _ _ Path _ _ Run)as(v&Run2&Out);rewrite E in Run2;injection Run2 as<-;rewrite(f_equal snd Out:globals t=globals last);exact Floor.
Qed.
Definition Yc3C:=match Ybyy with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma Yc3D:Yc3A(fun hp=>w2n hp+136)YYi.
Proof.
intros F s t hp ret M H Fit E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&last&Args&Look&Call&Tail& ->).
assert(Fn:FLOOKUP Yi(strlit "decode_payload")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_payload,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yc02 en z hp val M H Fit Call)as Floor;pose proof(YI _ _ _ _ Call(M:mapped en))as Mz end.
lazymatch type of Tail with evaluate(_,?en)=_=>exact(Yql _(Ytj _)_(decoder_heap_sound _) (Seq Ybym Ybyn)eq_refl en last _ Mz Floor Tail Logic.I)end.
Qed.
Lemma Yc3E:Yc3A(fun hp=>w2n hp+136)Yc3C.
Proof. eapply(Yc3B(Yfu "pl")Yc3C YYi);[reflexivity|vm_compute;reflexivity|exact Yc3D]. Qed.
Definition Yc3F(hp:word 64):=w2n(Yac hp(n2w 96))+136.
Lemma Yc3G:Yc3A Yc3F Ybyy.
Proof.
intros F s t hp ret M H Fit E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&last&Args&Look&Call&Tail& ->).
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls sh|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w 96)val(proj1 M)eq_refl Call)as(p&Ptr&_&Cap& -> &_&G);pose proof(YI _ _ _ _ Call(M:mapped en))as Mz end.
change(Yn s p)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Hz:Yn z(Yac hp(n2w 96)))by(unfold Yn;rewrite G,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(_,?en)=_=>exact(Yc3E F en last(Yac hp(n2w 96))ret Mz Hz Cap Tail)end.
Qed.
Theorem Yc3H:Yc3A Yc3F(Yh guestFn_decode_stateless_input).
Proof. apply(Yc3B(Yfu "si")_ Ybyy);[reflexivity|vm_compute;reflexivity|exact Yc3G]. Qed.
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
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK Qdc QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaS QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaS Qac QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaGi Qa01 QaH2 QaGy QaH3 QMc QaHg QaGm.
Lemma Yc3I {F}(s t:state 64 F)f args ret:evaluate(panLang.Call None f args,s)=(Some(panSem.Return ret),t) ->exists vs b ls rt u,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return ret),u) /\globals t=globals u.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]u]eqn:Run;try destruct r;try discriminate E.
destruct(negb _)in E;[discriminate E|];injection E as -> <-;exists vs,b,ls,rt,u;repeat split;assumption||reflexivity.
Qed.
Import Qa1B.
Definition Yc3J(si:word 64):=N.max(w2n si+96) (Yc3F si).
Theorem Yc3K input(start s t:state 64 HostMemory)base ret:mapped start ->reached QG.entry_call start Y1p s ->Yn s base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(Y1p,s)=(Some(panSem.Return ret),t) ->let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in YaK(Yc3J si)(globals t).
Proof.
intros M R Hp Fit Al Oracle Host Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M R))as C.
destruct(Yr9 _ _ _ _ _ _ _ _ _ _ R E)as(vs&pc&ls&sh&val&z&last&Args&Look&Visit&Call&_&Cont&Body& ->).
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "input_blob")=Some([],(blob,Comb[One;One])))by(vm_compute;reflexivity).
rewrite C in Look;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
lazymatch type of Call with evaluate(_,?en)=_=>destruct(Ybz5 input base en z val C Hp Fit Al Oracle Host Dom Call)as(-> &Size&Hnew&Space&Limit&Snew)end.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Cb:code b=Yi)by exact(proj1(path_mapped _ _ _ _ M Cont)).
destruct(Yc3I _ _ _ _ _ Body)as(args&pc2&ls2&sh2&end_&Args2&Look2&Run&Mem).
assert(Actual:args=[ValWord base;ValWord(n2w(LENGTH input))])by(exact(f_equal(fun a=>match a with Some v=>v|None=>[]end)(eq_sym Args2))).
subst args.
assert(Enter:QJ.entry_call b(strlit "decode_stateless_input") [RField 0(loc "inp");RField 1(loc "inp")]pc2 ls2 sh2).
{ eexists;split;[exact Args2|];split;[exact Look2|].
intro Zero;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite Args2,Look2,Zero in Body;discriminate Body. }
assert(EndR:reached QG.entry_call start pc2(set_locals ls2(dec_clock b)))by(eapply reached_child;[exact Cont|eapply called_run;exact Enter]).
assert(DF:FLOOKUP Yi(strlit "decode_stateless_input")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_decode_stateless_input,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look2;rewrite Cb,DF in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as BP LS RT;subst pc2 ls2 sh2|discriminate Look2].
change(YaK(Yc3J(Yac base(n2w(LENGTH input)+n2w 8)%w)) (globals last));rewrite Mem.
lazymatch type of Run with evaluate(_,?entry)=_=>pose proof(Yc3H HostMemory entry end_ _ ret(path_mapped _ _ _ _ M EndR)Hnew Limit Run)as Floor end.
set(si:=Yac base(n2w(LENGTH input)+n2w 8)%w)in*.
destruct Floor as(hp&Ptr&Lo&Hi);exists hp;split;[exact Ptr|];split;[|exact Hi].
unfold Yc3J;apply N.max_lub;[|exact Lo].
pose proof(YaHU si 96 ltac:(change(w2n si<=2952790016)in Limit;change(dimword 64)with 18446744073709551616;lia))as Room.
unfold Yc3F in Lo;lia.
Qed.
End QaHh.
Module QaHi.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaD QaS QhC QtE QrZ QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaS Qac QaP.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 Qa39 QaH7 QaF2 Qkj Qlv QrZ QaH8 QaHC QaHD QaHB QaH9 QaHA Qah Qaw Qv3 Qpq QvI Qbo QaHh QaHg QaGm.
Theorem Yc3L input(start s t:state 64 HostMemory)base ret:mapped start ->reached QG.entry_call start(Yh guestFn_decode_host_input)s ->Yn s base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate((Yh guestFn_decode_host_input),s)=(Some(panSem.Return ret),t) ->YaK(Yc3J(Yac base(n2w(LENGTH input)+n2w 8)%w))(globals t).
Proof.
intros M R Hp Fit Align Oracle Host Dom E;pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct(YaE Yacm Y1p s t ret eq_refl E)as(a&Pre&Tail).
assert(Ra:reached QG.entry_call start Y1p a)by(eapply reached_child;[exact R|exact(seq_right_run _ _ _ _ Pre)]).
destruct(Yc0X(guestHostMemory input)s a Ms(conj Oracle Host)Pre)as(Oa&Ha).
destruct(evaluate_invariants _ _ _ _ Pre)as(_&Shared&_).
exact(Yc3K input start a t base ret M Ra ltac:(unfold Yn;rewrite(Yc0W s a _(proj1 Ms)Pre);exact Hp)Fit Align Oa Ha(eq_trans Shared Dom)Tail).
Qed.
Theorem Yc3M input(start s t:state 64 HostMemory)base:mapped start ->reached QG.entry_call start YgX s ->Yn s base ->w2n base<=w2n Yy ->aligned 3 base=true ->ffi_state_oracle(panSem.ffi s)=sourceOracle ->ffi_state_ffi_state(panSem.ffi s)=guestHostMemory input ->sh_memaddrs s=sharedDomain ->evaluate(YgX,s)=(None,t) ->YaK(Yc3J(Yac base(n2w(LENGTH input)+n2w 8)%w))(globals t).
Proof.
intros M Site Hp Fit Al O H Dom E;cbv zeta;pose proof(proj1(path_mapped _ _ _ _ M Site))as C.
unfold YgX in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:Run;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- assert(Entry:QJ.entry_call s(strlit "decode_host_input") []pc ls sh)by(exists[];repeat split;assumption||reflexivity).
lazymatch type of Run with evaluate(_,?en)=_=>assert(At:reached QG.entry_call start pc en)by(eapply reached_child;[exact Site|eapply called_run;exact Entry])end.
rewrite C in L;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Ybqt L)as ->.
lazymatch type of Run with evaluate(_,?en)=(Some(panSem.Return ?rv),_)=>pose proof(Yc3L input start en u base rv M At Hp Fit Al O H Dom Run)as Floor end.
destruct(negb _)in E;[discriminate E|];destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate E].
exact Floor.
- destruct(bool_decide _)in E;[|discriminate E];destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_&&_)%bool in E;[|discriminate E].
exfalso;eapply(Y9E Ya1a);[reflexivity|exact E].
Qed.
Theorem Yc3N input ctxt s0 k s t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YgX s ->evaluate(YgX,s)=(None,t) ->exists base,Yn s base/\ YaK(Yc3J(Yac base(n2w(LENGTH input)+n2w 8)%w))(globals t).
Proof.
intros D At Run;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Qaw.Yab _ _ _ D).
destruct(Yc0o start s YgX M Base(Yc0h _ _ D)eq_refl At)as(scratch&Sc&base&Hp&Low&Fit).
destruct(Yc0y start s YgX M Base eq_refl At)as(hp&Ptr&_&_&Align).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(Ffi:panSem.ffi s=panSem.ffi start).
{ destruct(Ya4 _ _ _ _ At)as[(Bad&_)|(p&a&Edge&Tail)];[discriminate Bad|];inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?en _ _=>exact(Yc0x HostMemory en s M Tail)end. }
assert(O:panSem.ffi s=sourceFfi input)by(exact(eq_trans Ffi(YbrE _ _ _ D))).
exists base;split;[exact Hp|].
exact(Yc3M input start s t base M At Hp Fit Align ltac:(rewrite O;reflexivity)ltac:(rewrite O;reflexivity) (eq_trans(YajD _ _ _ _ At)(Yall guestAst _ s0 D))Run).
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaD Qdd QaS Qfz QhC QtE QnV Qh8.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfC QaS QaP Qcm.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qbf Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGm QaH9 QaHA.
Definition Yc3O {F}(s:state 64 F):=exists scratch,FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) /\YaK(w2n scratch+32)(globals s).
Lemma Yc3P:forallb(entry_ok(strlit "ssz_len_chunk")Yc0d)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yc3Q {F}(s t:state 64 F):evaluate_decls s guestAst=Some t ->FLOOKUP(globals t)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)).
Proof. intro E;refine(Yc0g _ guestAst s t None _ E _ _);[intros w Bad;discriminate Bad|vm_compute;reflexivity]. Qed.
Theorem Yc3R {F}(s t:state 64 F)ret:mapped s ->Yc3O s ->evaluate(Yh guestFn_ssz_init,s)=(Some(panSem.Return ret),t) ->Yc3O t.
Proof.
intros M(old&S&hp&H&Gap&Fit)E.
change(evaluate(Seq Yc0b(Seq(Yl8(strlit "ssz_len_chunk")32)(Seq(Yl8(strlit "ssz_offs")64)Yc0c)),s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Yc0b,s))as[r a]eqn:Guard in E.
pose proof(YdA _(Yb2 2)Yc0b eq_refl s a r(proj1 M)Guard)as Data.
destruct r as[r|]in E,Guard,Data.
{ injection E as _<-;exists old;rewrite(f_equal snd Data:globals a=globals s);split;[exact S|exists hp;auto]. }
pose proof(YI _ _ _ _ Guard M)as Ma;destruct(YaE(Yl8(strlit "ssz_len_chunk")32)_ a t ret eq_refl E)as(b&First&E1).
destruct(Ytl a b _ 32 hp(proj1 Ma)ltac:(rewrite(f_equal snd Data:globals a=globals s);exact H)Fit eq_refl First)as(Room1&Hi1&_&G1).
pose proof(YI _ _ _ _ First Ma)as Mb.
set(tail:=Seq(Yl8(strlit "ssz_offs")64)Yc0c)in E1.
assert(Floor:YaK(w2n hp+32)(globals b))by(exists(Yac hp(n2w 32));split;[rewrite G1,!FLOOKUP_UPDATE;reflexivity|lia]).
exists hp;split.
- rewrite(Yap _ _ Yc3P(tail,b) (proj1 Mb)eq_refl _ _ E1);change(FLOOKUP(globals b)(strlit "ssz_len_chunk")=Some(ValWord hp));rewrite G1,FLOOKUP_UPDATE;reflexivity.
- exact(Yql _(Ytj _)YM4(YbJD _)tail eq_refl b t _ Mb Floor E1 Logic.I).
Qed.
End QaHj.
Module QaHk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Qaz.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qf1.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaN Qva Qav Qbo QlJ Qlq QG Qke Qaq.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import Qaq Qav Qad.
Import alignment.
Import QlJ Qak QoF Qfm QaHB QaHj.
Example length_path_checks:forallb(entry_ok(strlit "ssz_len_chunk")Yc0k)(functions guestAst)=true/\ forallb(entry_ok(strlit "ssz_len_chunk")Yc0m)(functions guestAst)=true/\ keeps_key(strlit "ssz_len_chunk")Yc0m Yc0j=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Yc3S {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0)) ->decode_mark p=true ->reached QG.entry_call s p u ->Yc3O u.
Proof.
intros M Base Initial Mark Path;destruct(Ya4 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate Mark|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail;lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Yc0n Ygu _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mem)C)as Ca.
destruct(Yc0n Yne _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sha)Ca)as Cb.
destruct(Yc0n YnI _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Sponge)Cb)as Cc.
destruct(Yc0n Yc0i Yc0j c u p Cc eq_refl Mark T3)as(d&SSZ&T4).
destruct workspace_path_checks as(_&_&_&_&Ex&NoInit&Marks&Pure);destruct length_path_checks as(Pre&Post&PostSafe).
assert(Zero:FLOOKUP(globals c)(strlit "ssz_len_chunk")=Some(ValWord(n2w 0))).
{ pose proof(Yap _ _ Pre(YnI,b)Cb eq_refl _ _ Sponge)as Z3.
pose proof(Yap _ _ Pre(Yne,a)Ca eq_refl _ _ Sha)as Z2.
pose proof(Yap _ _ Pre(Ygu,entry)C eq_refl _ _ Mem)as Z1.
exact(eq_trans Z3(eq_trans Z2(eq_trans Z1 Initial))). }
destruct(Ybwq entry a b c M Base Mem Sha Sponge)as(hp&Hp&Lo&Hi).
assert(Old:Yc3O c)by(exists(n2w 0);split;[exact Zero|exists hp;split;[exact Hp|change(32<=w2n hp<=w2n Yy);change(2701132496<=w2n hp)in Lo;lia]]).
destruct(YbM _ _ _ _ _ SSZ Logic.I)as(vs2&pc&ls2&sh2&rv&z&Args2&Look&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "ssz_init")=Some([],(Yh guestFn_ssz_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cc Fn Look)as ->.
assert(Mc:mapped c)by(exact(YI _ _ _ _ Sponge(YI _ _ _ _ Sha(YI _ _ _ _ Mem M)))).
destruct(Yc3R(set_locals ls2(dec_clock c))z rv Mc Old Run)as(scratch&Sc&Floor).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cc)as Cz.
set(d:=set_locals(locals c)z)in T4.
exists scratch;split;[rewrite(proj2(Yaj _ _ Post Yc0j d p u Cz PostSafe T4));exact Sc|].
refine(YnV Yc0j d(w2n scratch+32)Cz _ decode_mark Ex Marks Pure Floor p u T4 Mark).
intros q y args Visit Here;pose proof(YaS _ _(proj1 permanent_sponge_checks)Yc0j d q y Cz NoInit Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qph Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaD QhC QtE QnV Qaz Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QeT QaY QhT QU.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QeT.
Import alignment.
Definition Yc3T(len:exp 64):prog 64:=Seq(discard "memzero"[loc "out";panLang.Const(n2w 32)]) (Seq(discard "memcpy"[loc "out";loc "p";len])(panLang.Return(panLang.Const(n2w 0)))).
Lemma Yc3U {F}(s t:state 64 F)len n dst ret:code s=Yi ->Ya s(strlit "out")dst ->n<=32 ->w2n dst+32<=dimword 64 -> (forall u:state 64 F,locals u=locals s ->eval u len=Some(ValWord(n2w n))) ->evaluate(Yc3T len,s)=(Some(panSem.Return ret),t) ->YdS s t(w2n dst)32.
Proof.
intros C Out Small Fit Len E;unfold Yc3T in E.
destruct(YaE(discard "memzero"[loc "out";panLang.Const(n2w 32)])_ _ _ _ eq_refl E)as(u&Clear&Tail).
destruct(YaE(discard "memcpy"[loc "out";loc "p";len])_ _ _ _ eq_refl Tail)as(z&Copy&Ret).
rewrite(YpX _ _ _ Ret).
destruct(YQd s u(loc "out") (panLang.Const(n2w 32))dst 32 C Out eq_refl ltac:(vm_compute;reflexivity)Fit Clear)as(L&_&W).
assert(O:Ya u(strlit "out")dst)by(unfold Ya;rewrite L;exact Out).
pose proof(QeT.copy_call_range u z(loc "out") (loc "p")len dst n(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)O(Len u L)ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Copy)as W2.
intros a Sep;change(memory z a=memory s a);rewrite(W2 a)by lia;exact(W a Sep).
Qed.
Theorem Yc3V {F}(s t:state 64 F)dst ret:code s=Yi ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->evaluate(Yh guestFn_htr_u64_at,s)=(Some(panSem.Return ret),t) ->YdS s t(w2n dst)32.
Proof. intros C O Fit E;exact(Yc3U s t(panLang.Const(n2w 8))8 dst ret C O ltac:(lia)Fit(fun _ _=>eq_refl)E). Qed.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qaa Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaZ Qaa QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Qaa Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh Qrd.
Import alignment.
Fixpoint byte_output_check key width(p:prog 64):bool:=match p with|Dec k _ _ b=>bool_decide(k<>key) &&byte_output_check key width b|Assign Local k _=>bool_decide(k<>key) |Seq a b=>byte_output_check key width a&&byte_output_check key width b|StoreByte a _=>match Yzh key a with Some off=>off<? width|None=>false end|panLang.Return _=>true|_=>false end.
Lemma Yc3W {F} key width p:byte_output_check key width p=true ->forall(s t:state 64 F)out r a,Ya s key out ->w2n out+width<=dimword 64 -> (w2n a+8<=w2n out \/w2n out+width<=w2n a) ->evaluate(p,s)=(r,t) ->memory t a=memory s a/\(r=None ->Ya t key out).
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
- destruct(Yzh key e)as[off|]eqn:A;[|discriminate Ch];apply N.ltb_lt in Ch.
rewrite(YaeB _ _ _ _ _ A K)in E;destruct(eval st e0)as[[[w]| | ]|];try solve[injection E as<- <-;auto].
cbn[ValWord]in E;unfold mem_store_byte in E;destruct(memory st(byte_align _));destruct(classical_dec _);injection E as<- <-;split;try solve[auto];try reflexivity.
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|];[|reflexivity].
exfalso;subst a;unfold byte_align in Sep;rewrite w2n_align,Yo in Sep by lia;change((w2n out+off)/8*8+8<=w2n out \/w2n out+width<=(w2n out+off)/8*8)in Sep;lia.
- apply andb_true_iff in Ch as(A&B);destruct(evaluate(p1,st))as[o u]eqn:P.
destruct(IHp1 A _ _ _ o a K Room Sep P)as(M&W);destruct o;[injection E as<- <-;auto|].
destruct(IHp2 B _ _ _ r a(W eq_refl)Room Sep E)as(N&H);split;[congruence|exact H].
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;split;try reflexivity;congruence.
Qed.
Example sha_pair_output_check:byte_output_check(strlit "out")32(Yh guestFn_sha256_pair)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Yc3X {F}(s t:state 64 F)out r:Ya s(strlit "out")out ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_sha256_pair,s)=(r,t) ->YdS s t(w2n out)32.
Proof. intros O Room E a Sep;exact(proj1(Yc3W _ _ _ sha_pair_output_check s t out r a O Room Sep E)). Qed.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QrZ QnV Qaz Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaY QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QrZ QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh.
Import alignment.
Import QaHl QaHm.
Definition chunk_guard:=Cmp NotLower(panLang.Const(n2w 32))(loc "n").
Definition Yc3Y:=match Yh guestFn_htr_bytes_vector with Seq _ q=>q|_=>panLang.Skip end.
Lemma Yc3Z {F}(s t:state 64 F)n out ret:code s=Yi ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=32 ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_htr_bytes_vector,s)=(Some(panSem.Return ret),t) ->YdS s t(w2n out)32.
Proof.
intros C O Nw Small Room E.
change(evaluate(Seq(If chunk_guard(Yc3T(loc "n"))panLang.Skip)Yc3Y,s)=(Some(panSem.Return ret),t))in E.
assert(Test:eval s chunk_guard=Some(ValWord(n2w 1))).
{ cbn[chunk_guard eval loc];rewrite Nw;cbn[ValWord word_cmp];rewrite word_lo_w2n.
change(w2n(n2w 32:word 64))with 32;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
assert(B:(32<? n)=false)by(apply N.ltb_ge;lia);rewrite B;reflexivity. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite Test in E;change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(evaluate(Yc3T(loc "n"),s))as[[r|]u]eqn:P;[injection E as -> <-|exfalso;exact(Y9E(Yc3T(loc "n"))eq_refl s u P)].
refine(Yc3U s u(loc "n")n out ret C O Small Room _ P).
intros x L;change(Ya x(strlit "n")(n2w n));unfold Ya;rewrite L;exact Nw.
Qed.
Lemma Yc3a {F}(s t:state 64 F)lhs rhs dst out:code s=Yi ->eval s dst=Some(ValWord out) ->w2n out+32<=dimword 64 ->evaluate(discard "sha256_pair"[lhs;rhs;dst],s)=(None,t) ->YdS s t(w2n out)32.
Proof.
intros C O Room E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O in Args;destruct(eval s lhs), (eval s rhs);try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "sha256_pair")=Some([(strlit "input_a",One);(strlit "input_b",One);(strlit "out",One)],(Yh guestFn_sha256_pair,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>refine(Yc3X st z out _ _ Room Run)end.
unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qaa Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaD QhC QtE QnV Qaz Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP Qaa QU.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Qaa Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh.
Import alignment.
Import asm.
Import QaHl QaHm.
Definition Yc3b f dst value:prog 64:=panLang.Call(Some(None,None))f[dst;value].
Definition Yc3c(key:mlstring)(width:N)(p:prog 64):=forall F(s t:state 64 F)dst ret,code s=Yi ->Ya s key dst ->w2n dst+width<=dimword 64 ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YdS s t(w2n dst)width.
Lemma Yc3d f key param width body:FLOOKUP Yi f=Some([(key,One);(param,One)],(body,One)) ->key<>param ->Yc3c key width body ->forall F(s t:state 64 F)dst value base,code s=Yi ->eval s dst=Some(ValWord base) ->w2n base+width<=dimword 64 ->evaluate(Yc3b f dst value,s)=(None,t) ->locals t=locals s/\YdS s t(w2n base)width.
Proof.
intros Fn Dist Writer F s t dst value base C D Room E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&ret&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args;destruct(eval s value);[injection Args as<-|discriminate Args].
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
split;[reflexivity|];lazymatch type of Run with evaluate(_,?en)=_=>refine(Writer F en z base ret C _ Room Run)end.
unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn[List.rev List.app ALOOKUP];destruct(decide _);[congruence|];destruct(decide _);congruence.
Qed.
Lemma Yc3e:Yc3c(strlit "p")4(Yh guestFn_st_le32).
Proof.
intros F s t base ret C D Room E a Sep;apply(proj1(Yc3W(strlit "p")4(Yh guestFn_st_le32)ltac:(vm_compute;reflexivity)s t base _ a D Room Sep E)).
Qed.
Definition Yc3f dst value:=Yc3b(strlit "st_le32")dst value.
Example little_word_decl:FLOOKUP Yi(strlit "st_le32")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_le32,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Yc3g:Yc3c(strlit "p")8(Yh guestFn_st_le64).
Proof.
intros F s t base ret C D Room E.
lazymatch type of E with evaluate(_,s)=_=>change(evaluate(Seq(Yc3f(loc "p")(loc "v")) (Seq(Yc3f(increment(strlit "p")(n2w 4))(panLang.Shift ast.Lsr(loc "v")(panLang.Const(n2w 32)))) (panLang.Return(panLang.Const(n2w 0)))),s)=(Some(panSem.Return ret),t))in E end.
destruct(YaE(Yc3f _ _)_ _ _ _ eq_refl E)as(u&Lo&Tail).
destruct(YaE(Yc3f _ _)_ _ _ _ eq_refl Tail)as(z&Hi&Ret).
pose proof(Yc3d _ _ _ _ _ little_word_decl ltac:(discriminate)Yc3e)as W.
destruct(W F s u(loc "p")_ base C D ltac:(lia)Lo)as(L&Low).
assert(P:Ya u(strlit "p")base)by(unfold Ya;rewrite L;exact D).
assert(Plus:w2n(base+n2w 4)%w=w2n base+4)by(apply Yo;lia).
destruct(W F u z(increment(strlit "p")(n2w 4))_(base+n2w 4)%w(eq_trans(evaluate_code_invariant _ _ _ _ Lo)C) (Ybh _ _ _ _ P)ltac:(rewrite Plus;lia)Hi)as(_&High).
rewrite(YpX _ _ _ Ret);intros a Sep;change(memory z a=memory s a);rewrite(High a)by(rewrite Plus;lia);apply Low;lia.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qph Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaD QhC QtE QnV Qaz Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaY QU.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh.
Import alignment.
Import QaHl QaHm QaHn QaHo.
Definition Yc3h:exp 64:=Var Global(strlit "ssz_len_chunk").
Definition Yc3i:=YGo Yc3h(panLang.Const(n2w 32)).
Definition store_length:=Yc3b(strlit "st_le64")Yc3h(loc "len").
Definition Yc3j:=discard "sha256_pair"[loc "root";Yc3h;loc "out"].
Theorem Yc3k {F}(s t:state 64 F)scratch out ret:code s=Yi ->FLOOKUP(globals s)(strlit "ssz_len_chunk")=Some(ValWord scratch) ->Ya s(strlit "out")out ->w2n scratch+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_mix_in_length,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n scratch \/w2n scratch+32<=w2n a) -> (w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C Sc O Fit Room E;change(evaluate(Seq Yc3i(Seq store_length(Seq Yc3j(panLang.Return(panLang.Const(n2w 0))))),s)=(Some(panSem.Return ret),t))in E.
destruct(YaE Yc3i _ _ _ _ eq_refl E)as(u&Clear&Tail).
destruct(YaE store_length _ _ _ _ eq_refl Tail)as(v&Store&Last).
destruct(YaE Yc3j _ _ _ _ eq_refl Last)as(z&Hash&Ret).
destruct(YQd s u Yc3h(panLang.Const(n2w 32))scratch 32 C Sc eq_refl ltac:(vm_compute;reflexivity)Fit Clear)as(Lu&Gu&Wu).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)as Cu.
assert(Fn:FLOOKUP Yi(strlit "st_le64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_le64,One)))by(vm_compute;reflexivity).
assert(Su:eval u Yc3h=Some(ValWord scratch))by(change(FLOOKUP(globals u)(strlit "ssz_len_chunk")=Some(ValWord scratch));rewrite Gu;exact Sc).
destruct(Yc3d _ _ _ _ _ Fn ltac:(discriminate)Yc3g F u v Yc3h(loc "len")scratch Cu Su ltac:(lia)Store)as(Lv&Wv).
assert(Ov:Ya v(strlit "out")out)by(unfold Ya;rewrite Lv,Lu;exact O).
pose proof(Yc3a v z(loc "root")Yc3h(loc "out")out(eq_trans(evaluate_code_invariant _ _ _ _ Store)Cu)Ov Room Hash)as Wz.
rewrite(YpX _ _ _ Ret);intros a S D;change(memory z a=memory s a);rewrite(Wz a D),(Wv a)by lia;exact(Wu a S).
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qaa Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qaz Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QdM QfC QhI QaP QaY QaZ Qaa QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import QhI Qaa Q4L Q3t QdM Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh.
Import alignment.
Import QaHl QaHm QaHn QaFA.
Lemma Yc3l {F}(P:state 64 F->Prop)g body:ordinary_with_bytes body=true -> (forall s t w,P s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->evaluate(body,dec_clock s)=(None,t) ->P t) ->forall s t,P s ->evaluate(While g body,s)=(None,t) ->P t.
Proof.
intros Safe Step s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t Inv E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb _)eqn:On in E;[|injection E as<-;exact Inv].
assert(Nz:w<>n2w 0)by(intro Eq;subst;discriminate On).
destruct(clock s=?0)eqn:T;[discriminate E|apply N.eqb_neq in T].
destruct(evaluate(body,dec_clock s))as[[r|]u]eqn:B in E.
- pose proof(YfQ body Safe _ _ _ B)as Bad;destruct r;try discriminate;contradiction.
- pose proof(evaluate_clock _ _ _ _ B)as Time;change(clock u<=clock s-1)in Time.
exact(IH(clock u)ltac:(lia)u eq_refl t(Step s u w Inv G Nz B)E).
Qed.
Definition Yc3m k:=indexed_address(strlit "buf")(strlit "j")k.
Definition Yc3n:=Op Add[loc "buf";Panop Mul[loc "j";panLang.Const(n2w 64)];panLang.Const(n2w 32)].
Definition Yc3o:=discard "sha256_pair"[Yc3m 64;Yc3n;Yc3m 32].
Definition Yc3p:prog 64:=Assign Local(strlit "j")(increment(strlit "j")(n2w 1)).
Definition Yc3q:=While(Cmp Less(loc "j")(loc "half"))(Seq Yc3o Yc3p).
Theorem Yc3r {F}(s t:state 64 F)buf half size:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "j")(n2w 0) ->Ya s(strlit "half")(n2w half) ->half<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->evaluate(Yc3q,s)=(None,t) ->YdS s t(w2n buf)(size*32).
Proof.
intros C Buf J Half Small Cap Room E a Sep.
set(P:=fun u:state 64 F=>code u=Yi/\Ya u(strlit "buf")buf/\Ya u(strlit "half")(n2w half) /\ memory u a=memory s a/\exists i,i<=half/\Ya u(strlit "j")(n2w i)).
assert(Init:P s)by(unfold P;split;[exact C|];split;[exact Buf|];split;[exact Half|];split;[reflexivity|exists 0;split;[lia|exact J]]).
assert(R:P t).
{ refine(Yc3l P(Cmp Less(loc "j")(loc "half")) (Seq Yc3o Yc3p)eq_refl _ s t Init E).
intros st u w(Code&B&H&Cell&i&I&Ji)G Nz Step.
assert(Bi:w2n(n2w i:word 64)=i)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia]).
assert(Bh:w2n(n2w half:word 64)=half)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia]).
pose proof(Ybri st _ _ _ _ _ Ji H ltac:(rewrite Bi;change(INT_MIN 64)with 9223372036854775808;change(2^58)with 288230376151711744 in Cap;lia)ltac:(rewrite Bh;change(INT_MIN 64)with 9223372036854775808;change(2^58)with 288230376151711744 in Cap;lia)G Nz)as Less;rewrite Bi,Bh in Less.
destruct(Ya1 _ _ _ _ Step)as(z&Hash&Inc).
assert(D:eval(dec_clock st)(Yc3m 32)=Some(ValWord(buf+n2w(i*32))%w)).
{ unfold Yc3m;rewrite(Yvc(dec_clock st)_ _ _ _ 32 B Ji);unfold YgW;rewrite word_mul_n2w;reflexivity. }
assert(Offset:w2n(buf+n2w(i*32))%w=w2n buf+i*32)by(apply Yo;lia).
pose proof(Yc3a(dec_clock st)z _ _ _ _ Code D ltac:(rewrite Offset;lia)Hash)as W.
destruct(YbM _ _ _ _ _ Hash Logic.I)as(vs&pc&ls&sh&ret&mid&Args&Look&Run&_&Eq).
assert(L:locals z=locals st)by(rewrite Eq;reflexivity).
assert(Jz:Ya z(strlit "j")(n2w i))by(unfold Ya;rewrite L;exact Ji).
rewrite evaluate_eqn in Inc;cbn[Yc3p evaluate_body]in Inc;rewrite(Ybh z _ _(n2w 1)Jz),word_add_n2w in Inc.
destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-|discriminate Inc].
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Code)|];split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact B|].
split;[unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE,L;exact H|].
split;[exact(eq_trans(W a ltac:(rewrite Offset;lia))Cell)|exists(i+1);split;[lia|unfold Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity]]. }
exact(proj1(proj2(proj2(proj2 R)))).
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX QaO Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qbc Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaZ QU.
Import asm.
Import QaB Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh.
Import alignment.
Import QaHl QaHm QaHn QaHq.
Definition Yc3s:exp 64:=panLang.Shift ast.Lsr(loc "cur")(panLang.Const(n2w 1)).
Definition Yc3t:prog 64:=Assign Local(strlit "cur")(loc "half").
Definition Yc3u:=Dec(strlit "half")One Yc3s(Dec(strlit "j")One(panLang.Const(n2w 0))(Seq Yc3q Yc3t)).
Definition Yc3v:=While(Cmp Less(panLang.Const(n2w 1))(loc "cur"))Yc3u.
Lemma Yc3w {F}(s:state 64 F)n:Ya s(strlit "cur")(n2w n) ->n<dimword 64 ->eval s Yc3s=Some(ValWord(n2w(n/2))).
Proof.
intros Nw Small;cbn[Yc3s eval loc];rewrite Nw.
change(Some(ValWord(word_lsr(n2w n:word 64)1))=Some(ValWord(n2w(n/2)))).
rewrite word_lsr_n2w_div,w2n_n2w,N.mod_small by exact Small;reflexivity.
Qed.
Lemma Yc3x {F}(s t:state 64 F)buf n size:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "cur")(n2w n) ->n<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->evaluate(Yc3u,s)=(None,t) ->Ya t(strlit "cur")(n2w(n/2)) /\YdS s t(w2n buf)(size*32).
Proof.
intros C Buf Nw Small Cap Room E;destruct(YdV _ _ _ _ _ _ E)as(val&fin&V&Body& ->).
rewrite(Yc3w s n Nw ltac:(change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia))in V;injection V as<-.
destruct(YdV _ _ _ _ _ _ Body)as(val&z& [= <-] &SeqRun& ->).
destruct(Ya1 _ _ _ _ SeqRun)as(mid&Inner&Inc).
lazymatch type of Inner with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Half:Ya b(strlit "half")(n2w(n/2)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(B:Ya b(strlit "buf")buf)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Buf).
assert(J:Ya b(strlit "j")(n2w 0))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yc3r b mid buf(n/2)size C B J Half ltac:(lia)Cap Room Inner)as Mem.
assert(Hm:Ya mid(strlit "half")(n2w(n/2)))by(unfold Ya;rewrite(Ybf(strlit "half")Yc3q eq_refl _ _ _ Inner Logic.I);exact Half).
rewrite evaluate_eqn in Inc;cbn[Yc3t evaluate_body eval loc]in Inc;rewrite Hm in Inc;destruct(is_valid_value _ _ _ _)in Inc;[injection Inc as<-|discriminate Inc].
split;[apply Ycw;[discriminate|];apply Ycw;[discriminate|];apply YaT|exact Mem].
Qed.
Theorem Yc3y {F}(s t:state 64 F)buf n size:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "cur")(n2w n) ->n<=size ->size<=2^58 ->w2n buf+size*32<=dimword 64 ->evaluate(Yc3v,s)=(None,t) ->YdS s t(w2n buf)(size*32).
Proof.
intros C Buf Nw Small Cap Room E a Sep.
set(P:=fun x:state 64 F=>code x=Yi/\Ya x(strlit "buf")buf/\ memory x a=memory s a/\ exists i,i<=size/\Ya x(strlit "cur")(n2w i)).
assert(Init:P s)by(unfold P;repeat split;try assumption;exists n;auto).
assert(End:P t).
{ refine(Yc3l P _ Yc3u eq_refl _ s t Init E).
intros x z w(Code&B&Mem&i&I&Curr)_ _ Run.
destruct(Yc3x(dec_clock x)z buf i size Code B Curr I Cap Room Run)as(K&W).
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)|].
split;[unfold Ya;rewrite(Ybf(strlit "buf")Yc3u eq_refl _ _ _ Run Logic.I);exact B|].
split;[exact(eq_trans(W a Sep)Mem)|exists(i/2);split;[lia|exact K]]. }
exact(proj1(proj2(proj2 End))).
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX QaO Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaD QhC QtE QnV Qaz Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QdM QfC QaP QeT QaY QaZ QhT QU.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t QdM Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QeT.
Import alignment.
Import QaHl QaHm QaHn QaHq.
Definition Yc3z:exp 64:=Op Add[Var Global(strlit "zero_hashes");Panop Mul[loc "d";panLang.Const(n2w 32)]].
Definition Yc40:=discard "sha256_pair"[loc "buf";Yc3z;loc "buf"].
Definition Yc41:prog 64:=Assign Local(strlit "d")(increment(strlit "d")(n2w 1)).
Definition extend_loop:=While(Cmp Less(loc "d")(loc "target"))(Seq Yc40 Yc41).
Lemma Yc42 {F}(s t:state 64 F)buf:code s=Yi ->Ya s(strlit "buf")buf ->w2n buf+32<=dimword 64 ->evaluate(extend_loop,s)=(None,t) ->YdS s t(w2n buf)32.
Proof.
intros C Buf Fit E a Sep;set(P:=fun x:state 64 F=>code x=Yi/\Ya x(strlit "buf")buf/\memory x a=memory s a).
assert(R:P t).
{ refine(Yc3l P _(Seq Yc40 Yc41)eq_refl _ s t(conj C(conj Buf eq_refl))E).
intros x u w(Code&B&M)_ _ Run;destruct(Ya1 _ _ _ _ Run)as(z&Hash&D).
pose proof(Yc3a(dec_clock x)z(loc "buf")Yc3z(loc "buf")buf Code B Fit Hash)as W.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)Code)|].
split;[unfold Ya;rewrite(Ybf(strlit "buf") (Seq Yc40 Yc41)eq_refl _ _ _ Run Logic.I);exact B|].
rewrite evaluate_eqn in D;cbn[Yc41 evaluate_body]in D;destruct(eval z _);[destruct(is_valid_value _ _ _ _)|];try discriminate D;injection D as<-.
exact(eq_trans(W a Sep)M). }
exact(proj2(proj2 R)).
Qed.
Definition Yc43:=discard "memcpy"[loc "out";loc "buf";panLang.Const(n2w 32)].
Definition Yc44:=discard "heap_release"[loc "mark"].
Definition Yc45:=Seq extend_loop(Seq Yc43(Seq Yc44(panLang.Return(panLang.Const(n2w 0))))).
Theorem Yc46 {F}(s t:state 64 F)buf out ret:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "out")out ->w2n buf+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yc45,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n buf \/w2n buf+32<=w2n a) -> (w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B O Fit Room E;destruct(YdE extend_loop _ _ _ _(fun x z v X=>YfQ extend_loop eq_refl x z _ X)E)as(u&Loop&Body).
destruct(YaE Yc43 _ _ _ _ eq_refl Body)as(v&Copy&Rest).
destruct(YaE Yc44 _ _ _ _ eq_refl Rest)as(z&Rel&R).
pose proof(Yc42 s u buf C B Fit Loop)as W.
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite(Ybf(strlit "out")extend_loop eq_refl _ _ _ Loop Logic.I);exact O).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C)as Cu.
pose proof(QeT.copy_call_range u v(loc "out")(loc "buf")(panLang.Const(n2w 32))out 32 Cu Ou eq_refl ltac:(vm_compute;reflexivity)Room Copy)as V.
destruct(YbM _ _ _ _ _ Rel Logic.I)as(vs&pc&ls&sh&rv&mid&Args&L&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cu)in L;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn L)as ->.
destruct(YaE(Assign Global(strlit "heap_ptr")(loc "m"))_ _ _ _ eq_refl Run)as(last&StorePtr&End).
rewrite(YpX _ _ _ End)in R;rewrite(YpX _ _ _ R).
rewrite evaluate_eqn in StorePtr;cbn[evaluate_body]in StorePtr;destruct(eval _ _)in StorePtr;[destruct(is_valid_value _ _ _ _)in StorePtr|];try discriminate StorePtr;injection StorePtr as<-.
intros a S D;change(memory v a=memory s a);rewrite(V a D);exact(W a S).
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qax Qa6 Qad Qph Qaa Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaD Qa1 QhC QtE QnV Qaz Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QeT QaY QhT Qaa QU.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Qaa Q4L Q3t Q6z Qa1 QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QeT.
Import alignment.
Import QaHl QaHm Ql4.
Definition Yc47:exp 64:=panLang.Shift ast.Lsr(increment(strlit "n")(n2w 31))(panLang.Const(n2w 5)).
Definition Yc48:exp 64:=Panop Mul[loc "count";panLang.Const(n2w 32)].
Definition Yc49:=discard "memcpy"[loc "buf";loc "p";loc "n"].
Definition Yc4A:=YGo(Op Add[loc "buf";loc "n"])(Op Sub[Yc48;loc "n"]).
Definition Yc4B:prog 64:=panLang.Return(panLang.RStruct[loc "buf";loc "count"]).
Lemma Yc4C {F}(s:state 64 F)n:Ya s(strlit "n")(n2w n) ->n+31<dimword 64 ->eval s Yc47=Some(ValWord(n2w((n+31)/32))).
Proof.
intros Nw Fit;cbn[Yc47 eval increment extra.OPT_MMAP];rewrite Nw.
change(Some(ValWord(word_lsr((n2w n:word 64)+n2w 31)%w 5))=Some(ValWord(n2w((n+31)/32)))).
rewrite word_add_n2w,word_lsr_n2w_div,w2n_n2w,N.mod_small by lia;reflexivity.
Qed.
Lemma Yc4D {F}(s:state 64 F)count:Ya s(strlit "count")(n2w count) ->eval s Yc48=Some(ValWord(n2w(count*32))).
Proof. intro Count;cbn[Yc48 eval loc extra.OPT_MMAP];rewrite Count;change(Some(ValWord((n2w count:word 64)*n2w 32)%w)=Some(ValWord(n2w(count*32))));rewrite word_mul_n2w;reflexivity. Qed.
Definition Yc4E:=Seq Yc49(Seq Yc4A Yc4B).
Lemma Yc4F {F}(s t:state 64 F)buf n count ret:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "count")(n2w count) ->n<=count*32 ->count*32+32<dimword 64 ->w2n buf+count*32<dimword 64 ->evaluate(Yc4E,s)=(Some(panSem.Return ret),t) ->ret=panSem.RStruct[ValWord buf;ValWord(n2w count)] /\YdS s t(w2n buf)(count*32).
Proof.
intros C Buf Nw Count Low Fit Room E;destruct(YaE Yc49 _ _ _ _ eq_refl E)as(u&Copy&Rest).
destruct(YaE Yc4A _ _ _ _ eq_refl Rest)as(z&Pad&R).
pose proof(QeT.copy_call_range s u(loc "buf")(loc "p")(loc "n")buf n C Buf Nw ltac:(lia)ltac:(lia)Copy)as W.
destruct(YbM _ _ _ _ _ Copy Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&Run&_&Eq).
assert(L:locals u=locals s)by(rewrite Eq;reflexivity).
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite L;exact Buf).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold Ya;rewrite L;exact Nw).
assert(Ku:Ya u(strlit "count")(n2w count))by(unfold Ya;rewrite L;exact Count).
assert(Addr:eval u(Op Add[loc "buf";loc "n"])=Some(ValWord(buf+n2w n)%w))by(exact(Y4M u "buf" "n" buf(n2w n)Bu Nu)).
assert(Size:eval u(Op Sub[Yc48;loc "n"])=Some(ValWord(n2w(count*32-n)))).
{ cbn[eval extra.OPT_MMAP loc];rewrite(Yc4D u count Ku),Nu;rewrite n2w_sub by exact Low;reflexivity. }
assert(End:w2n(buf+n2w n)%w=w2n buf+n)by(apply Yo;lia).
destruct(YQd u z _ _(buf+n2w n)%w(count*32-n) (eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)Addr Size ltac:(lia)ltac:(rewrite End;lia)Pad)as(Lz&_&P).
assert(Bz:Ya z(strlit "buf")buf)by(unfold Ya;rewrite Lz;exact Bu).
assert(Kz:Ya z(strlit "count")(n2w count))by(unfold Ya;rewrite Lz;exact Ku).
rewrite evaluate_eqn in R;cbn[Yc4B evaluate_body eval loc extra.OPT_MMAP]in R;rewrite Bz,Kz in R.
injection R as<- <-.
split;[reflexivity|];intros a Sep;change(memory z a=memory s a);rewrite(P a)by(rewrite End;lia);apply W;lia.
Qed.
Theorem Yc4G {F}(s t:state 64 F)hp n ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")(n2w n) ->n+63<dimword 64 ->evaluate(Yh guestFn_pack_bytes,s)=(Some(panSem.Return ret),t) ->let count:=(n+31)/32 in ret=panSem.RStruct[ValWord hp;ValWord(n2w count)] /\ w2n hp+count*32<=w2n(Yac hp(n2w(count*32))) /\w2n(Yac hp(n2w(count*32)))<=w2n Yy/\ YdS s t(w2n hp)(count*32).
Proof.
intros C H Fit Nw Small E;set(count:=(n+31)/32);cbv zeta;fold count.
change(evaluate(Dec(strlit "count")One Yc47(DecCall(strlit "buf")One(strlit "alloc")[Yc48]Yc4E),s)=(Some(panSem.Return ret),t))in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin&V&Body& ->).
rewrite(Yc4C s n Nw ltac:(lia))in V;injection V as<-;fold count in Body|-*.
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Count:Ya b(strlit "count")(n2w count))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&z&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Yc4D b count Count)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(C:code b=Yi),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w(count*32))val C eq_refl Call)as(p&Hp&Room&Ceiling& -> &Mem&_)end.
change(Yn s p)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Round:n<=count*32<=n+31)by(unfold count;lia).
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by lia.
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x)in*end.
assert(Bu:Ya u(strlit "buf")hp)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nw).
assert(Ku:Ya u(strlit "count")(n2w count))by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(w2n_lt(Yac hp(n2w(count*32))))as Limit.
destruct(Yc4F u last hp n count ret(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Bu Nu Ku ltac:(lia)ltac:(lia)ltac:(lia)Tail)as(R&W).
split;[exact R|];split;[exact Room|];split;[exact Ceiling|];intros a Sep;change(memory last a=memory s a);rewrite(W a Sep);exact(f_equal(fun m=>m a)Mem).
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX QaO Qa3 Qa6 Qph Qaa Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaD Qa1 QhC QtE QnV Qaz Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QdM QfC QhI QaP QeT QaY QhT Qaa QU.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import QhI Qaa Q4L Q3t QdM Q6z Qa1 QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QeT.
Import alignment.
Import QaHl QaHm QaHn QaHq QaHr QaHs QaHt.
Definition Yc4H:=Dec(strlit "d")One(loc "dn")Yc45.
Definition Yc4I:=Dec(strlit "cur")One(loc "size")(Seq Yc3v Yc4H).
Lemma Yc4J {F}(s t:state 64 F)buf out size ret:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "size")(n2w size) ->Ya s(strlit "out")out ->1<=size<=2^58 ->w2n buf+size*32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yc4I,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n buf \/w2n buf+size*32<=w2n a) -> (w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B Sz O Cap Fit Room E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&fin&Val&Both& ->).
change(FLOOKUP(locals s)(strlit "size")=Some val)in Val;unfold Ya in Sz;rewrite Sz in Val;injection Val as<-.
destruct(YdE Yc3v _ _ _ _(fun x z v X=>YfQ Yc3v eq_refl x z _ X)Both)as(u&Loop&Finish).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Bb:Ya b(strlit "buf")buf)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact B).
assert(Ob:Ya b(strlit "out")out)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(Cur:Ya b(strlit "cur")(n2w size))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Yc3y b u buf size size C Bb Cur ltac:(lia)ltac:(lia)Fit Loop)as W.
destruct(returned_decl _ _ _ _ _ _ _ Finish)as(depth&z&_&Tail& ->).
lazymatch type of Tail with evaluate(_,?x)=_=>set(e:=x)in*end.
assert(Be:Ya e(strlit "buf")buf)by(unfold e,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Ybf(strlit "buf")Yc3v eq_refl _ _ _ Loop Logic.I);exact Bb).
assert(Oe:Ya e(strlit "out")out)by(unfold e,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,(Ybf(strlit "out")Yc3v eq_refl _ _ _ Loop Logic.I);exact Ob).
pose proof(Yc46 e z buf out ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C)Be Oe ltac:(lia)Room Tail)as Done.
intros a S D;change(memory z a=memory s a);exact(eq_trans(Done a ltac:(lia)D)(W a S)).
Qed.
Definition Yc4K(x:exp 64):=Panop Mul[x;panLang.Const(n2w 32)].
Lemma Yc4L {F}(s:state 64 F)x n:eval s x=Some(ValWord(n2w n)) ->eval s(Yc4K x)=Some(ValWord(n2w(n*32))).
Proof. intro X;cbn[Yc4K eval extra.OPT_MMAP];rewrite X;change(Some(ValWord((n2w n:word 64)*n2w 32)%w)=Some(ValWord(n2w(n*32))));rewrite word_mul_n2w;reflexivity. Qed.
Definition Yc4M:=discard "memcpy"[loc "buf";loc "p";Yc4K(loc "n")].
Definition zero_tail:=YGo(Op Add[loc "buf";Yc4K(loc "n")])(Yc4K(Op Sub[loc "size";loc "n"])).
Definition Yc4N:=Seq Yc4M(Seq zero_tail Yc4I).
Lemma Yc4O {F}(s t:state 64 F)buf out n size ret:code s=Yi ->Ya s(strlit "buf")buf ->Ya s(strlit "size")(n2w size) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "out")out ->1<=size<=2^58 ->n<=size ->w2n buf+size*32<dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Yc4N,s)=(Some(panSem.Return ret),t) ->forall a,(w2n a+8<=w2n buf \/w2n buf+size*32<=w2n a) -> (w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C B Sz Nw O Cap Small Fit Room E;destruct(YaE Yc4M _ _ _ _ eq_refl E)as(u&Copy&Rest).
destruct(YaE zero_tail _ _ _ _ eq_refl Rest)as(z&Clear&Tail).
assert(Width:size*32+32<dimword 64)by(change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia).
pose proof(QeT.copy_call_range s u(loc "buf")(loc "p")(Yc4K(loc "n"))buf(n*32)C B(Yc4L s(loc "n")n Nw)ltac:(lia)ltac:(lia)Copy)as W.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Copy)C)as Cu.
destruct(YbM _ _ _ _ _ Copy Logic.I)as(vs&pc&ls&sh&rv&mid&Args&L&Run&_&Eq).
assert(Lu:locals u=locals s)by(rewrite Eq;reflexivity).
assert(Bu:Ya u(strlit "buf")buf)by(unfold Ya;rewrite Lu;exact B).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold Ya;rewrite Lu;exact Nw).
assert(Su:Ya u(strlit "size")(n2w size))by(unfold Ya;rewrite Lu;exact Sz).
assert(A:eval u(Op Add[loc "buf";Yc4K(loc "n")])=Some(ValWord(buf+n2w(n*32))%w)).
{ change(eval u(indexed_address(strlit "buf")(strlit "n")32)=Some(ValWord(buf+n2w(n*32))%w));rewrite(Yvc u _ _ _ _ 32 Bu Nu);unfold YgW;rewrite word_mul_n2w;reflexivity. }
assert(Z:eval u(Yc4K(Op Sub[loc "size";loc "n"]))=Some(ValWord(n2w((size-n)*32)))).
{ apply Yc4L;cbn[eval loc extra.OPT_MMAP];rewrite Su,Nu,n2w_sub by lia;reflexivity. }
assert(Off:w2n(buf+n2w(n*32))%w=w2n buf+n*32)by(apply Yo;lia).
destruct(YQd u z _ _(buf+n2w(n*32))%w((size-n)*32)Cu A Z ltac:(lia)ltac:(rewrite Off;lia)Clear)as(Lz&_&V).
assert(Bz:Ya z(strlit "buf")buf)by(unfold Ya;rewrite Lz,Lu;exact B).
assert(Oz:Ya z(strlit "out")out)by(unfold Ya;rewrite Lz,Lu;exact O).
assert(SzZ:Ya z(strlit "size")(n2w size))by(unfold Ya;rewrite Lz,Lu;exact Sz).
pose proof(Yc4J z t buf out size ret(eq_trans(evaluate_code_invariant _ _ _ _ Clear)Cu)Bz SzZ Oz Cap ltac:(lia)Room Tail)as Done.
intros a S D;rewrite(Done a S D),(V a)by(rewrite Off;lia);apply W;lia.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import Qa1 QhC QtE QnV Qaz Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QdM QfC QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t QdM Q6z Qa1 QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh.
Import alignment.
Definition Yc4P:exp 64:=panLang.Shift ast.Lsl(panLang.Const(n2w 1))(loc "d").
Definition Yc4Q:=Cmp Lower Yc4P(loc "n").
Definition tree_step:prog 64:=Assign Local(strlit "d")(increment(strlit "d")(n2w 1)).
Definition Yc4R:=While Yc4Q tree_step.
Lemma Yc4S {F}(s:state 64 F)i:Ya s(strlit "d")(n2w i) ->i<64 ->eval s Yc4P=Some(ValWord(n2w(2^i))).
Proof.
intros D Fit;cbn[Yc4P loc eval];rewrite D.
change(option.OPTION_MAP ValWord(wordLang.word_sh ast.Lsl(n2w 1:word 64)(w2n(n2w i:word 64)))=Some(ValWord(n2w(2^i)))).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
unfold wordLang.word_sh;assert(B:(dimindex 64<=?i)=false)by(apply N.leb_gt;exact Fit).
rewrite B,Bool.andb_false_r;unfold word_lsl;assert(S:(dimindex 64-1<? i)=false)by(apply N.ltb_ge;change(i<=63);lia);rewrite S;change(Some(ValWord(n2w(1*2^i):word 64))=Some(ValWord(n2w(2^i))));rewrite N.mul_1_l;reflexivity.
Qed.
Lemma Yc4T {F}(s:state 64 F)n i:n<=2^58 ->i<=58 ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "d")(n2w i) ->eval s Yc4Q=Some(ValWord(if 2^i<? n then n2w 1 else n2w 0)).
Proof.
intros Bound I Nw D;cbn[Yc4Q eval loc];rewrite(Yc4S s i D ltac:(lia)),Nw.
cbn[ValWord word_cmp];rewrite word_lo_w2n,!w2n_n2w.
assert(P:2^i<=2^58)by(apply N.pow_le_mono_r;lia).
rewrite !N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in*;lia);reflexivity.
Qed.
Lemma Yc4U {F}(s t:state 64 F)n i:n<=2^58 ->i<=58 ->(i=0 \/2^(i-1)<n) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "d")(n2w i) ->evaluate(Yc4R,s)=(None,t) ->exists d,Ya t(strlit "d")(n2w d) /\d<=58/\n<=2^d/\(d=0 \/2^(d-1)<n).
Proof.
intros Bound;remember(clock s)as fuel;revert s t i Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i ->I Min Nw D E;rewrite evaluate_eqn in E;cbn[Yc4R evaluate_body]in E;rewrite(Yc4T s n i Bound I Nw D)in E.
destruct(N.ltb_spec(2^i)n)as[Less|Done].
2:{ change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E;injection E as<-;exists i;auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E;destruct(clock s=?0)eqn:T;[discriminate E|apply N.eqb_neq in T];rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn tree_step)in E;cbn[tree_step evaluate_body]in E;rewrite(Ybh(dec_clock s)_ _(n2w 1)D),word_add_n2w in E.
destruct(is_valid_value _ _ _ _)in E;[|discriminate E].
change(evaluate(Yc4R,set_kvar Local(strlit "d")(ValWord(n2w(i+1)))(dec_clock s))=(None,t))in E.
lazymatch type of E with evaluate(_,?x)=_=>set(u:=x)in*end.
apply(IH(clock u)ltac:(change(clock s-1<clock s);lia)u t(i+1)eq_refl);[destruct(N.eq_dec i 58);subst;lia|right;replace(i+1-1)with i by lia;exact Less| | |exact E].
- unfold u,Ya;cbn[set_kvar set_var set_locals set_clock dec_clock locals];rewrite FLOOKUP_UPDATE;exact Nw.
- unfold u,Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Theorem Yc4V {F}(s t:state 64 F)n ret:n<=2^58 ->Ya s(strlit "n")(n2w n) ->evaluate(Yh guestFn_ceil_log2,s)=(Some(panSem.Return ret),t) ->exists d,ret=ValWord(n2w d) /\d<=58/\n<=2^d/\(d=0 \/2^(d-1)<n).
Proof.
intros Fit Nw E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val&fin& [= <-] &Body& ->).
destruct(YdE Yc4R _ _ _ _(fun a b v X=>YfQ Yc4R eq_refl a b _ X)Body)as(u&Loop&R).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Db:Ya b(strlit "d")(n2w 0))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yc4U b u n 0 Fit ltac:(lia) (or_introl eq_refl)Nb Db Loop)as(d&Du&Top&Size&Min).
rewrite evaluate_eqn in R;cbn[evaluate_body eval]in R;rewrite Du in R;destruct(_<=?_)in R;[injection R as<- _|discriminate R].
exists d;auto.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qax Qa6 Qad Qbb QbJ.
Import Parameters.
Import lemmas.
Import Qa1 QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z Qa1 QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh.
Import alignment.
Import QaHl QaHm QaHn QaHq QaHu QaHv QaHt.
Definition Yc4W:exp 64:=panLang.Shift ast.Lsl(panLang.Const(n2w 1))(loc "dn").
Definition Yc4X:=DecCall(strlit "buf")One(strlit "alloc")[Yc4K(loc "size")]Yc4N.
Definition Yc4Y:=Dec(strlit "size")One Yc4W Yc4X.
Definition Yc4Z {F}(s t:state 64 F)(hp out:word 64):=forall a,w2n a+8<=w2n hp -> (w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Lemma Yc4a {F}(s t:state 64 F)hp out n d ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "dn")(n2w d) ->n<=2^d ->d<=58 ->w2n out+32<=dimword 64 ->evaluate(Yc4Y,s)=(Some(panSem.Return ret),t) ->Yc4Z s t hp out.
Proof.
intros C H Fit O Nw D Nfit Top Room E;destruct(returned_decl _ _ _ _ _ _ _ E)as(v&fin&Size&Body& ->).
assert(Pow:eval s Yc4W=Some(ValWord(n2w(2^d)))).
{ cbn[Yc4W eval loc];rewrite D.
change(option.OPTION_MAP ValWord(wordLang.word_sh ast.Lsl(n2w 1:word 64)(w2n(n2w d:word 64)))=Some(ValWord(n2w(2^d)))).
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia).
unfold wordLang.word_sh;assert(B:(dimindex 64<=?d)=false)by(apply N.leb_gt;change(d<64);lia).
rewrite B,Bool.andb_false_r,WORD_MUL_LSL,word_mul_n2w,N.mul_1_r;reflexivity. }
rewrite Pow in Size;injection Size as<-;set(size:=2^d)in*.
assert(Cap:1<=size<=2^58)by(unfold size;split;[pose proof(N.pow_nonzero 2 d ltac:(discriminate));lia|apply N.pow_le_mono_r;lia]).
lazymatch type of Body with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Sz:Ya b(strlit "size")(n2w size))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&z&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP]in Args;rewrite(Yc4L b(loc "size")size Sz)in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(C:code b=Yi),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w(size*32))val C eq_refl Call)as(base&Ptr&Space&Limit& -> &Mem&_)end.
change(Yn s base)in Ptr;unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by(change(dimword 64)with 18446744073709551616;change(2^58)with 288230376151711744 in Cap;lia).
lazymatch type of Tail with evaluate(_,?x)=_=>set(u:=x)in*end.
assert(Bu:Ya u(strlit "buf")hp)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Su:Ya u(strlit "size")(n2w size))by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Ou:Ya u(strlit "out")out)by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O).
assert(Nu:Ya u(strlit "n")(n2w n))by(unfold u,b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Nw).
pose proof(w2n_lt(Yac hp(n2w(size*32))))as Dim.
pose proof(Yc4O u last hp out n size ret(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)Bu Su Nu Ou Cap Nfit ltac:(lia)Room Tail)as Kept.
intros a P Q;change(memory last a=memory s a);rewrite(Kept a(or_introl P)Q);exact(f_equal(fun m=>m a)Mem).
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
Import QN QT QJ QaI Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qax Qa6 Qad Qaj Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaD QhC QtE QrZ QnV Qaz Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QeT QaY QhT QU.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qbf Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QrZ QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QeT.
Import alignment.
Import QaHl QaHm QaHn QaHq QaHu QaHv QaHt QaHw.
Lemma Yc4b {F}(s t:state 64 F)k f args tail ret(post:panSem.v 64->Prop):code s=Yi ->arithmetic_reader 2 f=true -> (forall vs pc ls sh result z,extra.OPT_MMAP(eval s)args=Some vs ->lookup_code Yi f vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return result),z) ->post result) ->evaluate(DecCall k One f args tail,s)=(Some(panSem.Return ret),t) ->exists val(b fin:state 64 F),post val/\code b=Yi/\locals b=locals s|+(k,val) /\ Yx b=Yx s/\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros C Read CallSpec E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&L&Call&Tail& ->).
rewrite C in L;pose proof(CallSpec vs pc ls sh val z Args L Call)as P.
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(Yb2 2 f Read vs pc ls sh L en z _ C Call)as Data end.
lazymatch type of Tail with evaluate(_,?b)=_=>exists val,b,fin end.
split;[exact P|];split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)|];split;[reflexivity|];split;[exact Data|];split;[exact Tail|reflexivity].
Qed.
Definition Yc4c:=Cmp Equal(loc "n")(panLang.Const(n2w 0)).
Definition Yc4d:=discard "memcpy"[loc "out";Op Add[Var Global(strlit "zero_hashes");Yc4K(loc "target")];panLang.Const(n2w 32)].
Definition Yc4e:=Seq Yc4d(panLang.Return(panLang.Const(n2w 0))).
Definition Yc4f:=DecCall(strlit "mark")One(strlit "heap_mark")[]Yc4Y.
Definition Yc4g:=Seq(If Yc4c Yc4e panLang.Skip)Yc4f.
Lemma Yc4h {F}(s t:state 64 F)hp out n d ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "dn")(n2w d) ->n<=2^d ->d<=58 ->w2n out+32<=dimword 64 ->evaluate(Yc4g,s)=(Some(panSem.Return ret),t) ->Yc4Z s t hp out.
Proof.
intros C H Fit O Nw D Nfit Top Room E;destruct(Y6f _ Yc4e _ s t ret eq_refl E)as[Copy|Mark].
- destruct(YaE Yc4d _ _ _ _ eq_refl Copy)as(u&W&R).
rewrite(YpX _ _ _ R);intros a _ Outside;refine(QeT.copy_call_range s u(loc "out")_(panLang.Const(n2w 32))out 32 C O eq_refl ltac:(vm_compute;reflexivity)Room W a Outside).
- destruct(Yc4b s t(strlit "mark")(strlit "heap_mark")[]Yc4Y ret(fun _=>True)C ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I)Mark)as(v&b&fin&_&Cb&L&Data&Tail&End).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:Ya b(strlit "out")out)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:Ya b(strlit "dn")(n2w d))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact D).
pose proof(Yc4a b fin hp out n d ret Cb Hb Fit Ob Nb Db Nfit Top Room Tail)as W.
intros a Gap Outside;rewrite End,(W a Gap Outside),(f_equal fst Data:memory b=memory s);reflexivity.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qad Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh.
Import alignment.
Import QaHl QaHm QaHn QaHq QaHu QaHv QaHt QaHw QaHx.
Definition Yc4i:=DecCall(strlit "target")One(strlit "max")[loc "dl";loc "dn"]Yc4g.
Definition Yc4j:=DecCall(strlit "dn")One(strlit "ceil_log2")[loc "n"]Yc4i.
Definition Yc4k n(v:panSem.v 64):=exists d,v=ValWord(n2w d) /\d<=58/\n<=2^d.
Lemma depth_call {F}(s:state 64 F)n vs pc ls sh ret z:code s=Yi ->Ya s(strlit "n")(n2w n) ->n<=2^58 ->extra.OPT_MMAP(eval s)[loc "n"]=Some vs ->lookup_code Yi(strlit "ceil_log2")vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) ->Yc4k n ret.
Proof.
intros C Nw Cap Args L Run;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Nw in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ceil_log2")=Some([(strlit "n",One)],(Yh guestFn_ceil_log2,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>destruct(Yc4V en z n ret Cap eq_refl Run)as(d&Val&Size&Low&_)end.
exists d;auto.
Qed.
Lemma Yc4l {F}(s t:state 64 F)hp out n d ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "dn")(n2w d) ->n<=2^d ->d<=58 ->w2n out+32<=dimword 64 ->evaluate(Yc4i,s)=(Some(panSem.Return ret),t) ->Yc4Z s t hp out.
Proof.
intros C H Fit O Nw D Low Top Room E.
destruct(Yc4b s t(strlit "target")(strlit "max")[loc "dl";loc "dn"]Yc4g ret(fun _=>True)C ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I)E)as(v&b&fin&_&Cb&L&Data&Tail&End).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:Ya b(strlit "out")out)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:Ya b(strlit "dn")(n2w d))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact D).
pose proof(Yc4h b fin hp out n d ret Cb Hb Fit Ob Nb Db Low Top Room Tail)as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
Lemma Yc4m {F}(s t:state 64 F)hp out n ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^58 ->w2n out+32<=dimword 64 ->evaluate(Yc4j,s)=(Some(panSem.Return ret),t) ->Yc4Z s t hp out.
Proof.
intros C H Fit O Nw Bound Room E.
destruct(Yc4b s t(strlit "dn")(strlit "ceil_log2")[loc "n"]Yc4i ret(Yc4k n)C ltac:(vm_compute;reflexivity) (fun vs pc ls sh v z=>depth_call s n vs pc ls sh v z C Nw Bound)E)as(v&b&fin& (d& -> &Top&Low) &Cb&L&Data&Tail&End).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:Ya b(strlit "out")out)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
assert(Db:Ya b(strlit "dn")(n2w d))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(Yc4l b fin hp out n d ret Cb Hb Fit Ob Nb Db Low Top Room Tail)as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
Qed.
Theorem Yc4n {F}(s t:state 64 F)hp out n ret:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^58 ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_merkleize,s)=(Some(panSem.Return ret),t) ->Yc4Z s t hp out.
Proof.
intros C H Fit O Nw Bound Room E.
destruct(Yc4b s t(strlit "dl")(strlit "ceil_log2")[loc "limit"]Yc4j ret(fun _=>True)C ltac:(vm_compute;reflexivity) (fun _ _ _ _ _ _ _ _ _=>Logic.I)E)as(v&b&fin&_&Cb&L&Data&Tail&End).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Data:globals b=globals s);exact H).
assert(Ob:Ya b(strlit "out")out)by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact O).
assert(Nb:Ya b(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
pose proof(Yc4m b fin hp out n ret Cb Hb Fit Ob Nb Bound Room Tail)as W.
intros a P Q;rewrite End,(W a P Q),(f_equal fst Data:memory b=memory s);reflexivity.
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
Import QN QT QJ Qav Qaq QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaS QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaS Qac QaP QKd QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 Qkj QaH8 QaHC QaH9 Qah Qbo QaHf QaHi Qgh QaHg QaHh QoF Qfm Qfa Qcg QbH.
Example post_decoder_floor_checks:excludes_site YmN YmT Yom=true/\ check_marks[]Yom=true/\Yg2 Yom=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma post_decoder_reservation {F}(c u:state 64 F)p low:code c=Yi ->YaK low(globals c) ->reached Yom c p u ->transaction_array_mark p=true ->YaK low(globals u).
Proof.
intros C Floor Path Mark;destruct post_decoder_floor_checks as(NoInit&Marks&Pure).
refine(YnV Yom c low C _ transaction_array_mark array_writers_exclusion Marks Pure Floor p u Path Mark).
intros q y args Visit Here;pose proof(YaS _ _(proj1 permanent_sponge_checks)Yom c q y C NoInit Visit)as Q.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Q.
Qed.
Theorem array_decoded_storage input ctxt s0 k p u array:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)p u ->transaction_array_mark p=true ->Yn u array ->exists d c base,reached QG.entry_call(set_clock k s0)YgX d/\evaluate(YgX,d)=(None,c) /\ reached Yom c p u/\ Yn d base/\ let si:=Yac base(n2w(LENGTH input)+n2w 8)%w in Ya c(strlit "si")si/\memory c si=panSem.Word(Yac si(n2w 96)) /\ memory c(Yac si(n2w 96))=panSem.Word(base+n2w 62)%w/\w2n(base+n2w 94)%w+27<=w2n array/\ w2n si+96<=w2n array/\w2n(Yac si(n2w 96))+136<=w2n array.
Proof.
intros D Path Mark Arr;set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&en&Edge&Tail)];[discriminate Mark|].
assert(Site:reached QG.entry_call start q en)by(eapply reached_child;[apply reached_root|exact Edge]).
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L]end.
destruct(main_crosses_decoder HostMemory _ start _ u p M Site Tail Mark)as(d&c&At&Run&Suffix).
destruct(Yc39 input ctxt s0 k d c D At Run)as(base&Ptr&Local&Obj&Raw&Gap).
destruct(Yc3N input ctxt s0 k d c D At Run)as(other&Ptr2&Floor).
unfold Yn in Ptr2,Ptr;rewrite Ptr in Ptr2;injection Ptr2 as<-.
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Run)(proj1(path_mapped _ _ _ _ M At)))as C.
destruct(post_decoder_reservation c u p _ C Floor Suffix Mark)as(hp&H&Bound&_).
unfold Yn in Arr;rewrite Arr in H;injection H as<-.
unfold Yc3J in Bound;apply N.max_lub_iff in Bound as(B1&B2);unfold Yc3F in B2.
exists d,c,base;repeat split;assumption||lia.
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
Import QN QT QJ Qav QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QdR QaX Qa3 Qa6 Qad Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qaz Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaY QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QaHj QaHp QaHy QaHw Qc4 QdR QaHz.
Definition Yc4o:=invokes_name(strlit "merkleize").
Example merkle_outside_heap_writers:forallb(YaG Yc4o Qc4.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yc4p {F}(s t:state 64 F)data count limit dest hp out n:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->eval s dest=Some(ValWord out) ->eval s count=Some(ValWord(n2w n)) ->n<=2^58 ->w2n out+32<=dimword 64 ->evaluate(discard "merkleize"[data;count;limit;dest],s)=(None,t) ->Yc4Z s t hp out.
Proof.
intros C H Fit O Nw Bound Room E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s data),(eval s limit);try discriminate Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "merkleize")=Some([(strlit "p",One);(strlit "n",One);(strlit "limit",One);(strlit "out",One)],(Yh guestFn_merkleize,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc4n en z hp out n rv C H Fit _ _ Bound Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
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
Import QN QT QJ Qaf Qav QaI QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhK QaN QaX Qa3 Qax Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaS QhC QtE QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaS QaP QaY QKd QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 Qkj QaH8 QaHC QaH9 Qbo QaHf QaHi Qgh QaHg QaHh.
Definition payload_hash_call:=discard "htr_new_payload_request" [local_arg "si";local_arg "root"].
Definition hash_then_verify:=Seq payload_hash_call Ya1l.
Lemma transaction_runs_payload_hash {F}(c u:state 64 F)p si low:mapped c ->Ya c(strlit "si")si ->YaK low(globals c) ->reached Yom c p u ->transaction_array_mark p=true ->exists h t root,Ya h(strlit "si")si/\Ya h(strlit "root")root/\memory h=memory c/\ low<=w2n root/\Yn h(Yac root(n2w 32)) /\w2n root+32<=w2n(Yac root(n2w 32)) /\ w2n(Yac root(n2w 32))<=w2n Yy/\reached Yom c payload_hash_call h/\ evaluate(payload_hash_call,h)=(None,t) /\reached Ya1l t p u.
Proof.
intros M Si(root&Ptr&Low&Fit)Path Mark;pose proof(proj1 M)as C.
destruct(Ya4 _ _ _ _ Path)as[(<- &_)|(q&en&Edge&Tail)];[discriminate Mark|].
unfold Yom in Edge;inversion Edge;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeL _ _ array_excluded_callers _ _ _ _ _ _ C En eq_refl)as X end.
lazymatch type of Tail with reached ?body ?st _ _=>pose proof(YaS _ _ array_excluded_callers body st p u C X Tail);congruence end.
- lazymatch goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&Tick)end.
injection Args as<-;unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as B S T;rewrite<- B,<- S in*|discriminate L].
lazymatch goal with Run:evaluate(_,?st)=(Some(panSem.Return ?v),?z) |- _=>destruct(YdU st z(n2w 32)v C eq_refl Run)as(r&Hp&Room&Ceiling& -> &Mem&G)end.
change(FLOOKUP(globals c)(strlit "heap_ptr")=Some(ValWord r))in Hp;rewrite Ptr in Hp;injection Hp as<-.
specialize(Room Fit);change(w2n root+32<=w2n(Yac root(n2w 32)))in Room.
lazymatch type of Tail with reached _ ?st _ _=>set(h:=st)in*end.
assert(Here:reached Yom c hash_then_verify h)by(eapply reached_child;[apply reached_root|exact Edge]).
change(reached hash_then_verify h p u)in Tail.
assert(Ch:code h=Yi)by exact(YJ _ _ C _ _ Here).
destruct(Ya4 _ _ _ _ Tail)as[(<- &_)|(q&v&Step&More)];[discriminate Mark|].
unfold hash_then_verify in Step;inversion Step;subst.
+lazymatch type of More with reached ?body ?st _ _=>pose proof(YaS _ _ array_excluded_callers payload_hash_call st p u Ch eq_refl More);congruence end.
+exists h,v,root;split;[unfold h,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Si|].
split;[apply YaT|];split;[exact Mem|];split;[exact Low|];split.
*unfold h,Yn;cbn[set_var set_locals globals];rewrite G,FLOOKUP_UPDATE;reflexivity.
*split;[exact Room|];split;[exact Ceiling|];split;[eapply reached_child;[exact Here|apply seq_left_run]|];split;eassumption.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX QaO Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaZ QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh.
Import alignment.
Import QaHl QaHm QaHn QaZ QaHq Ql4.
Definition Yc4q {F}(s:state 64 F)base n k x:=fields s base(n2w k)(n2w(4^k)) /\Ya s off(n2w x) /\Ya s(strlit "n")(n2w n) /\ 4^k=3*x+1/\ k<=17/\ x<=4*n+1.
Lemma Yc4r n k x:n<=2^32 ->4^k=3*x+1 ->x<n ->k<17.
Proof.
intros Cap Eq X;destruct(N.lt_ge_cases k 17)as[L|H];[exact L|].
assert(P:4^17<=4^k)by(apply N.pow_le_mono_r;lia).
change(4^17)with 17179869184 in P;change(2^32)with 4294967296 in Cap;lia.
Qed.
Lemma Yc4s {F}(s t:state 64 F)base n k x:n<=2^32 ->x<n ->Yc4q s base n k x ->evaluate(bump,s)=(None,t) ->Yc4q t base n(k+1)(x+4^k).
Proof.
intros Cap Inside(Fields&Off&Nw&Rel&Top&Bound)E;pose proof(Ya3t s t _ _ _ Fields E)as New.
assert(K:k<17)by(exact(Yc4r n k x Cap Rel Inside)).
destruct Fields as(B&Key&Size).
assert(Sh:word_lsl(n2w(4^k):word 64)2=n2w(4^(k+1))).
{ rewrite WORD_MUL_LSL,word_mul_n2w,N.pow_add_r;change(2^2)with 4;change(4^1)with 4;rewrite N.mul_comm;reflexivity. }
rewrite word_add_n2w,Sh in New.
change(evaluate(Seq(Assign Local off(Op Add[Var Local off;Var Local szname]))(Seq(Assign Local szname(panLang.Shift ast.Lsl(Var Local szname)(panLang.Const(n2w 2))))(Assign Local kname(increment kname(n2w 1)))),s)=(None,t))in E.
destruct(Ya1 _ _ _ _ E)as(a&First&Tail);destruct(Ya3s _ _ _ _ First)as(val&V&L).
change(eval s(Y6O "off" "size")=Some val)in V;rewrite(Y4M s "off" "size" (n2w x)(n2w(4^k))Off Size),word_add_n2w in V;injection V as<-.
split;[exact New|];split.
- unfold Ya;lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(Ybf off p eq_refl _ _ _ Tail Logic.I)end;rewrite L,FLOOKUP_UPDATE;reflexivity.
- split;[unfold Ya;lazymatch type of Tail with evaluate(?p,_)=_=>rewrite(Ybf(strlit "n")p eq_refl _ _ _ Tail Logic.I)end;rewrite L,FLOOKUP_UPDATE;exact Nw|].
rewrite N.pow_add_r;change(4^1)with 4;repeat split;lia.
Qed.
Lemma Yc4t {F}(s t:state 64 F)base n k x: (forall key,key<>cnt ->FLOOKUP(locals t)key=FLOOKUP(locals s)key) ->Yc4q s base n k x ->Yc4q t base n k x.
Proof.
intros L(Fs&X&Nw&Rest);split;[exact(Ya3v _ _ _ _ _ L Fs)|];unfold Ya;rewrite !L by discriminate;auto.
Qed.
Lemma Yc4u {F}(s t:state 64 F)width rem:Ya s szname(n2w width) ->Ya s cnt(n2w rem) ->width<dimword 64 ->rem<dimword 64 ->evaluate(count_guard,s)=(None,t) ->exists take,Ya t cnt(n2w take) /\take<=rem.
Proof.
intros S C Fit Small E;change(evaluate(If(Cmp Lower(Var Local szname)(Var Local cnt))(Assign Local cnt(Var Local szname))panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite S,C in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n,!w2n_n2w,!N.mod_small in E by lia.
destruct(N.ltb_spec width rem)as[L|H].
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in E.
destruct(Ya3s _ _ _ _ E)as(v&V&Bind);change(Ya s szname(n2w width))in S.
change(FLOOKUP(locals s)szname=Some v)in V;unfold Ya in S;rewrite S in V;injection V as<-.
exists width;split;[unfold Ya;rewrite Bind,FLOOKUP_UPDATE;reflexivity|lia].
- change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E;rewrite evaluate_eqn in E;injection E as<-;exists rem;split;[exact C|lia].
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
Import QN QT QJ Qaf Qav Qaq QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhK Qdc QaN QaX Qa3 Qa6 Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaS QhC QtE QnV Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaS QhI Qac QaP QaZ Qaa QU.
Import asm.
Import QaB QYC Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qbf Qa6m.
Import QhI Qaa Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QoF Qfm QaHj QaHp QaHy QaHw Qc4 QaHz QaI0 QaI1 QaI2.
Lemma Yc4v {F}(s u:state 64 F)low:code s=Yi ->YaK low(globals s) ->reached YM9 s subtree u ->YaK low(globals u).
Proof.
intros C Floor Path;refine(YnV YM9 s low C _ Yc4o merkle_outside_heap_writers eq_refl eq_refl Floor subtree u Path eq_refl).
intros q z args Site Here;pose proof(YaS _ _(proj1 permanent_sponge_checks)YM9 s q z C eq_refl Site)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No.
Qed.
Lemma Yc4w {F}(origin s t:state 64 F)rootsbuf n k x a:mapped origin ->YaK(w2n a+8)(globals origin) ->reached YM9 origin YTx s ->n<=2^32 ->x<n ->Yc4q s rootsbuf n k x ->w2n a+8<=w2n rootsbuf ->w2n rootsbuf+768<=dimword 64 ->evaluate(YTx,s)=(None,t) ->Yc4q t rootsbuf n(k+1)(x+4^k) /\memory t a=memory s a.
Proof.
intros M Floor Site Cap Inside Pos Old Fit E;pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct Pos as(Fs&X&Nw&Rel&Top&Bound);pose proof(Yc4r n k x Cap Rel Inside)as Active.
assert(NatFit:n<dimword 64/\x<dimword 64/\4^k<dimword 64)by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia).
rewrite Ya3r in E,Site;destruct(YdV _ _ _ _ _ _ E)as(count&fin&Val&Run& ->).
assert(cntval:count=ValWord(n2w(n-x))).
{ change(eval s(Op Sub[loc "n";loc "off"])=Some count)in Val;cbn[eval loc extra.OPT_MMAP]in Val;unfold off in X;rewrite Nw,X in Val.
change(Some(ValWord((n2w n:word 64)-n2w x)%w)=Some count)in Val;rewrite<-n2w_sub in Val by lia;congruence. }
subst count;set(b:=set_var cnt(ValWord(n2w(n-x)))s)in*.
assert(At:reached YM9 origin(Seq count_guard(Seq subtree bump))b)by(eapply reached_child;[exact Site|apply dec_run;[exact Val|reflexivity]]).
destruct(Ya1 _ _ _ _ Run)as(u&Guard&Pair);destruct(Ya1 _ _ _ _ Pair)as(v&Merkle&Bump).
assert(Bpos:Yc4q b rootsbuf n k x).
{ apply(Yc4t s);[intros key Ne;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Fs(conj X(conj Nw(conj Rel(conj Top Bound)))))]. }
assert(Kc:Ya b cnt(n2w(n-x)))by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ya3u b u Guard)as(sz&_&Keep&_);pose proof(Yc4t b u _ _ _ _ Keep Bpos)as Upos.
destruct(Yc4u b u(4^k)(n-x) (proj2(proj2(proj1 Bpos)))Kc ltac:(lia)ltac:(lia)Guard)as(take&Take&Fits).
assert(Here:reached YM9 origin subtree u)by(eapply reached_child;[eapply reached_child;[exact At|exact(seq_right_run _ _ _ _ Guard)]|apply seq_left_run]).
destruct(Yc4v origin u _(proj1 M)Floor Here)as(hp&Heap&Low&High).
assert(Addr:eval u slot_expr=Some(ValWord(rootsbuf+n2w(k*32))%w)).
{ change(eval u(indexed_address roots kname 32)=Some(ValWord(rootsbuf+n2w(k*32))%w));rewrite(Yvc u _ _ _ _ 32(proj1(proj1 Upos))(proj1(proj2(proj1 Upos))));unfold YgW;rewrite word_mul_n2w;reflexivity. }
assert(Slot:w2n(rootsbuf+n2w(k*32))%w=w2n rootsbuf+k*32)by(apply Yo;lia).
pose proof(Yc4p u v Ya3q(Var Local cnt)(Var Local szname)slot_expr hp(rootsbuf+n2w(k*32))%w take(YJ _ _(proj1 M)_ _ Here)Heap High Addr Take ltac:(change(2^58)with 288230376151711744;change(2^32)with 4294967296 in Cap;lia)ltac:(rewrite Slot;lia)Merkle)as MerkleFrame.
pose proof(proj1(YyN _ _ _ _ Merkle))as Lu.
assert(Vpos:Yc4q v rootsbuf n k x)by(apply(Yc4t u);[intros;rewrite Lu;reflexivity|exact Upos]).
pose proof(Yc4s v fin rootsbuf n k x Cap Inside Vpos Bump)as Final.
split.
- eapply(Yc4t fin);[intros key Ne;apply Yb0b;congruence|exact Final].
- change(memory fin a=memory s a).
pose proof(YdA _(Yb2 2)bump eq_refl v fin _(eq_trans(evaluate_code_invariant _ _ _ _ Merkle)(YJ _ _(proj1 M)_ _ Here))Bump)as Db.
pose proof(YdA _(Yb2 2)count_guard eq_refl b u _(proj1 Ms)Guard)as Dg.
assert(Below:w2n a+8<=w2n(rootsbuf+n2w(k*32))%w)by(rewrite Slot;lia).
rewrite(f_equal fst Db:memory fin=memory v),(MerkleFrame a Low(or_introl Below)),(f_equal fst Dg:memory u=memory b);reflexivity.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaS QhC QtE QnV Qh8.
Import alignment.
Import QcZ.
Local Opaque Yi guestAst evaluate.
Import QdM QfC QaS QaP QaZ QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t QdM Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QaHj QaHp QaHy QaHw Qc4 QaHz QaI0 QaI1 QaI2 QaI3.
Theorem Yc4x {F}(s t:state 64 F)rootsbuf n a:mapped s ->YaK(w2n a+8)(globals s) ->n<=2^32 ->Yc4q s rootsbuf n 0 0 ->w2n a+8<=w2n rootsbuf ->w2n rootsbuf+768<=dimword 64 ->evaluate(YM9,s)=(None,t) ->memory t a=memory s a/\exists k x,Yc4q t rootsbuf n k x.
Proof.
intros M Floor Bound Init Old Room Run.
assert(A:forall fuel st k x,clock st=fuel ->reached YM9 s YM9 st ->Yc4q st rootsbuf n k x ->evaluate(YM9,st)=(None,t) ->memory t a=memory st a/\exists k2 x2,Yc4q t rootsbuf n k2 x2).
{ induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros st k x<- Site Inv E.
change(evaluate(While outer_guard YTx,st)=(None,t))in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st outer_guard)as[[[w]| | ]|]eqn:G;try discriminate E;destruct(negb _)eqn:On.
2:{ injection E as<-;split;[reflexivity|exists k,x;exact Inv]. }
assert(Nz:w<>n2w 0)by(intro Eq;subst;discriminate On).
destruct(clock st=?0)eqn:Time;[discriminate E|apply N.eqb_neq in Time];rewrite fix_clock_evaluate in E.
destruct(evaluate(YTx,dec_clock st))as[[r|]z]eqn:Step in E.
- pose proof(YfQ YTx eq_refl _ _ _ Step)as Dec;destruct r;try discriminate;contradiction.
- destruct(lower_true st off(loc "n")w G Nz)as(i&hi&X&Nw&Less).
destruct Inv as(Fs&Ix&Nn&Equation&K&B).
unfold Ya in X,Ix;rewrite Ix in X;injection X as<-.
change(FLOOKUP(locals st)(strlit "n")=Some(ValWord hi))in Nw;unfold Ya in Nn;rewrite Nn in Nw;injection Nw as<-.
rewrite !w2n_n2w,!N.mod_small in Less by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Bound;lia).
assert(BodyAt:reached YM9 s YTx(dec_clock st))by(eapply reached_child;[exact Site|apply(while_body_run outer_guard YTx st w G Nz Time)]).
assert(Pos:Yc4q(dec_clock st)rootsbuf n k x)by(exact(conj Fs(conj Ix(conj Nn(conj Equation(conj K B)))))).
destruct(Yc4w s(dec_clock st)z rootsbuf n k x a M Floor BodyAt Bound Less Pos Old Room Step)as(Next&Cell).
assert(Back:reached YM9 s YM9 z)by(eapply reached_child;[exact Site|apply(while_next_run outer_guard YTx st w None z G Nz Time Step(or_introl eq_refl))]).
pose proof(evaluate_clock _ _ _ _ Step)as Spent;change(clock z<=clock st-1)in Spent.
destruct(IH(clock z)ltac:(lia)z(k+1)(x+4^k)eq_refl Back Next E)as(End&Final);split;[exact(eq_trans End Cell)|exact Final]. }
exact(A(clock s)s 0 0 eq_refl(reached_root _ _)Init Run).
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK Qdc QaN QaX Qa3 Qa6 Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaD QhC QtE QnV Qaz Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaY.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QaHj QaHp QaHy QaHw Qc4 QaHz QaI0 QaI1.
Definition Yc4y:=discard "merkleize"[loc "ch";panLang.Const(n2w 4);panLang.Const(n2w 4);loc "out"].
Definition Yc4z:=discard "heap_release"[loc "mark"].
Definition Yc50:=Seq Yc4y(Seq Yc4z(panLang.Return(panLang.Const(n2w 0)))).
Lemma Yc51 {F}(s t:state 64 F):code s=Yi ->evaluate(Yc4z,s)=(None,t) ->memory t=memory s.
Proof.
intros C E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
assert(Fn:FLOOKUP Yi(strlit "heap_release")=Some([(strlit "m",One)],(Yh guestFn_heap_release,One)))by(vm_compute;reflexivity).
rewrite C in L;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn L)as ->.
destruct(YaE(Assign Global(strlit "heap_ptr")(loc "m"))_ _ _ _ eq_refl Run)as(u&Store&Ret).
rewrite(YpX _ _ _ Ret);rewrite evaluate_eqn in Store;cbn[evaluate_body]in Store;destruct(eval _ _)in Store;[destruct(is_valid_value _ _ _ _)in Store|];try discriminate Store;injection Store as<-;reflexivity.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX QaO Qa3 Qa6 Qph Qbb QbJ.
Import Parameters.
Import lemmas.
Import QaD QhC QtE QnV Qaz Qh8.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QdM QfC QaP QeT QaY QaZ QhT QU.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qbf Qa6m.
Import Q4L Q3t QdM Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QeT.
Import alignment.
Import QaHl QaHm.
Import QaHu QaHv QaHt QaHw QBx Qa06 QaHn QaHq QaI5.
Definition Yc52:=discard "sha256_pair"[slot_expr;loc "acc";loc "acc"].
Definition Yc53:=YGo(loc "acc")(panLang.Const(n2w 32)).
Definition Yc54:=discard "memcpy"[loc "out";loc "acc";panLang.Const(n2w 32)].
Lemma Yc55 {F}(s t:state 64 F)acc:code s=Yi ->Ya s(strlit "acc")acc ->w2n acc+32<=dimword 64 ->evaluate(Ya4D,s)=(None,t) ->YdS s t(w2n acc)32.
Proof.
intros Code Ac Room E a Sep;set(P:=fun x:state 64 F=>code x=Yi/\Ya x(strlit "acc")acc/\memory x a=memory s a).
assert(R:P t).
{ refine(Yc3l P Ya4F(Seq(YxM kname)Yc52)eq_refl _ s t(conj Code(conj Ac eq_refl))E).
intros x u w(C&A&M)_ _ Run;destruct(Ya1 _ _ _ _ Run)as(z&Dec&Hash).
assert(Az:Ya z(strlit "acc")acc)by(unfold Ya;rewrite(Ybf(strlit "acc")(YxM kname)eq_refl _ _ _ Dec Logic.I);exact A).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Dec)C)as Cz.
pose proof(Yc3a z u slot_expr(loc "acc")(loc "acc")acc Cz Az Room Hash)as W.
split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Hash)Cz)|].
split;[unfold Ya;rewrite(proj1(YyN _ _ _ _ Hash));exact Az|].
rewrite(W a Sep);pose proof(YdA _(Yb2 2)(YxM kname)eq_refl(dec_clock x)z None C Dec)as Data;exact(eq_trans(f_equal(fun m=>m a)(f_equal fst Data))M). }
exact(proj2(proj2 R)).
Qed.
Theorem Yc56 {F}(s t:state 64 F)acc out ret:code s=Yi ->Ya s(strlit "acc")acc ->Ya s(strlit "out")out ->w2n acc+32<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Ya4B,s)=(Some(panSem.Return ret),t) ->forall a, (w2n a+8<=w2n acc \/w2n acc+32<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->memory t a=memory s a.
Proof.
intros C A O Fit Room E.
destruct(YaE Yc53 _ _ _ _ eq_refl E)as(u&Clear&R1).
destruct(YdE Ya4D _ _ _ _(fun x z v X=>YfQ Ya4D eq_refl x z _ X)R1)as(v&Fold&R2).
destruct(YaE Yc54 _ _ _ _ eq_refl R2)as(z&Copy&R3).
destruct(YaE Yc4z _ _ _ _ eq_refl R3)as(end_&Rel&R).
destruct(YQd s u(loc "acc")(panLang.Const(n2w 32))acc 32 C A eq_refl ltac:(vm_compute;reflexivity)Fit Clear)as(L&_&W1).
assert(Au:Ya u(strlit "acc")acc)by(unfold Ya;rewrite L;exact A).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)as Cu;pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Fold)Cu)as Cv.
pose proof(Yc55 u v acc Cu Au Fit Fold)as W2.
assert(Ov:Ya v(strlit "out")out)by(unfold Ya;rewrite(Ybf(strlit "out")Ya4D eq_refl _ _ _ Fold Logic.I),L;exact O).
pose proof(QeT.copy_call_range v z(loc "out")(loc "acc")(panLang.Const(n2w 32))out 32 Cv Ov eq_refl ltac:(vm_compute;reflexivity)Room Copy)as W3.
intros a S D;rewrite(YpX _ _ _ R);change(memory end_ a=memory s a);rewrite(Yc51 z end_(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cv)Rel),(W3 a D),(W2 a S);exact(W1 a S).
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
Import QN QT QJ QaI Qaj.
Open Scope N_scope.
Import asm.
Import panLang.
Import QhK QaN QaX Qa3 Qax Qa6 Qad Qaj Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh.
Import alignment.
Import QaHl QaHm QaHn QaHq QaHu QaHv QaHt QaHw.
Lemma Yc57 {F}(s t:state 64 F)key e tail n hp ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->n<dimword 64 ->eval s e=Some(ValWord(n2w n)) ->evaluate(DecCall key One(strlit "alloc")[e]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),mapped b/\locals b=locals s|+(key,ValWord hp) /\memory b=memory s/\ Yn b(Yac hp(n2w n)) /\w2n hp+n<=w2n(Yac hp(n2w n)) /\w2n(Yac hp(n2w n))<=w2n Yy/\ evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Small V E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
cbn[extra.OPT_MMAP]in Args;rewrite V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en z(n2w n)val(proj1 M)eq_refl Call)as(p&Hp&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in Hp;unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-;specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin end.
split;[exact(YI _ _ _ _ Call M)|];split;[reflexivity|];split;[exact Mem|];split.
- unfold Yn;cbn[set_var set_locals globals];rewrite Gl,FLOOKUP_UPDATE;reflexivity.
- exact(conj Room(conj Limit(conj Body eq_refl))).
Qed.
Lemma Yc58 {F}(s t:state 64 F)tail hp ret:mapped s ->Yn s hp ->evaluate(DecCall(strlit "mark")One(strlit "heap_mark")[]tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),mapped b/\locals b=locals s|+(strlit "mark",ValWord hp) /\Yx b=Yx s/\ evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&Look&Call&Body& ->).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YI _ _ _ _ Call M)as Mz.
change(evaluate(panLang.Return(Var Global(strlit "heap_ptr")),set_locals ls(dec_clock s))=(Some(panSem.Return val),z))in Call.
rewrite evaluate_eqn in Call;cbn[evaluate_body eval set_locals dec_clock set_clock globals]in Call;unfold Yn in H;rewrite H in Call.
destruct(_<=?_)in Call;[injection Call as<- <-|discriminate Call].
lazymatch type of Body with evaluate(_,?b)=_=>exists b,fin end;split;[exact Mz|];split;[reflexivity|];split;[reflexivity|];split;[exact Body|reflexivity].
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX QaO Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaS Qa1 QhC QtE QnV Qaz Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QdM QfC QaS QaP QaZ QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t QdM Q6z Qa1 QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QaHj QaHp QaHy Qc4 QaHz QaI0 QaI1 QaI2 Qa06 QaI4 QaI6 QaI7 QaHw.
Definition Yc59:=Dec kname One(panLang.Const(n2w 0))(Dec off One(panLang.Const(n2w 0)) (Dec szname One(panLang.Const(n2w 1))(Seq YM9 Ya4B))).
Lemma Yc5A {F}(s t:state 64 F)rootsbuf acc out hp n ret:mapped s ->Ya s roots rootsbuf ->Ya s(strlit "acc")acc ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->Yn s hp ->w2n hp<=w2n Yy ->n<=2^32 ->w2n rootsbuf+768<=w2n acc ->w2n acc+32<=w2n hp ->w2n out+32<=dimword 64 ->evaluate(Yc59,s)=(Some(panSem.Return ret),t) ->Yc4Z s t rootsbuf out.
Proof.
intros M B A O Nw Heap Limit Cap Roots Acc Room E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v1&f1& [= <-] &R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(v2&f2& [= <-] &R2& ->).
destruct(returned_decl _ _ _ _ _ _ _ R2)as(v3&f3& [= <-] &R3& ->).
destruct(YdE YM9 _ _ _ _(fun x z v X=>YfQ YM9 eq_refl x z _ X)R3)as(u&Loop&Finish).
lazymatch type of Loop with evaluate(_,?x)=_=>set(b:=x)in*end.
assert(Init:Yc4q b rootsbuf n 0 0).
{ unfold Yc4q,fields;repeat split;try lia;unfold b,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact B||exact Nw||reflexivity. }
assert(Au:Ya u(strlit "acc")acc)by(unfold Ya;rewrite(Ybf(strlit "acc")YM9 eq_refl _ _ _ Loop Logic.I);unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact A).
assert(Ou:Ya u(strlit "out")out)by(unfold Ya;rewrite(Ybf(strlit "out")YM9 eq_refl _ _ _ Loop Logic.I);unfold b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact O).
pose proof(w2n_lt hp)as Dim.
pose proof(Yc56 u f3 acc out ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)(proj1 M))Au Ou ltac:(lia)Room Finish)as Done.
intros a Old Outside.
assert(Floor:YaK(w2n a+8)(globals b))by(exists hp;split;[exact Heap|lia]).
destruct(Yc4x b u rootsbuf n a M Floor Cap Init Old ltac:(lia)Loop)as(Keep&_).
assert(Below:w2n a+8<=w2n acc)by lia;change(memory f3 a=memory s a);rewrite(Done a(or_introl Below)Outside);exact Keep.
Qed.
Definition Yc5B:=DecCall(strlit "acc")One(strlit "alloc")[panLang.Const(n2w 32)]Yc59.
Definition Yc5C:exp 64:=Panop Mul[panLang.Const(n2w 24);panLang.Const(n2w 32)].
Definition Yc5D:=DecCall roots One(strlit "alloc")[Yc5C]Yc5B.
Theorem Yc5E {F}(s t:state 64 F)hp out n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_merkleize_progressive,s)=(Some(panSem.Return ret),t) ->Yc4Z s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(Yc58 s t Yc5D hp ret M H E)as(b&fin&Mb&Lb&Db&B&End).
assert(Hb:Yn b hp)by(unfold Yn;rewrite(f_equal snd Db:globals b=globals s);exact H).
destruct(Yc57 b fin roots Yc5C Yc5B 768 hp ret Mb Hb Fit ltac:(vm_compute;reflexivity)eq_refl B)as(c&f&Mc&Lc&MemC&Hc&Size&Lim&Body&EndC).
set(acc:=Yac hp(n2w 768))in*.
destruct(Yc57 c f(strlit "acc")(panLang.Const(n2w 32))Yc59 32 acc ret Mc Hc Lim ltac:(vm_compute;reflexivity)eq_refl Body)as(d&last&Md&Ld&MemD&Hd&AcRoom&Hi&Tail&EndD).
assert(Rd:Ya d roots hp)by(unfold Ya;rewrite Ld,Lc,!FLOOKUP_UPDATE;reflexivity).
assert(Ad:Ya d(strlit "acc")acc)by(unfold Ya;rewrite Ld,FLOOKUP_UPDATE;reflexivity).
assert(Od:Ya d(strlit "out")out)by(unfold Ya;rewrite Ld,Lc,Lb,!FLOOKUP_UPDATE;exact O).
assert(Nd:Ya d(strlit "n")(n2w n))by(unfold Ya;rewrite Ld,Lc,Lb,!FLOOKUP_UPDATE;exact Nw).
pose proof(Yc5A d last hp acc out(Yac acc(n2w 32))n ret Md Rd Ad Od Nd Hd Hi Cap Size AcRoom Room Tail)as W.
intros a Old Outside;rewrite End,EndC,EndD,(W a Old Outside),MemD,MemC,(f_equal fst Db:memory b=memory s);reflexivity.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qax Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import Qdd QaS QhC QtE QnV Qh8 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfC QaS QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QaHp QaHy QaHw Qc4 QaHz QaI0 QaI1 QaI2 QaHt QaGm QaHj QaHk.
Definition Yc5F tail:=DecCall(strlit "pk")(Comb[One;One])(strlit "pack_bytes")[loc "p";loc "n"]tail.
Lemma Yc5G {F}(s t:state 64 F)tail hp n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->evaluate(Yc5F tail,s)=(Some(panSem.Return ret),t) ->let count:=(n+31)/32 in exists(b fin:state 64 F),mapped b/\ locals b=locals s|+(strlit "pk",panSem.RStruct[ValWord hp;ValWord(n2w count)]) /\ YaK(w2n hp)(globals b) /\FLOOKUP(globals b)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk") /\ YdS s b(w2n hp)(count*32) /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Nw Cap E;cbv zeta;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&val&z&fin&Args&L&Run&Tail& ->).
cbn[extra.OPT_MMAP]in Args;change(eval s(loc "n")=Some(ValWord(n2w n)))in Nw;rewrite Nw in Args;destruct(eval s(loc "p"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "pack_bytes")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_pack_bytes,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?x)=_=>set(en:=x)in*end.
assert(Ne:Ya en(strlit "n")(n2w n))by(unfold en,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yc4G en z hp n val(proj1 M)H Fit Ne ltac:(change(2^32)with 4294967296 in Cap;change(dimword 64)with 18446744073709551616;lia)Run)as(-> &_&_&W).
lazymatch type of Tail with evaluate(_,?x)=_=>exists x,fin end;split;[exact(YI _ _ _ _ Run M)|];split;[reflexivity|];split.
- refine(Yql _(Ytj _)YbzM(YbzN _) (Yh guestFn_pack_bytes)ltac:(vm_compute;reflexivity)en z _ M _ Run Logic.I).
exists hp;split;[exact H|lia].
- split;[|exact(conj W(conj Tail eq_refl))].
destruct length_path_checks as(_&Entries&_);exact(Yap _ _ Entries(Yh guestFn_pack_bytes,en)(proj1 M)eq_refl _ _ Run).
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QaHp QaHy QaHw Qc4 QaHz QaI0 QaI1 QaI2 QaHt QaGm QaHj QaI9 QaI7.
Definition Yc5H tail:=DecCall(strlit "mark")One(strlit "heap_mark")[](Yc5F tail).
Definition Yc5I i:exp 64:=RField i(loc "pk").
Lemma Yc5J {F}(s t:state 64 F)tail hp out n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "out")out ->n<=2^32 ->evaluate(Yc5H tail,s)=(Some(panSem.Return ret),t) ->let count:=(n+31)/32 in exists(b fin:state 64 F)next,mapped b/\w2n hp<=w2n next<=w2n Yy/\Yn b next/\ eval b(Yc5I 1)=Some(ValWord(n2w count)) /\Ya b(strlit "out")out/\Ya b(strlit "n")(n2w n) /\ FLOOKUP(globals b)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk") /\ YdS s b(w2n hp)(count*32) /\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit Nw O Cap E;cbv zeta.
destruct(Yc58 s t(Yc5F tail)hp ret M H E)as(c&last&Mc&L&Data&Pack&End).
assert(Hc:Yn c hp)by(unfold Yn;rewrite(f_equal snd Data:globals c=globals s);exact H).
assert(Nc:Ya c(strlit "n")(n2w n))by(unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nw).
destruct(Yc5G c last tail hp n ret Mc Hc Fit Nc Cap Pack)as(b&fin&Mb&Lb& (next&Hn&Size) &Sc&W&Body&End2).
exists b,fin,next;split;[exact Mb|];split;[exact Size|];split;[exact Hn|];split.
- cbn[Yc5I eval loc];rewrite Lb,FLOOKUP_UPDATE;reflexivity.
- split;[unfold Ya;rewrite Lb,L,!FLOOKUP_UPDATE;exact O|];split;[unfold Ya;rewrite Lb,FLOOKUP_UPDATE;exact Nc|].
split;[rewrite Sc,(f_equal snd Data:globals c=globals s);reflexivity|];split;[intros a Sep;rewrite(W a Sep),(f_equal fst Data:memory c=memory s);reflexivity|].
exact(conj Body(eq_trans End End2)).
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QaD QhC QtE QnV Qaz Qh8 Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaY QaZ QU.
Import asm.
Import Qw4 QaD.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QaHj QaHy Qc4 QaHz QaI0 QaI1 QaI2 QaI8 QaHw QaHp QaHk QaHl QaIA QaI9 QaHn QaI5.
Definition Yc5K limit:=discard "merkleize"[Yc5I 0;Yc5I 1;limit;loc "out"].
Definition release_return:=Seq Yc4z(panLang.Return(panLang.Const(n2w 0))).
Lemma Yc5L {F}(s t:state 64 F)limit tail hp out n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(Yc5H(Seq(Yc5K limit)tail),s)=(Some(panSem.Return ret),t) ->exists(u fin:state 64 F),mapped u/\Ya u(strlit "out")out/\Ya u(strlit "n")(n2w n) /\ FLOOKUP(globals u)(strlit "ssz_len_chunk")=FLOOKUP(globals s)(strlit "ssz_len_chunk") /\ Yc4Z s u hp out/\evaluate(tail,u)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros M H Fit O Nw Cap Room E;destruct(Yc5J s t _ hp out n ret M H Fit Nw O Cap E)as(b&fin&next&Mb&Range&Hn&Count&Ob&Nb&Sc&Tmp&Body&End).
destruct(YaE(Yc5K limit)_ _ _ _ eq_refl Body)as(u&Merge&Tail).
pose proof(Yc4p b u(Yc5I 0)(Yc5I 1)limit(loc "out")next out((n+31)/32) (proj1 Mb)Hn(proj2 Range)Ob Count ltac:(change(2^32)with 4294967296 in Cap;change(2^58)with 288230376151711744;lia)Room Merge)as W.
pose proof(proj1(YyN _ _ _ _ Merge))as L.
exists u,fin;split;[exact(YI _ _ _ _ Merge Mb)|];split;[unfold Ya;rewrite L;exact Ob|];split;[unfold Ya;rewrite L;exact Nb|].
split;[destruct length_path_checks as(_&Entries&_);rewrite(Yap _ _ Entries(Yc5K limit,b)(proj1 Mb)eq_refl _ _ Merge);exact Sc|].
split;[intros a Old Outside;rewrite(W a ltac:(lia)Outside);apply Tmp;left;exact Old|exact(conj Tail End)].
Qed.
Theorem Yc5M {F}(s t:state 64 F)hp out n ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(Yh guestFn_htr_bytes_vector,s)=(Some(panSem.Return ret),t) ->Yc4Z s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(N.le_gt_cases n 32)as[Small|Large].
- intros a _ Outside;exact(Yc3Z s t n out ret(proj1 M)O Nw Small Room E a Outside).
- change(evaluate(Seq(If chunk_guard(Yc3T(loc "n"))panLang.Skip)Yc3Y,s)=(Some(panSem.Return ret),t))in E.
assert(Test:eval s chunk_guard=Some(ValWord(n2w 0))).
{ cbn[chunk_guard eval loc];rewrite Nw;cbn[ValWord word_cmp];rewrite word_lo_w2n;change(w2n(n2w 32:word 64))with 32.
rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^32)with 4294967296 in Cap;lia).
assert(B:(32<? n)=true)by(apply N.ltb_lt;lia);rewrite B;reflexivity. }
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite Test in E;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in E;rewrite(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
destruct(Yc5L s t(Yc5I 1)release_return hp out n ret M H Fit O Nw Cap Room E)as(u&fin&Mu&_&_&_&W&Tail&End).
destruct(YaE Yc4z _ _ _ _ eq_refl Tail)as(z&Rel&R).
intros a Old Outside;rewrite End,(YpX _ _ _ R);change(memory z a=memory s a);rewrite(Yc51 u z(proj1 Mu)Rel);exact(W a Old Outside).
Qed.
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
Import QN QT QJ QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK QaN QaX Qa3 Qa6 Qad Qaa Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qaz Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QaY QaZ Qaa QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Qaa Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh QaHj QaHy Qc4 QaHz QaI0 QaI1 QaI2 QaI8 QaHp Qrd QaHl QaIB QaHn QaHw.
Lemma Yc5N {F}(s t:state 64 F)src dest out:code s=Yi ->eval s dest=Some(ValWord out) ->w2n out+32<=dimword 64 ->evaluate(discard "htr_u64_at"[src;dest],s)=(None,t) ->YdS s t(w2n out)32.
Proof.
intros C O Room E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O in Args;destruct(eval s src);[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htr_u64_at")=Some([(strlit "p",One);(strlit "out",One)],(Yh guestFn_htr_u64_at,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc3V en z out rv C _ Room Run)end.
unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Yc5O {F}(s t:state 64 F)src Yc5P dest hp out n:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->eval s dest=Some(ValWord out) ->eval s Yc5P=Some(ValWord(n2w n)) ->n<=2^32 ->w2n out+32<=dimword 64 ->evaluate(discard "htr_bytes_vector"[src;Yc5P;dest],s)=(None,t) ->Yc4Z s t hp out.
Proof.
intros M H Fit O Nw Cap Room E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite O,Nw in Args;destruct(eval s src);[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htr_bytes_vector")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_htr_bytes_vector,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?en)=_=>refine(Yc5M en z hp out n rv M H Fit _ _ Cap Room Run)end.
all:unfold Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Definition Yc5Q(width:N)(dst:exp 64):=match Yzh(strlit "ch")dst with Some off=>off+32<=?width|None=>false end.
Lemma Yc5R {F}(s:state 64 F) (ptr a:word 64)width e:Ya s(strlit "ch")ptr ->w2n ptr+width<=dimword 64 ->w2n a+8<=w2n ptr ->Yc5Q width e=true ->exists dst,eval s e=Some(ValWord dst) /\w2n a+8<=w2n dst/\w2n dst+32<=dimword 64.
Proof.
intros Ch Room Old;unfold Yc5Q;destruct(Yzh _ _)as[k|]eqn:K;[|discriminate];intro Test;apply N.leb_le in Test.
exists(ptr+n2w k)%w;split;[exact(YaeB _ _ _ _ _ K Ch)|rewrite Yo by lia;lia].
Qed.
End QaIC.
Module QaID.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QhK Qdc QaN QdR QaX Qa3 Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QeT QaY QhT QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh Qfm Qfa Qcg QbH QaHj QaHy Qc4 QdR QaHz QaI1 QaI2 QaI8 QaHp QaHl QaHn QaHw QaIC QaI5 QaI7 QaI0 QaIB.
Inductive hash_field:=WordField(src dst:exp 64)|VectorField(src:exp 64)(len:word 64)(dst:exp 64)|CopyField(src dst:exp 64).
Definition Yc5S op:=match op with|WordField src dst=>discard "htr_u64_at"[src;dst] |VectorField src len dst=>discard "htr_bytes_vector"[src;panLang.Const len;dst] |CopyField src dst=>discard "memcpy"[dst;src;panLang.Const(n2w 32)]end.
Definition field_fits width op:=match op with|WordField _ dst|CopyField _ dst=>Yc5Q width dst|VectorField _ len dst=>(w2n len<=?2^32) &&Yc5Q width dst end.
Definition Yc5T p:=invokes_name(strlit "htr_u64_at")p||invokes_name(strlit "htr_bytes_vector")p||invokes_name(strlit "memcpy")p||Yc4o p.
Example field_writers_excluded:forallb(YaG Yc5T Qc4.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example field_observed op:Yc5T(Yc5S op)=true.
Proof. destruct op;reflexivity. Qed.
Lemma field_frame {F}(s t:state 64 F)hp ch a width op:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n a+8<=w2n hp ->Ya s(strlit "ch")ch ->w2n ch+width<=dimword 64 ->w2n a+8<=w2n ch ->field_fits width op=true ->evaluate(Yc5S op,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M H Limit Heap Ch Room Old;destruct op as[src dst|src len dst|src dst];cbn[field_fits];intros Good E.
- destruct(Yc5R s ch a width dst Ch Room Old Good)as(p&D&Below&Fit);exact(Yc5N s t src dst p(proj1 M)D Fit E a(or_introl Below)).
- apply andb_true_iff in Good as(Cap&Offset);apply N.leb_le in Cap;destruct(Yc5R s ch a width dst Ch Room Old Offset)as(p&D&Below&Fit).
exact(Yc5O s t src(panLang.Const len)dst hp p(w2n len)M H Limit D ltac:(rewrite n2w_w2n;reflexivity)Cap Fit E a Heap(or_introl Below)).
- destruct(Yc5R s ch a width dst Ch Room Old Good)as(p&D&Below&Fit).
exact(QeT.copy_call_range s t dst src(panLang.Const(n2w 32))p 32(proj1 M)D eq_refl ltac:(vm_compute;reflexivity)Fit E a(or_introl Below)).
Qed.
Definition Yc5U slots:=discard "merkleize"[loc "ch";panLang.Const(n2w slots);panLang.Const(n2w slots);loc "out"].
Fixpoint emit_fields slots(ops:list hash_field):prog 64:=match ops with|[]=>Seq(Yc5U slots)release_return|op::xs=>Seq(Yc5S op)(emit_fields slots xs)end.
Fixpoint quote_fields(p:prog 64):list hash_field:=match p with|Seq(panLang.Call _ f args)q=>if bool_decide(f=strlit "htr_u64_at")then match args with[src;dst]=>WordField src dst::quote_fields q|_=>[]end else if bool_decide(f=strlit "htr_bytes_vector")then match args with[src;panLang.Const len;dst]=>VectorField src len dst::quote_fields q|_=>[]end else if bool_decide(f=strlit "memcpy")then match args with[dst;src;_]=>CopyField src dst::quote_fields q|_=>[]end else[] |_=>[]end.
Definition Yc5V slots ops:=DecCall(strlit "mark")One(strlit "heap_mark")[] (DecCall(strlit "ch")One(strlit "alloc")[Panop Mul[panLang.Const(n2w slots);panLang.Const(n2w 32)]](emit_fields slots ops)).
Definition Yc5W(p:prog 64):=match p with DecCall _ _ _ _(DecCall _ _ _ _ q)=>quote_fields q|_=>[]end.
Definition Yc5X slots p:=let ops:=Yc5W p in p=Yc5V slots ops/\forallb(field_fits(slots*32))ops=true/\ check_marks[]p=true/\Yg2 p=true/\excludes_site YmN YmT p=true.
End QaID.
Module QaIE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaI.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QhK QaN QaX Qa3 Qax Qa6 Qad Qbb QQ QbJ.
Import Parameters.
Import lemmas.
Import QhC QtE QnV Qbc Qh8 Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import QfC QaP QU.
Import asm.
Import Qw4.
Local Definition decoder:=Yh guestFn_decode_payload.
Import QaGN Qbf Qa6m.
Import Q4L Q3t Q6z QaGR Q3n Qgv QaGS QaGT QaGQ QaGV QaGa QaGb QaGc QaGd QaGf QaGe QaGg QaGh QaGW.
Import list.
Import ffi.
Import HostMemory GasLimit.
Import SourceSemantics.
Import Q3S QaH2 QaGy QaH3 QMc QaH4 QaH6 QaH7 QaH8 QaHC QaH9 QaHf QaHi Qgh QaHg QaHh.
Import alignment.
Import QaHl QaHm QaHn QaHq QaHu QaHv QaHt QaHw.
Definition Yc5Y key(size:exp 64)(tail:prog 64):=DecCall(strlit "mark")One(strlit "heap_mark")[] (DecCall key One(strlit "alloc")[size]tail).
Lemma Yc5Z {F}(s t:state 64 F)key size tail hp out bytes ret:key<>strlit "out" ->mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "out")out ->bytes<dimword 64 -> (forall b:state 64 F,eval b size=Some(ValWord(n2w bytes))) ->evaluate(Yc5Y key size tail,s)=(Some(panSem.Return ret),t) ->exists(b fin:state 64 F),reached(Yc5Y key size tail)s tail b/\Ya b key hp/\Ya b(strlit "out")out/\ w2n hp+bytes<=dimword 64/\memory b=memory s/\evaluate(tail,b)=(Some(panSem.Return ret),fin) /\memory t=memory fin.
Proof.
intros Ne M H Fit O Small Size E;set(p:=Yc5Y key size tail).
destruct(Yr9 _ _ _ _ _ p s s t ret(reached_root p s)E)as(vs&pc&ls&sh&val&z&f1&Args&Look&_&Mark&_&At&Body& ->).
injection Args as<-;assert(Fn:FLOOKUP Yi(strlit "heap_mark")=Some([],(Yh guestFn_heap_mark,One)))by(vm_compute;reflexivity).
rewrite(proj1 M)in Look;pose proof(Qw4.lookup_body _ _ _ _ _ _ _ _ Fn Look)as ->.
pose proof(YdA _(Yb2 2)(Yh guestFn_heap_mark)eq_refl(set_locals ls(dec_clock s))z _(proj1 M)Mark)as Data.
lazymatch type of Body with evaluate(_,?x)=_=>set(c:=x)in*end.
assert(C:code c=Yi)by(exact(YJ p s(proj1 M)_ _ At)).
destruct(Yr9 _ _ _ _ _ p s c f1 ret At Body)as(args&pc2&ls2&sh2&r&y&fin&A&L&_&Call&_&Here&Tail& ->).
cbn[extra.OPT_MMAP]in A;rewrite(Size c)in A;injection A as<-.
unfold lookup_code in L;rewrite C,Yex in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>destruct(YdU en y(n2w bytes)r C eq_refl Call)as(base&Ptr&Room&Limit& -> &Mem&_)end.
change(FLOOKUP(globals z)(strlit "heap_ptr")=Some(ValWord base))in Ptr;rewrite(f_equal snd Data:globals z=globals s)in Ptr;unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
specialize(Room Fit);rewrite w2n_n2w,N.mod_small in Room by exact Small;pose proof(w2n_lt(Yac hp(n2w bytes)))as Dim.
lazymatch type of Tail with evaluate(_,?b)=_=>exists b,fin end;split;[exact Here|];split;[apply YaT|];split.
- unfold c,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;destruct(decide _);congruence||exact O.
- split;[lia|];split;[change(memory y=memory s);exact(eq_trans Mem(f_equal fst Data))|exact(conj Tail eq_refl)].
Qed.
End QaIE.
