From Candidate Require Import ProofBatch0044 ProofBatch0012 ProofBatch0000 ProofBatch0007 ProofBatch0036 ProofBatch0035 ProofBatch0003 ProofBatch0001 ProofBatch0029 ProofBatch0010 ProofBatch0026 ProofBatch0028 ProofBatch0039 ProofBatch0005 ProofBatch0024 ProofBatch0004 ProofBatch0025 ProofBatch0034 ProofBatch0032 ProofBatch0002 ProofBatch0030 ProofBatch0006 ProofBatch0040 ProofBatch0023 ProofBatch0013 ProofBatch0045 ProofBatch0037 ProofBatch0042 ProofBatch0021 ProofBatch0064 ProofBatch0059 ProofBatch0011 ProofBatch0043 ProofBatch0027 ProofBatch0049 ProofBatch0041 ProofBatch0033 ProofBatch0050 ProofBatch0065 ProofBatch0022 ProofBatch0063 ProofBatch0055 ProofBatch0047 ProofBatch0054 ProofBatch0056 ProofBatch0052 ProofBatch0038 ProofBatch0058 ProofBatch0051 ProofBatch0046 ProofBatch0018 ProofBatch0031 ProofBatch0017 ProofBatch0020 ProofBatch0014 ProofBatch0053 ProofBatch0062 ProofBatch0061 ProofBatch0060 ProofBatch0009 ProofBatch0057 ProofBatch0019 ProofBatch0008.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.n_bit.words Require lemmas.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
Module QapD.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbe QaB QQ.
Import lemmas.
Import Qtj Qse Qnj.
Import Parameters.
Import Qnj QaP QqW.
Import Parameters.
Import QqW Qnj QgE QaB Qgb.
Import QaX QAn QbL Qzz Qa6I Qa6H.
Import alignment.
Import QAn Qalp Qaf Qa6 Qalu Q1e Qgb QamP Qzz QqW Qals Qalv QaB QgE QamQ QamO QamM QbB Qa6H Qa6I Qse Qtj QU QamS Qsz Qab.
Theorem YdvA {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydlz s ->aligned 3 hp ->Y5k s h hp out sec live kinds lo key klen level vp vn node ->live node ->kinds node=extension_block ->Ya s(strlit "go")(n2w 0) ->evaluate(Ydlz,s)=(None,t) ->forall w,w2n w<w2n hp ->memory t w=memory s w.
Proof.
intros M B At HAl(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&_)In Kn Go Run.
pose proof(w2n_lt hp)as HpL.
pose proof Pool as(_&_&_&_&_&_&Blocks&_&Mem&_).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YdkD s(w2n hp)lo live kinds node Paths In ltac:(right;exact Kn))as(seg&sl&K32&K40&KsE).
destruct(memory s(node+n2w 48)%w)as[child]eqn:K48.
pose proof Mem as((Graph&_&_&Edges&_) &_).
assert(Lc:YfI live child)by(destruct(Graph node In)as(_&Ed);rewrite Kn in Ed;cbn[YDK]in Ed;rewrite K48 in Ed;exact Ed).
assert(Cn:child<>node)by(pose proof(Edges node In)as En;rewrite Kn in En;rewrite K48 in En;exact En).
unfold Ydlz in Run,At.
destruct(YdW _ _ _ _ _ _ Run)as(v1&u1&A1&R1& ->).
pose proof(Yxc s node 32 seg v1 N K32 A1)as ->.
set(a1:=set_var(strlit "seg")(ValWord seg)s)in*.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ A1 eq_refl))as At1.
assert(N1:Ya a1(strlit "node")node)by(unfold a1;apply Yat;[discriminate|exact N]).
destruct(YdW _ _ _ _ _ _ R1)as(v2&u2&A2&R2& ->).
pose proof(Yxc a1 node 40 sl v2 N1 K40 A2)as ->.
set(a2:=set_var(strlit "sl")(ValWord sl)a1)in*.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ a1 _ A2 eq_refl))as At2.
assert(W2:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->Ya s k w ->Ya a2 k w)by(intros k w X Y W;unfold a2,a1;apply Yat;[congruence|apply Yat;[congruence|exact W]]).
pose proof(YH1 _ _ _ _ _ _ _ R2)as Ck.
destruct(Yhp _ _ _ _ _ _ _ R2)as(vs&b&ls&sh&pv&z&u3&Args&Look&Cpl&Rest& ->).
assert(Seg2:Ya a2(strlit "seg")seg)by(unfold a2;apply Yat;[discriminate|apply YaT]).
assert(Sl2:Ya a2(strlit "sl")sl)by apply YaT.
assert(K2:Ya a2(strlit "key")key)by(apply W2;[discriminate..|exact K]).
assert(Lv2:Ya a2(strlit "level")level)by(apply W2;[discriminate..|exact Lv]).
assert(Kl2:Ya a2(strlit "klen")klen)by(apply W2;[discriminate..|exact Kl]).
assert(Lk:lookup_code Yi(strlit "common_prefix_length")vs=Some(b,(ls,sh)))by(rewrite<-C;exact Look).
pose proof(YPG(strlit "common_prefix_length")eq_refl vs b ls sh Lk(set_locals ls(dec_clock a2))z _ C Cpl)as Obs.
assert(Enter:QJ.entry_call a2(strlit "common_prefix_length")[lv "seg";lv "sl";key_at;key_rest]b ls sh)by(exists vs;split;[exact Args|split;[exact Look|exact Ck]]).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args;rewrite Seg2,Sl2,K2,Lv2,Kl2 in Args;cbn in Args;injection Args as<-.
unfold lookup_code in Look;change(code a2)with(code s)in Look;rewrite C,Qa6I.prefix_decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Cpl with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Al:Ya en(strlit "al")sl/\Ya en(strlit "bl")(klen-level)%w)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct(Yb1M en z sl(klen-level)%w pv C(proj1 Al)(proj2 Al)Cpl)as(pl& -> &B1&B2).
rewrite(YdlX klen level Le),w2n_n2w,N.mod_small in B2 by(pose proof(w2n_lt klen);lia).
lazymatch type of Rest with evaluate(_,?st)=_=>set(a3:=st)in*end.
assert(Mem3:memory a3=memory s)by exact(f_equal fst Obs).
assert(G3:globals a3=globals s)by exact(f_equal snd Obs).
destruct(evaluate_invariants _ _ _ _ Cpl)as(D3&_&Be3&_).
assert(W3:forall k w,k<>strlit "seg" ->k<>strlit "sl" ->k<>strlit "pl" ->Ya s k w ->Ya a3 k w).
{ intros k w X Y Z W;unfold a3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact(W2 k w X Y W)]. }
assert(Pl3:Ya a3(strlit "pl")pl)by apply YaT.
assert(Sl3:Ya a3(strlit "sl")sl)by(unfold a3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Sl2]).
assert(G:eval a3(Cmp asm.Equal(lv "pl")(lv "sl"))=Some(ValWord(if bool_decide(pl=sl)then n2w 1 else n2w 0)))by(cbn[eval lv];rewrite Pl3,Sl3;reflexivity).
pose proof(reached_child _ _ _ _ _ _ At2(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter Cpl eq_refl eq_refl))as At3.
pose proof(reached_child _ _ _ _ _ _ At3(branch_run _ _ _ a3 _ G))as AtB.
assert(Kp:Ya a3(strlit "key")key)by(apply W3;[discriminate..|exact K]).
assert(Klp:Ya a3(strlit "klen")klen)by(apply W3;[discriminate..|exact Kl]).
assert(Lvp:Ya a3(strlit "level")level)by(apply W3;[discriminate..|exact Lv]).
assert(Np:Ya a3(strlit "node")node)by(apply W3;[discriminate..|exact N]).
assert(Vpp:Ya a3(strlit "vptr")vp)by(apply W3;[discriminate..|exact Vp]).
assert(Vnp:Ya a3(strlit "vlen")vn)by(apply W3;[discriminate..|exact Vn]).
assert(Gop:Ya a3(strlit "go")(n2w 0))by(apply W3;[discriminate..|exact Go]).
assert(Segp:Ya a3(strlit "seg")seg)by(unfold a3,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Seg2]).
assert(Pool3:Yng a3 h hp out sec live kinds)by exact(YdlJ s a3 h hp out sec live kinds Mem3 G3 Pool).
assert(Paths3:Yhq a3(w2n hp)lo live kinds)by exact(YdlV s a3 _ _ _ _ Mem3 D3 Be3 Paths).
assert(Ks3:Yq5 a3(w2n hp)lo live kinds key klen)by exact(YdlW s a3 _ _ _ _ _ _ Mem3 D3 Be3 Ks).
destruct(bool_decide(pl=sl))eqn:Eq.
- rewrite Yri in Rest by exact G.
pose proof(YGg Ydlx ltac:(vm_compute;reflexivity)a3 u3 None(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C)Rest)as Same.
intros w _;change(memory u3 w=memory s w);rewrite(f_equal(@memory 64 F)Same:memory u3=memory a3),Mem3;reflexivity.
- assert(Ne:pl<>sl)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
rewrite Ym8 in Rest by exact G.
unfold Ydly in Rest.
assert(LtS:w2n pl<w2n sl)by(destruct(N.eq_dec(w2n pl)(w2n sl))as[E0|E0];[exfalso;apply Ne;rewrite<-(n2w_w2n pl),<-(n2w_w2n sl),E0;reflexivity|lia]).
pose proof(YH1 _ _ _ _ _ _ _ Rest)as Ck2.
destruct(Yhp _ _ _ _ _ _ _ Rest)as(vs2&b2&ls2&sh2&bv&z5&u5&Args2&Look2&Split&Cont& ->).
assert(Enter2:QJ.entry_call a3(strlit "_split_extension")[lv "node";key_at;key_rest;lv "vptr";lv "vlen";lv "pl"]b2 ls2 sh2)by(exists vs2;split;[exact Args2|split;[exact Look2|exact Ck2]]).
pose proof(reached_child _ _ _ _ _ _ AtB(bound_run _ _ _ _ _ _ _ _ _ Enter2))as AtS.
assert(D2:FLOOKUP Yi(strlit "_split_extension")=Some([(strlit "node",One);(strlit "rk",One);(strlit "rl",One);(strlit "vptr",One);(strlit "vlen",One);(strlit "pl",One)],(Yh guestFn__split_extension,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP eval key_at key_rest lv]in Args2;rewrite Np,Kp,Lvp,Klp,Vpp,Vnp,Pl3 in Args2;cbn in Args2;rewrite !(proj1 WORD_ADD_0)in Args2;injection Args2 as<-.
unfold lookup_code in Look2;change(code a3)with(code z)in Look2.
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C),D2 in Look2;destruct(_&&_)%bool in Look2;[injection Look2 as<- <- <-|discriminate Look2].
lazymatch type of Split with evaluate(_,?st)=_=>set(c:=st)in*end.
assert(Hc:Ya c(strlit "node")node/\Ya c(strlit "rk")(key+level)%w/\Ya c(strlit "rl")(klen-level)%w/\ Ya c(strlit "vptr")vp/\Ya c(strlit "vlen")vn/\Ya c(strlit "pl")pl).
{ unfold c,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hc as(Hn&Hrk&Hrl&Hvp&Hvn&Hpl).
assert(Pc:Yng c h hp out sec live kinds)by exact Pool3.
assert(Pac:Yhq c(w2n hp)lo live kinds)by exact Paths3.
assert(Ksc:Yq5 c(w2n hp)lo live kinds(key+level)%w(klen-level)%w).
{ rewrite(YdlX klen level Le);rewrite<-(n2w_w2n level)at 1.
change(Yq5 a3(w2n hp)lo live kinds(key+n2w(w2n level))%w(n2w(w2n klen-w2n level))).
exact(YdkI a3 _ lo live kinds key klen(w2n level)HpL Ks3 Le). }
assert(LeR:w2n pl<=w2n(klen-level)%w)by(rewrite(YdlX klen level Le),w2n_n2w,N.mod_small by(pose proof(w2n_lt klen);lia);lia).
assert(Lsl:forall key' len',memory c(node+n2w 32)%w=panSem.Word key' ->memory c(node+n2w 40)%w=panSem.Word len' ->w2n pl<w2n len').
{ intros key' len' _ L40;change(memory a3(node+n2w 40)%w=panSem.Word len')in L40;rewrite Mem3,K40 in L40;injection L40 as<-;exact LtS. }
destruct(Ydlr start c z5 h hp out sec live kinds node(key+level)%w(klen-level)%w pl vp vn bv lo M B AtS Pc HAl In Kn V Hn Hrk Hrl Hpl Hvp Hvn Pac Ksc LeR Lsl Split)as(-> & (hp1&more&ks&P1&Rh1&G1&Up1&Old1&Q1) &Dz5&Bz5&Fz5).
assert(Dm5:memaddrs z5=memaddrs s)by(rewrite Dz5;exact D3).
assert(Be5:be z5=be s)by(rewrite Bz5;exact Be3).
assert(Mm5:forall a,w2n a<w2n hp ->memory z5 a=memory s a)by(intros a A0;rewrite Fz5 by exact A0;change(memory a3 a=memory s a);rewrite Mem3;reflexivity).
set(e:=set_var(strlit "br")(ValWord hp)(set_locals(locals a3)z5))in Cont.
assert(We:forall k w,k<>strlit "br" ->Ya a3 k w ->Ya e k w)by(intros k w X W;unfold e;apply Yat;[congruence|exact W]).
assert(Br5:Ya e(strlit "br")hp)by apply YaT.
assert(Pe1:Yng e h hp1 out sec more ks)by exact P1.
assert(Qe1:Yhq e(w2n hp1)lo more ks)by exact Q1.
assert(PlE:Ya e(strlit "pl")pl)by(apply We;[discriminate|exact Pl3]).
assert(GE:exists w0,eval e(Cmp asm.Lower(panLang.Const(n2w 0))(lv "pl"))=Some(ValWord w0))by(eexists;cbn[eval lv];unfold Ya in PlE;rewrite PlE;reflexivity).
destruct(Ydlp e _ _ _ u5 GE Cont)as(gw&Gw&Rb).
pose proof(reached_child _ _ _ _ _ _ AtB(continuation_run _ _ _ _ _ _ _ _ _ _ _ Enter2 Split eq_refl eq_refl))as AtC.
pose proof(reached_child _ _ _ _ _ _ AtC(branch_run _ _ _ e _ Gw))as AtW.
destruct(negb(bool_decide(gw=n2w 0))).
+destruct(Yql _ _ _ _ _ Rb)as(vs3&pc3&ls3&rt3&v3&z6&Args3&Look3&Call3& ->).
assert(Ck3:clock e<>0).
{ intro Z0;unfold Ydlu in Rb;rewrite evaluate_eqn in Rb;cbn[evaluate_body]in Rb;rewrite Args3,Look3,Z0 in Rb;discriminate Rb. }
assert(Enter3:QJ.entry_call e(strlit "node_new_ext")_ pc3 ls3 rt3)by(exists vs3;split;[exact Args3|split;[exact Look3|exact Ck3]]).
pose proof(reached_child _ _ _ _ _ _ AtW(called_run _ _ _ _ _ _ _ Enter3))as AtX.
assert(D3x:FLOOKUP Yi(strlit "node_new_ext")=Some([(strlit "nib",One);(strlit "nlen",One);(strlit "child",One)],(Yh guestFn_node_new_ext,One)))by(vm_compute;reflexivity).
assert(Se:Ya e(strlit "seg")seg)by(apply We;[discriminate|exact Segp]).
assert(Pe:Ya e(strlit "pl")pl)by(apply We;[discriminate|exact Pl3]).
cbn[extra.OPT_MMAP eval lv]in Args3;rewrite Se,Pe,Br5 in Args3;injection Args3 as<-.
unfold lookup_code in Look3;change(code e)with(code z5)in Look3.
rewrite(eq_trans(evaluate_code_invariant _ _ _ _ Split)(eq_trans(evaluate_code_invariant _ _ _ _ Cpl)C)),D3x in Look3;destruct(_&&_)%bool in Look3;[injection Look3 as<- <- <-|discriminate Look3].
lazymatch type of Call3 with evaluate(_,?st)=_=>set(c3:=st)in*end.
assert(Hx:Ya c3(strlit "nib")seg/\Ya c3(strlit "nlen")pl/\Ya c3(strlit "child")hp).
{ unfold c3,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hx as(X1&X2&X3).
assert(Pc3:Yng c3 h hp1 out sec more ks)by exact P1.
destruct(Ydk9 start c3 z6 h hp1 out sec more ks seg pl hp v3 M B AtX Pc3 Rh1 X1 X2 X3 Call3)as(_&_&Old&_).
intros w Small;change(memory z6 w=memory s w);rewrite Old by lia;exact(Mm5 w Small).
+destruct(YcZ _ _ _ _ Rb)as(rv&Rv& ->);exact Mm5.
Qed.
End QapD.
Module QapE.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qbe QaB QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj QaP Qaa.
Import Parameters.
Import Qnj QgE QaB QLr Qgb.
Import QaX QAn QbL Qzz QWl.
Import alignment.
Import QAn QWl Qalp Qaf Qa6 Q1e Qgb Qzz QaSk Qalv QaB QgE QamQ QD8 QaZ QU QLr QapB QapC QapD QamS.
Theorem YdvB {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydm3 s ->aligned 3 hp ->Y5k s h hp out sec live kinds lo key klen level vp vn node ->live node ->Ya s(strlit "go")(n2w 0) ->evaluate(Ydm3,s)=(None,t) ->forall w,w2n w<w2n hp ->~YwV live kinds w ->memory t w=memory s w.
Proof.
intros M B At HAl Pre In Go Run.
pose proof Pre as(Pool&_&_&_&_&K&Kl&Lv&Vp&Vn&N&_).
pose proof Pool as(_&_&_&_&_&_&_&_&Mem&_).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
unfold Ydm3 in Run,At.
destruct(YdW _ _ _ _ _ _ Run)as(vk&u&Ek&Body& ->).
pose proof(Ybg _ _ _(n2w 0)N)as A0;unfold increment in A0.
destruct(YZ0 s _ _ vk A0 Ek)as(tag& -> &Mt).
rewrite(proj1 WORD_ADD_0)in Mt.
assert(Tag:tag=YmN(kinds node)).
{ destruct Mem as((Graph&_) &_);destruct(Graph node In)as(T&_);rewrite Mt in T;exact T. }
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Ek eq_refl))as At1.
set(s1:=set_var(strlit "k")(ValWord tag)s)in Body.
assert(W1:forall k0 w,k0<>strlit "k" ->Ya s k0 w ->Ya s1 k0 w)by(intros k0 w X W;unfold s1;apply Yat;[congruence|exact W]).
assert(K1:Ya s1(strlit "k")tag)by apply YaT.
destruct(Ya2 _ _ _ _ Body)as(u1&Gd&Rest1).
assert(G0:eval s1(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(tag=n2w 0)then n2w 1 else n2w 0)))by(pose proof K1 as K1';unfold Ya in K1';cbn[eval lv];rewrite K1';reflexivity).
assert(NH:kinds node<>hashed_block).
{ intro Hk;rewrite Hk in Tag;cbn in Tag;subst tag.
refine(Ydm5(Cmp asm.Equal(lv "k")(panLang.Const(n2w 0)))[panLang.Const(n2w 2)]s1 u1(n2w 1)C _ _ Gd); [rewrite G0;reflexivity|intro E0;apply(f_equal w2n)in E0;vm_compute in E0;discriminate E0]. }
pose proof(YID _ _ s1 u1 C Gd)as ->.
pose proof(reached_child _ _ _ _ _ _ At1(seq_right_run _ _ _ _ Gd))as At2.
destruct(Ya2 _ _ _ _ Rest1)as(u2&Inv&Disp).
pose proof(reached_child _ _ _ _ _ _ At2(seq_left_run _ _ _))as AtI.
assert(Pre1:Y5k s1 h hp out sec live kinds lo key klen level vp vn node).
{ destruct Pre as(P1&P2&P3&P4&P5&_&_&_&_&_&_&P12).
split;[exact P1|split;[exact P2|split;[exact P3|split;[exact P4|split;[exact P5|]]]]].
split;[apply W1;[discriminate|exact K]|split;[apply W1;[discriminate|exact Kl]|split;[apply W1;[discriminate|exact Lv]|]]].
split;[apply W1;[discriminate|exact Vp]|split;[apply W1;[discriminate|exact Vn]|split;[apply W1;[discriminate|exact N]|exact P12]]]. }
destruct(YdmH s1 u2 h hp out sec live kinds lo key klen level vp vn node C Pre1 In Inv)as(Pre2&Loc2).
assert(W2:forall k0 w,Ya s1 k0 w ->Ya u2 k0 w)by(intros k0 w X;unfold Ya;rewrite Loc2;exact X).
pose proof(reached_child _ _ _ _ _ _ At2(seq_right_run _ _ _ _ Inv))as AtD.
assert(Go2:Ya u2(strlit "go")(n2w 0))by(apply W2,W1;[discriminate|exact Go]).
assert(K2:Ya u2(strlit "k")tag)by(apply W2;exact K1).
intros w Small Apart;change(memory u w=memory s w).
assert(Old:memory u2 w=memory s w).
{ destruct(Ybia s1 u2 node C(W1(strlit "node")node ltac:(discriminate)N)Inv)as(_&Words).
rewrite Words;destruct(decide _)as[Hit|_];[|reflexivity].
exfalso;apply Apart;exists node;split;[exact In|].
pose proof Pool as(_&_&_&_&_&_&Blocks&_).
pose proof(proj1 Blocks node In);pose proof(YkJ(kinds node));pose proof(w2n_lt hp);destruct Hit as[<-|[<-|[<-|[]]]];rewrite Yo by lia;lia. }
rewrite<-Old.
assert(G1:eval u2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 1)))=Some(ValWord(if bool_decide(tag=n2w 1)then n2w 1 else n2w 0)))by(pose proof K2 as K2';unfold Ya in K2';cbn[eval lv];rewrite K2';reflexivity).
assert(G2:eval u2(Cmp asm.Equal(lv "k")(panLang.Const(n2w 2)))=Some(ValWord(if bool_decide(tag=n2w 2)then n2w 1 else n2w 0)))by(pose proof K2 as K2';unfold Ya in K2';cbn[eval lv];rewrite K2';reflexivity).
destruct(kinds node)eqn:Kn;[contradiction| | |].
- cbn in Tag;subst tag;rewrite Yri in Disp by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ u2 _ G1))as AtL.
exact(Ydv6 start u2 u h hp out sec live kinds lo key klen level vp vn node M B AtL HAl Pre2 In Kn Go2 Disp w Small Apart).
- cbn in Tag;subst tag;rewrite Ym8 in Disp by exact G1.
pose proof(reached_child _ _ _ _ _ _ AtD(branch_run _ _ _ u2 _ G1))as AtE1;cbn in AtE1.
rewrite Yri in Disp by exact G2.
pose proof(reached_child _ _ _ _ _ _ AtE1(branch_run _ _ _ u2 _ G2))as AtE;cbn in AtE.
exact(YdvA start u2 u h hp out sec live kinds lo key klen level vp vn node M B AtE HAl Pre2 In Kn Go2 Disp w Small).
- cbn in Tag;subst tag;rewrite Ym8 in Disp by exact G1.
rewrite Ym8 in Disp by exact G2.
pose proof Pre2 as(_&_&_&_&_&_&Kl2&Lv2&_).
assert(GL:eval u2(Cmp asm.Equal(lv "level")(lv "klen"))=Some(ValWord(if bool_decide(level=klen)then n2w 1 else n2w 0)))by(pose proof Kl2 as A;pose proof Lv2 as Bq;unfold Ya in A,Bq;cbn[eval lv];rewrite A,Bq;reflexivity).
unfold Ydm2 in Disp.
destruct(bool_decide(level=klen))eqn:EL.
+rewrite Yri in Disp by exact GL.
exact(Ydv8 u2 u h hp out sec live kinds lo key klen level vp vn node Pre2 In Kn Go2 Disp w Apart).
+rewrite Ym8 in Disp by exact GL.
assert(NeL:level<>klen)by(intro E0;apply(proj2(bool_decide_spec _))in E0;congruence).
apply(f_equal(fun m=>m w)(Ydv9 u2 u(YJ _ _(proj1 M)_ _ AtD)Disp)).
Qed.
Theorem YdvC {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ydm4 s ->aligned 3 hp ->Y5k s h hp out sec live kinds lo key klen level vp vn node ->Ya s(strlit "go")(n2w 0) ->evaluate(Ydm4,s)=(None,t) ->forall w,w2n w<w2n hp ->~YwV live kinds w ->memory t w=memory s w.
Proof.
intros M B At HAl Pre Go Run.
pose proof Pre as(_&_&_&_&_&_&_&_&_&_&N&Lc).
assert(G0:eval s(Cmp asm.Equal(lv "node")(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(node=n2w 0)then n2w 1 else n2w 0)))by(pose proof N as N';unfold Ya in N';cbn[eval lv];rewrite N';reflexivity).
unfold Ydm4 in Run,At.
destruct(bool_decide(node=n2w 0))eqn:E.
- apply(proj1(bool_decide_spec _))in E;subst node.
rewrite Yri in Run by exact G0.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G0))as AtL;cbn in AtL.
intros w Low _;exact(Ydv7 start s t h hp out sec live kinds lo key klen level vp vn M B AtL Pre Go Run w Low).
- rewrite Ym8 in Run by exact G0.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ s _ G0))as AtK;cbn in AtK.
assert(In:live node).
{ destruct Lc as[Z|I];[|exact I].
subst node;exfalso;assert(X:n2w 0=@n2w 64 0)by reflexivity;apply(proj2(bool_decide_spec _))in X;congruence. }
exact(YdvB start s t h hp out sec live kinds lo key klen level vp vn node M B AtK HAl Pre In Go Run).
Qed.
End QapE.
Module QapF.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaZ Qbe QaB QQ.
Import lemmas.
Import QdO Qnj QiN.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj QaB Qgb.
Import QaX QAn QbL Qzz QWl.
Import alignment.
Import QAn QWl Qalp Qaf Qa6 Q1e Qgb Qzz Qalv QamQ QamR QU QamS QaFe QmT QiN QaZ QaB Qbe QaSk QdO.
Import QamT QapE Qsz Qab.
Theorem YdvD {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node slot res:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YdmL s ->YdmP s h hp out sec live kinds lo key klen level vp vn node slot res ->evaluate(YdmL,s)=(None,t) ->forall w,w2n w<w2n hp ->~YwV live kinds w ->memory t w=memory s w.
Proof.
intros M B At(Pre&Sl&Rs&Lr&Cur)Run.
pose proof Pre as(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&Lc).
unfold YdmL in Run,At.
destruct(YdW _ _ _ _ _ _ Run)as(v1&u1&E1&R1& ->).
assert(v1=ValWord(n2w 0))as ->by(cbn in E1;congruence).
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1 eq_refl))as At1.
destruct(YdW _ _ _ _ _ _ R1)as(v2&u2&E2&R2& ->).
assert(v2=ValWord(n2w 0))as ->by(cbn in E2;congruence).
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2 eq_refl))as At2.
destruct(YdW _ _ _ _ _ _ R2)as(v3&u3&E3&R3& ->).
assert(v3=ValWord(n2w 0))as ->by(cbn in E3;congruence).
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3.
destruct(YdW _ _ _ _ _ _ R3)as(v4&u4&E4&R4& ->).
assert(v4=ValWord(n2w 0))as ->by(cbn in E4;congruence).
pose proof(reached_child _ _ _ _ _ _ At3(dec_run _ _ _ _ _ _ E4 eq_refl))as At4.
destruct(Ya2 _ _ _ _ R4)as(s5&Ga&Rest).
pose proof(reached_child _ _ _ _ _ _ At4(seq_right_run _ _ _ _ Ga))as At5.
destruct(QaFf.assigned_value _ _ _ _ Ga)as(vg&Eg& ->).
assert(vg=ValWord(n2w 0))as ->by(cbn in Eg;congruence).
assert(W5:forall k w,k<>strlit "r" ->k<>strlit "next_node" ->k<>strlit "next_slot" ->k<>strlit "next_level" ->k<>strlit "go" ->Ya s k w ->Ya(set_var(strlit "go")(ValWord(n2w 0))(set_var(strlit "next_level")(ValWord(n2w 0)) (set_var(strlit "next_slot")(ValWord(n2w 0))(set_var(strlit "next_node")(ValWord(n2w 0))(set_var(strlit "r")(ValWord(n2w 0))s)))))k w).
{ intros k w X1 X2 X3 X4 X5 W.
apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|exact W]]]]]. }
assert(Pre5:Y5k(set_var(strlit "go")(ValWord(n2w 0))(set_var(strlit "next_level")(ValWord(n2w 0)) (set_var(strlit "next_slot")(ValWord(n2w 0))(set_var(strlit "next_node")(ValWord(n2w 0))(set_var(strlit "r")(ValWord(n2w 0))s)))))h hp out sec live kinds lo key klen level vp vn node).
{ split;[exact Pool|split;[exact Paths|split;[exact V|split;[exact Ks|split;[exact Le|]]]]].
split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact K])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Kl])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Lv])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Vp])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Vn])|split;[(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact N])|exact Lc]]]]]]. }
lazymatch type of Pre5 with Y5k ?st _ _ _ _ _ _ _ _ _ _ _ _ _=>set(s5:=st)in*end.
assert(Go5:Ya s5(strlit "go")(n2w 0))by apply YaT.
destruct(Ya2 _ _ _ _ Rest)as(s6&Ch&Tail).
pose proof(reached_child _ _ _ _ _ _ At5(seq_left_run _ _ _))as AtC.
assert(Site:Ydm6 Ydm4=true)by(vm_compute;reflexivity).
destruct(Ydm8 start s5 Ydm4 hp M B Site AtC(proj1 Pool))as(HAl&_).
destruct(YdmK start s5 s6 h hp out sec live kinds lo key klen level vp vn node M B AtC HAl Pre5 Go5 Ch)as(hp' &more&ks&r&P6&Q6&G6&U6&O6&R6&L6&Fr&Kp&Chs).
destruct(Ya2 _ _ _ _ Tail)as(s7&Wp&Rot).
pose proof Pool as(_&_&_&_&_&_&Blk&_).
assert(Par:slot<>n2w 0 ->exists parent,more parent/\YdmN ks parent slot/\r<>parent).
{ intros Nz;destruct Cur as[Z|(par&Ip&Cs&Np)];[contradiction|].
destruct(O6 par Ip)as(Mp&Kq);exists par;split;[exact Mp|split;[unfold YdmN in*;rewrite Kq;exact Cs|]].
destruct Fr as[->|Fr];[exact Np|].
intro E0;subst r;pose proof(proj1 Blk par Ip);pose proof(YkJ(kinds par));lia. }
assert(Sl6:Ya s6(strlit "slot")slot)by(apply Kp;[now left|(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Sl])]).
assert(Rs6:Ya s6(strlit "result")res)by(apply Kp;[now right|(apply W5;[discriminate|discriminate|discriminate|discriminate|discriminate|exact Rs])]).
pose proof(YdmO s6 s7 h hp' out sec more ks slot r P6 Sl6 R6 Par Wp)as Cells.
intros w Small Apart.
assert(Same6:memory s6 w=memory s w)by(exact(YdvC start s5 s6 h hp out sec live kinds lo key klen level vp vn node M B AtC HAl Pre5 Go5 Ch w Small Apart)).
assert(Same7:memory s7 w=memory s6 w).
{ destruct(classic(memory s7 w=memory s6 w))as[Done|Ne];[exact Done|].
exfalso;apply Apart;destruct(Cells w Ne)as(n&In&L&R);destruct(U6 n In)as[Was|Above];[|lia].
exists n;destruct(O6 n Was)as(_&Eq);rewrite Eq in R;auto. }
lazymatch type of Rot with evaluate(_,_)=(None,?last)=>change(memory last w=memory s w);pose proof(YGg Y6B ltac:(vm_compute;reflexivity)s7 last None(eq_trans(evaluate_code_invariant _ _ _ _ Wp)(eq_trans(evaluate_code_invariant _ _ _ _ Ch)(YJ _ _(proj1 M)_ _ AtC)))Rot)as Eq;rewrite(f_equal(@memory 64 F)Eq:memory last=memory s7),Same7;exact Same6 end.
Qed.
Theorem YdvE {F}(start:state 64 F)h out sec lo key klen vp vn:mapped start ->base_addr start=n2w sourceBase ->forall s t hp live kinds level node slot res,reached QG.entry_call start(While YeD Ydy)s ->YdmP s h hp out sec live kinds lo key klen level vp vn node slot res ->Ya s(strlit "go")(n2w 1) ->evaluate(While YeD Ydy,s)=(None,t) ->forall w,w2n w<w2n hp ->~YwV live kinds w ->memory t w=memory s w.
Proof.
intros M B s;remember(clock s)as fuel eqn:Clock;revert s Clock;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t hp live kinds level node slot res At Inv Go E w Small Apart.
assert(G:eval s YeD=Some(ValWord(n2w 1)))by(cbn[YeD YvE eval];rewrite Go;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;cbn[bool_decide]in E.
destruct(clock s=?0)eqn:C;[discriminate E|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(Ydy,dec_clock s))as[[o|]u]eqn:Row.
- pose proof(YfF Ydy eq_refl _ _ _ Row)as Q;destruct o;try contradiction;discriminate E.
- assert(Site:reached QG.entry_call start Ydy(dec_clock s))by(eapply reached_child;[exact At|eapply while_body_run;[exact G|discriminate|exact C]]).
pose proof Site as Site';pose proof Row as Row';rewrite YdmM in Site',Row'.
pose proof(evaluate_clock _ _ _ _ Row)as Drop;change(clock u<=clock s-1)in Drop.
pose proof(YdvD start(dec_clock s)u h hp out sec live kinds lo key klen level vp vn node slot res M B Site' Inv Row' w Small Apart)as Same.
destruct(YdmU start(dec_clock s)u h hp out sec live kinds lo key klen level vp vn node slot res M B Site' Inv Row')as[Done|(hp' &more&ks&n' &sl' &lv' &rs' &Inv' &Gr&Go')].
+pose proof Done as(_&_&_&_&_&_&_&_&_&Gz).
assert(Stop:eval u YeD=Some(ValWord(n2w 0)))by(cbn[YeD YvE eval];rewrite Gz;reflexivity).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Stop in E;injection E as<-;exact Same.
+assert(Next:reached QG.entry_call start(While YeD Ydy)u)by(eapply reached_child;[exact At|eapply while_next_run;[exact G|discriminate|exact C|exact Row|auto]]).
change(memory u w=memory s w)in Same;rewrite<-Same;apply(IH(clock u)ltac:(lia)u eq_refl t hp' more ks lv' n' sl' rs' Next Inv' Go' E w).
*destruct Gr as(Rise&_);lia.
*intros(n&In&L&R);destruct Gr as(_&Old&Born);destruct(Born n In)as[Was|Above];[|lia].
apply Apart;exists n;destruct(Old n Was)as(_&Eq);rewrite Eq in R;auto.
Qed.
End QapF.
Module QapG.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbe QQ.
Import lemmas.
Import QdO Qnj QiN.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QbL Qzz QWl QaLl.
Import alignment.
Import QAn QWl Qalp Qaf QfL Qa6 Q1e Qgb Qzz Qalv QU QalS QamS QmT QiN Qbe QdO.
Import QamT QapF QalT QaLl QaKw QRE Qa6R Qa1 QfL.
  Theorem YdvF {F}(start s t:state 64 F)h hp out sec live kinds lo key klen level vp vn node ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn__mpt_insert_node)s ->Y5k s h hp out sec live kinds lo key klen level vp vn node ->evaluate(Yh guestFn__mpt_insert_node,s)=(Some(panSem.Return ret),t) ->forall w,w2n w<w2n hp ->~YwV live kinds w ->memory t w=memory s w.
Proof.
intros M B At Pre Run;rewrite insertion_prologue_checked in Run,At;unfold Yb29,Yb28 in Run,At.
do 3(lazymatch type of Run with evaluate(Dec ?k _ ?e ?q,?en)=_=>let fin:=fresh "after" in destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&BodyRun& ->);injection Read as<-;pose proof(reached_child _ _ _ _ _ _ At(dec_run k One e q en _ eq_refl eq_refl))as Next;clear Run At;rename BodyRun into Run;rename Next into At end).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
unfold Yb27 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(While YeD Ydy,entry))as[[o|]u]eqn:Loop.
- injection Run as ->_;exact(False_rect _(YfF(While YeD Ydy)eq_refl _ _ _ Loop)).
- pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as Site.
pose proof Pre as(Pool&Paths&V&Ks&Le&K&Kl&Lv&Vp&Vn&N&Lc).
assert(We:forall k w,k<>strlit "result" ->k<>strlit "slot" ->k<>strlit "go" ->Ya s k w ->Ya entry k w).
{ intros k w X1 X2 X3 W;unfold entry.
apply Yat;[congruence|apply Yat;[congruence|apply Yat;[congruence|exact W]]]. }
assert(Inv:YdmP entry h hp out sec live kinds lo key klen level vp vn node(n2w 0)(n2w 0)).
{ split;[|split;[|split;[|split]]].
- split;[exact Pool|split;[exact Paths|split;[exact V|split;[exact Ks|split;[exact Le|]]]]].
split;[apply We;[discriminate|discriminate|discriminate|exact K]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Kl]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Lv]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Vp]|].
split;[apply We;[discriminate|discriminate|discriminate|exact Vn]|].
split;[apply We;[discriminate|discriminate|discriminate|exact N]|exact Lc].
- unfold entry;apply Yat;[discriminate|apply YaT].
- unfold entry;apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]].
- now left.
- now left. }
assert(Go:Ya entry(strlit "go")(n2w 1))by(unfold entry;apply YaT).
destruct(YdmV start h out sec lo key klen vp vn M B entry u hp live kinds level node(n2w 0)(n2w 0)Site Inv Go Loop)as(hp' &more&ks&r&P&Q&Gr&R&L&_).
destruct(Yml u _(Var Local(strlit "result"))r ret R Run)as(-> & ->).
exact(YdvE start h out sec lo key klen vp vn M B entry u hp live kinds level node(n2w 0)(n2w 0)Site Inv Go Loop).
Qed.
Theorem YdvG {F}(start s t:state 64 F)h hp out node sec live kinds key len vp vn region:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ysw s ->Ya s(strlit "m")h ->Ya s(strlit "root")node ->Ynf s h hp out node sec live kinds ->FLOOKUP(locals s)(strlit "nk")=Some(panSem.RStruct[ValWord key;ValWord len]) ->Yhq s(w2n hp)region live kinds ->YTf region<=w2n key ->aligned 3 key ->YcK5 s(w2n hp)live kinds key len ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->YA1 hp h kinds live vp vn ->evaluate(Ysw,s)=(None,t) ->forall w,w2n w<w2n hp ->~YwV live kinds w ->memory t w=memory s w.
Proof.
intros M B At H Old G Pair Region KLo KAl Buf P0 L0 Sv E.
destruct G as(Hp&Out&Room&Low&Above&Apart&Blocks&Floor&Mem&Handle&Valid&SP&PA).
destruct Handle as(_&Sec).
destruct(Yql _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&Args&Look&Run& ->).
assert(Visit:reached QG.entry_call start pc(set_locals ls(dec_clock s))).
{ eapply reached_child;[exact At|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Look|eapply YA6;exact E]]]. }
assert(D:FLOOKUP Yi(strlit "_mpt_insert_node")=Some([(strlit "node",One);(strlit "key",One);(strlit "klen",One);(strlit "level",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn__mpt_insert_node,One)))by(vm_compute;reflexivity).
change(OPT_MMAP(eval s)[Var Local(strlit "root");RField 0(Var Local(strlit "nk"));RField 1(Var Local(strlit "nk"));panLang.Const(n2w 0);Var Local(strlit "vptr");Var Local(strlit "vlen")]=Some vs)in Args.
cbn[OPT_MMAP eval]in Args;rewrite Old,Pair in Args.
rewrite P0,L0 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),D in Look;destruct(_&&_)%bool eqn:Sh in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(Hw:Ya entry(strlit "node")node/\Ya entry(strlit "key")key/\Ya entry(strlit "klen")len/\ Ya entry(strlit "level")(n2w 0) /\Ya entry(strlit "vptr")vp/\Ya entry(strlit "vlen")vn).
{ unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;repeat split;reflexivity. }
destruct Hw as(N&K&Kl&Lv&Vp&Vn).
assert(Fit:w2n key+w2n len<dimword 64).
{ destruct(proj1 Buf)as[->|(F1&_)];[pose proof(w2n_lt key);change(w2n(@n2w 64 0))with 0;lia|pose proof(w2n_lt hp);lia]. }
assert(Pre:Y5k entry h hp out sec live kinds region key len(n2w 0)vp vn node).
{ split;[exact(conj Hp(conj Out(conj Room(conj Low(conj Above(conj Apart(conj Blocks(conj Floor(conj Mem Sec)))))))))|].
split;[exact Region|split;[exact Sv|split]].
- split;[exact(proj1 Buf)|split;[exact(proj2 Buf)|intros a Ca;apply YdkC;exact(YdmX key len _ a KAl KLo Fit Ca)]].
- split;[change(w2n(@n2w 64 0))with 0;lia|].
exact(conj K(conj Kl(conj Lv(conj Vp(conj Vn(conj N Valid)))))). }
exact(YdvF start entry z h hp out sec live kinds region key len(n2w 0)vp vn node v M B Visit Pre Run).
Qed.
End QapG.
Module QapH.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QG QN QT QU QbL QJ QaX QbH QMz QLs Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qnj.
Import Parameters.
Import Qnj Qt2 QJv QaP QHO.
Import Parameters.
Import QuF Qnj Qgb.
Import QaX QAn QbL Qt2 QuF Qzz.
Import alignment.
Import QLs Qae.
Theorem YdvH {F}(start st before:state 64 F)h hp bytes: (forall hashed,40<=2*key_words hashed bytes) ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body st ->Ya st(strlit "m")h ->Yn st hp ->Ya st(strlit "klen")bytes ->child_run setter_body st YP4 before ->exists next,Yn before next/\w2n hp+40<=w2n next/\aligned 3 next.
Proof.
intros Size M B Site Hm Hp Klen Edge.
destruct(YcF4 start st M B Site)as(base&n&Ptr&Lim&K&Fit);unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ setter_binding_path C Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Exec& ->).
cbn[OPT_MMAP eval]in Args;rewrite Hm,K in Args;destruct(FLOOKUP(locals st)(strlit "key"))as[k|];[|discriminate Args].
injection Args as<-.
assert(D:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Exec with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:Ya entry(strlit "klen")n)by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;reflexivity).
unfold Ya in K,Klen;rewrite Klen in K;injection K as<-.
destruct(YcEG entry z hp bytes val C Hp Lim En Fit Exec)as(hashed&More& (_&Next&_&_) &_).
exists(Yab hp(n2w(2*key_words hashed bytes)));split;[exact Next|split;[|apply aligned_align]].
specialize(Size hashed).
lia.
Qed.
End QapH.
Module QapI.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QalT QamL Qalv QamT QalS QJ Qaf QG QQ QHO Qt2 QaX QU QN QT QEu QY9 QaKw QaM QaD Qa1 QuF QbH QgE QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qac Qap9 Qae QapG QanE QapH QXf QWl.
Theorem YdvI {F}(start s t:state 64 F)h hp out root sec live kinds vp vn end_ ret bytes: (bytes=n2w 20 \/bytes=n2w 32) ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->vp<>n2w 0 ->vn<>n2w 0 ->YA1 hp h kinds live vp vn ->Ynf s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->Yhq s(w2n hp)(OutsideInterval(YgK out)(w2n h)end_)live kinds ->Ya s(strlit "klen")bytes ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->exists next,Yn t next/\aligned 3 next/\w2n hp+40<=w2n next/\ forall w,YgK out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~YwV live kinds w ->memory t w=memory s w.
Proof.
intros Width M B At H P L Pnz Lnz Val Graph Gap Room Paths Klen Run.
set(region:=OutsideInterval(YgK out)(w2n h)end_)in*.
assert(Fit:YTf region<=w2n hp).
{ unfold region;cbn[YTf];destruct Graph as(_&_&_&Low&_);lia. }
destruct(YcIP _ _ _ _ _ _ _ _ Run)as(en&last&Edge&Tail& ->).
destruct(YdvH start s en h hp bytes ltac:(destruct Width as[->| ->];intros[];vm_compute;discriminate||reflexivity)M B At H(proj1 Graph)Klen Edge)as(next0&Ptr0&Room0&AlTop).
pose proof Graph as(_&Hash&_&Above&_).
pose proof(Ydpq start s en h hp out M B At H(proj1 Graph)Hash ltac:(unfold YgK in Above;lia)Edge)as Older.
destruct(YdlH start s en h hp out root sec live kinds vp vn region M B At H Graph Val Paths Fit Edge)as(Hm&top&len&Data&Value&Key&Fresh&Al&Buf&Grow&Region).
pose proof(proj1 Data)as Ptr1;unfold Yn in Ptr0,Ptr1;rewrite Ptr1 in Ptr0;injection Ptr0 as<-.
assert(Locs:Ya en(strlit "vptr")vp/\Ya en(strlit "vlen")vn).
{ destruct(Yl0 _ _ _ _ _ _ _ _ _ _ setter_binding_path(YJ _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->). unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr&Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&endstate&Read&Rest& ->).
destruct(YC8 _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFu en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_&_&_&_&_&_&_&_&_& (R&_) &_);exact R. }
rewrite Cell in Stored;injection Stored as<-.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in*;destruct(YaE p q caller endstate ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:Ya caller(strlit "m")h/\Ya caller(strlit "root")old/\Ya caller(strlit "vptr")vp/\Ya caller(strlit "vlen")vn/\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,Ya;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah&Ar&Ap&An&Ak).
let g:=eval hnf in YwZ in lazymatch g with If ?guard _ _=>change(evaluate(If guard YyT Ysw,caller)=(None,before))in Step;assert(G:eval caller guard=Some(ValWord(n2w 0)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;cbn[ValWord].
assert(X:bool_decide(vp=n2w 0)=false)by(destruct(bool_decide(vp=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
assert(Y:bool_decide(vn=n2w 0)=false)by(destruct(bool_decide(vn=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]).
rewrite X,Y;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(Ym8 _ _ _ _ G)in Step.
destruct(YdmY start caller before h top out old sec live kinds hp len vp vn region M B Visit Ah Ar Data Ak Region Fresh Al Buf Ap An Value Step)as(r&Hret&Rret&next&more&ks&Pool&New& (Rise&Same&Born) &Child).
pose proof(YdvG start caller before h top out old sec live kinds hp len vp vn region M B Visit Ah Ar Data Ak Region Fresh Al Buf Ap An Value Step)as Outside.
destruct(YcIM before endstate h r ret Hret Rret Store)as(Globals&_&Writes).
destruct(Ydv0 caller before None(path_mapped _ _ _ _ M Visit)(ex_intro _ top(conj Ptr1 AlTop))Step Logic.I)as(top2&H2&Al2).
pose proof(proj1 Pool)as PoolHp;unfold Yn in PoolHp;rewrite PoolHp in H2;injection H2 as<-.
exists next;split;[unfold Yn;change(FLOOKUP(globals endstate)(strlit "heap_ptr")=Some(ValWord next));rewrite Globals;exact(proj1 Pool)|split;[exact Al2|split;[lia|]]].
intros w Lo Hi Away Clear;change(memory endstate w=memory s w);rewrite Writes;destruct(decide(w=h));[contradiction|].
rewrite Outside by(first[lia|exact Clear]);exact(Older w Lo Hi).
Qed.
Theorem YdvJ {F}(start s t:state 64 F)h hp out root sec live kinds vp vn end_ ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->vp<>n2w 0 ->vn<>n2w 0 ->YA1 hp h kinds live vp vn ->Ynf s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->Yhq s(w2n hp)(OutsideInterval(YgK out)(w2n h)end_)live kinds ->Ya s(strlit "klen")(n2w 20) ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->exists next,Yn t next/\aligned 3 next/\w2n hp+40<=w2n next/\ forall w,YgK out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~YwV live kinds w ->memory t w=memory s w.
Proof.
exact(YdvI start s t h hp out root sec live kinds vp vn end_ ret(n2w 20)(or_introl eq_refl)).
Qed.
End QapI.
Module QapJ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qab.
Import Parameters.
Import QalO QcN Qau QJ SiteTracker.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap8 Qap6 Qaoq Qand Qao3 QalT QaP QWl Qalv Qa8 QamT Qam2 QEu Qan.
Theorem YdvK {F}(s t:state 64 F)h hp next out root r sec live kinds more ks p ret:Ynf s h hp out root sec live kinds ->Ynf t h next out r sec more ks ->YdmQ hp live kinds next more ks ->Ydkb s t hp live kinds more ks ->aligned 3 next ->w2n hp+24<=w2n next ->evaluate(p,s)=(Some(panSem.Return ret),t) -> (forall w,YgK out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~YwV live kinds w ->memory t w=memory s w) ->forall row,YaR s hp row ->YgK out<=w2n(Yq row) -> (forall w,YC7 s h hp root sec live kinds w ->YEK hp row w) ->YaR t next row/\forall w,YC7 t h next r sec more ks w ->YEK next row w.
Proof.
intros G End Grow Origin AlEnd Space Run Words row Row Early Away.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_);split.
- apply(Ydgw s t hp row next Row(proj1 Grow)D Byte).
intros b n w Seg C;destruct(YdsF s hp row b n w(proj1 Row)Seg C)as(Low&High).
assert(Off:~YC7 s h hp root sec live kinds w)by(intro It;exact(Yduw hp row w b n(Away w It)Seg C)).
apply Words;[lia|exact High|intro Eq;subst w;apply Off;right;left;left;reflexivity|apply(Ydux s h hp root sec live kinds row b n w);[destruct G as(_&_&_&_&_&_&Blocks&_);exact Blocks|exact Away|exact Seg|exact C]].
- apply(Yduu s t h hp next out root r sec live kinds more ks row hp(proj1 Row)ltac:(pose proof G as(_&_&Hroom&Floor&_);unfold YgK in Floor;change(w2n YG)with 2701132496 in Floor;lia) (N.le_refl _)ltac:(lia)AlEnd End Grow Origin Away).
Qed.
End QapJ.
Module QapK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import QalT QamL Qalv QamT QamV QJ Qaf QG QQ QHO Qt2 QaX QU QN QT QEu QY9 QaKw QaM QaD Qa1 QuF QbH QgE QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QanD QanB Qb7 QanE QXf QWl.
Import lemmas.
Import QapH Qae Qalw Qam2 QalU QalR.
Theorem YdvL {F}(start s t:state 64 F)h hp out root sec live kinds end_ ret low:Ya s(strlit "klen")(n2w 20) ->YgK out<=low ->low<=w2n hp ->mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->Ya s(strlit "vptr")(n2w 0) ->Ya s(strlit "vlen")(n2w 0) ->Ynf s h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->Yhq s(w2n hp)(OutsideInterval low(w2n h)end_)live kinds ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->exists next r more ks,Ynf t h next out r sec more ks/\ Yhq t(w2n next)(OutsideInterval low(w2n h)end_)more ks/\ YdmQ hp live kinds next more ks/\w2n hp+40<=w2n next/\Ydkb s t hp live kinds more ks/\ forall w,YgK out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~YwV live kinds w ->memory t w=memory s w.
Proof.
intros Klen FloorBound Below M B Sites At H P L Graph Gap Room Paths Run.
set(region:=InheritedOrFresh(w2n hp)(fun x=>YdiM s live kinds(n2w x))).
assert(Origin:Yhq s(w2n hp)region live kinds).
{ split;[exact(proj1 Paths)|];intros n In K k l KP KL a Cell;left;rewrite n2w_w2n;exists n,k,l;auto. }
assert(Fit:YTf region<=w2n hp).
{ unfold region;cbn[YTf];destruct Graph as(_&_&_&Low&_);lia. }
destruct(YcIP _ _ _ _ _ _ _ _ Run)as(en&last&Edge&Tail& ->).
destruct(YdvH start s en h hp(n2w 20)ltac:(intros[];vm_compute;discriminate||reflexivity)M B At H(proj1 Graph)Klen Edge)as(top0&Top0&Big&Al0).
pose proof Graph as(_&Hash&_&Above&_).
pose proof(Ydpq start s en h hp out M B At H(proj1 Graph)Hash ltac:(unfold YgK in Above;lia)Edge)as Older.
destruct(YdlH start s en h hp out root sec live kinds(n2w 0) (n2w 0)region M B At H Graph(YdpC hp h kinds live)Origin Fit Edge)as(Hm&top&len&Data&Value&Key&Fresh&Al&Buf&Grow&Region).
pose proof(proj1 Data)as Top1;unfold Yn in Top0,Top1;rewrite Top1 in Top0;injection Top0 as<-.
assert(Locs:Ya en(strlit "vptr")(n2w 0) /\Ya en(strlit "vlen")(n2w 0)).
{ destruct(Yl0 _ _ _ _ _ _ _ _ _ _ setter_binding_path(YJ _ _(proj1 M)_ _ At)Edge)as(pc&ls&rt&val&z&_&_& ->). unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Locs as(Ptr&Len).
pose proof(reached_child _ _ _ _ _ _ At Edge)as RootSite.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&endstate&Read&Rest& ->).
destruct(YC8 _ _ _ _ _ _ _ _ _ RootSite Tail)as(v2&z&Read2&_&Parent&_).
rewrite Read in Read2;injection Read2 as<-.
destruct(YcFu en v Read)as(handle&old&Handle&Cell& ->).
unfold Ya in Handle;rewrite Hm in Handle;injection Handle as<-.
assert(Stored:memory en h=panSem.Word root).
{ destruct Data as(_&_&_&_&_&_&_&_&_& (R&_) &_);exact R. }
rewrite Cell in Stored;injection Stored as<-;clear Cell.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(caller:=st)in*;destruct(YaE p q caller endstate ret eq_refl Rest)as(before&Step&Store)end.
pose proof(reached_child _ _ _ _ _ _ Parent(seq_left_run _ _ _))as Site.
assert(Args:Ya caller(strlit "m")h/\Ya caller(strlit "root")old/\Ya caller(strlit "vptr")(n2w 0) /\Ya caller(strlit "vlen")(n2w 0) /\FLOOKUP(locals caller)(strlit "nk")=Some(panSem.RStruct[ValWord hp;ValWord len])).
{ unfold caller,Ya;cbn[set_var locals];repeat rewrite FLOOKUP_UPDATE;auto. }
destruct Args as(Ah&Ar&Ap&An&Ak).
let g:=eval hnf in YwZ in lazymatch g with If ?guard _ _=>change(evaluate(If guard YyT Ysw,caller)=(None,before))in Step;assert(G:eval caller guard=Some(ValWord(n2w 1)))end.
{ cbn[eval extra.OPT_MMAP asm.word_cmp];rewrite Ap,An;reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(branch_run _ _ _ caller _ G))as Visit;rewrite(Yri _ _ _ _ G)in Step.
destruct(Ydpp start caller before h top out old sec live kinds hp len region M B Sites Visit Ah Ar Data Ak Region ltac:(lia)Fresh Al Buf Step)as(r&Hret&Rret&next&more&ks&Pool&New& (Rise&Same&Born) &Child&Outside).
assert(Zone:Yhq before(w2n next)(OutsideInterval low(w2n h)end_)more ks).
{ split;[exact(proj1 New)|];intros n In K k l KP KL a Cell.
destruct(proj2 New n In K k l KP KL a Cell)as[Was|Newer].
- rewrite n2w_w2n in Was;destruct Was as(oldnode&oldkey&oldlen&WA&WK&WP&WL&WC).
exact(proj2 Paths oldnode WA WK oldkey oldlen WP WL a WC).
- apply YdkC;cbn[YTf];destruct Graph as(_&_&_&Low&_);lia. }
destruct(Ydma before endstate h next out r sec more ks ret end_ low FloorBound Hret Rret Pool Zone Child Gap Store)as(Done&Safe).
exists next,r,more,ks;split;[exact Done|split;[exact Safe|split;[|]]].
2:{ split;[lia|]. split.
2:{ intros w Lo Hi Away Clear;destruct(YcIM before endstate h r ret Hret Rret Store)as(_&_&Writes).
change(memory endstate w=memory s w);rewrite Writes;destruct(decide(w=h));[contradiction|].
rewrite(Outside w ltac:(lia)Clear);exact(Older w Lo Hi). }
destruct Pool as(_&_&_&_&_&Apart&Blocks&_).
destruct(YcIM before endstate h r ret Hret Rret Store)as(_&_&Writes).
assert(Change:YvZ(fun a=>a=h)(memory before)(memory endstate))by(intros a Ne;rewrite Writes;destruct(decide _);congruence).
assert(Nodes:YiA(cells(YPh h next ks more))(fun a=>a=h)).
{ intros a(n&In&Lower&Upper) ->;destruct(Apart n In);lia. }
pose proof(YdkP before endstate h next next out r sec more ks region _ Blocks New Change Nodes Done)as After.
intros a(n&k&l&In&K&Pk&Ln&Cell);destruct(proj2 After n In K k l Pk Ln a Cell)as[Was|Allocated]; [rewrite n2w_w2n in Was;now left|now right]. }
split;[lia|split;[exact Same|intros n In;destruct(Born n In);[auto|right;lia]]].
Qed.
End QapK.
Module QapL.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qcv QbI Qfe Qfj Qch Qav QaS QJ QN QT QanG Qak.
Open Scope N_scope.
Local Abbreviation setter:=(Yh guestFn_mpt_set).
Local Example marked_setter:check_marks[]setter=true/\Yg5 setter=true/\excludes_site YmH YmR setter=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdvM {F}(s t:state 64 F)args body ls rt ret low:code s=Yi ->YaK low(globals s) ->QJ.entry_call s(strlit "mpt_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->YaK low(globals t).
Proof.
intros C Init(vs&_&Lookup&_)Run.
pose proof(Yak _ _ _ _ _ _ _ _ _ C ProofBatch0064.QanG.setter_decl Lookup)as ->.
destruct marked_setter as(K&Pure&No).
exact(Yh2 setter(set_locals ls(dec_clock s))t low ret C K Pure No Init Run).
Qed.
End QapL.
Module QapM.
Import Base Classical.
Import words.
Import panSem.
Import Parameters.
Import Ast.
Import QQ QapL QJv Qcj QkC QaJ Qaq QJ Qaf QG QT Qt2.
Open Scope N_scope.
Theorem YdvN {F}(start s t:state 64 F)ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->YgH t.
Proof.
intros M B At Run;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof(eq_trans(YQU _ _ _ _ At)B)as Bs.
pose proof(YcF3 start s setter_body M B eq_refl At)as Init.
destruct QapL.marked_setter as(Marks&Pure&_).
assert(Rel:YV5 setter_body s 0).
{ apply(Yb2n setter_body s C Marks);intros lower Old key sh tail st Visit Low.
exact(YbLX setter_body s lower C Bs Old Init Pure _ st Visit eq_refl Low). }
exact(Yw8 setter_body s 0 C Bs Rel(setter_body,s)(reached_root _ _)Pure _ t Run Logic.I(N.le_0_l _)Init).
Qed.
End QapM.
Module QapN.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qae Qab.
Import Parameters.
Import QcN Qau QG QJ SiteTracker.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QapI Qap7 Qaoq Qand QalT QaP QWl Qalv Qa8 QamT Qam2 QEu QalS Qt2 QapJ QapK QapM Qb7.
Theorem YdvO {F}(start s t:state 64 F)h hp out root sec live kinds vp vn ret:mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->Ya s(strlit "klen")(n2w 20) -> ((vp=n2w 0/\vn=n2w 0) \/(vp<>n2w 0/\vn<>n2w 0/\YA1 hp h kinds live vp vn)) ->Ynf s h hp out root sec live kinds ->Yhq s(w2n hp)(OutsideInterval(YgK out)(w2n h)(w2n h+16))live kinds ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->exists next r more ks,Ynf t h next out r sec more ks/\ Yhq t(w2n next)(OutsideInterval(YgK out)(w2n h)(w2n h+16))more ks/\ YdmQ hp live kinds next more ks/\Ydkb s t hp live kinds more ks/\ (forall w,YgK out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~YwV live kinds w ->memory t w=memory s w) /\ forall row,YaR s hp row ->YgK out<=w2n(Yq row) -> (forall w,YC7 s h hp root sec live kinds w ->YEK hp row w) ->YaR t next row/\forall w,YC7 t h next r sec more ks w ->YEK next row w.
Proof.
intros M B Sites At H P L K Cases G Paths Run;pose proof G as(Hp&_&Room&Floor&_).
assert(Answer:exists next r more ks,Ynf t h next out r sec more ks/\ Yhq t(w2n next)(OutsideInterval(YgK out)(w2n h)(w2n h+16))more ks/\ YdmQ hp live kinds next more ks/\w2n hp+40<=w2n next/\Ydkb s t hp live kinds more ks/\ forall w,YgK out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~YwV live kinds w ->memory t w=memory s w).
{ destruct Cases as[(-> & ->)|(PN&LN&Val)].
- exact(YdvL start s t h hp out root sec live kinds(w2n h+16)ret _ K(N.le_refl _)ltac:(lia)M B Sites At H P L G ltac:(lia)Room Paths Run).
- destruct(Yduv start s t h hp out root sec live kinds vp vn(w2n h+16)ret M B At H P L PN LN Val G ltac:(lia)Room Paths Run)as(next&r&more&ks&End&Zone&Grow&Origin).
destruct(YdvJ start s t h hp out root sec live kinds vp vn(w2n h+16)ret M B At H P L PN LN Val G ltac:(lia)Room Paths K Run)as(top&Ht&Al&Size&Words).
pose proof(proj1 End)as Final;unfold Yn in Ht,Final;rewrite Final in Ht;injection Ht as<-.
exists next,r,more,ks;exact(conj End(conj Zone(conj Grow(conj Size(conj Origin Words))))). }
destruct Answer as(next&r&more&ks&End&Zone&Grow&Size&Origin&Words).
destruct(YdvN start s t ret M B At Run)as(top&Ht&_&_&Al).
pose proof(proj1 End)as Final;unfold Yn in Final;rewrite Final in Ht;injection Ht as<-.
exists next,r,more,ks;split;[exact End|split;[exact Zone|split;[exact Grow|split;[exact Origin|split;[exact Words|]]]]].
exact(YdvK s t h hp next out root r sec live kinds more ks setter_body ret G End Grow Origin Al ltac:(lia)Run Words).
Qed.
End QapN.
Module QapO.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qad QN QT Qab.
Import Parameters.
Import QalO QcN Qau QqD QG QJ SiteTracker.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QalS Qaoz Qap0 Qao3 Qaly Qalc Qalv QalT Qand Qaoq QcN QEu.
Local Opaque evaluate Yi.
Theorem YdvP {F}(s t last:state 64 F)cache h hp out root sec row live kinds region key a als art val xs body ls rt ret:code s=Yi ->w2n hp<=w2n Yy ->aligned 3 hp ->Yq row=cache ->Yau row=20 ->YaR s hp row ->Ynf s h hp out root sec live kinds ->Yhq s(w2n hp)region live kinds -> (forall w,YC7 s h hp root sec live kinds w ->YEK hp row w) ->w2n out+32<=w2n cache ->QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a als art ->evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->let bound:=set_var key val(set_locals(locals s)t)in List.nth_error xs 4=Some(Var Local key) ->QJ.entry_call bound(strlit "encode_account")xs body ls rt ->evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->val=ValWord hp/\YaR last(Yab hp(n2w 128))row/\ Ynf last h(Yab hp(n2w 128))out root sec live kinds/\Yhq last(w2n(Yab hp(n2w 128)))region live kinds/\ (forall w,YC7 last h(Yab hp(n2w 128))root sec live kinds w ->YEK(Yab hp(n2w 128))row w) /\ exists bytes,1<=bytes<=110/\ret=ValWord(n2w bytes) /\YA1(Yab hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros C Lim Al Addr Size Row G Paths Apart Early Alloc Run bound Arg Enter Enc.
destruct(YdkR s t last h hp out root sec live kinds key a als art val xs body ls rt ret region C Lim Al G Paths Alloc Run Arg Enter Enc)as(Ptr&Graph&Zone&Payload).
destruct(Ydv s _ _ a als art _ _ _ 0%nat _ _ C Alloc ProofBatch0064.Qaly.alloc_decl eq_refl eq_refl)as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 128))=Some(ValWord n))in Eq;injection Eq as<-.
destruct(YdX(set_locals als(dec_clock s))t _ val C Narg Run)as(old&Hp&Grow&_&V&Mem&Glob).
rewrite Ptr in V;injection V as<-.
assert(Cb:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
destruct(Ydv bound _ xs body ls rt _ _ _ 4%nat _ _ Cb Enter ProofBatch0064.Qaly.account_decl eq_refl Arg)as(dst& -> &Ev&Dst).
change(FLOOKUP(locals s|+ (key,val))key=Some(ValWord dst))in Ev.
rewrite FLOOKUP_UPDATE in Ev;destruct(decide(key=key));[rewrite Ptr in Ev;injection Ev as<-|contradiction].
assert(Hash:FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord out)).
{ unfold bound;cbn[set_var set_locals globals];rewrite Glob,FLOOKUP_UPDATE;exact(proj1(proj2 G)). }
assert(Room:w2n hp+134<=dimword 64)by(assert(w2n Yy+134<dimword 64)by(vm_compute;reflexivity);lia).
destruct(YdjG(set_locals ls(dec_clock bound))last hp ret Cb Dst Room ltac:(intros ptr Found;change(FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord ptr))in Found;rewrite Hash in Found;injection Found as<-;pose proof(w2n_lt cache);lia)Enc)as(buf&Buf&_&Words).
change(FLOOKUP(globals bound)(strlit "mpt_hash_scratch")=Some(ValWord buf))in Buf;rewrite Hash in Buf;injection Buf as<-.
assert(Old:forall w,w2n out+32<=w2n w ->w2n w+8<=w2n hp ->memory last w=memory s w).
{ intros w L R;rewrite Words by(first[left;lia|right;lia]);exact(f_equal(fun m=>m w)Mem). }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_);destruct(evaluate_invariants _ _ _ _ Enc)as(D2&_&Byte2&_).
pose proof(Grow Lim)as Rise.
split;[exact Ptr|split;[|split;[exact Graph|split;[exact Zone|split;[|exact Payload]]]]].
- apply(Ydgw s last hp row(Yab hp(n2w 128))Row ltac:(lia) (eq_trans D2 D)(eq_trans Byte2 Byte)).
intros b n w Seg Cell;destruct(YdsF s hp row b n w(proj1 Row)Seg Cell);apply Old;rewrite ?Addr in*;lia.
- intros w In;apply(Yduh hp(Yab hp(n2w 128))row w ltac:(lia)),Apart.
pose proof G as(_&_&_&_&_&_&Blocks&_).
refine(Ydug s last h hp _ root sec live kinds Blocks _ w In).
intros x Cell;destruct(Yduj s h hp out root sec live kinds x G Al(or_introl Cell));apply Old;unfold YgK in*;lia.
Qed.
End QapO.
Module QapP.
Import QEu.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ Qad QN QT Qae Qab.
Import Parameters.
Import QanL QanM QalI QanJ Qane QcN Qau QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qang Qani Qanj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaow Qamt Qxm Qan Qd1 Qai Qalv QalT Qand Qaoq Qaox.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition YU2 {F}(s:state 64 F)cache roots(upper:word 64)h out sec:Prop:=exists hp r peer root live kinds,Yq r=cache/\Yq peer=roots/\Yau r=20/\Yau peer=20/\Yav(YV peer)r/\ YaR s hp r/\YaR s hp peer/\Ynf s h hp out root sec live kinds/\ Yhq s(w2n hp)(OutsideInterval(YgK out)(w2n h)(w2n h+16))live kinds/\ w2n upper<=w2n h/\(forall n,live n ->w2n upper<=w2n n) /\ forall w,YC7 s h hp root sec live kinds w ->YEK hp r w/\YEK hp peer w.
Theorem YdvQ {F}(start en s t:state 64 F)cache roots(upper:word 64)protect site args pc ls rt ret ws hp lo hi:w2n upper<=w2n cache ->mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en hp ->w2n hp<=w2n Yy ->w2n ws+8<=w2n hp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yod start en ws lo hi ->YqV en ws hi s ->YAo cache roots protect s ->reached replay en site s ->YN site(strlit "mpt_from_witness")args ->QJ.entry_call s(strlit "mpt_from_witness")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->exists h out,ret=ValWord h/\FLOOKUP(globals(YcJ start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\ YU2 t cache roots upper h out(n2w 1).
Proof.
intros U M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval(fence&row&peer&Ptr&Bound&A&D&Z&Sz&Row&Peer&Apart&_)At Here Enter Run.
destruct(Ydud start en s t fence site args pc ls rt ret ws hp lo hi M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At Here Enter Run)as(h&out&root&live&kinds&Value&Hash&Graph&Paths&Nodes&Rows).
assert(Low:w2n upper<=w2n fence).
{ rewrite<-A in U;destruct(proj1 Row)as(_&_&_&_&_&_&_&Top&pos&nx&ll&slots& ((Tn&No&Eo) &Tk&Kn&_) &_);lia. }
destruct(Yduc start en s t site args pc ls rt ret ws hp lo hi 0 fence M B P S Outer Floor Space H Lim Fit Hi Ws Layout Interval Ptr At(N.le_0_l _)Here Enter Run)as(h2&scratch&rr&ll&ks&V&_&_&_&Rise&_).
rewrite Value in V;injection V as<-.
destruct(Rows row Row)as(New&Away);destruct(Rows peer Peer)as(Next&Fresh).
exists h,out;split;[exact Value|split;[exact Hash|]].
exists(Yab h(n2w 16)),row,peer,root,live,kinds;split;[exact A|];split;[exact D|];split;[exact Z|];split;[exact Sz|];split;[exact Apart|];split;[exact New|split;[exact Next|split;[exact Graph|split;[exact Paths|split;[lia|split;[intros n In;specialize(Nodes n In);lia|auto]]]]]].
Qed.
End QapP.
Module QapQ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qad QN QT Qab.
Import Parameters.
Import QcN Qau QG QJ SiteTracker.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QalS Qalv QalT Qand Qaoq QcN QEu.
Local Opaque evaluate Yi.
Import QapO.
Definition YdvR {F}(s:state 64 F)cache roots(upper:word 64)h out sec hp r peer root live kinds:Prop:=Yq r=cache/\Yq peer=roots/\Yau r=20/\Yau peer=20/\Yav(YV peer)r/\ YaR s hp r/\YaR s hp peer/\Ynf s h hp out root sec live kinds/\ Yhq s(w2n hp)(OutsideInterval(YgK out)(w2n h)(w2n h+16))live kinds/\ w2n upper<=w2n h/\(forall n,live n ->w2n upper<=w2n n) /\ forall w,YC7 s h hp root sec live kinds w ->YEK hp r w/\YEK hp peer w.
Theorem YdvS {F}(s t last:state 64 F)cache roots upper h hp out root sec row peer live kinds key a als art val xs body ls rt ret:code s=Yi ->w2n hp<=w2n Yy ->aligned 3 hp ->Yq row=cache ->Yq peer=roots ->Yau row=20 ->Yau peer=20 ->Yav(YV peer)row ->YaR s hp row ->YaR s hp peer ->w2n(upper:word 64)<=w2n h ->(forall n,live n ->w2n upper<=w2n n) ->Ynf s h hp out root sec live kinds ->Yhq s(w2n hp)(OutsideInterval(YgK out)(w2n h)(w2n h+16))live kinds -> (forall w,YC7 s h hp root sec live kinds w ->YEK hp row w/\YEK hp peer w) ->w2n out+32<=w2n cache ->w2n out+32<=w2n roots ->QJ.entry_call s(strlit "alloc")[Const(n2w 128)]a als art ->evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->let bound:=set_var key val(set_locals(locals s)t)in List.nth_error xs 4=Some(Var Local key) ->QJ.entry_call bound(strlit "encode_account")xs body ls rt ->evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->val=ValWord hp/\YdvR last cache roots upper h out sec(Yab hp(n2w 128))row peer root live kinds/\ exists bytes,1<=bytes<=110/\ret=ValWord(n2w bytes) /\YA1(Yab hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros C Lim Al A B Z Sz AD R Q Base Nodes G Paths Apart Cmin Rmin Alloc Run bound Arg Enter Enc.
destruct(YdvP s t last cache h hp out root sec row live kinds _ key a als art val xs body ls rt ret C Lim Al A Z R G Paths(fun w In=>proj1(Apart w In))Cmin Alloc Run Arg Enter Enc)as(Ptr&New&Graph&Zone&Sep&Payload).
destruct(YdvP s t last roots h hp out root sec peer live kinds _ key a als art val xs body ls rt ret C Lim Al B Sz Q G Paths(fun w In=>proj2(Apart w In))Rmin Alloc Run Arg Enter Enc)as(_&Updated&_&_&Away&_).
split;[exact Ptr|split;[|exact Payload]].
unfold YdvR;split;[exact A|split;[exact B|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact New|split;[exact Updated|split;[exact Graph|split;[exact Zone|split;[exact Base|split;[exact Nodes|]]]]]]]]]]].
intros w In;exact(conj(Sep w In)(Away w In)).
Qed.
End QapQ.
Module QapR.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qab.
Import Parameters.
Import Qau QG QJ SiteTracker.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaP Qalv Qa8 QEu QalS Qt2 Qb7 QapN QapQ QapP.
Theorem YdvT {F}(start s t:state 64 F)h hp out root sec live kinds vp vn ret cache roots upper row peer:mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->Ya s(strlit "klen")(n2w 20) -> ((vp=n2w 0/\vn=n2w 0) \/(vp<>n2w 0/\vn<>n2w 0/\YA1 hp h kinds live vp vn)) ->YgK out<=w2n cache ->YgK out<=w2n roots ->YdvR s cache roots upper h out sec hp row peer root live kinds ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->YU2 t cache roots upper h out sec/\ forall w,YgK out<=w2n w ->w2n w+8<=w2n upper ->memory t w=memory s w.
Proof.
intros M B Sites At H P L K Cases Cfloor Rfloor(A&D&Z&Sz&AD&R&Q&G&Paths&Base&Nodes&Apart)Run.
destruct(YdvO start s t h hp out root sec live kinds vp vn ret M B Sites At H P L K Cases G Paths Run)as(next&r&more&ks&End&Zone&Grow&Origin&Words&Fr).
destruct(Fr row R ltac:(now rewrite A)(fun w In=>proj1(Apart w In)))as(New&Left).
destruct(Fr peer Q ltac:(now rewrite D)(fun w In=>proj2(Apart w In)))as(Peer&Right).
pose proof G as(_&_&Room&_).
split.
- exists next,row,peer,r,more,ks;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact New|split;[exact Peer|split;[exact End|split;[exact Zone|split;[exact Base|split;[|intros w In;exact(conj(Left w In)(Right w In))]]]]]]]]]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
- intros w Floor Hi;apply Words;try lia;[intros ->;lia|intros(n&In&Offset);specialize(Nodes n In);lia].
Qed.
End QapR.
Module QapS.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qab.
Import Parameters.
Import QanL QanM QanJ Qane Qau QJ SiteTracker Qcf.
Open Scope N_scope.
Import Qani Qanj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qamb Qamc.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition marker(p:prog 64):=match p with|Seq(Assign Local i(Const n)) (Seq(While _(DecCall k _ _ _ _))_)=>bool_decide(k=strlit "s2") |_=>false end.
Local Definition make(p:prog 64):=match p with|DecCall key One f _ _=>bool_decide(key=strlit "state_mpt") &&bool_decide(f=strlit "mpt_from_witness")|_=>false end.
Local Definition parent(p:prog 64):=match p with|Seq l r|If _ l r=>negb(marker l||marker r) |While _ b|Dec _ _ _ b|Call(Some(_,Some(_,(_,b))))_ _=>negb(marker b) |DecCall _ _ _ _ b=>negb(marker b)||make p|_=>true end.
Local Example parents_checked:marker account_tail=true/\ marker replay=false/\forallb parent(subs replay)=true/\ List.filter make(subs replay)=[Y64].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdvU {F}(en caller:state 64 F):lreach replay en account_tail caller ->exists s,lreach replay en Y64 s/\lchild Y64 s account_tail caller.
Proof.
intros Path;remember account_tail as target eqn:T in Path.
destruct parents_checked as(M&Root&Check&Unique).
inversion Path as[|p s q u Prior Edge];subst;[congruence|].
exists s;assert(Good:make p=true).
{ pose proof(proj1(forallb_forall _ _)Check p(lreach_sub _ _ _ _ Prior))as E.
remember account_tail as tgt eqn:Target in Edge;assert(H:marker tgt=true)by congruence.
destruct Edge;cbn[parent]in E;try rewrite H in E;try discriminate;try congruence.
all:try solve[apply negb_true_iff in E;apply orb_false_iff in E as[A B];congruence].
all:try solve[apply negb_true_iff in E;apply orb_false_iff in E as[A B];destruct(negb _)in H;congruence].
cbn[negb orb]in E;exact E. }
assert(In:List.In p(List.filter make(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Prior)|exact Good]).
rewrite Unique in In;destruct In as[<-|[]];auto.
Qed.
End QapS.
Module QapT.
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
Import QapS Qamb QapP Qang QalT Qad Qalv QEu Qand Qaoq QcN Qau Qab Qan Qd1 Qai Qxm QalI Qae QJ SiteTracker QQ QG QU QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QapP.
Lemma YdvV {F}(s t:state 64 F)cache roots upper h out sec:Yj t=Yj s ->YU2 s cache roots upper h out sec ->YU2 t cache roots upper h out sec.
Proof.
intros Frame(hp&row&peer&root&live&kinds&A&D&Z&Sz&AD&R&Q&G&Paths&Base&Nodes&Apart).
exists hp,row,peer,root,live,kinds;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact(YiL s t hp row Frame R)|split;[exact(YiL s t hp peer Frame Q)|]]]]]]].
change(Ynf(Yj t)h hp out root sec live kinds/\Yhq(Yj t)(w2n hp)(OutsideInterval(YgK out)(w2n h)(w2n h+16))live kinds/\ w2n upper<=w2n h/\(forall n,live n ->w2n upper<=w2n n) /\forall w,YC7(Yj t)h hp root sec live kinds w ->YEK hp row w/\YEK hp peer w).
rewrite Frame;exact(conj G(conj Paths(conj Base(conj Nodes Apart)))).
Qed.
Theorem YdvW {F}(start en s:state 64 F)cache roots upper ws lo hi protect:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n upper<=w2n cache ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en cache ->w2n cache<=w2n Yy ->w2n ws+8<=w2n cache ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yod start en ws lo hi ->lreach replay en account_tail s -> (forall caller,lreach replay en Y64 caller ->clock s<clock caller ->YqV en ws hi caller/\YAo cache roots protect caller) ->exists h out,Ya s(strlit "state_mpt")h/\FLOOKUP(globals(YcJ start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\YU2 s cache roots upper h out(n2w 1).
Proof.
intros M B P S Outer U Floor Space H Lim Fit Hi Ws Layout Visit Hist.
destruct(YdvU en s Visit)as(caller&Earlier&Edge).
let args:=eval vm_compute in(match Y64 with DecCall _ _ _ a _=>a|_=>[]end)in change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)caller account_tail s)in Edge;inversion Edge;subst;match goal with Enter:QJ.entry_call caller _ _ ?pc ?ls ?rt,Run:evaluate(_,_)=(Some(panSem.Return ?ret),?t) |- _=>assert(Time:clock t<clock caller)by(destruct Enter as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_locals]in*;lia);destruct(Hist caller Earlier Time)as(Reg&Pair);destruct(YdvQ start en caller t cache roots upper protect Y64 args pc ls rt ret ws cache lo hi U M B P S Outer Floor Space H Lim Fit Hi Ws Layout Reg Pair(Yaa _ _ _ _ Earlier)(conj eq_refl eq_refl)Enter Run)as(h&out& -> &Hash&Own)end.
exists h,out;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;[exact Hash|apply(YdvV u);[reflexivity|exact Own]]].
Qed.
End QapT.
Module QapU.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qaf Qab.
Import Parameters.
Import QanL QanM QcN Qau QqD QG QJ SiteTracker.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaP Qalv Qa8 QEu QalS Qb7 QapQ QapP QapR QamX QqD.
Theorem YdvX {F}(start caller last:state 64 F)args body ls rt ret kind h hp out root sec live kinds vp vn cache roots upper row peer:mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->List.nth_error args 0=Some(Var Local(strlit "state_mpt")) ->List.nth_error args 2=Some(Const(n2w 20)) -> (exists e,List.nth_error args 3=Some e/\eval caller e=Some(ValWord vp)) ->(exists e,List.nth_error args 4=Some e/\eval caller e=Some(ValWord vn)) ->Ya caller(strlit "state_mpt")h -> ((vp=n2w 0/\vn=n2w 0) \/(vp<>n2w 0/\vn<>n2w 0/\YA1 hp h kinds live vp vn)) ->YgK out<=w2n cache ->YgK out<=w2n roots ->YdvR caller cache roots upper h out sec hp row peer root live kinds ->QJ.entry_call caller(strlit "mpt_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->YU2 last cache roots upper h out sec/\forall w,YgK out<=w2n w ->w2n w+8<=w2n upper ->memory last w=memory caller w.
Proof.
intros M B Sites At Arg0 Arg2(ep&Arg3&E3) (el&Arg4&E4)H Cases Cmin Rmin Contents Enter Run.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(Ydv caller _ args body ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.QamX.setter_decl eq_refl Arg0)as(handle& -> &Handle&Hm).
destruct(Ydv caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter ProofBatch0064.QamX.setter_decl eq_refl Arg2)as(len&_&Size&K).
destruct(Ydv caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter ProofBatch0064.QamX.setter_decl eq_refl Arg3)as(ptr&_&Ptr&P).
destruct(Ydv caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.QamX.setter_decl eq_refl Arg4)as(value&_&Len&L).
change(Ya caller(strlit "state_mpt")handle)in Handle;unfold Ya in Handle,H;rewrite H in Handle;injection Handle as<-.
injection Size as<-;rewrite E3 in Ptr;injection Ptr as<-;rewrite E4 in Len;injection Len as<-.
set(st:=set_locals ls(dec_clock caller)).
destruct Contents as(A&D&Z&Sz&AD&R&Q&G&Paths&Base&Nodes&Apart).
assert(Input:YdvR st cache roots upper h out sec hp row peer root live kinds).
{ unfold YdvR;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact(YiL caller st hp row eq_refl R)|split;[exact(YiL caller st hp peer eq_refl Q)|exact(conj G(conj Paths(conj Base(conj Nodes Apart))))]]]]]]]. }
exact(YdvT start st last h hp out root sec live kinds vp vn ret cache roots upper row peer M B Sites(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter))Hm P L K Cases Cmin Rmin Input Run).
Qed.
End QapU.
Module QapV.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qab.
Import Parameters.
Import QanL QanM Qau QG QJ SiteTracker.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaP Qalv Qa8 QEu Qb7 QapP QapT QapU Qamb Qi7.
Theorem YdvY {F}(start caller last:state 64 F)cache roots upper h out sec:mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start Ydmn caller ->Ya caller(strlit "state_mpt")h ->YgK out<=w2n cache ->YgK out<=w2n roots ->YU2 caller cache roots upper h out sec ->evaluate(Ydmn,caller)=(None,last) ->YU2 last cache roots upper h out sec/\forall w,YgK out<=w2n w ->w2n w+8<=w2n upper ->memory last w=memory caller w.
Proof.
intros M B Sites At H C R(hp&row&peer&root&live&kinds&Contents)Run.
destruct(call_none _ _ _ _ Run)as(pc&ls&rt&ret&fin&Enter&Exec& ->).
set(args:=[Var Local(strlit "state_mpt");Var Local(strlit "addr3");Const(n2w 20);Const(n2w 0);Const(n2w 0)]:list(exp 64)).
destruct(YdvX start caller fin args pc ls rt ret(Some(None,None))h hp out root sec live kinds(n2w 0)(n2w 0)cache roots upper row peer M B Sites At eq_refl eq_refl(ex_intro _(Const(n2w 0)) (conj eq_refl eq_refl)) (ex_intro _(Const(n2w 0)) (conj eq_refl eq_refl))H(or_introl(conj eq_refl eq_refl))C R Contents Enter Exec)as(Graph&Words).
split;[apply(YdvV fin);[reflexivity|exact Graph]|exact Words].
Qed.
End QapV.
Module QapW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamy Qamc Qamb Qama Qam1 Qalz QanC Qamn Qaml Qamk Qamz Qamh Qamm QamZ Qalv QEu QJ Qaf SiteTracker QQ QG QY QN QT Qey QU Qcf.
Import Qb7 Qi7 QanH QanI Qgb QRE Qak Qab.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QanJ QapV QapT QapP Qanj.
Theorem YdvZ {F}(start en s:state 64 F)cache roots upper h out sec:mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->YgK out<=w2n cache ->YgK out<=w2n roots ->QanI.optional_account_frame account_tail s(fun st=>YU2 st cache roots upper h out sec) -> (forall p,p<>YZe ->ProofBatch0064.Qamb.Ydmp p=true ->YS6 account_tail s(fun st=>YU2 st cache roots upper h out sec)p) /\ (forall key sh args tail(st u:state 64 F),lreach account_tail s(DecCall key sh(strlit "ws_get_account_optional")args tail)st ->lchild(DecCall key sh(strlit "ws_get_account_optional")args tail)st tail u ->YU2 st cache roots upper h out sec ->YU2 u cache roots upper h out sec).
Proof.
intros M B Sites Outer Visit H Floor FloorR Optional.
assert(Code:code s=Yi)by exact(Ydb _ _ _ _(YJ _ _(proj1 M)_ _ Outer)Visit).
split.
- intros p Different Mark caller t At Own Run.
assert(In:List.In p(List.filter ProofBatch0064.Qamb.Ydmp(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite ProofBatch0065.QanJ.writers in In;destruct In as[<-|[<-|[<-|[]]]].
+contradiction.
+assert(Handle:Ya caller(strlit "state_mpt")h)by(unfold Ya;rewrite(Yjq _ _ _ _ _(proj2 ProofBatch0064.Qamb.account_checked)At);exact H).
exact(proj1(YdvY start caller t cache roots upper h out sec M B Sites(reached_trans _ _ _ _ _ _ Outer(Yaa _ _ _ _(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ Visit At)))Handle Floor FloorR Own Run)).
+destruct(Yql _ _ _ _ _ Run)as(vs&body&ls&rt&val&z&Args&Lookup&Body& ->).
pose proof(Ydb _ _ _ _ Code At)as C.
pose proof(Yak _ _ _ _ _ _ _ _ _ C ProofBatch0065.QanJ.cached_root_decl Lookup)as ->.
assert(R:reached account_tail s(Yh guestFn_cache_get_root)(set_locals ls(dec_clock caller))).
{ eapply reached_child;[exact(Yaa _ _ _ _ At)|apply called_run with(rt:=rt);exists vs;split;[exact Args|split;[exact Lookup|eapply YA6;exact Run]]]. }
apply(YdvV z);[reflexivity|].
apply(Ydpz(set_locals ls(dec_clock caller))z val(fun st=>YU2 st cache roots upper h out sec)C).
*intros a b Eq;exact(YdvV a b cache roots upper h out sec Eq).
*intros a b v Reach;exact(Optional a b v(reached_trans _ _ _ _ _ _ R Reach)).
*exact(YdvV caller(set_locals ls(dec_clock caller))cache roots upper h out sec eq_refl Own).
*exact Body.
- intros key sh args tail caller u At Edge Own.
pose proof(Ydb _ _ _ _ Code At)as C.
inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _|- _=>pose proof Enter as(vs&_&Lookup&_)end.
pose proof(Yak _ _ _ _ _ _ _ _ _ C(proj1 ProofBatch0065.QanI.storage_frame_decls)Lookup)as Eq;subst.
match goal with Enter:QJ.entry_call caller _ _ _ _ ?rt|- _=>pose proof(reached_child _ _ _ _ _ _(Yaa _ _ _ _ At) (bound_run key(shape_of val)_ args tail caller _ ls rt Enter))as Inner end.
apply(YdvV u0);[reflexivity|].
exact(Optional _ u0 val Inner H9(YdvV caller(set_locals ls(dec_clock caller))cache roots upper h out sec eq_refl Own)).
Qed.
End QapW.
Module QapX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qamb Qama Qam1 Qalz QamZ QJ SiteTracker QN QT Qab QeL Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qamc.
Definition Ydva p:=Ydmt p||ProofBatch0064.Qamb.Ydmo p.
Local Definition Ydvb(p:prog 64):=match p with While _ _=>false|_=>forallb(fun q=>negb(Ydva q))(List.tl(subs p))end.
Local Example marked_children_clear:forallb(fun p=>negb(account_leaf p)||Ydvb p)(subs account_tail)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydvc {F}(en caller:state 64 F)p(P:state 64 F->Prop): (forall a b,Yj b=Yj a ->P a ->P b) -> (forall q,account_leaf q=true ->YS6 account_tail en P q) -> (forall key sh f args tail(st u:state 64 F),account_bound f=true ->lreach account_tail en(DecCall key sh f args tail)st ->lchild(DecCall key sh f args tail)st tail u ->P st ->P u) ->P en ->lreach account_tail en p caller ->Ydva p=true ->P caller.
Proof.
intros Same Atomic Bind Init At Mut.
destruct(Ydmi account_tail en P account_leaf account_bound Same Atomic Bind p caller(proj1 ProofBatch0064.Qamb.account_checked)Init At)as[(_&Done)|(q&u&Leaf&Reach&Own&Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_& ->)|(next&v&Edge&Route)];[exact Own|].
pose proof(proj1(forallb_forall _ _)marked_children_clear q(lreach_sub _ _ _ _ Reach))as Clear.
change(negb(account_leaf q)||Ydvb q=true)in Clear;rewrite Leaf in Clear;change(Ydvb q=true)in Clear.
pose proof(lreach_sub _ _ _ _ Route)as Inside.
exfalso;destruct Edge;cbn[Ydvb]in Clear;try discriminate;match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In p xs)end;try solve[cbn[subs List.tl];exact Inside|cbn[subs List.tl];apply in_app_iff;auto|destruct(negb _)in Inside;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear p Incl)as No;change(negb(Ydva p)=true)in No;now rewrite Mut in No.
Qed.
End QapX.
Module QapY.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qae Qab.
Import Parameters.
Import QalO QcN Qau QG QJ SiteTracker.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap8 QapI Qap7 Qap6 Qaoy Qaoq Qand Qao3 QalT QaP Qalv Qa8 QEu QalS Qt2 Qan.
Theorem Ydvd {F}(start s t:state 64 F)cache h hp out root sec row live kinds vp vn ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->Ya s(strlit "klen")(n2w 20) ->vp<>n2w 0 ->vn<>n2w 0 ->YA1 hp h kinds live vp vn ->Yq row=cache ->Yau row=20 ->YaR s hp row ->Ynf s h hp out root sec live kinds ->Yhq s(w2n hp)(OutsideInterval(YgK out)(w2n h)(w2n h+16))live kinds -> (forall w,YC7 s h hp root sec live kinds w ->YEK hp row w) ->YgK out<=w2n cache ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->Ydue t cache h out sec(OutsideInterval(YgK out)(w2n h)(w2n h+16)).
Proof.
intros M B At H P L K PN LN Value Addr Size Row G Paths Away Early Run.
pose proof G as(Heap&_&Room&_).
destruct(Yduv start s t h hp out root sec live kinds vp vn(w2n h+16)ret M B At H P L PN LN Value G ltac:(lia)Room Paths Run)as(next&r&more&ks&End&Zone&Grow&Origin).
destruct(YdvJ start s t h hp out root sec live kinds vp vn(w2n h+16)ret M B At H P L PN LN Value G ltac:(lia)Room Paths K Run)as(top&Last&AlEnd&Space&Words).
pose proof(proj1 End)as Final;unfold Yn in Last,Final;rewrite Final in Last;injection Last as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
exists next,row,r,more,ks;split;[exact Addr|split;[exact Size|split;[|split;[exact End|split;[exact Zone|]]]]].
- apply(Ydgw s t hp row next Row(proj1 Grow)D Byte).
intros b n w Seg C;destruct(YdsF s hp row b n w(proj1 Row)Seg C)as(Low&High).
assert(Off:~YC7 s h hp root sec live kinds w)by(intro It;exact(Yduw hp row w b n(Away w It)Seg C)).
apply Words;[rewrite Addr in Low;lia|exact High|intro Eq;subst w;apply Off;right;left;left;reflexivity|apply(Ydux s h hp root sec live kinds row b n w);[destruct G as(_&_&_&_&_&_&Blocks&_);exact Blocks|exact Away|exact Seg|exact C]].
- apply(Yduu s t h hp next out root r sec live kinds more ks row hp(proj1 Row)ltac:(pose proof G as(_&_&Hroom&Floor&_);unfold YgK in Floor;change(w2n YG)with 2701132496 in Floor;lia) (N.le_refl _)ltac:(lia)AlEnd End Grow Origin Away).
Qed.
End QapY.
Module QapZ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qaf Qab.
Import Parameters.
Import QanL QanM QcN Qau QqD QG QJ SiteTracker.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QapY QamX QamY Qaoy Qap1 Qam1 Qi7 Qalv QEu QalS Qaoq Qand QalT.
Theorem Ydve {F}(start caller last:state 64 F)cache h hp out root sec row live kinds addr buf len vp bytes:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(account_insert_site addr buf len)caller ->Ya caller(strlit "state_mpt")h ->Ya caller buf vp ->Ya caller len(n2w bytes) ->1<=bytes<=110 ->YA1 hp h kinds live vp(n2w bytes) ->Yq row=cache ->Yau row=20 ->YaR caller hp row ->Ynf caller h hp out root sec live kinds ->Yhq caller(w2n hp)(OutsideInterval(YgK out)(w2n h)(w2n h+16))live kinds -> (forall w,YC7 caller h hp root sec live kinds w ->YEK hp row w) ->YgK out<=w2n cache ->evaluate(account_insert_site addr buf len,caller)=(None,last) ->Ydue last cache h out sec(OutsideInterval(YgK out)(w2n h)(w2n h+16)).
Proof.
intros M B At H P L Bound Value Addr SizeR Row Graph Paths Apart Early Exec.
destruct(call_none _ _ _ _ Exec)as(body&ls&rt&ret&fin&Enter&Run& ->).
set(args:=[Var Local(strlit "state_mpt");addr;Const(n2w 20);Var Local buf;Var Local len]:list(exp 64))in*.
set(vn:=n2w bytes:word 64)in*.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(Ydv caller _ args body ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.QamX.setter_decl eq_refl eq_refl)as(handle& -> &Handle&Hm).
destruct(Ydv caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter ProofBatch0064.QamX.setter_decl eq_refl eq_refl)as(ptr&_&Pointer&Vp).
destruct(Ydv caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.QamX.setter_decl eq_refl eq_refl)as(size&_&Size&Vn).
change(FLOOKUP(locals caller)(strlit "state_mpt")=Some(ValWord handle))in Handle;rewrite H in Handle;injection Handle as<-.
change(FLOOKUP(locals caller)buf=Some(ValWord ptr))in Pointer;rewrite P in Pointer;injection Pointer as<-.
change(FLOOKUP(locals caller)len=Some(ValWord size))in Size;rewrite L in Size;injection Size as<-.
destruct(Ydv caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter ProofBatch0064.QamX.setter_decl eq_refl eq_refl)as(klen&_&Ev&K).
change(Some(ValWord(n2w 20))=Some(ValWord klen))in Ev;injection Ev as<-.
destruct(Ydmf hp h kinds live vp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Value)as(Pnz&Lnz&Ext).
set(entry:=set_locals ls(dec_clock caller)).
assert(R:YaR entry hp row)by(exact(YiL caller entry hp row eq_refl Row)).
apply(Ydul fin);[reflexivity|].
exact(Ydvd start entry fin cache h hp out root sec row live kinds vp vn ret M B(reached_child _ _ _ _ _ _ At(called_run(Some(None,None))_ args caller _ ls rt Enter))Hm Vp Vn K Pnz Lnz Value Addr SizeR R Graph Paths Apart Early Run).
Qed.
End QapZ.
Module Qapa.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qae Qaf Qab.
Import Parameters.
Import QanL QanM QanJ Qane QcN Qau QY QG QJ SiteTracker.
Open Scope N_scope.
Import Qani Qanj Qw3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap1 Qaoy Qama Qam1 Qamb Qamc Qalz Qalv QcN QEu Qw3 QkC QeL QapU QapQ QapP QapT QamY Qb7.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qi7.
Theorem Ydvf {F}(start en s t:state 64 F)cache roots upper h out sec addr buf len xs:mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start replay en ->lreach replay en(Ydmj addr buf len xs)s ->List.nth_error xs 4=Some(Var Local buf) ->YgK out<=w2n cache ->w2n cache<=w2n roots ->YU2 s cache roots upper h out sec ->Ya s(strlit "state_mpt")h ->buf<>len ->buf<>strlit "state_mpt" ->len<>strlit "state_mpt" ->evaluate(Ydmj addr buf len xs,s)=(None,t) ->YU2 t cache roots upper h out sec.
Proof.
intros M B Sites En At Operand Early Order(hp&row&peer&root&live&kinds&Addr&Ad2&Size&Sz2&Sep&Row&Peer&G&Paths&Base&Nodes&Apart)Handle Diff Bh Lh Run.
destruct(ProofBatch0064.Qama.Ydmk _ _ _ _ _ _ _ Run)as(a&als&art&ptr&mid&last&Alloc&Returns&E1&EncRun& ->).
destruct(ProofBatch0064.Qama.Ydmk _ _ _ _ _ _ _ EncRun)as(b&bls&brt&rv&z&endstate&Encode&Enc&E2&SetRun& ->).
pose proof(reached_trans _ _ _ _ _ _ En(Yaa _ _ _ _ At))as Actual.
destruct account_alloc_checked as(W&I&Init).
destruct(YCH Y63 W I Init eq_refl eq_refl start s(Ydmj addr buf len xs)M B eq_refl Actual)as(top&Ptr&_&Lim&Al).
pose proof(proj1 G)as Hp;unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
destruct(YdvS s mid z cache roots upper h hp out root sec row peer live kinds buf a als art ptr xs b bls brt rv(YJ _ _(proj1 M)_ _ Actual)Lim Al Addr Ad2 Size Sz2 Sep Row Peer Base Nodes G Paths Apart ltac:(unfold YgK in Early;lia)ltac:(unfold YgK in Early;lia)Alloc Returns Operand Encode Enc)as(PtrVal&Ready&bytes&Width&Ret&Value).
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ At E1)E2)as Site.
lazymatch type of Site with lreach _ _ _ ?state=>set(caller:=state)in*end.
assert(Args:Ya caller(strlit "state_mpt")h/\Ya caller buf hp/\Ya caller len(n2w bytes)).
{ unfold caller,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;rewrite PtrVal,Ret;repeat destruct(decide _);intuition congruence. }
destruct Args as(Ah&Ap&An).
destruct(call_none _ _ _ _ SetRun)as(pc&ls&rt&ret&fin&Enter&Exec& ->).
set(args:=[Var Local(strlit "state_mpt");addr;Const(n2w 20);Var Local buf;Var Local len]:list(exp 64)).
destruct(Ydmf(Yab hp(n2w 128))h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Value)as(Pnz&Lnz&Ext).
destruct Ready as(A&D&Z&Sz&AD&R&Q&Graph&Zone&Low&Ns&Away).
assert(Input:YdvR caller cache roots upper h out sec(Yab hp(n2w 128))row peer root live kinds).
{ unfold YdvR;repeat first[exact A|exact D|exact Z|exact Sz|exact AD|exact(YiL z caller _ _ eq_refl R)|exact(YiL z caller _ _ eq_refl Q)|exact Graph|exact Zone|exact Low|exact Ns|exact Away|split]. }
apply(YdvV fin);[reflexivity|].
exact(proj1(YdvX start caller fin args pc ls rt ret(Some(None,None))h(Yab hp(n2w 128))out root sec live kinds hp(n2w bytes)cache roots upper row peer M B Sites(reached_trans _ _ _ _ _ _ En(Yaa _ _ _ _ Site))eq_refl eq_refl(ex_intro _ _(conj eq_refl Ap)) (ex_intro _ _(conj eq_refl An))Ah(or_intror(conj Pnz(conj Lnz Value)))Early ltac:(lia)Input Enter Exec)).
Qed.
End Qapa.
Module Qapb.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qae Qab.
Import Parameters.
Import QalO QcN Qat Qau QJ SiteTracker.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qand Qaoq Qalw QalU QalT QalR QaP QuI Qalv Qa8 QEu.
Import Classical.
Import Qzz.
Local Opaque evaluate.
Import Qaoz QapP QEu.
Theorem Ydvg {F}(s t:state 64 F)cache roots(upper:word 64)h hp next out root sec row peer live kinds p res:Yq row=cache ->Yq peer=roots ->Yau row=20 ->Yau peer=20 ->Yav(YV peer)row ->YaR s hp row ->YaR s hp peer ->Ynf s h hp out root sec live kinds ->Yhq s(w2n hp)(OutsideInterval(YgK out)(w2n h)(w2n h+16))live kinds ->w2n upper<=w2n h ->(forall n,live n ->w2n upper<=w2n n) -> (forall a,YC7 s h hp root sec live kinds a ->YEK hp row a/\YEK hp peer a) ->Yn t next ->w2n hp<=w2n next ->FLOOKUP(globals t)(strlit "mpt_hash_scratch")=FLOOKUP(globals s)(strlit "mpt_hash_scratch") ->evaluate(p,s)=(res,t) -> (forall r,r=row \/r=peer ->forall b n a,YV r b n ->YC b n a ->memory t a=memory s a) -> (forall a,YC7 s h hp root sec live kinds a ->memory t a=memory s a) ->YU2 t cache roots upper h out sec.
Proof.
intros A B Z Sz ApartTables Row Peer G Paths Base Floor Apart Hp Grow Hash Run Tables Words.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
set(writes:=fun a=>~YC7 s h hp root sec live kinds a).
assert(Change:YvZ writes(memory s)(memory t)).
{ intros a Not;destruct(classic(YC7 s h hp root sec live kinds a));[now apply Words|contradiction]. }
assert(Nodes:YiA(cells(YPh h hp kinds live))writes)by(intros a N W;apply W;left;exact N).
assert(Head:YiA(cells(YcFo h root sec))writes)by(intros a N W;apply W;right;left;exact N).
assert(Slices:YiA(YdiM s live kinds)writes)by(intros a N W;apply W;right;right;exact N).
pose proof(YdiN s t h hp next out root sec live kinds p res writes G Hp Grow Hash Run Change Nodes Head Slices)as End.
pose proof G as(_&_&_&_&_&_&Blocks&_).
exists next,row,peer,root,live,kinds;split;[exact A|];split;[exact B|];split;[exact Z|];split;[exact Sz|];split;[exact ApartTables|];split;[exact(Ydgw s t hp row next Row Grow D Byte(Tables row(or_introl eq_refl)))|split;[exact(Ydgw s t hp peer next Peer Grow D Byte(Tables peer(or_intror eq_refl)))|split;[exact End|split;[|split;[exact Base|split;[exact Floor|]]]]]].
- exact(YdkP s t h hp next out root sec live kinds _ writes Blocks Paths Change Nodes End).
- intros a In;destruct(Apart a(Ydug s t h hp next root sec live kinds Blocks(fun a N=>Words a(or_introl N))a In))as(R&Q).
split;apply(Yduh hp next);assumption.
Qed.
End Qapb.
Module Qapc.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ QN QT Qae Qaf Qab.
Import Parameters.
Import Qau QG QJ SiteTracker.
Open Scope N_scope.
Import QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao3 Qanb QaVL QyI QbJ Qai Qan Qd1 QaP Qalv Qa8 QEu QanQ Qks Qag ProtectedGlobal.
Import Qap0 QapP Qapb.
Theorem Ydvh {F}(start s t:state 64 F)cache roots upper h out sec ret:w2n cache<=w2n roots ->mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YAY ->Yiq start key) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start YC2 s ->w2n YG<=w2n cache -> (forall p,FLOOKUP(globals(YcJ start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=w2n cache) ->YU2 s cache roots upper h out sec ->evaluate(YC2,s)=(Some(panSem.Return ret),t) ->YU2 t cache roots upper h out sec.
Proof.
intros Order M B Constants P S At Floor Scratch(hp&row&peer&root&live&kinds&Addr&PeerAddr&Size&Sz&AD&Row&Peer&G&Paths&Base&Nodes&Apart)Run.
destruct(YdqP start s M B At)as(old&Ptr&_&Lim&Al).
pose proof(proj1 G)as H;unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
assert(Alloc:YaK(w2n hp)(globals s))by(exists hp;split;[exact H|split;[lia|exact Lim]]).
set(lo:=N.min(w2n cache)(YgK out)).
assert(Sp:w2n YG<=lo)by(unfold lo,YgK;lia).
assert(Nib:forall p,FLOOKUP(globals(YcJ start))(strlit "mpt_nib_scratch")=Some(ValWord p) ->w2n p+64<=lo).
{ intros p Found;pose proof(YdqR start s M B At out(proj1(proj2 G))p Found);pose proof(Scratch p Found);unfold lo,YgK;lia. }
assert(End:lo<=w2n hp)by(destruct G as(_&_&Room&Low&_);unfold lo;lia).
destruct(YdrB true start s t hp lo 0(Some(panSem.Return ret))M B Constants P S At Run(N.le_0_l _)Sp Nib End Alloc s t ret(reached_root _ _)Run(conj Alloc(fun _ _ _=>eq_refl)))as((top&Last&Grow&_) &Words).
eapply(Ydvg s t cache roots upper h hp top out root sec row peer live kinds YC2 _ Addr PeerAddr Size Sz AD Row Peer G Paths Base Nodes Apart Last Grow); [exact(Yap _ _(proj1 mpt_scratch_checks)(YC2,s)(YJ _ _(proj1 M)_ _ At)eq_refl _ _ Run)|exact Run| |].
- intros r[->| ->]b n a Seg Cell;[destruct(YdsF s hp row b n a(proj1 Row)Seg Cell)|destruct(YdsF s hp peer b n a(proj1 Peer)Seg Cell)];apply Words;unfold lo;rewrite ?Addr,?PeerAddr in*;lia.
- intros a In;destruct(Yduj s h hp out root sec live kinds a G Al In);apply Words;unfold lo;lia.
Qed.
End Qapc.
Module Qapd.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import SiteTracker QJ QdO QfR Qab QaB QaZ.
Open Scope N_scope.
Local Opaque evaluate.
Import QamZ.
Section Check.
Context {F:Type}(root:prog 64)(en:state 64 F)(P:state 64 F->Prop).
Variable leaf:prog 64->bool.
Variable bound:funname->bool.
Hypothesis same:forall s t,Yj t=Yj s ->clock t<=clock s ->P s ->P t.
Local Abbreviation phrase:= (YS6 root en P).
Hypothesis atomic:forall p,leaf p=true ->phrase p.
Hypothesis binding:forall key sh f args tail(s u:state 64 F),bound f=true ->lreach root en(DecCall key sh f args tail)s ->lchild(DecCall key sh f args tail)s tail u ->P s ->P u.
Local Lemma normal_region_while g b:ordinary_with_bytes b=true ->phrase b ->phrase(While g b).
Proof.
intros Ord Body s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Run.
destruct(negb _)eqn:On;[|injection Run as<-;exact Own].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro E;subst w;discriminate On).
destruct(evaluate(b,dec_clock s))as[[r|]u]eqn:Eval.
- pose proof(YfF b Ord _ _ _ Eval)as Result;destruct r;try contradiction;discriminate Run.
- pose proof(lrs _ _ _ _ _ _ At(l_wbody g b s w G Nz Tick))as Enter.
pose proof(Body _ _ Enter(same s(dec_clock s)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia)Own)Eval)as Next.
assert(Smaller:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ Eval);cbn[clock dec_clock set_clock]in*;lia).
exact(IH _ Smaller u eq_refl t(lrs _ _ _ _ _ _ At(l_wnext g b s w None u G Nz Tick Eval(or_introl eq_refl)))Next Run).
Qed.
Theorem Ydvi p:normal_region_check leaf bound p=true ->phrase p.
Proof.
induction p;cbn[normal_region_check];match goal with|-context[if leaf ?q then _ else _]=>destruct(leaf q)eqn:Hit end;try solve[intro;exact(atomic _ Hit)];try discriminate.
- intros Safe st t At Own Run.
destruct(YdW _ _ _ _ _ _ Run)as(v&u&Ev&Body& ->).
lazymatch type of At with lreach _ _(Dec _ ?sh _ _)_=>assert(Shape:sh=shape_of v)end.
{ rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ev in Run;destruct(bool_decide _)eqn:C;[apply bool_decide_spec in C;congruence|discriminate]. }
exact(same u(YcU st u _)eq_refl(N.le_refl _) (IHp Safe _ u(lrs _ _ _ _ _ _ At(l_dec _ _ _ _ _ v Ev Shape))(same st(set_var _ v st)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia)Own)Body)).
- rewrite andb_true_iff;intros(A&B)st t At Own Run;destruct(Ya2 _ _ _ _ Run)as(u&Left&Right).
exact(IHp2 B _ _(lrs _ _ _ _ _ _ At(l_seqr _ _ _ _ Left))(IHp1 A _ _(lrs _ _ _ _ _ _ At(l_seql _ _ _))Own Left)Right).
- rewrite andb_true_iff;intros(A&B)st t At Own Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval st e)as[[[w]| |]|]eqn:G;try discriminate.
pose proof(lrs _ _ _ _ _ _ At(l_branch _ _ _ st w G))as Visit.
destruct(negb _)in Run,Visit;[exact(IHp1 A _ _ Visit Own Run)|exact(IHp2 B _ _ Visit Own Run)].
- rewrite andb_true_iff;intros(O&B);apply normal_region_while;auto.
- rewrite andb_true_iff;intros(C&B)st t At Own Run.
destruct(Ydmg _ _ _ _ _ _ _ Run)as(u&v&Edge&Body& ->).
exact(same v(YcU st v _)eq_refl(N.le_refl _) (IHp B _ _(lrs _ _ _ _ _ _ At Edge)(binding _ _ _ _ _ _ _ C At Edge Own)Body)).
Qed.
Theorem Ydvj q t:normal_region_check leaf bound root=true ->P en ->lreach root en q t -> (normal_region_check leaf bound q=true/\P t) \/exists mark s,leaf mark=true/\lreach root en mark s/\P s/\lreach mark s q t.
Proof.
intros Check Init Route;induction Route as[|p s q t At IH Edge];[left;auto|].
destruct IH as[(Safe&Own)|(m&u&Hit&Start&Entry&Tail)].
2:{ right;exists m,u;exact(conj Hit(conj Start(conj Entry(lrs _ _ _ _ _ _ Tail Edge)))). }
destruct(leaf p)eqn:Hit.
{ right;exists p,s;exact(conj Hit(conj At(conj Own(lrs _ _ _ _ _ _(lr0 _ _)Edge)))). }
left;destruct Edge;cbn[normal_region_check]in Safe;rewrite Hit in Safe;repeat rewrite andb_true_iff in Safe.
- exact(conj Safe(same s(set_var x val s)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia)Own)).
- exact(conj(proj1 Safe)Own).
- exact(conj(proj2 Safe)(Ydvi p(proj1 Safe)s u(lrs _ _ _ _ _ _ At(l_seql p q s))Own H)).
- destruct Safe as[A B];destruct(negb _);auto.
- exact(conj(proj2 Safe)(same s(dec_clock s)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia)Own)).
- destruct Safe as[Ord Body];split;[cbn[normal_region_check];now rewrite Hit,Ord,Body|].
destruct H3 as[Normal|Next];subst r.
+exact(Ydvi p Body(dec_clock s)u(lrs _ _ _ _ _ _ At(l_wbody g p s w H H0 H1)) (same s(dec_clock s)eq_refl ltac:(cbn[set_var set_locals dec_clock set_clock clock];lia)Own)H2).
+pose proof(YfF p Ord _ _ _ H2)as Exit;contradiction.
- discriminate.
- split;[exact(proj2 Safe)|];eapply binding;[exact(proj1 Safe)|exact At|eapply l_cont;eassumption|exact Own].
Qed.
End Check.
End Qapd.
Module Qape.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qamb Qama Qam1 Qalz QamZ QJ SiteTracker QN QT Qab QeL Qcf.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qamc QapX Qapd.
Theorem Ydvk {F}(en caller:state 64 F)p(P:state 64 F->Prop): (forall a b,Yj b=Yj a ->clock b<=clock a ->P a ->P b) -> (forall q,account_leaf q=true ->YS6 account_tail en P q) -> (forall key sh f args tail(st u:state 64 F),account_bound f=true ->lreach account_tail en(DecCall key sh f args tail)st ->lchild(DecCall key sh f args tail)st tail u ->P st ->P u) ->P en ->lreach account_tail en p caller ->Ydva p=true ->P caller.
Proof.
intros Same Atomic Bind Init At Mut.
destruct(Ydvj account_tail en P account_leaf account_bound Same Atomic Bind p caller(proj1 ProofBatch0064.Qamb.account_checked)Init At)as[(_&Done)|(q&u&Leaf&Reach&Own&Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_& ->)|(next&v&Edge&Route)];[exact Own|].
pose proof(proj1(forallb_forall _ _)QapX.marked_children_clear q(lreach_sub _ _ _ _ Reach))as Clear.
change(negb(account_leaf q)||QapX.Ydvb q=true)in Clear;rewrite Leaf in Clear;change(QapX.Ydvb q=true)in Clear.
pose proof(lreach_sub _ _ _ _ Route)as Inside.
exfalso;destruct Edge;cbn[QapX.Ydvb]in Clear;try discriminate;match type of Clear with forallb _ ?xs=true=>assert(Incl:List.In p xs)end;try solve[cbn[subs List.tl];exact Inside|cbn[subs List.tl];apply in_app_iff;auto|destruct(negb _)in Inside;cbn[subs List.tl];apply in_app_iff;auto].
all:pose proof(proj1(forallb_forall _ _)Clear p Incl)as No;change(negb(Ydva p)=true)in No;now rewrite Mut in No.
Qed.
End Qape.
Module Qapf.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL Qa8 QaK Qau.
Open Scope N_scope.
Local Lemma Ydvl a b c d h:a+(2*b+1)*(8*c)<=d ->d<h ->8*c<h.
Proof. nia. Qed.
Local Lemma Ydvm x y h:x+(2*y+1)*8<=h ->2*y<=h.
Proof. lia. Qed.
Local Lemma Ydvn x y m:x<m ->y<m ->x mod m=y mod m ->x=y.
Proof. intros L R;rewrite(N.mod_small x m L),(N.mod_small y m R);auto. Qed.
Lemma Y8M {F}(s:state 64 F)hp top r old:Ybi s hp r ->Ybi s top old ->Yq r=Yq old ->r=old.
Proof.
destruct r as[addr size lanes[keys nodes ord half]],old as[addr' size' lanes' [keys' nodes' ord' half']].
intros(_&_&_&_&_&_&_&End&pos&nx&live&slots& (_&_&Kn&_&Fits&Sz&Str&Ks&Ns&_&Ord) &Header&_) (_&_&_&_&_&_&_&Prior&pos' &nx' &live' &slots' & (_&_&Kn' &_&Fits' &Sz' &Str' &Ks' &Ns' &_&Ord') &Header' &_)Eq.
cbn in Eq;subst addr'.
pose proof(proj2(Header 80 _ ltac:(right;right;left;reflexivity)))as Cap.
pose proof(proj2(Header' 80 _ ltac:(right;right;left;reflexivity)))as Cap'.
unfold Yao in*;destruct Sz as(_&Wsz),Sz' as(_&Wsz'),Str as(_&Wstr),Str' as(_&Wstr'),Ks as(_&K),Ks' as(_&K'),Ns as(_&Nw),Ns' as(_&Nw'),Ord as(_&O),Ord' as(_&O').
cbn[Yq Yau table_lanes table_arrays_at array_keys array_nodes array_order]in*.
rewrite Wsz in Wsz';rewrite Wstr in Wstr';rewrite K in K';rewrite Nw in Nw';rewrite O in O';rewrite Cap in Cap'.
injection Wsz' as Size;injection Wstr' as Stride;injection Cap' as Capacity;injection K' as<-;injection Nw' as<-;injection O' as<-.
unfold Yc5,Qau.table_stride in*;cbn[array_half table_arrays_at table_lanes]in*.
pose proof(w2n_lt hp);pose proof(w2n_lt top);pose proof(w2n_lt nodes).
assert(L1:8*lanes<dimword 64)by(exact(Ydvl _ _ _ _ _ Kn(w2n_lt nodes))).
assert(L2:8*lanes'<dimword 64)by(exact(Ydvl _ _ _ _ _ Kn' (w2n_lt nodes))).
pose proof(Ydvm _ _ _ End)as Cap1;pose proof(Ydvm _ _ _ Prior)as Cap2.
assert(Ehalf:2*half=2*half')by(apply(Ydvn _ _(dimword 64));[exact(N.le_lt_trans _ _ _ Cap1(w2n_lt hp))|exact(N.le_lt_trans _ _ _ Cap2(w2n_lt top))|exact Capacity]).
assert(Estride:8*lanes=8*lanes')by(exact(Ydvn _ _ _ L1 L2 Stride)).
assert(Esize:size=size')by(exact(Ydvn _ _ _(N.le_lt_trans _ _ _ Fits L1)(N.le_lt_trans _ _ _ Fits' L2)Size)).
assert(Eh:half=half')by(clear -Ehalf;lia);assert(El:lanes=lanes')by(clear -Estride;lia);now rewrite Eh,El,Esize.
Qed.
End Qapf.
Module Qapg.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qae Qab.
Import Parameters.
Import QanL QanM QanJ Qane Qau QJ SiteTracker.
Open Scope N_scope.
Import Qang Qani Qanj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaos Qaoz Qaoy Qand Qaoq Qal6 QaP Qalv Qa8 QkC.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QapP Qapf Qabo.
Theorem Ydvo {F}(s t:state 64 F)cache roots upper h out sec key value ret hp:YU2 s cache roots upper h out sec ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+20+7<=w2n cache ->mapped s ->Ya s(strlit "t")cache ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YU2 t cache roots upper h out sec.
Proof.
intros(top&row&peer&root&live&kinds&A&B&Z&Sz&ApartTables&R&Q&G&Paths&Base&Nodes&Apart)Hp Al Lim Fit M T K V Run.
pose proof(proj1 G)as P;unfold Yn in Hp,P;rewrite P in Hp;injection Hp as<-.
assert(KeyBound:w2n key+Yau row+7<=w2n(Yq row))by(now rewrite Z,A).
assert(Ht:Ya s(strlit "t")(Yq row))by(now rewrite A).
destruct(YduX s t h top out root sec live kinds row key value ret _ G Paths R Al Lim KeyBound M Ht K V(fun a In=>proj1(Apart a In))Run)as(next&fresh&Ptr&Grow&Addr&Size&New&Graph&Zone&Sep).
destruct(Yd5n s t top row peer key value ret R Q ApartTables P Al Lim KeyBound M Ht K V Run)as(Preserved&_).
pose proof(Ydfk _ top next _ Preserved(proj1 Grow))as Peer.
assert(Both:YAo cache roots(fun _=>False)s).
{ exists top,row,peer;split;[exact P|split;[exact Lim|split;[exact A|split;[exact B|split;[exact Z|split;[exact Sz|split;[exact R|split;[exact Q|split;[exact ApartTables|tauto]]]]]]]]]. }
destruct(YdrJ s t cache roots _ key value ret Both ltac:(intros z Pz;unfold Yn in Pz;rewrite P in Pz;injection Pz as<-;exact Al)Fit M T K V Run)as((stop&r&q&Hstop&_&Ar&D&_&_&Rr&Qq&AD&_) &_).
pose proof(Y8M t next stop fresh r(proj1 New)(proj1 Rr)ltac:(congruence))as<-.
pose proof(Y8M t next stop peer q(proj1 Peer)(proj1 Qq)ltac:(congruence))as<-.
exists next,fresh,peer,root,live,kinds;split;[congruence|split;[exact B|split;[congruence|split;[exact Sz|split;[exact AD|split;[exact New|split;[exact Peer|split;[exact Graph|split;[exact Zone|split;[exact Base|split;[exact Nodes|]]]]]]]]]]].
intros w In;split;[exact(Sep w In)|]. apply(Yduh top next peer w(proj1 Grow)).
enough(Prev:YC7 s h top root sec live kinds w)by(exact(proj2(Apart w Prev))).
refine(Ydug s t h top next root sec live kinds _ _ w In);[exact(proj1(proj2(proj2(proj2(proj2(proj2(proj2 G)))))))|].
intros a Cell;apply(YduU s t top row key value ret a(proj1 R)P Lim M Ht K V Run);exact(proj1(Apart a(or_introl Cell))).
Qed.
End Qapg.
Module Qaph.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qab.
Import Parameters.
Import QanL QanM QanJ Qane Qau QaK QqD Qac QY QG QJ SiteTracker.
Open Scope N_scope.
Import Qani Qanj Qw3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaoy QaP Qalv Qa8 Qw3 QkC.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QapP QapT Qapg.
Theorem Ydvp {F}(start en caller t:state 64 F)cache roots upper h out sec pc ls rt ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en YZe caller ->Ya caller(strlit "cache")cache ->(forall x,lreach replay en YdqF x ->clock caller<=clock x ->exists row,Ya x(strlit "sw")(Yq row) /\Ybi x cache row/\Yau row=20) ->YU2 caller cache roots upper h out sec ->QJ.entry_call caller(strlit "htab_set")[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->YU2 t cache roots upper h out sec.
Proof.
intros M B Outer At Tab Items Prior Enter Run.
pose proof(reached_trans _ _ _ _ _ _ Outer(Yaa _ _ _ _ At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct ProofBatch0065.Qane.cache_heap_checked as(W&I).
destruct(YCH _ W I eq_refl eq_refl eq_refl start caller YZe M B eq_refl Site)as(top&Ptr&_&Lim&Al).
set(args:=[Var Local(strlit "cache");RField 1(Var Local(strlit "s2"));Const(n2w 1)]:list(exp 64))in*.
destruct(Ydv caller _ args pc ls rt _ _ _ 0%nat _ _(proj1 Ms)Enter ProofBatch0065.Qane.table_decl eq_refl eq_refl)as(tab& -> &E&T).
change(Ya caller(strlit "cache")tab)in E;unfold Ya in E,Tab;rewrite Tab in E;injection E as<-.
destruct(Ydv caller _ args _ ls rt _ _ _ 1%nat _ _(proj1 Ms)Enter ProofBatch0065.Qane.table_decl eq_refl eq_refl)as(key&_&Ev&K).
destruct(Ydv caller _ args _ ls rt _ _ _ 2%nat _ _(proj1 Ms)Enter ProofBatch0065.Qane.table_decl eq_refl eq_refl)as(value&_&_&V).
pose proof(YdqH en caller cache key(path_mapped _ _ _ _ M Outer)At Ev Items)as Fit.
set(z:=set_locals ls(dec_clock caller))in*.
apply(Ydvo z t cache roots upper h out sec key value ret top);[exact(YdvV caller z cache roots upper h out sec eq_refl Prior)|exact Ptr|exact Al|exact Lim|exact Fit|exact Ms|exact T|exact K|exact V|exact Run].
Qed.
End Qaph.
Module Qapi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qama Qam1 Qalz QJ Qaf SiteTracker QQ QG QY QN QT Qey QbB Qab QalN QaZ QeL Qcf QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qamb QapW QapX QapP QapT Qapa QanJ Qapc Qi7 Qanj QanI Qb7 Qai Qan Qd1 QyI QbJ QEu Qape Qaph QanM Qau QaJ QaK.
Theorem Ydvq {F}(start en s caller:state 64 F)cache roots upper h out sec p:mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->(forall key,List.In key YAY ->Yiq start key) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start replay en ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->Ya s(strlit "cache")cache ->YgK out<=w2n cache ->w2n cache<=w2n roots ->w2n YG<=w2n cache -> (forall ptr,FLOOKUP(globals(YcJ start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) -> (forall x,lreach replay en YdqF x ->clock caller<clock x ->exists row,Ya x(strlit "sw")(Yq row) /\Ybi x cache row/\Yau row=20) ->YU2 s cache roots upper h out sec ->lreach account_tail s p caller ->Ydva p=true ->YU2 caller cache roots upper h out sec.
Proof.
intros M B Sites Constants P S Outer Visit Handle Cache Floor Order Sp Nib Items Init Path Mark.
assert(Table:forall a b,lreach account_tail s YZe a ->YU2 a cache roots upper h out sec ->evaluate(YZe,a)=(None,b) ->clock caller<=clock b ->YU2 b cache roots upper h out sec).
{ intros a b At Own Run EndTime;destruct(call_none _ _ _ _ Run)as(pc&ls&rt&ret&fin&Enter&Exec& ->).
assert(Tab:Ya a(strlit "cache")cache)by(unfold Ya;rewrite(Yjq(strlit "cache")account_tail s _ a ltac:(vm_compute;reflexivity)At);exact Cache).
assert(Before:clock caller<clock a)by(pose proof Enter as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Exec);cbn[set_locals dec_clock clock set_clock]in*;lia).
apply(YdvV fin);[reflexivity|exact(Ydvp start en a fin cache roots upper h out sec pc ls rt ret M B Outer(ProofBatch0064.Qamb.compose _ _ _ _ _ _ Visit At)Tab(fun x AtX Time=>Items x AtX ltac:(lia))Own Enter Exec)]. }
assert(Opt:QanI.optional_account_frame account_tail s(fun st=>YU2 st cache roots upper h out sec)).
{ intros a b ret At Exec Own;exact(Ydvh start a b cache roots upper h out sec ret Order M B Constants P S(reached_trans _ _ _ _ _ _ Outer(reached_trans _ _ _ _ _ _(Yaa _ _ _ _ Visit)At))Sp Nib Own Exec). }
destruct(YdvZ start en s cache roots upper h out sec M B Sites Outer Visit Handle Floor ltac:(lia)Opt)as(Plain&Optional).
set(OwnAt:=fun st:state 64 F=>clock caller<=clock st ->YU2 st cache roots upper h out sec).
enough(Done:OwnAt caller)by(exact(Done(N.le_refl _))).
eapply(Ydvk s caller p OwnAt);[intros a b E Time Before Active;apply(YdvV a);[exact E|apply Before;lia]| | |intros _;exact Init|exact Path|exact Mark].
- intros q Leaf st t At Before Run Time;pose proof(evaluate_clock _ _ _ _ Run)as Le;pose proof(Before ltac:(lia))as Own;rename p into target;rename q into p.
destruct(Y63 p)eqn:Alloc.
{ assert(H:Ya st(strlit "state_mpt")h)by(unfold Ya;rewrite(Yjq _ _ _ _ _(proj2 ProofBatch0064.Qamb.account_checked)At);exact Handle).
assert(Seen:List.In p(List.filter Y63(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Alloc]).
pose proof(ProofBatch0064.Qamb.compose _ _ _ _ _ _ Visit At)as Actual.
let sites:=eval vm_compute in(List.filter Y63(subs account_tail))in change(List.In p sites)in Seen.
destruct Seen as[<-|[<-|[]]].
all:eapply(Ydvf start en st t);[exact M|exact B|exact Sites|exact Outer|exact Actual|reflexivity|exact Floor|exact Order|exact Own|exact H|discriminate|discriminate|discriminate|exact Run].
}
destruct(ProofBatch0064.Qamb.Ydmp p)eqn:W.
{ destruct(classical_dec(p=YZe))as[->|Diff];[exact(Table st t At Own Run Time)|exact(Plain p Diff W _ _ At Own Run)]. }
destruct(ProofBatch0064.Qamb.Ydmo p)eqn:End.
{ destruct p;cbn[ProofBatch0064.Qamb.Ydmo]in End;try discriminate;destruct p1,p2;cbn in End;try discriminate;destruct(Ya2 _ _ _ _ Run)as(u&_&Return);rewrite evaluate_eqn in Return;cbn[evaluate_body]in Return;destruct(eval u e);try discriminate;destruct(_<=?_);discriminate. }
destruct p;cbn[account_leaf]in Leaf;try solve[rewrite Alloc,W,End in Leaf;discriminate];try discriminate.
+rewrite evaluate_eqn in Run;injection Run as<-;exact Own.
+destruct v;try discriminate;destruct(YcZ _ _ _ _ Run)as(x&_& ->);apply(YdvV st);[reflexivity|exact Own].
- intros key sh f args tail st u Check At Edge Before Time;pose proof(Yay _ _ _ _(Yaa _ _ _ _(lrs _ _ _ _ _ _(lr0 _ _)Edge)))as Le;pose proof(Before ltac:(lia))as Own;unfold account_bound in Check;apply orb_true_iff in Check as[Read|Name].
2:{ apply bool_decide_spec in Name;subst;exact(Optional key sh args tail st u At Edge Own). }
inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _|- _=>destruct Enter as(vs&_&Lookup&_)end.
pose proof(Ydb _ _ _ _(Ydb _ _ _ _(YJ _ _(proj1 M)_ _ Outer)Visit)At)as C;rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _=>pose proof(ProofBatch0063.QalN.Ydgt f Read vs p ls _ Lookup(set_locals ls(dec_clock st))z _ C R)as Eq end.
apply(YdvV st _ cache roots upper h out sec);[exact Eq|exact Own].
Qed.
End Qapi.
Module Qapj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamc Qamb Qama Qam0 Qcf QeL Qamn Qaml Qamk Qamm Qamx Qalv QJ SiteTracker QT.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition constructor_mark(p:prog 64):=match p with DecCall m _ f _ _=>bool_decide(f=strlit "mpt_from_witness") &&bool_decide(m=strlit "state_mpt")|_=>false end.
Import QapX Qanj.
Definition Ydvr:prog 64:=Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "state_mpt");Var Local(strlit "out")].
Local Definition digest_mark(p:prog 64):=match p with|Call _ f[Var Local k;Var Local arg]=>bool_decide(f=strlit "mpt_root") &&bool_decide(k=strlit "state_mpt") &&bool_decide(arg=strlit "out")|_=>false end.
Local Definition marker:=Eval vm_compute in List.hd Skip(List.filter ProofBatch0064.Qamb.Ydmo(subs account_tail)).
Local Example account_digest_sites:inside_mark constructor_mark digest_mark replay=true/\List.filter constructor_mark(subs replay)=[Y64] /\ inside_mark ProofBatch0064.Qamb.Ydmo digest_mark account_tail=true/\List.filter ProofBatch0064.Qamb.Ydmo(subs account_tail)=[marker].
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydvs {F}(en caller:state 64 F):lreach replay en Ydvr caller ->exists s,lreach replay en account_tail s/\lreach account_tail s marker caller/\Ydva marker=true.
Proof.
intros At;destruct account_digest_sites as(C&Cs&R&Rs).
destruct(Y3T constructor_mark digest_mark replay en caller Ydvr C At eq_refl)as(q&before&Is&Visit&Path).
assert(In:List.In q(List.filter constructor_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Cs in In;destruct In as[<-|[]].
let args:=eval vm_compute in(match Y64 with DecCall _ _ _ a _=>a|_=>[]end)in change(lreach(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)before Ydvr caller)in Path;destruct(lreach_first _ _ _ _ Path)as[(D&_)|(next&u&Edge&Tail)];[discriminate D|].
assert(Eq:next=account_tail)by(inversion Edge;reflexivity);subst next.
destruct(Y3T ProofBatch0064.Qamb.Ydmo digest_mark account_tail _ caller Ydvr R Tail eq_refl)as(q&atroot&Mark&Seen&Route).
assert(In:List.In q(List.filter ProofBatch0064.Qamb.Ydmo(subs account_tail)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Seen)|exact Mark]).
rewrite Rs in In;destruct In as[<-|[]].
let last:=eval vm_compute in(match marker with Seq _ p=>p|_=>Skip end)in change(lreach(Seq Ydvr last)atroot Ydvr caller)in Route.
destruct(lreach_seq _ _ _ _ _ Route)as[(Bad&_)|[Direct|(mid&_&Bad)]];[discriminate Bad| |].
2:{ destruct(lreach_first _ _ _ _ Bad)as[(Eq&_)|(next&v&E&_)];[discriminate Eq|inversion E]. }
destruct(lreach_first _ _ _ _ Direct)as[(_& ->)|(next&v&E&_)];[|inversion E].
eexists;split;[eapply lrs;[exact Visit|exact Edge]|split;[exact Seen|reflexivity]].
Qed.
End Qapj.
Module Qapk.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qab.
Import Parameters.
Import QanL QanM QanJ Qane QcN Qau QqD QG QJ SiteTracker.
Open Scope N_scope.
Import Qani Qanj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaow Qamt Qalv QalT Qand Qaoq Qaox.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QapP Qapf.
Local Example root_decl:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem Ydvt {F}(en caller:state 64 F)cache roots upper h out args ls rt:mapped en ->lreach replay en(Call(Some(None,None))(strlit "mpt_root")args)caller ->args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] ->Ya caller(strlit "new_roots")roots ->Ya caller(strlit "state_mpt")h ->YU2 caller cache roots upper h out(n2w 1) ->QJ.entry_call caller(strlit "mpt_root")args(Yh guestFn_mpt_root)ls rt ->let body:=set_locals ls(dec_clock caller)in exists hp root live kinds,Ya body(strlit "m")h/\Ynf body h hp out root(n2w 1)live kinds/\ (forall n,live n ->w2n upper<=w2n n) /\forall row,YaR body hp row ->(Yq row=cache \/Ya caller(strlit "new_roots")(Yq row)) ->forall w,YC7 body h hp root(n2w 1)live kinds w ->YEK hp row w.
Proof.
intros M At ->Rs H(hp&r&peer&root&live&kinds&A&D&_&_&_&R&Q&G&Paths&Base&Nodes&Apart)Enter body.
pose proof(Ydb _ _ _ _(proj1 M)At)as C.
destruct(Ydv caller _ _ _ ls rt _ _ _ 0%nat _ _ C Enter root_decl eq_refl eq_refl)as(w&_&Ev&Arg).
change(Ya caller(strlit "state_mpt")w)in Ev;unfold Ya in Ev,H;rewrite H in Ev;injection Ev as<-.
exists hp,root,live,kinds;split;[exact Arg|split;[exact G|split;[exact Nodes|]]].
intros row Row Cases x In;pose proof(YiL body caller hp row eq_refl Row)as CallerRow.
destruct(Apart x In)as(ForR&ForQ);destruct Cases as[Addr|Local].
- rewrite(Y8M caller hp hp row r(proj1 CallerRow)(proj1 R)ltac:(congruence));exact ForR.
- unfold Ya in Rs,Local;rewrite Rs in Local;injection Local as Addr.
rewrite(Y8M caller hp hp row peer(proj1 CallerRow)(proj1 Q)ltac:(congruence));exact ForQ.
Qed.
End Qapk.
Module Qapl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qama Qam1 Qalz QJ SiteTracker QQ QG QN QT Qey Qab QaZ QeL Qam0 Qcf QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qamb QapW QapX QapP QapT Qapa QanJ Qi7 Qanj Qb7 Qai Qan Qd1 QyI QbJ QEu Qape Qaph QanM Qau QaJ Qapi Qapj Qapk Qang QalI Qxm Qae Qad Qalv QaK Qamy Qamc.
Theorem Ydvu {F}(start en caller:state 64 F) (cache roots upper ws:word 64)lo hi protect p:mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->(forall key,List.In key YAY ->Yiq start key) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n upper<=w2n cache ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en cache ->w2n cache<=w2n Yy ->w2n ws+8<=w2n cache ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yod start en ws lo hi -> (forall s,lreach replay en account_tail s ->Ya s(strlit "cache")cache) -> (forall out,FLOOKUP(globals(YcJ start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->YgK out<=w2n cache) ->w2n cache<=w2n roots -> (forall ptr,FLOOKUP(globals(YcJ start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) -> (forall x,lreach replay en YdqF x ->clock caller<clock x ->exists row,Ya x(strlit "sw")(Yq row) /\Ybi x cache row/\Yau row=20) -> (forall st,lreach replay en Y64 st ->clock caller<clock st ->YqV en ws hi st/\YAo cache roots protect st) ->lreach replay en p caller ->Ydmt p=true ->exists h out,Ya caller(strlit "state_mpt")h/\FLOOKUP(globals(YcJ start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\YU2 caller cache roots upper h out(n2w 1).
Proof.
intros M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Scratch Order Nib Items History At Mut.
destruct(Y3T ProofBatch0064.Qamy.constructor_mark Ydmt replay en caller p(proj1 ProofBatch0064.Qamy.account_region)At Mut)as(q&before&Is&Make&Route).
assert(In:List.In q(List.filter ProofBatch0064.Qamy.constructor_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Make)|exact Is]).
rewrite(proj2 ProofBatch0064.Qamy.account_region)in In;destruct In as[<-|[]].
destruct(lreach_first _ _ _ _ Route)as[(Eq&_)|(next&s&Edge&Path)];[subst p;discriminate Mut|].
let args:=eval vm_compute in(match Y64 with DecCall _ _ _ a _=>a|_=>[]end)in change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)before next s)in Edge.
assert(Eq:next=account_tail)by(inversion Edge;reflexivity);subst next.
pose proof(lrs _ _ _ _ _ _ Make Edge)as Visit.
assert(Mark:Ydva p=true)by(unfold Ydva;rewrite Mut;reflexivity).
pose proof(Yay _ _ _ _(Yaa _ _ _ _ Path))as Time.
destruct(YdvW start en s cache roots upper ws lo hi protect M B P S En U Floor Space Hp Lim Fit Hi Ws Layout Visit(fun st Make Prior=>History st Make ltac:(lia)))as(h&out&Handle&Hash&Graph).
pose proof(Ydvq start en s caller cache roots upper h out(n2w 1)_ M B Sites Constants P S En Visit Handle(Cache s Visit)(Scratch out Hash)Order ltac:(lia)Nib Items Graph Path Mark)as Done.
assert(H:Ya caller(strlit "state_mpt")h)by(unfold Ya;rewrite(Yjq _ _ _ _ _(proj2 ProofBatch0064.Qamb.account_checked)Path);exact Handle).
exists h,out;exact(conj H(conj Hash Done)).
Qed.
End Qapl.
Module Qapm.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qae Qab.
Import Parameters.
Import QcN Qau QG QJ SiteTracker.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap8 Qaoq Qand Qao3 QaP Qalv Qa8 QEu QalS Qt2 QapM Qb7 QapN QapQ QaoZ Qapf.
Theorem Ydvv {F}(start s t:state 64 F)h hp out root sec live kinds vp vn ret cache roots upper row peer bound protect:mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start setter_body s ->Ya s(strlit "m")h ->Ya s(strlit "vptr")vp ->Ya s(strlit "vlen")vn ->Ya s(strlit "klen")(n2w 20) -> ((vp=n2w 0/\vn=n2w 0) \/(vp<>n2w 0/\vn<>n2w 0/\YA1 hp h kinds live vp vn)) ->YgK out<=w2n cache ->YgK out<=w2n roots ->YdvR s cache roots upper h out sec hp row peer root live kinds ->YHd cache roots protect bound s ->evaluate(setter_body,s)=(Some(panSem.Return ret),t) ->YHd cache roots protect bound t/\ forall w,YgK out<=w2n w ->w2n w+8<=w2n upper ->memory t w=memory s w.
Proof.
intros M B Sites At H P L K Cases Cfloor Rfloor(A&D&Z&Sz&AD&R&Q&G&Paths&Base&Nodes&Apart)Tables Run.
destruct(YdvO start s t h hp out root sec live kinds vp vn ret M B Sites At H P L K Cases G Paths Run)as(next&r&more&ks&End&Zone&Grow&Origin&Words&Fr).
pose proof G as(_&_&Room&_).
split.
- destruct Tables as(Alloc&Owned);split.
+destruct Alloc as(top&Top&Fit&Cap);pose proof(proj1 G)as Hp;unfold Yn in Hp;rewrite Hp in Top;injection Top as<-.
destruct(YdvN start s t ret M B At Run)as(final&Last&_&Limit&Al).
pose proof(proj1 End)as Hnext;unfold Yn in Hnext,Last;rewrite Hnext in Last;injection Last as<-.
exists next;split;[exact Hnext|split;[exact(N.le_trans _ _ _ Fit(proj1 Grow))|exact Limit]].
+destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_);apply(Ydtl _ _ _ _ s t Owned Dom Byte).
intros r0 R0 Choices b n w Seg C.
assert(Keep:forall rr,YaR s hp rr ->YgK out<=w2n(Yq rr) -> (forall x,YC7 s h hp root sec live kinds x ->YEK hp rr x) ->YV rr b n ->memory t w=memory s w).
{ intros rr Rr Early Away Segment;destruct(YdsF s hp rr b n w(proj1 Rr)Segment C)as(Low&High).
assert(Off:~YC7 s h hp root sec live kinds w)by(intro It;exact(Yduw hp rr w b n(Away w It)Segment C)).
apply Words;[lia|exact High|intro Eq;subst w;apply Off;right;left;left;reflexivity|apply(Ydux s h hp root sec live kinds rr b n w);[destruct G as(_&_&_&_&_&_&Blocks&_);exact Blocks|exact Away|exact Segment|exact C]]. }
destruct Choices as[Eq|Eq].
*rewrite(Y8M s bound hp r0 row(proj1 R0)(proj1 R)ltac:(congruence))in Seg.
exact(Keep row R ltac:(now rewrite A)(fun w In=>proj1(Apart w In))Seg).
*rewrite(Y8M s bound hp r0 peer(proj1 R0)(proj1 Q)ltac:(congruence))in Seg.
exact(Keep peer Q ltac:(now rewrite D)(fun w In=>proj2(Apart w In))Seg).
- intros w Floor Hi;apply Words;try lia;[intros ->;lia|intros(n&In&Offset);specialize(Nodes n In);lia].
Qed.
End Qapm.
Module Qapn.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qaf Qab.
Import Parameters.
Import QanL QanM QcN Qau QqD QG QJ SiteTracker.
Open Scope N_scope.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaP Qalv Qa8 QEu QalS Qb7 QapQ QamX QqD Qapm QaoZ.
Theorem Ydvw {F}(start caller last:state 64 F)args body ls rt ret kind h hp out root sec live kinds vp vn cache roots upper row peer bound protect:mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->List.nth_error args 0=Some(Var Local(strlit "state_mpt")) ->List.nth_error args 2=Some(Const(n2w 20)) -> (exists e,List.nth_error args 3=Some e/\eval caller e=Some(ValWord vp)) ->(exists e,List.nth_error args 4=Some e/\eval caller e=Some(ValWord vn)) ->Ya caller(strlit "state_mpt")h -> ((vp=n2w 0/\vn=n2w 0) \/(vp<>n2w 0/\vn<>n2w 0/\YA1 hp h kinds live vp vn)) ->YgK out<=w2n cache ->YgK out<=w2n roots ->YdvR caller cache roots upper h out sec hp row peer root live kinds ->YHd cache roots protect bound caller ->QJ.entry_call caller(strlit "mpt_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->YHd cache roots protect bound last/\forall w,YgK out<=w2n w ->w2n w+8<=w2n upper ->memory last w=memory caller w.
Proof.
intros M B Sites At Arg0 Arg2(ep&Arg3&E3) (el&Arg4&E4)H Cases Cmin Rmin Contents Tables Enter Run.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(Ydv caller _ args body ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.QamX.setter_decl eq_refl Arg0)as(handle& -> &Handle&Hm).
destruct(Ydv caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter ProofBatch0064.QamX.setter_decl eq_refl Arg2)as(len&_&Size&K).
destruct(Ydv caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter ProofBatch0064.QamX.setter_decl eq_refl Arg3)as(ptr&_&Ptr&P).
destruct(Ydv caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter ProofBatch0064.QamX.setter_decl eq_refl Arg4)as(value&_&Len&L).
change(Ya caller(strlit "state_mpt")handle)in Handle;unfold Ya in Handle,H;rewrite H in Handle;injection Handle as<-.
injection Size as<-;rewrite E3 in Ptr;injection Ptr as<-;rewrite E4 in Len;injection Len as<-.
set(st:=set_locals ls(dec_clock caller)).
destruct Contents as(A&D&Z&Sz&AD&R&Q&G&Paths&Base&Nodes&Apart).
assert(Input:YdvR st cache roots upper h out sec hp row peer root live kinds).
{ unfold YdvR;split;[exact A|split;[exact D|split;[exact Z|split;[exact Sz|split;[exact AD|split;[exact(YiL caller st hp row eq_refl R)|split;[exact(YiL caller st hp peer eq_refl Q)|exact(conj G(conj Paths(conj Base(conj Nodes Apart))))]]]]]]]. }
exact(Ydvv start st last h hp out root sec live kinds vp vn ret cache roots upper row peer bound protect M B Sites(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter))Hm P L K Cases Cmin Rmin Input(Ydtn cache roots protect bound caller st eq_refl Tables)Run).
Qed.
End Qapn.
Module Qapo.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qalz QalS Qad QU Qae QJ SiteTracker Qcf QeL Qi7 Qam0 QG QY Qw3 QkC QQ QT Qaf.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Definition account_insert_site addr buf len:prog 64:=Call(Some(None,None))(strlit "mpt_set") [loc "state_mpt";addr;Const(n2w 20);Var Local buf;Var Local len].
Local Definition account_target(p:prog 64):=match p with|Call _ f[Var Local k;_;_;Var Local b;Var Local n]=>bool_decide(f=strlit "mpt_set") &&bool_decide(k=strlit "state_mpt") |_=>false end.
Local Definition encoder_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "encode_account")|_=>false end.
Local Example marked_encoders:inside_mark encoder_mark account_target replay=true.
Proof. vm_compute;reflexivity. Qed.
Import QEu Qam1 QapP QapQ Qaoy QcN Qalv.
Theorem Ydvx {F}(start en caller:state 64 F)addr buf len:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en(account_insert_site addr buf len)caller ->exists s site hp,lreach replay en(DecCall buf One(strlit "alloc")[Const(n2w 128)]site)s/\Y63(DecCall buf One(strlit "alloc")[Const(n2w 128)]site)=true/\clock caller<clock s/\Yn s hp/\ forall cache roots upper h out sec,Ya s(strlit "state_mpt")h ->YgK out<=w2n cache ->w2n cache<=w2n roots ->YU2 s cache roots upper h out sec ->exists bytes row peer root live kinds,1<=bytes<=110/\Ya caller buf hp/\Ya caller len(n2w bytes) /\Ya caller(strlit "state_mpt")h/\ YdvR caller cache roots upper h out sec(Yab hp(n2w 128))row peer root live kinds/\YA1(Yab hp(n2w 128))h kinds live hp(n2w bytes).
Proof.
intros M Base Visit Hit.
destruct(Y3T encoder_mark account_target replay en caller _ marked_encoders Hit eq_refl)as(q&u&Mark&At&Route).
assert(Seen:List.In q(List.filter encoder_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
let two:=eval vm_compute in(List.filter encoder_mark(subs replay))in change(List.In q two)in Seen.
destruct Seen as[<-|[<-|[]]].
all:destruct(lreach_first _ _ _ _ Route)as[(Bad&_)|(next&st&Edge&Tail)];try discriminate Bad;inversion Edge;subst;destruct(YFz _ _ _ _ _ _ Tail)as(E& ->);injection E as Ea Eb El;subst addr buf len;match type of At with lreach _ _ ?site _=>destruct(YdkY en u site _ At(conj eq_refl eq_refl))as(s&key&a&als&art&ptr&t&Parent&Alloc&Returns& -> &Operand)end;cbn in Operand;injection Operand as<-;pose proof(reached_trans _ _ _ _ _ _ Visit(Yaa _ _ _ _ Parent))as Reach;destruct account_alloc_checked as(W&I&Init);match type of Parent with lreach _ _ ?parent _=>destruct(YCH Y63 W I Init eq_refl eq_refl start s parent M Base eq_refl Reach)as(hp&Heap&_&Lim&Al)end;do 3 eexists;split;[exact Parent|split;[reflexivity|split;[|split;[exact Heap|]]]]; [pose proof Alloc as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Returns);match goal with R:evaluate(_,_)=(Some(panSem.Return _),?z) |- clock(set_var _ _(set_locals _ ?z))<_=>pose proof(evaluate_clock _ _ _ _ R)end;cbn[set_var set_locals dec_clock set_clock clock]in*;lia|];intros cache roots upper h out sec Handle Early Order(top&row&peer&root&live&kinds&A&D&Z&Sz&AD&R&Q&G&Paths&Floor&Nodes&Apart);pose proof(proj1 G)as Hptr;unfold Yn in Hptr,Heap;rewrite Hptr in Heap;injection Heap as<-;match goal with Enter:QJ.entry_call _ _ ?xs ?body ?ls ?rt,Run:evaluate(?body,_)=(Some(panSem.Return ?rv),?last) |- _=>destruct(YdvS s t last cache roots upper h top out root sec row peer live kinds _ a als art ptr xs body ls rt rv(YJ _ _(proj1 M)_ _ Reach)Lim Al A D Z Sz AD R Q Floor Nodes G Paths Apart ltac:(unfold YgK in Early;lia)ltac:(unfold YgK in Early;lia)Alloc Returns eq_refl Enter Run)as(Ptr&Ready&bytes&Width&Ret&Value);exists bytes,row,peer,root,live,kinds;split;[exact Width|];split;[|split;[|split;[|split;[|exact Value]]]]; [unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;now rewrite Ptr|unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;now rewrite Ret|unfold Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact Handle|destruct Ready as(A2&D2&Z2&Sz2&AD2&R2&Q2&Graph&Zone&Low&Ns&Away);unfold YdvR;split;[exact A2|];split;[exact D2|];split;[exact Z2|];split;[exact Sz2|];split;[exact AD2|];split;[eapply(YiL last);[reflexivity|exact R2]|];split;[eapply(YiL last);[reflexivity|exact Q2]|];exact(conj Graph(conj Zone(conj Low(conj Ns Away))))]end.
Qed.
End Qapo.
Module Qapp.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qaf Qab.
Import Parameters.
Import QanL QanM QalI QanJ Qane Qau QY QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qani Qanj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qap1 Qaoy QaP Qalv Qa8 QEu QalS QamY Qb7 QapQ QapP QapT QaoZ Qapn Qapo Qamc Qamb Qam1 QapL Qalz QapX.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem Ydvy {F}(start en caller last:state 64 F)cache roots upper hi bound protect p args pc ls rt ret: (p=Ydmn \/exists addr buf len,p=Qam1.account_insert_site addr buf len) ->YN p(strlit "mpt_set")args ->mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start replay en ->lreach replay en p caller ->w2n cache<=w2n roots -> (forall q st,lreach replay en q st ->Ydmt q=true ->clock caller<=clock st ->exists h out,Ya st(strlit "state_mpt")h/\YgK out<=hi/\YgK out<=w2n cache/\YU2 st cache roots upper h out(n2w 1)) ->QJ.entry_call caller(strlit "mpt_set")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->YHd cache roots protect bound caller ->YqV en upper hi caller ->YHd cache roots protect bound last/\YqV en upper hi last.
Proof.
intros Choices Here M B Sites Outer At Order Mut Enter Run Tables(Alloc&Old).
pose proof(reached_trans _ _ _ _ _ _ Outer(Yaa _ _ _ _ At))as Site.
pose proof(YJ _ _(proj1 M)_ _ Site)as C.
assert(Use:forall h hp out root live kinds vp vn row peer,List.nth_error args 0=Some(Var Local(strlit "state_mpt")) ->List.nth_error args 2=Some(Const(n2w 20)) -> (exists e,List.nth_error args 3=Some e/\eval caller e=Some(ValWord vp)) ->(exists e,List.nth_error args 4=Some e/\eval caller e=Some(ValWord vn)) ->Ya caller(strlit "state_mpt")h ->((vp=n2w 0/\vn=n2w 0) \/(vp<>n2w 0/\vn<>n2w 0/\YA1 hp h kinds live vp vn)) ->YgK out<=hi ->YgK out<=w2n cache ->YdvR caller cache roots upper h out(n2w 1)hp row peer root live kinds ->reached QG.entry_call start(Call(Some(None,None))(strlit "mpt_set")args)caller ->YHd cache roots protect bound last/\YqV en upper hi last).
{ intros h hp out root live kinds vp vn row peer A0 A2 A3 A4 H Cases Low Floor Contents Actual.
destruct(Ydvw start caller last args pc ls rt ret(Some(None,None))h hp out root(n2w 1)live kinds vp vn cache roots upper row peer bound protect M B Sites Actual A0 A2 A3 A4 H Cases Floor ltac:(lia)Contents Tables Enter Run)as(Table&Words).
split;[exact Table|split;[exact(YdvM caller last args pc ls rt ret _ C Alloc Enter Run)|intros w L U;rewrite(Words w ltac:(lia)U);exact(Old w L U)]]. }
destruct Choices as[->|(addr&buf&len& ->)];destruct Here as(_& <-).
- destruct(Mut _ caller At eq_refl(N.le_refl _))as(h&out&H&Low&Floor&hp&row&peer&root&live&kinds&Contents).
exact(Use h hp out root live kinds(n2w 0)(n2w 0)row peer eq_refl eq_refl(ex_intro _(Const(n2w 0))(conj eq_refl eq_refl)) (ex_intro _(Const(n2w 0))(conj eq_refl eq_refl))H(or_introl(conj eq_refl eq_refl))Low Floor Contents Site).
- destruct(Ydvx start en caller addr buf len M B Outer At)as(s&tail&hp&Parent&Mark&Time&Heap&Encode).
assert(Op:Ydmt(DecCall buf One(strlit "alloc")[Const(n2w 128)]tail)=true)by(unfold Ydmt;rewrite Mark;reflexivity).
destruct(Mut _ s Parent Op ltac:(lia))as(h&out&H&Low&Floor&Graph).
destruct(Encode cache roots upper h out(n2w 1)H Floor Order Graph)as(bytes&row&peer&root&live&kinds&Width&Ptr&Len&Handle&Contents&Value).
destruct(Ydmf _ _ _ _ _ bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Value)as(Pnz&Lnz&Ext).
exact(Use h(Yab hp(n2w 128))out root live kinds hp(n2w bytes)row peer eq_refl eq_refl(ex_intro _(Var Local buf)(conj eq_refl Ptr))(ex_intro _(Var Local len)(conj eq_refl Len))Handle(or_intror(conj Pnz(conj Lnz Value)))Low Floor Contents Site).
Qed.
End Qapp.
Module Qapq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QamZ Qamk Qamh QJ SiteTracker QQ QG QN QT QbB Qab QalN Qcf QeL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation scalar:=ProofBatch0064.Qamh.scalar_site.
Import Qaml.
Theorem Ydvz {F}(en s t:state 64 F)(P:state 64 F->Prop):mapped en ->lreach replay en Yup s ->(forall a b,Yj b=Yj a ->P a ->P b) ->YS6 Yup s P scalar ->YS6 Yup s P Ydn9 ->P s ->evaluate(Yup,s)=(None,t) ->P t.
Proof.
intros M Visit Same Insert Delete Initial Run.
refine(Ydmh Yup s P ProofBatch0064.Qaml.YdnC Ydgq Same _ _ _(proj1 ProofBatch0064.Qaml.pass_checked)s t(lr0 _ _)Initial Run).
- intros p Leaf st u At Own Step;destruct(ProofBatch0064.Qaml.YdnB p)eqn:Mark.
2:{ destruct p;cbn[ProofBatch0064.Qaml.YdnC]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate.
- rewrite evaluate_eqn in Step;injection Step as<-;exact Own.
- destruct v;try discriminate;destruct(YcZ _ _ _ _ Step)as(x&_& ->);apply(Same st _);[reflexivity|exact Own]. }
assert(Hit:List.In p(List.filter ProofBatch0064.Qaml.YdnB(subs Yup)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite(proj2(proj2(proj2 ProofBatch0064.Qaml.pass_checked)))in Hit;destruct Hit as[<-|[<-|[]]];[exact(Insert _ _ At Own Step)|exact(Delete _ _ At Own Step)].
- intros key sh f args tail st u Reader At Edge Own;inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _|- _=>destruct Enter as(vs&_&Lookup&_)end.
pose proof(Ydb _ _ _ _(Ydb _ _ _ _(proj1 M)Visit)At)as C.
rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _=>pose proof(ProofBatch0063.QalN.Ydgt f Reader vs p ls _ Lookup(set_locals ls(dec_clock st))z _ C R)as Eq end.
apply(Same st _);[exact Eq|exact Own].
Qed.
End Qapq.
Module Qapr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaml Qamh Qamm QJ SiteTracker Qam0 Qcf QeL QT.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Import Qamn.
Definition Ydw0:=ProofBatch0064.Qamn.YdnN.
Local Definition Ydw1(p:prog 64):=match p with Seq loop _=>ProofBatch0064.Qaml.YdnA loop|_=>false end.
Local Definition Ydw2(p:prog 64):=match p with|DecCall k _ f[Const n]_=>bool_decide(k=strlit "root") &&bool_decide(f=strlit "alloc") &&bool_decide(n=n2w 32) |_=>false end.
Local Example previous_pass:inside_mark Ydw1 Ydw2 replay=true/\List.filter Ydw1(subs replay)=[Seq Yup Ydw0] /\ List.filter Ydw2(subs Yup)=[] /\Ydw2 Ydw0=true/\ match Ydw0 with DecCall _ _ _ _ tl=>List.filter Ydw2(subs tl)=[]|_=>False end.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ydw3 {F}(en before:state 64 F):lreach replay en Ydw0 before ->exists s,lreach replay en Yup s/\evaluate(Yup,s)=(None,before).
Proof.
intros Site;destruct previous_pass as(Check&Pairs&NoLoop&Mark&NoTail).
destruct(Y3T Ydw1 Ydw2 replay en before Ydw0 Check Site Mark)as(q&s&Pick&At&Path).
assert(In:List.In q(List.filter Ydw1(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Pick]).
rewrite Pairs in In;destruct In as[<-|[]].
destruct(lreach_seq _ _ _ _ _ Path)as[(Bad&_)|[Inside|(z&Run&Tail)]];[discriminate Bad| |].
{ assert(In:List.In Ydw0(List.filter Ydw2(subs Yup)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Inside)|exact Mark]).
now rewrite NoLoop in In. }
exists s;split;[exact(lrs _ _ _ _ _ _ At(l_seql _ _ _))|].
destruct(lreach_first _ _ _ _ Tail)as[(_& ->)|(p&t&Edge&Route)];[exact Run|].
inversion Edge;subst.
match type of Route with lreach ?tl _ _ _=>assert(In:List.In Ydw0(List.filter Ydw2(subs tl)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|exact Mark])end.
rewrite NoTail in In;contradiction.
Qed.
End Qapr.
Module Qaps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaml Qamh Qamm QJ SiteTracker Qam0 Qcf QeL QT.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Import Qamn Qapr.
Local Abbreviation Ydw2:=Qapr.Ydw2.
Local Lemma open_binding {F} root(en s caller:state 64 F)target key sh f args tail:Ydw2 target=true ->lreach root en(DecCall key sh f args tail)s ->lreach(DecCall key sh f args tail)s target caller ->Ydw2(DecCall key sh f args tail)=false ->exists body ls rt v z,QJ.entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ let u:=set_var key v(set_locals(locals s)z)in lreach root en tail u/\lreach tail u target caller.
Proof.
intros M At Path Bad;destruct(lreach_first _ _ _ _ Path)as[(E&_)|(q&u&Edge&Tail)];[congruence|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Bound;inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.
Theorem Ydw4 {F}(en before:state 64 F):lreach replay en Qapr.Ydw0 before ->exists st pc ls rt v z,lreach replay en Y6P st/\QJ.entry_call st(strlit "mpt_from_witness")YdnJ pc ls rt/\ evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),z) /\ let u:=set_var(strlit "mpt")v(set_locals(locals st)z)in exists a als art val t,lreach replay en YdnQ u/\QJ.entry_call u(strlit "alloc")[Const(n2w 96)]a als art/\ evaluate(a,set_locals als(dec_clock u))=(Some(panSem.Return val),t) /\ let first:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")val(set_locals(locals u)t))in lreach replay en Yup first/\evaluate(Yup,first)=(None,before).
Proof.
intros Site.
assert(C:inside_mark ProofBatch0064.Qamn.YdnL Ydw2 replay=true)by(vm_compute;reflexivity).
destruct(Y3T ProofBatch0064.Qamn.YdnL Ydw2 replay en before Ydw0 C Site(proj1(proj2(proj2(proj2 Qapr.previous_pass)))))as(q&st&Is&Make&Path).
assert(In:List.In q(List.filter ProofBatch0064.Qamn.YdnL(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Make)|exact Is]).
rewrite(proj1(proj2 ProofBatch0064.Qamn.actual_storage_region))in In;destruct In as[<-|[]].
destruct(open_binding _ _ _ _ Ydw0 _ _ _ _ _ eq_refl Make Path eq_refl)as(pc&ls&rt&v&z&Enter&Run&BufAt&Tail).
exists st,pc,ls,rt,v,z;split;[exact Make|split;[exact Enter|split;[exact Run|]]].
destruct(open_binding _ _ _ _ Ydw0 _ _ _ _ _ eq_refl BufAt Tail eq_refl)as(a&als&art&val&t&Alloc&Returns&Pass&Next).
exists a,als,art,val,t;split;[exact BufAt|split;[exact Alloc|split;[exact Returns|]]].
destruct(lreach_first _ _ _ _ Next)as[(D&_)|(q&s&Edge&Rest)];[discriminate D|].
pose proof(lrs _ _ _ _ _ _ Pass Edge)as Pair;inversion Edge;subst.
match goal with Eq:eval _(Const _) =Some _|- _=>cbn[eval]in Eq;injection Eq as<- end.
destruct(lreach_seq _ _ _ _ _ Rest)as[(D&_)|[Inside|(last&Done&Last)]];[discriminate D| |].
{ assert(In:List.In Ydw0(List.filter Ydw2(subs Yup)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Inside)|reflexivity]).
rewrite(proj1(proj2(proj2 Qapr.previous_pass)))in In;contradiction. }
split;[exact(lrs _ _ _ _ _ _ Pair(l_seql _ _ _))|].
destruct(lreach_first _ _ _ _ Last)as[(_& ->)|(p&u&E&Route)];[exact Done|].
inversion E;subst.
match type of Route with lreach ?tl _ _ _=>assert(In:List.In Ydw0(List.filter Ydw2(subs tl)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|reflexivity])end.
rewrite(proj2(proj2(proj2(proj2 Qapr.previous_pass))))in In;contradiction.
Qed.
End Qaps.
Module Qapt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamk Qamh Qamm Qalv QEu QJ SiteTracker QQ QG QY QT Qey QU.
Import QanG Qami Qb7 Qi7 Qaml.
Open Scope N_scope.
Import Qapq Qac Qab.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem Ydw5 {F}(start en s t:state 64 F)h out buf low:mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start replay en ->lreach replay en Yup s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->YgK out<=low ->low<=w2n h ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->Ydn6 s h out(n2w 1)buf low ->evaluate(Yup,s)=(None,t) ->Ydn6 t h out(n2w 1)buf low.
Proof.
intros M B Sites Outer Visit H Buf Bound Base Cap Room Own Run.
apply(Ydvz en s t(fun st=>Ydn6 st h out(n2w 1)buf low)(path_mapped _ _ _ _ M Outer)Visit);[| | |exact Own|exact Run].
- intros a b E;change(Ydn6(Yj a)h out(n2w 1)buf low ->Ydn6(Yj b)h out(n2w 1)buf low);now rewrite E.
- intros st z At Graph Ev.
apply(Ydn7 start en st z h out(n2w 1)buf low Bound Base M B Outer(ProofBatch0064.Qaml.lreach_compose _ _ _ _ _ _ Visit At));[| |exact Cap|exact Room|exact Graph|exact Ev].
+unfold Ya;rewrite(Yjq _ _ _ _ _(proj1(proj2 ProofBatch0064.Qaml.pass_checked))At);exact H.
+unfold Ya;rewrite(Yjq _ _ _ _ _(proj1(proj2(proj2 ProofBatch0064.Qaml.pass_checked)))At);exact Buf.
- intros caller z At(hp&root&live&kinds&Fit&Graph&Nodes&Paths&Away)Ev.
destruct(call_none _ _ _ _ Ev)as(body&ls&rt&ret&last&Enter&Exec& ->).
assert(Reached:reached QG.entry_call start Ydn9 caller).
{ eapply reached_trans;[exact Outer|]. eapply reached_trans;apply Yaa;[exact Visit|exact At]. }
assert(Handle:Ya caller(strlit "mpt")h).
{ unfold Ya;rewrite(Yjq _ _ _ _ _(proj1(proj2 ProofBatch0064.Qaml.pass_checked))At);exact H. }
destruct(Ydpt start caller last(Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)low Bound ltac:(lia)M B Sites Reached Enter Exec Handle Graph ltac:(lia)Fit Paths)as(next&r&more&ks&End&Safe&Grow).
pose proof(Ydn3 caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96 low Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|split;[exact End|split;[|exact(conj Safe Clear)]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
Qed.
End Qapt.
Module Qapu.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QalT QaP Qzz.
Open Scope N_scope.
Import alignment.
Import lemmas.
Import panLang.
Import panProps.
Import Qaly QalV QJ QqD Qut Qrl Qad.
Import Ast.
Import QT QN QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qalv.
Theorem Ydw6 {F}(s t last:state 64 F)h hp out root sec live kinds a als art val xs body ls rt ret n region:code s=Yi ->w2n hp<=w2n Yy ->aligned 3 hp ->1<=n<=33 ->Ya s(strlit "w")(n2w n) ->Ynf s h hp out root sec live kinds ->Yhq s(w2n hp)region live kinds ->QJ.entry_call s(strlit "alloc")[Const(n2w 40)]a als art ->evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->let bound:=set_var(strlit "enc")val(set_locals(locals s)t)in List.nth_error xs 0=Some(Var Local(strlit "enc")) ->List.nth_error xs 2=Some(Var Local(strlit "w")) ->QJ.entry_call bound(strlit "memcpy")xs body ls rt ->evaluate(body,set_locals ls(dec_clock bound))=(Some(panSem.Return ret),last) ->forall w,w2n w+8<=w2n hp ->memory last w=memory s w.
Proof.
intros C Lim Al Width W Graph Zone Alloc Run bound Arg0 Arg2 Copy Copied.
destruct(Ydv s _ _ a als art _ _ _ 0%nat _ _ C Alloc ProofBatch0064.Qaly.alloc_decl eq_refl eq_refl)as(size& -> &Eq&Narg).
change(Some(ValWord(n2w 40))=Some(ValWord size))in Eq;injection Eq as<-.
set(en:=set_locals als(dec_clock s))in*.
destruct(YdiP en t h hp out root sec live kinds _ val C Lim Narg Graph Run)as(Return&Fit&New&_).
assert(Cb:code bound=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)C).
destruct(Ydv bound _ xs body ls rt _ _ _ 0%nat _ _ Cb Copy YdMq eq_refl Arg0)as(dst&B&Dest&Darg).
destruct(Ydv bound _ xs body ls rt _ _ _ 2%nat _ _ Cb Copy YdMq eq_refl Arg2)as(len&_&Input&Larg).
assert(L:Ya bound(strlit "w")(n2w n))by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact W).
change(FLOOKUP(locals bound)(strlit "w")=Some(ValWord len))in Input;rewrite L in Input;injection Input as<-.
change(FLOOKUP(locals s|+ (strlit "enc",val))(strlit "enc")=Some(ValWord dst))in Dest;rewrite FLOOKUP_UPDATE in Dest;cbn in Dest;rewrite Return in Dest;injection Dest as<-.
subst body;set(z:=set_locals ls(dec_clock bound))in*.
assert(Small:n+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Range:w2n hp+n<=dimword 64)by(change(w2n Yy)with 2952790016 in Lim;change(dimword 64)with 18446744073709551616;lia).
pose proof(YX7 z last hp n ret Darg Larg Small Range Copied)as Words.
destruct(YdX en t _ val C Narg Run)as(base&_&_&_&_&Mem&_).
intros w Old;rewrite(Words w)by(left;exact Old). exact(f_equal(fun m=>m w)Mem).
Qed.
End Qapu.
Module Qapv.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QalT QaP Qzz Qaa.
Open Scope N_scope.
Import Ast.
Import QN QT QU.
Import lemmas.
Import extra.
Import panLang.
Import panProps.
Import QalX QqD Qey SiteTracker Qaq QJ QalV.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition local_v k:=Var Local(strlit k):exp 64.
Local Definition buf8:=Op asm.Add[local_v "vbuf";Const(n2w 8)]:exp 64.
Local Definition buf40:=Op asm.Add[local_v "vbuf";Const(n2w 8);Const(n2w 32)]:exp 64.
Local Example actual_encoder_args:allcalls(strlit "u256_to_be_min")replay=[[local_v "v";buf8]] /\ allcalls(strlit "rlp_encode_bytes")replay=[[buf40;buf8;local_v "n"]].
Proof. vm_compute;split;reflexivity. Qed.
Import Qalv QQj QsG.
Theorem Ydw7 {F}(en s t last:state 64 F)q xs a als art val tail ys b bls brt ret h hp out root sec live kinds(buf:word 64)region:code en=Yi ->lreach replay en q s ->YN q(strlit "u256_to_be_min")xs ->Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->Ynf s h hp out root sec live kinds ->Yhq s(w2n hp)region live kinds ->Y2t s h hp root sec live kinds(Y4B(w2n buf)96) ->QJ.entry_call s(strlit "u256_to_be_min")xs a als art ->evaluate(a,set_locals als(dec_clock s))=(Some(panSem.Return val),t) ->let bound:=set_var(strlit "n")val(set_locals(locals s)t)in lreach replay en tail bound ->YN tail(strlit "rlp_encode_bytes")ys ->QJ.entry_call bound(strlit "rlp_encode_bytes")ys b bls brt ->evaluate(b,set_locals bls(dec_clock bound))=(Some(panSem.Return ret),last) ->forall w,w2n w+8<=w2n buf ->memory last w=memory s w.
Proof.
intros C At Here Buf Cap Graph Zone Away Enter Run bound Next Called Rlp Enc.
pose proof(Ydb _ _ _ _ C At)as Code;pose proof(Ydb _ _ _ _ C Next)as Cb.
pose proof(Yf2 _ _ _ _ _ _ At Here)as X;rewrite(proj1 actual_encoder_args)in X;destruct X as[<-|[]].
pose proof(Yf2 _ _ _ _ _ _ Next Called)as Y;rewrite(proj2 actual_encoder_args)in Y;destruct Y as[<-|[]].
assert(Decl:FLOOKUP Yi(strlit "u256_to_be_min")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be_min,One)))by(vm_compute;reflexivity).
destruct(Ydv s _ _ a als art _ _ _ 1%nat _ _ Code Enter Decl eq_refl eq_refl)as(dst& -> &E&D).
cbn[buf8 local_v eval OPT_MMAP]in E;rewrite Buf in E.
change(Some(ValWord(buf+(n2w 8+n2w 0))%w)=Some(ValWord dst))in E;rewrite(proj1 WORD_ADD_0)in E;injection E as<-.
pose proof(Yo buf 8 ltac:(lia))as Off8.
destruct(YbEf(set_locals als(dec_clock s))t _ val Code D ltac:(lia)Run)as(len&V&Size&G&ScalarWords).
assert(BufB:Ya bound(strlit "vbuf")buf)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Buf).
assert(Nb:Ya bound(strlit "n")len)by(unfold bound,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(RD:FLOOKUP Yi(strlit "rlp_encode_bytes")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_rlp_encode_bytes,One)))by(vm_compute;reflexivity).
destruct(Ydv bound _ _ b bls brt _ _ _ 0%nat _ _ Cb Rlp RD eq_refl eq_refl)as(dst&B&Dest&Darg).
destruct(Ydv bound _ _ b bls brt _ _ _ 2%nat _ _ Cb Rlp RD eq_refl eq_refl)as(n&_&Input&Narg).
change(FLOOKUP(locals bound)(strlit "n")=Some(ValWord n))in Input;rewrite Nb in Input;injection Input as<-.
cbn[buf40 local_v eval OPT_MMAP]in Dest;rewrite BufB in Dest.
change(Some(ValWord(buf+(n2w 8+(n2w 32+n2w 0)))%w)=Some(ValWord dst))in Dest.
rewrite(proj1 WORD_ADD_0),word_add_n2w in Dest;injection Dest as<-.
subst b;pose proof(Yo buf 40 ltac:(lia))as Off40.
destruct(YbEo(set_locals bls(dec_clock bound))last _ len ret Cb Darg Narg ltac:(lia)ltac:(lia)Enc)as(k&Width&Ret&Gb&Bytes).
intros w Old;rewrite(Bytes w)by(left;lia). apply ScalarWords;left;lia.
Qed.
End Qapv.
Module Qapw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qamg QalX Qam0 Qalz Qcf SiteTracker QeL QJ Qi7 QU QQ QG QN QT Qaf QY QalT QalV Qae Qw3 QkC QfT Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Definition loc x:=Var Local(strlit x):exp 64.
Local Definition dst8:=Op asm.Add[loc "vbuf";Const(n2w 8)].
Local Definition dst40:=Op asm.Add[loc "vbuf";Const(n2w 8);Const(n2w 32)].
Local Definition scalar_args:=[loc "v";dst8].
Local Definition string_args:=[dst40;dst8;loc "n"].
Local Definition copy_args:=[loc "enc";Op asm.Add[loc "vbuf";Const(n2w 40)];loc "w"].
Definition storage_insert_site:prog 64:=Call(Some(None,None))(strlit "mpt_set") [loc "mpt";RField 1(loc "e");Const(n2w 32);loc "enc";loc "w"].
Local Definition copy_site:=Call(Some(None,None))(strlit "memcpy")copy_args.
Local Definition alloc_site:=DecCall(strlit "enc")One(strlit "alloc")[Const(n2w 40)](Seq copy_site storage_insert_site).
Local Definition string_site:=DecCall(strlit "w")One(strlit "rlp_encode_bytes")string_args alloc_site.
Local Definition scalar_site:=DecCall(strlit "n")One(strlit "u256_to_be_min")scalar_args string_site.
Local Definition scalar_mark(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "u256_to_be_min")|_=>false end.
Local Definition insert_mark(p:prog 64):=match p with|Call _ f[Var Local key;_;_;Var Local buf;_]=>bool_decide(f=strlit "mpt_set") &&bool_decide(key=strlit "mpt") &&bool_decide(buf=strlit "enc") |_=>false end.
Local Example insert_in_scalar:inside_mark scalar_mark insert_mark replay=true/\ List.filter scalar_mark(subs replay)=[scalar_site].
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma matched_binding {F} root(en s caller:state 64 F)key sh f args tail:lreach root en(DecCall key sh f args tail)s ->lreach(DecCall key sh f args tail)s storage_insert_site caller ->exists a ls rt val t,QJ.entry_call s f args a ls rt/\ evaluate(a,set_locals ls(dec_clock s))=(Some(panSem.Return val),t) /\ let bound:=set_var key val(set_locals(locals s)t)in lreach root en tail bound/\lreach tail bound storage_insert_site caller.
Proof.
intros At Route;destruct(lreach_first _ _ _ _ Route)as[(Bad&_)|(q&u&Edge&Next)];[discriminate Bad|].
pose proof(lrs _ _ _ _ _ _ At Edge)as Bound;inversion Edge;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.
Local Example alloc40_checked:forallb(YaF(fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end)writer_family)(functions guestAst)=true/\ forallb(YaF(fun p=>match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end)YjX)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qalv Qapu Qapv Qamh.
Theorem Ydw8 {F}(start en s caller:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en scalar_site s ->lreach scalar_site s storage_insert_site caller ->forall h hp out root sec live kinds(buf:word 64)region,Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->Ynf s h hp out root sec live kinds ->Yhq s(w2n hp)region live kinds ->Y2t s h hp root sec live kinds(Y4B(w2n buf)96) ->forall w,w2n w+8<=w2n buf ->w2n w+8<=w2n hp ->memory caller w=memory s w.
Proof.
intros Map Base Visit At Route;intros h hp out root sec live kinds buf region Mpt Buf Cap Graph Zone Away.
destruct(matched_binding _ _ _ _ _ _ _ _ _ At Route)as(a&als&art&val&t&Scalar&Run&Bound&Next).
destruct(matched_binding _ _ _ _ _ _ _ _ _ Bound Next)as(b&bls&brt&rv&z&Rlp&Enc&BufAt&Tail).
destruct(matched_binding _ _ _ _ _ _ _ _ _ BufAt Tail)as(c&cls&crt&ptr&u&Alloc&Returns&Pair&ToSet).
destruct(lreach_seq _ _ _ _ _ ToSet)as[(Bad&_)|[Wrong|(v&Copied&Final)]];[discriminate Bad| |].
{ pose proof(lreach_plain _ _ _ _ _ _ Wrong)as Bad;discriminate Bad. }
destruct(call_none _ _ _ _ Copied)as(cb&cs&ct&cv&last&Copy&CopyRun& ->).
destruct(YFz _ _ _ _ _ _ Final)as(_& ->).
pose proof(YJ _ _(proj1 Map)_ _ Visit)as Code.
pose proof(Ydw7 en s t z scalar_site scalar_args a als art val string_site string_args b bls brt rv h hp out root sec live kinds buf region Code At(conj eq_refl eq_refl)Buf Cap Graph Zone Away Scalar Run Bound(conj eq_refl eq_refl)Rlp Enc)as Older.
destruct(Ydn0 en s t z scalar_site scalar_args a als art val string_site string_args b bls brt rv h hp out root sec live kinds buf region Code At(conj eq_refl eq_refl)Buf Cap Graph Zone Away Scalar Run Bound(conj eq_refl eq_refl)Rlp Enc)as(n&Size&R&New&More&Safe).
set(st:=set_var(strlit "w")rv(set_locals(locals(set_var(strlit "n")val(set_locals(locals s)t)))z))in*.
pose proof(reached_trans _ _ _ _ _ _ Visit(Yaa _ _ _ _ BufAt))as Actual.
destruct alloc40_checked as(W&I).
destruct(YCH _ W I eq_refl eq_refl eq_refl start st alloc_site Map Base eq_refl Actual)as(real&Ptr&_&Limit&Align).
pose proof(proj1 New)as Heap;change(Yn st hp)in Heap;unfold Yn in Heap;rewrite Heap in Ptr;injection Ptr as<-.
assert(Len:Ya st(strlit "w")(n2w n))by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,R;reflexivity).
pose proof(Ydw6 st u last h hp out root sec live kinds c cls crt ptr copy_args cb cs ct cv n region(YJ _ _(proj1 Map)_ _ Actual)Limit Align Size Len New More Alloc Returns eq_refl eq_refl Copy CopyRun)as CopyFrame.
intros w Bbuf Bhp;change(memory last w=memory s w);rewrite(CopyFrame w Bhp);exact(Older w Bbuf).
Qed.
End Qapw.
Module Qapx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QalT Qalv QqD QalS QJ Qaf QG QQ Qt2 QaX QU QN QT QEu.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Example setter_decl:FLOOKUP Yi(strlit "mpt_set")=Some( [(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(setter_body,One)).
Proof. vm_compute;reflexivity. Qed.
Import alignment.
Import QapI QWl Qae.
Theorem Ydw9 {F}(start caller last:state 64 F)kind m address bytes buf len body ls rt ret h hp out root sec live kinds vp vn end_:let args:=[Var Local m;address;panLang.Const bytes;Var Local buf;Var Local len]in(bytes=n2w 20 \/bytes=n2w 32) ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Call kind(strlit "mpt_set")args)caller ->QJ.entry_call caller(strlit "mpt_set")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->Ya caller m h ->Ya caller buf vp ->Ya caller len vn ->vp<>n2w 0 ->vn<>n2w 0 ->YA1 hp h kinds live vp vn ->Ynf caller h hp out root sec live kinds ->w2n h<end_ ->end_<=w2n hp ->Yhq caller(w2n hp)(OutsideInterval(YgK out) (w2n h)end_)live kinds ->exists next,Yn last next/\aligned 3 next/\w2n hp+40<=w2n next/\ forall w,YgK out<=w2n w ->w2n w+8<=w2n hp ->w<>h ->~YwV live kinds w ->memory last w=memory caller w.
Proof.
intros args Width M B At Enter Run H P L Pnz Lnz Value Graph Gap Fit Paths.
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(Ydv caller _ args body ls rt _ _ _ 0%nat _ _ C Enter setter_decl eq_refl eq_refl)as(handle& -> &Handle&Hm).
destruct(Ydv caller _ args _ ls rt _ _ _ 3%nat _ _ C Enter setter_decl eq_refl eq_refl)as(ptr&_&Pointer&Vp).
destruct(Ydv caller _ args _ ls rt _ _ _ 4%nat _ _ C Enter setter_decl eq_refl eq_refl)as(size&_&Size&Vn).
change(FLOOKUP(locals caller)m=Some(ValWord handle))in Handle;rewrite H in Handle;injection Handle as<-.
change(FLOOKUP(locals caller)buf=Some(ValWord ptr))in Pointer;rewrite P in Pointer;injection Pointer as<-.
change(FLOOKUP(locals caller)len=Some(ValWord size))in Size;rewrite L in Size;injection Size as<-.
destruct(Ydv caller _ args _ ls rt _ _ _ 2%nat _ _ C Enter setter_decl eq_refl eq_refl)as(k&_&Key&Klen).
injection Key as<-.
refine(YdvI start(set_locals ls(dec_clock caller))last h hp out root sec live kinds vp vn end_ ret bytes Width M B _ Hm Vp Vn Pnz Lnz Value Graph Gap Fit Paths Klen Run).
exact(reached_child _ _ _ _ _ _ At(called_run kind _ args caller _ ls rt Enter)).
Qed.
End Qapx.
Module Qapy.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamh QalT Qalv QEu QalV QalX Qad QU QJ SiteTracker QQ QG QY QT.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QamY Qapw Qapx.
Theorem YdwA {F}(start en s caller last:state 64 F)body ls rt ret:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en ProofBatch0064.Qamh.scalar_site s ->lreach ProofBatch0064.Qamh.scalar_site s storage_insert_site caller ->lreach replay en storage_insert_site caller ->QJ.entry_call caller(strlit "mpt_set") [Var Local(strlit "mpt");RField 1(Var Local(strlit "e"));Const(n2w 32);Var Local(strlit "enc");Var Local(strlit "w")]body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) ->forall h hp out root sec live kinds(buf:word 64)low,let end_:=w2n buf+96 in let region:=OutsideInterval low(w2n h)end_ in YgK out<=low ->low<=w2n hp ->(forall n,live n ->low<=w2n n) ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->end_<dimword 64 ->w2n h+16<=w2n buf ->end_<=w2n hp ->Ynf s h hp out root sec live kinds ->Yhq s(w2n hp)region live kinds ->Y2t s h hp root sec live kinds(Y4B(w2n buf)96) ->forall w,YgK out<=w2n w ->w2n w+8<=low ->low<=w2n h ->memory last w=memory s w.
Proof.
intros M B Outer Scalar Route At Enter Run h hp out root sec live kinds buf low end_ region Bound Below Nodes H Buf Cap Room Fit Graph Paths Away.
destruct(Ydn1 start en s caller M B Outer Scalar Route h hp out root sec live kinds buf region H Buf Cap Graph Paths Away)as(bytes&Width&Ptr&Len&Handle&New&Zone&Payload).
set(top:=Yab hp(n2w 40))in*.
destruct(Ydmf top h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Payload)as(Pnz&Lnz&Ext).
pose proof(reached_trans _ _ _ _ _ _ Outer(Yaa _ _ _ _ At))as Site.
assert(Weaker:Yhq caller(w2n top)(OutsideInterval(YgK out)(w2n h)end_)live kinds).
{ split;[exact(proj1 Zone)|];intros n In K k l Key PathLen a Cell;destruct(proj2 Zone n In K k l Key PathLen a Cell)as(Floor&Outside);split;[lia|exact Outside]. }
destruct(Ydw9 start caller last(Some(None,None))(strlit "mpt") (RField 1(Var Local(strlit "e")))(n2w 32)(strlit "enc")(strlit "w")body ls rt ret h top out root sec live kinds hp(n2w bytes)end_(or_intror eq_refl)M B Site Enter Run Handle Ptr Len Pnz Lnz Payload New ltac:(unfold end_;lia)ltac:(lia)Weaker)as(next&Heap&Al&Grow&Words).
intros w Base Old Hlow;rewrite(Words w Base ltac:(lia)).
- apply(Ydw8 start en s caller M B Outer Scalar Route h hp out root sec live kinds buf region H Buf Cap Graph Paths Away);lia.
- intros ->;lia.
- intros(n&In&Offset);specialize(Nodes n In);lia.
Qed.
End Qapy.
Module Qapz.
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
Import Qamj Qamh QJ SiteTracker QQ QG QN QT Qalv QEu QU QaZ Qi7 Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation scalar:=ProofBatch0064.Qamh.scalar_site.
Import QamZ Qapy Qamk.
Theorem YdwB {F}(start en s t:state 64 F)h out sec buf low:YgK out<=low ->low<=w2n h ->mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en scalar s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->Ydn6 s h out sec buf low ->evaluate(scalar,s)=(None,t) ->forall w,YgK out<=w2n w ->w2n w+8<=low ->memory t w=memory s w.
Proof.
intros Bound Start M B Outer At H Buf Cap Room(hp&root&live&kinds&Fit&Graph&Nodes&Paths&Away)Run.
destruct(Ydmg _ _ _ _ _ _ _ Run)as(u&a&E1&R1& ->).
destruct(Ydmg _ _ _ _ _ _ _ R1)as(v&b&E2&R2& ->).
destruct(Ydmg _ _ _ _ _ _ _ R2)as(w&c&E3&R3& ->).
destruct(Ya2 _ _ _ _ R3)as(caller&Copy&Setter).
destruct(call_none _ _ _ _ Setter)as(body&ls&rt&ret&last&Enter&Exec& ->).
pose proof(l_seqr _ storage_insert_site _ _ Copy)as E4.
assert(Route:lreach scalar s storage_insert_site caller)by(eapply lrs;[eapply lrs;[eapply lrs;[eapply lrs;[apply lr0|exact E1]|exact E2]|exact E3]|exact E4]).
assert(Site:lreach replay en storage_insert_site caller)by(eapply lrs;[eapply lrs;[eapply lrs;[eapply lrs;[exact At|exact E1]|exact E2]|exact E3]|exact E4]).
intros addr Lo Hi;exact(YdwA start en s caller last body ls rt ret M B Outer At Route Site Enter Exec h hp out root sec live kinds buf low Bound ltac:(lia)Nodes H Buf Cap Room Fit Graph Paths Away addr Lo Hi Start).
Qed.
End Qapz.
Module Qaq0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamk Qamh Qamm Qalv QEu QJ SiteTracker QQ QG QY QT Qey QU.
Import QanG Qami Qb7 Qi7 Qaml.
Open Scope N_scope.
Import Qapq Qac Qab.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qapz.
Theorem YdwC {F}(start en s t:state 64 F)h out buf low(Ygw:word 64):YgK out<=w2n Ygw ->w2n Ygw+8<=low ->mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start replay en ->lreach replay en Yup s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->YgK out<=low ->low<=w2n h ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->Ydn6 s h out(n2w 1)buf low ->evaluate(Yup,s)=(None,t) ->memory t Ygw=memory s Ygw.
Proof.
intros Lo Hi M B Sites Outer Visit H Buf Bound Base Cap Room Own Run.
assert(Initial:Ydn6 s h out(n2w 1)buf low/\memory s Ygw=memory s Ygw)by auto.
refine(proj2(Ydvz en s t(fun st=>Ydn6 st h out(n2w 1)buf low/\memory st Ygw=memory s Ygw)(path_mapped _ _ _ _ M Outer)Visit _ _ _ Initial Run)).
- intros a b E;change((Ydn6(Yj a)h out(n2w 1)buf low/\memory(Yj a)Ygw=memory s Ygw) -> (Ydn6(Yj b)h out(n2w 1)buf low/\memory(Yj b)Ygw=memory s Ygw));now rewrite E.
- intros st z At(Graph&Same)Ev.
pose proof(ProofBatch0064.Qaml.lreach_compose _ _ _ _ _ _ Visit At)as Site.
assert(Handle:Ya st(strlit "mpt")h)by(unfold Ya;rewrite(Yjq _ _ _ _ _(proj1(proj2 ProofBatch0064.Qaml.pass_checked))At);exact H).
assert(Buffer:Ya st(strlit "vbuf")buf)by(unfold Ya;rewrite(Yjq _ _ _ _ _(proj1(proj2(proj2 ProofBatch0064.Qaml.pass_checked)))At);exact Buf).
split;[exact(Ydn7 start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev)|].
rewrite(YdwB start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev Ygw Lo Hi);exact Same.
- intros caller z At((hp&root&live&kinds&Fit&Graph&Nodes&Paths&Away) &Same)Ev.
destruct(call_none _ _ _ _ Ev)as(body&ls&rt&ret&last&Enter&Exec& ->).
assert(Reached:reached QG.entry_call start Ydn9 caller).
{ eapply reached_trans;[exact Outer|]. eapply reached_trans;apply Yaa;[exact Visit|exact At]. }
assert(Handle:Ya caller(strlit "mpt")h).
{ unfold Ya;rewrite(Yjq _ _ _ _ _(proj1(proj2 ProofBatch0064.Qaml.pass_checked))At);exact H. }
destruct(Ydps start caller last(Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)low Bound ltac:(lia)M B Sites Reached Enter Exec Handle Graph ltac:(lia)Fit Paths)as(next&r&more&ks&End&Safe&Grow&Words).
split;[|change(memory last Ygw=memory s Ygw);rewrite(Words Ygw Lo ltac:(lia));[exact Same|intros ->;lia|intros(n&In&Offset);specialize(Nodes n In);lia]].
pose proof(Ydn3 caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96 low Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|split;[exact End|split;[|exact(conj Safe Clear)]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
Qed.
End Qaq0.
Module Qaq1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QamZ Qamk Qamh QJ SiteTracker QQ QG QN QT QbB Qab QalN Qcf QeL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation scalar:=ProofBatch0064.Qamh.scalar_site.
Import Qaml.
Theorem YdwD {F}(en s t:state 64 F)p(P:state 64 F->Prop):mapped en ->lreach replay en Yup s ->(forall a b,Yj b=Yj a ->P a ->P b) ->YS6 Yup s P scalar ->YS6 Yup s P Ydn9 ->P s ->lreach Yup s p t ->ProofBatch0064.Qaml.YdnB p=true ->P t.
Proof.
intros M Visit Same Insert Delete Initial At Mut.
assert(Atom:forall q,ProofBatch0064.Qaml.YdnC q=true ->YS6 Yup s P q).
{ intros q Leaf st u Reach Own Step;destruct(ProofBatch0064.Qaml.YdnB q)eqn:Mark.
2:{ destruct q;cbn[ProofBatch0064.Qaml.YdnC]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate.
- rewrite evaluate_eqn in Step;injection Step as<-;exact Own.
- destruct v;try discriminate;destruct(YcZ _ _ _ _ Step)as(x&_& ->);apply(Same st _);[reflexivity|exact Own]. }
assert(Hit:List.In q(List.filter ProofBatch0064.Qaml.YdnB(subs Yup)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Reach)|exact Mark]).
rewrite(proj2(proj2(proj2 ProofBatch0064.Qaml.pass_checked)))in Hit;destruct Hit as[<-|[<-|[]]];[exact(Insert _ _ Reach Own Step)|exact(Delete _ _ Reach Own Step)]. }
assert(Bind:forall key sh f args tail(st u:state 64 F),Ydgq f=true ->lreach Yup s(DecCall key sh f args tail)st ->lchild(DecCall key sh f args tail)st tail u ->P st ->P u).
{ intros key sh f args tail st u Reader Reach Edge Own;inversion Edge;subst.
match goal with Enter:QJ.entry_call _ _ _ _ _ _|- _=>destruct Enter as(vs&_&Lookup&_)end.
pose proof(Ydb _ _ _ _(Ydb _ _ _ _(proj1 M)Visit)Reach)as C.
rewrite C in Lookup.
match goal with R:evaluate(?p,set_locals ?ls(dec_clock st))=(Some(panSem.Return _),?z) |- _=>pose proof(ProofBatch0063.QalN.Ydgt f Reader vs p ls _ Lookup(set_locals ls(dec_clock st))z _ C R)as Eq end.
apply(Same st _);[exact Eq|exact Own]. }
destruct(Ydmi Yup s P ProofBatch0064.Qaml.YdnC Ydgq Same Atom Bind p t(proj1 ProofBatch0064.Qaml.pass_checked)Initial At)as[(_&Done)|(q&u&Leaf&Reach&Own&Tail)];[exact Done|].
destruct(lreach_first _ _ _ _ Tail)as[(_& ->)|(next&v&Edge&Route)];[exact Own|].
destruct(ProofBatch0064.Qaml.YdnB q)eqn:Mark.
- assert(Hit:List.In q(List.filter ProofBatch0064.Qaml.YdnB(subs Yup)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Reach)|exact Mark]).
rewrite(proj2(proj2(proj2 ProofBatch0064.Qaml.pass_checked)))in Hit;destruct Hit as[<-|[<-|[]]];inversion Edge;subst.
assert(Seen:List.In p(List.filter ProofBatch0064.Qaml.YdnB(subs ProofBatch0064.Qamh.string_site)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|exact Mut]).
rewrite ProofBatch0064.Qaml.scalar_continuation_clear in Seen;contradiction.
- destruct q;cbn[ProofBatch0064.Qaml.YdnC]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate;inversion Edge.
Qed.
End Qaq1.
Module Qaq2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamk Qamh Qamm Qalv QEu QJ SiteTracker QQ QG QY QT Qey QU.
Import QanG Qami Qb7 Qi7 Qaml.
Open Scope N_scope.
Import Qapq Qac Qab.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qapz Qaq1.
Theorem YdwE {F}(start en s t:state 64 F)h out buf low p:mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->reached QG.entry_call start replay en ->lreach replay en Yup s ->Ya s(strlit "mpt")h ->Ya s(strlit "vbuf")buf ->YgK out<=low ->low<=w2n h ->w2n buf+96<dimword 64 ->w2n h+16<=w2n buf ->Ydn6 s h out(n2w 1)buf low ->lreach Yup s p t ->ProofBatch0064.Qaml.YdnB p=true ->Ydn6 t h out(n2w 1)buf low/\forall Ygw,YgK out<=w2n Ygw ->w2n Ygw+8<=low ->memory t Ygw=memory s Ygw.
Proof.
intros M B Sites Outer Visit H Buf Bound Base Cap Room Own Path Mark.
assert(Initial:Ydn6 s h out(n2w 1)buf low/\forall Ygw,YgK out<=w2n Ygw ->w2n Ygw+8<=low ->memory s Ygw=memory s Ygw)by auto.
refine(YdwD en s t p(fun st=>Ydn6 st h out(n2w 1)buf low/\forall Ygw,YgK out<=w2n Ygw ->w2n Ygw+8<=low ->memory st Ygw=memory s Ygw)(path_mapped _ _ _ _ M Outer)Visit _ _ _ Initial Path Mark).
- intros a b E;change((Ydn6(Yj a)h out(n2w 1)buf low/\forall Ygw,YgK out<=w2n Ygw ->w2n Ygw+8<=low ->memory(Yj a)Ygw=memory s Ygw) -> (Ydn6(Yj b)h out(n2w 1)buf low/\forall Ygw,YgK out<=w2n Ygw ->w2n Ygw+8<=low ->memory(Yj b)Ygw=memory s Ygw));now rewrite E.
- intros st z At(Graph&Same)Ev.
pose proof(ProofBatch0064.Qaml.lreach_compose _ _ _ _ _ _ Visit At)as Site.
assert(Handle:Ya st(strlit "mpt")h)by(unfold Ya;rewrite(Yjq _ _ _ _ _(proj1(proj2 ProofBatch0064.Qaml.pass_checked))At);exact H).
assert(Buffer:Ya st(strlit "vbuf")buf)by(unfold Ya;rewrite(Yjq _ _ _ _ _(proj1(proj2(proj2 ProofBatch0064.Qaml.pass_checked)))At);exact Buf).
split;[exact(Ydn7 start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev)|].
intros Ygw Lo Hi;rewrite(YdwB start en st z h out(n2w 1)buf low Bound Base M B Outer Site Handle Buffer Cap Room Graph Ev Ygw Lo Hi);exact(Same Ygw Lo Hi).
- intros caller z At((hp&root&live&kinds&Fit&Graph&Nodes&Paths&Away) &Same)Ev.
destruct(call_none _ _ _ _ Ev)as(body&ls&rt&ret&last&Enter&Exec& ->).
assert(Reached:reached QG.entry_call start Ydn9 caller).
{ eapply reached_trans;[exact Outer|]. eapply reached_trans;apply Yaa;[exact Visit|exact At]. }
assert(Handle:Ya caller(strlit "mpt")h).
{ unfold Ya;rewrite(Yjq _ _ _ _ _(proj1(proj2 ProofBatch0064.Qaml.pass_checked))At);exact H. }
destruct(Ydps start caller last(Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)low Bound ltac:(lia)M B Sites Reached Enter Exec Handle Graph ltac:(lia)Fit Paths)as(next&r&more&ks&End&Safe&Grow&Words).
split;[|intros Ygw Lo Hi;change(memory last Ygw=memory s Ygw);rewrite(Words Ygw Lo ltac:(lia));[exact(Same Ygw Lo Hi)|intros ->;lia|intros(n&In&Offset);specialize(Nodes n In);lia]].
pose proof(Ydn3 caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96 low Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|split;[exact End|split;[|exact(conj Safe Clear)]]].
intros n In;destruct(proj2(proj2 Grow)n In);[auto|lia].
Qed.
End Qaq2.
Module Qaq3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamk Qamh Qamm Qalv QEu Qai QJ Qaf SiteTracker QQ QG QY QT Qey QU Qad.
Import Qb7 Qi7 Qaml.
Open Scope N_scope.
Import Qapq Qac Qab.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qaps Qapr Qamn Qapt Qaow QamK Qan Qae Qxm QalI Qamt Qaq0 Qamp QaEf Qak Qaq2 QaJ.
Theorem YdwF {F}(start en before:state 64 F)ws entryhp lo hi p:ProofBatch0064.Qaml.YdnB p=true ->YdnK p=true ->mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Yg7 start ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en entryhp ->w2n entryhp<=w2n Yy ->w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yod start en ws lo hi ->lreach replay en p before -> (forall st,lreach replay en Y6P st ->clock before<clock st ->YqV en ws hi st) ->exists st fence h out buf,lreach replay en Y6P st/\clock before<clock st/\Yn st fence/\w2n fence<=w2n h/\ Ya before(strlit "mpt")h/\Ya before(strlit "vbuf")buf/\w2n buf+96<dimword 64/\w2n h+16<=w2n buf/\YgK out<=hi/\Ydn6 before h out(n2w 1)buf(N.max(YgK out)(w2n fence)) /\ (forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr).
Proof.
intros Mark Target M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(YdnS en before p At Target)as(st&pc&ls&rt&val&z&Make&Enter&Run&a&als&art&ptr&t&BufAt&Alloc&Returns&Visit&Done).
assert(Earlier:clock before<clock st).
{ destruct Enter as(vs&_&_&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as Step;pose proof(evaluate_clock _ _ _ _ Returns)as BufTime;pose proof(Yay _ _ _ _(Yaa _ _ _ _ Done))as End.
cbn[clock set_clock set_locals dec_clock set_var]in*;lia. }
pose proof(Prior st Make Earlier)as Interval.
destruct(proj1 Interval)as(fence&Fp&_).
destruct(Yduc start en st z Y6P YdnJ pc ls rt val ws entryhp lo hi 0 fence M B P S Outer Floor Space Heap Lim Fit High Ws Layout Interval Fp(Yaa _ _ _ _ Make)(N.le_0_l _)(conj eq_refl eq_refl)Enter Run)as(h&out&root&live&kinds& -> &Hash&Graph&Paths&Rise&Nodes&Slice).
set(u:=set_var(strlit "mpt")(ValWord h)(set_locals(locals st)z))in*.
destruct(YdnI start en u t _ a als art ptr M B Outer BufAt Alloc Returns)as(hp&Ptr&After).
pose proof(proj1 Graph)as Hg;change(Yn u(Yab h(n2w 16)))in Hg;change(Yn u hp)in Ptr;unfold Yn in Hg,Ptr;rewrite Hg in Ptr;injection Ptr as<-.
set(buf:=Yab h(n2w 16))in*.
pose proof Graph as(_&_&Bound&Work&Live&_&_&_&_&_&_&_&Above).
set(low:=N.max(YgK out)(w2n fence)).
assert(Low:low<=w2n h)by(unfold low;lia).
assert(Zone:Yhq u(w2n buf)(OutsideInterval low(w2n h)(w2n buf+96))live kinds).
{ apply(YdlE u buf h low _ live kinds ltac:(lia)Paths).
intros n I K key len Key Len addr Cell;apply N.max_lub;[exact(Above n I K key len Key Len addr Cell)|exact(Slice n I K key len Key Len addr Cell)]. }
assert(Hm:Ya u(strlit "mpt")h)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(After h out root(n2w 1)live kinds Graph Hm _ Zone)as(H&V&Cap&New&Grown&End&Clear).
set(first:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")ptr(set_locals(locals u)t)))in*.
assert(Hfirst:Ya first(strlit "mpt")h)by(unfold first,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact H).
assert(Vfirst:Ya first(strlit "vbuf")buf)by(unfold first,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact V).
assert(Own:Ydn6 first h out(n2w 1)buf low).
{ exists(Yab buf(n2w 96)),root,live,kinds;split;[exact Grown|split;[exact New|split;[|exact(conj End Clear)]]].
intros n I;exact(N.max_lub _ _ _(Live n I)(Nodes n I)). }
exists st,fence,h,out,buf;split;[exact Make|split;[exact Earlier|split;[exact Fp|split;[exact Rise|split]]]].
- unfold Ya;rewrite(Yjq _ _ _ _ _(proj1(proj2 ProofBatch0064.Qaml.pass_checked))Done);exact Hfirst.
- assert(Vb:Ya before(strlit "vbuf")buf).
{ unfold Ya;rewrite(Yjq _ _ _ _ _(proj1(proj2(proj2 ProofBatch0064.Qaml.pass_checked)))Done);exact Vfirst. }
destruct(YdwE start en first before h out buf low p M B Sites Outer Visit Hfirst Vfirst(N.le_max_l _ _)Low Cap Bound Own Done Mark)as(Gr&Wpass).
split;[exact Vb|split;[exact Cap|split;[exact Bound|split;[destruct Layout as(Sponge&_&_&_&HashRoom&_);specialize(HashRoom out Hash);unfold YgK;lia|split;[exact Gr|]]]]].
intros addr AfterRegistry Old.
pose proof Layout as(Sponge&_&_&_&HashRoom&_);specialize(HashRoom out Hash).
assert(WorkLo:YgK out<=w2n addr)by(unfold YgK;lia).
assert(AddrFloor:88<=w2n addr)by(change(w2n YG)with 2701132496 in Sponge;lia).
rewrite(Wpass addr WorkLo ltac:(unfold low;lia)).
pose proof(reached_trans _ _ _ _ _ _ Outer(Yaa _ _ _ _ Make))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.Qamt.Ydni start st Y6P YdnJ 0 M B P S Actual(N.le_0_l _)(conj eq_refl eq_refl))as(old&fp&sp&Arena&Ord).
unfold Yn in Fp;rewrite(proj1 Arena)in Fp;injection Fp as<-.
destruct Enter as(vs&_&Lookup&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.Qamt.witness_constructor_decl)Lookup)as ->.
pose proof(proj2(YdnU(set_locals ls(dec_clock st))z old fp sp(ValWord h)Ms Arena Ord Run)addr AddrFloor Old)as Keep.
destruct Alloc as(vs2&_&Lookup2&_).
pose proof(Ydb _ _ _ _(YJ _ _(proj1 M)_ _ Outer)BufAt)as Cu.
rewrite Cu in Lookup2.
pose proof(YbnX vs2 a als art(dec_clock u)t ptr Lookup2 Cu Returns)as Mem.
change(memory t addr=memory st addr);rewrite Mem;exact Keep.
Qed.
End Qaq3.
Module Qaq4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamk Qamh Qamm Qalv QEu Qai QJ SiteTracker QQ QG QY QT Qad.
Import QanG Qb7 Qi7 Qaml.
Open Scope N_scope.
Import Qapq Qab.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qaps Qapr Qamn Qapt Qaow Qan Qae Qxm QalI Qamt Qaq0 Qaq2 Qaq3.
Theorem YdwG {F}(start en before last:state 64 F)ws entryhp lo hi pc ls rt ret:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Yg7 start ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en entryhp ->w2n entryhp<=w2n Yy ->w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yod start en ws lo hi ->lreach replay en Ydn9 before -> (forall st,lreach replay en Y6P st ->clock before<clock st ->YqV en ws hi st) ->QJ.entry_call before(strlit "mpt_set")[Var Local(strlit "mpt");RField 1(Var Local(strlit "e"));Const(n2w 32);Const(n2w 0);Const(n2w 0)]pc ls rt ->evaluate(pc,set_locals ls(dec_clock before))=(Some(panSem.Return ret),last) ->exists st fence hp next,lreach replay en Y6P st/\clock before<clock st/\Yn st fence/\Yn before hp/\Yn last next/\w2n fence<=w2n hp/\w2n hp<=w2n next/\ forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr/\memory last addr=memory before addr.
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior Enter Run.
destruct(YdwF start en before ws entryhp lo hi Ydn9 eq_refl eq_refl M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior)as(st&fence&h&out&buf&Make&Earlier&HpSt&Rise&Handle&Buf&Cap&Room&Work& (hp&root&live&kinds&End&Graph&Nodes&Paths&Away) &Old).
pose proof(reached_trans _ _ _ _ _ _ Outer(Yaa _ _ _ _ At))as Site.
destruct(Ydps start before last(Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(Const(n2w 32))pc ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96) (N.max(YgK out)(w2n fence)) (N.le_max_l _ _)ltac:(pose proof Graph as(_&_&_&G&_);lia)M B Sites Site Enter Run Handle Graph ltac:(lia)End Paths)as(next&r&more&ks&Updated&Safe&Growth&Words).
exists st,fence,hp,next;split;[exact Make|split;[exact Earlier|split;[exact HpSt|split;[exact(proj1 Graph)|split;[exact(proj1 Updated)|split;[lia|split;[exact(proj1 Growth)|]]]]]]].
intros addr Lo Hi;split;[exact(Old addr Lo Hi)|apply Words;try lia].
- intros ->;lia.
- intros(n&In&Offset);specialize(Nodes n In);lia.
Qed.
End Qaq4.
Module Qaq5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamk Qamh Qamm Qalv QEu Qai QJ SiteTracker QQ QG QY QT Qcf Qad.
Import Qb7 Qi7 Qaml.
Open Scope N_scope.
Import Qapq Qab.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qaps Qapr Qamn Qapt Qaow Qan Qae Qxm QalI Qamt Qaq0 Qaq2 Qaq3 Qapw Qapx QamY Qam0 QaJ.
Theorem YdwH {F}(start en before last:state 64 F)ws entryhp lo hi pc ls rt ret:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Yg7 start ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en entryhp ->w2n entryhp<=w2n Yy ->w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yod start en ws lo hi ->lreach replay en storage_insert_site before -> (forall st,lreach replay en Y6P st ->clock before<clock st ->YqV en ws hi st) ->QJ.entry_call before(strlit "mpt_set")[Var Local(strlit "mpt");RField 1(Var Local(strlit "e"));Const(n2w 32);Var Local(strlit "enc");Var Local(strlit "w")]pc ls rt ->evaluate(pc,set_locals ls(dec_clock before))=(Some(panSem.Return ret),last) ->exists st fence hp next,lreach replay en Y6P st/\clock before<clock st/\Yn st fence/\Yn before hp/\Yn last next/\w2n fence<=w2n hp/\w2n hp<=w2n next/\ forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr/\memory last addr=memory before addr.
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior Enter Run.
destruct(Y3T ProofBatch0064.Qamh.scalar_mark ProofBatch0064.Qamh.insert_mark replay en before storage_insert_site(proj1 ProofBatch0064.Qamh.insert_in_scalar)At eq_refl)as(q&s&Mark&Scalar&Route).
assert(Seen:List.In q(List.filter ProofBatch0064.Qamh.scalar_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Scalar)|exact Mark]).
rewrite(proj2 ProofBatch0064.Qamh.insert_in_scalar)in Seen;destruct Seen as[<-|[]].
pose proof(Yay _ _ _ _(Yaa _ _ _ _ Route))as Time.
destruct(YdwF start en s ws entryhp lo hi ProofBatch0064.Qamh.scalar_site eq_refl eq_refl M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout Scalar(fun st Mk E=>Prior st Mk ltac:(lia)))as(st&fence&h&out&buf&Make&Earlier&HpSt&Rise&Handle&Buf&Cap&Room&Work& (hp&root&live&kinds&End&Graph&Nodes&Paths&Away) &Old).
set(region:=OutsideInterval(N.max(YgK out)(w2n fence))(w2n h)(w2n buf+96))in*.
destruct(Ydn1 start en s before M B Outer Scalar Route h hp out root(n2w 1)live kinds buf region Handle Buf Cap Graph Paths Away)as(bytes&Width&Ptr&Len&Hbefore&New&Zone&Payload).
set(top:=Yab hp(n2w 40))in*.
destruct(Ydmf top h kinds live hp bytes ltac:(change(dimword 64)with 18446744073709551616;lia)Payload)as(Pnz&Lnz&Ext).
assert(Weaker:Yhq before(w2n top)(OutsideInterval(YgK out)(w2n h)(w2n buf+96))live kinds).
{ split;[exact(proj1 Zone)|];intros n In K k l Key PathLen a Cell;destruct(proj2 Zone n In K k l Key PathLen a Cell)as(Floor2&Outside);split;[lia|exact Outside]. }
pose proof(reached_trans _ _ _ _ _ _ Outer(Yaa _ _ _ _ At))as Site.
destruct(Ydw9 start before last(Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(n2w 32)(strlit "enc")(strlit "w")pc ls rt ret h top out root(n2w 1)live kinds hp(n2w bytes)(w2n buf+96)(or_intror eq_refl)M B Site Enter Run Hbefore Ptr Len Pnz Lnz Payload New ltac:(lia)ltac:(lia)Weaker)as(next&HpNext&Al&Inc&Frame).
exists st,fence,top,next;split;[exact Make|split;[lia|split;[exact HpSt|split;[exact(proj1 New)|split;[exact HpNext|split;[lia|split;[lia|]]]]]]].
intros addr Lo Hi;split.
- rewrite(Ydw8 start en s before M B Outer Scalar Route h hp out root(n2w 1)live kinds buf region Handle Buf Cap Graph Paths Away addr ltac:(lia)ltac:(lia));exact(Old addr Lo Hi).
- apply Frame;try lia;[intros ->;lia|intros(n&In&Offset);specialize(Nodes n In);lia].
Qed.
End Qaq5.
Module Qaq6.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qae Qab.
Import Parameters.
Import QanL QanM QcN Qau QaK QG QJ SiteTracker.
Open Scope N_scope.
Import Qang Qfk.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao3.
  Import QaoZ Qaok Qaa QapL.
Theorem YdwI {F}(prior caller last:state 64 F)old_top fence row old hi:Ybi prior old_top old ->YaR caller fence row ->Yq row=Yq old ->hi<=w2n(Yq old) ->memaddrs last=memaddrs caller ->be last=be caller -> (forall a,hi<=w2n a ->w2n a+8<=w2n old_top ->memory caller a=memory prior a/\memory last a=memory caller a) ->YaR last fence row.
Proof.
intros O R Addr Low Dom Byte Words.
assert(Head:w2n(Yq old)+88<=w2n old_top).
{ destruct O as(_&_&_&_&_&_&_&Top&pos&nx&ll&slots& ((Tn&No&Eo) &Tk&Kn&_) &_);lia. }
assert(Ready:Ybi caller old_top row).
{ apply(YduI caller prior fence old_top row old(proj1 R)O);[|exact Addr].
intros off Cases;rewrite Addr;assert(E:w2n(Yq old+n2w off)%w=w2n(Yq old)+off)by(apply Yo;pose proof(w2n_lt old_top);destruct Cases;lia).
exact(proj1(Words(Yq old+n2w off)%w ltac:(lia)ltac:(destruct Cases;lia))). }
apply(YeU caller last fence row R Dom Byte).
intros b n a Seg Cell;destruct(YdsF caller old_top row b n a Ready Seg Cell)as(L&H).
exact(proj2(Words a ltac:(rewrite Addr in L;lia)H)).
Qed.
Theorem YdwJ {F}(prior caller last:state 64 F)old_top fence cache roots protect args pc ls rt ret hi:Yn prior old_top ->YAo cache roots protect prior ->YHd cache roots protect fence caller ->hi<=w2n cache ->hi<=w2n roots ->code caller=Yi ->QJ.entry_call caller(strlit "mpt_set")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) -> (forall a,hi<=w2n a ->w2n a+8<=w2n old_top ->memory caller a=memory prior a/\memory last a=memory caller a) ->YHd cache roots protect fence last.
Proof.
intros Hp(top&x&y&H&_&X&Y&_&_&Rx&Ry&_) (Alloc&r&q&A&B&W&Z&R&Q&Apart&P)L U C Enter Run Words.
unfold Yn in Hp,H;rewrite Hp in H;injection H as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
split;[exact(YdvM caller last args pc ls rt ret _ C Alloc Enter Run)|].
exists r,q;split;[exact A|split;[exact B|split;[exact W|split;[exact Z|split;[|split;[|exact(conj Apart P)]]]]]].
- exact(YdwI prior caller last old_top fence r x hi(proj1 Rx)R ltac:(congruence)ltac:(now rewrite X)D Byte Words).
- exact(YdwI prior caller last old_top fence q y hi(proj1 Ry)Q ltac:(congruence)ltac:(now rewrite Y)D Byte Words).
Qed.
End Qaq6.
Module Qaq7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamk Qamh Qamm Qalv Qai QJ Qaf SiteTracker QQ QG Qaq QT Qad.
Import Qb7 Qi7 Qaml.
Open Scope N_scope.
Import Qapq Qab.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qaps Qapr Qamn Qapt Qaow Qan Qae Qxm QalI Qamt Qaq0 Qaq2 Qaq3 Qaq4 Qaq5 Qaq6 Qang QaoZ QapL.
Theorem YdwK {F}(start en before last:state 64 F)ws entryhp lo hi pc ls rt ret p args cache roots protect bound upper: (p=Ydn9 \/p=storage_insert_site) ->YN p(strlit "mpt_set")args ->w2n ws<=w2n upper ->hi<=w2n cache ->hi<=w2n roots ->mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Yg7 start ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en entryhp ->w2n entryhp<=w2n Yy ->w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yod start en ws lo hi ->lreach replay en p before -> (forall st,lreach replay en Y6P st ->clock before<clock st ->YqV en upper hi st/\YAo cache roots protect st) ->QJ.entry_call before(strlit "mpt_set")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock before))=(Some(panSem.Return ret),last) ->YHd cache roots protect bound before ->YqV en upper hi before ->YHd cache roots protect bound last/\YqV en upper hi last.
Proof.
intros Choices Here WsUpper Cmin Rmin M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior Enter Run Tables Reg.
assert(Narrow:forall st,lreach replay en Y6P st ->clock before<clock st ->YqV en ws hi st).
{ intros st Make Time;destruct(Prior st Make Time)as(((hp&H&R&Cap) &W) &_).
split;[exists hp;split;[exact H|lia]|intros addr L U;exact(W addr L ltac:(lia))]. }
assert(Actual:exists st fence hp next,lreach replay en Y6P st/\clock before<clock st/\Yn st fence/\Yn before hp/\Yn last next/\w2n fence<=w2n hp/\w2n hp<=w2n next/\ forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr/\memory last addr=memory before addr).
{ destruct Choices as[->| ->];destruct Here as(_& <-).
- exact(YdwG start en before last ws entryhp lo hi pc ls rt ret M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Narrow Enter Run).
- exact(YdwH start en before last ws entryhp lo hi pc ls rt ret M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Narrow Enter Run). }
destruct Actual as(st&fence&hp&next&Make&Earlier&Ptr&_&_&_&_&Words).
destruct(Prior st Make Earlier)as(((top&Top&FitTop&_) &_) &Pair).
unfold Yn in Ptr;rewrite Ptr in Top;injection Top as<-.
pose proof(Ydb _ _ _ _(YJ _ _(proj1 M)_ _ Outer)At)as C.
split;[exact(YdwJ st before last fence bound cache roots protect args pc ls rt ret hi Ptr Pair Tables Cmin Rmin C Enter Run Words)|].
destruct Reg as(Alloc&Old);split;[exact(YdvM before last args pc ls rt ret _ C Alloc Enter Run)|].
intros addr L U;rewrite(proj2(Words addr L ltac:(lia)));exact(Old addr L U).
Qed.
End Qaq7.
Module Qaq8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qalv QEu QJ SiteTracker QQ QG QY QT Qey QU.
Import QanC QanG Qami Qb7 Qi7 Qaml.
Open Scope N_scope.
Theorem YdwL {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->Ydpg start.
Proof.
intros M B Sites en s h out buf Outer Visit H Buf Cap Room caller t At(hp&root&live&kinds&Fit&Graph&Paths&Away)Run.
destruct(call_none _ _ _ _ Run)as(body&ls&rt&ret&last&Enter&Exec& ->).
assert(Reached:reached QG.entry_call start Ydn9 caller).
{ eapply reached_trans;[exact Outer|]. eapply reached_trans;apply Yaa;[exact Visit|exact At]. }
assert(Handle:Ya caller(strlit "mpt")h).
{ unfold Ya;rewrite(Yjq _ _ _ _ _(proj1(proj2 ProofBatch0064.Qaml.pass_checked))At);exact H. }
destruct(Ydpu start caller last(Some(None,None))(strlit "mpt")(RField 1(Var Local(strlit "e")))(panLang.Const(n2w 32))body ls rt ret h hp out root(n2w 1)live kinds(w2n buf+96)M B Sites Reached Enter Exec Handle Graph ltac:(lia)Fit Paths)as(next&r&more&ks&End&Safe&Grow).
pose proof(Ydn3 caller last h hp hp next root(n2w 1)live kinds more ks r(w2n buf)96(YgK out)Away Room Fit Grow Safe)as Clear.
exists next,r,more,ks;split;[pose proof(proj1 Grow);lia|exact(conj End(conj Safe Clear))].
Qed.
End Qaq8.
Module Qaq9.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QU QQ Qad QN QT Qae Qab.
Import Parameters.
Import QalG QanL QanM QalI QanJ Qane Qau QaK Qac QG Qaq QJ SiteTracker Qcf.
Open Scope N_scope.
Import Qang Qani Qanh Qanj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoK QaoM QaoQ QaoP QeL.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QaoR Qapl Qapp Qaq7 Qxm Qamn Qaps Qamc Qamb Qam1 Qamk Qalz QaoZ Qai Qan Qd1 QbJ QyI Qb7 QEu Qaml Qamh.
Local Definition setter_site(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_set")|_=>false end.
Local Definition account_writes(p:prog 64):Prop:=p=Ydmn \/exists addr buf len,p=Qam1.account_insert_site addr buf len.
Local Lemma YdtE {F}(en caller:state 64 F)p args:lreach replay en p caller ->YN p(strlit "mpt_set")args -> (p=Ydn9 \/p=storage_insert_site) \/account_writes p.
Proof.
intros Path Here;assert(Mark:setter_site p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
assert(In:List.In p(List.filter setter_site(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Path)|exact Mark]).
let ps:=eval vm_compute in(List.filter setter_site(subs replay))in change(List.In p ps)in In.
repeat destruct In as[<-|In];try contradiction;first[left;left;reflexivity|left;right;reflexivity|right;left;reflexivity|right;right;do 3 eexists;reflexivity].
Qed.
Theorem YdwM {F}(start en copied gate caller last:state 64 F)cache roots upper bs row storage ws lo hi bound p args pc ls rt ret:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YAY ->Yiq start key) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Yg7 start ->reached QG.entry_call start replay en ->Yn en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->Ybi en cache row ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yao en bs 72(Yq row) ->w2n bs+40<=w2n cache ->Yao en bs 32(Yq storage) ->w2n upper<=w2n cache ->Ybi en upper storage ->Yau storage=20 ->Yod start en ws lo hi ->hi<=w2n(Yq storage) ->hi<=w2n ws ->w2n ws<=w2n upper ->w2n ws+8<=w2n cache ->w2n YG<=lo ->w2n YG+16<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->lchild replay en YBV copied ->lchild YBV copied YpI gate ->Ya copied(strlit "cache")cache ->Ya gate(strlit "new_roots")roots ->w2n cache<=w2n roots ->lreach YpI gate p caller ->YN p(strlit "mpt_set")args ->QJ.entry_call caller(strlit "mpt_set")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) -> (forall q st,lreach YpI gate q st ->clock last<clock st ->YdtJ en cache roots upper hi st) ->YHd cache roots(YGQ cache)bound caller ->YqV en upper hi caller ->YHd cache roots(YGQ cache)bound last/\YqV en upper hi last.
Proof.
intros M B Constants P S Sites En Hp Al Lim Row Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws Copy New Cache Roots Order At Here Enter Run History Tables Reg.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Copy)as First;pose proof(lrs _ _ _ _ _ _(lr0 _ _)New)as Second.
pose proof(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ First(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ Second At))as All.
assert(Time:clock last<clock caller)by(pose proof Enter as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[set_locals dec_clock set_clock clock]in*;lia).
assert(Prior:forall q st,q<>replay ->q<>YBV ->lreach replay en q st ->clock last<clock st ->YdtJ en cache roots upper hi st).
{ intros q st D1 D2 Path T;exact(History q st(Ydt0 en copied gate st q Copy New D1 D2 Path)T). }
destruct(YdtE en caller p args All Here)as[Storage|Account].
- eapply(YdwK start en caller last ws cache lo hi pc ls rt ret p args cache roots _ bound upper);try eassumption;try lia.
intros st Make T;destruct(Prior Y6P st ltac:(discriminate)ltac:(discriminate)Make ltac:(lia))as(Pair&I);exact(conj I Pair).
- apply(Ydvy start en caller last cache roots upper hi bound(YGQ cache)p args pc ls rt ret Account Here M B Sites En All Order);[|exact Enter|exact Run|exact Tables|exact Reg].
intros q st Path Mut T.
pose proof Layout as(Sp&_&_&Nib&Hash&_).
assert(Below:forall out,FLOOKUP(globals(YcJ start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->YgK out<=hi)by(intros out H;specialize(Hash out H);unfold YgK;lia).
assert(Items:forall x,lreach replay en YdqF x ->clock st<clock x ->exists r,Ya x(strlit "sw")(Yq r) /\Ybi x cache r/\Yau r=20).
{ intros x Item When;destruct(Prior YdqF x ltac:(discriminate)ltac:(discriminate)Item ltac:(lia))as(_&Words).
destruct(Ydt5 en x cache upper bs row storage hi _(path_mapped _ _ _ _ M En)Hp Al Lim Row Bs Slot Fit Sw Upper Ready Floor(or_introl eq_refl)Item Words)as(Local&Data).
exists storage;exact(conj Local(conj Data Width)). }
assert(Constructor:forall x,lreach replay en Y64 x ->clock st<clock x ->YqV en ws hi x/\YAo cache roots(YGQ cache)x).
{ intros x Make When;destruct(Prior Y64 x ltac:(discriminate)ltac:(discriminate)Make ltac:(lia))as(Pair& (top&Htop&Grow&Cap) &Words).
split;[split;[exists top;split;[exact Htop|lia]|intros w L U;exact(Words w L ltac:(lia))]|exact Pair]. }
destruct(Ydvu start en st cache roots upper ws lo hi(YGQ cache)q M B Sites Constants P S En Upper Low Sspace Hp Lim Space Hi Ws Layout(fun s Path=>YdgM copied s cache account_tail Cache(Ydsz _ _ _ _ _ en copied s account_tail Copy ltac:(discriminate)Path)) (fun out H=>N.le_trans _ hi(w2n cache) (Below out H)ltac:(lia))Order(fun ptr H=>N.le_trans _ hi(w2n cache) (Nib ptr H)ltac:(lia))Items Constructor Path Mut)as(h&out&Handle&HashOut&Graph).
exists h,out;split;[exact Handle|split;[exact(Below out HashOut)|split;[pose proof(Below out HashOut);lia|exact Graph]]].
Qed.
End Qaq9.
Module QaqA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamn Qaml Qamk Qamz Qamh Qamm QamZ Qan6 Qalv Qai QJ SiteTracker QQ QG QT Qey QcV QU Qcf.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qaq8 Qb7 QalN.
Local Example no_pass_in_mutations:List.filter ProofBatch0064.Qaml.YdnA(subs ProofBatch0064.Qamh.scalar_site)=[] /\ List.filter ProofBatch0064.Qaml.YdnA(subs Ydn9)=[].
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdwN {F}(start en s t:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Yg7 start ->Ydo7 start ->reached QG.entry_call start replay en ->lreach replay en Yup s ->evaluate(Yup,s)=(None,t) ->exists h out buf,Ya t(strlit "mpt")h/\Ydn5 t h out(n2w 1)buf.
Proof.
intros M B P S Sites Registry Outer At Run.
destruct(Registry en Outer)as(ws&hp&lo&hi&Floor&Space&Heap&Lim&Fit&Hi&Ws&Layout&Frames).
destruct(Ydnr start en s ws hp lo hi Yup M B P S Outer Floor Space Heap Lim Fit Hi Ws Layout Frames At eq_refl)as(first&h&out&buf&Visit&Tail&H&Buf&Cap&Room&Init).
pose proof(YdwL start M B Sites en first h out buf Outer Visit H Buf Cap Room)as Delete.
destruct(YdnE start en first h out(n2w 1)buf M B Outer Visit H Buf Cap Room Delete)as(Atomic&Bind).
pose proof(ProofBatch0064.Qaml.pass_checked)as(Check&MH&VH&Leaves).
pose proof(Ydmi Yup first(fun st=>Ydn5 st h out(n2w 1)buf)ProofBatch0064.Qaml.YdnC Ydgq(fun a b=>ProofBatch0064.Qaml.YdnD a b h out(n2w 1)buf)Atomic Bind _ _ Check Init Tail)as Status.
assert(Own:Ydn5 s h out(n2w 1)buf).
{ destruct Status as[(_&Done)|(q&u&Leaf&Reach&_&Route)];[exact Done|].
assert(Inside:List.In Yup(List.filter ProofBatch0064.Qaml.YdnA(subs q)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Route)|reflexivity]).
destruct(ProofBatch0064.Qaml.YdnB q)eqn:Mark.
- assert(Hit:List.In q(List.filter ProofBatch0064.Qaml.YdnB(subs Yup)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Reach)|exact Mark]).
rewrite Leaves in Hit;destruct Hit as[<-|[<-|[]]];[rewrite(proj1 no_pass_in_mutations)in Inside|rewrite(proj2 no_pass_in_mutations)in Inside];contradiction.
- destruct q;cbn[ProofBatch0064.Qaml.YdnC]in Leaf;try solve[rewrite Mark in Leaf;discriminate];try discriminate;try destruct v;try discriminate;cbn in Inside;contradiction. }
exists h,out,buf;split;[unfold Ya;rewrite(YeN(strlit "mpt") (Yup,s)(proj1(proj1(andb_true_iff _ _)MH))_ _ Run(or_introl eq_refl));cbn[snd];rewrite(Yjq _ _ _ _ _ MH Tail);exact H|].
exact(Ydmh Yup first(fun st=>Ydn5 st h out(n2w 1)buf)ProofBatch0064.Qaml.YdnC Ydgq(fun a b=>ProofBatch0064.Qaml.YdnD a b h out(n2w 1)buf)Atomic Bind _ Check s t Tail Own Run).
Qed.
End QaqA.
Module QaqB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamn Qaml Qamk Qamz Qamh Qamm Qan6 QalT Qalv QalV Qai QJ Qaf SiteTracker QQ QG QY QT QU Qcf Qad.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qb7 QaqA Qapr Qam0 QeL Qae QqD Qw3 QkC QfT QlJ Qav.
Local Abbreviation alloc_mark:=Qapr.Ydw2.
Local Definition YdwO(p:prog 64):=match p with|Call _ f[Var Local k;Var Local arg]=>bool_decide(f=strlit "mpt_root") &&bool_decide(k=strlit "mpt") &&bool_decide(arg=strlit "root")|_=>false end.
Local Definition digest:prog 64:=Call(Some(None,None))(strlit "mpt_root")[Var Local(strlit "mpt");Var Local(strlit "root")].
Local Definition following:=match Ydw0 with DecCall _ _ _ _(Seq _ q)=>q|_=>Skip end.
Local Example actual_digest:inside_mark alloc_mark YdwO replay=true/\List.filter alloc_mark(subs replay)=[Ydw0] /\ List.filter YdwO(subs following)=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example digest_heap_checks:forallb(YaF alloc_mark writer_family)(functions guestAst)=true/\ forallb(YaF alloc_mark YjX)(functions guestAst)=true/\ excludes_site alloc_mark YjX YgB=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qalw.
Theorem YdwP {F}(start en caller:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en digest caller ->exists before upper,lreach replay en Ydw0 before/\clock caller<clock before/\Yn before upper/\ forall h out root sec live kinds region,Ya before(strlit "mpt")h ->Ynf before h upper out root sec live kinds ->Yhq before(w2n upper)region live kinds ->Ya caller(strlit "mpt")h/\Ynf caller h(Yab upper(n2w 32))out root sec live kinds/\ Yhq caller(w2n(Yab upper(n2w 32)))region live kinds.
Proof.
intros M B Outer At.
destruct actual_digest as(Check&Marks&NoneAfter).
destruct(Y3T alloc_mark YdwO replay en caller digest Check At eq_refl)as(q&before&Is&Visit&Path).
assert(In:List.In q(List.filter alloc_mark(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Marks in In;destruct In as[<-|[]].
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq digest following))before digest caller)in Path.
destruct(Yl9 _ _ _ _ _ _ _ _ Path)as[(D&_)|(a&ls&rt&val&t&Enter&Alloc&_&Tail)];[discriminate D|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(D&_)|[Direct|(mid&_&Bad)]];[discriminate D| |].
2:{ assert(In:List.In digest(List.filter YdwO(subs following)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Bad)|reflexivity]).
rewrite NoneAfter in In;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(_& ->)|(p&u&Edge&_)];[|inversion Edge].
pose proof(reached_trans _ _ _ _ _ _ Outer(Yaa _ _ _ _ Visit))as Reach.
destruct digest_heap_checks as(W&I&Init).
destruct(YCH alloc_mark W I Init eq_refl eq_refl start before Ydw0 M B eq_refl Reach)as(base&Hp&_&Lim&_).
pose proof(YJ _ _(proj1 M)_ _ Reach)as C.
destruct(Ydv before _ _ a ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.Qamm.alloc_decl eq_refl eq_refl)as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 32))=Some(ValWord n))in Eq;injection Eq as<-.
assert(Earlier:clock t<clock before)by(destruct Enter as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Alloc);cbn[clock set_locals dec_clock set_clock]in*;lia).
exists before,base;split;[exact Visit|split;[exact Earlier|split;[exact Hp|]]].
intros h out root sec live kinds region Handle Graph Paths.
destruct(YdiP(set_locals ls(dec_clock before))t h base out root sec live kinds _ val C Lim Narg Graph Alloc)as(-> &Grow&New&_).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Handle|split;[exact New|]].
destruct Graph as(_&_&_&_&_&_&Blocks&_).
destruct(YdX(set_locals ls(dec_clock before))t _ _ C Narg Alloc)as(q&_&_&_&_&Mem&_).
eapply(YdkP before _ h base _ out root sec live kinds region(fun _=>False));[exact Blocks|exact Paths| | |exact New].
- intros addr _;exact(f_equal(fun m=>m addr)Mem).
- intros addr _ Bad;exact Bad.
Qed.
Theorem YdwQ {F}(start en caller:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Yg7 start ->Ydo7 start ->reached QG.entry_call start replay en ->lreach replay en digest caller ->exists h hp out root live kinds,Ya caller(strlit "mpt")h/\ Ynf caller h hp out root(n2w 1)live kinds.
Proof.
intros M B P S Sites Registry Outer At.
destruct(YdwP start en caller M B Outer At)as(before&upper&Path&_&Hp&After).
destruct(Ydw3 en before Path)as(first&Start&Run).
destruct(YdwN start en first before M B P S Sites Registry Outer Start Run)as(h&out&buf&Handle&hp&root&live&kinds&_&Graph&Paths&_).
pose proof(proj1 Graph)as Hg;unfold Yn in Hg,Hp;rewrite Hg in Hp;injection Hp as<-.
destruct(After h out root(n2w 1)live kinds _ Handle Graph Paths)as(H&Updated&_).
do 6 eexists;exact(conj H Updated).
Qed.
End QaqB.
Module QaqC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamk Qamh Qamm Qalv QEu Qai QJ Qaf SiteTracker QQ QG QY QT QcV QU Qad.
Import Qb7 Qi7 Qaml.
Open Scope N_scope.
Import Qapq Qac Qab.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qaps Qapr Qamn Qapt Qaow QamK Qan Qae Qxm QalI Qamt Qaq0 Qamp QaEf Qak.
Theorem YdwR {F}(start en before:state 64 F)ws entryhp lo hi:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Yg7 start ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en entryhp ->w2n entryhp<=w2n Yy ->w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yod start en ws lo hi ->lreach replay en Ydw0 before -> (forall st,lreach replay en Y6P st ->clock before<clock st ->YqV en ws hi st) ->exists st fence h out buf,lreach replay en Y6P st/\clock before<clock st/\Yn st fence/\w2n fence<=w2n h/\ Ya before(strlit "mpt")h/\Ydn6 before h out(n2w 1)buf(N.max(YgK out)(w2n fence)) /\ (forall addr,hi<=w2n addr ->w2n addr+8<=w2n fence ->memory before addr=memory st addr).
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(Ydw4 en before At)as(st&pc&ls&rt&val&z&Make&Enter&Run&a&als&art&ptr&t&BufAt&Alloc&Returns&Visit&Done).
assert(Earlier:clock before<clock st).
{ destruct Enter as(vs&_&_&Tick).
pose proof(evaluate_clock _ _ _ _ Run)as Step;pose proof(evaluate_clock _ _ _ _ Returns)as BufTime;pose proof(evaluate_clock _ _ _ _ Done)as End.
cbn[clock set_clock set_locals dec_clock set_var]in*;lia. }
pose proof(Prior st Make Earlier)as Interval.
destruct(proj1 Interval)as(fence&Fp&_).
destruct(Yduc start en st z Y6P YdnJ pc ls rt val ws entryhp lo hi 0 fence M B P S Outer Floor Space Heap Lim Fit High Ws Layout Interval Fp(Yaa _ _ _ _ Make)(N.le_0_l _)(conj eq_refl eq_refl)Enter Run)as(h&out&root&live&kinds& -> &Hash&Graph&Paths&Rise&Nodes&Slice).
set(u:=set_var(strlit "mpt")(ValWord h)(set_locals(locals st)z))in*.
destruct(YdnI start en u t _ a als art ptr M B Outer BufAt Alloc Returns)as(hp&Ptr&After).
pose proof(proj1 Graph)as Hg;change(Yn u(Yab h(n2w 16)))in Hg;change(Yn u hp)in Ptr;unfold Yn in Hg,Ptr;rewrite Hg in Ptr;injection Ptr as<-.
set(buf:=Yab h(n2w 16))in*.
pose proof Graph as(_&_&Bound&Work&Live&_&_&_&_&_&_&_&Above).
set(low:=N.max(YgK out)(w2n fence)).
assert(Low:low<=w2n h)by(unfold low;lia).
assert(Zone:Yhq u(w2n buf)(OutsideInterval low(w2n h)(w2n buf+96))live kinds).
{ apply(YdlE u buf h low _ live kinds ltac:(lia)Paths).
intros n I K key len Key Len addr Cell;apply N.max_lub;[exact(Above n I K key len Key Len addr Cell)|exact(Slice n I K key len Key Len addr Cell)]. }
assert(Hm:Ya u(strlit "mpt")h)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(After h out root(n2w 1)live kinds Graph Hm _ Zone)as(H&V&Cap&New&Grown&End&Clear).
set(first:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")ptr(set_locals(locals u)t)))in*.
assert(Hfirst:Ya first(strlit "mpt")h)by(unfold first,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact H).
assert(Vfirst:Ya first(strlit "vbuf")buf)by(unfold first,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact V).
assert(Own:Ydn6 first h out(n2w 1)buf low).
{ exists(Yab buf(n2w 96)),root,live,kinds;split;[exact Grown|split;[exact New|split;[|exact(conj End Clear)]]].
intros n I;exact(N.max_lub _ _ _(Live n I)(Nodes n I)). }
exists st,fence,h,out,buf;split;[exact Make|split;[exact Earlier|split;[exact Fp|split;[exact Rise|split]]]].
- unfold Ya;rewrite(YeN(strlit "mpt")(Yup,first)(proj1(proj1(andb_true_iff _ _)(proj1(proj2 ProofBatch0064.Qaml.pass_checked))))_ _ Done(or_introl eq_refl));exact Hfirst.
- split;[exact(Ydw5 start en first before h out buf low M B Sites Outer Visit Hfirst Vfirst(N.le_max_l _ _)Low Cap Bound Own Done)|].
intros addr AfterRegistry Old.
pose proof Layout as(Sponge&_&_&_&HashRoom&_);specialize(HashRoom out Hash).
assert(WorkLo:YgK out<=w2n addr)by(unfold YgK;lia).
assert(AddrFloor:88<=w2n addr)by(change(w2n YG)with 2701132496 in Sponge;lia).
rewrite(YdwC start en first before h out buf low addr WorkLo ltac:(unfold low;lia)M B Sites Outer Visit Hfirst Vfirst(N.le_max_l _ _)Low Cap Bound Own Done).
pose proof(reached_trans _ _ _ _ _ _ Outer(Yaa _ _ _ _ Make))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
destruct(ProofBatch0064.Qamt.Ydni start st Y6P YdnJ 0 M B P S Actual(N.le_0_l _)(conj eq_refl eq_refl))as(old&fp&sp&Arena&Ord).
unfold Yn in Fp;rewrite(proj1 Arena)in Fp;injection Fp as<-.
destruct Enter as(vs&_&Lookup&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)(proj1 ProofBatch0064.Qamt.witness_constructor_decl)Lookup)as ->.
pose proof(proj2(YdnU(set_locals ls(dec_clock st))z old fp sp(ValWord h)Ms Arena Ord Run)addr AddrFloor Old)as Keep.
destruct Alloc as(vs2&_&Lookup2&_).
pose proof(Ydb _ _ _ _(YJ _ _(proj1 M)_ _ Outer)BufAt)as Cu.
rewrite Cu in Lookup2.
pose proof(YbnX vs2 a als art(dec_clock u)t ptr Lookup2 Cu Returns)as Mem.
change(memory t addr=memory st addr);rewrite Mem;exact Keep.
Qed.
End QaqC.
Module QaqD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qapr Qamm QalT Qalv QalV QJ Qaf SiteTracker QQ QG QY QT QU Qcf Qad.
Open Scope N_scope.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QaqA Qapr Qam0 QeL Qae QqD Qw3 QkC QaqB Qalw.
Theorem YdwS {F}(start en caller:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en QaqB.digest caller ->exists before upper,lreach replay en Ydw0 before/\clock caller<clock before/\Yn before upper/\memory caller=memory before/\ forall h out root sec live kinds region,Ya before(strlit "mpt")h ->Ynf before h upper out root sec live kinds ->Yhq before(w2n upper)region live kinds ->Ya caller(strlit "mpt")h/\Ynf caller h(Yab upper(n2w 32))out root sec live kinds/\ Yhq caller(w2n(Yab upper(n2w 32)))region live kinds.
Proof.
intros M B Outer At.
destruct QaqB.actual_digest as(Check&Marks&NoneAfter).
destruct(Y3T Qapr.Ydw2 QaqB.YdwO replay en caller QaqB.digest Check At eq_refl)as(q&before&Is&Visit&Path).
assert(In:List.In q(List.filter Qapr.Ydw2(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Visit)|exact Is]).
rewrite Marks in In;destruct In as[<-|[]].
change(lreach(DecCall(strlit "root")One(strlit "alloc")[Const(n2w 32)](Seq QaqB.digest QaqB.following))before QaqB.digest caller)in Path.
destruct(Yl9 _ _ _ _ _ _ _ _ Path)as[(D&_)|(a&ls&rt&val&t&Enter&Alloc&_&Tail)];[discriminate D|].
destruct(lreach_seq _ _ _ _ _ Tail)as[(D&_)|[Direct|(mid&_&Bad)]];[discriminate D| |].
2:{ assert(In:List.In QaqB.digest(List.filter QaqB.YdwO(subs QaqB.following)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ Bad)|reflexivity]).
rewrite NoneAfter in In;contradiction. }
destruct(lreach_first _ _ _ _ Direct)as[(_& ->)|(p&u&Edge&_)];[|inversion Edge].
pose proof(reached_trans _ _ _ _ _ _ Outer(Yaa _ _ _ _ Visit))as Reach.
destruct QaqB.digest_heap_checks as(W&I&Init).
destruct(YCH Qapr.Ydw2 W I Init eq_refl eq_refl start before Ydw0 M B eq_refl Reach)as(base&Hp&_&Lim&_).
pose proof(YJ _ _(proj1 M)_ _ Reach)as C.
destruct(Ydv before _ _ a ls rt _ _ _ 0%nat _ _ C Enter ProofBatch0064.Qamm.alloc_decl eq_refl eq_refl)as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 32))=Some(ValWord n))in Eq;injection Eq as<-.
assert(Earlier:clock t<clock before)by(destruct Enter as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Alloc);cbn[clock set_locals dec_clock set_clock]in*;lia).
exists before,base;split;[exact Visit|split;[exact Earlier|split;[exact Hp|split;[|]]]].
{ destruct(YdX(set_locals ls(dec_clock before))t _ _ C Narg Alloc)as(q&_&_&_&_&Mem&_);exact Mem. }
intros h out root sec live kinds region Handle Graph Paths.
destruct(YdiP(set_locals ls(dec_clock before))t h base out root sec live kinds _ val C Lim Narg Graph Alloc)as(-> &Grow&New&_).
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Handle|split;[exact New|]].
destruct Graph as(_&_&_&_&_&_&Blocks&_).
destruct(YdX(set_locals ls(dec_clock before))t _ _ C Narg Alloc)as(q&_&_&_&_&Mem&_).
eapply(YdkP before _ h base _ out root sec live kinds region(fun _=>False));[exact Blocks|exact Paths| | |exact New].
- intros addr _;exact(f_equal(fun m=>m addr)Mem).
- intros addr _ Bad;exact Bad.
Qed.
End QaqD.
Module QaqE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamk Qamh Qamm QalT Qalv Qai QJ SiteTracker QQ QG QT QU Qad.
Import Qb7 Qi7 Qaml.
Open Scope N_scope.
Import Qapq Qab.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qaps Qapr Qamn Qapt Qaow Qan Qae Qxm QalI Qamt.
Import alignment.
Import QaqB Qaot Qand Qaoq QaK.
Import lemmas.
Import QaqC QaqD Qaok Qau Qaa.
Theorem YdwT {F}(start en caller:state 64 F)ws entryhp lo hi:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Yg7 start ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en entryhp ->w2n entryhp<=w2n Yy ->w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yod start en ws lo hi ->lreach replay en QaqB.digest caller -> (forall st,lreach replay en Y6P st ->clock caller<clock st ->YqV en ws hi st) ->exists st fence h hp out root live kinds,lreach replay en Y6P st/\clock caller<clock st/\Yn st fence/\ Ya caller(strlit "mpt")h/\Ynf caller h hp out root(n2w 1)live kinds/\ (forall n,live n ->w2n fence<=w2n n) /\forall row old,Ybi caller hp row ->Ybi st fence old ->Yq row=Yq old ->hi<=w2n(Yq old) ->forall a,YC7 caller h hp root(n2w 1)live kinds a ->YEK hp row a.
Proof.
intros M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(YdwS start en caller M B Outer At)as(before&top&Path&Time&Hp&Mem&After).
destruct(YdwR start en before ws entryhp lo hi M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout Path(fun st Make Earlier=>Prior st Make ltac:(lia)))as(st&fence&h&out&buf&Make&Earlier&Fp&Hfloor&Handle& (hp&root&live&kinds&_&Graph&Nodes&Paths&_) &Words).
pose proof(proj1 Graph)as Hg;unfold Yn in Hg,Hp;rewrite Hg in Hp;injection Hp as<-.
destruct(After h out root(n2w 1)live kinds _ Handle Graph Paths)as(H&Updated&Zone).
assert(NodesAbove:forall n,live n ->w2n fence<=w2n n)by(intros n Nn;specialize(Nodes n Nn);lia).
destruct(proj1(Prior st Make ltac:(lia)))as(base&Fbase&EarlierHp&Cap).
unfold Yn in Fp;rewrite Fp in Fbase;injection Fbase as<-.
exists st,fence,h,(Yab hp(n2w 32)),out,root,live,kinds;split;[exact Make|split;[lia|split;[exact Fp|split;[exact H|split;[exact Updated|split;[exact NodesAbove|]]]]]].
intros row old Current Old Addr Above.
assert(Head:w2n(Yq old)+88<=w2n fence).
{ destruct Old as(_&_&_&_&_&_&_&Top&pos&nx&ll&slots& ((Tn&No&Eo) &Tk&Kn&_) &_);lia. }
assert(R:Ybi caller fence row).
{ apply(YduI caller st _ fence row old Current Old);[|exact Addr].
intros off Cases;rewrite Addr,Mem;apply Words;rewrite Yo by(pose proof(w2n_lt fence);destruct Cases;lia);destruct Cases;lia. }
apply(YduZ caller caller fence row h _ out root(n2w 1)live kinds R ltac:(change(w2n YG)with 2701132496 in Space;lia)Hfloor(aligned_align _ _)Updated NodesAbove).
intros n Nn K key len Key Len addr Cell;pose proof(proj1(proj2 Zone n Nn K key len Key Len addr Cell))as G;exact(N.le_trans _ _ _(N.le_max_r _ _)G).
Qed.
End QaqE.
Module QaqF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import Qamk Qamh Qamm QalT Qalv Qai QJ SiteTracker QQ QG QT QU Qad.
Import Qb7 Qi7 Qaml.
Open Scope N_scope.
Import Qapq Qab.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qaps Qapr Qamn Qapt Qaow Qan Qae Qxm QalI Qamt.
Import alignment.
Import QaqB Qand Qaoq QaK.
Import lemmas.
Import QaqC QaqD Qau Qang QaqE.
Theorem YdwU {F}(start en caller:state 64 F)ws entryhp lo hi(cache roots upper:word 64)protect:w2n upper<=w2n cache ->hi<=w2n cache ->hi<=w2n roots ->mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Yg7 start ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en entryhp ->w2n entryhp<=w2n Yy ->w2n ws+8<=w2n entryhp ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yod start en ws lo hi ->lreach replay en QaqB.digest caller -> (forall st,lreach replay en Y6P st ->clock caller<clock st ->YqV en ws hi st/\YAo cache roots protect st) ->exists h hp out root live kinds,Ya caller(strlit "mpt")h/\Ynf caller h hp out root(n2w 1)live kinds/\ (forall n,live n ->w2n upper<=w2n n) /\forall row,Ybi caller hp row ->(Yq row=cache \/Yq row=roots) ->forall a,YC7 caller h hp root(n2w 1)live kinds a ->YEK hp row a.
Proof.
intros Cbound Cmin Rmin M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At Prior.
destruct(YdwT start en caller ws entryhp lo hi M B P S Sites Outer Floor Space Heap Lim Fit High Ws Layout At(fun st Make Time=>proj1(Prior st Make Time)))as(st&fence&h&hp&out&root&live&kinds&Make&Time&Fp&Handle&Graph&Nodes&Separated).
destruct(Prior st Make Time)as(_&base&r&peer&Hp&_&A&D&_&_&R&Q&_).
assert(Bound:w2n upper<=w2n base).
{ destruct(proj1 R)as(_&_&_&_&_&_&_&Top&pos&nx&ll&slots& ((Tn&No&Eo) &Tk&Kn&_) &_);rewrite<-A in Cbound;lia. }
unfold Yn in Fp,Hp;rewrite Fp in Hp;injection Hp as<-.
exists h,hp,out,root,live,kinds;split;[exact Handle|split;[exact Graph|split;[intros n In;specialize(Nodes n In);lia|]]].
intros row Current[Addr|Addr];[apply(Separated row r Current(proj1 R));congruence|| (rewrite A;exact Cmin)|apply(Separated row peer Current(proj1 Q));congruence|| (rewrite D;exact Rmin)].
Qed.
End QaqF.
Module QaqG.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import extra.
Import QaD QT QU QaOA Qak Qec QJP QeZ Qaf QJ QBz QfL QN QHO Qlp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation YbHJ:=(Yh guestFn_mpt_root).
Local Abbreviation Ycoo:=(Yh guestFn_node_hash).
Local Example replay_hash_decl:FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Ycoo,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YdwV {F}(s t:state 64 F)dst ret(frame:state 64 F->Prop):code s=Yi ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 -> (forall before after, (forall a,w2n a+8<=w2n dst \/w2n dst+32<=w2n a ->memory after a=memory before a) ->globals after=globals before ->memaddrs after=memaddrs before ->be after=be before ->frame before ->frame after) -> (forall entry final value handle root,reached YbHJ s Ycoo entry ->Ya s(strlit "m")handle ->memory s handle=Word root ->root<>n2w 0 ->Ya entry(strlit "node")root ->entry=set_locals(locals entry)(dec_clock(set_var(strlit "root")(ValWord root)s)) ->evaluate(Ycoo,entry)=(Some(panSem.Return value),final) ->frame s ->frame final) ->frame s ->evaluate(YbHJ,s)=(Some(panSem.Return ret),t) ->frame t.
Proof.
intros Code Out Fit Frame Hash Own Run.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _(reached_root _ _)Run)as(v&last&Read&_&Visit&Tail&Outer).
destruct(YcFu s v Read)as(handle&root&Handle&Root& ->).
destruct(decide(root=n2w 0))as[Zero|Nonzero].
- subst root;destruct(empty_index_root_around s t handle dst ret Code Handle Root Out Fit Run)as(Globals&Keep);destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_);exact(Frame s t Keep Globals D Byte Own).
- set(entry:=set_var(strlit "root")(ValWord root)s)in*.
assert(RootWord:Ya entry(strlit "root")root).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(NotZero:bool_decide(root=n2w 0)=false).
{ destruct(bool_decide _)eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
lazymatch type of Tail with evaluate(Seq ?first ?rest,_)=_=>set(test:=first)in*end.
assert(Test:evaluate(test,entry)=(None,entry)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite RootWord;cbn[ValWord asm.word_cmp];rewrite NotZero;reflexivity. }
assert(Path:reached YbHJ s nonempty_root_hash entry).
{ eapply reached_child;[exact Visit|apply seq_right_run;exact Test]. }
rewrite(evaluate_eqn(Seq _ _))in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,Test in Tail.
destruct(YrI _ _ _ _ _ _ _ _ _ _ Path Tail)as(vs&body&ls&rt&value&z&finish&Args&Found&At&Digest&_&CopyAt&CopyTail&End).
pose proof(YJ _ _ Code _ _ Path)as C.
pose proof(Yak _ _ _ _ _ _ _ _ _ C replay_hash_decl Found)as ->.
cbn[extra.OPT_MMAP eval]in Args;rewrite RootWord in Args;injection Args as<-.
unfold lookup_code in Found;rewrite C,replay_hash_decl in Found;destruct(_&&_)%bool in Found;[injection Found as<- _|discriminate Found].
pose proof(Hash _ _ _ handle root At Handle Root Nonzero ltac:(unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)eq_refl Digest Own)as Oz.
lazymatch type of CopyTail with evaluate(Seq ?copy ?last,?following)=_=>set(after:=following)in*;destruct(YaE copy last after finish ret eq_refl CopyTail)as(mid&Copy&Ret)end.
destruct(Yml mid finish(panLang.Const(n2w 0))(n2w 0)ret eq_refl Ret)as(-> & ->).
assert(O:Ya after(strlit "out")dst).
{ unfold after,entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Out. }
pose proof(YJ _ _ Code _ _ CopyAt)as Co.
pose proof(QeZ.copy_call_range after mid(Var Local(strlit "out")) (Var Local(strlit "h")) (panLang.Const(n2w 32))dst 32 Co O eq_refl eq_refl Fit Copy)as Keep.
lazymatch type of Copy with evaluate(?call,_)=_=>pose proof(Qlp.globals_check_sound _ YB0 call eq_refl after mid None Co Copy)as Globals end.
rewrite Outer,End.
apply(Frame z).
+intros a Low;change(memory mid a=memory after a);apply Keep;exact Low.
+exact Globals.
+exact(proj1(evaluate_invariants _ _ _ _ Copy)).
+exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Copy)))).
+exact Oz.
Qed.
End QaqG.
Module QaqH.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qan QaIk QdO.
Import QaTU QaT8 Qcr Qar QnU QlK Qo4 QgE QaSR QafB QEI QWl.
Theorem YdwW {F}(s t:state 64 F)hp sp frames live kinds:mapped s ->YZ s ->Ykl s sp frames ->YLJ s hp live kinds ->Y5K s frames hp live kinds ->Yb6 s Yc1 Yc0 YG ->evaluate(fill_encoding_loop,s)=(None,t) ->forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~YwV live kinds a ->memory t a=memory s a.
Proof.
remember(clock s)as fuel;revert s t hp sp frames Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t hp sp frames Same M Arena Pack Pool Frames Layout E.
change(evaluate(While(Cmp asm.NotEqual(Var Local Ybw)(panLang.Const(n2w 0)))YhA,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
lazymatch type of E with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E end.
destruct(negb(bool_decide(w=n2w 0)))eqn:On;[|injection E as<-;auto].
destruct(clock s=?0)eqn:Tick;[discriminate E|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(evaluate(YhA,dec_clock s))as[[r|]u]eqn:Run.
{ pose proof(YfF YhA eq_refl _ _ _ Run)as Bad;destruct r;contradiction||discriminate E. }
destruct frames as[|q rest].
{ destruct Pack as(_&_&Top&_);cbn[eval]in G;rewrite Top in G;injection G as<-;contradiction Nz;reflexivity. }
destruct(YdPu(dec_clock s)u hp sp q rest live kinds M Arena Pack Pool Frames Layout Run)as(after&ptr&next&Pa&Po&Fs&Grow&Old).
assert(Mu:mapped u)by(exact(YI _(dec_clock s)_ _ Run M)).
assert(Au:YZ u)by(exact(YbHF(dec_clock s)u None M Arena Run Logic.I)).
assert(Lu:Yb6 u Yc1 Yc0 YG)by(exact(Ycfc(dec_clock s)u(proj1 M)Layout Run)).
assert(Short:clock u<fuel)by(pose proof(evaluate_clock _ _ _ _ Run);cbn[clock dec_clock set_clock]in*;lia).
intros a Low End Outside;rewrite(IH(clock u)Short u t next ptr after eq_refl Mu Au Pa Po Fs Lu E a Low ltac:(lia)Outside);exact(Old a Low End Outside).
Qed.
End QaqH.
Module QaqI.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaf QN QT QU QbL QJ QaX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QQ.
Import lemmas.
Import Qtj Qnj.
Import Parameters.
Import Qnj QaP.
Import Parameters.
Import Qnj Qgb.
Import QaX QAn QQ QbL QaT.
Import SourceSemantics.
Import QaD.
Local Opaque guestAst Yi evaluate.
Import QBz Qzz Qoa Qa82 Q1e.
Lemma return_pair_words {F}(s t:state 64 F)(x y:exp 64)ret: (forall v,eval s x=Some v ->exists w,v=ValWord w) -> (forall v,eval s y=Some v ->exists w,v=ValWord w) ->evaluate(panLang.Return(panLang.RStruct[x;y]),s)=(Some(panSem.Return ret),t) ->exists a b,ret=panSem.RStruct[ValWord a;ValWord b] /\t=empty_locals s.
Proof.
intros X Y;rewrite evaluate_eqn;cbn[evaluate_body eval extra.OPT_MMAP].
destruct(eval s x)as[v|]eqn:A;[|discriminate];destruct(eval s y)as[w|]eqn:B;[|discriminate].
destruct(X _ eq_refl)as(a& ->);destruct(Y _ eq_refl)as(b& ->);intros[= <- <-];exists a,b;auto.
Qed.
Import Qa0L.
Theorem YdwX {F} root(start s t:state 64 F)node ret:mapped start ->reached root start(Yh guestFn_node_rlp)s ->Ya s(strlit "node")node ->memory s node=panSem.Word(n2w 0) ->memory s(node+n2w 8)%w=panSem.Word(n2w 0) ->evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->False.
Proof.
intros M At Nd EmptyTag EmptyCache E;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
pose proof(Yxc s node 8(n2w 0)v Nd EmptyCache Read)as ->.
lazymatch type of Run with evaluate(Seq(If ?g ?early _) ?later,?st)=_=>set(entry:=st)in*;destruct(Y7W entry last g early later ret eq_refl Run)as(w&G&More)end.
assert(K:Ya entry(strlit "cached")(n2w 0))by reflexivity.
cbn[eval]in G;rewrite K in G;cbn[ValWord asm.word_cmp]in G;injection G as<-.
lazymatch type of More with context[evaluate(Seq ?test(Seq ?call ?end_),_)]=>destruct(YaE test _ entry last ret eq_refl More)as(u&Test&Tail)end.
assert(N:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
rewrite evaluate_eqn in Test;cbn[evaluate_body eval]in Test.
lazymatch type of Test with context[if is_wf_shape _ _ then ?x else None]=>change(if is_wf_shape(structs entry)One then x else None)with(eval entry(YiO 0))in Test end.
destruct(eval entry(YiO 0))as[val|]eqn:ReadTag;[|discriminate Test].
assert(V:val=ValWord(n2w 0))by(apply(Yxc entry node 0 _ val N);[rewrite(proj1 WORD_ADD_0);exact EmptyTag|exact ReadTag]).
rewrite V in Test.
change(evaluate(Call(Some(None,None))(strlit "mpt_fail")[panLang.Const(n2w 2)],entry)=(None,u))in Test.
rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test;destruct(extra.OPT_MMAP _ _)eqn:A;[|discriminate Test].
change(code entry)with(code s)in Test;rewrite C in Test;unfold lookup_code in Test;rewrite mpt_fail_lookup in Test.
destruct(_&&_)%bool;[|discriminate Test];destruct(clock entry=?0);[discriminate Test|];rewrite fix_clock_evaluate in Test.
lazymatch type of Test with context[evaluate ?arg]=>destruct(evaluate arg)as[[r|]z]eqn:B end;[destruct r|];try discriminate Test;eapply Ya7y;exact B.
Qed.
End QaqI.
Module QaqJ.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIk.
Import Qae Qcr Qar QJ Qan.
Import Parameters.
Import QaT1 QaT8 Qzz Qac QEI QWl QaqH QaTU.
Theorem YdwY {F}(s t:state 64 F)hp live kinds node ret:mapped s ->YZ s ->YLJ s hp live kinds ->live node ->memory s node<>panSem.Word(n2w 0) ->Yb6 s Yc1 Yc0 YG ->Ya s(strlit "node")node ->evaluate(Yh guestFn__node_rlp_fill,s)=(Some(panSem.Return ret),t) ->forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~YwV live kinds a ->memory t a=memory s a.
Proof.
intros M Arena Pool In NonHash Lay Node Run.
pose proof Pool as(Hp&Blocks&Graph&Floor&_).
pose proof Arena as(p&fp&sp& (P&_) &_&Cap&_);unfold Yn in Hp;rewrite Hp in P;injection P as<-.
pose proof(YdPl s hp live kinds node M Pool Cap In NonHash Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=YmN(kinds node))in Tag;subst k.
destruct(Ycf6 _ s s t node hp live kinds ret Input M Arena Hp Node Blocks In Mem ltac:(pose proof(Floor node In);pose proof(proj1 Blocks node In);lia) (reached_root _ _)Run)as(fr&head&post&next&At&Loop&Stack&Next&Data&Cur&Child&Old&Exit&Ar&next' &Next' &Grow).
unfold Yn in Next;rewrite Next in Next';injection Next' as<-.
pose proof(YdPm s head hp next live kinds Pool(proj1 Grow)Next Old)as PH.
assert(Frames:Y5K head[fr]next live kinds).
{ pose proof Stack as(_&Lo&_&_&_&_&End);change(w2n fr+48<=scratchEnd)in End.
split;[|intros p I;contradiction];split;[exact Lo|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]]. }
pose proof(YdwW head post next fr[fr]live kinds(path_mapped _ _ _ _ M At)Ar Stack PH Frames(Ycfb s head _(proj1 M)At Lay)Loop)as Keep.
intros a A B C;rewrite Exit,(Keep a A ltac:(lia)C);exact(Old a B).
Qed.
End QaqJ.
Module QaqK.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QaIk.
Import Qae Qcr Qar QJ Qan.
Import Parameters.
Import Qzz Qac QEI QWl QaSW.
Import QaqI QaqJ QaOP QaS Qda ProtectedGlobal Qa2.
Theorem YdwZ {F} root(start s t:state 64 F)hp live kinds node ret:mapped start ->reached root start(Yh guestFn_node_rlp)s ->YZ s ->YLJ s hp live kinds ->live node ->Ya s(strlit "node")node ->Yb6 s Yc1 Yc0 YG ->evaluate(Yh guestFn_node_rlp,s)=(Some(panSem.Return ret),t) ->exists ptr len next,ret=panSem.RStruct[ValWord ptr;ValWord len] /\Yn t next/\ w2n hp<=w2n next<=w2n Yy/\Yb6 t Yc1 Yc0 YG/\ forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~YwV live kinds a ->memory t a=memory s a.
Proof.
intros M At Arena Pool In Nd Layout Run.
pose proof Pool as(Hp&_);pose proof Arena as(h&fp&sp& (H&_) &_&Cap&_);unfold Yn in Hp;rewrite Hp in H;injection H as<-;change(w2n hp<=w2n Yy)in Cap.
destruct(YcVy root start s t node ret M At Nd Run)as(ptr&len& -> &Arms).
destruct Arms as[(Mem&G&D)|(en&z&rv&Ent&N&Same&Miss&Fill&Mem&G&D)].
- exists ptr,len,hp;split;[reflexivity|split;[unfold Yn;now rewrite G|split;[lia|split;[unfold Yb6 in*;now rewrite G|intros;now rewrite Mem]]]].
- pose proof(path_mapped _ _ _ _ M Ent)as Me.
assert(Floor:YaK(w2n hp)(globals en))by(rewrite Same;exists hp;repeat first[assumption|split|lia]).
destruct(Ypr _(YsV _)_(YceR _)_ YceQ en z _ Me Floor Fill Logic.I)as(next&Hn&Grow&Bound).
assert(Lay:Yb6 en Yc1 Yc0 YG)by(now rewrite Same).
assert(Tag:memory s node<>panSem.Word(n2w 0)).
{ intro T;rewrite Same in Miss;exact(YdwX root start s t node _ M At Nd T Miss Run). }
assert(Keep:forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~YwV live kinds a ->memory z a=memory en a).
{ apply(YdwY en z hp live kinds node rv Me);try assumption;rewrite Same;assumption. }
exists ptr,len,next;split;[reflexivity|split;[unfold Yn;now rewrite G|split;[lia|split]]].
+unfold Yb6;rewrite G;destruct Lay as(St&Pad&A&P&H1&H2).
split;[|split;[|auto]].
*rewrite(YbN _ _(YbK(strlit "keccak_st")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)en z _(proj1 Me)Fill);exact St.
*rewrite(YbN _ _(YbK(strlit "keccak_pad")12)(Yh guestFn__node_rlp_fill)ltac:(vm_compute;reflexivity)en z _(proj1 Me)Fill);exact Pad.
+intros a A B C;rewrite Mem,(Keep a A B C),Same;reflexivity.
Qed.
End QaqK.
Module QaqL.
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
Import Qam QN QT QU QaD Qbb QfL Qax.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY Qad QaIk.
Import Qae Qcr QJ Qan.
Import Parameters.
Import Qzz QaYy QaM QaOM Qbw QaN QXo QaI.
Theorem Ydwa {F}(s t:state 64 F)a node dst len ret:code s=Yi ->Yb6 s Yc1 Yc0 YG ->Ya s(strlit "node")node ->Ya s(strlit "h")dst ->eval s(RField 1(Var Local(strlit "r")))=Some(ValWord len) ->a<>(node+n2w 24)%w ->w2n YG<=w2n a ->w2n a+8<=w2n dst ->w2n dst+32<=dimword 64 ->evaluate(publish_root_digest,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Node Dst Len AwayNode S Base Fit E.
change(evaluate(Seq(discard "keccak256"[RField 0(Var Local(strlit "r"));RField 1(Var Local(strlit "r"));Var Local(strlit "h")]) (Seq(panLang.Store(increment(strlit "node")(n2w 24))(Var Local(strlit "h")))(panLang.Return(Var Local(strlit "h")))),s)=(Some(panSem.Return ret),t))in E.
lazymatch type of E with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl E)as(u&Hash&Tail)end.
pose proof(Yig _ _ _ _ Hash)as Lu.
assert(Nu:Ya u(strlit "node")node)by(unfold Ya;rewrite Lu;exact Node).
assert(Du:Ya u(strlit "h")dst)by(unfold Ya;rewrite Lu;exact Dst).
destruct(YcV _ _ _ _ _ _ Tail)as(v&Store&Done).
destruct(YbQ u v _(Var Local(strlit "h"))_ dst(Ybg u _ _ _ Nu)Du Store)as(_&W&Away).
destruct(Ybm _ _ _ _ Store)as(Lv&Gv).
assert(Dv:eval v(Var Local(strlit "h"))=Some(ValWord dst))by(cbn[eval];rewrite Lv;exact Du).
destruct(Yml v t _ _ _ Dv Done)as[-> ->].
change(memory v a=memory s a);rewrite Away by exact AwayNode.
exact(YbnI s u(RField 0(Var Local(strlit "r")))(RField 1(Var Local(strlit "r")))(Var Local(strlit "h"))_ _ dst len a C St Pad Dst Len As Ap ltac:(lia)ltac:(lia)ltac:(lia)Fit Hash).
Qed.
Theorem Ydwb {F}(s t:state 64 F)a node hp ptr len ret:code s=Yi ->Yb6 s Yc1 Yc0 YG ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "node")node ->FLOOKUP(locals s)(strlit "r")=Some(panSem.RStruct[ValWord ptr;ValWord len]) ->a<>(node+n2w 24)%w ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->evaluate(allocate_root_digest,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros C(St&Pad&As&Ap&Rs&Rp)Hp Bound Node Pair AwayNode S Base E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&rv&z&fin& [= <-] &L&Alloc&Tail& ->).
change(lookup_code(code s)(strlit "alloc")[ValWord(n2w 32)]=Some(pc,(ls,rt)))in L;rewrite C in L.
destruct(Yeb _ _ _ _ _ _ _ _ Yez L)as(arg& [= <-] &A& ->).
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cz;pose proof(proj1(evaluate_invariants _ _ _ _ Alloc))as Dz.
destruct(YdX(set_locals ls(dec_clock s))z _ _ C A Alloc)as(p&Gp&Room&Limit& -> &Mem&Glob).
change(Yn s p)in Gp;unfold Yn in Gp,Hp;rewrite Hp in Gp;injection Gp as<-.
specialize(Room Bound);change(w2n hp+32<=w2n(Yab hp(n2w 32)))in Room.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Scratch:Yb6 en Yc1 Yc0 YG).
{ split;[change(FLOOKUP(globals z)(strlit "keccak_st")=Some(ValWord Yc1));rewrite Glob,FLOOKUP_UPDATE;exact St|split;[change(FLOOKUP(globals z)(strlit "keccak_pad")=Some(ValWord Yc0));rewrite Glob,FLOOKUP_UPDATE;exact Pad|auto]]. }
assert(Nd:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Node).
assert(Len:eval en(RField 1(Var Local(strlit "r")))=Some(ValWord len))by(unfold en;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE,Pair;reflexivity).
pose proof(Ydwa en fin a node hp len ret(eq_trans Cz C)Scratch Nd eq_refl Len AwayNode S Base ltac:(pose proof(w2n_lt Yy);lia)Tail)as K.
change(memory fin a=memory s a);rewrite K;change(memory z a=memory s a);rewrite Mem;reflexivity.
Qed.
End QaqL.
Module QaqM.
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
Import QN QT QU QQ Qbb Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIk.
Import Qcr Qar QJ Qan.
Import Parameters.
Import Qzz QEI QWl QaOL QaM Qaf QJP QaqK QaqL QaSk.
Theorem Ydwc {F}(root:prog 64)(start s t:state 64 F)hp live kinds node ret:mapped start ->reached root start YcVs s ->YZ s ->YLJ s hp live kinds ->live node ->Ya s(strlit "node")node ->Yb6 s Yc1 Yc0 YG ->evaluate(YcVs,s)=(Some(panSem.Return ret),t) ->forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~YwV live kinds a ->memory t a=memory s a.
Proof.
intros M At Arena Pool In Nd Layout E.
destruct(YrI _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&val&z&last&Args&Look&Enter&Run&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Nd in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(YJ _ _(proj1 M)_ _ At),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(N:Ya en(strlit "node")node)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdwZ root start en z hp live kinds node val M Enter Arena Pool In N Layout Run)as(ptr&len&next& -> &Hp&Grow&Scratch&First).
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(Na:Ya after(strlit "node")node)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd).
intros a Lo Hi Apart.
assert(Away:a<>(node+n2w 24)%w).
{ intros ->;apply Apart;exists node;split;[exact In|].
pose proof Pool as(_&Blocks&_);pose proof(proj1 Blocks node In);pose proof(YkJ(kinds node)).
rewrite Yo;pose proof(w2n_lt hp);lia. }
change(memory last a=memory en a).
rewrite(Ydwb after last a node next ptr len ret(YJ _ _(proj1 M)_ _ Site)Scratch Hp(proj2 Grow)Na eq_refl Away Lo ltac:(lia)Tail).
exact(First a Lo Hi Apart).
Qed.
End QaqM.
Module QaqN.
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
Import QN QT QU QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIk.
Import Qcr Qar QJ Qan.
Import Parameters.
Import Qzz QEI QWl QaOL QBz QaM QaqM Qtj.
Theorem Ydwd {F}root(start s t:state 64 F)hp live kinds node ret:mapped start ->reached root start(Yh guestFn_node_hash)s ->YZ s ->YLJ s hp live kinds ->live node ->Ya s(strlit "node")node ->Yb6 s Yc1 Yc0 YG ->evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~YwV live kinds a ->memory t a=memory s a.
Proof.
intros M At Arena Pool In Nd Lay E a A B C.
destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ At E)as(v&last&Read&_&Site&Run& ->).
destruct(memory s(node+n2w 24)%w)as[cached]eqn:Cell;pose proof(Yxc s node 24 cached v Nd Cell Read)as ->.
lazymatch type of Run with evaluate(Seq ?p ?q,?st)=_=>set(en:=st)in*;set(test:=p)in*end.
assert(K:Ya en(strlit "cached")cached)by reflexivity.
destruct(decide(cached=n2w 0))as[->|Nonzero].
- assert(Skip:evaluate(test,en)=(None,en))by(unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity).
assert(Next:reached root start YcVs en)by(eapply reached_child;[exact Site|apply seq_right_run;exact Skip]).
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Skip in Run.
exact(Ydwc root start en last hp live kinds node ret M Next Arena Pool In ltac:(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nd)Lay Run a A B C).
- assert(Bd:bool_decide(cached=n2w 0)=false)by(destruct(bool_decide _)eqn:V;[apply bool_decide_spec in V;contradiction|reflexivity]).
assert(Done:evaluate(test,en)=(Some(panSem.Return(ValWord cached)),empty_locals en)).
{ unfold test;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;cbn[ValWord asm.word_cmp];rewrite Bd;cbn;rewrite evaluate_eqn;cbn[evaluate_body eval];rewrite K;reflexivity. }
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,Done in Run;injection Run as _<-;reflexivity.
Qed.
End QaqN.
Module QaqO.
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
Import QN QT QQ Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIk.
Import QJ.
Import Parameters.
Import Qzz QaSW.
Import QaS Qda Qbr ProtectedGlobal.
Definition Ydwe:=YqW(YqW YceP(strlit "_node_rlp_fill")) (strlit "node_rlp").
Local Example digest_floor_check:arena_check Ydwe(Yh guestFn_node_hash)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydwf {F}(s t:state 64 F)low ret:mapped s ->YaK low(globals s) ->evaluate(Yh guestFn_node_hash,s)=(Some(panSem.Return ret),t) ->YaK low(globals t).
Proof.
intros M A R;assert(Env:@YsZ(YaK low)F Ydwe).
{ unfold Ydwe;apply YDq;[apply YsV|];apply YDq;[apply YsV|apply YceR]. }
exact(Ypr _(YsV low)_ Env _ digest_floor_check s t _ M A R Logic.I).
Qed.
End QaqO.
Module QaqP.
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
Import QT QN QQ Qac QU QEI QWl Qar Qcr Qan QaS QaqG QaqN QaqO.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem Ydwg {F}(s t:state 64 F)h hp node dst live kinds floor(keep:word 64->Prop)ret:mapped s ->YZ s ->YLJ s hp live kinds ->(node=n2w 0 \/live node) ->Ya s(strlit "m")h ->memory s h=Word node ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->Yb6 s Yc1 Yc0 YG ->YaK floor(globals s) -> (forall a,keep a ->(w2n a+8<=w2n dst \/w2n dst+32<=w2n a) /\w2n YG<=w2n a/\w2n a+8<=w2n hp/\~YwV live kinds a) ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->YaK floor(globals t) /\forall a,keep a ->memory t a=memory s a.
Proof.
intros M Arena Pool Live Handle Root Out Fit Lay Alloc Sep E.
refine(YdwV s t dst ret(fun u=>YaK floor(globals u) /\forall a,keep a ->memory u a=memory s a) (proj1 M)Out Fit _ _(conj Alloc(fun _ _=>eq_refl))E).
- intros before after Words G _ _(A&Old);split;[now rewrite G|intros a K;rewrite Words by exact(proj1(Sep a K));exact(Old a K)].
- intros en fin value handle root At Hm R NZ N Same Run _.
unfold Ya in Handle,Hm;rewrite Handle in Hm;injection Hm as<-;rewrite Root in R;injection R as<-.
destruct Live as[Z|In];[contradiction|].
assert(Me:mapped en)by(exact(path_mapped _ _ _ _ M At)).
split.
+apply(Ydwf en fin floor value Me);[rewrite Same;exact Alloc|exact Run].
+intros a K;destruct(Sep a K)as(_&A&B&C).
rewrite(Ydwd(Yh guestFn_mpt_root)s en fin hp live kinds node value M At ltac:(rewrite Same;exact Arena)ltac:(rewrite Same;exact Pool)In N ltac:(rewrite Same;exact Lay)Run a A B C),Same;reflexivity.
Qed.
End QaqP.
Module QaqQ.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QaP Qau Qa8.
Open Scope N_scope.
Import Qanl SiteTracker QJ QfO.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation rootbody:=(Yh guestFn_mpt_root).
Local Example root_lookup:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(rootbody,One)) /\YeY(strlit "mpt_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
End QaqQ.
Module QaqR.
Import Base Classical.
Import words alignment.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QT QN QJ Qav Qcr Qan QG QQ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbp QlY Qcr Qe9 QtW QlJ QiP Qci Qai Qar Qc7 QfT.
Local Definition Ydwh(p:prog 64):=match p with|Dec k _(panLang.Load _ _) (Seq(If _ _ _) (DecCall _ _ name _ _))=>bool_decide(k=strlit "root" /\name=strlit "node_hash") |_=>false end.
Example early_root_exclusion:forallb(YaF Ydwh YKO)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ydwi {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site Ydwh YKO a=true ->Ydwh p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaU _ _ early_root_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem Ydwj {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->Ydwh p=true ->reached QG.entry_call s p u ->Yb6 u Yc1 Yc0 YG.
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(Ydwi YgB _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(Ydwi Ynl _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(Ydwi YnR _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(Y94 entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Local Example root_arena_exclusions:forallb(YaF Ydwh YmW)(functions guestAst)=true/\ forallb(YaF Ydwh YjX)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ydwk {F}(start s:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start(Yh guestFn_mpt_root)s ->YZ s/\Yb6 s Yc1 Yc0 YG.
Proof.
intros M B U P R;split;[|exact(Ydwj start s(Yh guestFn_mpt_root)M B eq_refl R)].
destruct root_arena_exclusions as(A&I).
refine(Yli Ydwh start s(Yh guestFn_mpt_root)0 A I eq_refl eq_refl _ _ _ M B U P eq_refl R(N.le_0_l _)).
- vm_compute;reflexivity.
- intros tag;destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QaqR.
Module QaqS.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QaP Qau Qa8.
Open Scope N_scope.
Import Qanl SiteTracker QJ QfO.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation rootbody:=(Yh guestFn_mpt_root).
Local Example root_lookup:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(rootbody,One)) /\YeY(strlit "mpt_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QaqQ Qani Qanj.
End QaqS.
Module QaqT.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QaP Qau Qa8.
Open Scope N_scope.
Import Qanl SiteTracker QJ QfO.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation rootbody:=(Yh guestFn_mpt_root).
Local Example root_lookup:FLOOKUP Yi(strlit "mpt_root")=Some([(strlit "m",One);(strlit "out",One)],(rootbody,One)) /\YeY(strlit "mpt_root")=true.
Proof. vm_compute;split;reflexivity. Qed.
Import QaqQ Qani Qanj.
Import Parameters.
Import QcF QaqS.
End QaqT.
Module QaqU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qama Qam1 Qalz QJ SiteTracker QQ QG QN QT Qey Qab QaZ QeL QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qamb QapW QapX QapP QapT Qapa QanJ Qi7 Qanj Qb7 Qai Qan Qd1 QyI QbJ QEu Qape Qaph QanM Qau QaJ Qapi Qapj Qapk Qang QalI Qxm Qae Qaoq Qand QalT Qad Qalv QcN QaK Qac.
Theorem Ydwl {F}(start en caller:state 64 F) (cache roots upper ws:word 64)lo hi protect ls rt:mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->(forall key,List.In key YAY ->Yiq start key) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n upper<=w2n cache ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en cache ->w2n cache<=w2n Yy ->w2n ws+8<=w2n cache ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yod start en ws lo hi -> (forall s,lreach replay en account_tail s ->Ya s(strlit "cache")cache) ->Ya caller(strlit "new_roots")roots -> (forall out,FLOOKUP(globals(YcJ start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->YgK out<=w2n cache) ->w2n cache<=w2n roots -> (forall ptr,FLOOKUP(globals(YcJ start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) -> (forall x,lreach replay en YdqF x ->clock caller<clock x ->exists row,Ya x(strlit "sw")(Yq row) /\Ybi x cache row/\Yau row=20) -> (forall st,lreach replay en Y64 st ->clock caller<clock st ->YqV en ws hi st/\YAo cache roots protect st) ->lreach replay en Ydvr caller ->QJ.entry_call caller(strlit "mpt_root")[Var Local(strlit "state_mpt");Var Local(strlit "out")](Yh guestFn_mpt_root)ls rt ->let body:=set_locals ls(dec_clock caller)in exists h hp out root live kinds,Ya body(strlit "m")h/\Ynf body h hp out root(n2w 1)live kinds/\ (forall n,live n ->w2n upper<=w2n n) /\forall row,YaR body hp row ->(Yq row=cache \/Ya caller(strlit "new_roots")(Yq row)) ->forall w,YC7 body h hp root(n2w 1)live kinds w ->YEK hp row w.
Proof.
intros M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Roots Scratch Order Nib Items History At Enter body.
destruct(Ydvs en caller At)as(s&Visit&Path&Mark).
pose proof(Yay _ _ _ _(Yaa _ _ _ _ Path))as Time.
destruct(YdvW start en s cache roots upper ws lo hi protect M B P S En U Floor Space Hp Lim Fit Hi Ws Layout Visit(fun st Make Prior=>History st Make ltac:(lia)))as(h&out&Handle&Hash&Graph).
pose proof(Ydvq start en s caller cache roots upper h out(n2w 1)_ M B Sites Constants P S En Visit Handle(Cache s Visit)(Scratch out Hash)Order ltac:(lia)Nib Items Graph Path Mark)as Done.
assert(H:Ya caller(strlit "state_mpt")h)by(unfold Ya;rewrite(Yjq _ _ _ _ _(proj2 ProofBatch0064.Qamb.account_checked)Path);exact Handle).
destruct(Ydvt en caller cache roots upper h out _ ls rt(path_mapped _ _ _ _ M En)At eq_refl Roots H Done Enter)as(hp&root&live&kinds&Arg&G&Ns&Away).
exists h,hp,out,root,live,kinds;exact(conj Arg(conj G(conj Ns Away))).
Qed.
End QaqU.
Module QaqV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qama Qam1 Qalz QJ SiteTracker QQ QG Qaq QN QT Qab QaZ QeL Qcf QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qamb QapW QapX QapP QapT Qapa QanJ Qi7 Qanj Qb7 Qai Qan Qd1 QyI QbJ QEu Qape Qaph QanM Qau Qapi Qapj Qapk Qang QalI Qxm Qae Qaoq Qand QalT Qad Qalv QcN QaK QaqF QaqB Qamn Qaml Qaps QaqT QaqU QqD.
Local Definition root_call(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_root")|_=>false end.
Local Example root_sites:List.filter root_call(subs replay)=[QaqB.digest;Ydvr].
Proof. vm_compute;reflexivity. Qed.
Import Qac.
Theorem Ydwm {F}(start en caller:state 64 F) (cache roots upper ws:word 64)lo hi protect p args ls rt:mapped start ->base_addr start=n2w sourceBase ->Yg7 start ->(forall key,List.In key YAY ->Yiq start key) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n upper<=w2n cache ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en cache ->w2n cache<=w2n Yy ->w2n ws+8<=w2n cache ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yod start en ws lo hi -> (forall s,lreach replay en account_tail s ->Ya s(strlit "cache")cache) ->Ya caller(strlit "new_roots")roots -> (forall out,FLOOKUP(globals(YcJ start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->YgK out<=w2n cache) ->w2n cache<=w2n roots -> (forall ptr,FLOOKUP(globals(YcJ start))(strlit "mpt_nib_scratch")=Some(ValWord ptr) ->w2n ptr+64<=w2n cache) -> (forall x,lreach replay en YdqF x ->clock caller<clock x ->exists row,Ya x(strlit "sw")(Yq row) /\Ybi x cache row/\Yau row=20) -> (forall st,lreach replay en Y64 st ->clock caller<clock st ->YqV en ws hi st/\YAo cache roots protect st) -> (forall st,lreach replay en Y6P st ->clock caller<clock st ->YqV en ws hi st/\YAo cache roots protect st) ->lreach replay en p caller ->YN p(strlit "mpt_root")args ->QJ.entry_call caller(strlit "mpt_root")args(Yh guestFn_mpt_root)ls rt ->let body:=set_locals ls(dec_clock caller)in exists h hp out root sec live kinds,Ya body(strlit "m")h/\Ynf body h hp out root sec live kinds/\ (forall n,live n ->w2n upper<=w2n n) /\forall row,YaR body hp row ->(Yq row=cache \/Ya caller(strlit "new_roots")(Yq row)) ->forall w,YC7 body h hp root sec live kinds w ->YEK hp row w.
Proof.
intros M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Roots Scratch Order Nib Items History Storage At Here Enter body.
assert(Mark:root_call p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
assert(In:List.In p(List.filter root_call(subs replay)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Mark]).
rewrite root_sites in In;destruct In as[<-|[<-|[]]];destruct Here as(_& <-).
- destruct(YdwU start en caller ws cache lo hi cache roots upper protect U ltac:(lia)ltac:(lia)M B P S Sites En Floor Space Hp Lim Fit Hi Ws Layout At Storage)as(h&hp&out&root&live&kinds&H&G&Ns&Away).
pose proof(Ydb _ _ _ _(proj1(path_mapped _ _ _ _ M En))At)as C.
destruct(Ydv caller _ _ _ ls rt _ _ _ 0%nat _ _ C Enter Qapk.root_decl eq_refl eq_refl)as(w&_&Ev&Arg).
change(Ya caller(strlit "mpt")w)in Ev;unfold Ya in Ev,H;rewrite H in Ev;injection Ev as<-.
exists h,hp,out,root,(n2w 1),live,kinds;split;[exact Arg|split;[exact G|split;[exact Ns|]]].
intros row Row Cases x In;apply(Away row(proj1(YiL body caller hp row eq_refl Row)));[destruct Cases as[Eq|Local];[auto|right;unfold Ya in Local,Roots;rewrite Roots in Local;now injection Local]|exact In].
- destruct(Ydwl start en caller cache roots upper ws lo hi protect ls rt M B Sites Constants P S En U Floor Space Hp Lim Fit Hi Ws Layout Cache Roots Scratch Order Nib Items History At Enter)as(h&hp&out&root&live&kinds&Arg&G&Ns&Away);exists h,hp,out,root,(n2w 1),live,kinds;exact(conj Arg(conj G(conj Ns Away))).
Qed.
End QaqV.
Module QaqW.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ QU QT Qae QEI Qar Qcr Qan QaS QaqP Qap8 Qand Qao3 QalT QalR QaP QcN Qfk Qaoq Qau Qat Qa8.
Open Scope N_scope.
Theorem Ydwn {F}(s t:state 64 F)h hp out root sec live kinds row fence dst ret:mapped s ->YZ s ->Ynf s h hp out root sec live kinds ->Ya s(strlit "m")h ->Ya s(strlit "out")dst ->w2n dst+32<=dimword 64 ->Yb6 s Yc1 Yc0 YG ->YaK(w2n fence)(globals s) ->YaR s fence row ->w2n YG<=w2n(Yq row) -> (forall x,YC7 s h hp root sec live kinds x ->YEK hp row x) -> (forall b n a,YV row b n ->YC b n a ->w2n a+8<=w2n dst \/w2n dst+32<=w2n a) ->evaluate(Yh guestFn_mpt_root,s)=(Some(panSem.Return ret),t) ->YaK(w2n fence)(globals t) /\YaR t fence row.
Proof.
intros M Arena Graph H Out Fit Lay Alloc Row Low Apart Outside E.
destruct Graph as(Hp&_&_&_&_&_&Blocks&Floor& (Data&_) & (Root&_) &Live&_).
assert(Pool:YLJ s hp live kinds)by(apply YdiF;exact(conj Hp(conj Blocks(conj Floor Data)))).
pose proof Alloc as(top&Top&Bound&_);unfold Yn in Hp;rewrite Hp in Top;injection Top as<-.
set(keep:=fun a=>exists b n,YV row b n/\YC b n a).
destruct(Ydwg s t h hp root dst live kinds(w2n fence)keep ret M Arena Pool Live H Root Out Fit Lay Alloc ltac:(intros a(b&n&Seg&Cell);destruct(YdsF s fence row b n a(proj1 Row)Seg Cell);split;[exact(Outside b n a Seg Cell)|split;[lia|split;[lia|exact(Ydux s h hp root sec live kinds row b n a Blocks Apart Seg Cell)]]])E)as(Final&Words).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&Byte&_).
split;[exact Final|apply(YeU s t fence row Row D Byte)].
intros b n a Seg Cell;apply Words;exists b,n;auto.
Qed.
End QaqW.
Module QaqX.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ QU QT Qae QEI Qar Qcr Qan QaS QaqP Qand QalT QalR QaP QcN Qaoq Qau Qa8.
Open Scope N_scope.
Import QaqW Qang QaoP Qanh Qaom SiteTracker Qaq QJ Qac.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QaoZ Qal6 Qanj QaqQ Qanl Qani QaqS QqD QanR QalI QaoR Qad.
Theorem Ydwo {F}(en gate caller t:state 64 F)cache roots upper external hi bound p args ls rt ret:mapped en ->Ya en(strlit "out")external ->w2n external+32<=w2n cache ->w2n cache<=w2n roots ->YPS en(strlit "out")32(w2n upper) ->YaK(w2n upper)(globals en) ->w2n YG<=hi ->hi<=w2n cache ->lreach replay en YpI gate ->Ya gate(strlit "new_roots")roots ->lreach YpI gate p caller ->YN p(strlit "mpt_root")args ->QJ.entry_call caller(strlit "mpt_root")args(Yh guestFn_mpt_root)ls rt ->let body:=set_locals ls(dec_clock caller)in evaluate(Yh guestFn_mpt_root,body)=(Some(panSem.Return ret),t) -> (forall q st,lreach YpI gate q st ->clock t<clock st ->YAo cache roots(YGQ cache)st) ->YZ body ->Yb6 body Yc1 Yc0 YG -> (exists h hp scratch root sec live kinds,Ya body(strlit "m")h/\Ynf body h hp scratch root sec live kinds/\ (forall n,live n ->w2n upper<=w2n n) /\forall row,YaR body hp row ->(Yq row=cache \/Ya caller(strlit "new_roots")(Yq row)) ->forall x,YC7 body h hp root sec live kinds x ->YEK hp row x) ->YHd cache roots(YGQ cache)bound caller ->YqV en upper hi caller ->YHd cache roots(YGQ cache)bound t/\YqV en upper hi t.
Proof.
intros M External Gap Order Placed Init Low Floor Begin Roots At Here Enter body Run Prior Arena Layout(h&hp&scratch&root&sec&live&kinds&Handle&Graph&Nodes&Cells) (Alloc&a&b&A&B&X&Y&R&Q&Apart&P) (Reg&Old).
pose proof(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ Begin At)as Full.
assert(Ms:mapped body)by exact(path_mapped _ _ _ _ M(Yaa _ _ _ _ Full)).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock caller-1)in Time.
destruct(YduM en gate caller cache roots external(YGQ cache)(clock t)p args(Yh guestFn_mpt_root)ls rt M External Gap Order Begin At Here Enter ltac:(lia)Prior)as(dst&_&Out&Fit&Away).
destruct Alloc as(top&Pt&Grow&Cap);pose proof(proj1 Graph)as Hg;unfold Yn in Hg;change(FLOOKUP(globals caller)(strlit "heap_ptr")=Some(ValWord hp))in Hg;rewrite Hg in Pt;injection Pt as<-.
split.
- assert(Keep:forall row,YaR caller bound row ->(Yq row=cache \/Yq row=roots) ->YaK(w2n bound)(globals t) /\YaR t bound row).
{ intros row Row Tag;pose proof(YiL caller body bound row eq_refl Row)as Rb.
eapply(Ydwn body t h hp scratch root sec live kinds row bound dst ret Ms Arena Graph Handle Out Fit Layout ltac:(exists hp;exact(conj Hg(conj Grow Cap)))Rb ltac:(destruct Tag as[->| ->];lia)).
- apply(Cells _(Ydfk body bound hp row Rb Grow));destruct Tag as[E|E];[auto|right;rewrite E;exact(YdrL gate caller roots p Roots At)].
- exact(fun base n w=>Away bound row base n w(proj1 Row)Tag).
- exact Run. }
destruct(Keep a R(or_introl A))as(Next&First);pose proof(proj2(Keep b Q(or_intror B)))as Second.
split;[exact Next|exists a,b;repeat first[assumption|split]].
- destruct(YdrY en caller(w2n upper)p args(proj1 M)Init Placed Full Here)as(addr&ex&Field&Addr&Fresh&Extent).
destruct(Ydv caller _ _ _ ls rt _ _ _ 1%nat _ ex(proj1 Ms)Enter(proj1 QaqQ.root_lookup)eq_refl Field)as(actual&_&Ev&Local).
rewrite Addr in Ev;injection Ev as<-;unfold Ya in Out,Local;rewrite Out in Local;injection Local as<-.
destruct Graph as(_&_&_&_&_&_&Blocks&Fd& (Data&_) & (Root&_) &Live&_).
assert(Pool:YLJ body hp live kinds)by(apply YdiF;exact(conj Hg(conj Blocks(conj Fd Data)))).
pose proof Reg as(top&Hreg&Bound&_);rewrite Hg in Hreg;injection Hreg as<-.
destruct(Ydwg body t h hp root dst live kinds(w2n upper)(fun a=>hi<=w2n a/\w2n a+8<=w2n upper)ret Ms Arena Pool Live Handle Root Out ltac:(pose proof(w2n_lt Yy);lia)Layout Reg ltac:(intros w(L&U);split;[left;lia|split;[lia|split;[lia|intros(n&In&Offset);specialize(Nodes n In);lia]]])Run)as(Next&W).
split;[exact Next|intros w L U;rewrite(W w(conj L U));exact(Old w L U)].
Qed.
End QaqX.
Module QaqY.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QU QQ Qad QN QT Qae Qaf Qab.
Import Parameters.
Import QalG QanL QanM QalI QanJ Qane Qau QaK Qac QY QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qang Qani Qanh Qanj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoK QaoM QaoQ QaoP QeL.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QaoR Qapl Qapp Qaq7 Qxm Qamn Qaps Qamc Qamb Qam1 Qamk Qalz QaoZ Qai Qan Qd1 QbJ QyI Qb7 QEu QaqV QaqX Qaom QaqR QanR Qapk Qak QcF.
Theorem Ydwp {F}(start en copied gate caller last:state 64 F)cache roots upper bs row storage ws lo hi bound external p args pc ls rt ret:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YAY ->Yiq start key) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Yg7 start ->reached QG.entry_call start replay en ->Yn en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->Ybi en cache row ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yao en bs 72(Yq row) ->w2n bs+40<=w2n cache ->Yao en bs 32(Yq storage) ->w2n upper<=w2n cache ->Ybi en upper storage ->Yau storage=20 ->Yod start en ws lo hi ->hi<=w2n(Yq storage) ->hi<=w2n ws ->w2n ws<=w2n upper ->w2n ws+8<=w2n cache ->w2n YG<=lo ->w2n YG+16<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->lchild replay en YBV copied ->lchild YBV copied YpI gate ->Ya copied(strlit "cache")cache ->Ya gate(strlit "new_roots")roots ->w2n cache<=w2n roots ->Ya en(strlit "out")external ->w2n external+32<=w2n cache ->YPS en(strlit "out")32(w2n upper) ->lreach YpI gate p caller ->YN p(strlit "mpt_root")args ->QJ.entry_call caller(strlit "mpt_root")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),last) -> (forall q st,lreach YpI gate q st ->clock last<clock st ->YdtJ en cache roots upper hi st) ->YHd cache roots(YGQ cache)bound caller ->YqV en upper hi caller ->YHd cache roots(YGQ cache)bound last/\YqV en upper hi last.
Proof.
intros M B Constants P S Sites En Hp Al Lim Row Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws Copy New Cache Roots Order External Gap Placed At Here Enter Run History Tables Reg.
pose proof(lrs _ _ _ _ _ _(lr0 _ _)Copy)as First;pose proof(lrs _ _ _ _ _ _(lr0 _ _)New)as Second.
pose proof(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ First(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ Second At))as All.
assert(Time:clock last<clock caller)by(pose proof Enter as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[set_locals dec_clock set_clock clock]in*;lia).
assert(Prior:forall q st,q<>replay ->q<>YBV ->lreach replay en q st ->clock last<clock st ->YdtJ en cache roots upper hi st).
{ intros q st D1 D2 Path T;exact(History q st(Ydt0 en copied gate st q Copy New D1 D2 Path)T). }
pose proof Layout as(Sp&_&_&Nib&Hash&_).
assert(Below:forall out,FLOOKUP(globals(YcJ start))(strlit "mpt_hash_scratch")=Some(ValWord out) ->YgK out<=hi)by(intros out H;specialize(Hash out H);unfold YgK;lia).
assert(Items:forall x,lreach replay en YdqF x ->clock caller<clock x ->exists r,Ya x(strlit "sw")(Yq r) /\Ybi x cache r/\Yau r=20).
{ intros x Item When;destruct(Prior YdqF x ltac:(discriminate)ltac:(discriminate)Item ltac:(lia))as(_&Words).
destruct(Ydt5 en x cache upper bs row storage hi _(path_mapped _ _ _ _ M En)Hp Al Lim Row Bs Slot Fit Sw Upper Ready Floor(or_introl eq_refl)Item Words)as(Local&Data).
exists storage;exact(conj Local(conj Data Width)). }
assert(Constructor:forall x,lreach replay en Y64 x ->clock caller<clock x ->YqV en ws hi x/\YAo cache roots(YGQ cache)x).
{ intros x Make When;destruct(Prior Y64 x ltac:(discriminate)ltac:(discriminate)Make ltac:(lia))as(Pair& (top&Htop&Grow&Cap) &Words).
split;[split;[exists top;split;[exact Htop|lia]|intros w L U;exact(Words w L ltac:(lia))]|exact Pair]. }
assert(Storage:forall x,lreach replay en Y6P x ->clock caller<clock x ->YqV en ws hi x/\YAo cache roots(YGQ cache)x).
{ intros x Make When;destruct(Prior Y6P x ltac:(discriminate)ltac:(discriminate)Make ltac:(lia))as(Pair& (top&Htop&Grow&Cap) &Words).
split;[split;[exists top;split;[exact Htop|lia]|intros w L U;exact(Words w L ltac:(lia))]|exact Pair]. }
pose proof(reached_trans _ _ _ _ _ _ En(Yaa _ _ _ _ All))as Actual.
pose proof(YJ _ _(proj1 M)_ _ Actual)as C;pose proof Enter as(vs&_&Lookup&_).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Qapk.root_decl Lookup)as ->.
pose proof(YbD _ _ _ _ _ _ _ _ _ Actual Here Enter)as Act.
destruct(Ydwk start _ M B P S Act)as(Arena&Lay).
pose proof(Ydwm start en caller cache roots upper ws lo hi(YGQ cache)p args ls rt M B Sites Constants P S En Upper Low Sspace Hp Lim Space Hi Ws Layout(fun s Path=>YdgM copied s cache account_tail Cache(Ydsz _ _ _ _ _ en copied s account_tail Copy ltac:(discriminate)Path)) (YdrL gate caller roots p Roots At) (fun out H=>N.le_trans _ hi(w2n cache) (Below out H)ltac:(lia))Order(fun ptr H=>N.le_trans _ hi(w2n cache) (Nib ptr H)ltac:(lia))Items Constructor Storage All Here Enter)as Graph.
exact(Ydwo en gate caller last cache roots upper external hi bound p args ls rt ret(path_mapped _ _ _ _ M En)External Gap Order Placed ltac:(exists cache;exact(conj Hp(conj Upper Lim)))Sp ltac:(lia)(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ First Second)Roots At Here Enter Run(fun q st R T=>proj1(History q st R T))Arena Lay Graph Tables Reg).
Qed.
End QaqY.
Module QaqZ.
Import Qey.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qab.
Import Parameters.
Import QanL QanM QalN QalM QanJ Qane Qau Qac QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qani Qanj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoY Qaml QaoZ Qaoa.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qaob QaoO.
Theorem Ydwq {F}(en u:state 64 F)cache roots protect buf cut:mapped en ->lreach replay en Yup u ->Ya u(strlit "vbuf")buf ->w2n buf+96<=w2n Yy ->YHd cache roots protect buf u -> (forall p args,YN p(strlit "mpt_set")args ->forall st pc ls rt ret t,lreach Yup u p st ->YHd cache roots protect buf st ->QJ.entry_call st(strlit "mpt_set")args pc ls rt ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return ret),t) ->cut<=clock t ->YHd cache roots protect buf t) ->forall q caller,lreach Yup u q caller ->cut<=clock caller ->YHd cache roots protect buf caller.
Proof.
intros M Loop Buf Room Init Trie.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Loop))as Mu.
set(P:=fun st:state 64 F=>cut<=clock st ->YHd cache roots protect buf st).
apply(Ydt9 Yup u P Ydtq ProofBatch0065.Qaob.checked_storage_calls);[intros a b E Time Before Active;exact(Ydtn _ _ _ _ a b E(Before ltac:(lia)))| |intros _;exact Init].
intros p f args Family Here s pc ls rt ret t At Before Enter Run Time;pose proof(evaluate_clock _ _ _ _ Run)as Le;cbn[set_locals dec_clock clock set_clock]in Le;pose proof(Before ltac:(lia))as Own.
pose proof(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ Loop At)as Route.
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ Route))as Ms.
destruct(Ydgq f)eqn:Read.
{ destruct Enter as(vs&_&Lookup&_);rewrite(proj1 Ms)in Lookup;apply(Ydtn _ _ _ _ s t); [exact(ProofBatch0063.QalN.Ydgt f Read vs pc ls rt Lookup(set_locals ls(dec_clock s))t _(proj1 Ms)Run)|exact Own]. }
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
destruct(Ydtf f)eqn:Encoder.
{ assert(HereBuf:Ya s(strlit "vbuf")buf).
{ unfold Ya;rewrite(Yjq(strlit "vbuf")Yup u p s(proj1(proj2(proj2 ProofBatch0064.Qaml.pass_checked)))At);exact Buf. }
destruct(Ydth en s t buf p f args pc ls rt ret M Route Encoder Here HereBuf Room Enter Run)as(G&Old).
apply(Ydtm _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old]. }
unfold Ydtq in Family;rewrite Read,Encoder in Family;cbn in Family.
repeat rewrite orb_true_iff in Family.
destruct Family as[[A|C]|T];apply bool_decide_spec in A||apply bool_decide_spec in C||apply bool_decide_spec in T;subst f.
- destruct Enter as(vs&_&Lookup&_);rewrite(proj1 Ms)in Lookup.
destruct(proj1 Own)as(hp&H&Bound&Lim).
destruct(Ydgn s t(strlit "alloc")vs pc ls rt hp ret ltac:(vm_compute;reflexivity)Ms H Lim Lookup Run)as((top&Ptr&Grow&Limit) &Words).
apply(Ydtm _ _ _ _ s t Own);[exists top;split;[exact Ptr|split;lia]|exact D|exact Byte|intros a Fit;apply Words;lia].
- destruct(Ydtp u s t buf p args pc ls rt ret Mu(proj1 Init)At Here Enter Run)as(G&Old).
apply(Ydtm _ _ _ _ s t Own);[rewrite G;exact(proj1 Own)|exact D|exact Byte|exact Old].
- exact(Trie p args Here s pc ls rt ret t At Own Enter Run Time).
Qed.
End QaqZ.
Module Qaqa.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qae Qaf Qab.
Import Parameters.
Import QanL QanM QanJ Qane Qau QqD QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qang Qani Qanh Qanj QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoY QaoZ Qaob Qaml Qamn Qaoc Qaly QaJ Qank Qey.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QaqZ.
Theorem Ydwr {F}(en u caller t:state 64 F)cache roots protect p f args pc ls rt ret:mapped en ->lreach replay en YpI u ->lreach YpI u p caller ->Ydtf f=true ->YN p f args ->QJ.entry_call caller f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) -> (forall q prior,lreach YpI u q prior ->clock t<clock prior ->YAo cache roots protect prior) -> (forall fence q args,YN q(strlit "mpt_set")args ->forall st callee vars result val last,lreach YpI u q st ->YHd cache roots protect fence st ->QJ.entry_call st(strlit "mpt_set")args callee vars result ->evaluate(callee,set_locals vars(dec_clock st))=(Some(panSem.Return val),last) ->clock caller<=clock last ->YHd cache roots protect fence last) ->YAo cache roots protect t.
Proof.
intros M Begin At Encoder Here Enter Run History Trie.
pose proof(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ Begin At)as Route.
assert(Mark:YdrO p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];exact Encoder. }
destruct(Ydtu u caller p At Mark)as(s&a&als&art&val&mid&Parent&Alloc&Returns&Visit&Tail).
pose proof(YJ _ _(proj1 M)_ _(Yaa _ _ _ _(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ Begin Parent)))as Cs.
pose proof Alloc as(_&_&_&Nz).
assert(Lt:clock t<clock s).
{ pose proof(Yay _ _ _ _(Yaa _ _ _ _ Tail));pose proof(evaluate_clock _ _ _ _ Returns);pose proof(evaluate_clock _ _ _ _ Run);cbn[clock set_clock dec_clock set_var set_locals]in*;lia. }
pose proof(History _ s Parent Lt)as Own.
destruct(Ydv s _ _ a als art _ _ _ 0%nat _ _ Cs Alloc ProofBatch0064.Qaly.alloc_decl eq_refl eq_refl)as(n& -> &Eq&Narg).
change(Some(ValWord(n2w 96))=Some(ValWord n))in Eq;injection Eq as<-.
destruct(YdX(set_locals als(dec_clock s))mid _ val Cs Narg Returns)as(hp&Ptr&Grow&Limit& -> &Mem&Glob).
change(Yn s hp)in Ptr.
set(beg:=set_var(strlit "pass")(ValWord(n2w 0))(set_var(strlit "vbuf")(ValWord hp)(set_locals(locals s)mid)))in*.
pose proof(Ydtj cache roots protect hp s Ptr Own)as Before.
destruct(proj1 Before)as(old&H&_&Lim);unfold Yn in Ptr;rewrite Ptr in H;injection H as<-.
pose proof(Grow Lim)as Room;change(w2n(n2w 96:word 64))with 96 in Room.
assert(Hp:YaK(w2n hp)(globals beg)).
{ exists(Yab hp(n2w 96));split;[change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord(Yab hp(n2w 96))));rewrite Glob,FLOOKUP_UPDATE;reflexivity|split;lia]. }
destruct(evaluate_invariants _ _ _ _ Returns)as(D&_&Byte&_).
assert(Init:YHd cache roots protect hp beg)by(exact(Ydtm _ _ _ _ s beg Before Hp D Byte(fun w _=>f_equal(fun m=>m w)Mem))).
assert(Buf:Ya beg(strlit "vbuf")hp)by(unfold beg,Ya;cbn[set_var locals set_locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Tables:YHd cache roots protect hp caller).
{ eapply(Ydwq en beg cache roots protect hp(clock caller)M(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ Begin Visit)Buf ltac:(lia)Init);[|exact Tail|apply N.le_refl].
intros q as0 Call st b ls0 rt0 r z Path Current In Exec Time;exact(Trie hp q as0 Call st b ls0 rt0 r z(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ Visit Path)Current In Exec Time). }
assert(Local:Ya caller(strlit "vbuf")hp)by(unfold Ya;rewrite(Yjq(strlit "vbuf")Yup beg p caller(proj1(proj2(proj2 ProofBatch0064.Qaml.pass_checked)))Tail);exact Buf).
destruct(Ydth en caller t hp p f args pc ls rt ret M Route Encoder Here Local ltac:(lia)Enter Run)as(G&W).
destruct(evaluate_invariants _ _ _ _ Run)as(D2&_&B2&_).
apply(Ydtk _ _ _ hp).
apply(Ydtm _ _ _ _ caller t Tables);[rewrite G;exact(proj1 Tables)|exact D2|exact B2|exact W].
Qed.
End Qaqa.
Module Qaqb.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaL QU QQ Qad QN QT Qae Qab.
Import Parameters.
Import QalG QanL QanM QalN QalM QalI QanJ Qane QcN Qau QaK Qac QY QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qani Qanh Qanj QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoR QaoK Qaoo Qaoe Qaoi Qao0 QaoP QaoW Qaof Qanb Qxm QyI QbJ Qai Qan QaoO Qaj.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qey Qaod QaoY QaoZ Qaq9 QaqY Qaqa Qb7 QanR.
Theorem Ydws {F}(start en fin caller:state 64 F)cache upper bs row storage ws lo hi q outcome external:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YAY ->Yiq start key) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start replay en ->evaluate(replay,en)=(outcome,fin) ->Yn en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->YaR en cache row ->Yau row=20 ->FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->Yao en bs 72(Yq row) ->w2n bs+40<=w2n cache ->Yao en bs 32(Yq storage) ->w2n upper<=w2n cache ->Ybi en upper storage ->Yau storage=20 ->Yod start en ws lo hi ->hi<=w2n(Yq storage) ->hi<=w2n upper ->Yg7 start ->hi<=w2n ws ->w2n ws<=w2n upper ->w2n ws+8<=w2n cache ->w2n YG<=lo ->w2n YG+16<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Ya en(strlit "out")external ->w2n external+32<=w2n cache ->YPS en(strlit "out")32(w2n upper) ->q<>replay ->q<>YBV ->lreach replay en q caller ->exists roots,Ya caller(strlit "new_roots")roots/\YdtJ en cache roots upper hi caller.
Proof.
intros M B Constants P S En Whole H Al Lim Row Size Bs Slot Fit Sw Upper Ready Width Layout Floor Early Sites Hi Older Space Low Sspace Ws External Gap Placed D1 D2 At.
pose proof(path_mapped _ _ _ _ M En)as Me.
destruct(YdrM en caller cache row bs q Me H Al Lim Row Size Bs Slot D1 D2 At)as(copied&gate&roots&Copy&New&Cache&Roots&Order&Mg&Init&Tail).
destruct(Ydt3 en copied gate Copy New)as(E1&E2).
pose proof(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ Copy New)as Begin.
pose proof Layout as(Sponge&_&_&Nibble&_).
assert(Enough:112<=hi)by(change(w2n YG)with 2701132496 in Sponge;lia).
assert(Alloc:YaK(w2n upper)(globals en))by(exists cache;exact(conj H(conj Upper Lim))).
pose proof(YdrB false start en fin upper hi 0 outcome M B Constants P S En Whole(N.le_0_l _)Sponge Nibble Early Alloc)as Opt.
exists roots;split.
{ unfold Ya;rewrite(Yjq(strlit "new_roots")YpI gate q caller ltac:(vm_compute;reflexivity)Tail);exact Roots. }
refine(YdtA YpI gate(YdtJ en cache roots upper hi)Ydga(proj1 ProofBatch0065.QaoP.pair_sites_checked)_ _ _ q caller Tail).
- intros a b Frame(Tables&Old);split;[exact(Yds5 _ _ _ a b Frame Tables)|].
exact(Ydgb en a b upper hi(f_equal(@Yx F)Frame)Old).
- intros p f args Family Here s pc ls rt ret t Site Own Enter Run History.
destruct(bool_decide(f=strlit "htab_set"))eqn:IsSet.
{ apply bool_decide_spec in IsSet;subst f.
exact(YdtK start en copied gate cache roots upper bs row storage hi p args M B En H Al Lim(proj1 Row)Bs Slot Fit Sw Upper Ready Width ltac:(lia)ltac:(lia)Floor E1 E2 Cache Roots Order Here s pc ls rt ret t Site Own Enter Run History). }
pose proof(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ Begin Site)as All.
pose proof(reached_trans _ _ _ _ _ _ En(Yaa _ _ _ _ All))as Actual.
pose proof(path_mapped _ _ _ _ M Actual)as Ms.
assert(StepTime:clock t<clock s)by(pose proof Enter as(vs&_&_&Tick);pose proof(evaluate_clock _ _ _ _ Run);cbn[set_locals dec_clock clock set_clock]in*;lia).
assert(Setter:forall x final fence q operands callee vars result val,lreach YpI gate q x ->YN q(strlit "mpt_set")operands ->QJ.entry_call x(strlit "mpt_set")operands callee vars result ->evaluate(callee,set_locals vars(dec_clock x))=(Some(panSem.Return val),final) ->clock t<=clock final ->YHd cache roots(YGQ cache)fence x ->YqV en upper hi x ->YHd cache roots(YGQ cache)fence final/\YqV en upper hi final).
{ intros x final fence q0 operands callee vars result val Visit Call In Body Time Cur I.
exact(YdwM start en copied gate x final cache roots upper bs row storage ws lo hi fence q0 operands callee vars result val M B Constants P S Sites En H Al Lim(proj1 Row)Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws E1 E2 Cache Roots ltac:(lia)Visit Call In Body(fun v z V T=>History v z V ltac:(lia))Cur I). }
destruct Own as(Tables&Old).
destruct(bool_decide(f=strlit "mpt_set"))eqn:IsTrie.
{ apply bool_decide_spec in IsTrie;subst f;pose proof Tables as(hp&a&b&Ptr&_).
destruct(Setter s t hp p args pc ls rt ret Site Here Enter Run(N.le_refl _) (Ydtj _ _ _ hp s Ptr Tables)Old)as(Updated&I).
exact(conj(Ydtk _ _ _ hp t Updated)I). }
destruct(bool_decide(f=strlit "mpt_root"))eqn:IsRoot.
{ apply bool_decide_spec in IsRoot;subst f;pose proof Tables as(hp&a&b&Ptr&_).
destruct(Ydwp start en copied gate s t cache roots upper bs row storage ws lo hi hp external p args pc ls rt ret M B Constants P S Sites En H Al Lim(proj1 Row)Bs Slot Fit Sw Upper Ready Width Layout Floor Hi Older Space Low Sspace Ws E1 E2 Cache Roots ltac:(lia)External Gap Placed Site Here Enter Run History(Ydtj _ _ _ hp s Ptr Tables)Old)as(Updated&I).
exact(conj(Ydtk _ _ _ hp t Updated)I). }
split.
+destruct(Ydtf f)eqn:Enc.
{ apply(Ydwr en gate s t cache roots(YGQ cache)p f args pc ls rt ret Me Begin Site Enc Here Enter Run(fun q x V Time=>proj1(History q x V Time))).
intros fence q0 operands Call x callee vars result val final Visit Cur In Body Bound.
assert(Time:clock t<clock x)by(pose proof(evaluate_clock _ _ _ _ Body);cbn[set_locals dec_clock clock set_clock]in*;lia).
exact(proj1(Setter x final fence q0 operands callee vars result val Visit Call In Body ltac:(lia)Cur(proj2(History q0 x Visit Time)))). }
destruct(Ydgq f)eqn:Read.
{ destruct Enter as(vs&_&Lookup&_);rewrite(proj1 Ms)in Lookup.
exact(Yds5 _ _ _ s t(ProofBatch0063.QalN.Ydgt f Read vs pc ls rt Lookup(set_locals ls(dec_clock s))t _(proj1 Ms)Run)Tables). }
destruct(Ydgk f)eqn:Allocates;[exact(Yds6 s t cache roots _ f args pc ls rt ret Ms Allocates Tables Enter Run)|].
refine(YdtW start en gate cache roots ws lo hi M B Constants P S En Layout ltac:(lia)Begin Order p f args _ _ Here s pc ls rt ret t Site Tables Enter Run(fun q x V Lt=>proj1(History q x V Lt))).
{ unfold YdtU,Ydtf in*;cbn[List.map existsb]in*;repeat rewrite Bool.orb_false_iff in*;intuition congruence. }
unfold YdtB;rewrite Family,Read,Allocates,IsSet;reflexivity.
+refine(Ydu1 start en fin ws lo hi upper 0 outcome p f args M B P S En Whole(N.le_0_l _)ltac:(lia)Layout Early Alloc Opt Family Here _ s pc ls rt _ t All Old Enter Run Logic.I).
intro Writer;exfalso.
unfold Ydty in Writer;apply existsb_exists in Writer as(n&In&E);apply bool_decide_spec in E;subst f;cbn[List.map]in In.
destruct In as[<-|[<-|[<-|[]]]];[discriminate IsSet|discriminate IsTrie|discriminate IsRoot].
- split;[exact Init|].
destruct(YduP en copied gate cache hi Me H Lim E1 E2)as((top&Ptr&Grow&Cap) &Words).
split;[exists top;split;[exact Ptr|lia]|intros w Lower End;apply Words;lia].
Qed.
End Qaqb.
Module Qaqc.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qae Qab.
Import Parameters.
Import QalG QanL QanM QalI QanJ Qane Qau Qac QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qani Qanh Qanj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaoR QaoM Qaoi QyI QbJ Qai QfM.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QaoP QaoZ Qani QanR Qanr Qaqb Qaq9 QaqY QaoK Qaon Qb7 QfO QdK.
Theorem Ydwt {F}(start en:state 64 F)cache upper bs storage ws lo hi:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YAY ->Yiq start key) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Yg7 start ->reached QG.entry_call start replay en ->Yn en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->Ya en(strlit "out")upper ->YPS en(strlit "out")32(w2n upper) ->w2n upper+32<=w2n cache ->Y5c start en upper ws lo hi bs storage ->YduA en cache/\Ydu9 en cache/\ forall p f args,Ydu8 f ->YN p f args ->YhW replay en(YqV en ws hi)p f args.
Proof.
intros M B Constants P S Sites En H Al Cap External Placed Gap(_&Low&Sp&Hi&Older&Ws&Layout&Bs&BsFit& (top&row&Hp&Slot&Row&Size) &Sw&Ready&Width&Floor).
unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
destruct(evaluate(replay,en))as[res fin]eqn:Whole.
pose proof(path_mapped _ _ _ _ M En)as Me.
assert(All:forall q caller,q<>replay ->q<>YBV ->lreach replay en q caller ->exists r,Ya caller(strlit "new_roots")r/\YdtJ en cache r upper hi caller).
{ intros q caller D E Path;exact(Ydws start en fin caller cache upper bs row storage ws lo hi q res upper M B Constants P S En Whole H Al Cap Row Size Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor ltac:(lia)Sites Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws External Gap Placed D E Path). }
split.
- exists bs,row;split;[exact Row|split;[exact Size|split;[exact Bs|split;[exact Slot|]]]].
intros p x Item At;destruct(All p x ltac:(destruct Item as[->| ->];discriminate)ltac:(destruct Item as[->| ->];discriminate)At)as(r&_&_&Interval).
destruct(Ydt5 en x cache upper bs row storage hi p Me H Al Cap(proj1 Row)Bs Slot ltac:(lia)Sw ltac:(lia)Ready Floor Item At Interval)as(Local&Data).
exists storage;exact(conj Local(conj Data Width)).
- assert(Call:forall p f args caller pc ls rt ret t fence,Ydu8 f ->YN p f args ->lreach replay en p caller ->QJ.entry_call caller f args pc ls rt ->evaluate(pc,set_locals ls(dec_clock caller))=(Some(panSem.Return ret),t) ->exists roots,Ya caller(strlit "new_roots")roots/\ (YHd cache roots(YGQ cache)fence caller ->YHd cache roots(YGQ cache)fence t) /\YqV en upper hi t).
{ intros p f args caller pc ls rt ret t fence Name Here At Enter Run.
assert(D1:p<>replay)by(intros ->;destruct Name as[->| ->];discriminate(proj1 Here)).
assert(D2:p<>YBV)by(intros ->;destruct Name as[->| ->];discriminate(proj1 Here)).
destruct(YdrM en caller cache row bs p Me H Al Cap Row Size Bs Slot D1 D2 At)as(copied&gate&roots&Copy&New&Cache&Roots&Order&_&_&Tail).
destruct(Ydt3 en copied gate Copy New)as(E1&E2);pose proof(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ Copy New)as Begin.
assert(Every:forall q st,lreach YpI gate q st ->YdtJ en cache roots upper hi st).
{ intros q st V;destruct(YduN gate st q V)as(D&E).
destruct(All q st D E(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ Begin V))as(r&Actual&Own).
pose proof(YdrL gate st roots q Roots V)as R;unfold Ya in R,Actual;rewrite R in Actual;injection Actual as<-;exact Own. }
destruct(Every _ _ Tail)as(Pair&Reg).
assert(Keep:forall b,YHd cache roots(YGQ cache)b caller ->YHd cache roots(YGQ cache)b t/\YqV en upper hi t).
{ intros b Tables;destruct Name as[->| ->].
- exact(YdwM start en copied gate caller t cache roots upper bs row storage ws lo hi b p args pc ls rt ret M B Constants P S Sites En H Al Cap(proj1 Row)Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws E1 E2 Cache Roots ltac:(lia)Tail Here Enter Run(fun q st V _=>Every q st V)Tables Reg).
- exact(Ydwp start en copied gate caller t cache roots upper bs row storage ws lo hi b upper p args pc ls rt ret M B Constants P S Sites En H Al Cap(proj1 Row)Bs Slot ltac:(lia)Sw ltac:(lia)Ready Width Layout Floor Hi ltac:(lia)ltac:(lia)Low ltac:(lia)Ws E1 E2 Cache Roots ltac:(lia)External Gap Placed Tail Here Enter Run(fun q st V _=>Every q st V)Tables Reg). }
exists roots;split;[exact(YdrL gate caller roots p Roots Tail)|split;[intro Tables;exact(proj1(Keep fence Tables))|]].
pose proof Pair as(hp&a&b&Ptr&_);exact(proj2(Keep hp(Ydtj _ _ _ hp caller Ptr Pair))). }
split.
+intros gate roots p f args Begin Roots Name Here b caller pc ls rt ret t At Tables Enter Run.
destruct(Call p f args caller pc ls rt ret t b Name Here(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ Begin At)Enter Run)as(r&Actual&Keep&_).
pose proof(YdrL gate caller roots p Roots At)as R;unfold Ya in R,Actual;rewrite R in Actual;injection Actual as<-;exact(Keep Tables).
+intros p f args Name Here caller pc ls rt status t At Reg Enter Run Flow.
assert(Quiet:YeY f=true)by(destruct Name as[->| ->];vm_compute;reflexivity).
destruct(YcN caller t f args pc ls rt status(Ydb _ _ _ _(proj1 Me)At)Quiet Enter Run Flow)as(ret& ->).
destruct(Call p f args caller pc ls rt ret t upper Name Here At Enter Run)as(r&_&_& (hp&Pt&Grow&Limit) &Words).
split;[exists hp;split;[exact Pt|lia]|intros w L U;exact(Words w L ltac:(lia))].
Qed.
End Qaqc.
Module Qaqd.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qae Qaf Qab.
Import Parameters.
Import QanL QanM QanJ Qane QamZ QcN Qau QY QG QJ SiteTracker Qcf.
Open Scope N_scope.
Import Qani Qanj Qw3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QapZ QapO Qap1 Qaoy Qama Qam1 Qap2 Qamb Qamc Qalz Qey Qalv QcN QEu Qw3 QkC QeL.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem Ydwu {F}(start en s t:state 64 F)cache h out sec addr buf len xs:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en(Ydmj addr buf len xs)s ->List.nth_error xs 4=Some(Var Local buf) ->YgK out<=w2n cache ->Ydue s cache h out sec(OutsideInterval(YgK out)(w2n h)(w2n h+16)) ->Ya s(strlit "state_mpt")h ->buf<>len ->buf<>strlit "state_mpt" ->len<>strlit "state_mpt" ->evaluate(Ydmj addr buf len xs,s)=(None,t) ->Ydue t cache h out sec(OutsideInterval(YgK out)(w2n h)(w2n h+16)).
Proof.
intros M B En At Operand Early(hp&row&root&live&kinds&Addr&Size&Row&G&Paths&Apart)Handle Diff Bh Lh Run.
destruct(ProofBatch0064.Qama.Ydmk _ _ _ _ _ _ _ Run)as(a&als&art&ptr&mid&last&Alloc&Returns&E1&EncRun& ->).
destruct(ProofBatch0064.Qama.Ydmk _ _ _ _ _ _ _ EncRun)as(b&bls&brt&rv&z&endstate&Encode&Enc&E2&SetRun& ->).
pose proof(reached_trans _ _ _ _ _ _ En(Yaa _ _ _ _ At))as Actual.
destruct account_alloc_checked as(W&I&Init).
destruct(YCH Y63 W I Init eq_refl eq_refl start s(Ydmj addr buf len xs)M B eq_refl Actual)as(top&Ptr&_&Lim&Al).
pose proof(proj1 G)as Hp;unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-.
set(region:=OutsideInterval(YgK out)(w2n h)(w2n h+16)).
destruct(YdvP s mid z cache h hp out root sec row live kinds region buf a als art ptr xs b bls brt rv(YJ _ _(proj1 M)_ _ Actual)Lim Al Addr Size Row G Paths Apart ltac:(unfold YgK in Early;lia)Alloc Returns Operand Encode Enc)as(PtrVal&Ready&Graph&Zone&Sep&bytes&Width&Ret&Value).
pose proof(lrs _ _ _ _ _ _(lrs _ _ _ _ _ _ At E1)E2)as Site.
lazymatch type of Site with lreach _ _ _ ?state=>set(caller:=state)in*end.
assert(Args:Ya caller(strlit "state_mpt")h/\Ya caller buf hp/\Ya caller len(n2w bytes)).
{ unfold caller,Ya;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;rewrite PtrVal,Ret;repeat destruct(decide _);intuition congruence. }
destruct Args as(Ah&Ap&An).
apply(Ydul endstate);[reflexivity|].
exact(Ydve start caller endstate cache h(Yab hp(n2w 128))out root sec row live kinds addr buf len hp bytes M B(reached_trans _ _ _ _ _ _ En(Yaa _ _ _ _ Site))Ah Ap An Width Value Addr Size(YiL z caller _ _ eq_refl Ready)Graph Zone Sep Early SetRun).
Qed.
Theorem Ydwv {F}(start en u:state 64 F)cache h out sec:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start replay en ->lreach replay en Y9q u ->YgK out<=w2n cache ->Ya u(strlit "state_mpt")h ->forall p,Y63 p=true ->YS6 Y9q u(fun st=>Ydue st cache h out sec(OutsideInterval(YgK out)(w2n h)(w2n h+16)))p.
Proof.
intros M B En Loop Early Handle p Alloc s t At Prior Run.
assert(In:List.In p(List.filter Y63(subs Y9q)))by(apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|exact Alloc]).
let one:=eval vm_compute in(List.filter Y63(subs Y9q))in change(List.In p one)in In.
destruct In as[<-|[]].
assert(H:Ya s(strlit "state_mpt")h)by(unfold Ya;rewrite(Yjq(strlit "state_mpt")Y9q u _ s ltac:(vm_compute;reflexivity)At);exact Handle).
eapply(Ydwu start en s t);[exact M|exact B|exact En|exact(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ Loop At)|reflexivity|exact Early|exact Prior|exact H|discriminate|discriminate|discriminate|exact Run].
Qed.
End Qaqd.
Module Qaqe.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qae Qaf Qab.
Import Parameters.
Import QanL QanM QalI QanJ Qane Qau QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qani Qanj QaS.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QapS Qap1 Qamb Qamc Qaoy Qxm Qaow Qan Qd1 Qai Qalv QEu QfM Qaoi Qaoe Qaog QyI QbJ.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Theorem Ydww {F}(start en s:state 64 F)cache ws lo hi:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YAY ->Yiq start key) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->w2n ws+8<=w2n cache ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yod start en ws lo hi ->YduA en cache ->Ydu9 en cache -> (forall p f args,Ydu8 f ->YN p f args ->YhW replay en(YqV en ws hi)p f args) ->lreach replay en account_tail s ->exists h out,Ya s(strlit "state_mpt")h/\Ya s(strlit "cache")cache/\ FLOOKUP(globals(YcJ start))(strlit "mpt_hash_scratch")=Some(ValWord out) /\ Ydue s cache h out(n2w 1)(OutsideInterval(YgK out)(w2n h)(w2n h+16)).
Proof.
intros M B Constants P S Outer Floor Space H Al Lim Fit Hi Ws Layout Source Tables Trie Visit.
destruct(YdvU en s Visit)as(caller&Earlier&Edge).
pose proof(YduB start en ws cache lo hi M B Constants P S Outer H Al Lim Hi ltac:(lia)Layout Source Tables Trie)as Writers.
assert(A:YaK(w2n ws)(globals en))by(exists cache;unfold Yn in H;split;[exact H|lia]).
destruct(evaluate(replay,en))as[res fin]eqn:Whole.
pose proof(proj1 Layout)as Room;change(w2n YG)with 2701132496 in Room.
pose proof(Ydu5 start en fin ws lo hi 0 res M B Constants P S Outer Whole(N.le_0_l _)ltac:(lia)Layout Hi A Writers)as Calls.
let args:=eval vm_compute in(match Y64 with DecCall _ _ _ a _=>a|_=>[]end)in pose proof(Ydgd en caller ws hi Y64 args(YJ _ _(proj1 M)_ _ Outer)A Calls(Yaa _ _ _ _ Earlier)(conj eq_refl eq_refl))as Reg.
destruct Source as(bs&row&Row&Size&Bs&Slot&Items).
destruct(Ydtx start en caller cache row bs ws lo hi Y64 M B Constants P S Outer H Al Lim Row Size Bs Slot Layout ltac:(lia)Items Tables ltac:(discriminate)ltac:(discriminate)Earlier)as(roots&Cache&Roots&Wide&Pair).
let args:=eval vm_compute in(match Y64 with DecCall _ _ _ a _=>a|_=>[]end)in change(lchild(DecCall(strlit "state_mpt")One(strlit "mpt_from_witness")args account_tail)caller account_tail s)in Edge;inversion Edge;subst;match goal with Enter:QJ.entry_call caller _ _ ?pc ?ls ?rt,Run:evaluate(_,_)=(Some(panSem.Return ?ret),?t) |- _=>destruct(Yduf start en caller t cache roots(YGQ cache)Y64 args pc ls rt ret ws cache lo hi M B P S Outer Floor Space H Lim Fit Hi Ws Layout Reg Pair(Yaa _ _ _ _ Earlier)(conj eq_refl eq_refl)Enter Run)as(h&out& -> &Hash&Own)end.
exists h,out;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split]; [unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cache|split;[exact Hash|apply(Ydul u);[reflexivity|exact Own]]].
Qed.
End Qaqe.
Module Qaqf.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qae Qab.
Import Parameters.
Import QanL QanM QalI QanJ Qane QamZ Qau QaK QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qani Qanj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QapS Qap1 Qamb Qamc Qxm Qaow Qan Qai Qalv QEu QfM Qaoi Qaoe QyI QbJ Qaqd Qap5 Qap4 Qama Qap2 Qand Qaoq Qaoy Qey Qaqe.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QalT.
Theorem Ydwx {F}(start en s caller:state 64 F)cache ws lo hi h out:mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YAY ->Yiq start key) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start replay en ->w2n YG<=lo ->w2n YG+16<=w2n ws ->Yn en cache ->aligned 3 cache ->w2n cache<=w2n Yy ->w2n ws+8<=w2n cache ->hi<=w2n ws ->FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) ->Yod start en ws lo hi ->YduA en cache ->Ydu9 en cache -> (forall p f args,Ydu8 f ->YN p f args ->YhW replay en(YqV en ws hi)p f args) ->lreach replay en account_tail s ->Ya s(strlit "state_mpt")h ->lreach account_tail s YZe caller ->YQd caller h out(n2w 1) ->exists hp root live kinds row,Ya caller(strlit "cache")(Yq row) /\ Ynf caller h hp out root(n2w 1)live kinds/\ Yhq caller(w2n hp)(OutsideInterval(YgK out)(w2n h)(w2n h+16))live kinds/\ Ybi caller hp row/\forall a,YC7 caller h hp root(n2w 1)live kinds a ->YEK hp row a.
Proof.
intros M B Constants P S En Floor Space Hp Al Lim Fit Hi Ws Layout Source Tables Trie Tail H Site Prev.
destruct(Ydww start en s cache ws lo hi M B Constants P S En Floor Space Hp Al Lim Fit Hi Ws Layout Source Tables Trie Tail)as(handle&buf&Handle&Cache&Hash&Init).
unfold Ya in Handle;rewrite H in Handle;injection Handle as<-.
destruct Layout as(Low&_&_&Nibs&HashRoom&_).
assert(Early:YgK buf<=w2n cache)by(specialize(HashRoom buf Hash);unfold YgK;lia).
destruct Source as(bs&table&Ready&Size&Bsp&Slot&Items).
assert(Block:forall u,lreach account_tail s Y9q u ->forall p,Qalz.Y63 p=true ->YS6 Y9q u(fun st=>Ydue st cache h buf(n2w 1)(OutsideInterval(YgK buf)(w2n h)(w2n h+16)))p).
{ intros u Loop;apply(Ydwv start en u cache h buf(n2w 1)M B En(ProofBatch0065.Qanj.YNK _ _ _ _ _ _ Tail Loop)Early).
unfold Ya;rewrite(Yjq(strlit "state_mpt")account_tail s Y9q u ltac:(vm_compute;reflexivity)Loop);exact H. }
destruct(Ydut start en s caller cache h buf(n2w 1)M B Constants P S En Tail Cache ltac:(lia)ltac:(intros ptr Found;pose proof(Nibs ptr Found);lia)Items Init Block Site)as(top&root&live&kinds&row&Tab&G&Paths&Row&Apart).
destruct Prev as(prior&r&ns&ks&Prev&_).
pose proof(proj1(proj2 G))as Hash1;pose proof(proj1(proj2 Prev))as Hash2;rewrite Hash2 in Hash1;injection Hash1 as<-.
exists top,root,live,kinds,row;exact(conj Tab(conj G(conj Paths(conj Row Apart)))).
Qed.
End Qaqf.
Module Qaqg.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ Qad QN QT Qae Qab.
Import Parameters.
Import QanL QanM QalI QanJ Qane Qau QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qani Qanj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QapS Qap1 Qamb Qamc Qxm Qaoh Qaow Qan Qai Qalv QfM Qaoi Qaoe QyI QbJ Qaqd Qap5 Qap4 Qama Qaoy Qaqe Qaqf Qamx.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition Ydwy {F}(start:state 64 F):Prop:=forall en,reached QG.entry_call start replay en ->exists ws cache lo hi,w2n YG<=lo/\w2n YG+16<=hi/\Yn en cache/\aligned 3 cache/\w2n cache<=w2n Yy/\ w2n ws+8<=w2n cache/\hi<=w2n ws/\FLOOKUP(globals en)(strlit "ws")=Some(ValWord ws) /\Yod start en ws lo hi/\ YduA en cache/\Ydu9 en cache/\ forall p f args,Ydu8 f ->YN p f args ->YhW replay en(YqV en ws hi)p f args.
Theorem Ydwz {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YAY ->Yiq start key) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Ydwy start ->Ydu6 start/\Ydur start.
Proof.
intros M B Constants P S Facts;split.
- intros en At;destruct(Facts en At)as(ws&cache&lo&hi&Floor&Room&Hp&Al&Lim&Fit&Hi&Ws&Layout&Source&Tables&Trie).
exists ws,cache,lo,hi;split;[exact Floor|split;[exact Room|split;[exact Hp|split;[exact Lim|split;[exact Fit|split;[exact Hi|split;[exact Ws|split;[exact Layout|]]]]]]]].
exact(YduB start en ws cache lo hi M B Constants P S At Hp Al Lim Hi ltac:(lia)Layout Source Tables Trie).
- intros en s caller h out At Tail H Site Prev;destruct(Facts en At)as(ws&cache&lo&hi&Floor&Room&Hp&Al&Lim&Fit&Hi&Ws&Layout&Source&Tables&Trie).
exact(Ydwx start en s caller cache ws lo hi h out M B Constants P S At Floor ltac:(lia)Hp Al Lim Fit Hi Ws Layout Source Tables Trie Tail H Site Prev).
Qed.
End Qaqg.
Module Qaqh.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ Qad QN QT Qae Qab.
Import Parameters.
Import QanL QanM QanJ Qane Qau QY QG QJ SiteTracker.
Open Scope N_scope.
Import Qani Qanj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanl QanR QeL Qamm QQ Qanm Qann Qb8 Qanp QaM QdP Qano.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation system:=(Yh guestFn_process_unchecked_system_transaction).
Import Qanq Qans Qanr.
Import SourceSemantics.
Import Qah Qpg Qg6 Qao5 QaoJ Qk7 Qaw Qai.
Local Opaque guestAst.
Theorem Ydx0 {F}(start entry:state 64 F):mapped start ->reached QG.entry_call start replay entry -> (forall b sys,reached QG.entry_call start YaO b ->reached YaO b system sys ->Yjf start b) -> (forall b,reached QG.entry_call start YaO b ->YlE YaO b(Yjf start)Ydrf) ->exists ws lo hi bs storage upper cache,Yn entry cache/\aligned 3 cache/\w2n cache<=w2n Yy/\ Ya entry(strlit "out")upper/\YPS entry(strlit "out")32(w2n upper) /\w2n upper+32<=w2n cache/\Y5c start entry upper ws lo hi bs storage.
Proof.
intros M Visit Seed Calls.
assert(Assign:forall b,reached QG.entry_call start YaO b ->forall p,Ydrg p=true ->YdrZ YaO b(Yjf start)p).
{ intros b _ p;destruct p;try discriminate;destruct v;try discriminate;cbn[Ydrg];intro Key;apply bool_decide_spec in Key;subst.
intros s t r _ E _ Own.
apply(Yui start t(Yj t)eq_refl).
exact(YdsV start s t _ r E(Yui start(Yj s)s eq_refl Own)). }
destruct(Ydro start entry(Yjf start)M Visit(fun b sys At Path=>Yui start b(Yj b)eq_refl(Seed b sys At Path))Assign Calls)as(before&upper&Layout&H&Out&Hp&Mem&D&B&G&Grow&Cap).
destruct(proj1(Yui start(Yj before)before eq_refl Layout))as(top&ws&lo&hi&bs&storage&Old&Fields).
unfold Yn in H,Old;rewrite H in Old;injection Old as<-.
exact(Ydrp start before entry upper H Out Hp Mem D B G Grow Cap(ex_intro _ ws(ex_intro _ lo(ex_intro _ hi(ex_intro _ bs(ex_intro _ storage Fields)))))).
Qed.
Theorem Ydx1 input ctxt s0 k entry:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_compute_state_root)entry ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 -> (forall b,reached QG.entry_call start YaO b ->YlE YaO b(Yjf start)Y58) ->exists ws lo hi bs storage upper cache,Yn entry cache/\aligned 3 cache/\w2n cache<=w2n Yy/\ Ya entry(strlit "out")upper/\YPS entry(strlit "out")32(w2n upper) /\w2n upper+32<=w2n cache/\Y5c start entry upper ws lo hi bs storage.
Proof.
intros D start Visit U P Calls.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
assert(Seed:forall b sys,reached QG.entry_call start YaO b ->reached YaO b system sys ->Yjf start b).
{ intros b sys At First;destruct(Ydsy input ctxt s0 k sys 0 D(reached_trans _ _ _ _ _ _ At First)(N.le_0_l _)U P)as(b' &hp&ws&lo&hi&bs&storage&At' &_&H&Layout&O).
pose proof(Yfo start b b'(proj1 M)At At')as ->.
exact(YdsR start b' hp ws lo hi bs storage H Layout O). }
apply(Ydx0 start entry M Visit Seed).
exact(fun b At=>YdsY start b M(Yac _ _ _ D)U P At(Calls b At)).
Qed.
End Qaqh.
Module Qaqi.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qab.
Import Parameters.
Import QanL QanM QanJ Qane Qau QG Qaq QJ SiteTracker Qcf.
Open Scope N_scope.
Import Qani Qanj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QapS Qap1 Qamb Qamc Qaoh Qaow Qai Qalv Qaoi Qaoe QyI QbJ Qaqd Qap5 Qap4 Qama Qaoy Qey Qaqe Qaqf Qamx.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qaqg Qapj QapX QaqB QEI Qamn QalT QanN Qap4 Qaoy Qaqe Qamb Qama Qb7 Qane QalR.
Local Definition root_call(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mpt_root")|_=>false end.
Local Example root_sites:List.filter root_call(subs replay)=[QaqB.digest;Ydvr].
Proof. vm_compute;reflexivity. Qed.
Theorem Ydx2 {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YAY ->Yiq start key) ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->Yg7 start ->Ydwy start ->forall node h en site caller args,reached QG.entry_call start replay en ->lreach replay en site caller ->YN site(strlit "mpt_root")args -> ((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/ (args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) ->memory caller h=panSem.Word node ->node<>n2w 0 ->exists hp live kinds,YLJ caller hp live kinds/\live node.
Proof.
intros M B Constants P S Sites Entry node h en site caller args Outer At Here Case Cell NZ.
destruct(Ydwz start M B Constants P S Entry)as(Writers&Packets).
pose proof(Ydu7 start M B Constants P S Writers)as Registry.
assert(In:List.In site(List.filter root_call(subs replay))).
{ apply filter_In;split;[exact(lreach_sub _ _ _ _ At)|].
destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity. }
assert(Graph:YdiL caller h).
{ rewrite root_sites in In;destruct In as[<-|[<-|[]]];destruct Here as(_& <-).
- destruct Case as[(_&Local)|(Bad&_)];[|discriminate Bad].
destruct(YdwQ start en caller M B P S Sites Registry Outer At)as(g&hp&out&root&live&kinds&H&G).
unfold Ya in Local,H;rewrite H in Local;injection Local as<-.
exists hp,out,root,(n2w 1),live,kinds;exact G.
- destruct Case as[(Bad&_)|(_&Local)];[discriminate Bad|].
destruct(Ydvs en caller At)as(s&Visit&Path&Mark).
destruct(Entry en Outer)as(ws&cache&lo&hi&Floor&Space&Hp&Al&Lim&Fit&Hi&Ws&Layout&Source&Tables&Trie).
destruct(Ydww start en s cache ws lo hi M B Constants P S Outer Floor ltac:(lia)Hp Al Lim Fit Hi Ws Layout Source Tables Trie Visit)as(g&out&H&_&_&hp&row&root&live&kinds&_&_&_&G&Paths&_).
assert(Id:g=h)by(unfold Ya in Local,H;rewrite(Yjq _ _ _ _ _(proj2 ProofBatch0064.Qamb.account_checked)Path),H in Local;now injection Local);subst g.
destruct(Ydus start M B Constants P S Sites Packets en s h out Outer Visit H)as(Plain&Opt).
destruct(Ydms start en s h out(n2w 1)M B Outer Visit H Plain Opt)as(Atomic&Bind).
assert(Same:forall a b:state 64 F,Yj b=Yj a ->YQd a h out(n2w 1) ->YQd b h out(n2w 1)).
{ intros a b E;change(YQd(Yj a)h out(n2w 1) ->YQd(Yj b)h out(n2w 1));now rewrite E. }
assert(Init:YQd s h out(n2w 1))by(exists hp,root,live,kinds;auto).
destruct(Ydvc s caller _ _ Same Atomic Bind Init Path Mark)as(endhp&r&l&k&Graph&_).
exists endhp,out,r,(n2w 1),l,k;exact Graph. }
destruct Graph as(hp&out&root&sec&live&kinds&H&_&_&_&_&_&Blocks&Fd& (Data&_) & (Root&_) &Valid&_).
rewrite Cell in Root;injection Root as<-.
exists hp,live,kinds;split;[apply YdiF;exact(conj H(conj Blocks(conj Fd Data)))|destruct Valid;congruence].
Qed.
End Qaqi.
Module Qaqj.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import Qaqg Qap4 Qaoh QyI QbJ QanN QanC Qaq8 QQ Qb7 Q2n QcE.
Open Scope N_scope.
Theorem Ydx3 {F}(start:state 64 F):mapped start ->base_addr start=n2w sourceBase ->(forall key,List.In key YAY ->Yiq start key) ->Yg7 start ->Ydwy start ->YcIK start.
Proof.
intros M B Constants Driver Data.
destruct(Yf6 start M B(Yf7 _(proj1 M)Driver))as(P&S).
destruct(Ydwz start M B Constants P S Data)as(Entry&Packets).
pose proof(Ydu7 start M B Constants P S Entry)as Registry.
pose proof(Ydus start M B Constants P S Driver Packets)as Accounts.
exact(Ydpk start M B P S Registry(YdwL start M B Driver) (YdqM start M B P S Registry Accounts)).
Qed.
End Qaqj.
Module Qaqk.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQ QN QT Qab.
Import Parameters.
Import QanL QanM QanJ Qane Qau QG QJ SiteTracker.
Open Scope N_scope.
Import Qani Qanj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanl QeL Qamm QQ Qann Qb8 Qanp QaM QdP Qano.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation system:=(Yh guestFn_process_unchecked_system_transaction).
Import Qanq Qans.
Import SourceSemantics.
Import Qah Qpg Qg6 Qaw.
Local Opaque guestAst.
Import Qaqc Qaqg Qaqh Qb7 QyI QcE.
Theorem Ydx4 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start -> (forall b,reached QG.entry_call start YaO b ->YlE YaO b(Yjf start)Y58) ->Ydwy start.
Proof.
intros D start Sites Writers en En.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B;change(base_addr start=n2w sourceBase)in B.
destruct(Yf6 start M B(Yf7 _(proj1 M)Sites))as(P&S).
destruct(Ydx1 input ctxt s0 k en D En P S Writers)as(ws&lo&hi&bs&storage&upper&cache&Hp&Al&Cap&Out&Buf&Gap&Prepared).
pose proof Prepared as(_&Low&Sp&Hi&Older&Ws&Layout&_).
exists ws,cache,lo,hi;split;[exact Low|split;[exact Sp|split;[exact Hp|split;[exact Al|split;[exact Cap|split;[lia|split;[exact Hi|split;[exact Ws|split;[exact Layout|]]]]]]]]].
exact(Ydwt start en cache upper bs storage ws lo hi M B(YYt input ctxt s0 k D)P S Sites En Hp Al Cap Out Buf Gap Prepared).
Qed.
End Qaqk.
Module Qaql.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QN QT Qab.
Import Parameters.
Import QanL QanM QanJ Qane Qau QG Qaq QJ SiteTracker.
Open Scope N_scope.
Import Qani Qanj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qanl QeL Qamm QQ Qann Qb8 Qanp QaM QdP Qano.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Local Abbreviation system:=(Yh guestFn_process_unchecked_system_transaction).
Import Qanq Qans.
Import SourceSemantics.
Import Qah Qpg Qg6 Qaw.
Local Opaque guestAst.
Import Qaqc Qaqg Qaqh Qb7 QyI QcE Qaqi Qaqj Q2n QEI Qaqk.
Theorem Ydx5 input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg7 start -> (forall b,reached QG.entry_call start YaO b ->YlE YaO b(Yjf start)Y58) ->YcIK start/\forall node h en site caller args,reached QG.entry_call start replay en ->lreach replay en site caller ->YN site(strlit "mpt_root")args -> ((args=[Var Local(strlit "mpt");Var Local(strlit "root")] /\Ya caller(strlit "mpt")h) \/ (args=[Var Local(strlit "state_mpt");Var Local(strlit "out")] /\Ya caller(strlit "state_mpt")h)) ->memory caller h=panSem.Word node ->node<>n2w 0 ->exists hp live kinds,YLJ caller hp live kinds/\live node.
Proof.
intros D start Sites Writers.
pose proof(Ydx4 input ctxt s0 k D Sites Writers)as Entry.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yac _ _ _ D)as B;change(base_addr start=n2w sourceBase)in B.
destruct(Yf6 start M B(Yf7 _(proj1 M)Sites))as(P&S).
split;[exact(Ydx3 start M B(YYt input ctxt s0 k D)Sites Entry)|exact(Ydx2 start M B(YYt input ctxt s0 k D)P S Sites Entry)].
Qed.
End Qaql.
Module Qaqm.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qag Qck QbD Qdu Qab QJ Qaf QN QT QcF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ydx6:=keeps_key(strlit "cur_cont")Ynj.
Fixpoint open_callee(fuel:nat)f:bool:=if bool_decide(f=strlit "frame_open")then true else if Ynj f then true else match fuel with O=>false|S d=>match FLOOKUP Yi f with|Some(_, (b,_))=>Ye8 Ydx6(open_callee d)b|None=>false end end.
Definition Ydx7 {F} root(start:state 64 F)rec:=exists en t v,reached root start(Yh guestFn_frame_open)en/\ evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return v),t) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec).
Section Origins.
Context {F:Type}(root:prog 64)(start:state 64 F)(rec:word 64).
Hypothesis Code:code start=Yi.
Let P(s:state 64 F):=FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Ydx7 root start rec.
Local Lemma stable_origin q:Ydx6 q=true ->Yej root start P q.
Proof. intros Stable s r t At Prior Run Flow Cur;apply Prior;exact(eq_trans(eq_sym(Yap _ _(proj2 active_writer_table)(q,s)(YJ _ _ Code _ _ At)Stable r t Run))Cur). Qed.
End Origins.
Import extra.
End Qaqm.
Module Qaqn.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa9B Qag Qck Qex FrameIterationWork QN QT QJ Qab Qbd QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Ydx8 {F}(s z:state 64 F)(b:word 8)result:code s=Yi ->Ya s(strlit "op")(w2w b:word 64) ->YbN0(w2n b)=false ->evaluate(dispatcher,s)=(result,z) ->FLOOKUP(globals z)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof.
intros C Arg Ordinary Run.
destruct(YbN3 s(w2n b)(w2n_lt b)Arg)as(n&leaf&Route&Same& [Bad|(Keeps&_)]).
- congruence.
- rewrite Same in Run;exact(Yap _ _(proj2 active_writer_table)(leaf,s)C Keeps result z Run).
Qed.
End Qaqn.
Module Qrc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import panLang.
Import Ast.
Import QJ Qab QT QN QaA Qak QcG QU Q6b QfG.
Open Scope N_scope.
Import Parameters.
Import Qng QBa.
Import lemmas.
Local Opaque evaluate Yi.
Import QdE Qam.
Lemma Ydx9 {F}(s t:state 64 F)ret:FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord(n2w 0)) ->evaluate(Yd2E,s)=(Some(panSem.Return ret),t) ->t=empty_locals s.
Proof.
intros Sync Run;change(evaluate(Seq YEF(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
unfold YEF in Run;rewrite(evaluate_eqn(While _ _))in Run;cbn[evaluate_body]in Run.
change(Cmp Lower(Var Local(strlit "snap"))(Var Global(strlit "journal_n")))with journal_guard in*.
assert(Never:forall w,eval s journal_guard=Some(ValWord w) ->w=n2w 0).
{ intros w G;destruct(decide(w=n2w 0));[assumption|].
destruct(Yaps s w G n)as(snap&size&L&Q&Less).
unfold Ya in L;change(FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord size))in Q.
rewrite Sync in Q;injection Q as<-;rewrite w2n_n2w in Less;lia. }
destruct(eval s journal_guard)as[[[w]| |]|]eqn:G in Run;try discriminate Run.
rewrite(Never w G)in Run;change(evaluate(panLang.Return(Const(n2w 0)),s)=(Some(panSem.Return ret),t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[now injection Run|discriminate Run].
Qed.
Lemma YdxA {F}(s t:state 64 F)arg:code s=Yi ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord(n2w 0)) ->evaluate(Call(Some(None,None))(strlit "state_restore")[arg],s)=(None,t) ->Yj t=Yj s.
Proof.
intros C Size Call;destruct(YbM _ _ _ _ _ Call Logic.I)as(vs&b&ls&rt&rv&z&Args&L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "state_restore")=Some([(strlit "snap",One)],(Yd2E,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>assert(Same:z=empty_locals en)by(apply(Ydx9 en z rv);[exact(Size)|exact Body])end.
subst z;reflexivity.
Qed.
Lemma YdxB {F}(s t:state 64 F):code s=Yi ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord(n2w 0)) ->evaluate(QdE.epilogue_call,s)=(None,t) ->Yj t=Yj s.
Proof.
intros C Size Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&b&ls&rt&rv&z& [= <-] &L&Body&_& ->).
assert(Fn:FLOOKUP Yi(strlit "frame_epilogue")=Some([],(Yh guestFn_frame_epilogue,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
set(en:=set_locals ls(dec_clock s))in*.
cbv[Yh guestFn_frame_epilogue body]in Body.
lazymatch type of Body with evaluate(Seq ?p _,_)=_=>destruct(YdA _ _ _ _ _(fun x y v H=>YiD p eq_refl x y _ H)Body)as(mid&Choose&End)end.
assert(Same:Yj mid=Yj en).
{ rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;destruct(eval en _)as[[[flag]| |]|]in Choose;try discriminate Choose.
destruct(negb _)in Choose.
- exact(YdxA en mid(Ybb(strlit "cur_cont")24)C Size Choose).
- rewrite evaluate_eqn in Choose;injection Choose as<-;reflexivity. }
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;try discriminate End;injection End as _<-;exact Same.
Qed.
End Qrc.
Module QnW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import QbF Qbq QaX Qcu QfW QdE QcR Qeg.
Lemma YdxC {F}(iter site mid:state 64 F):follows_route Yw7 YR iter YmZ site ->evaluate(YeC,YaX iter)=(None,mid) ->reached YR iter QdE.epilogue_call mid.
Proof.
intros(q1&s1& [= <-] &E1&q2&u& [= <-] &E2&q3&s3& [= <-] &E3&q4&p& [= <-] &E4&_)Step.
assert(S1:s1=YaX iter).
{ inversion E1;subst;match goal with H:eval _ _=Some ?v|- _=>change(Some(ValWord(n2w 0))=Some v)in H;injection H as<-;reflexivity end. }
subst s1;destruct(seq_child_cases _ _ _ _ _ E2)as[(Bad&_)|(_&Eval)];[discriminate Bad|].
change(evaluate(YeC,YaX iter)=(None,u))in Eval;assert(Eq:u=mid)by(congruence);subst u.
assert(S3:s3=mid)by(inversion E3;reflexivity);subst s3.
destruct(seq_child_cases _ _ _ _ _ E4)as[(Bad&_)|(_&Skip)];[discriminate Bad|].
change(evaluate(panLang.Skip,mid)=(None,p))in Skip;rewrite evaluate_eqn in Skip;injection Skip as<-.
eapply reached_child;[|apply seq_left_run];eapply reached_child;[|exact E4];eapply reached_child;[|exact E3];eapply reached_child;[|exact E2];eapply reached_child;[apply reached_root|exact E1].
Qed.
End QnW.
Module Qbz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qcu QQ Qao Qkt Qa3 Qbm.
Open Scope N_scope.
Import QDU QoS.
Inductive nested_frames:word 64 ->list(word 64) ->list(word 64*word 64) ->Prop:= |single_frame ev root:YH ev ->w2n root+104<=w2n ev ->nested_frames root[] [(ev,root)] |allocated_child root stack parent prev tail child rec:nested_frames root stack((parent,prev)::tail) ->YH child ->w2n child+280<=w2n prev ->w2n rec+104<=w2n child ->nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail).
Lemma YaL root stack fs:nested_frames root stack fs ->match fs with[]=>False|(ev,rec)::tail=>YjY ev rec tail/\ YcMt ev rec root stack end.
Proof.
intro Frames;induction Frames as[ev root Frame Gap|root stack parent prev tail child rec Old IH Frame Below Gap].
- split;[split;[exact Frame|split;[exact Gap|intros f I;contradiction]]|split;[now left|intros r I;contradiction]].
- destruct IH as(Geo&Root&Older).
pose proof(YbUT parent prev tail(w2n prev)Geo(N.le_refl _))as Above.
split.
+split;[exact Frame|split;[exact Gap|]].
refine(Yaz5 _ _ _ _ Above);intros a Bound;split;[right|];lia.
+destruct Geo as((Lo&End&Al) &ParentGap&_).
change(w2n parent+280<=2965299200)in End.
assert(Room:w2n parent+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Extend:forall p,YcMs parent prev p ->YcMs child rec p).
{ intros p[->|(Upper&Space)];right;lia. }
split;[exact(Extend _ Root)|intros p[->|I];[now left|exact(Extend _(Older _ I))]].
Qed.
Import QT QU Qar Qm8.
Theorem YdxD {F}(s t:state 64 F)root stack parent prev tail kind msg sp ret:mapped s ->YZ s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n prev ->nested_frames root stack((parent,prev)::tail) ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child rec,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\ FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ nested_frames root(rec::stack)((child,rec)::(parent,prev)::tail).
Proof.
intros M(hp&fp&scratch& (_&Fp&Sp) &_&_&Floor&Order&_)Ev Cur K Msg S Below Stack Run.
rewrite S in Sp;injection Sp as<-.
destruct(YaL _ _ _ Stack)as((Parent&Gap&_) &_).
destruct(Y7T s t parent fp sp ret(proj1 M)Ev Fp S Floor Order ltac:(lia)Parent Run)as(child&Ret&Kid&Place&_).
destruct(YbQC s t parent kind msg ret M Ev(ex_intro _ prev Cur)K Msg Run)as(actual&rec&A&EvT&RecT&End);rewrite Ret in A;injection A as<-.
exists child,rec;split;[exact Ret|split;[exact EvT|split;[exact RecT|]]].
apply allocated_child;try assumption;lia.
Qed.
End Qbz.
Module Qaqo.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qdu Qab QJ QN QT QcF QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaqm Qw4 Qcu FrameIterationWork.
Local Abbreviation previous_operand:=(panLang.Load One(increment(strlit "rec")(n2w 8)) :exp 64).
Definition pop_origin {F} root(start:state 64 F)rec:=exists en,reached root start YYj en/\eval en previous_operand=Some(ValWord rec).
Import asm.
Import QhQ.
Definition YdxE(p:prog 64):=match p with|Assign Global k(panLang.Load One(Op asm.Add[Var Local r;panLang.Const c]))=>bool_decide(k=strlit "cur_cont") &&bool_decide(r=strlit "rec") &&bool_decide(c=n2w 8) |_=>false end.
Definition pop_leaf p:=Ydx6 p||YdxE p.
End Qaqo.
Module Qf2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiP Qd2 PlacedSites HandlerFam3 Quw CoreSites2 Qp8 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko QAy.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Fixpoint callees(p:prog 64):list funname:=match p with|Dec _ _ _ b|While _ b=>callees b|Seq a b|If _ a b=>callees a++callees b|DecCall _ _ g _ b=>g::callees b|panLang.Call k g _=>g::match k with Some(_,Some(_,(_,h)))=>callees h|_=>[]end|_=>[]end.
Fixpoint rawstores(p:prog 64):nat:=match p with|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>rawstores b|Seq a b|If _ a b=>rawstores a+rawstores b|panLang.Call(Some(_,Some(_,(_,h))))_ _=>rawstores h|panLang.Store de _=>match Yj6 de with Some _=>0|None=>1 end|StoreByte _ _=>1|_=>0 end.
Definition bodyof f:=match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end.
Fixpoint reach(n:nat)(seen todo:list funname):list funname:=match n with O=>seen|S n=>match todo with[]=>seen|f::rest=>if memb f seen then reach n seen rest else if isW1 f then reach n seen rest else reach n(f::seen)(callees(bodyof f)++rest)end end.
Definition rootS r:=filter(fun f=>negb(isW1 f))(reach 5000[] [r]).
  Fixpoint alook(al:list(varname*option(varname*N)))(x:varname):option(varname*N):=match al with[]=>None|(y,o)::r=>if bool_decide(y=x)then o else alook r x end.
Definition resolve al e:=match pform e with Some(x,c)=>match alook al x with Some(p,o)=>Some(p,o+c) |None=>None end|None=>None end.
Fixpoint ilook(ix:list(varname*N))(i:varname):option N:=match ix with[]=>None|(j,b)::r=>if bool_decide(j=i)then Some b else ilook r i end.
Definition one al e n:=match resolve al e with Some(x,o)=>[(x,o+n)] |None=>[]end.
Definition onei al(ix:list(varname*N))e n:=match resolve al e with Some(x,o)=>[(x,o+n)] |None=>match ipat e with Some(x,i,k,_)=>match alook al x,ilook ix i with Some(p,o),Some b=>[(p,o+b*w2n k)] |_,_=>[]end|None=>[]end end.
Section Inf.
Variable sp:funname->list(nat*N).
Definition callreq al ix f args:=if isW1 f then match wreq1 f args with Some rs=>flat_map(fun r=>onei al ix(fst r)(snd r))rs|None=>[]end else flat_map(fun jr=>match nth_error args(fst jr)with Some e=>onei al ix e(snd jr) |None=>[]end)(sp f).
Fixpoint ireq al ix(se:senv)(p:prog 64):list(varname*N):=match p with|Seq a b|If _ a b=>ireq al ix se a++ireq al ix se b|While g b=>ireq al(ixadd g ix)se b|Dec y sh e b=>ireq((y,resolve al e)::al)ix((y,sh)::se)b|DecCall y sh f args b=>callreq al ix f args++ireq((y,None)::al)ix((y,sh)::se)b|panLang.Call o f args=>callreq al ix f args++match o with Some(_,Some(_,(key,h)))=>ireq((key,None)::al)ix se h|_=>[]end|panLang.Store de dv=>match Yj6 de with Some _=>[] |None=>match vsize se dv with Some n=>onei al ix de(8*n) |None=>[]end end|StoreByte de _=>onei al ix de 1|_=>[]end.
End Inf.
Definition maxreq(rs:list(varname*N))(x:varname):N:=fold_left(fun m r=>if bool_decide(fst r=x)then N.max m(snd r)else m)rs 0.
Fixpoint idx {A}(l:list A)(n:nat):list(nat*A):=match l with[]=>[] |a::r=>(n,a)::idx r(S n)end.
Definition YdxF(sp:funname->list(nat*N))(f:funname):list(nat*N):=let ps:=params f in let rs:=ireq sp(map(fun p=>(fst p,Some(fst p,0)))ps)[]ps(bodyof f)in filter(fun jr=>negb(N.eqb(snd jr)0))(map(fun jp=>(fst jp,maxreq rs(fst(snd jp))))(idx ps 0)).
Fixpoint tlook(t:list(funname*list(nat*N)))(f:funname):list(nat*N):=match t with[]=>[] |(g,s)::r=>if bool_decide(g=f)then s else tlook r f end.
Fixpoint iter(n:nat)(fs:list funname)(t:list(funname*list(nat*N))):list(funname*list(nat*N)):=match n with O=>t|S n=>iter n fs(map(fun f=>(f,YdxF(tlook t)f))fs)end.
Definition roots:=map strlit["pre_ecrecover";"pre_sha256";"pre_ripemd160";"pre_identity";"pre_modexp";"pre_alt_bn128_add";"pre_alt_bn128_mul";
"pre_alt_bn128_pairing_check";"pre_blake2f";"pre_kzg_point_evaluation";"pre_bls_g1_add";"pre_bls_g1_msm";"pre_bls_g2_add";"pre_bls_g2_msm";
"pre_bls_pairing";"pre_bls_map_fp_to_g1";"pre_bls_map_fp2_to_g2";"pre_p256verify"].
Definition allS:=fold_left(fun acc r=>acc++filter(fun f=>negb(memb f acc))(rootS r))roots[].
Definition T:=iter 30 allS[].
Definition spT:=tlook T.
Definition rootok(r:funname):bool:=let calleesHere:=rootS r in chk isW1 wreq1 spT(fun g=>memb g calleesHere)[] [] [] [] (bodyof r) &&forallb(fcheck isW1 wreq1 spT(fun g=>memb g calleesHere)[])calleesHere.
Definition closed:=map strlit["pre_identity";"pre_bls_g1_add";"pre_bls_g1_msm";"pre_bls_g2_add";"pre_bls_g2_msm";"pre_bls_pairing";"pre_bls_map_fp2_to_g2";"pre_bls_map_fp_to_g1"].
Example closed_ok:forallb rootok closed=true.
Proof. vm_compute;reflexivity. Qed.
Section Closed.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed.
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma YdxG:rootok r=true.
Proof. pose proof closed_ok as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma YdxH f:memb f(rootS r)=true ->fcheck isW1 wreq1 spT(fun g=>memb g(rootS r))[]f=true.
Proof. intro M;pose proof YdxG as A;apply andb_true_iff in A as(_&A);rewrite forallb_forall in A;exact(A f(Yso f _ M)). Qed.
Lemma YdxI:chk isW1 wreq1 spT(fun g=>memb g(rootS r))[] [] [] [] (bodyof r)=true.
Proof. pose proof YdxG as A;apply andb_true_iff in A;tauto. Qed.
Lemma okH0:okH H[]start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok0:sok[]start.
Proof. intros x sh G;discriminate G. Qed.
Lemma okG0 q(u:state 64 F):reached(bodyof r)start q u ->okG H[]u.
Proof. intros _ g c p I;destruct I. Qed.
Theorem YdxJ b0 e0 de dv(s:state 64 F)dst:act isW1(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(Ydhi isW1 wreq1 spT _[]H(bodyof r)start[] []C Hd HS HAall YdxI okG0 okH0 sok0 YdxH b0 e0 de dv s dst). Qed.
Theorem YdxK b0 e0 q(s:state 64 F)f args:act isW1(bodyof r)start b0 e0 q s ->YN q f args ->isW1 f=true ->exists rs,wreq1 f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(Ydhj isW1 wreq1 spT _[]H(bodyof r)start[] []C Hd HS HAall YdxI okG0 okH0 sok0 YdxH b0 e0 q s f args). Qed.
End Closed.
End Qf2.
Module QNc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbA Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qp8 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko Qag Qvk QxX Qey QMC SiteTracker Qcf QbA Qcs.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YdxL:renv:=[(strlit "u256_ws",216)].
Example dk_checked:itrk dv_rl YdxL[]dv_env dv_ie Y1m=true/\ forallb(fun q=>match q with panLang.Store de _=>match Yj6 de with None=>true|_=>false end|StoreByte _ _=>false|_=>true end)(subs Y1m)=true/\ Yqn Y1m=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdxM {F}(en out:state 64 F)rv(q r m n ws addr:word 64):code en=Yi ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->1<=w2n n ->w2n n<=w2n m ->w2n n<=8 ->w2n m<=16 ->w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->FLOOKUP(globals en)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+216<=w2n addr ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr.
Proof.
intros C Hq Hr Hm Hn N1 Nm N8 M16 Bq Br Gw Bw E.
pose proof(w2n_lt addr)as Ha;set(H:=w2n addr).
destruct dk_checked as(A&Syn&Chk).
destruct dv_checked as(_&Kmn&Rk).
repeat rewrite andb_true_iff in Kmn;destruct Kmn as(((Km&Nm') &Kn) &Nn').
assert(O:okH H dv_env en).
{ intros x c p[Eq|[Eq|[]]]L;injection Eq as<- <-;[unfold Ya in Hq;rewrite Hq in L|unfold Ya in Hr;rewrite Hr in L];injection L as<-;unfold H;lia. }
assert(Oi:iok dv_ie en).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as<- <- <-;[exists m;split;[exact Hm|lia]|exists n;split;[exact Hn|lia]]. }
assert(R:rok dv_rl en).
{ intros a b wa wb[Eq|[]]La Lb;injection Eq as<- <-;unfold Ya in Hm,Hn;rewrite Hm in La;rewrite Hn in Lb;injection La as<-;injection Lb as<-;exact Nm. }
assert(Kw:keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))Y1m=true).
{ unfold root_keeps in Rk;rewrite forallb_forall in Rk;exact(Rk(strlit "u256_ws",640)(or_introl eq_refl)). }
assert(Cl:forallb(entry_ok(strlit "u256_ws")(sallow(strlit "u256_ws")))(functions guestAst)=true)by exact(YHI _ 640(or_introl eq_refl)).
assert(HG:forall p(x:state 64 F),lreach Y1m en p x ->okG H YdxL x).
{ intros p x Rx g c p0[Eq|[]]L;injection Eq as<- <-.
rewrite(proj2(Yai _ _ Cl Y1m en p x C Kw(Yaa _ _ _ _ Rx)))in L;rewrite Gw in L;injection L as<-;unfold H;lia. }
assert(RK:forall p(x:state 64 F),lreach Y1m en p x ->rok dv_rl x).
{ intros p x Rx a b wa wb I La Lb;destruct I as[Eq|[]];injection Eq as<- <-.
rewrite(Yjq _ _ en p x(proj2(andb_true_iff _ _)(conj Km Nm'))Rx)in La.
rewrite(Yjq _ _ en p x(proj2(andb_true_iff _ _)(conj Kn Nn'))Rx)in Lb.
exact(R _ _ wa wb(or_introl eq_refl)La Lb). }
assert(So:sok[]en)by(intros x sh G;discriminate G).
destruct dvC_ok as(A1&A2&A3).
assert(Split:forall q0(u:state 64 F),reached Y1m en q0 u ->lreach Y1m en q0 u \/exists g,In g dvC/\In q0(subs(bodyof g))).
{ intros q0 u Ru;exact(YdiB Y1m en dvC C(fun f I=>Yso f dvC(proj1(forallb_forall _ _)A1 f I)) (fun g f Ig If=>Yso f dvC(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A2 g Ig)f If))q0 u Ru). }
assert(Lay:Yft Y1m en addr).
{ split.
- intros de dv0 s dst v Rs D V;destruct(Split _ _ Rs)as[L|(g&Ig&Iq)].
+pose proof(proj1(forallb_forall _ _)Syn _(lreach_sub _ _ _ _ L))as K;cbn in K.
destruct(Yj6 de)eqn:Ko;[discriminate K|].
pose proof(Ydi7 dv_rl YdxL H Y1m en ltac:(unfold H;change(dimword 64)with 18446744073709551616 in Ha|-*;lia)HG RK[]dv_env dv_ie de dv0 s dst v A O Oi So L Ko D V)as Bd.
apply YZ3;unfold H in Bd;lia.
+exfalso;pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS.
- intros de dv0 s dst Rs D;exfalso;destruct(Split _ _ Rs)as[L|(g&Ig&Iq)].
+pose proof(proj1(forallb_forall _ _)Syn _(lreach_sub _ _ _ _ L))as K;discriminate K.
+pose proof(proj1(forallb_forall _ _)(proj1(forallb_forall _ _)A3 g Ig)_ Iq)as NS;discriminate NS. }
exact(YhE Y1m en addr C Lay(Y1m,en)(reached_root _ _)Chk _ out E).
Qed.
End QNc.
Module Qaqp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko Qag Qvk SiteTracker QFt.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Example scan_keeps_ws:keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))scan_suffix=true.
Proof. vm_compute;reflexivity. Qed.
  Example body_keeps_ws:keeps_key(strlit "u256_ws")(sallow(strlit "u256_ws"))scan_body=true.
Proof. vm_compute;reflexivity. Qed.
End Qaqp.
Module QN9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal QY.
Import Qaf.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaY QaP Qo7 Qbb QpC CoreSites3 Qa1 QaD Qr0 Qko Qag Qvk SiteTracker QNc QFt QaXp.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qaqp QaA QaD QDF QFt QJ8 QaXn QfI QQ Qa1 QaXp.
Import extra.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem YdxN {F}(s t:state 64 F)q r m n addr:code s=Yi ->Ya s(strlit "q")q ->Ya s(strlit "r")r ->Ya s(strlit "mm")m ->Ya s(strlit "n")n ->0<w2n n<=w2n m ->w2n m<=16 ->w2n q+8*w2n m<=w2n addr ->r<>addr -> (forall en out ret,reached YZD s(Yh guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return ret),out) ->memory out addr=memory en addr) ->evaluate(YZD,s)=(None,t) ->memory t addr=memory s addr.
Proof.
intros C Q Rem M Nn Bound Cap Fit Sep Multi Run;destruct(YbM _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&ret&mid&Args&L&Body&_& ->).
assert(Clock:clock s<>0)by(intro Zero;pose proof Run as Bad;rewrite(evaluate_eqn YZD)in Bad;cbn[YZD evaluate_body]in Bad;rewrite Args,L,Zero in Bad;discriminate Bad).
cbn[division_args List.map local_arg OPT_MMAP eval]in Args;rewrite Q,Rem,M,Nn in Args.
destruct(FLOOKUP(locals s)(strlit "u"))as[inp|]eqn:U;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "v"))as[den|]eqn:V;[injection Args as<-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "divmnu")=Some(Yb0B,(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
assert(E:QJ.entry_call s(strlit "divmnu")division_args pc ls rt)by(exists[ValWord q;ValWord r;inp;ValWord m;den;ValWord n];split;[cbn[division_args List.map OPT_MMAP local_arg eval];rewrite Q,Rem,M,Nn,U,V;reflexivity|auto]).
rewrite C in L;destruct(YcrV _ _ _ _ D _ _ _ _ L)as(-> & ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(S:Ya en(strlit "q")q/\Ya en(strlit "r")r/\Ya en(strlit "m")m/\Ya en(strlit "n")n)by(unfold en,Ya;cbn[Yb0B set_locals locals list.ZIP list.MAP List.map];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct S as(Qe&Re&Me&Ne).
destruct(N.eq_dec(w2n n)1)as[One|Many].
- assert(Eq:n=n2w 1)by(rewrite<-One,n2w_w2n;reflexivity).
rewrite Eq in Ne;exact(Ycs8 en mid q r m addr ret C Ne Qe Re Me Fit Sep Body).
- apply(Multi en mid ret);try assumption;[eapply reached_child;[apply reached_root|eapply called_run;exact E]|lia].
Qed.
Theorem YdxO {F}(s t:state 64 F)q r m n addr ret:mapped s ->YW1 s q r m n ->0<w2n n<=w2n m ->w2n m<=16 ->w2n q+8*w2n m<=w2n addr ->w2n r+64<=w2n addr -> (forall en out rv,reached division_tail s(Yh guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->evaluate(division_tail,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Bound Cap Qroom Rroom Multi Run.
destruct(YaE YbU5 _ s t ret eq_refl Run)as(a&Reset&Rest).
assert(L1:YW1 a q r m n)by(eapply(YcsB YbU5 s a q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Reset|exact Layout]).
pose proof(YTH _(YtZ 4)YbU5 eq_refl s a _(proj1 M)Reset)as Ga.
assert(Ma:mapped a)by exact(YI _ _ _ _ Reset M).
destruct(YcsA(strlit "r")8 _ a t r addr ret ltac:(discriminate)ltac:(vm_compute;reflexivity) (proj1(proj2 L1))Rroom Rest)as(b&Clear&Body&W).
assert(L2:YW1 b q r m n)by(eapply(YcsB YbU6 a b q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact L1]).
destruct(L2)as(Qb&Rb&Mb&Nb);pose proof(YI _ _ _ _ Clear Ma)as MapB.
destruct(YaE YZD Yb0A b t ret eq_refl Body)as(v&Divide&Finish).
assert(Reach:reached division_tail s YZD b).
{ eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Reset)]|exact(seq_right_run _ _ _ _ Clear)]|apply seq_left_run]. }
pose proof(YdxN b v q r m n addr(proj1 MapB)Qb Rb Mb Nb Bound Cap Qroom ltac:(intro Eq;rewrite Eq in Rroom;lia) (fun en out rv R=>Multi en out rv(reached_trans _ _ _ _ _ _ Reach R))Divide)as D.
pose proof(YTH _(YtZ 4)Yb0A ltac:(vm_compute;reflexivity)v t _(eq_trans(evaluate_code_invariant _ _ _ _ Divide)(proj1 MapB))Finish)as Gt.
rewrite(f_equal fst Gt:memory t=memory v),D,W,(f_equal fst Ga:memory a=memory s);reflexivity.
Qed.
Theorem YdxP {F}(s t:state 64 F)q r m n addr ret:mapped s ->YW1 s q r m n ->0<w2n n ->w2n m<=16 ->w2n q+128<=w2n addr ->w2n r+64<=w2n addr -> (forall en out rv,reached scan_suffix s(Yh guestFn_divmnu)en ->Ya en(strlit "q")q ->Ya en(strlit "r")r ->Ya en(strlit "m")m ->Ya en(strlit "n")n ->2<=w2n n<=w2n m ->evaluate(Yh guestFn_divmnu,en)=(Some(panSem.Return rv),out) ->memory out addr=memory en addr) ->evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Layout Pos Cap Qroom Rroom Multi Run;rewrite QJ8.YaO1 in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(i&last& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(h:=st)in*end.
assert(Lh:YW1 h q r m n)by(unfold h,YW1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Layout).
destruct(YcsA(strlit "q")16 _ h last q addr ret ltac:(discriminate)ltac:(vm_compute;reflexivity) (proj1 Lh)Qroom Body)as(g&Clear&GE&ClearMem).
assert(Lg:YW1 g q r m n)by(eapply(YcsB YbU4 h g q r m n);[intros key[<-|[<-|[<-|[<-|[]]]]];reflexivity|exact Clear|exact Lh]).
pose proof(YI _ h g _ Clear M)as Mg.
change(evaluate(Seq shorter division_tail,g)=(Some(panSem.Return ret),last))in GE.
rewrite(evaluate_eqn(Seq _ _))in GE;cbn[evaluate_body]in GE;rewrite fix_clock_evaluate in GE.
destruct(evaluate(shorter,g))as[[exit|]u]eqn:Guard.
- injection GE as -> ->;pose proof(YTH _(YtZ 4)shorter ltac:(vm_compute;reflexivity)g last _(proj1 Mg)Guard)as Obs.
change(memory last addr=memory s addr);rewrite(f_equal fst Obs:memory last=memory g),ClearMem;reflexivity.
- destruct(YbU9 g u m n(conj Mg(conj(proj1(proj2(proj2 Lg)))(proj2(proj2(proj2 Lg)))))Guard)as(-> &Le).
assert(Reach:reached scan_suffix s division_tail g).
{ rewrite QJ8.YaO1;eapply reached_child;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;reflexivity]|exact(seq_right_run _ _ _ _ Clear)]|exact(seq_right_run _ _ _ _ Guard)]. }
change(memory last addr=memory s addr);rewrite(YdxO g last q r m n addr ret Mg Lg(conj Pos Le)Cap ltac:(lia)Rroom);[exact ClearMem| |exact GE].
intros en out rv R Q Rem Mm Nn Big;apply(Multi en out rv(reached_trans _ _ _ _ _ _ Reach R)Q Rem Mm Nn);lia||assumption.
Qed.
  Theorem YdxQ {F}(s t:state 64 F)q r m n ws addr ret:mapped s ->YW1 s q r m n ->0<w2n n ->w2n n<=8 ->w2n m<=16 ->w2n q+128<=w2n addr ->w2n r+64<=w2n addr ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+216<=w2n addr ->evaluate(scan_suffix,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M L Pn N8 Mm Bq Br Gw Bw E.
refine(YdxP s t q r m n addr ret M L Pn Mm Bq Br _ E).
intros en out rv Re Hq Hr Hm Hn Nm Ev.
assert(Cl:forallb(entry_ok(strlit "u256_ws")(sallow(strlit "u256_ws")))(functions guestAst)=true)by exact(YHI _ 640(or_introl eq_refl)).
pose proof(proj2(Yai _ _ Cl scan_suffix s _ en(proj1 M)scan_keeps_ws Re))as Gen.
rewrite Gw in Gen.
exact(YdxM en out rv q r m n ws addr(YJ _ _(proj1 M)_ _ Re)Hq Hr Hm Hn ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Bq Br Gen Bw Ev).
Qed.
End QN9.
Module QK3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 QbH Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko SiteTracker QFt QKg Qac.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QDF QFt.
Import extra.
Import QaX QaO QbH QG QHE QaKt Qac QaB QaZ.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YdxR(key:mlstring)i:exp 64:=RField i(Var Local key).
Definition zero_guard(key:mlstring)(ret:exp 64):prog 64:=If(Cmp asm.Equal(Op asm.Or[YdxR key 0;YdxR key 1;YdxR key 2;YdxR key 3])(panLang.Const(n2w 0))) (panLang.Return ret)panLang.Skip.
Lemma YdxS {F}key ret(s t:state 64 F):evaluate(zero_guard key ret,s)=(None,t) ->YRx s key.
Proof.
unfold zero_guard;intro E;rewrite evaluate_eqn in E;cbn[evaluate_body eval OPT_MMAP]in E.
destruct(eval s(YdxR key 0))as[a|]eqn:A;[|discriminate E].
destruct(eval s(YdxR key 1))as[b|]eqn:B;[|discriminate E].
destruct(eval s(YdxR key 2))as[c|]eqn:C;[|discriminate E].
destruct(eval s(YdxR key 3))as[d|]eqn:D;[|discriminate E].
destruct a as[[x]| |],b as[[y]| |],c as[[z]| |],d as[[w]| |];try discriminate E.
destruct(decide(x=n2w 0))as[->|X];[|exists 0,x;split;[lia|unfold YdxR in A;auto]].
destruct(decide(y=n2w 0))as[->|Y];[|exists 1,y;split;[lia|unfold YdxR in B;auto]].
destruct(decide(z=n2w 0))as[->|Z];[|exists 2,z;split;[lia|unfold YdxR in C;auto]].
destruct(decide(w=n2w 0))as[->|W];[|exists 3,w;split;[lia|unfold YdxR in D;auto]].
change(evaluate(panLang.Return ret,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s ret);[lazymatch type of E with context[if ?b then _ else _]=>destruct b end|];discriminate E.
Qed.
  Fixpoint never_normal(p:prog 64):bool:=match p with|Call None _ _|panLang.Return _=>true|Seq _ b|Dec _ _ _ b|DecCall _ _ _ _ b=>never_normal b|_=>false end.
Lemma YdxT {F} p:never_normal p=true ->forall s t:state 64 F,evaluate(p,s)<>(None,t).
Proof.
induction p;try discriminate;intros Ck st fin E.
- destruct(YdW _ _ _ _ _ _ E)as(val&u&_&Body&_);exact(IHp Ck _ _ Body).
- destruct(Ya2 _ _ _ _ E)as(u&_&Body);exact(IHp2 Ck _ _ Body).
- destruct o;[discriminate Ck|exact(Yb9V _ _ _ _ E)].
- destruct(YcIE _ _ _ _ _ _ _ E)as(en&last&_&Body&_);exact(IHp Ck _ _ Body).
- exact(Yb0M(panLang.Return e)eq_refl st fin E).
Qed.
Fixpoint framed_t key(p:prog 64):bool:=never_normal p||framed key p||match p with|If _ a b|Seq a b=>framed_t key a&&framed_t key b|_=>false end.
Lemma YdxU key p:framed_t key p=(never_normal p||framed key p||match p with|If _ a b|Seq a b=>framed_t key a&&framed_t key b|_=>false end).
Proof. destruct p;reflexivity. Qed.
Lemma YdxV {F} key p:framed_t key p=true ->forall s t:state 64 F,evaluate(p,s)=(None,t) ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
induction p;intros Ck st fin E;rewrite YdxU in Ck; (destruct(never_normal _)eqn:Nn;[destruct(YdxT _ Nn _ _ E)|]); (destruct(framed key _)eqn:Fr;[exact(Ybf key _ Fr st fin None E Logic.I)|]);cbn[orb]in Ck;try discriminate Ck;apply andb_true_iff in Ck as(A&B).
- destruct(Ya2 _ _ _ _ E)as(u&Ea&Eb);rewrite(IHp2 B _ _ Eb);exact(IHp1 A _ _ Ea).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(eval st e)as[[[w]| |]|];try discriminate E;lazymatch type of E with context[if ?c then _ else _]=>destruct c end;[exact(IHp1 A _ _ E)|exact(IHp2 B _ _ E)].
Qed.
Fixpoint slot_t(key:mlstring)ds(p:prog 64):bool:=match ds,p with|[],_=>true|seq_second::rest,Seq a b=>framed_t key a&&slot_t key rest b|declaration_tail::rest,Dec k _ _ b|binding_tail::rest,DecCall k _ _ _ b=>negb(bool_decide(key=k)) &&slot_t key rest b|conditional_yes::rest,If _ a _=>slot_t key rest a|conditional_no::rest,If _ _ b=>slot_t key rest b|seq_first::rest,Seq a b=>framed_t key b&&slot_t key rest a|_,_=>false end.
Theorem YdxW {F} ds mark p goal key(s t:state 64 F):unique_route ds mark p goal ->slot_t key ds p=true ->code s=Yi ->follows_route ds p s goal t ->FLOOKUP(locals t)key=FLOOKUP(locals s)key.
Proof.
revert p s;induction ds as[|d rest IH];intros p s Unique Frame C Path.
- destruct Path as(_& <-);reflexivity.
- destruct Path as(b&u&Child&Edge&Steps).
assert(Tail:unique_route rest mark b goal)by(cbn[unique_route]in Unique;rewrite Child in Unique;exact(proj2 Unique)).
assert(Cu:code u=Yi)by(exact(YfB _ _ _ _ C Edge)).
destruct d,p;try discriminate Frame;injection Child as<-;first[apply andb_true_iff in Frame as(Safe&Next)|rename Frame into Next];rewrite(IH _ _ Tail Next Cu Steps).
+inversion Edge;subst;[reflexivity|];exact(YdxV _ _ Safe _ _ ltac:(eassumption)).
+inversion Edge;subst;[reflexivity|];exact(YdxV _ _ Safe _ _ ltac:(eassumption)).
+inversion Edge;subst;reflexivity.
+inversion Edge;subst;reflexivity.
+inversion Edge;subst;cbn[set_var set_locals locals];apply Y4M;exact Safe.
+destruct(Yl0 _ _ _ _ _ _ _ _ _ _ Unique C Edge)as(pc&ls&rt&val&z&_&_& ->).
cbn[set_var set_locals locals];apply Y4M;exact Safe.
Qed.
Definition YdxX:=Yh guestFn_u256_mulmod.
Example mulmod_guard_shape:exists x sh e rest,YdxX=Seq(zero_guard(strlit "m")(panLang.RStruct[panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]))(Dec x sh e rest).
Proof. do 4 eexists;vm_compute;reflexivity. Qed.
Definition YdxY(k:word 64):prog 64:=TailCall(strlit "digits_divmod")[Var Local(strlit "u");panLang.Const k;Var Local(strlit "m")].
Definition YdxZ k(p:prog 64):=match p with Call None f[Var Local u;panLang.Const w;Var Local b]=>bool_decide(f=strlit "digits_divmod") &&bool_decide(u=strlit "u") &&bool_decide(b=strlit "m") &&bool_decide(w=k)|_=>false end.
Definition Ydxa:=[seq_second;declaration_tail;seq_first;conditional_yes;binding_tail;seq_second;seq_second].
Definition Ydxb:=[seq_second;declaration_tail;seq_second;binding_tail;seq_second;seq_second].
Example small_site_route:unique_route Ydxa(YdxZ(n2w 4))YdxX(YdxY(n2w 4)) /\ slot_t(strlit "m")Ydxa YdxX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example full_site_route:unique_route Ydxb(YdxZ(n2w 16))YdxX(YdxY(n2w 16)) /\ slot_t(strlit "m")Ydxb YdxX=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Lemma Ydxc {F}(call:state 64 F)key k pc ls sh:code call=Yi ->YRx call key ->QJ.entry_call call(strlit "digits_divmod")[Var Local(strlit "u");panLang.Const k;Var Local key]pc ls sh ->pc=scan_body/\Ya(set_locals ls(dec_clock call))(strlit "m")k/\YRx(set_locals ls(dec_clock call))(strlit "d").
Proof.
intros Cc(j&limb&J&Read&Nz)(vs&Args&Lookup&Cl).
cbn[OPT_MMAP eval]in Args;destruct(FLOOKUP(locals call)(strlit "u"))as[inp|]eqn:Inp;[|discriminate Args].
destruct(FLOOKUP(locals call)key)as[b|]eqn:B;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some([(strlit "u",One);(strlit "m",One);(strlit "d",Comb[One;One;One;One])],(scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Cc in Lookup;destruct(YcrV _ _ _ _ Fn _ _ _ _ Lookup)as(-> & ->).
split;[reflexivity|split].
- unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- exists j,limb;split;[exact J|split;[|exact Nz]];cbn[eval]in Read;rewrite B in Read.
cbn[eval set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;exact Read.
Qed.
    End QK3.
Module QOt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal QY.
Import Qaa Qaf.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaY QaP Qo7 Qbb QpC CoreSites3 Qa1 QaD Qr0 Qko Qag Qvk SiteTracker QFt QaXp QKg Qac.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import Qaqp QaD QFt QJ8 QQ Qa1 QaXp.
Import extra.
Import QN9 QNC QKg QLl QaY QY QaM.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma Ydxd {F} k sh e p root(start s t:state 64 F)ret:reached root start(Dec k sh e p)s ->evaluate(Dec k sh e p,s)=(Some(panSem.Return ret),t) ->exists v last,eval s e=Some v/\reached root start p(set_var k v s) /\evaluate(p,set_var k v s)=(Some(panSem.Return ret),last) /\memory t=memory last.
Proof.
intros Site Run;destruct(YC8 _ _ _ _ _ _ _ _ _ Site Run)as(v&last&Read&_&At&Tail).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&z&R&E&Final);rewrite Read in R;injection R as<-;rewrite Tail in E;injection E as<-.
exists v,last;split;[exact Read|split;[exact At|split;[exact Tail|rewrite Final;reflexivity]]].
Qed.
Theorem Ydxe {F}(s t:state 64 F)ws m up addr ret:mapped s ->Ya s(strlit "u")up ->FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) ->Ya s(strlit "m")m ->w2n m<=16 ->YRx s(strlit "d") ->w2n ws+640<=dimword 64 ->w2n ws+624<=w2n addr ->evaluate(scan_body,s)=(Some(panSem.Return ret),t) ->memory t addr=memory s addr.
Proof.
intros M Hu Ws Hm Mb Nz Room Above E.
destruct(Ydxd _ _ _ _ _ _ _ _ _(reached_root scan_body s)E)as(q&z1&Q&R1&T1&F1).
change(eval s(Ycrf 216)=Some q)in Q;rewrite(Ycrg s ws 216 Ws)in Q;injection Q as<-.
destruct(Ydxd _ _ _ _ _ _ _ _ _ R1 T1)as(r&z2&Rr&R2&T2&F2).
lazymatch type of Rr with eval ?st _=_=>change(eval st(Ycrf 352)=Some r)in Rr;rewrite(Ycrg st ws 352 Ws)in Rr end;injection Rr as<-.
destruct(Ydxd _ _ _ _ _ _ _ _ _ R2 T2)as(v&z3&Pv&R3&T3&F3).
lazymatch type of Pv with eval ?st _=_=>change(eval st(Ycrf 560)=Some v)in Pv;rewrite(Ycrg st ws 560 Ws)in Pv end;injection Pv as<-.
lazymatch type of T3 with evaluate(_,?st)=_=>set(head:=st)in*end.
assert(Lh:Ya head(strlit "v")(ws+n2w 560)%w/\Ya head(strlit "m")m/\Ya head(strlit "q")(ws+n2w 216)%w/\ Ya head(strlit "r")(ws+n2w 352)%w/\FLOOKUP(locals head)(strlit "d")=FLOOKUP(locals s)(strlit "d")).
{ unfold head,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Lh as(Vh&Mh&Qh&Rh&Dh).
assert(Nh:YRx head(strlit "d"))by(destruct Nz as(j&limb&J&Read&Nz);exists j,limb;split;[exact J|split;[cbn[eval]in Read|- *;rewrite Dh;exact Read|exact Nz]]).
assert(Memh:memory head=memory s)by reflexivity.
assert(Ch:code head=Yi)by exact(proj1 M).
assert(W560:w2n(ws+n2w 560)%w=w2n ws+560)by(apply Yo;lia).
destruct(YaE YbUF _ head z3 ret eq_refl T3)as(a&Pack&Pair).
destruct(YcsE head a _ addr Ch Vh Nh ltac:(rewrite W560;lia)Pack)as(Ka&i&dg&I&Dom&Cell&Dnz).
pose proof(Yig _ _ _ _ Pack)as La.
assert(Ca:code a=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Pack)Ch).
assert(Ra:reached scan_body s Yb05 a)by(eapply reached_trans;[exact R3|eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pack)]]).
assert(Va:Ya a(strlit "v")(ws+n2w 560)%w)by(unfold Ya;rewrite La;exact Vh).
destruct(YcsF a z3 "n" "v" (panLang.Const(n2w 8))_ _(n2w 8)ret Ca Va eq_refl Pair)as(n&mid&last&Nb&MG&Clause&Rb&Eb&Mt).
pose proof(Clause i dg eq_refl I Dom Cell Dnz)as Npos.
lazymatch type of Eb with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Cb:code b=Yi)by(rewrite<-(YJ _ _ Ca _ _ Rb);reflexivity).
assert(Mmb:eval b(local_arg "m")=Some(ValWord m))by(unfold b;cbn[eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE,La,Mh;reflexivity).
assert(Ub:Ya b(strlit "u")up)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,La;unfold head;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Hu).
destruct(YcsF b last "mm" "u" (local_arg "m")scan_suffix up m ret Cb Ub Mmb Eb)as(mm&mid2&last2&Mb2&MG2&_&Ru&Eu&Mt2).
lazymatch type of Eu with evaluate(_,?st)=_=>set(u:=st)in*end.
assert(Ru':reached scan_body s scan_suffix u)by(eapply reached_trans;[eapply reached_trans;[exact Ra|exact Rb]|exact Ru]).
assert(Lu:YW1 u(ws+n2w 216)%w(ws+n2w 352)%w mm n).
{ unfold YW1;repeat split;unfold Ya,u,b;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE,?La;try reflexivity;first[exact Qh|exact Rh]. }
assert(Mu:mapped u)by exact(path_mapped _ _ _ _ M Ru').
assert(Cl:forallb(entry_ok(strlit "u256_ws")(sallow(strlit "u256_ws")))(functions guestAst)=true)by exact(YHI _ 640(or_introl eq_refl)).
pose proof(proj2(Yai _ _ Cl scan_body s scan_suffix u(proj1 M)body_keeps_ws Ru'))as Gu;rewrite Ws in Gu.
assert(Wq:w2n(ws+n2w 216)%w=w2n ws+216)by(apply Yo;lia).
assert(Wr:w2n(ws+n2w 352)%w=w2n ws+352)by(apply Yo;lia).
change(w2n(n2w 8:word 64))with 8 in Nb.
pose proof(YdxQ u last2 _ _ mm n ws addr ret Mu Lu ltac:(lia)ltac:(lia)ltac:(lia)ltac:(rewrite Wq;lia)ltac:(rewrite Wr;lia)Gu ltac:(lia)Eu)as K.
rewrite F1,F2,F3,Mt,Mt2,K.
change(memory u)with(memory mid2);rewrite(f_equal fst MG2:memory mid2=memory b).
change(memory b)with(memory mid);rewrite(f_equal fst MG:memory mid=memory a);exact Ka.
Qed.
  End QOt.
Module QCy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiP PlacedSites HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko QAy Qvk Qf2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition rootok2(r:funname):bool:=let calleesHere:=rootS r in chk isW1 wreq1 spT(fun g=>memb g calleesHere)statT[] [] [] (bodyof r) &&forallb(fcheck isW1 wreq1 spT(fun g=>memb g calleesHere)statT)calleesHere&&root_keeps(bodyof r).
Definition closed2:=map strlit["pre_ecrecover";"pre_p256verify"].
Example closed2_ok:forallb rootok2 closed2=true.
Proof. vm_compute;reflexivity. Qed.
Section Closed2.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed2.
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
  Hypothesis Start:okG H statT start.
Lemma Ydxf:rootok2 r=true.
Proof. pose proof closed2_ok as A;rewrite forallb_forall in A;exact(A r Ir). Qed.
Lemma Ydxg f:memb f(rootS r)=true ->fcheck isW1 wreq1 spT(fun g=>memb g(rootS r))statT f=true.
Proof. intro M;pose proof Ydxf as A;apply andb_true_iff in A as(A&_);apply andb_true_iff in A as(_&A);rewrite forallb_forall in A;exact(A f(Yso f _ M)). Qed.
Lemma c2_chk:chk isW1 wreq1 spT(fun g=>memb g(rootS r))statT[] [] [] (bodyof r)=true.
Proof. pose proof Ydxf as A;apply andb_true_iff in A as(A&_);apply andb_true_iff in A;tauto. Qed.
Lemma Ydxh:root_keeps(bodyof r)=true.
Proof. pose proof Ydxf as A;apply andb_true_iff in A;tauto. Qed.
Lemma c2_HG q(u:state 64 F):reached(bodyof r)start q u ->okG H statT u.
Proof. exact(okG_reached H(bodyof r)start C Ydxh Start q u). Qed.
Lemma okH2:okH H[]start.
Proof. intros x c p I;destruct I. Qed.
Lemma sok2:sok[]start.
Proof. intros x sh G;discriminate G. Qed.
Theorem Ydxi b0 e0 de dv(s:state 64 F)dst:act isW1(bodyof r)start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->w2n dst+1<=H.
Proof. exact(Ydhi isW1 wreq1 spT _ statT H(bodyof r)start[] []C Hd HS HAall c2_chk c2_HG okH2 sok2 Ydxg b0 e0 de dv s dst). Qed.
Theorem Ydxj b0 e0 q(s:state 64 F)f args:act isW1(bodyof r)start b0 e0 q s ->YN q f args ->isW1 f=true ->exists rs,wreq1 f args=Some rs/\forall x n a,In(x,n)rs ->eval s x=Some(ValWord a) ->w2n a+n<=H.
Proof. exact(Ydhj isW1 wreq1 spT _ statT H(bodyof r)start[] []C Hd HS HAall c2_chk c2_HG okH2 sok2 Ydxg b0 e0 q s f args). Qed.
End Closed2.
End QCy.
Module QyK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qaa Qaq Qac Qaf.
Import RunInvCont.
Import SiteEm QiP Qav PlacedSites Qmi HandlerFam3 Quw CoreSites2 Qp8 QbH SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaY QaP Qo7 Qbb QpC CoreSites3 Qr0 Qko QAy Qvk Qf2.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QK3 QMh QLD QaX QbH QcC QaW Qav QbP Qc9 QG QCy QKg QFt QJ8 QLl QNC QLC QK5 QaY QQ QaO QDF Qac QxX QMC Qcf.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition root_ok(root:prog 64)(mark:prog 64->bool):bool:=match collect_sites(Yjw mark)root with[]=>true|_=>false end&&excludes_site(Yip mark(Yjw mark))(fun _=>true)root&&negb(mark root).
Lemma recover_sole_parent_at {F} root mark parent(start s:state 64 F)q:YqB mark parent ->root_ok root mark=true ->code start=Yi ->reached root start q s ->mark q=true ->exists x,reached root start parent x/\child_run parent x q s.
Proof.
intros((D&P) &Only&_&_)Ro C At M.
unfold root_ok in Ro;apply andb_true_iff in Ro as(Ro&Off);apply andb_true_iff in Ro as(Cs&Initial);apply negb_true_iff in Off.
destruct(Ygi mark _ _ D P root start s q C Initial Off At M)as(p&x&R&Edge& [Matched|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
pose proof(Yc3 _ _ _ _ _ C R Matched)as I.
assert(G:YeM(Yjw mark)root=[parent]).
{ unfold YeM in*;destruct(collect_sites _ root);[exact Only|discriminate Cs]. }
rewrite G in I;destruct I as[<-|[]];exists x;auto.
Qed.
Fixpoint route_root_ok(root:prog 64)(ds:list lexical_edge)(mark:prog 64->bool)(p:prog 64):bool:=match ds with|[]=>true|d::rest=>match descend d p with Some q=>root_ok root(YJ9 rest mark) &&route_root_ok root rest mark q|None=>false end end.
Theorem recover_route_at {F} root ds mark body goal(start last:state 64 F):unique_route ds mark body goal ->route_root_ok root ds mark body=true ->code start=Yi ->reached root start goal last ->exists entry,reached root start body entry/\follows_route ds body entry goal last.
Proof.
revert body;induction ds as[|d rest IH];intros p H Ro C R.
- destruct H as[->_];exists last;split;[exact R|split;reflexivity].
- cbn[unique_route route_root_ok]in H,Ro;destruct(descend d p)as[b|]eqn:Child;[|contradiction].
destruct H as(Parents&Tail);apply andb_true_iff in Ro as(Ro1&Ro2).
destruct(IH b Tail Ro2 C R)as(u&At&Steps).
destruct(recover_sole_parent_at _ _ _ _ _ _ Parents Ro1 C At(YbRB _ _ _ _ Tail))as(s&Site&Run).
exists s;split;[exact Site|exists b,u;auto].
Qed.
Lemma entry_sok {F}(s:state 64 F)f args bd ls rt:code s=Yi ->QJ.entry_call s f args bd ls rt ->sok(params f)(set_locals ls(dec_clock s)).
Proof.
intros C(vs&Av&L&_);unfold lookup_code in L;rewrite C in L;unfold params.
destruct(FLOOKUP Yi f)as[[ps[bd0 rt0]]|]eqn:D;[|discriminate L].
destruct(ALL_DISTINCT _&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(Dist&Rel);apply bool_decide_spec in Rel;apply ALL_DISTINCT_NoDup_list in Dist.
assert(Ln:length(MAP fst ps)=length vs)by(rewrite length_map;exact(YQ2 _ _ Rel)).
assert(Look:forall j x sh,nth_error ps j=Some(x,sh) ->FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=nth_error vs j).
{ intros j x sh Nj;apply Ydhb;[exact Dist|exact Ln|rewrite nth_error_map,Nj;reflexivity]. }
intros x sh G;destruct(Ydhc ps x sh G)as(j&Nj).
destruct(nth_error vs j)as[v|]eqn:Nv.
- exists v;split;[change(FLOOKUP(FEMPTY|++ZIP(MAP fst ps,vs))x=Some v);rewrite(Look j x sh Nj);exact Nv|exact(eq_sym(Ydhd _ _ j _ _ Rel Nj Nv))].
- apply nth_error_None in Nv;assert(Lp:(j<length ps)%nat)by(apply nth_error_Some;rewrite Nj;discriminate);pose proof(YQ2 _ _ Rel);lia.
Qed.
  Definition is_if(p:prog 64):bool:=match p with If _ _ _=>true|_=>false end.
Lemma Ydxk {F} a b(s u:state 64 F):child_run(Seq a b)s b u ->is_if a=true ->is_if b=false ->evaluate(a,s)=(None,u).
Proof. intros E Ia Nb;inversion E;subst;[congruence|assumption]. Qed.
Lemma Ydxl {F} root body key ret rest ds mark goal(start s:state 64 F):code start=Yi ->body=Seq(zero_guard key ret)rest ->is_if rest=false ->unique_route ds mark body goal ->route_root_ok root ds mark body=true ->slot_t key ds body=true ->hd_error ds=Some seq_second ->reached root start goal s ->YRx s key.
Proof.
intros C Shape NI U Ro Slot Hd At.
destruct(recover_route_at _ _ _ _ _ _ _ U Ro C At)as(v&V&Path).
pose proof(YdxW _ _ _ _ _ _ _ U Slot(YJ _ _ C _ _ V)Path)as Same.
destruct ds as[|d ds];[discriminate Hd|injection Hd as ->].
destruct Path as(q&u&Desc&Edge&_).
rewrite Shape in Edge,Desc;injection Desc as<-.
pose proof(Ydxk _ _ _ _ Edge eq_refl NI)as Selected.
destruct(YdxS _ _ _ _ Selected)as(j&x&J&D&X).
exists j,x;split;[exact J|split;[cbn[eval]in D|- *;rewrite Same;exact D|exact X]].
Qed.
Definition Ydxm:=Yh guestFn_u256_addmod.
Definition Ydxn:=[seq_second;binding_tail;declaration_tail;seq_second;declaration_tail;seq_second;seq_second;seq_second].
Example addmod_site_route:unique_route Ydxn(YdxZ(n2w 10))Ydxm(YdxY(n2w 10)) /\ slot_t(strlit "m")Ydxn Ydxm=true/\slot_t(strlit "b")YrY Ycrv=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example Ydpm:exists x sh f a t,Ycrv=Seq(zero_guard(strlit "b")(panLang.RStruct(repeat(panLang.Const(n2w 0))8)))(DecCall x sh f a t).
Proof. do 5 eexists;vm_compute;reflexivity. Qed.
Example addmod_shape:exists x sh f a t,Ydxm=Seq(zero_guard(strlit "m")(panLang.RStruct(repeat(panLang.Const(n2w 0))4)))(DecCall x sh f a t).
Proof. do 5 eexists;vm_compute;reflexivity. Qed.
Example sites_root_ok:forallb(fun r=>route_root_ok(bodyof r)YrY Ycs0 Ycrv&&route_root_ok(bodyof r)Ydxn(YdxZ(n2w 10))Ydxm&&route_root_ok(bodyof r)Ydxa(YdxZ(n2w 4))YdxX&&route_root_ok(bodyof r)Ydxb(YdxZ(n2w 16))YdxX)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Section Sites.
Context {F:Type}(r:funname)(start:state 64 F).
Hypothesis Ir:In r closed2.
Hypothesis C:code start=Yi.
Lemma Ydxo:route_root_ok(bodyof r)YrY Ycs0 Ycrv=true/\ route_root_ok(bodyof r)Ydxn(YdxZ(n2w 10))Ydxm=true/\ route_root_ok(bodyof r)Ydxa(YdxZ(n2w 4))YdxX=true/\route_root_ok(bodyof r)Ydxb(YdxZ(n2w 16))YdxX=true.
Proof. pose proof sites_root_ok as A;rewrite forallb_forall in A;pose proof(A r Ir)as B;repeat rewrite andb_true_iff in B;tauto. Qed.
Lemma Ydxp s:reached(bodyof r)start Ycrz s ->YRx s(strlit "b").
Proof.
destruct Ydpm as(x&sh&f&a&t&Sh).
exact(Ydxl _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 reached_pack_route)(proj1 Ydxo)(proj2(proj2 addmod_site_route))eq_refl).
Qed.
Lemma Ydxq s:reached(bodyof r)start(YdxY(n2w 10))s ->YRx s(strlit "m").
Proof.
destruct addmod_shape as(x&sh&f&a&t&Sh).
exact(Ydxl _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 addmod_site_route)(proj1(proj2 Ydxo))(proj1(proj2 addmod_site_route))eq_refl).
Qed.
Lemma Ydxr k s:(k=n2w 4 \/k=n2w 16) ->reached(bodyof r)start(YdxY k)s ->YRx s(strlit "m").
Proof.
destruct mulmod_guard_shape as(x&sh&e&t&Sh).
intros[->| ->].
- exact(Ydxl _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 small_site_route)(proj1(proj2(proj2 Ydxo)))(proj2 small_site_route)eq_refl).
- exact(Ydxl _ _ _ _ _ _ _ _ start s C Sh eq_refl(proj1 full_site_route)(proj2(proj2(proj2 Ydxo)))(proj2 full_site_route)eq_refl).
Qed.
End Sites.
  Definition Ydxs(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "digits_divmod")|_=>false end.
Definition Ydxt(f:funname):bool:=bool_decide(f=strlit "digits_divmod").
Definition sb_mark(p:prog 64):bool:=match p with Dec k _(Op asm.Add[Var Global g;panLang.Const c])_=>bool_decide(k=strlit "q") &&bool_decide(g=strlit "u256_ws") &&bool_decide(c=n2w 216)|_=>false end.
Example sb_origin:forallb(Yrn sb_mark Ydxt)(functions guestAst)=true/\ forallb(YaF(Yip sb_mark Ymt)(fun _=>true))(functions guestAst)=true/\sb_mark QFt.scan_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sb_roots:forallb(fun r=>excludes_site(Yip sb_mark Ymt)(fun _=>true)(bodyof r) &&negb(sb_mark(bodyof r)) &&match collect_sites Ydxs(bodyof r)with[]=>true|_=>false end)closed2=true.
Proof. vm_compute;reflexivity. Qed.
Example dd_sites_eq:List.flat_map(YbNX Ydxs)(functions guestAst)=[Ycrz;YdxY(n2w 10);YdxY(n2w 4);YdxY(n2w 16)].
Proof. vm_compute;reflexivity. Qed.
Example pcs_shape:exists t,Ycrz=DecCall(strlit "r")(Comb[One;One;One;One])(strlit "digits_divmod") [Var Local(strlit "u");panLang.Const(n2w 8);Var Local(strlit "b")]t.
Proof. eexists;vm_compute;reflexivity. Qed.
Theorem Ydxu {F} r(start en:state 64 F):In r closed2 ->code start=Yi ->reached(bodyof r)start QFt.scan_body en ->exists k,(k=n2w 8 \/k=n2w 10 \/k=n2w 4 \/k=n2w 16) /\Ya en(strlit "m")k/\YRx en(strlit "d").
Proof.
intros Ir C R.
destruct sb_origin as(D&P&Mk).
pose proof sb_roots as A;rewrite forallb_forall in A;pose proof(A r Ir)as B;repeat rewrite andb_true_iff in B;destruct B as((Initial&Off) &Cs);apply negb_true_iff in Off.
destruct(Ygi sb_mark Ymt Ydxt D P(bodyof r)start en _ C Initial Off R Mk)as(p&u&Rp&Edge& [Bad|(f&args&ls&rt&Al&Here&En& ->)]);[discriminate Bad|].
apply bool_decide_spec in Al;subst f.
assert(Sel:Ydxs p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[Ydxs];apply bool_decide_spec;reflexivity).
pose proof(Yc3 Ydxs _ _ _ _ C Rp Sel)as I.
assert(G:YeM Ydxs(bodyof r)=[Ycrz;YdxY(n2w 10);YdxY(n2w 4);YdxY(n2w 16)]).
{ unfold YeM;destruct(collect_sites Ydxs(bodyof r));[exact dd_sites_eq|discriminate Cs]. }
pose proof(YJ _ _ C _ _ Rp)as Cu.
rewrite G in I;destruct I as[<-|[<-|[<-|[<-|[]]]]].
- pose proof(Ydxp r start Ir C u Rp)as Nz.
destruct pcs_shape as(t&Sh);rewrite Sh in Here;destruct Here as(_& <-).
destruct(Ydxc u(strlit "b")(n2w 8)_ ls rt Cu Nz En)as(_&Hm&Dn);exists(n2w 8);auto.
- pose proof(Ydxq r start Ir C u Rp)as Nz.
destruct Here as(_& <-);destruct(Ydxc u(strlit "m")(n2w 10)_ ls rt Cu Nz En)as(_&Hm&Dn);exists(n2w 10);auto.
- pose proof(Ydxr r start Ir C(n2w 4)u(or_introl eq_refl)Rp)as Nz.
destruct Here as(_& <-);destruct(Ydxc u(strlit "m")(n2w 4)_ ls rt Cu Nz En)as(_&Hm&Dn);exists(n2w 4);auto 6.
- pose proof(Ydxr r start Ir C(n2w 16)u(or_intror eq_refl)Rp)as Nz.
destruct Here as(_& <-);destruct(Ydxc u(strlit "m")(n2w 16)_ ls rt Cu Nz En)as(_&Hm&Dn);exists(n2w 16);auto 6.
Qed.
  Definition Ydxv:=[declaration_tail;declaration_tail;declaration_tail;seq_second;binding_tail;binding_tail;declaration_tail;seq_second;seq_second;seq_second;seq_second;seq_first].
Definition Ydxw(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "divmnu")|_=>false end.
Example div_route_ok:unique_route Ydxv Ydxw QFt.scan_body YZD/\ forallb(fun r=>route_root_ok(bodyof r)Ydxv Ydxw QFt.scan_body)closed2=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sb_shape:QFt.scan_body=Dec(strlit "q")One(Ycrf 216)(Dec(strlit "r")One(Ycrf 352) (Dec(strlit "v")One(Ycrf 560)(Seq YbUF Yb05))).
Proof. vm_compute;reflexivity. Qed.
Definition ptag(p:prog 64):nat:=match p with Seq _ _=>1|If _ _ _=>2|While _ _=>3|Call _ _ _=>4|DecCall _ _ _ _ _=>5|Dec _ _ _ _=>6|_=>0 end.
Lemma Ydxx {F} a b(s u:state 64 F):child_run(Seq a b)s b u ->ptag a<>ptag b ->evaluate(a,s)=(None,u).
Proof. intros E N;inversion E;subst;[exfalso;apply N;reflexivity|assumption]. Qed.
Definition pargs(p:prog 64):nat:=match p with Call _ _ a=>length a|_=>0 end.
Lemma Ydxy {F} a b(s u:state 64 F):child_run(Seq a b)s a u ->pargs a<>pargs b ->u=s.
Proof. intros E N;inversion E;subst;[reflexivity|exfalso;apply N;reflexivity]. Qed.
Lemma dec_child {F} x sh e p(s u:state 64 F):child_run(Dec x sh e p)s p u ->exists v,eval s e=Some v/\u=set_var x v s.
Proof. intro E;inversion E;subst;eauto. Qed.
Lemma hw_other {F}(s:state 64 F)k x v w:Ya s k w ->x<>k ->Ya(set_var x v s)k w.
Proof. unfold Ya;intros H N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=k))as[E|_];[contradiction|exact H]. Qed.
Lemma hw_same {F}(s:state 64 F)x w:Ya(set_var x(ValWord w)s)x w.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(x=x))as[_|E];[reflexivity|contradiction E;reflexivity]. Qed.
Lemma Ydxz {F}(s:state 64 F)x v:mapped s ->mapped(set_var x v s).
Proof. intros(Cm&Dm);split;[exact Cm|exact Dm]. Qed.
Lemma Ydy0 {F}(s:state 64 F)off v:eval s(Ycrf off)=Some v ->exists ws,FLOOKUP(globals s)(strlit "u256_ws")=Some(ValWord ws) /\v=ValWord(ws+n2w off)%w.
Proof.
intro E;destruct(FLOOKUP(globals s)(strlit "u256_ws"))as[g|]eqn:G.
- destruct g as[[w]|vs|nm fs].
+exists w;split;[reflexivity|];rewrite(Ycrg s w off G)in E;injection E as<-;reflexivity.
+cbn[Ycrf eval extra.OPT_MMAP]in E;rewrite G in E;discriminate E.
+cbn[Ycrf eval extra.OPT_MMAP]in E;rewrite G in E;discriminate E.
- cbn[Ycrf eval extra.OPT_MMAP]in E;rewrite G in E;discriminate E.
Qed.
Theorem Ydy1 {F} root(start en s:state 64 F)k:code start=Yi ->mapped en ->reached root start QFt.scan_body en ->(forall ws,FLOOKUP(globals en)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=dimword 64) ->Ya en(strlit "m")k ->w2n k<=16 ->YRx en(strlit "d") ->follows_route Ydxv QFt.scan_body en YZD s ->exists mm n,Ya s(strlit "mm")mm/\Ya s(strlit "n")n/\1<=w2n n<=8/\w2n n<=w2n mm/\w2n mm<=16.
Proof.
intros C M R Room Hm K16 Nz Fol.
pose proof(proj1 div_route_ok)as U.
rewrite sb_shape in Fol,U.
unfold Yb05,Yb04 in Fol,U.
rewrite QJ8.YaO1 in Fol.
rewrite QJ8.YaO1 in U.
cbn[follows_route descend Ydxv]in Fol.
destruct Fol as(b1&u1&D1&E1&b2&u2&D2&E2&b3&u3&D3&E3&b4&u4&D4&E4&b5&u5&D5&E5&b6&u6&D6&E6&b7&u7&D7&E7&b8&u8&D8&E8&b9&u9&D9&E9&b10&u10&D10&E10&b11&u11&D11&E11&b12&u12&D12&E12& -> & ->).
injection D1 as<-;injection D2 as<-;injection D3 as<-;injection D4 as<-;injection D5 as<-;injection D6 as<-;injection D7 as<-;injection D8 as<-;injection D9 as<-;injection D10 as<-;injection D11 as<-;clear D12.
  destruct(dec_child _ _ _ _ _ _ E1)as(v1&V1& ->);destruct(Ydy0 _ _ _ V1)as(ws&Ws& ->).
destruct(dec_child _ _ _ _ _ _ E2)as(v2&V2& ->).
destruct(dec_child _ _ _ _ _ _ E3)as(v3&V3& ->).
pose proof(Room ws Ws)as Rws.
lazymatch type of V3 with eval ?st _=_=>rewrite(Ycrg st ws 560 Ws)in V3 end;injection V3 as<-.
lazymatch type of E4 with child_run _ ?st _ _=>set(h:=st)in*end.
assert(Mh:mapped h)by(unfold h;repeat apply Ydxz;exact M).
assert(Vh:Ya h(strlit "v")(ws+n2w 560)%w)by exact(hw_same _ _ _).
assert(Dh:FLOOKUP(locals h)(strlit "d")=FLOOKUP(locals en)(strlit "d")).
{ unfold h;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _)as[E|_];[discriminate E|]);reflexivity. }
assert(Mmh:Ya h(strlit "m")k)by(unfold h;repeat apply hw_other;first[exact Hm|discriminate]).
assert(Nh:YRx h(strlit "d"))by(destruct Nz as(j&limb&J&Read&Nz);exists j,limb;split;[exact J|split;[cbn[eval]in Read|- *;rewrite Dh;exact Read|exact Nz]]).
  pose proof(Ydxx _ _ _ _ E4 ltac:(discriminate))as Pack.
assert(W624:w2n(ws+n2w 624)%w=w2n ws+624)by(apply Yo;lia).
assert(W560:w2n(ws+n2w 560)%w=w2n ws+560)by(apply Yo;lia).
destruct(YcsE h u4 _(ws+n2w 624)%w(proj1 Mh)Vh Nh ltac:(rewrite W560,W624;lia)Pack)as(_&i&dg&I&Dom&Cell&Dnz).
pose proof(Yig _ _ _ _ Pack)as L4.
assert(M4:mapped u4)by exact(YI _ _ _ _ Pack Mh).
  destruct U as(_&_&_&_&U5).
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ U5(proj1 M4)E5)as(bd5&ls5&rt5&val5&z5&En5&Run5& ->).
destruct En5 as(vs5&Args5&L5&_).
unfold QFt.local_arg in Args5;cbn[extra.OPT_MMAP eval]in Args5;rewrite L4 in Args5;unfold Ya in Vh;rewrite Vh in Args5;injection Args5 as<-.
assert(Dl:FLOOKUP Yi(strlit "digits_len")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_digits_len,One)))by(vm_compute;reflexivity).
rewrite(proj1 M4)in L5;destruct(YcrV _ _ _ _ Dl _ _ _ _ L5)as(-> & ->).
lazymatch type of Run5 with evaluate(_,?st)=_=>set(c5:=st)in*end.
assert(P5:Ya c5(strlit "p")(ws+n2w 560)%w/\Ya c5(strlit "n")(n2w 8))by(split;unfold c5,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct P5 as(P5&N5).
destruct(Ycrm c5 z5 _ i dg val5(proj1 M4)I P5 N5 Dom Cell Dnz Run5)as(n& -> &Npos&N8).
assert(Mz5:mapped z5)by exact(YI _ _ _ _ Run5(conj(proj1 M4)(proj2 M4))).
  destruct U5 as(_&U6).
lazymatch type of E6 with child_run _ ?st _ _=>set(h6:=st)in*end.
assert(M6:mapped h6)by(unfold h6;apply Ydxz;destruct Mz5 as(Cz&Dz);split;[exact Cz|exact Dz]).
assert(Hm6:Ya h6(strlit "m")k)by(unfold h6;apply hw_other;[unfold Ya;cbn[set_locals locals];rewrite L4;exact Mmh|discriminate]).
assert(Hn6:Ya h6(strlit "n")n)by exact(hw_same _ _ _).
destruct(Yl0 _ _ _ _ _ _ _ _ _ _ U6(proj1 M6)E6)as(bd6&ls6&rt6&val6&z6&En6&Run6& ->).
destruct En6 as(vs6&Args6&L6&_).
unfold QFt.local_arg in Args6;cbn[extra.OPT_MMAP eval]in Args6;unfold Ya in Hm6;rewrite Hm6 in Args6.
destruct(FLOOKUP(locals h6)(strlit "u"))as[uv|];[injection Args6 as<-|discriminate Args6].
rewrite(proj1 M6)in L6;destruct(YcrV _ _ _ _ Dl _ _ _ _ L6)as(-> & ->).
lazymatch type of Run6 with evaluate(_,?st)=_=>set(c6:=st)in*end.
assert(N6:Ya c6(strlit "n")k)by(unfold c6,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yb01 c6 z6 k val6 N6 Run6)as(mm& -> &Mmk).
assert(Mz6:mapped z6)by exact(YI _ _ _ _ Run6(conj(proj1 M6)(proj2 M6))).
  destruct(dec_child _ _ _ _ _ _ E7)as(v7&_& ->).
assert(Fq1:framed(strlit "mm")YbU4=true)by(vm_compute;reflexivity).
assert(Fq2:framed(strlit "n")YbU4=true)by(vm_compute;reflexivity).
assert(Fi1:framed(strlit "mm")YbU5=true)by(vm_compute;reflexivity).
assert(Fi2:framed(strlit "n")YbU5=true)by(vm_compute;reflexivity).
assert(Fr1:framed(strlit "mm")YbU6=true)by(vm_compute;reflexivity).
assert(Fr2:framed(strlit "n")YbU6=true)by(vm_compute;reflexivity).
lazymatch type of E8 with child_run _ ?st _ _=>set(h8:=st)in*end.
assert(CL8:YbU2 h8 mm n).
{ split;[unfold h8;apply Ydxz;apply Ydxz;destruct Mz6 as(Cz&Dz);split;[exact Cz|exact Dz]|split].
- unfold h8;apply hw_other;[exact(hw_same _ _ _)|discriminate].
- unfold h8;apply hw_other;[|discriminate];apply hw_other;[|discriminate];unfold Ya;cbn[set_locals locals];exact Hn6. }
pose proof(Ydxx _ _ _ _ E8 ltac:(discriminate))as Q8.
pose proof(YbU7 _ _ _ _ _ Fq1 Fq2 CL8 Q8)as CL9.
pose proof(Ydxx _ _ _ _ E9 ltac:(discriminate))as Q9.
destruct(YbU9 _ _ _ _ CL9 Q9)as(-> &Le).
pose proof(Ydxx _ _ _ _ E10 ltac:(discriminate))as Q10.
pose proof(YbU7 _ _ _ _ _ Fi1 Fi2 CL9 Q10)as CL10.
pose proof(Ydxx _ _ _ _ E11 ltac:(discriminate))as Q11.
pose proof(YbU7 _ _ _ _ _ Fr1 Fr2 CL10 Q11)as CL11.
pose proof(Ydxy _ _ _ _ E12 ltac:(vm_compute;discriminate))as ->.
destruct CL11 as(_&Hmm&Hnn).
exists mm,n;repeat split;try assumption;lia.
Qed.
  Example dv_sites_eq:List.flat_map(YbNX Ydxw)(functions guestAst)=[YZD] /\ forallb(fun r=>match collect_sites Ydxw(bodyof r)with[]=>true|_=>false end)closed2=true.
Proof. vm_compute;split;reflexivity. Qed.
Example divmnu_req:wreq1(strlit "divmnu")division_args=Some[(local_arg "q",128);(local_arg "r",64)].
Proof. vm_compute;reflexivity. Qed.
Section Closed2Divmnu.
Context {F:Type}(r:funname)(H:N)(start:state 64 F).
Hypothesis Ir:In r closed2.
Hypothesis C:code start=Yi.
Hypothesis Hd:H<dimword 64.
Hypothesis HS:scratchStart<=H.
Hypothesis HAall:forall y sh args tl(s:state 64 F),reached(bodyof r)start(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Hypothesis Start:okG H statT start.
Hypothesis Mst:mapped start.
Lemma Ydy2 b0 e0 p(s:state 64 F)args:act isW1(bodyof r)start b0 e0 p s ->YN p(strlit "divmnu")args ->p=YZD/\args=division_args/\exists mm n,Ya s(strlit "mm")mm/\Ya s(strlit "n")n/\1<=w2n n<=8/\w2n n<=w2n mm/\w2n mm<=16.
Proof.
intros A Here.
pose proof(YkG isW1 _ _ _ _ _ _ A)as Rp.
assert(Sel:Ydxw p=true)by(destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[Ydxw];apply bool_decide_spec;reflexivity).
pose proof(Yc3 Ydxw _ _ _ _ C Rp Sel)as I.
destruct dv_sites_eq as(Sites&Roots);rewrite forallb_forall in Roots;pose proof(Roots r Ir)as Cs.
assert(G:YeM Ydxw(bodyof r)=[YZD])by(unfold YeM;destruct(collect_sites Ydxw(bodyof r));[exact Sites|discriminate Cs]).
rewrite G in I;destruct I as[<-|[]].
split;[reflexivity|split;[destruct Here as(_& <-);reflexivity|]].
destruct div_route_ok as(U&RO);rewrite forallb_forall in RO.
destruct(recover_route_at _ _ _ _ _ _ _ U(RO r Ir)C Rp)as(en&Ren&Fol).
destruct(Ydxu r start en Ir C Ren)as(k&Ks&Hm&Nz).
assert(Men:mapped en)by exact(path_mapped _ _ _ _ Mst Ren).
assert(Room:forall ws,FLOOKUP(globals en)(strlit "u256_ws")=Some(ValWord ws) ->w2n ws+640<=dimword 64).
{ intros ws W;pose proof(okG_reached H(bodyof r)start C(Ydxh r Ir)Start _ _ Ren(strlit "u256_ws")640 ws(or_introl eq_refl)W);lia. }
assert(K16:w2n k<=16)by(destruct Ks as[->|[->|[->| ->]]];vm_compute;discriminate).
exact(Ydy1 _ start en s k C Men Ren Room Hm K16 Nz Fol).
Qed.
Theorem Ydy3 b0 e0 p(s:state 64 F)args bd ls rt de dv(u:state 64 F)dst v:act isW1(bodyof r)start b0 e0 p s ->YN p(strlit "divmnu")args ->QJ.entry_call s(strlit "divmnu")args bd ls rt ->reached bd(set_locals ls(dec_clock s))(panLang.Store de dv)u ->Yj6 de=None ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->w2n dst+8*LENGTH(flatten v)<=H.
Proof.
intros A Here En Rs K D V.
destruct(Ydy2 _ _ _ _ _ A Here)as(-> & -> &mm&n&Hmm&Hn&N18&Nm&M16).
pose proof(YkG isW1 _ _ _ _ _ _ A)as Rp.
pose proof(YJ _ _ C _ _ Rp)as Cs.
destruct(Ydxj r H start Ir C Hd HS HAall Start _ _ _ _ _ _ A Here eq_refl)as(rs&Req&Rooms).
rewrite divmnu_req in Req;injection Req as<-.
pose proof(entry_sok _ _ _ _ _ _ Cs En)as So.
destruct En as(vs&Args&L&Cl).
unfold division_args in Args;cbn[List.map QFt.local_arg extra.OPT_MMAP eval]in Args.
unfold Ya in Hmm,Hn;rewrite Hmm,Hn in Args.
destruct(FLOOKUP(locals s)(strlit "q"))as[vq|]eqn:Q;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "r"))as[vr|]eqn:Rr;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "u"))as[vu|]eqn:Uu;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "v"))as[vv|]eqn:Vv;[|discriminate Args].
injection Args as<-.
assert(Dd:FLOOKUP Yi(strlit "divmnu")=Some(Yb0B,(Yh guestFn_divmnu,One)))by(vm_compute;reflexivity).
rewrite Cs in L;destruct(YcrV _ _ _ _ Dd _ _ _ _ L)as(-> & ->).
lazymatch type of Rs with reached _ ?st _ _=>set(e:=st)in*end.
assert(Le:forall x,FLOOKUP(locals e)x=FLOOKUP(FEMPTY|++ZIP(MAP fst Yb0B,[vq;vr;vu;ValWord mm;vv;ValWord n]))x)by reflexivity.
assert(O:okH H dv_env e).
{ intros x c p0[Eq|[Eq|[]]]Lx;injection Eq as<- <-;rewrite Le in Lx;cbn[Yb0B List.map list.MAP list.ZIP]in Lx;rewrite FLOOKUP_FUPDATE_LIST in Lx;cbn in Lx.
- injection Lx as ->;exact(Rooms _ _ _(or_introl eq_refl)Q).
- injection Lx as ->;exact(Rooms _ _ _(or_intror(or_introl eq_refl))Rr). }
assert(Lm:FLOOKUP(locals e)(strlit "m")=Some(ValWord mm))by(rewrite Le;cbn[Yb0B List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ln:FLOOKUP(locals e)(strlit "n")=Some(ValWord n))by(rewrite Le;cbn[Yb0B List.map list.MAP list.ZIP];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Oi:iok dv_ie e).
{ intros x lo hi[Eq|[Eq|[]]];injection Eq as<- <- <-;[exists mm;split;[exact Lm|lia]|exists n;split;[exact Ln|lia]]. }
assert(Rl:rok dv_rl e).
{ intros a b wa wb[Eq|[]]La Lb;injection Eq as<- <-;rewrite Lm in La;rewrite Ln in Lb;injection La as<-;injection Lb as<-;exact Nm. }
assert(G:okG H statT e)by exact(okG_reached H(bodyof r)start C(Ydxh r Ir)Start _ _ Rp).
exact(YdiC e u H de dv dst v Cs Hd O Oi Rl So G Rs K D V).
Qed.
  End Closed2Divmnu.
End QyK.
Module Qzg.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qag Qck Qdu Qab QJ QN QT QcF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaqm Qw4 Qcu Qgj FrameIterationWork.
Import QaX QsL.
Import QdE QNB Qa9A Qbp QcR Qex Qa4.
Lemma Ydy4 {F}(s fin:state 64 F)key: (key=strlit "ev" \/key=strlit "cur_cont") ->code s=Yi ->reached YR s Qcu.finish_body fin ->FLOOKUP(globals fin)key=FLOOKUP(globals s)key.
Proof.
intros Key C Inside.
change(reached(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq YeC Ybo))s Qcu.finish_body fin)in Inside.
destruct(Ya5 _ _ _ _ Inside)as[(Bad&_)|(q&en&Edge&More)];[discriminate Bad|];inversion Edge;subst.
match goal with R:eval s(panLang.Const _) =Some _|- _=>injection R as<- end.
change(reached(Seq YeC Ybo)(YaX s)Qcu.finish_body fin)in More.
destruct(Ya5 _ _ _ _ More)as[(Bad&_)|(q&v&Next&Tail)];[discriminate Bad|];inversion Next;subst.
- exact(False_rect _(YbMi(YaX s)fin C Tail)).
- match type of Tail with reached _ ?m _ _=>rename m into mid end.
match goal with P:evaluate(_,_)=(None,mid) |- _=>rename P into Selected end.
pose proof(YbMk _ _ _ C Selected Tail)as Frame.
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Selected)C).
destruct(YbMq mid fin Cm Tail)as(ep&Run&Child).
pose proof(f_equal snd(YbMp ep fin(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cm)Child))as Eq.
change(globals fin=globals ep)in Eq;rewrite Eq.
assert(Same:FLOOKUP(globals ep)key=FLOOKUP(globals mid)key).
{ destruct Key as[->| ->];[exact(Yap _ _(proj1 active_writer_table)(epilogue_call,mid)Cm eq_refl _ _ Run)|exact(Yap _ _(proj2 active_writer_table)(epilogue_call,mid)Cm eq_refl _ _ Run)]. }
rewrite Same.
change(FLOOKUP(globals(Yj mid))key=FLOOKUP(globals s)key);now rewrite Frame.
Qed.
Lemma Ydy5 {F}(s fin:state 64 F):code s=Yi ->reached YR s Qcu.finish_body fin ->FLOOKUP(globals fin)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof. apply Ydy4;auto. Qed.
End Qzg.
Module QiS.
Import Base.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QvY QWD QJ Qao Qd5 QN QT QZ QU.
Open Scope N_scope.
Local Opaque evaluate.
Definition Yhw {F}(s:state 64 F)ev(a:word 64):Prop:=exists l data,w2n a<w2n data/\w2n data+32<=w2n l/\w2n l+24<=w2n ev/\ Yl s ev 88=panSem.Word l/\Yl s l 0=panSem.Word data/\ Yl s l 8=panSem.Word(n2w 0) /\Yl s l 16=panSem.Word(n2w 4).
Lemma Ydy6 {F}(s:state 64 F)ev a:YcNc s ev -> (forall l data,Yl s ev 88=panSem.Word l ->Yl s l 0=panSem.Word data ->w2n a<w2n data) ->Yhw s ev a.
Proof.
intros(l&data&_&Buf&Header&List&Data&Count&Capacity)Earlier.
exists l,data;exact(conj(Earlier l data List Data)(conj Buf(conj Header(conj List(conj Data(conj Count Capacity)))))).
Qed.
Local Example append_decl:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem Ydy7 {F}(s t:state 64 F)args body ls rt ev a ret:code s=Yi ->QJ.entry_call s(strlit "log_append")args body ls rt -> (exists owner value,args=[owner;value] /\eval s owner=Some(ValWord ev)) ->YH ev ->Yhw s ev a ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros Code Entry(owner&value& -> &Owner)Record(l&data&Below&Buffer&Header&List&Data&Count&Capacity)Run.
destruct Entry as(vs&Args&Lookup&Tick).
cbn[extra.OPT_MMAP]in Args;rewrite Owner in Args.
destruct(eval s value)as[val|]eqn:Read;[|discriminate Args].
injection Args as<-.
unfold lookup_code in Lookup;rewrite Code,append_decl in Lookup.
destruct(_&&_)%bool eqn:Valid in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
apply andb_true_iff in Valid as(_&Shapes);apply bool_decide_spec in Shapes.
assert(Scalar:One=shape_of val).
{ inversion Shapes as[|? ? ? ? ? Tail];subst.
inversion Tail;subst;assumption. }
destruct val as[[log]|fields|name fields];cbn[shape_of]in Scalar;try discriminate Scalar.
lazymatch type of Run with evaluate(_,?en)=_=>set(callee:=en)in Run end.
assert(E:Ya callee(strlit "e")ev).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Log:Ya callee(strlit "log")log).
{ unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Spare:w2n(n2w 0:word 64)<w2n(n2w 4:word 64))by(change(0<4);lia).
refine(YcNF callee t ev log l data(n2w 0)(n2w 4)ret Code E Log List Data Count Capacity Spare Run a _ _).
- intro Eq;apply(f_equal w2n)in Eq.
rewrite YwQ in Eq by(destruct Record as(_&Room&_);unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
lia.
- change((n2w 0*n2w 8:word 64)%w)with(n2w 0:word 64).
rewrite(proj1 WORD_ADD_0);intro Eq;subst a;lia.
Qed.
End QiS.
Module Qje.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Parameters.
Import QiS Qao Qd5 QZ QT.
Open Scope N_scope.
Lemma Yuy {F}(s t:state 64 F)ev a:YH ev ->Yhw s ev a -> (forall cell,w2n a<w2n cell ->memory t cell=memory s cell) ->Yhw t ev a.
Proof.
intros Record(l&data&Below&Buffer&Header&List&Data&Count&Capacity)Keep.
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Record as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
exists l,data;split;[exact Below|split;[exact Buffer|split;[exact Header|]]].
unfold Yl in*;repeat rewrite Keep by(rewrite YwQ by lia;lia);auto.
Qed.
Definition Ydy8(ev cell:word 64):Prop:=w2n cell<w2n ev \/cell=(ev+n2w 88)%w.
Lemma Ydy9 {F}(s t:state 64 F)ev a:YH ev ->Yhw s ev a -> (forall cell,w2n a<w2n cell ->Ydy8 ev cell ->memory t cell=memory s cell) ->Yhw t ev a.
Proof.
intros Record(l&data&Below&Buffer&Header&List&Data&Count&Capacity)Keep.
assert(Fit:w2n ev+280<=dimword 64).
{ destruct Record as(_&Room&_);unfold scratchEnd in Room.
change(dimword 64)with 18446744073709551616;lia. }
exists l,data;split;[exact Below|split;[exact Buffer|split;[exact Header|]]].
unfold Yl in*;repeat rewrite Keep by first[rewrite YwQ by lia;lia|right;reflexivity|left;rewrite YwQ by lia;lia];auto.
Qed.
End Qje.
Module Qaqq.
Import Base.
Import words.
Import panSem.
Import Qdg QiS Qje Qao QJ Qaj Qap Qaz QaH QN QT.
Open Scope N_scope.
Theorem YdyA {F}(u s:state 64 F)ev a:code u=Yi ->YH ev ->Yhw u ev a -> (forall en z value,reached preparation u Ya1 en ->Yx en=Yx u ->evaluate(Ya1,en)=(Some(panSem.Return value),z) ->forall cell,w2n a<w2n cell ->Ydy8 ev cell ->memory z cell=memory en cell) ->evaluate(preparation,u)=(None,s) ->Yhw s ev a.
Proof.
intros Code Record Logs Depth Run.
destruct(Qaz.YaC YE preparation u)as(cost&Work).
destruct(YCB u s cost Code Run Work)as[(Same&_)|(en&z&value&i&Ce&In&Call&W&Out&Cost&_&Visit)].
- exact(Yuy u s ev a Record Logs(fun cell _=>f_equal(fun m=>m cell)(f_equal fst Same))).
- apply(Ydy9 u s ev a Record Logs).
intros cell Later Region.
rewrite(f_equal fst Out:memory s=memory z),<-(f_equal fst In:memory en=memory u).
exact(Depth en z value Visit In Call cell Later Region).
Qed.
End Qaqq.
Module Qaqr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QV9 QaU QaEl Qu2 Qbc QcZ Qdg Qrj Qdu QbD QWM Qca Qao Qd5 QaI Qam QZ QU Qck Qag QJ Qaq Qaf Qac QQ QG QN QT Qdz Qc2 Qak.
Open Scope N_scope.
Local Opaque evaluate.
Local Example gas_used_decl:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Definition YdyB {F}(en:state 64 F)a:Prop:=forall site f args s body ls rt result z,YEu f=true ->YN site f args ->reached Ya1 en site s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(result,z) ->Yah result ->memory z a=memory s a.
Local Lemma YdyC {F}(s t:state 64 F)ev a off value:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yd9 ev ->off<=216 ->w2n a<w2n ev+off ->evaluate(Store(YfH(strlit "ev")off)value,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Map Current(Room&Cells)Off Below Run.
assert(Later:w2n ev+off<=w2n(ev+n2w off)%w)by(rewrite YwQ by lia;lia).
exact(Ys6 s t _ _ _(w2n ev+off)Map(YdJ s _ ev off Current)Later Run a Below).
Qed.
Theorem YdyD {F}(en t:state 64 F)ev msg ret a:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yl en ev 112=panSem.Word msg ->Yd9 ev ->w2n msg+176<=scratchStart ->scratchStart<=w2n a ->w2n a<w2n ev+192 ->YdyB en a ->evaluate(Ya1,en)=(Some(panSem.Return ret),t) ->memory t a=memory en a.
Proof.
intros Map Active Message Cells MsgFit Above Below Calls Run.
set(P:=@Ynp F a(memory en a)).
assert(Plan:Yej Ya1 en P Ya1).
{ refine(YzA Ya1 en P(Yx2 a(memory en a))Y1l YbR7 _ _ Ya1 direct_prepare_plan).
- intros p Checked s outcome z Visit Prior Eval Flow.
pose proof(path_mapped _ _ _ _ Map Visit)as Ms.
unfold Y1l in Checked;apply orb_true_iff in Checked as[Pure|Stores].
+apply(Yx2 _ _ s z);[|exact Prior].
exact(YdD no_reads YhH p Pure s z outcome(proj1 Ms)Eval).
+apply YbR6 in Stores;unfold P,Ynp in*.
pose proof(proj2(Yai _ _(proj1 active_writer_table)Ya1 en p s(proj1 Map)depth_keeps_active Visit))as Current.
rewrite Active in Current.
destruct Stores as[->|[->| ->]];pose proof(YLW _ _ _ _ _ Eval Flow)as ->.
*rewrite(YdyC s z ev a 200 _ Ms Current Cells ltac:(lia)ltac:(lia)Eval);exact Prior.
*rewrite(YdyC s z ev a 192 _ Ms Current Cells ltac:(lia)ltac:(lia)Eval);exact Prior.
*assert(EnSlot:memaddrs en(ev+n2w 112)%w).
{ rewrite(proj2 Map);apply(proj2 Cells);try lia;reflexivity. }
pose proof(Ybp0 en s ev msg(proj1 Map)Active EnSlot Message Visit)as LocalMsg.
destruct(Yl s ev 72)as[w]eqn:Read.
assert(Slot:memaddrs s(ev+n2w 72)%w).
{ rewrite(proj2 Ms);apply(proj2 Cells);try lia;reflexivity. }
pose proof(Ye4 s ev 72 w Current Slot Read)as Value.
destruct(YbQ s z _ _ _ _(Ybg s _ msg(n2w 48)LocalMsg)Value Eval)as(_&_&Keep).
rewrite Keep;[exact Prior|].
intro Eq;apply(f_equal w2n)in Eq;rewrite YwQ in Eq by(unfold scratchStart in MsgFit;change(dimword 64)with 18446744073709551616;lia);lia.
- intros p f args Checked Here s body ls rt outcome z Visit Prior Enter Eval Flow.
pose proof(YJ _ _(proj1 Map)_ _ Visit)as Code.
apply orb_true_iff in Checked as[Helper|Reader].
+unfold P,Ynp in*.
rewrite(Calls p f args s body ls rt outcome z Helper Here Visit Enter Eval Flow);exact Prior.
+apply bool_decide_spec in Reader;subst f;pose proof Enter as(vs&Args&Lookup&Tick).
pose proof(Yak s _ _ _ _ _ _ _ _ Code gas_used_decl Lookup)as ->.
apply(Yx2 _ _ s z);[|exact Prior].
exact(YdD _ YhH(Yh guestFn_frame_state_gas_used)eq_refl(set_locals ls(dec_clock s))z outcome Code Eval). }
exact(Plan en _ t(reached_root _ _)eq_refl Run Logic.I).
Qed.
Import Qje QiS.
End Qaqr.
Module Qis.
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
Import Qzk.
Open Scope N_scope.
Import QN QT Qap.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH Qcd Qaf QG.
Import SourceSemantics.
Import Qag Qck QhQ Qdg QaN Qaz.
Import Parameters.
Import Qx1 Qfv Qp4 QcQ Qhz QiS Qje Qaqq Qao.
Local Example depth_prepare_keeps_active_pair:keeps_key(strlit "ev")Ynj Ya1=true/\ keeps_key(strlit "cur_cont")Ynj Ya1=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma YdyE {F}(u s:state 64 F)key:code u=Yi ->forallb(Qag.entry_ok key Ynj)(functions guestAst)=true ->keeps_key key Ynj Ya1=true ->evaluate(preparation,u)=(None,s) ->FLOOKUP(globals s)key=FLOOKUP(globals u)key.
Proof.
intros Code Closed Keep Run.
destruct(Qaz.YaC YE preparation u)as(cost&Work).
destruct(YCB u s cost Code Run Work)as[(Same&_)|(en&z&value&i&Ce&In&Call&W&Out&Cost&_&Visit)].
- rewrite(f_equal snd Same:globals s=globals u);reflexivity.
- rewrite(f_equal snd Out:globals s=globals z).
rewrite(Yap key Ynj Closed(Ya1,en)Ce Keep _ _ Call).
change(FLOOKUP(globals en)key=FLOOKUP(globals u)key).
rewrite(f_equal snd In:globals en=globals u);reflexivity.
Qed.
Import QYX QYC.
Local Lemma YdyF {F}(en z:state 64 F)value cap:code en=Yi ->Yeq cap(globals en) ->evaluate(Ya1,en)=(Some(panSem.Return value),z) ->Yeq cap(globals z).
Proof.
intros Code Order Run.
assert(Marks:Ybqd en cap 0).
{ intros s sh tail Path _;exact(Ybqk en s cap _ Code Order Path eq_refl). }
exact(Ybqg en cap 0 Code Marks(Ya1,en)(reached_root _ _)depth_locally_safe _ _ Run Logic.I(N.le_0_l _)Order).
Qed.
Local Lemma YdyG {F}(s t:state 64 F)cap:code s=Yi ->Yeq cap(globals s) ->evaluate(preparation,s)=(None,t) ->Yeq cap(globals t).
Proof.
intros Code Order Run.
destruct(Qaz.YaC YE preparation s)as(cost&Work).
destruct(YCB s t cost Code Run Work)as[(Same&_)|(en&z&value&i&Ce&In&Call&W&Out&Cost&_&Visit)].
- rewrite(f_equal snd Same:globals t=globals s);exact Order.
- rewrite(f_equal snd Out:globals t=globals z).
apply(YdyF en z value cap Ce);[rewrite(f_equal snd In:globals en=globals s);exact Order|exact Call].
Qed.
Theorem YdyH {F}(start x:state 64 F):code start=Yi ->reached QG.entry_call start Yce x ->exists rec,FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) /\ Yeq(w2n rec)(globals x).
Proof.
intros Code At.
destruct(Ybe5 start x Code At)as(s&z&Clock&Site&Store&Same&w&Snapshot).
destruct(Ybe6 start s Code Site)as(opening&u&frame&done_&ret&Earlier&Open&Enter&Run&Kind&Msg&InData&OutData&Path&Prep).
pose proof(YJ _ _ Code _ _ Enter)as Cf.
destruct(Ybq9 frame done_ ret Cf Run)as(_&rec&Cur&Cap).
pose proof(YJ _ _ Code _ _ Path)as Cu.
assert(U:globals u=globals done_)by exact(f_equal snd OutData).
assert(P:Yeq(w2n rec)(globals s)).
{ exact(YdyG u s _ Cu ltac:(rewrite U;exact Cap)Prep). }
pose proof(YdyE u s(strlit "cur_cont")Cu(proj2 active_writer_table)(proj2 depth_prepare_keeps_active_pair)Prep)as Current.
assert(G:globals x=globals s).
{ destruct(Ybm _ _ _ _ Store)as(_&SameStore).
exact(eq_trans SameStore(f_equal snd Same)). }
exists rec;rewrite G;split;[rewrite Current,U;exact Cur|exact P].
Qed.
End Qis.
Module Qrs.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcu QdE QG QaX QJ Qaf QN QT FrameIterationWork Qab QcR Qbq QaR Qa4 Qag Qck QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qbz Qa3 Qgv.
Import Qa9A QNB Qbp Qgj Qaqm QsL QdE Ql7 Qav QmR Qp4 Qo6 Qd2 QJ Qis QkV Qcd Qao Qa2.
Local Example root_start_cap:excludes_site YEi neutral Qcd.start_call=true/\check_live false Qcd.start_call=true/\Yq8 Qcd.start_call.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example epilogue_cursor_keys:forallb(fun k=>call_global_check k(preserves_key k 18)QdE.epilogue_call) [strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont"]=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdyI {F}(start head:state 64 F):code start=Yi ->reached QG.entry_call start driver head ->Ybq8(globals head).
Proof.
intros C At;destruct(YcMe _ _ C At)as(x&y&_&_&Xt&Run&End).
destruct(YdyH start x C Xt)as(rec&Cur&Order).
pose proof(YJ _ _ C _ _ Xt)as Cx;destruct root_start_cap as(Ex&Live&Safe).
rewrite(f_equal snd End:globals head=globals y);exists rec;split.
- rewrite(Yap _ _(proj2 active_writer_table)(Qcd.start_call,x)Cx eq_refl _ _ Run);exact Cur.
- exact(Y08 Qcd.start_call x y(w2n rec)None Cx Ex Live Safe Order Run I).
Qed.
Lemma YdyJ {F}(s fin:state 64 F)key:List.In key[strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "cur_cont"] ->code s=Yi ->reached YR s Qcu.finish_body fin ->FLOOKUP(globals fin)key=FLOOKUP(globals s)key.
Proof.
intros Key C Inside.
change(reached(Dec(strlit "done")One(panLang.Const(n2w 0))(Seq YeC Ybo))s Qcu.finish_body fin)in Inside.
destruct(Ya5 _ _ _ _ Inside)as[(Bad&_)|(q&en&Edge&More)];[discriminate Bad|];inversion Edge;subst.
match goal with R:eval s(panLang.Const _) =Some _|- _=>injection R as<- end.
change(reached(Seq YeC Ybo)(YaX s)Qcu.finish_body fin)in More.
destruct(Ya5 _ _ _ _ More)as[(Bad&_)|(q&v&Next&Tail)];[discriminate Bad|];inversion Next;subst.
- exact(False_rect _(YbMi(YaX s)fin C Tail)).
- match type of Tail with reached _ ?m _ _=>rename m into mid end.
match goal with P:evaluate(_,_)=(None,mid) |- _=>rename P into Selected end.
pose proof(YbMk _ _ _ C Selected Tail)as Frame.
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Selected)C).
destruct(YbMq mid fin Cm Tail)as(ep&Run&Child).
pose proof(f_equal snd(YbMp ep fin(eq_trans(evaluate_code_invariant _ _ _ _ Run)Cm)Child))as Eq.
change(globals fin=globals ep)in Eq;rewrite Eq.
assert(Same:FLOOKUP(globals ep)key=FLOOKUP(globals mid)key).
{ pose proof epilogue_cursor_keys as All;rewrite forallb_forall in All.
exact(YbN key _(YbK key 18)QdE.epilogue_call(All key Key)mid ep None Cm Run). }
rewrite Same.
change(FLOOKUP(globals(Yj mid))key=FLOOKUP(globals s)key);now rewrite Frame.
Qed.
End Qrs.
Module Qaqs.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa9B Qag Qex FrameIterationWork QN QT QJ Qab Qbd QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qp4 Qv2 Qo6 Qd2 Qch QmR Qav Qbd Qtb Qaqn.
Definition YdyK n:=match Yge(n2w(N.of_nat n))dispatcher with|Some(_,Some p)=>excludes_site YEi neutral p&&check_live false p&&forallb(fun key=>keeps_key key(fun _=>true)p)YJJ|_=>false end.
Example classified_cursor_routes:forallb(fun n=>YbN0(N.of_nat n)||YdyK n)YAT=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdyL {F}(s t:state 64 F)(b:word 8)r:code s=Yi ->Ya s(strlit "op")(w2w b:word 64) ->YbN0(w2n b)=false ->Ybq8(globals s) ->evaluate(dispatcher,s)=(r,t) ->Yb2a r ->Ybq8(globals t).
Proof.
intros C Op Ordinary(rec&Cur&Order)Run Res.
assert(Lim:w2n b<256)by exact(w2n_lt b).
assert(Ok:YdyK(N.to_nat(w2n b))=true).
{ assert(In:List.In(N.to_nat(w2n b))YAT)by(apply List.in_seq;lia).
pose proof((proj1(forallb_forall _ _))classified_cursor_routes _ In)as Q;change(YbN0(N.of_nat(N.to_nat(w2n b)))||YdyK(N.to_nat(w2n b))=true)in Q;now rewrite N2Nat.id,Ordinary in Q. }
unfold YdyK in Ok;rewrite N2Nat.id in Ok.
destruct(YbN3 s(w2n b)Lim Op)as(n&body&Path&Same&_);rewrite Path in Ok.
apply andb_true_iff in Ok as[Both Keys];apply andb_true_iff in Both as[Ex Live].
exists rec;split;[rewrite(Ydx8 s t b r C Op Ordinary Run);exact Cur|].
rewrite Same in Run;exact(Y08 body s t(w2n rec)r C Ex Live((proj1(forallb_forall _ _))Keys)Order Run Res).
Qed.
Import QaR Qa4 Qbq QaH.
End Qaqs.
Module Qaqt.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qag Qdu Qav Qab QJ QN QT QcF.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaqm Qp4 Qv2 Qd2 Qo6 QmR.
Definition cursor_leaf p:=Ydx6 p&&excludes_site YEi neutral p&&check_live false p&&forallb(fun key=>keeps_key key(fun _=>true)p)YJJ.
Fixpoint cursor_callee fuel f:bool:=if bool_decide(f=strlit "frame_open" \/f=strlit "alloc")then true else match FLOOKUP Yi f with Some(_,(p,_))=>match fuel with O=>cursor_leaf p|S d=>Ye8 cursor_leaf(cursor_callee d)p end|None=>false end.
Section Activation.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Code:code start=Yi.
Let P(s:state 64 F):=Ybq8(globals s).
End Activation.
Import FrameIterationWork Qex Qa4 QaR Qbq QaH.
End Qaqt.
Module Qaqu.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaqt Qp4 QaR Qa4 FrameIterationWork Qab QN QJ Qbq QaH Qcu QU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QT QCC Qw4 QbD QAr Qoz Qp4.
Import lemmas.
Local Definition frame_call:=Y4A(strlit "frame_mem_release")(Yb5t continuation_pair).
Section Writes.
Context {F:Type}(en:state 64 F).
Let P(s:state 64 F):=Ybq8(globals s).
Let keeps:=Yej finish_body en P.
Hypothesis C:code en=Yi.
Definition YdyM:=forall s old v,reached finish_body en YYj s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord old) ->eval s(panLang.Load One(increment(strlit "rec")(n2w 8)))=Some v ->exists prev,v=ValWord prev/\w2n old<=w2n prev.
Local Lemma ordered_pop:YdyM ->keeps YYj.
Proof.
intros Pop s r t At(old&Cur&fp&sp&Fp&Sp&Range)Run Flow.
rewrite evaluate_eqn in Run;cbn[YYj evaluate_body]in Run.
destruct(eval s _)as[v|]eqn:V in Run;[|injection Run as<- <-;contradiction].
destruct(Pop s old v At Cur V)as(prev& -> &Bound).
destruct(is_valid_value _ _ _ _)in Run;[|injection Run as<- <-;contradiction];injection Run as<- <-;exists prev;split.
- cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity.
- exists fp,sp;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);split;[exact Fp|split;[exact Sp|lia]].
Qed.
End Writes.
Import Qgv Qbq QaH.
End Qaqu.
Module Qvh.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QgV QmJ.
Open Scope N_scope.
Import QaMt Qa4.
Import QgI Qai QaH Qex Qa3 QG QT QN QJ QgV Q5p QmJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque YcAA baselineSubmission YWt.
Import Qaqt Qaqu QZ8 Qb1.
Definition YdyN {F}(start:state 64 F)credit:=forall lower,YB QG.entry_call start lower ->YA QG.entry_call start lower ->forall h,lower<=clock h+1 ->reached QG.entry_call start driver h ->exists n,YAn 1 h=Some n/\n<=credit.
Lemma YdyO {F}(start:state 64 F):YcMg start ->YdyN start YWw.
Proof.
intros Roots lower U P h Time Head;pose proof(Roots lower U P h Time Head)as Root.
destruct(YbNC h Root)as(n&Pot&Max);exists n;split;[|exact Max].
destruct Root as(ev&rec&E&R&K).
assert(Chain:spill_chain h ev rec[(ev,rec)])by(now constructor).
assert(Eq:Yg1 h[(ev,rec)]=n).
{ apply(YE5 h);[exists ev,rec,[(ev,rec)];auto 8|exact Pot]. }
unfold YAn,YcBz;rewrite E,R;cbn[ValWord].
rewrite(YcC1 _ _ _ _ Chain 1 ltac:(reflexivity));cbn[option_map];now rewrite YcC5,Eq.
Qed.
End Qvh.
Module Qaqv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qa7 Qbg QY QaW Qgy QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qan Qdh QcH QaW QuP Qgy Qbg QnX.
Local Opaque functions keeps_key Qag.entry_ok YFg forallb.
Import QcY Qks Qjb QlU QcH Qan QcX.
Local Definition YdyP(p:prog 64):bool:=match p with|DecCall k _ f _(panLang.Return(Var Local x))=>bool_decide(k=strlit "a" /\f=strlit "ws_get_account_optional" /\x=k) |_=>false end.
Definition YdyQ:=outside_names(map strlit["get_pre_tx_account";"idx_start_account";"incorporate_tx_into_block";"update_builder_from_tx";"account_deployable";"account_exists";"account_exists_and_is_empty";"calculate_delegation_cost";"check_transaction";"clear_account_preserving_balance";"create_ether";"create_finish";"depth0_prepare";"execute_block";"ext_code_of";"finish_child";"frame_prologue";"frame_start";"generic_call";"generic_create";"get_account";"get_account_optional";"get_pre_state_account";"get_pre_state_account_optional";"increment_nonce";"is_account_alive";"move_ether";"op_balance";"op_call";"op_callcode";"op_create";"op_create2";"op_delegatecall";"op_dispatch";"op_extcodecopy";"op_extcodehash";"op_extcodesize";"op_selfbalance";"op_selfdestruct";"op_sstore";"op_staticcall";"prepare_dispatch";"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";"process_message_call";"process_transaction";"process_unchecked_system_transaction";"process_withdrawals";"run_frames";"set_account_balance";"set_code";"set_delegation";"set_storage";"start_child";"validate_authorization_checks"]).
Example witness_after_init_checked:forallb(cut_entry Yea YdyP YdyQ)(functions guestAst)=true/\ Yfu Yea YdyP YdyQ QG.entry_call=true/\ Yfu Yea YdyP YdyQ after_block_read=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdyR input ctxt s0 k sys p u:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read sys ->reached after_block_read sys p u ->exists bs ptr,FLOOKUP(globals u)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals u)YaG=Some(ValWord ptr) /\w2n ptr+64<=w2n bs/\w2n YG<=w2n bs.
Proof.
intros D start Root Later;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct witness_after_init_checked as(Closed&Safe&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _ C Safe Bad Root)as(q&st&K&Visit&From).
pose proof(Yc3 Yea _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
destruct(YcvU input ctxt s0 k st D Visit)as(bs&ptr&B&P&Fit).
destruct(YcTf input ctxt s0 k st D Visit)as(hp&H&Hi&owner&tab&B' &Slot&Floor&_);rewrite B in B';injection B' as<-.
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YJ _ _ C _ _ Visit)as Cs.
assert(Stable:keeps_key YaG Ytq YeH=true)by(vm_compute;reflexivity).
exists bs,ptr;split;[rewrite(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)Full));exact B|split;[rewrite(proj2(Yai _ _(proj1 nibble_key_checked)_ _ _ _ Cs Stable Full));exact P|exact(conj Fit Floor)]].
Qed.
End Qaqv.
Module Qaqw.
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
Import Qzk.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import Qab.
Local Opaque evaluate.
Import QaH QG.
Import SourceSemantics.
Import Qag QhQ Qdu Qao Qlo Qav Qbp.
Import asm.
Import panLang.
Import Parameters.
Import SourceSemantics Parameters.
Import QF5 QxB QWM Qhx QaMl Qhp QcX QaP QbF Qhf QaM QBI QaYa Qav.
Section BeforeTarget.
Variable key:mlstring.
Variables(allow:funname->bool)(mark:prog 64->bool).
Hypothesis Closed:forallb(Qag.entry_ok key allow)(functions guestAst)=true.
Fixpoint YBi(p:prog 64):bool:=if mark p then true else match p with|Dec _ _ _ q=>YBi q|Seq a q=>keeps_key key allow a&&YBi q|DecCall _ _ f _ q=>allow f&&YBi q|_=>false end.
Lemma YdyS {F} goal(u:state 64 F)p s:caller_path mark goal u p s ->code s=Yi ->YBi p=true ->FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intros Path;induction Path;intros C Safe;[reflexivity| | |].
- cbn[YBi]in Safe;rewrite H in Safe;exact(IHPath C Safe).
- cbn[YBi]in Safe;rewrite H in Safe;apply andb_true_iff in Safe as[A B].
assert(Cm:code mid=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ H0);exact C).
rewrite(IHPath Cm B);exact(Yap key allow Closed(a,s)C A _ _ H0).
- cbn[YBi]in Safe;rewrite H in Safe;apply andb_true_iff in Safe as[A B].
assert(Cm:code mid=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ H1);exact C).
rewrite(IHPath Cm B);change(FLOOKUP(globals mid)key=FLOOKUP(globals s)key).
exact(Yap key allow Closed(pc,set_locals ls(dec_clock s))C(YBv key allow Closed _ _ _ _ _ _ C H0 A)_ _ H1).
Qed.
End BeforeTarget.
Definition YdyT:=Eval vm_compute in grow_preparation 14[strlit "ws_account_leaf";strlit "alloc"].
Definition YdyU f:=existsb(fun g=>bool_decide(f=g))YdyT.
Definition YdyV:=Yh guestFn_ws_get_account_optional.
Example predecode_key_checks:forallb(Qag.entry_ok(strlit "scratch_ptr")YdyU)(functions guestAst)=true/\ YBi(strlit "scratch_ptr")YdyU YcOC YdyV=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YdyW f:=Yrx f&&negb(bool_decide(f=strlit "ws_get_account_optional")).
Example decoder_spine_checks:forallb(YaF YcOC YdyW)(functions guestAst)=true/\ checked_spine YcOC YdyW YdyV=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YdyX {F}(s u:state 64 F):code s=Yi ->reached after_block_read s Yws u ->FLOOKUP(globals u)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr").
Proof.
intros C At.
destruct(YcvM YIr YcOA s u Yws(proj1 decode_sources)eq_refl eq_refl eq_refl C At eq_refl)as(m&Visit&Ed).
destruct(seq_child_cases _ _ _ _ _ Ed)as[[_ ->]|[Bad _]];[|discriminate Bad].
destruct(Ya5 _ _ _ _ Visit)as[(Bad&_)|(q&v&Edge&Tail)];[discriminate Bad|].
change(child_run(DecCall(strlit "a")One(strlit "ws_get_account_optional")[Var Local(strlit "addr")](panLang.Return(Var Local(strlit "a"))))s q v)in Edge.
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&_)end.
assert(Fn:FLOOKUP Yi(strlit "ws_get_account_optional")=Some([(strlit "addr",One)],(YdyV,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- _ _|discriminate Look].
exact(YdyS _ _ _(proj1 predecode_key_checks)_ _ _ _(YWj _ _(proj1 decoder_spine_checks)_(proj2 decoder_spine_checks) (set_locals ls(dec_clock s))m YcOA C Tail eq_refl)C(proj2 predecode_key_checks)).
- destruct(Ya5 _ _ _ _ Tail)as[(Bad&_)|(q&z&Bad&_)];[discriminate Bad|inversion Bad].
Qed.
End Qaqw.
Module Qaqx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QDl QcX Qye Qav QaP QaU QaY QeZ Qgc QQ QhA Qaf Qaq QJ QlW QN QG QCX Qan QY.
Open Scope N_scope.
Example only_witness_hash:excludes_site Ybpn Ype after_block_read=true.
Proof. vm_compute;reflexivity. Qed.
Lemma witness_hash_site {F}(en s:state 64 F)p args:code en=Yi ->reached after_block_read en p s ->YN p(strlit "keccak256")args ->hash_site p=true.
Proof.
intros C At Here;pose proof(YaU _ _(proj1 only_dispatch_hash)_ _ _ _ C only_witness_hash At)as Good.
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];lazymatch type of Good with Ybpn ?p=false=>change(negb(hash_site p)=false)in Good end;exact(proj1(Bool.negb_false_iff _)Good).
Qed.
Example hash_avoids_evm_error:evm_safe_callee 6(strlit "keccak256")=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdyY {F}(start en s t:state 64 F)p args b ls rt r:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_block_read en ->reached after_block_read en p s ->YN p(strlit "keccak256")args ->QJ.entry_call s(strlit "keccak256")args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(r,t) ->Yah r ->forall frame,(forall a,cells frame a ->scratchStart<=w2n a) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros M Base Root At Here Enter Run Flow frame High Own.
pose proof(reached_trans _ _ _ _ _ _ Root At)as All.
pose proof(YJ _ _(proj1 M)_ _ All)as C.
pose proof(witness_hash_site en s p args(YJ _ _(proj1 M)_ _ Root)At Here)as Mark.
pose proof(YbpP _ _ _ _ _ _(proj1 hash_sources)eq_refl(proj1 M)All Mark)as ->.
destruct Here as(_& <-);destruct Enter as(vs&A&L&Tick);rewrite C in L.
destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yn2 6 _ hash_avoids_evm_error _ _ _ _ L(set_locals ls(dec_clock s))t ex C Run). }
destruct(Ybpp start s M Base All)as(out&Out&Fit).
destruct(Ybpr start s YLz M Base eq_refl All)as(St&Pad&As&Ap&Sroom&Proom).
assert(Top:w2n YG<=scratchStart)by(change(2701132496<=2952790016);lia).
assert(Limit:scratchStart<dimword 64)by(change(2952790016<18446744073709551616);lia).
change(extra.OPT_MMAP(eval s)Ybpj=Some vs)in A;cbn[Ybpj extra.OPT_MMAP eval]in A;rewrite Out in A;destruct(FLOOKUP(locals s)(strlit "addr"))as[x|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?entry)=_=>refine(YbnG entry t Yc1 Yc0 out 20 v C St Pad _ _ ltac:(change(20<18446744073709551616);lia)As Ap ltac:(lia)ltac:(lia)ltac:(lia)Run frame _ Own)end.
all:try exact Own;try reflexivity.
all:unfold Yy6,YiA,YnO;repeat split;intros a Cell Over;specialize(High _ Cell);lia.
Qed.
End Qaqx.
Module Q6d.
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
Import QBI QcX Qag QaMl Qye Qaw Qah QaP QaMs QyI QQ QWM QcY Qai Qaqw Qaf Qgv Qaq QJ QY QN Qae QaMm QG Qak Qhp QaYc Qaqx Qad QhG.
Open Scope N_scope.
Local Opaque guestAst Yi evaluate.
Theorem YdyZ input ctxt s0 k st last rv nib addr base sp lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start after_block_read st ->scratchStart<=w2n addr ->Yn st base ->w2n base<=w2n Yy ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock last ->FLOOKUP(globals st)YaG=Some(ValWord nib) ->w2n nib+64<=w2n addr ->evaluate(after_block_read,st)=(Some(panSem.Return rv),last) ->memory last addr=memory st addr.
Proof.
intros D start Root Floor Hp Fit Sp Cap U Saved Cut Nib Below Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(Yac _ _ _ D)as Base.
pose proof(YJ _ _(proj1 M)_ _ Root)as C.
apply(YkF st last addr rv C);[|exact Run];split.
- intros site f xs Sem Here;unfold Ycv1 in Sem;apply Bool.orb_true_iff in Sem as[H|H];apply bool_decide_spec in H;subst f;intros u b ls rt r t At Prior Enter E Flow;pose proof At as Visit.
+refine(YdyY start st u t site xs b ls rt r M Base Root Visit Here Enter E Flow(Yja addr(memory st addr))_ Prior);intros a Eq;change(a=addr)in Eq;subst;exact Floor.
+pose proof(reached_trans _ _ _ _ _ _ Root Visit)as All;assert(Lane:=YcPR start u site xs _ ls rt M Base All Here Enter).
assert(Mark:YIr site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(YbpP _ _ _ _ _ _(proj1 decode_sources)eq_refl(proj1 M)All Mark)as ->.
pose proof(Yxf _ _ _ _ At)as Time;rewrite Run in Time;cbn[snd]in Time.
destruct(YcvS start st u base lower M Base U Saved Root Hp Fit At ltac:(lia))as(hp&fp&sc&Ptr&Ord&_).
assert(Arenas:YcOo(set_locals ls(dec_clock u))addr).
{ exists hp,fp,sc;split;[exact Ptr|split;[exact Ord|]].
destruct(proj2 Ptr)as(_&S);rewrite(YdyX st u C At),Sp in S;injection S as<-;exact Cap. }
assert(Fields:YcOn(set_locals ls(dec_clock u))).
{ split;[|exact Lane];intros i e field_state val In Seen Read.
assert(Cs:code u=Yi)by exact(YJ _ _(proj1 M)_ _ All).
pose proof Enter as(vs&Args&Look&Tick);pose proof(Yak _ _ _ _ _ _ _ _ _ Cs decoder_code Look)as Eq;subst b.
exact(YcOy start u field_state Yws xs _ ls rt i e val(proj1 M) (YYt input ctxt s0 k D)All Here Enter Seen Read). }
unfold Ynp in*;rewrite(YcOq start u t Yws xs b ls rt r addr M Base All Here Enter Floor Arenas Fields E Flow);exact Prior.
- intros site u f xs b ls rt At Here Fixed Enter;apply bool_decide_spec in Fixed;subst f.
pose proof(proj2(Yai YaG Yrx(proj1 witness_nibble_key)_ _ _ _ C(proj2 witness_nibble_key)At))as G.
apply(YcvX st u site xs b ls rt nib addr C At Here Enter);[rewrite G;exact Nib|exact Below].
Qed.
End Q6d.
Module Qaqy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Ql7 QcX QT QcQ Qcj Qav QiP QkC QmR QQ Qd2 QfT QdC QJ QN Qo6 QRt QG QlJ.
Open Scope N_scope.
Local Definition observe_account_witness(p:prog 64):bool:=match p with DecCall k One f[Var Local addr] (panLang.Return(Var Local x)) =>bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a") |_=>false end.
Local Example witness_observer_checked:forallb(YaF observe_account_witness YmW)(functions guestAst)=true/\ forallb(YaF observe_account_witness QkC.writer_family)(functions guestAst)=true/\ forallb(YaF observe_account_witness YjX)(functions guestAst)=true/\ excludes_site observe_account_witness YjX YgB=true/\ observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example prologue_scratch_checker:excludes_site YEi neutral prologue=true/\ check_live false prologue=true/\Yq8 prologue.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi.
Theorem Ydya {F}(en st:state 64 F)cap:code en=Yi ->Yeq cap(globals en) ->reached prologue en after_block_read st ->Yeq cap(globals st).
Proof.
intros Code Order Visit.
destruct witness_observer_checked as(Closed&_&_&_&Mark).
destruct prologue_scratch_checker as(Stable&Live&Safe).
exact(Yd9x prologue en st cap after_block_read observe_account_witness Closed Code Stable Live Safe Order Visit Mark).
Qed.
Theorem Ydyb {F}(start st:state 64 F):mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start after_block_read st ->YgH st.
Proof.
intros Map Base Visit;destruct witness_observer_checked as(_&Writers&Init&First&Mark).
exact(Ydb2 start st observe_account_witness after_block_read Map Base Writers Init eq_refl eq_refl First Mark Visit).
Qed.
End Qaqy.
Module QXi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcX QT Qav QiP QkC QfT QJ QlJ.
Open Scope N_scope.
Local Definition observe_account_witness(p:prog 64):bool:=match p with DecCall k One f[Var Local addr] (panLang.Return(Var Local x)) =>bool_decide(k=strlit "a")&&bool_decide(f=strlit "ws_get_account_optional")&&bool_decide(addr=strlit "addr")&&bool_decide(x=strlit "a") |_=>false end.
Local Example witness_observer_checked:forallb(YaF observe_account_witness YmW)(functions guestAst)=true/\ forallb(YaF observe_account_witness QkC.writer_family)(functions guestAst)=true/\ forallb(YaF observe_account_witness YjX)(functions guestAst)=true/\ excludes_site observe_account_witness YjX YgB=true/\ observe_account_witness after_block_read=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qaqy.
Local Definition deposit:=Yh guestFn_create_finish.
End QXi.
