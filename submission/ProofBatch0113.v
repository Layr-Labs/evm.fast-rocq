From Candidate Require Import ProofBatch0078 ProofBatch0029 ProofBatch0076 ProofBatch0075 ProofBatch0069 ProofBatch0070 ProofBatch0040 ProofBatch0047 ProofBatch0006 ProofBatch0011 ProofBatch0007 ProofBatch0012 ProofBatch0000 ProofBatch0024 ProofBatch0013 ProofBatch0039 ProofBatch0052 ProofBatch0014 ProofBatch0002 ProofBatch0003 ProofBatch0074 ProofBatch0053 ProofBatch0054 ProofBatch0051 ProofBatch0061 ProofBatch0046 ProofBatch0037 ProofBatch0036 ProofBatch0018 ProofBatch0055 ProofBatch0034 ProofBatch0001 ProofBatch0068 ProofBatch0057 ProofBatch0071 ProofBatch0035 ProofBatch0028 ProofBatch0023 ProofBatch0010 ProofBatch0038 ProofBatch0032 ProofBatch0026 ProofBatch0079 ProofBatch0073 ProofBatch0044 ProofBatch0072 ProofBatch0080 ProofBatch0025 ProofBatch0059 ProofBatch0065 ProofBatch0056 ProofBatch0067 ProofBatch0062 ProofBatch0089 ProofBatch0111 ProofBatch0112 ProofBatch0093 ProofBatch0105 ProofBatch0104 ProofBatch0103 ProofBatch0020 ProofBatch0060 ProofBatch0077 ProofBatch0009 ProofBatch0063 ProofBatch0049 ProofBatch0019 ProofBatch0021 ProofBatch0022 ProofBatch0081 ProofBatch0084 ProofBatch0082 ProofBatch0041 ProofBatch0004 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0045 ProofBatch0058 ProofBatch0090 ProofBatch0066 ProofBatch0101 ProofBatch0095 ProofBatch0064 ProofBatch0008 ProofBatch0005 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0094 ProofBatch0085 ProofBatch0083 ProofBatch0091 ProofBatch0086 ProofBatch0106 ProofBatch0092 ProofBatch0097 ProofBatch0098 ProofBatch0096 ProofBatch0102 ProofBatch0100 ProofBatch0108 ProofBatch0109 ProofBatch0110 ProofBatch0099.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation.
From InitE.Guest Require Ast HostMemory.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Stdlib.Sorting Require Permutation.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
Module Qc5n.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QJ QQ QbX Qab QiG Qay Qg2 QN QT QaX Qw9 QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa7 Qjj Qbk Qay QaT Qau Qg2 QJ Qeg.
Import alignment.
Import Q2q.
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
Import QN QT QQ QaP QhS Qeg QJ Qms QG Qhi Qgq Qj0 Qab.
Import alignment.
Import Qh8 QlP QnZ Qn0.
Import QaZ Qp2 Q0a QZO QaN7 Qnk Qj0 Qo9 Qa0 Qa7 Qau Qbk QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QwS Qlr.
  Lemma YhUB {F}(s:state 64 F)hp owns bs tx arr old others:Yh1 s hp owns bs tx arr old others ->Yh1 s hp(fun b k=>owns b k \/YDq bs arr b k)bs tx arr old others.
Proof.
intros(H&A&Max&B&T&O&R&Strong& (G&Peer) &ND&Apart&Bounds&L&K&U&Bs&Tx).
split;[exact H|split;[exact A|split;[exact Max|split;[exact B|split;[exact T|split;[exact O|split;[exact R|split;[exact Strong|split]]]]]]]].
- split;[|exact Peer];intros r I;split;[exact(proj1(G r I))|].
intros b n c k[Owned|Gap];[exact(proj2(G r I)b n c k Owned)|exact(Apart r I b n c k Gap)].
- split;[exact ND|split;[exact Apart|split]].
+intros b n[Owned|(-> & ->)];[exact(Bounds b n Owned)|unfold Ydk;lia].
+exact(conj L(conj K(conj U(conj(or_introl Bs)(or_introl Tx))))).
Qed.
Import Qb9Q.
Theorem YhUC {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec:mapped initial ->reached QG.entry_call initial(YBt off)s ->List.In bspec(block_rows++[YaJ]) ->record_offset bspec=off ->List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->Yh1 s hp owns bs ts arr old others ->evaluate(YBt off,s)=(None,t) ->Ycd owns s t.
Proof.
intros M At Ib Ob It Ot Wd Top Run.
destruct(Yf2m initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd Top Run)as(h&pre&dst&post&a&_&_&_&_&Keep&_).
intros b n x O C;exact(Keep b n x(or_introl O)C).
Qed.
Theorem YhUD {F}(initial x y:state 64 F)hp owns bs ts arr old others:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route Yew6(Yh guestFn_merge_tx_into_block)x Ywx y ->Yh1 x hp owns bs ts arr old others ->Ycd owns x y.
Proof.
intros M At Route T0.
rewrite installed_union_order in At,Route;cbn[fold_right Y03]in At,Route.
destruct Route as(q1&u1&D1&E1&q2&u2&D2&E2&q3&u3&D3&E3&q4&u4&D4&E4&q5&u5&D5&E5&Q& <-).
cbn[descend]in D1;injection D1 as<-.
destruct(YMZ initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1&R1).
pose proof(YhUC initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T0 R1)as K1.
destruct(Yew5 initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T0 R1)as(h1&o1&L1&T1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as<-.
destruct(YMZ initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2&R2).
pose proof(YhUC initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T1 R2)as K2.
destruct(Yew5 initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T1 R2)as(h2&o2&L2&T2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as<-.
destruct(YMZ initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3&R3).
pose proof(YhUC initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T2 R3)as K3.
destruct(Yew5 initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T2 R3)as(h3&o3&L3&T3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as<-.
destruct(YMZ initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4&R4).
pose proof(YhUC initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T3 R4)as K4.
destruct(Yew5 initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T3 R4)as(h4&o4&L4&T4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as<-.
destruct(YMZ initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5&R5).
pose proof(YhUC initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T4 R5)as K5.
destruct(Yew5 initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T4 R5)as(h5&o5&L5&T5).
intros b n a O Cw;rewrite(K5 b n a O Cw),(K4 b n a O Cw),(K3 b n a O Cw),(K2 b n a O Cw);exact(K1 b n a O Cw).
Qed.
End Qc5n.
Module Qc5o.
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
Import Qa7 Qau QT QU QN Qhi Qab QaT QJ Qaf.
Import Qeg Qawq.
Import SiteTracker.
Import Permutation.
Import Qawt.
Import lemmas.
Import Qb9J Qb9K Qb9L.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qawt Qawq Qf2 QcY Qab QwS Qb9M Qlr.
Theorem YhUE {F}(root:prog 64)(start:state 64 F)owns bs ts arr o b:code start=Yi -> (forall u v r flag key src,reached root start YMn u ->FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->evaluate(YMn,u)=(r,v) ->YYv r ->Yf2Q owns bs ts arr o b key src(Yl u) ->YR3 owns bs ts arr o b(Yl v) /\Ycd owns(Yl u)(Yl v)) ->forall s t r,reached root start storage_body s ->FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->evaluate(storage_body,s)=(r,t) ->YYv r ->YR3 owns bs ts arr o b(Yl s) ->YR3 owns bs ts arr o b(Yl t) /\Ycd owns(Yl s)(Yl t).
Proof.
intros C0 Arm s t r R Lo Lb E N Inv.
rewrite storage_body_iteration in R,E.
pose proof(YJ _ _ C0 _ _ R)as C.
unfold YYt in R,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact(False_ind _ N)].
destruct(clock s=?0)eqn:Cl;[injection E as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]pc ls sh)by(exists vs;auto).
destruct(YeGG s pc ls sh C Entry)as(-> &aw&idx&Ho&Lt&Li).
rewrite fix_clock_evaluate in E.
destruct(evaluate(Yh guestFn_htab_item,set_locals ls(dec_clock s)))as[res u0]eqn:Run.
destruct res as[[| | | |v| |]|];try solve[injection E as<- <-;exact(False_ind _ N)].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
destruct(evaluate(YeGF,set_var(strlit "s")v(set_locals(locals s)u0)))as[r' z]eqn:Tail;injection E as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Same:Yl u0=Yl en)by exact(YDy(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))_ Qb9L.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in*.
assert(Fu:Yl u=Yl s)by(change(Yl u0=Yl s);rewrite Same;reflexivity).
assert(Ru:reached root start YeGF u)by(eapply reached_child;[exact R|exact(continuation_run _ _ _ _ _ s _ _ _ v u0 Entry Run S1 S2)]).
assert(Back:forall z',Yl z'=Yl u ->YR3 owns bs ts arr o b(Yl z')).
{ intros z' Fz;apply(Yf2P _ _ _ _ _ _ s z');[rewrite Fz;exact Fu|exact Inv]. }
destruct(Yf2K u z r' Tail N)as[Fz|(w&r1&z1&G&Nz&Arm1&N1&Fz)]; [split;[exact(Back z Fz)|change(Ycd owns(Yl s)(Yl z));rewrite Fz,Fu;unfold Ycd;intros;reflexivity]|].
destruct Inv as(x0&Fx&h&old&others&Src&bw&ow&Tx&Eb&Cb&Eo&Co&SrcP&Ov&Iv&Lnk).
assert(Ea:aw=ow)by(unfold Ya in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(Yf2T x0 en(eq_trans Fx eq_refl))as(Dm&Mm).
destruct(Yf2S x0 h owns bs ts arr old others ow Tx Co)as(q&_&Aq&Rq).
destruct(Yf2R x0 h q Rq)as(keys&stride&K&S);rewrite Aq in K,S.
assert(Ien:Y91 en ow Src)by exact(Yf2B x0 en ow Src Dm Mm Iv).
destruct(Yf2M en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S)Ien Run)as[->|(key&src& -> &Psrc&Krow)].
- exfalso;apply Nz;cbn[YeGE eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G.
cbn in G;injection G as<-;reflexivity.
- assert(Rg:reached root start YMn u).
{ assert(Hb:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _)) (branch_run _ YMn panLang.Skip u w G))as Rb.
rewrite Hb in Rb;exact Rb. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(YR3 owns bs ts arr o b(Yl z) /\Ycd owns(Yl s)(Yl z));rewrite Fz,<-Fu.
apply(Arm u z1 r1(n2w 1)key src Rg);[rewrite Lu;[exact Lo|discriminate]|rewrite Lu;[exact Lb|discriminate]| |exact Qb9L.one_nonzero|exact Arm1|exact N1|].
+cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(Yf2T en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx&Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yf2U en x0 _ _ Dx Mx Krow)].
Qed.
End Qc5o.
Module Qc5p.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QJ Qaf QQ QY QbX Qab QiG Qay Qg2 QN QT QaX Qw9 QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa7 Qjj Quu Qbk Qay QaT Qau Qg2 QJ Qeg.
Import alignment.
Import Q2q Quu.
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
Import QN QT QQ QaP QhS Qeg QJ Qaf Qms QG Qhi Qgq QY Qj0 Qab.
Import alignment.
Import Qh8 QlP QnZ Qn0.
Import Qp2 QwM Q0a QZO QaN7 Qnk Qj0 Qo9 Qa0 Qa7 Qau Qbk QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QwS Qb9I Qb9K Qb9M Qawq Q0j QwM QbJ QHP.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation Yp1:=(Yh guestFn_htab_get).
Import Qb9N Qb9O Qby.
Import Qb9P.
Import Qb9Q Qc5n Qc5o Qlr.
Definition YhUF {F}(z:state 64 F)owns bs ts arr:=exists w h old others,Yl w=Yl z/\Yh1 w h owns bs ts arr old others.
Theorem YhUG {F}(initial x y z:state 64 F)h owns bs ts arr old others Src bw ow ret:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->reached(Yh guestFn_merge_tx_into_block)x Ywx y ->Yh1 y h owns bs ts arr old others ->YUB y h old others Src bs ts bw ow ->evaluate(Ywx,y)=(Some(panSem.Return ret),z) ->YeZ z bs arr/\Ycd owns y z/\YhUF z owns bs ts arr.
Proof.
intros M At Ry Ty(Cb&Co&SrcP&Own&Iv&Lnk)Run.
pose proof(YJ _ _(proj1 M)_ _ At)as Cx.
destruct storage_declarations as(_&Eo&Eb).
destruct(Yf2I _ x y z(fun o b st=>YR3 owns bs ts arr o b st/\Ycd owns y st)ret Cx Ry)as(o&b& (w&Fw&h' &o' &ot&Src' &bw' &ow' &Tw&_) &Kept);[|exact Run|].
- intros o b Ro Rb.
destruct(load_word y _ o ltac:(rewrite<-Eo;exact Ro))as(ow2& ->).
destruct(load_word y _ b ltac:(rewrite<-Eb;exact Rb))as(bw2& ->).
pose proof Ty as(_&_&_&Gb&Gt&_).
pose proof(Yf2J y _ bs bw2 Gb ltac:(rewrite<-Eb;exact Rb))as Cb2.
pose proof(Yf2J y _ ts ow2 Gt ltac:(rewrite<-Eo;exact Ro))as Co2.
rewrite Cb in Cb2;injection Cb2 as<-;rewrite Co in Co2;injection Co2 as<-.
split.
+split;[|unfold Ycd;intros;reflexivity]. exists y;split;[reflexivity|].
exists h,old,others,Src,bw,ow;exact(conj Ty(conj eq_refl(conj Cb(conj eq_refl(conj Co(conj SrcP(conj Own(conj Iv Lnk)))))))).
+intros s t r Rs Lo Lb E N(Inv&Prior).
destruct(YhUE _ x owns bs ts arr(ValWord ow) (ValWord bw)Cx(fun u v r' flag key src Ru=>Yf2d initial owns bs ts arr _ _ M(miss_arm initial owns bs ts arr _ _ M)u v r' flag key src(reached_trans _ _ _ _ _ _ At Ru))s t r Rs Lo Lb E N Inv)as(Next&Step).
split;[exact Next|intros p k a O C;exact(eq_trans(Step p k a O C)(Prior p k a O C))].
- split;[|split;[exact Kept|exists w,h',o',ot;exact(conj Fw Tw)]]. apply(YqI w z bs _(eq_sym Fw)).
exact(YewE w h' owns bs ts arr o' ot Tw).
Qed.
Import QL7.
Theorem YhUH {F}(initial x y:state 64 F)hp owns bs ts arr old others Src bw ow:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route Yew6(Yh guestFn_merge_tx_into_block)x Ywx y ->Yh1 x hp owns bs ts arr old others ->YUB x hp old others Src bs ts bw ow ->forall z ret,evaluate(Ywx,y)=(Some(panSem.Return ret),z) ->YeZ z bs arr/\Ycd owns x z/\ YhUF z owns bs ts arr/\((forall v,~Src v) ->Yqh y).
Proof.
intros M At Route T0 F0 z ret Run.
pose proof(YhUD initial x y hp owns bs ts arr old others M At Route T0)as Early.
pose proof At as At0;pose proof(YdG _ _ _ _ _ Route)as Ry.
rewrite installed_union_order in At,Route;cbn[fold_right Y03]in At,Route.
destruct Route as(q1&u1&D1&E1&q2&u2&D2&E2&q3&u3&D3&E3&q4&u4&D4&E4&q5&u5&D5&E5&Q& <-).
cbn[descend]in D1;injection D1 as<-.
destruct(YMZ initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1&R1).
destruct(Yf2q initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)Src bw ow M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T0 F0 R1)as(h1&o1&L1&T1&F1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as<-.
destruct(YMZ initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2&R2).
destruct(Yf2q initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)Src bw ow M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T1 F1 R2)as(h2&o2&L2&T2&F2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as<-.
destruct(YMZ initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3&R3).
destruct(Yf2q initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)Src bw ow M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T2 F2 R3)as(h3&o3&L3&T3&F3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as<-.
destruct(YMZ initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4&R4).
destruct(Yf2q initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)Src bw ow M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T3 F3 R4)as(h4&o4&L4&T4&F4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as<-.
destruct(YMZ initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5&R5).
destruct(Yf2q initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)Src bw ow M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T4 F4 R5)as(h5&o5&L5&T5&F5).
destruct(YhUG initial x u5 z h5 owns bs ts arr o5 others Src bw ow ret M At0 Ry T5 F5 Run)as(Rows&Late&Last).
split;[exact Rows|split;[intros p k a O C;exact(eq_trans(Late p k a O C)(Early p k a O C))|]].
split;[exact Last|].
intros NoneUsed.
destruct T5 as(_&_&_&_&Ts&_&Fresh&_).
destruct(Fresh(Build_record_table 32 20 24 8)ltac:(cbn[tx_rows List.In];tauto))as(q&_& (Dom&Ptr) &_).
destruct F5 as(_&Slot&_&_& (count&order&nodes&Count&_&_&Items) &_).
assert(Zero:count=n2w 0).
{ destruct(N.eq_dec(w2n count)0)as[Z|NZ];[rewrite<-(n2w_w2n count),Z;reflexivity|].
destruct(Items(n2w 0)ltac:(change(w2n(n2w 0:word 64))with 0;lia))as(i&v&_&_&V).
exfalso;exact(NoneUsed v V). }
subst count;exists ts,ow;exact(conj Ts(conj(conj Dom Slot)(proj2 Count))).
Qed.
Theorem YhUI {F}(initial x y:state 64 F)hp owns bs ts arr old others Src bw ow:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route Yew6(Yh guestFn_merge_tx_into_block)x Ywx y ->Yh1 x hp owns bs ts arr old others ->YUB x hp old others Src bs ts bw ow ->forall z ret,evaluate(Ywx,y)=(Some(panSem.Return ret),z) ->YeZ z bs arr/\Ycd owns x z/\ ((forall v,~Src v) ->Yqh y).
Proof.
intros M At Route T0 F0 z ret Run.
destruct(YhUH initial x y hp owns bs ts arr old others Src bw ow M At Route T0 F0 z ret Run)as(Rows&Kept&_&Empty).
exact(conj Rows(conj Kept Empty)).
Qed.
End Qc5p.
Module Qc5q.
Import QL7.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QZ Qae QJ QQ QbX Qab QiG Qay Qg2 QN QT QaX Qw9 QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa7 Qjj Quu Qcy Qcv Qbk Qay QaT Qau Qg2 QJ Qeg.
Import alignment.
Import Q2q QaL Quu.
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
Import QN QT QQ QaP QhS Qeg QJ Qms QG Qhi Qgq Qdg Qae Qj0 Qab.
Import alignment.
Import Qh8 QlP QnZ Qn0 QZ.
Import Qp2 Q0a QZO QaN7 Qnk Qj0 QRM Qo9 Qa0 Qa7 Qau Qbk QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QwS QdS Qg2 Qay.
Import Qtr Qc5j Quu.
Import QMW Qb9Q Qc5k Qvp Qdg.
Import Qc5l Qc5m QJU QzN Qk3 Qoq Qae.
Definition merge_records(bs tx b:word 64)(n:N):=(b=bs/\n=80) \/ (b=tx/\n=72).
Import Qc5V QCr QwL QCB Qbou Qcv Qa7 Qc5n Qc5p Qlr.
Theorem YhUJ {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp0 outer sources X:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->YdW s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yms X s dir packet) ->Ydf s bs tx buf arr msg owns X ->YXm s bs tx sources ->YlS s bs bo buf(Ydd sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->YeZ s bs arr ->Yb6 s tx ->YhW s tx hp0 outer sources ->YhC s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) -> (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yau(YV r)q) -> (forall bw,Yj s bs 32=panSem.Word bw ->Yej s bw) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->YeZ z bs arr/\Ycd(YDq bs arr)s z/\ exists y,follows_route Yew6(Yh guestFn_merge_tx_into_block)s Ywx y/\ evaluate(Ywx,y)=(Some(panSem.Return ret),z) /\(sources=nil ->Yqh y).
Proof.
intros M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run.
destruct(YWP s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)as(origin&registry&reg&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&Name&Size& (Live&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End&_&ReadApart&_).
destruct Reg as((hp&old&fresh&warm&H&A&Max&BL&_&_&_&_&Bs&Ts&Old&Fresh&_&Group&ND&Bounds) &top&parts&records&zones&os&fs&ix&Pt&_&Os&_&Gr&Strong&_).
assert(Eh:hpt=hp)by(unfold Yn in Ht,H;rewrite H in Ht;now injection Ht);subst hpt.
assert(Et:top=hp)by(unfold Yn in Pt,H;rewrite H in Pt;now injection Pt);subst top.
assert(Eo:os=old).
{ refine(Ytw s hp hp bs _ os old Os Old _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
subst os.
assert(Rd:forall r,List.In r old ->YaC s hp r).
{ intros r I;exact(Strong r(in_or_app _ _ _(or_introl I))(or_introl I)). }
assert(Inc:forall b k,merge_records bs tx b k ->owns b k).
{ intros b k[(-> & ->)|(-> & ->)];assumption. }
assert(Avoid:forall r,List.In r(old++fresh) ->Yau(Ydd sources)r).
{ destruct(List.Forall2_app_inv_l _ _ Old)as(o1&o2&B1&B2& ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst;inversion Bnil;subst.
assert(Er:r'=row).
{ apply(Ya8 s hp hp r' row(proj1(proj1 Group r' ltac:(apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;left;reflexivity)))(YaQ s hp row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yj s bs 72=panSem.Word(Yq r'))in S1;rewrite S1 in S2;now injection S2. }
subst r'.
assert(R1:forall r,List.In r(o1++fresh) ->Ybj s hp r).
{ intros r I;refine(proj1(proj1 Group r _));apply in_or_app;left;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right]. }
pose proof(YhTf s bs tx sources hp o1 fresh St B1 Fresh R1)as Gap.
intros r I;apply in_app_or in I as[J|J];[apply in_app_or in J as[J|[<-|[]]]|].
- exact(Gap r(in_or_app _ _ _(or_introl J))).
- exact ReadApart.
- exact(Gap r(in_or_app _ _ _(or_intror J))). }
assert(Sub:Ydc s hp(fun b k=>merge_records bs tx b k \/Ydd sources b k)(old++fresh)).
{ split.
- intros r I;destruct(proj1 Group r(in_or_app _ _ _(or_introl I)))as(G&Apart).
split;[exact G|intros b k c l[O|S];[exact(Apart b k c l(Inc b k O))|exact(Avoid r I b k c l S)]].
- intros r q I J;exact(proj2 Group r q(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
assert(U:List.NoDup(map Yq(old++fresh))).
{ rewrite map_app in ND;exact(proj1(YOm _ _ ND)). }
assert(Src:forall r,List.In r sources ->Yav r=32 ->Ybj s hp r/\w2n tx+72<=w2n(Yq r)).
{ intros r I W;split;[|exact(Floor r I)].
destruct(proj1(R r I W))as(B&Key&Str&Cont).
split;[exact B|split;[exact Key|split;[exact Str|]]].
destruct Cont as(Min&Ak&An&Ao&_&Shape).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[|exact Shape]]]]].
exact(proj1(proj2(proj2(End _ _(ex_intro _ r(conj I(conj W(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))))))). }
assert(Low:forall b k,merge_records bs tx b k ->w2n b+k<=w2n tx+72).
{ intros b k[(-> & ->)|(-> & ->)];lia. }
destruct(YhU5 s hp(merge_records bs tx)bs tx arr old fresh sources H A Max Bs Ts Old Fresh Rd Sub U(fun b k O=>Bounds b k(Inc b k O))K L T(or_introl(conj eq_refl eq_refl))(or_intror(conj eq_refl eq_refl))Rows Fields Src Pair Low)as(others&Top&Cover).
destruct(YhU9 s hp _ bs tx arr old others hp0 outer sources Top D Cover Empty)as(bw&Seed).
destruct(YhUA s z ret Run)as(y&Route&Tail).
destruct(YhUI initial s y hp _ bs tx arr old others _ bw _ M At Route(YhUB s hp _ bs tx arr old others Top)Seed z ret Tail)as(EndRows&Words&Zero).
split;[exact EndRows|split;[intros b k a G C;exact(Words b k a(or_intror G)C)|]].
exists y;split;[exact Route|split;[exact Tail|]].
intros Nil;apply Zero;rewrite Nil;intros v(r&I&_);contradiction.
Qed.
End Qc5q.
Module Qc5r.
Import QL7.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qar Qau QZ QJ QQ QbX Qab QiG Qay Qg2 QN QT QaX Qw9 QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa7 Qjj Quu Qar Qbk Qay Qaa QaT Qau Qg2 QJ Qeg.
Import alignment.
Import Q2q Quu.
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
Import QN QT QQ QaP Qaa QhS Qeg QJ Qms QG Qhi Qgq Qdg Qj0 Qab.
Import alignment.
Import Qh8 QlP QnZ Qn0 QZ.
Import Qp2 Qar Q0a QZO QaN7 Qnk Qj0 QRM Qo9 Qa0 Qa7 Qau Qbk QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import QwS QdS Qg2 Qay.
Import Qtr Qc5j Quu.
Import QMW Qb9Q Qc5k Qvp Qdg.
Import Qc5l Qoq.
Import Qc5V QCr QwL Qa7 Qc5q Qc4c QzB QwX QbS Qab QaC Qaa Qat QJv.
  Import Qlr.
Theorem YhUK(initial b next en z t:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)en ->Yl en=Yl next ->evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->Yl t=Yl z -> (exists Z,YkK next bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\ YhC next hp0 sources Z/\YhW next tx hp0 outer sources/\ Ydf next bs tx buf arr msg owns Z/\YXm next bs tx sources/\ YlS next bs bo buf(Ydd sources)) ->Yoo b bs bo arr tx buf lo next -> (forall a,YA tx 72 a ->memory next a=memory b a) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yb6 b tx -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) -> (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yau(YV r)q) -> (forall bw,Yj next bs 32=panSem.Word bw ->Yej next bw) ->YeZ t bs arr/\Ycd(YDq bs arr)next t/\ exists y,follows_route Yew6(Yh guestFn_merge_tx_into_block)en Ywx y/\ evaluate(Ywx,y)=(Some(panSem.Return ret),z) /\(sources=nil ->Yqh y).
Proof.
intros owns M At E Run Exit(X&Loop&R&D&W&St&Peer) (_&Rows&_)Tx Order Front Low Before Fit K L T Fields Floor Pair Empty.
pose proof(Y5o next en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as En.
pose proof(proj1(proj1 En))as(hp&os&fs&ws&_&_&_&_&TF&_&_&_&_&Ts&_).
assert(FieldsE:Yb6 en tx).
{ apply(Yh7 b en tx Fields).
intros spec I;pose proof(YC9 spec I).
transitivity(Yj next tx(record_offset spec));[exact(f_equal(fun x=>Yj x tx(record_offset spec))E)|].
unfold Yj;apply Tx;unfold YA;rewrite Yo by(pose proof(w2n_lt fence);lia);lia. }
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
assert(EmptyEn:forall bw,Yj en bs 32=panSem.Word bw ->Yej en bw).
{ change(forall bw,Yj(Yl en)bs 32=panSem.Word bw ->Yej(Yl en)bw);now rewrite E. }
destruct(YhUJ initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns hp0 outer sources X M At(proj1 En) (YxT next en bs tx buf arr msg owns X E W) (YhTi next en bs tx sources E St)(YXO next en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YqI next en bs _ E Rows)FieldsE(YL4 next en tx hp0 outer sources D(YEv next next en tx E(YTi next tx))Ts) (YUH next en hp0 sources X E R)Floor Pair EmptyEn Run)as(Final&Words&Route).
split;[exact(YqI z t bs _ Exit Final)|split;[|exact Route]].
intros base len a G C.
exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(Words base len a G C)(f_equal(fun x=>memory x a)E))).
Qed.
End Qc5r.
Module Qc5s.
Import Qbpn Qaa Qlr QbpQ Qb7Z QboW Qew QU QGF Qno Qc4A Qk3 Qc49 Qawa Qby QwL QW2 Qb7c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfi QaQ QQ QG QY Qab QT Qaf QJ Qp8 Qb7 Qay Qeg Qa9 Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4C Qb7R QaC QZ Qat QbS QU QbT QfA QcA QfD Qaf SiteTracker Qaa QJ.
Import alignment.
Import Qc4D QAg QgI Qb6Y QboP QUh QauL Qew QcR Qan Qai QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4E Qc4F.
Import panLang.
Import Qc4G QfC QAg QaT QbA.
Local Abbreviation YHu:=(While outer_guard YcB).
Import QCx QL7 Qau Qar Qae.
Import Qc4Y Qc4Z QzN QDm QwL Qb6Y QaQ Qk3.
  Import QboW QCr QwX QtL Qah Qew Qai QzB.
Import list.
Import pan_commonProps.
Import Qay Qan QeW Qcv Qau Qar Qfq Qae QBr QaC QaT Qa7 QU QY QQ QT Qaf QJ QZ QaP QaQ Qiq Qdr Qbk QbA Qat.
Import Base.
Import words alignment.
Import QT QU Qiq QQ Qab QJ Qar Qae Qa7 QayV Qlr.
Import QbS QaC ProtectedGlobal Qaa.
Import QaP QG Qb6Y QgI QfA Qat Qfi QwL Qbow QaW Qb7Z QzN Qbos QaQ Qk3.
Import QJv Quu Qay QzB QAg QwX Qvp Qtr.
Import Qc5U QCr QPb Qbk QbA Qcv Qau QZ.
  Lemma source_peers {F}(s:state 64 F)bs tx msg fence first bo buf dir(owns X:word 64->N->Prop):YZ s bs tx msg fence first(fun b n=>owns b n \/X b n) ->YOl s dir buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx -> (forall p k,X p k ->w2n fence<=w2n p) ->YlS s bs bo buf X.
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Span Before Hi Above hp r ix Ptr(_& (_&Slot) &_&_&_&Ready&_)Name Width Live.
assert(h=hp)by(unfold Yn in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ybo s bs _ os YaJ Block ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (_&Field) &_).
assert(I:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q I)as(Rq&Apart).
change(Yj s bs 72=Word(Yq q))in Field.
assert(r=q)by(apply(Ya8 s hp hp r q Ready Rq);congruence);subst r.
split;[|split;[|split]].
- intros b m S;specialize(Above b m S);pose proof(Bounds b m(or_intror S));lia.
- intros b m S;specialize(Above b m S);unfold YU;lia.
- intros b m c k S P;exact(Apart b m c k(or_intror S)P).
- intros b m c k S P;specialize(Above b m S);pose proof(Span hp ix Ptr Name Live c k P);unfold YU;lia.
Qed.
  Import Qc5V Qc5Y Qc3g Qc5h QXf Qc5r Qy0 Qy9 Ql3 Qno QJI Qb7c QBr QdS Qxr QwS Qg2 Qlr Qaa.
Definition YhUL(en t:state 64 HostMemory.HostMemory)bs bo:= (forall off,16<=off/\off+8<=72 ->memory t(bo+n2w off)%w=memory en(bo+n2w off)%w) /\ forall a,w2n(YD bs)+52<=w2n a ->w2n a+8<=w2n bo ->memory t a=memory en a.
Lemma YhUM(en b final t:state 64 HostMemory.HostMemory)bs bo arr tx buf lo:Yl b=Yl en ->Yoo b bs bo arr tx buf lo final ->Ycd(YDq bs arr)final t ->lo<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->YhUL en t bs bo.
Proof.
intros Frame(_&_&Gap&Out)Merge Low Key BO Above.
assert(Keep:forall a,w2n(YD bs)<=w2n a ->w2n a+8<=w2n arr+128 ->memory t a=memory final a).
{ intros a L U;apply(Merge _ _ a(conj eq_refl eq_refl));unfold YA,Ydk;lia. }
split.
- intros off FitOff;assert(Fit:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yo by(pose proof(w2n_lt arr);lia);lia).
rewrite Keep by lia;rewrite(Out off FitOff);exact(f_equal(fun x=>memory x(bo+n2w off)%w)Frame).
- intros a L U;rewrite Keep by lia;rewrite(Gap a ltac:(unfold YA;lia)ltac:(lia)L).
exact(f_equal(fun x=>memory x a)Frame).
Qed.
Theorem YhUN input ctxt s0 k out(sys en t tailfin:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address(wanted:word 64->Prop):let seed:=YWK en dir buf packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/Ygt pl bo a) ->sourceBase<=w2n msg ->Tables en ->FLOOKUP(globals en)Ybt=Some(ValWord buf) ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbG en msg -> (forall a,wanted a ->Yfd owns lo bs arr buf a) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->YjC en bs tx buf arr ->YeZ en bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yba en ->FLOOKUP(globals sys)Ybt=Some(ValWord buf) ->w2n bs+80<=w2n(YD bs) ->w2n bo+72<=floor ->let P:=fun t=>Yj7 t bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in((exists h0 o,Yn tailfin h0/\YhW tailfin tx h0 o nil) \/P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoN,ep)=(None,fin) /\Yl tailfin=Yl fin) ->let bytes:=w2n stop-w2n packet in YZ tailfin bs tx msg fence first owns ->96<=bytes ->w2n msg+176<=w2n packet ->memaddrs en=memaddrs tailfin ->be en=be tailfin -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory en a=memory tailfin a) -> (forall k,List.In k YrQ ->FLOOKUP(globals en)k=FLOOKUP(globals tailfin)k) ->YFx en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yj en dir 24=Word(n2w 0) ->YbD tailfin msg ->Yb6 tailfin tx ->YvV tailfin bs ->evaluate(Yba,en)=(None,t) ->exists b final hp0 outer sources,reached Yba en Ybp b/\ evaluate(Ybp,b)=(None,final) /\Yl b=Yl en/\ YhW b tx hp0 outer sources/\ ((exists h0 o,Yn tailfin h0/\YhW tailfin tx h0 o nil) ->sources=nil) /\ ( ((exists v,Ygm sources v) ->wanted(pl+n2w 48)%w/\ Yh1v b bs pl tx msg fence first seed/\ forall mid,reached Ybp b YbH mid ->let Loop:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Ydf u bs tx buf arr msg owns X/\YhC u hp0 sources X/\YlS u bs bo buf(Ydd sources) /\YjC u bs tx buf arr) /\YbG u msg) /\YmW b u tx wanted/\Yj4 mid u tx in(forall s X,reached YbH mid(Yh guestFn_idx_start_storage)s ->Done s ->Ymh s msg ->Loop X s ->Ydf s bs tx buf arr msg owns X ->Yh1K mid s bs pl msg X ->FLOOKUP(globals s)Ybt=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->YnD s tx addr) ->YUA start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YvB s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Yh1K mid t bs pl msg(Yg0 s t X))) ->YeZ t bs arr/\YhUL en t bs bo/\Yoo b bs bo arr tx buf lo final/\YmW b final tx wanted/\ ((forall a,Ygt pl bo a ->wanted a) -> (forall y,sources<>nil ->reached Yba en YUf y ->YhRx y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop) ->YOd bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)t/\ (forall a,Ygt pl bo a ->memory t a=memory en a))).
Proof.
intros seed owns Reg Tables D start Base Root Sys KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg(X&Ext&RegE&Work)KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor Live Ret bytes Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Run.
destruct(YhTm tailfin en bs tx msg fence first owns packet bytes Rt(or_intror(conj eq_refl eq_refl))Len Packet Keep Fields0 Em0)as(Fields&Em).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Sys)as At.
destruct(Y19 en t(YJ _ _(proj1 M)_ _ At)Run)as(b&final&x&z&rv&Build&BRun&Frame&Merge&Ex&Eval&Exit&Time).
destruct(YhTz tailfin en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address Ret Rt Len Packet Hi Dom Byte Keep Keys Cat Zero Warm Frame)as(hp0&outer&sources&HeapB&WarmB&FitB&Nil&Floor&Pair&Dir&Rows&Inside&Seed).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Frame|split;[exact Dir|split;[exact Nil|]]]]].
intros Sites.
pose proof(YaP _ _ _ _ Build)as Ct;rewrite Run,BRun in Ct;cbn[snd]in Ct.
assert(Init:Tables b).
{ exists X;split;[exact Ext|split;[exact(Yez5 en b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Frame RegE)|exact(YxT en b bs tx buf arr msg owns X Frame Work)]]. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
destruct(YhU0 input ctxt s0 k out sys en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed hp0 outer sources(w2n hp0-w2n fence)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align(YnJ en b msg Frame Stable)Words U P(N.le_trans _ _ _ Cut Ct) (YNM en b bs tx buf arr Frame Cb)(YqI en b bs _ Frame Rb)BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor(YhRI en b bs Frame Em)Dir Rows Inside WarmB FitB Seed(Yh1z en b bs pl rows n bo arr tx log buf cell dir floor fence Frame Cat)ltac:(intros q Q;unfold Yn in Q,HeapB;rewrite HeapB in Q;injection Q as<-;lia)Sites BRun)as(Post&Carry&Tx&Obs).
assert(Empty:YvV final bs).
{ destruct Post as(Z&_&_&_&_&St&_);exact(YhTe final bs tx sources St). }
assert(FB:Yb6 b tx).
{ change(Yb6(Yl b)tx);now rewrite Frame. }
unfold lo in L;change(w2n YG)with 2701132496 in L.
destruct(YhUK start b final x z t rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo M(reached_trans _ _ _ _ _ _ At Merge)Ex Eval Exit Post Carry Tx ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)BOend ltac:(lia)ltac:(lia)ltac:(lia)FB Floor Pair Empty)as(Result&Gap&y&Route&Tail&ZeroTail).
split;[exact Result|split;[exact(YhUM en b final t bs bo arr tx buf lo Frame Carry Gap L BsKey BO BoArr88)|split;[exact Carry|split;[exact Obs|]]]].
intros All Pairs.
destruct Post as(Z&Loop&_).
pose proof(Y0b final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yd6 final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Loop)))as CatalogEnd.
assert(Side:Yqh y \/YhRx y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop).
{ destruct(classic(sources=nil))as[NilS|Used];[left;exact(ZeroTail NilS)|right].
exact(Pairs y Used(reached_trans _ _ _ _ _ _ Merge(YdG _ _ _ _ _ Route))). }
destruct(YhRz start x y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv M(reached_trans _ _ _ _ _ _ At Merge)Route Tail Packet(Y7z final x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ex CatalogEnd)Side)as(End&Rest).
split;[exact(Y7z z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit End)|].
intros a W;change(memory(Yl t)a=memory(Yl en)a);rewrite Exit,<-Frame.
exact(eq_trans(Rest a W)(eq_trans(f_equal(fun st=>memory st a)Ex)(proj2 Obs a(All a W)))).
Qed.
End Qc5s.
Module Qc5t.
Import Qan Qey.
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
Import Qar Qae Qaa Qau QG QQ QJ QU.
Open Scope N_scope.
Import QaQ QHM Qbh QbA Qbk.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qan Qau Qbh Qar Qae Qa7 QU QQ QJ Qbi QaQ Qbk QbA Qde.
Import Base.
Import words alignment.
Import QU Qaa QQ QJ Qar Qae Qbi Qbh Qbk QbA Qde Qa7 QaQ.
Import QHM Qey QbpW Quu QpU Qc2p QaCp Qd6 Qai.
  Theorem YhUO {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns:word 64->N->Prop):YZ s bs tx msg fence first owns ->Yzq s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->w2n msg+176<=w2n packet ->owns packet bytes ->memaddrs t=memaddrs s ->be t=be s -> (forall h,Yn s h ->forall a,w2n a+8<=w2n h ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->YeZ s bs arr ->YeZ t bs arr.
Proof.
intros Runtime(hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&_)After Own Dom Byte WriteAll R0.
pose proof Runtime as(h&os&fs&ws&Ptr&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tr&Warm&Gr&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(WriteAll hp H)as Write.
assert(Frame:forall a,YiD bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a[BB|[TT|[Msg| (r&b&size&I&Seg&Cell)]]];apply Write;unfold YA in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcF s hp _ _ _ _ Live Base Wide b size Seg)as(_&_&End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b size Own Seg)as Ext;unfold YU in Ext;destruct Ext;[right|left];lia. }
assert(BoEq:old=os).
{ apply(YhR s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(YaU t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaC t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf3 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
exact(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0).
Qed.
Import Parameters.
Import QG.
Theorem YhUP {F}(start s t:state 64 F)lower rv bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(owns:word 64->N->Prop):w2n YG<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YoD s ->Ya s(strlit "out")packet ->evaluate(YoD,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->YZ s bs tx msg fence first owns ->Yzq s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->YeZ s bs arr ->YeZ t bs arr.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own R.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:Yuj hp).
{ unfold Yuj;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhPS start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top&Top&AlTop&Span&Dom&Byte&Names&Write).
refine(YhUO s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Tables Catalog Msg Own Dom Byte _ R).
intros h Ptr a Small Away.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
apply Write;[exact Small|intros ->;rewrite Yo in Away by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qc5t.
Module QKZ.
Import Qan Qay.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaC Qat QbS Qb2 QaI QU QbT Qab QaW Qai Qah QY QG QQ QN QT Qaf QJ QtL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qcb Qaw.
Import finite_map.
Import QaCp QfD QaY Qc2l Qavz Qc2t QawY Q6D QaG QZ Qc2u Qc5s Quu Qc5t Qawa Q5Q.
  Definition YNt {F}(sys fin:state 64 F)rv bs pl rows n bo arr cell:Prop:=exists before mark last packet tx log buf directory floor msg fence tab(stop:word 64),reached body sys YeH before/\Ya before(strlit "out")packet/\ evaluate(Yba,before)=(None,mark) /\ evaluate(YoD,mark)=(Some(panSem.Return rv),last) /\Yl fin=Yl last/\ system_builder_geometry sys bs tx arr buf floor/\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ w2n arr+128<=w2n packet/\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ YeZ mark bs arr/\ ((forall off,16<=off/\off+8<=72 ->memory mark(bo+n2w off)%w=memory before(bo+n2w off)%w) /\ forall a,w2n(YD bs)+52<=w2n a ->w2n a+8<=w2n bo ->memory mark a=memory before a) /\ (forall a,Ygt pl bo a ->memory mark a=memory before a) /\ let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab)packet stop in YOd bs pl rows n bo arr tx log buf cell directory msg fence tab floor owns packet(w2n stop-w2n packet)mark.
Theorem YhUQ input ctxt s0 k b sys fin rv lower bs pl rows n bo arr cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n cell+8<=w2n bs -> (forall s t child,reached body sys prepared s ->YE s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,Ygt pl bo a ->memory t a=memory s a) ->YNt sys fin rv bs pl rows n bo arr cell ->YbR sys bo arr pl rows n bs cell ->YbR fin bo arr pl rows n bs cell/\Yj fin bo 64=Yj sys bo 64/\ YeZ fin bs arr/\ forall u v,reached body sys YeH u ->evaluate(Yba,u)=(None,v) ->YhUL u v bs bo.
Proof.
intros D start Beacon Local Root Run Cut U P Cell Words Merge C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YUI start sys body(proj1 M)eq_refl eq_refl Root)as(out&Out&Site).
destruct Merge as(before&mark&last&packet&tx&log&buf&directory&floor&msg&fence&tab&stop&At&Packet&Inc&Mark&RetFrame&Geo&J&Early&Room&Ext&Rows&Output&Keep&Gr&Safe).
assert(Visit:reached body sys YoD mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(Yh8 _ _ _ _ Inc);exact Packet).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
assert(Sponge:w2n YG<=w2n bs).
{ pose proof C as((BG&_) & (old0&h0&key0&j0&owner0&tab0&_&_&_&_&_&_&_&_&_&B0&_&Sp&_) &_).
rewrite BG in B0;injection B0 as<-;exact Sp. }
pose proof(YhUP start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _ Sponge M(Yab _ _ _ D)U P(reached_trans _ _ _ _ _ _ Root Visit)OutM Mark ltac:(lia)Gr Safe Room Ext(or_intror(conj eq_refl eq_refl))Rows)as LastRows.
assert(Block:w2n bs<=w2n packet).
{ destruct Gr as(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&_);lia. }
pose proof(YeFL input ctxt s0 k b out sys lower bs pl rows n bo arr cell D Beacon Local Out Site ltac:(rewrite Run;exact Cut)C Cell U P Words)as ProcessCells.
pose proof(YhPJ input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv before D Beacon Local Out Site U P Cut Run C Cell At(YeEZ input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv(Ygt pl bo)D Out Site U P Cut Run C Cell ProcessCells))as Earlier.
pose proof C as(Payload& (old&Journal) &_);pose proof(proj1 Payload)as Bs.
destruct(YhPX sys mark bs pl rows n bo arr tx buf floor old msg fence tab _(YJ _ _(proj1 M)_ _ Root)Visit Geo Gr Payload Journal(fun a F=>eq_trans(Keep a F)(Earlier a F)))as(Inputs&Fields).
pose proof(YhPW input ctxt s0 k sys fin mark last rv packet bs pl rows n bo arr tx log buf cell directory floor old old msg fence tab stop lower D U P Cut Root Run Visit Mark RetFrame Geo Journal Bs J OutM Early ltac:(lia)Inputs Fields Room Ext Gr Safe)as Fin.
destruct Fin as(Cf&Count);split;[exact Cf|split].
- destruct Journal as(h&key&j&hdr&t0&_&_&_&_&_&_&_&_& (_&_&_&Read) &_).
destruct(Read 64 old(or_intror(or_introl eq_refl)))as(_&_&V);rewrite Count;exact(eq_sym V).
- split;[exact(YqI last fin bs _ RetFrame LastRows)|].
intros u v Ru RunU.
assert(u=before)by exact(YDO sys u before(YJ _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in RunU;injection RunU as<-;exact Output.
Qed.
End QKZ.
Module Qc5u.
Import Qao Qaa Qd3.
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
Open Scope N_scope.
Import QZ QU QJ QQ QbL QbK.
Local Opaque evaluate.
Import QaI Qaf QG.
Import SourceSemantics.
Import Qah Qac.
Import asm.
Import panLang.
Import Parameters.
Import Qaw.
Import SourceSemantics Parameters.
Import QaG Qai QCX QBb QSk QaYd Qfp QpT Qcq Qjm Qk6 QX2 QfI QbE6 Qwk QbBw QaS QNp.
Definition YhUR(ev rec a:word 64):= (exists i,List.In i[8;16;88;136;232] /\a=(ev+n2w i)%w) \/ (w2n rec+104<=w2n a/\w2n a<w2n ev).
Definition YhUS {F}(s:state 64 F)ev rec:=YcC s ev rec/\(exists l,Yj s ev 88=panSem.Word l/\YDI s ev rec l/\Yj s l 16=panSem.Word(n2w 4)) /\ (forall a,Yep s ev a ->YhUR ev rec a) /\ forall l data,Yj s ev 88=panSem.Word l ->Yj s l 0=panSem.Word data ->w2n rec+104<=w2n data.
Lemma YhUT {F}(s t:state 64 F)ev rec:YhUS s ev rec ->memaddrs t=memaddrs s -> (forall low,YaK low(globals s) ->YaK low(globals t)) -> (forall a,YhUR ev rec a ->memory t a=memory s a) ->YhUS t ev rec.
Proof.
intros(Pk& (l&Slot&Pl&Cap) &Loc&Data)Dom Heap Keep.
assert(W:forall a,Yep s ev a ->memory t a=memory s a)by(intros a A;exact(Keep a(Loc a A))).
assert(E:forall i,List.In i[8;16;88;136;232] ->Yj t ev i=Yj s ev i)by(intros i I;apply Keep;left;exists i;auto).
split;[exact(Yoi s t ev rec Pk Dom Heap W)|split].
- exists l;rewrite E by(cbn;auto);split;[exact Slot|split].
2:{ unfold Yj;rewrite W;[exact Cap|right;exists l;split;[exact Slot|exists 16;cbn;auto]]. }
intros b c B C;rewrite E in B,C by(cbn;auto 7);exact(Pl b c B C).
- split;[intros a A;exact(Loc a(Y8c s t ev rec a Pk W A))|].
intros header data Name Start;rewrite E in Name by(cbn;auto).
apply(Data header data Name).
unfold Yj in Start;rewrite W in Start;[exact Start|].
right;exists header;split;[exact Name|exists 0;cbn;auto].
Qed.
Theorem YhUU input ctxt s0 k lower s ev rec0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec0) ->YhUS s ev rec0.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as B.
destruct(Yd7M start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(Ycuw start s lower M B U P Site Time)as(m&W&Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as<-.
pose proof(YWU op z ret Run)as Tick;pose proof(Y5L start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(YeQ input ctxt s0 k QG.entry_call YfJ op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeQ input ctxt s0 k QG.entry_call YfJ op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
pose proof Arena as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&Top&_&Af&As_).
assert(A:YbQJ op)by(exists fp,sp;auto 7).
destruct(YbQK op z ret(YJ _ _(proj1 M)_ _ Open)A Run)as(c&Ret&Fr).
pose proof(path_mapped _ _ _ _ M Open)as Mo.
pose proof(YeQ input ctxt s0 k _ _ op(strlit "evm_empty")D Open ltac:(cbn;auto))as Em.
pose proof(YeQ input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto))as Es.
assert(Room:w2n msg+176<=dimword 64)by(change scratchStart with 2952790016 in Ext;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by lia.
pose proof(YHr op z parent msg fp sp _ ret Mo Ev Arg Fp Sp Order Sep Room(Ybs op msg 120)Run)as Len.
pose proof(YHW op z _ Mo Arena Run Logic.I)as Az.
destruct(YVx op z parent(n2w 0)msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room(Ybs op msg 120)Len Run Az)as(ch&rec&Ret' &Ac&C&Low&Gap&Stack&_);rewrite Ret in Ret';injection Ret' as<-.
intros E R.
unfold YE in E,Ac;rewrite(f_equal(@globals _ _)End:globals s=globals z),Ac in E;injection E as<-.
rewrite(f_equal(@globals _ _)End:globals s=globals z),C in R;injection R as<-.
assert(Ez:empty_word z)by(unfold empty_word in*;rewrite<-(f_equal(@globals _ _)End:globals s=globals z);exact Es).
destruct(Yf87 input ctxt s0 k op z(n2w 0)msg ret D Open K Arg Run Az Ez)as(child&r&Ret0&Cr&_&Full).
rewrite Ret in Ret0;injection Ret0 as<-;rewrite C in Cr;injection Cr as<-.
destruct(YfQt input ctxt s0 k op z(n2w 0)msg ret D Open K Arg Run Az Ez)as(child&r&Ret0&Cr&Where).
rewrite Ret in Ret0;injection Ret0 as<-;rewrite C in Cr;injection Cr as<-.
destruct(Yf8T op z parent(n2w 0)msg ret Mo Em Ev Cur K Arg Run)as(child&r&l&Ret0&Cr&L88&Pl).
rewrite Ret in Ret0;injection Ret0 as<-;rewrite C in Cr;injection Cr as<-.
destruct(YcNL op z parent(n2w 0)msg ret Mo Ev Cur K Arg Run)as(c1&r1&Rc1&_&_&_&_& (l1&d1&_&_&_&Slot1&_&_&Cap1) &_).
rewrite Ret in Rc1;injection Rc1 as<-;rewrite L88 in Slot1;injection Slot1 as<-.
apply(YhUT z s c rec).
- split;[apply Full;destruct Fr as(_&Roof&_);lia|split;[exists l;auto|]].
split.
2:{ destruct(YcNL op z parent(n2w 0)msg ret Mo Ev Cur K Arg Run)as(c0&r0&Rc&_&Rr&_&_&_&Data).
rewrite Ret in Rc;injection Rc as<-;rewrite C in Rr;injection Rr as<-;exact Data. }
intros a A';destruct(Where a A')as[->|[->|W]];[left;exists 88;cbn;auto|left;exists 136;cbn;auto 7|now right].
- exact(f_equal(@memaddrs 64 _)End).
- rewrite(f_equal(@globals _ _)End:globals s=globals z);auto.
- intros;rewrite(f_equal(@memory _ _)End:memory s=memory z);reflexivity.
Qed.
Import Qm1 Qcg QbH Qfa Qfm Qav Qdj QaA Qap.
Local Example prepare_heap_checks:check_marks[]Ya0=true/\Yg2 Ya0=true/\ excludes_site YmN YmT Ya0=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhUV {F}(s t:state 64 F):mapped s ->evaluate(preparation,s)=(None,t) ->forall low,YaK low(globals s) ->YaK low(globals t).
Proof.
intros M Run low L.
destruct(QaA.YaD YF preparation s)as(cost&Work).
destruct(YCs s t cost(proj1 M)Run Work)as[(Same&_)|(en&z&value&i&Ce&In&Call&W&Out&Cost&Dom&Visit)].
- now rewrite(f_equal snd Same:globals t=globals s).
- rewrite(f_equal snd Out:globals t=globals z).
destruct prepare_heap_checks as(Marks&Pure&No).
rewrite<-(f_equal snd In:globals en=globals s)in L.
exact(YNG Ya0 en z low _ Ce Marks Pure No L Call I).
Qed.
Lemma YhUW ev rec a:YH ev ->w2n rec+104<=w2n ev ->YhUR ev rec a ->Ye3 ev rec a/\a<>(rec+n2w 24)%w/\scratchStart<=w2n ev.
Proof.
intros(Low&Roof&_)Gap W;change scratchEnd with 2965299200 in Roof.
assert(O:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(G:w2n rec+104<=w2n a).
{ destruct W as[(i&I& ->)|A];[rewrite O by(cbn in I;intuition lia)|];lia. }
split;[split|split;[|exact Low]].
- intros i I E;apply(f_equal w2n)in E;rewrite O in E by(cbn in I;intuition lia).
destruct W as[(j&J&Eq)|A];[rewrite Eq,O in E by(cbn in J;intuition lia);cbn in I,J;intuition lia|lia].
- intro E;rewrite E in G;rewrite Yo in G by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro E;rewrite E in G;rewrite Yo in G by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qc5u.
Module Qc5v.
Import QDf Qbs QaC QaI QaW Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QaK Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa Qac QgU Qan QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbJ Qr3 QmW Qfp Qfx Qbn QlZ QAL QxD Qcc Qkk Qa9 QEK QhF Qa2 Qac QaG.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yj t child 112=Word msg/\Yj t msg 136=Word(n2w 0) /\(Yj t msg 168=Word(n2w 1) \/Yj t msg 104=Yj s msg 24).
Import Qaii Qaij Qef QcP ProtectedGlobal.
Import QXw QawS.
Theorem YhUX input ctxt s0 k sys s t post lower child msg te bs pl rows n bo arr tx log builder fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->opened_child_layout s child ->Yj s child 112=Word msg ->Yht s msg te ->Ygk s msg bs ->Yc7 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydq s child msg ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->Yg1 s child ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post ->YE post child/\Yg1 post child.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run Stack AtPost.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Success:evaluate(preparation,s)=(None,post)).
{ apply(YeFG sys s post(YJ _ _(proj1 M0)_ _ Sys));[eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact AtPost]. }
assert(Placed:forall finish,YCV false s finish t(ValWord child) ->YE finish child ->Yg1 finish child ->YE post child/\Yg1 post child).
{ intros finish(z&Site&Eq&Tail)Ac S. assert(z=post)by(exact(YdZF sys z post(YJ _ _(proj1 M0)_ _ Sys)(reached_trans _ _ _ _ _ _ Child Site)AtPost));subst z.
split;[unfold YE;rewrite(f_equal snd Eq:globals post=globals finish);exact Ac|exact(Yd8c finish post child Eq S)]. }
destruct(Yd7e s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Cause)].
{ exact(Placed s Skip(proj1(proj2 Layout))Stack). }
assert(Normal:raised=false)by(destruct raised;[pose proof(Cause eq_refl);congruence|reflexivity]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yj depth child 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Env:Yht depth msg te)by(unfold Yht,Yj in*;now rewrite Mem).
assert(Args:Ygk depth msg bs)by(unfold Ygk,Yj in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold Yn;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite<-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(YDl s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycm depth child 112 Md Rec);[lia|reflexivity]).
destruct(YRl raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yao dispatch child 112 msg)by(change(Yao(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:Ygk dispatch msg bs)by(change(Ygk(Yl dispatch)msg bs);now rewrite Frame).
assert(Ge:Yc7 dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Ydq dispatch child msg).
{ change(Ydq(Yl dispatch)child msg);rewrite Frame;change(Ydq depth child msg);unfold Ydq,Yj in*;now rewrite Mem,Gl. }
assert(Cells:Yd4 child)by(apply Ylw;rewrite<-(proj2 Me);apply(Ycm dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaP _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:YgA dispatch(child+n2w 168)%w)by(apply(YuR start s depth dispatch lower child _ M0(Yab _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);lia);lia).
subst raised;apply(Placed finish Exit).
{ unfold YE;rewrite(YbP _ _(@YnB _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun);exact Ev. }
assert(Words:forall j,List.In j[8;16;232] ->Yj finish child j=Yj s child j).
{ intros j Member;assert(O:YgA dispatch(child+n2w j)%w).
{ apply(YuR start s depth dispatch lower child _ M0(Yab _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite Yo by(pose proof(proj1 Cells);lia);lia. }
pose proof(YdZL input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Member O Eval)as Held.
change(Yj(Yl finish)child j=Yj s child j);rewrite End;change(Yj ended child j=Yj s child j);rewrite Held.
change(Yj(Yl dispatch)child j=Yj s child j);rewrite Frame;change(Yj depth child j=Yj s child j);unfold Yj;now rewrite Mem. }
destruct Stack as(base&h&cap&fp&sp&Ptr&Ht&Cap&Size&Limit&Low&Fits&Sp&Fp&Floor0&Ordered&Upper).
assert(O:Yek(w2n child)(globals depth))by(exists fp,sp;rewrite Gl;auto).
destruct(YdZM depth finish rv _(proj1 Md)O PrepRun)as(f&p&Fz&Sz&Both).
pose proof(YbP _ _(@YnB _ _)_ depth_keeps_frame_floor depth finish _(proj1 Md)PrepRun)as Keep.
rewrite Gl,Fp in Keep;rewrite Keep in Fz;injection Fz as<-.
exists base,h,cap,fp,p;rewrite !Words by(cbn;auto);repeat first[assumption|split|lia].
Qed.
End Qc5v.
Module Qc5w.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavU QavY Qcb Qat Qfx Qfp QaI Qb7 Qai Qab QaW Qah QN QT QJ QQ QG Qac QY Qavq QaG QaC QbS Q67 Qn5 QtL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qc5v QND Qbo7 Qef.
Theorem YhUY input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys prepared post ->YE post frame ->Yg1 post frame.
Proof.
intros D start Out Site U P Cut Run S CellFit Post Ev.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct(YeDp input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Ycl process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeDx input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as System.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as ChildSite.
assert(Prep:reached QG.entry_call start preparation after)by(exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out After)(Yrf after))).
assert(TimeA:lower<=clock after)by(pose proof(YaP _ _ _ _ TailAt)as Bt;rewrite Process,Tail in Bt;cbn[snd]in Bt;pose proof(evaluate_clock _ _ _ _ Tail);lia).
destruct(Ydez input ctxt s0 k lower after D Un Pn Prep TimeA)as(c&rec&_&_&_&A&_&_&Stack).
pose proof(proj1(proj2 Layout))as Actual;unfold YE in A,Actual;rewrite Actual in A;injection A as<-.
assert(Active:Yc7 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exact(YBW after bs tx msg fence first _ _ Cover Wa)).
destruct(YhUX input ctxt s0 k sys after tailfin post lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first D System ChildSite U P ltac:(rewrite Run;exact Cut)Layout Link Env Recipient Active Order Front Handle Tail Stack Post)as(V&Placed).
unfold YE in Ev,V;rewrite Ev in V;injection V as<-;exact Placed.
Qed.
End Qc5w.
Module Qc5x.
Import QP2 QaC QaW Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Open Scope N_scope.
Import Parameters.
Import QG QQ Qaj QY Qae Qad.
Import SourceSemantics.
Import Qac Qah QaK.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qan Qas Qab Qar.
Import alignment.
Import QUq Qa9 QbS Qhk Qbn QlZ QacL QacO QacR Qcc Qao Q12 QNC Qaci Qkk Qacn Qaco QZf Qaig.
Theorem YhUZ input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->reached YaL en YfI gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->Yc7 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->List.In j[8;16;88;136;232] ->YgA en(child+n2w j)%w ->Ydq gate child msg ->evaluate(YfI,gate)=(Some(panSem.Return rv),ended) -> (Yj ended msg 136=Yj gate msg 136/\Yj ended child j=Yj gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Safe:YYU j/\ j<>64/\ j<>184)by(destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold YYU;cbn;intuition lia).
destruct Safe as(Safe&D64&D184);pose proof(proj1 Safe)as Max.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YTS start en u ended lower child msg rv a M(Yab _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yo by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ylg en msg x/\Ylg en msg y).
{ split;[left;unfold YA;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YdZI en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YIm gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached YfI gate YfZ end_arm/\evaluate(YfZ,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMg gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycm copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd7v copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd7x input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yo in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YdZJ en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ylg en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YIp owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YTV en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
Import QBb QaI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSk Qk6 QaEx QYK QaEu Qfx Qdj.
Theorem YhUa {F}(start x en entry:state 64 F)lower child rec a:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation x ->lower<=clock x ->opened_child_layout x child ->reached preparation x Ya0 en ->Yx en=Yx x ->reached Ya0 en YaL entry ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec<=w2n a ->YgA entry a.
Proof.
intros M B U P Rx T(Fr&Ev&r&Cur&Gap)Re Eq Visit Rc Above;pose proof(proj1 M)as C;rewrite Rc in Cur;injection Cur as<-.
destruct(Yd7M start x C Rx)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YWU op z ret Run)as Tick.
pose proof(Y5L start op(lower+1)M B U P Open ltac:(lia))as Arena.
destruct(YHW op z _(path_mapped _ _ _ _ M Open)Arena Run Logic.I)as(hp&fp&sp&Ptr&Ordered).
assert(G:globals en=globals x)by exact(f_equal snd Eq).
assert(A:Y7 en).
{ exists hp,fp,sp;split;[unfold YaH;rewrite G,(f_equal(@globals _ _)End:globals x=globals z);exact Ptr|exact Ordered]. }
pose proof(reached_trans _ _ _ _ _ _ Rx Re)as Depth;pose proof(YJ _ _ C _ _ Depth)as Ce.
destruct(YF6 start en C Depth)as(_&other&R&Init);rewrite G,Rc in R;injection R as<-.
intros q u Seen Observer;pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
split;[|exact(YbqO start en u q M B Depth A Path Observer)].
destruct(YbqI en u(w2n rec)q Ce Init Path Observer)as(lo&hi&Lo&Hi&Bound).
exists lo,hi;split;[exact Lo|split;[exact Hi|lia]].
Qed.
End Qc5x.
Module Qc5y.
Import QaC Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qag QU.
Open Scope N_scope.
Import Parameters.
Import QG QQ QY.
Import SourceSemantics.
Import Qac Qah QaK.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qan Qab Qct Qar.
Import alignment.
Import QbA QcQ.
Import alignment.
Import Qa9 Qhk QlZ Qcc Qao QkV QNC Q5R QZf Q7l QNP QDf Qcl QEj Qoo Qkk Qc5x.
Theorem YhUb input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd4 child ->YH child ->Yao en child 112 msg ->Ydq en child msg ->Ygk en msg bs ->Yc7 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgA en(child+n2w 168)%w ->List.In j[8;16;88;136;232] ->YgA en(child+n2w j)%w ->evaluate(YaL,en)=(YdK false rv,ended) ->Yj ended child j=Yj en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFg false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFI en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHn),site)=(YdK false rv,last))in Eval.
destruct(YFJ false YaL en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yin(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc7 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcJ ptr 20 a ->exists b len,base b len/\YA b len a).
{ intros a Owned;destruct(Yyk bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd7c input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaL en YfI gate/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaL en YfI gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK false rv,z) /\Yl end_post=Yl z).
{ exact(YK1 _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc7 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ylg en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydq gate child msg).
{ exists tab;split;[rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(YhUZ input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(_&Held).
change(Yj(Yl ended)child j=Yj en child j);rewrite Final,Exit,Z;change(Yj z child j=Yj en child j).
rewrite Held;unfold Yj;apply Obs;right;split;[assert(j<=232)by(destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia);rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End Qc5y.
Module Qc5z.
Import QazB QazF Qc5u Qc5x Qc5y QakY Q2m QDf Qbs QaC QaI QaW Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Open Scope N_scope.
Import Parameters.
Import QG QQ QY Qae.
Import SourceSemantics.
Import Qac Qah QaK.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qan Qb7 Qab.
Import alignment.
Import QmW Qfp Qfx QxD Qbn QlZ QAL Qcc Qkk Qa9 QEK QhF Qa2 QaG.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yj t child 112=Word msg/\Yj t msg 136=Word(n2w 0) /\(Yj t msg 168=Word(n2w 1) \/Yj t msg 104=Yj s msg 24).
Import QXw QawS QazC QdY QbI QND.
Definition YhUc {F}(s:state 64 F)child(rec:word 64):=exists base cap,Yj s child 8=Word base/\Yj s child 232=Word cap/\ (w2n base+32*w2n cap<=w2n rec \/w2n rec+104<=w2n base).
Theorem YhUd input ctxt s0 k sys s t post lower child msg te bs pl rows n bo arr tx log builder fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->opened_child_layout s child ->Yj s child 112=Word msg ->Yht s msg te ->Ygk s msg bs ->Yc7 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydq s child msg ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->Yad s child ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post ->YE post child/\Yj post child 32=Yj s child 32/\Yad post child/\ (forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->scratchStart<=w2n r ->forall a,YhUR child r a ->memory post a=memory s a).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run Buf AtPost.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Success:evaluate(preparation,s)=(None,post)).
{ apply(YeFG sys s post(YJ _ _(proj1 M0)_ _ Sys));[eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact AtPost]. }
assert(Placed:forall finish,YCV false s finish t(ValWord child) ->YE finish child ->Yj finish child 32=Yj s child 32 ->Yad finish child -> (forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->scratchStart<=w2n r ->forall a,YhUR child r a ->memory finish a=memory s a) ->YE post child/\Yj post child 32=Yj s child 32/\Yad post child/\ (forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->scratchStart<=w2n r ->forall a,YhUR child r a ->memory post a=memory s a)).
{ intros finish(z&Site&Eq&Tail)Ac Len S W. assert(z=post)by(exact(YdZF sys z post(YJ _ _(proj1 M0)_ _ Sys)(reached_trans _ _ _ _ _ _ Child Site)AtPost));subst z.
split;[unfold YE;rewrite(f_equal snd Eq:globals post=globals finish);exact Ac|split;[unfold Yj;rewrite(f_equal fst Eq:memory post=memory finish);exact Len|split;[exact(Yed finish post child Eq S)|]]].
intros r C L a A;rewrite(f_equal fst Eq:memory post=memory finish);exact(W r C L a A). }
destruct(Yd7e s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Cause)].
{ exact(Placed s Skip(proj1(proj2 Layout))eq_refl Buf(fun _ _ _ _ _=>eq_refl)). }
assert(Normal:raised=false)by(destruct raised;[pose proof(Cause eq_refl);congruence|reflexivity]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yj depth child 112=Word msg)by(unfold Yj;rewrite Mem;exact Link).
assert(Env:Yht depth msg te)by(unfold Yht,Yj in*;now rewrite Mem).
assert(Args:Ygk depth msg bs)by(unfold Ygk,Yj in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold Yn;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite<-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(YDl s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycm depth child 112 Md Rec);[lia|reflexivity]).
destruct(YRl raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yao dispatch child 112 msg)by(change(Yao(Yl dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:Ygk dispatch msg bs)by(change(Ygk(Yl dispatch)msg bs);now rewrite Frame).
assert(Ge:Yc7 dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Ydq dispatch child msg).
{ change(Ydq(Yl dispatch)child msg);rewrite Frame;change(Ydq depth child msg);unfold Ydq,Yj in*;now rewrite Mem,Gl. }
assert(Cells:Yd4 child)by(apply Ylw;rewrite<-(proj2 Me);apply(Ycm dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YC QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YB QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaP _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:YgA dispatch(child+n2w 168)%w)by(apply(YuR start s depth dispatch lower child _ M0(Yab _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);lia);lia).
subst raised;apply(Placed finish Exit).
{ unfold YE;rewrite(YbP _ _(@YnB _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun);exact Ev. }
{ assert(O:YgA dispatch(child+n2w 32)%w)by(apply(YuR start s depth dispatch lower child _ M0(Yab _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);lia);lia).
pose proof(YeY3 input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first 32 D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord(or_intror(or_introl eq_refl))O Eval)as Word.
change(Yj(Yl finish)child 32=Yj s child 32);rewrite End;change(Yj ended child 32=Yj s child 32);rewrite Word;change(Yj(Yl dispatch)child 32=Yj s child 32);rewrite Frame;change(Yj depth child 32=Yj s child 32);unfold Yj;now rewrite Mem. }
2:{ intros r C Low a W.
assert(O:YgA dispatch a).
{ apply(YhUa start s depth dispatch lower child r a M0(Yab _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At C).
destruct Layout as(_&_&r0&Cr&Gap);rewrite C in Cr;injection Cr as<-.
destruct W as[(j&I& ->)|R];[assert(j<=232)by(cbn in I;intuition lia);rewrite Yo by(pose proof(proj1 Cells);lia)|];lia. }
assert(Held:memory ended a=memory dispatch a).
{ destruct W as[(j&I& ->)|R].
- exact(YhUb input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord I O Eval).
- exact(YddS input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first a D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord ltac:(lia)O Eval). }
rewrite(f_equal(@memory _ _)End:memory finish=memory ended),Held,(f_equal(@memory _ _)Frame:memory dispatch=memory depth),Mem;reflexivity. }
assert(O:YgA dispatch(child+n2w 8)%w)by(apply(YuR start s depth dispatch lower child _ M0(Yab _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);lia);lia).
assert(B:Yad dispatch child).
{ change(Yad(Yl dispatch)child);rewrite Frame;exact(Yed s depth child Eq Buf). }
change(Yad(Yl finish)child);rewrite End.
exact(YeY4 input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord O Eval B).
Qed.
Import QavU QavY Qcb Qat QbS Q67.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qbo7.
Theorem YhUe input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys prepared post ->YE post frame ->Yj post frame 32=Word(n2w 0) /\Yad post frame/\ (forall r,FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord r) ->YhUc post frame r/\YhUS post frame r).
Proof.
intros D start Out Site U P Cut Run S CellFit Post Ev.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct(YeDp input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Ycl process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeDx input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as System.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as ChildSite.
assert(Prep:reached QG.entry_call start preparation after)by(exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out After)(Yrf after))).
assert(TimeA:lower<=clock after)by(pose proof(YaP _ _ _ _ TailAt)as Bt;rewrite Process,Tail in Bt;cbn[snd]in Bt;pose proof(evaluate_clock _ _ _ _ Tail);lia).
destruct(YeY6 input ctxt s0 k lower after D Un Pn Prep TimeA)as(c&rec&_&_&_& ((A&_) &Stack) &Zero).
pose proof(proj1(proj2 Layout))as Actual;unfold YE in A,Actual;rewrite Actual in A;injection A as<-.
assert(Active:Yc7 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exact(YBW after bs tx msg fence first _ _ Cover Wa)).
destruct(YhUd input ctxt s0 k sys after tailfin post lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first D System ChildSite U P ltac:(rewrite Run;exact Cut)Layout Link Env Recipient Active Order Front Handle Tail Stack Post)as(V&KeepLen&Placed&W).
unfold YE in Ev,V;rewrite Ev in V;injection V as<-;split;[now rewrite KeepLen|split;[exact Placed|]].
destruct(Ydey input ctxt s0 k lower after D Un Pn Prep TimeA)as(c&r&_&Low&_& (Ac&Cur&_) &base&cap&top&B&L&_&_&Side).
unfold YE in Ac;rewrite Actual in Ac;injection Ac as<-.
assert(Success:evaluate(preparation,after)=(None,post)).
{ apply(YeFG sys after post(YJ _ _(proj1 M)_ _ System));[eapply reached_child;[eapply reached_child;[exact ChildSite|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact Post]. }
intros r' Cr;rewrite(YMz after post(proj1 Ma)Success),Cur in Cr by auto;injection Cr as<-.
split.
- assert(H:forall i,List.In i[8;16;88;136;232] ->Yj post frame i=Yj after frame i).
{ intros i I;apply(W r Cur Low);left;exists i;auto. }
exists base,cap;rewrite !H by(cbn;auto 7);auto.
- apply(YhUT after post frame r(YhUU input ctxt s0 k lower after frame r D Un Pn Prep TimeA Actual Cur) (YA3 after post Ma(YI _ _ _ _ Success Ma)) (YhUV after post Ma Success) (W r Cur Low)).
Qed.
End Qc5z.
Module Qc60.
Import QazI Qet Qd3 Qc5u Q8L Q2m QZ Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qb7 Qee QaG Qai Qcf QaN QY Qab QaI QaD QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QawM QawN QbL Qah Qac Qhz QbK Qb9 Q1u Qc5w Qcb Qc5z QazH QrA QbI Qf0 QkA QqS Qcz Qhx Qkh Qao.
Theorem YhUf input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell post launch0 launch launched child head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),fin) ->YbR sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post ->lower<=clock post ->caller_path(YkW "frame_start")Yce launch0 prepared post ->Yl launch=Yl launch0 ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yce launch ->lower<=clock launch ->YE launch child ->Yko launch child ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->reached Yce launch driver head ->(forall ev,YE head ev ->Yj head ev 112=Yj post child 112) /\Ycp head/\(forall ev,YE head ev ->Yad head ev) /\Y4m head/\((forall ev,YE head ev ->YdH head ev) /\YIT head).
Proof.
intros D start U P Out OutSys System Cut Run Prior CellFit Scope PostTime Path Frame0 LaunchIn LTime Active Quiet Actual Head.
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args q ls sh Pair R Here E TimeAt Aren;exact(U p x f args q ls sh Pair R Here E ltac:(lia)Aren)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp R TimeAt;exact(P tag x sp fp R ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ System Scope)as At.
pose proof(reached_trans _ _ _ _ _ _ System LaunchIn)as Launch.
destruct(YeFA input ctxt s0 k lower post launch0 D Un Pn At PostTime Path)as(Names&_).
assert(G0:globals launch=globals launch0)by(change(globals(Yl launch)=globals(Yl launch0));now rewrite Frame0).
assert(Ev:YE post child)by(unfold YE in*;rewrite<-Names,<-G0;exact Active).
destruct(YYg input ctxt s0 k lower launch child D Un Pn Launch LTime Active)as(rec&Fr&Cur&Low&Gap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Empty:empty_word post)by(exact(YeQ input ctxt s0 k _ _ post(strlit "evm_empty")D At ltac:(cbn;auto))).
pose proof(YhUY input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post child D Out OutSys U P Cut Run Prior CellFit Scope Ev)as Stack.
pose proof(YhUe input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post child D Out OutSys U P Cut Run Prior CellFit Scope Ev)as(Zero&Buf&Side).
assert(Ss:Yjj post child rec).
{ refine(conj(conj Ev(conj _(conj Empty Stack)))Buf);rewrite<-Names,<-G0;exact Cur. }
pose proof(YeY8 post launch0 child rec(proj1 Ms)Fr Gap Ss Path)as Sl0.
assert(Sl:Yjj launch child rec)by(change(Yjj(Yl launch)child rec);rewrite Frame0;exact Sl0).
destruct(YeFB input ctxt s0 k lower launch launched child D Un Pn Launch LTime Active Actual)as(en&mid&v&h&last&ret&En&EnFrame&Body&H&HFrame&_).
assert(h=head).
{ exact(YXt sys h head(YJ _ _(proj1 M)_ _ System)(reached_trans _ _ _ _ _ _ LaunchIn H)(reached_trans _ _ _ _ _ _ LaunchIn Head)). }
subst h.
assert(Me:mapped en)by(exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Launch En))).
assert(Se:Yjj en child rec)by(change(Yjj(Yl en)child rec);now rewrite EnFrame).
assert(Qe:Yko en child)by(change(Yko(Yl en)child);now rewrite EnFrame).
pose proof(YeY9 en mid child rec v Me Fr Gap Se Qe Body)as Sm.
assert(Sh:Yjj head child rec)by(change(Yjj(Yl head)child rec);now rewrite HFrame).
split.
{ intros ev E;pose proof(proj1(proj1 Sh))as A;unfold YE in E,A;rewrite A in E;injection E as<-.
pose proof(proj1 Ss)as(_&Rp&_).
destruct(YfM _ _ _ _ _ Path)as(z&Snap&Same).
destruct(YV0 post z rec(proj1 Ms)Rp Snap)as(_&Keep).
pose proof(proj1 Se)as(Ee&Ce&Em&_).
pose proof(proj2(Yd8N en mid child rec v Me Em Ee Ce Fr Gap Qe Body))as Protect.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(O:forall i,i<=232 ->w2n(child+n2w i)%w=w2n child+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Away:forall i,i<=32 ->(child+n2w 112)%w<>(rec+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite O in Eq by lia.
rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Outside:Ye3 child rec(child+n2w 112)%w).
{ split;[|apply Away;lia]. intros i I Eq;apply(f_equal w2n)in Eq.
rewrite !O in Eq by(cbn in I;intuition lia);cbn in I;intuition lia. }
unfold Yj;rewrite(f_equal(@memory 64 _)HFrame:memory head=memory mid),Protect by exact Outside.
rewrite(f_equal(@memory 64 _)EnFrame:memory en=memory launch),(f_equal(@memory 64 _)Frame0:memory launch=memory launch0).
rewrite<-(f_equal fst Same:memory z=memory launch0);apply Keep,Away;lia. }
split.
- exists child,rec;exact(conj Fr(conj Low(conj Gap(proj1 Sh)))).
- split.
+intros ev E;pose proof(proj1(proj1 Sh))as A;unfold YE in E,A;rewrite A in E;injection E as<-;exact(proj2 Sh).
+refine(conj _(conj _ _));swap 1 2.
{ intros ev E;pose proof(proj1(proj1 Sh))as A;unfold YE in E,A;rewrite A in E;injection E as<-.
exists(n2w 0);split;[|reflexivity].
pose proof(proj1 Se)as(Ee&Ce&Em&_).
assert(Snap:Yj launch0 child 32=Yj post child 32)by(exact(YeYA post launch0 child rec(proj1 Ms)Fr Gap(proj1(proj2(proj1 Ss)))Path)).
change(Yj(Yl head)child 32=panSem.Word(n2w 0));rewrite HFrame.
change(Yj mid child 32=panSem.Word(n2w 0)).
rewrite(YeYB en mid child rec v Me Em Ee Ce Fr Gap Qe Body).
change(Yj(Yl en)child 32=panSem.Word(n2w 0));rewrite EnFrame,Frame0.
exact(eq_trans Snap Zero). }
all:intros ev r E R;pose proof(proj1 Sh)as(A&C&_&StackH);unfold YE in E,A;rewrite A in E;injection E as<-;rewrite C in R;injection R as<-.
2:{ pose proof(proj1 Ss)as(_&Rp&_).
destruct(Side rec Rp)as(_&Packet).
destruct(YfM _ _ _ _ _ Path)as(z&Snap&Same).
destruct(YV0 post z rec(proj1 Ms)Rp Snap)as(G&Keep).
pose proof(proj1 Se)as(Ee&Ce&Em&_).
destruct(Yd8N en mid child rec v Me Em Ee Ce Fr Gap Qe Body)as(Keys&Protect).
assert(Mh:mapped head)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Launch Head)).
assert(PH:YhUS head child rec).
{ apply(YhUT post head child rec Packet(YA3 post head Ms Mh)).
- intros low(hp&Hp&Bounds);exists hp;split;[|exact Bounds].
rewrite(f_equal(@globals _ _)HFrame:globals head=globals mid),Keys by(unfold Yd8K;cbn;auto).
rewrite(f_equal(@globals _ _)EnFrame:globals en=globals launch),G0,<-(f_equal snd Same:globals z=globals launch0),G;exact Hp.
- intros a Where;destruct(YhUW child rec a Fr Gap Where)as(Outside&Avoid&_).
rewrite(f_equal(@memory _ _)HFrame:memory head=memory mid),Protect by exact Outside.
rewrite(f_equal(@memory _ _)EnFrame:memory en=memory launch),(f_equal(@memory 64 _)Frame0:memory launch=memory launch0).
rewrite<-(f_equal fst Same:memory z=memory launch0);exact(Keep a Avoid). }
destruct PH as(F& (l&Name&Pl&Cap4) &Loc&Data).
exists l;refine(conj F(conj Pl(conj Name _))).
split.
2:{ split;[exact Cap4|]. intros data Start;pose proof(Data l data Name Start);lia. }
intros a Own;destruct(Loc a Own)as[(i&I& ->)|Rng];[|lia].
assert(i<=232)by(cbn in I;intuition lia).
destruct Fr as(Floor&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact StackH|].
destruct(Ydxs start head(proj1 M)(reached_trans _ _ _ _ _ _ Launch Head))as(r0&R0&fp&top&Fp&Top&Order).
rewrite C in R0;injection R0 as<-.
pose proof(proj1 Ss)as(_&Rp&_).
destruct(Side rec Rp)as((base&cap&B&L&Apart) &_).
destruct(YfM _ _ _ _ _ Path)as(z&Snap&Same).
destruct(YV0 post z rec(proj1 Ms)Rp Snap)as(_&Keep).
pose proof(proj1 Se)as(Ee&Ce&Em&_).
pose proof(proj2(Yd8N en mid child rec v Me Em Ee Ce Fr Gap Qe Body))as Protect.
assert(W:forall i,List.In i[8;16;232] ->Yj head child i=Yj post child i).
{ intros i I;destruct(YetK child rec(child+n2w i)%w Fr Gap(ex_intro _ i(conj I eq_refl)))as(Outside&High).
unfold Yj;rewrite(f_equal(@memory 64 _)HFrame:memory head=memory mid),Protect by exact Outside.
rewrite(f_equal(@memory 64 _)EnFrame:memory en=memory launch),(f_equal(@memory 64 _)Frame0:memory launch=memory launch0).
rewrite<-(f_equal fst Same:memory z=memory launch0).
apply Keep;intro Eq;rewrite Eq in High;rewrite Yo in High by(pose proof(w2n_lt child);lia);lia. }
exists base,cap,top;rewrite !W by(cbn;auto);exact(conj B(conj L(conj Top(conj(proj2 Order)Apart)))).
Qed.
End Qc60.
Module Qc61.
Import Qbs QaI Qay Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qgj QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU Qan QbX Qab Qay Qau Qfq Qa7.
Import alignment.
Import QbC QbJ Qr3 Qfp Qfx Qa3 Qal3 QhK QXw Qbo7.
Theorem YhUg input ctxt s0 k sys fin lower bs pl rows n bo arr ret en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGD sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YD bs) ->reached(Yh guestFn_process_unchecked_system_transaction)sys preparation en ->exists mid,evaluate(preparation,en)=(None,mid).
Proof.
intros D start Sys U P Time Run Base Bs Init Floor Lo At.
destruct(Ydf4 input ctxt s0 k sys fin lower bs pl rows n bo arr ret D Sys U P Time Run Base Bs Init Floor Lo)as(after&last&frame&msg&rec&gas&Visit&Exec&_&_&_&_&_&_&_&finish&fee&value& (post&Path&_) &_).
assert(C:code sys=Yi)by(exact(YJ QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Sys)).
assert(after=en)by(exact(YOO sys after en C Visit At));subst after.
exact(Ygyp en post(YJ _ _ C _ _ At)Path).
Qed.
End Qc61.
Module Qc62.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb2 QT QcD QfG Qce QaI Qai QbC QJ Qab Qfp QY QN QG Qk4.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import Qgd Qf3 Qc61 Qbo7.
Theorem YhUh input ctxt s0 k b first lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached YaO b(Yh guestFn_process_unchecked_system_transaction)first ->Yl first=Yl b ->lower<=clock first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->forall fin ret after,evaluate(Yh guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->reached(Yh guestFn_process_unchecked_system_transaction)first YaA after ->exists mid,evaluate(preparation,after)=(None,mid).
Proof.
intros D start At First Frame Cut U P.
pose proof(reached_trans _ _ _ _ _ _ At First)as Root.
destruct(YcxJ input ctxt s0 k first lower D Root Cut U P)as(b0&f0&hdr&bo&arr&pl&rows&n&bs&At0&_&Frame0&_&J0&Input&KeyEnd&Head&I0&B0).
assert(b0=b)by exact(Yfl start b0 b(evaluate_decls_functions _ guestAst s0 D)At0 At);subst b0.
assert(F:Yl first=Yl f0)by congruence.
assert(Journal:YFl first bo arr(n2w 0)).
{ change(YFl(Yl first)bo arr(n2w 0));rewrite F;exact J0. }
assert(Initial:Ysy first bs).
{ change(Ysy(Yl first)bs);rewrite F;exact I0. }
assert(Builder:YT3 first(w2n arr+128)).
{ change(YT3(Yl first)(w2n arr+128));rewrite F;exact B0. }
pose proof(YmX input ctxt s0 k first _ first D(reached_trans _ _ _ _ _ _ At First)(reached_root _ _))as Key.
pose proof(YcxS b first hdr bs pl rows n bo arr Frame Input Initial KeyEnd Head Key Journal Builder)as Group.
pose proof(proj1(proj2 Initial))as KeyLo.
intros fin ret after Run Time Visit.
pose proof Input as(_&Bs&Lo&Fit&Rlo&Rhi&_).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yl first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct Journal as(hp&key&journal&owner&tab&_&_&_&_&_&_&_&_&_&Owner&Slot&Floor&_).
rewrite B in Owner;injection Owner as<-.
exact(YhUg input ctxt s0 k first fin lower bs pl rows n bo arr ret after D Root U P Time Run ltac:(lia)B Group Floor KeyLo(reached_trans _ _ _ _ _ _ Visit(Yrf after))).
Qed.
End Qc62.
Module Qc63.
Import Qno.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavU Qavi Qck Qat Qfx Qfp Qhk QkV QEK Qacr QZ QbT QaI Qb7 Qai Qab QU QN QT QJ QG Qavq QaG QaC Qdi QbS QaK QlZ Qn5 QtL.
Open Scope N_scope.
Import Qbqc.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QawQ QawR Qb50 Qb57 Qb58 Qb59 Qb5E Qb5w Qbq6 QbqD QbqG QbqL Qb5v.
  Import Qar.
  Import Qbqm Qbqj Q9t Q6S.
Theorem YhUi input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8l sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists after tailfin child msg before last packet tx log buf directory floor fence first target stop address,YNj after tx log address/\fresh_keep_h sys after tx/\ Ya after(strlit "msg")msg/\YbD after msg/\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ reached body sys YeH before/\Ya before(strlit "out")packet/\ evaluate(YeH,before)=(Some(panSem.Return rv),last) /\ Yl fin=Yl last/\clock fin=clock last/\ Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yj after msg 24=Word target/\memory after target=memory sys target/\ system_builder_geometry sys bs tx arr buf floor/\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(YUW bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)tailfin ->YUW bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)before) /\ (forall a,YA tx 72 a ->memory before a=memory tailfin a) /\ (YCV false after after tailfin(ValWord child) /\ Ya2 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YoQ after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (exists launch,reached YaA after prepared launch/\YGw launch tx log address/\fresh_keep_h sys launch tx/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YE launch child/\ YaV launch bs tx msg fence first owns/\ YoQ launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) \/exists raised dispatch ended val finish post end_ YJF, (raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\ reached YaA after YaL dispatch/\ YoQ dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao dispatch msg 152 first/\ reached YaL dispatch Yxf post/\ evaluate(Yxf,post)=(YdK raised val,end_) /\ Yl ended=Yl end_/\Yl finish=Yl ended/\ YCV raised after finish tailfin(ValWord child) /\ Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YJF/\ Ya2 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YoQ post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yao post msg 152 first/\ Ydq post child msg/\ YaV post bs tx msg fence first owns/\ Yh2q post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns/\ (raised=false ->YaV finish bs tx msg fence first owns/\ YoQ finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ exists launch,reached YaA after prepared launch/\YGw launch tx log address/\fresh_keep_h sys launch tx/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YE launch child/\ YaV launch bs tx msg fence first owns/\ YoQ launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yj launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\ (raised=true ->YaV tailfin bs tx msg fence first owns/\ YoQ tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ YbD tailfin msg/\fresh_keep_h sys tailfin tx)).
Proof.
intros D start Out Site U U2 Cut Run S CellFit.
set(P:=fun(tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(YaV mid bs tx msg fence first owns ->YoQ mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaV returned bs tx msg fence first owns/\ YoQ returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ (forall a,YA tx 72 a ->memory returned a=memory mid a) /\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop).
destruct(Yh3T input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv P D Out Site U U2 Cut Run S CellFit(Yh3N input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U U2 Cut Run S CellFit))as(after&tailfin&child&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&address&AF&TA&MsgA&WarmA&Journal&A&T&B&OutWord&R&Ef&Cl&Target&Lo&Hi&Op&Saved&Geo& (mid&returned&Mid&Frame&Result&Keep&Fit&Span96) &Cases).
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,dir,floor,fence,first,target,stop,address.
split;[exact AF|];split;[exact TA|];split;[exact MsgA|];split;[exact WarmA|].
refine(conj Journal(conj A(conj T(conj B(conj OutWord(conj R(conj Ef(conj Cl(conj Target(conj Lo(conj Hi(conj Op(conj Saved(conj Geo(conj Fit(conj Span96(conj _(conj _ Cases)))))))))))))))))).
2:{ intros a0 A0;change(memory(Yl before)a0=memory(Yl tailfin)a0);rewrite Frame,<-Mid;exact(Keep a0 A0). }
intro Layout.
destruct(Yets bs pl rows n bo arr tx log buf cell dir msg fence first floor _(w2n fence)tailfin mid Mid Layout)as(Tables&Catalog).
exact(Yets bs pl rows n bo arr tx log buf cell dir msg fence first floor _(w2n fence)returned before Frame(Result Tables Catalog)).
Qed.
End Qc63.
Module Qc64.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb2 QZ QT QU QaI Qai Qaf QJ Qab Qfp QY QN Qau QG QXw.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import Q8P QbWu QXw Qbo7.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhUj input ctxt s0 k b sys fin lower rv after msg post:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached YaO b body sys ->Yl sys=Yl b ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->reached body sys YaA after ->Ya after(strlit "msg")msg ->reached YaA after prepared post ->Yj post msg 152=Yj after msg 152/\Yj post msg 160=Yj after msg 160.
Proof.
intros D start At Entry Frame U P Ord SysRun After Msg Path.
pose proof(evaluate_clock _ _ _ _ SysRun)as Clock.
destruct(YgLo input ctxt s0 k b sys lower D At Entry Frame ltac:(lia)U P)as(bo&arr&pl&rows&n&bs&Input&Journal&Rows).
destruct(Rows fin rv SysRun Ord)as(en&last&child&m&te&before&returned&out&tx&log&builder&operand&InitialGas&Credit&Target&CodeAtOpen&Test&Site&Run& (Ch&Name) &Layout&Packet&Link&Empty& (Order&Floor) &Block& (fence&first&G&Ix&hp&other&Hp&Linked&Links& (a&z&Both&LA&LB) &Sa&Sb) & (Inputs&Handle) &Inc).
pose proof(reached_trans _ _ _ _ _ _ At Entry)as Sys.
pose proof(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Sys)as C.
assert(en=after)by(eapply YOO;[exact C|eapply reached_trans;[exact Site|apply Yrf]|eapply reached_trans;[exact After|apply Yrf]]).
subst en;unfold Ya in Name,Msg;rewrite Msg in Name;injection Name as<-.
destruct(Ygyp after post(YJ _ _ C _ _ After)Path)as(mid&Prep).
assert(Mid:reached YaA after prepared mid).
{ change(reached(Seq Skip(Seq preparation prepared))after prepared mid). eapply reached_child;[|exact(seq_right_run _ _ _ _ Prep)].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(mid=post)by(exact(YdZF sys mid post C(reached_trans _ _ _ _ _ _ After Mid)(reached_trans _ _ _ _ _ _ After Path)));subst mid.
destruct Both as(A&B&Bytes&_&Ta&Tz&_).
destruct Links as(La&Lz);rewrite La in A;rewrite Lz in B.
destruct Linked as(x&y&RowsM&_).
inversion RowsM as[|? ? ? ? Ra Rest];subst;inversion Rest as[|? ? ? ? Rz End];subst.
destruct Ra as((_&Wa) &_),Rz as((_&Wz) &_).
change(Yj after msg 152=Word(Yq x))in Wa.
change(Yj after msg 160=Word(Yq y))in Wz.
assert(Wa':Yj after msg 152=Word(Yq a)).
{ rewrite A;change(Yj after msg 152=Word(theWord(Yj after msg 152)));rewrite Wa;reflexivity. }
assert(Wz':Yj after msg 160=Word(Yq z)).
{ rewrite B;change(Yj after msg 160=Word(theWord(Yj after msg 160)));rewrite Wz;reflexivity. }
assert(Time:lower<=clock(snd(evaluate(body,sys))))by(rewrite SysRun;exact Ord).
destruct(YecG 152(or_introl eq_refl)input ctxt s0 k sys after post lower child msg te bs pl rows n bo arr tx log builder fence first hp a D Sys After U P Time Layout Link Empty Inputs G Order Floor Handle Ta Wa' Hp ltac:(intros;lia)Prep)as(_&_&_&_&_&_&_&KeepA&_).
destruct(YecG 160(or_intror eq_refl)input ctxt s0 k sys after post lower child msg te bs pl rows n bo arr tx log builder fence first hp z D Sys After U P Time Layout Link Empty Inputs G Order Floor Handle Tz Wz' Hp ltac:(discriminate)Prep)as(_&_&_&_&_&_&_&KeepZ&_).
exact(conj(eq_trans KeepA(eq_sym Wa'))(eq_trans KeepZ(eq_sym Wz'))).
Qed.
End Qc64.
Module Qc65.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import QZ Qdg QTc Qdi Qa7 Qgg QbA QkR Qa0 Qau QaT QeE Qad.
Import ListNotations.
Open Scope N_scope.
Definition YhUk {F}(head:state 64 F)tx:Prop:=Ygq head tx(Build_record_table 24 52 56 32) /\ Ygq head tx(Build_record_table 56 20 24 8).
Lemma YhUl {F}(mid head:state 64 F)bs tx msg fence first owns lo hi:records_in_order mid tx lo hi tx_rows ->YaV head bs tx msg fence first owns -> (forall j,List.In j[24;56] ->Yj head tx j=Yj mid tx j) -> (forall j tab,List.In j[24;56] ->Yj mid tx j=panSem.Word tab ->w2n tab+88<=scratchStart ->Yj head tab 56=Yj mid tab 56) ->YhUk head tx.
Proof.
intros Init(hp&old&fresh&warm&Ptr&_&Limit&_&_&_&_&_&_&_&_&Tx&_&Group&_)Slot Header.
change(w2n Yy)with scratchStart in Limit.
assert(Find:forall r,List.In r tx_rows ->List.In(record_offset r)[24;56] ->Ygq head tx r).
{ intros r Mem Off.
destruct(YeXa mid tx _ _ _ Init r Mem)as(tab&Before&Empty).
destruct(Ybo head tx _ fresh r Tx Mem)as(xs&q&ys&Eq& ((_&Field) &_)).
assert(Member:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1(proj1 Group q Member))as(Base&Width&Stride&Contents).
assert(Seg:YV q(Yq q)88)by(left;split;reflexivity).
destruct(YhH head hp _ _ _ _ Contents Base Stride _ _ Seg)as(_&_&End).
exists hp,q;split;[exact Ptr|split;[exact Field|split]].
- exact(conj Base(conj Width(conj Stride(YKF _ _ _ _ _ _ Contents)))).
- left;rewrite Slot,Before in Field by exact Off;injection Field as EqTab;subst tab.
unfold Yej;rewrite(Header _ _ Off Before ltac:(lia));exact Empty. }
split;apply Find;cbn[tx_rows List.In record_offset];tauto.
Qed.
End Qc65.
Module Qc66.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QJ Qaf Qag Qav Q1u Qayx QiQ Qc0 Qfp QaI Qbg.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Fixpoint mentions(f:funname)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>mentions f a||mentions f b|While _ b|Dec _ _ _ b=>mentions f b|DecCall _ _ g _ b=>bool_decide(g=f) ||mentions f b|Call k g _=>bool_decide(g=f) ||match k with Some(_,Some(_,(_,b)))=>mentions f b|_=>false end|_=>false end.
Definition YhUm:=outside_names(map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";
"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";
"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"state_fresh_tx";"state_init";
"validate_transaction";"verify_stateless_new_payload"]).
Definition YhUn:=outside_names(map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";
"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";
"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";
"verify_stateless_new_payload"]).
Example ts_checks:forallb(Qag.entry_ok(strlit "ts")YhUm)(functions guestAst)=true/\ keeps_key(strlit "ts")YhUm YeVs=true/\keeps_key(strlit "ts")YhUm YaA=true/\ excludes_site driver_mark outside_driver Qc0.fresh_tx_call=true/\ forallb(YaG(mentions(strlit "run_frames"))YhUn)(functions guestAst)=true/\ excludes_site(mentions(strlit "run_frames"))YhUn Qc0.fresh_tx_call=true/\ mentions(strlit "run_frames")YaA=true/\mentions(strlit "run_frames")body=false/\ driver_mark driver=true/\driver_mark body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhUo {F}(first mid u:state 64 F)q:code first=Yi ->evaluate(Qc0.fresh_tx_call,first)=(None,mid) ->reached body first q u -> (driver_mark q=true/\driver_mark body=false \/mentions(strlit "run_frames")q=true/\mentions(strlit "run_frames")body=false) ->reached YeVs mid q u/\FLOOKUP(globals u)(strlit "ts")=FLOOKUP(globals mid)(strlit "ts").
Proof.
intros C Fresh R Mark.
destruct ts_checks as(Closed&Rest&_&FreshD&ClosedF&FreshF&_).
assert(Cm:code mid=Yi).
{ refine(YJ _ _ C _ _(_:reached(Seq Qc0.fresh_tx_call YeVs)first YeVs mid)).
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
rewrite YGg in R.
destruct(rs_seq _ _ _ _ _ R)as[(Eq&_)|[Inside|(m&Em&Rr)]].
- exfalso;rewrite Eq,<-YGg in Mark;destruct Mark as[(A&B)|(A&B)];congruence.
- exfalso;destruct Mark as[(A&_)|(A&_)].
+pose proof(YaS driver_mark outside_driver(proj1 driver_unique_tables)_ first q u C FreshD Inside);congruence.
+pose proof(YaS(mentions(strlit "run_frames"))YhUn ClosedF _ first q u C FreshF Inside);congruence.
- rewrite Fresh in Em;injection Em as<-.
split;[exact Rr|exact(proj2(Yaj(strlit "ts")YhUm Closed YeVs mid q u Cm Rest Rr))].
Qed.
Corollary YhUp {F}(first mid head:state 64 F):code first=Yi ->evaluate(Qc0.fresh_tx_call,first)=(None,mid) ->reached body first driver head ->FLOOKUP(globals head)(strlit "ts")=FLOOKUP(globals mid)(strlit "ts").
Proof.
intros C Fresh R;destruct ts_checks as(_&_&_&_&_&_&_&_&Dm&Db).
exact(proj2(YhUo first mid head driver C Fresh R(or_introl(conj Dm Db)))).
Qed.
End Qc66.
Module Qc67.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import QZ Qc65.
Import ListNotations.
Open Scope N_scope.
Import string.
Import mlstring.
Import Parameters.
Import Qad Qdi QdS Qaa QwS Qar.
Import Ast.
Import Qayx QaD Q0b Qc0 Qc66 Qbqc QQ Qaf QG QJ QN QT QaI Qno.
Local Opaque Yi guestAst evaluate.
Theorem YhUq {F}(start sys fin after prepared_state head:state 64 F)rv bs tx msg fence first owns:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),fin) ->reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->YaV head bs tx msg fence first owns ->fresh_keep_h sys prepared_state tx -> (forall a,w2n a+8<=scratchStart ->memory head a=memory prepared_state a) ->YbD after msg ->Yj prepared_state msg 152=Yj after msg 152/\Yj prepared_state msg 160=Yj after msg 160 -> (YbD head msg/\Yb6 head tx) /\YhUk head tx.
Proof.
intros M Base Sys Run Driver Tables K Low Warm(A&B).
pose proof(YJ _ _(proj1 M)_ _ Sys)as C.
rewrite YGg in Run,Sys.
destruct(YaE Qc0.fresh_tx_call YeVs sys fin rv eq_refl Run)as(mid&Fresh&_).
assert(Visit:reached QG.entry_call start Qc0.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|apply seq_left_run]. }
destruct(YeVr start sys mid M Base Visit Fresh)as(tx0&Ts&Fields).
pose proof Tables as(hp&_&_&_&_&_&High&_&Tx&Fence&Msg&Bound&_&T&_).
rewrite(YhUp sys mid head C Fresh Driver),Ts in T;injection T as<-.
change(w2n Yy)with scratchStart in High.
assert(Fit:scratchStart<dimword 64)by(vm_compute;reflexivity).
split.
2:{ destruct(YcPi start sys mid M Base Visit Fresh)as(base&stop&Slot&_&_&_&Init).
rewrite Ts in Slot;injection Slot as<-.
refine(YhUl mid head bs tx0 msg fence first owns _ _ Init Tables _ _).
- intros j I;assert(J:j<=56)by(cbn[List.In]in I;lia).
unfold Yj;rewrite Low by(rewrite Yo by lia;lia).
apply(K mid Fresh);left;unfold YA;rewrite Yo by lia;lia.
- intros j tab I Cell End.
unfold Yj;rewrite Low by(rewrite Yo by lia;lia).
apply(K mid Fresh);right;exists j,tab;split;[cbn[List.In]in I|-*;tauto|split;[exact Cell|]].
unfold YA;rewrite Yo by lia;lia. }
split.
- apply(YrU prepared_state head msg ltac:(lia));[intros a[_ End];apply Low;lia|].
change(w2n msg+176<=w2n(theWord(Yj prepared_state msg 152)) /\w2n(theWord(Yj prepared_state msg 152))+88<=w2n(theWord(Yj prepared_state msg 160))).
rewrite A,B;exact Warm.
- apply(Yh7 mid head tx0 Fields);intros spec I;pose proof(YC9 spec I).
unfold Yj;rewrite Low by(rewrite Yo by lia;lia).
apply(K mid Fresh);left;unfold YA;rewrite Yo by lia;lia.
Qed.
End Qc67.
Module Qc68.
Import Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcF QaF FrameIterationWork Qao QQ Qbs QaC Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase QaF.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import QaE Qat QyY Qer QU.
Import ProtectedGlobal.
Import Qb5Y Qb5V QgB QdQ Qbr Qa5 QaR QaI FrameIterationWork.
Import panLang.
Import QT QN QQ Qfx QaI QJ Qa5 QaR Qab QU QaC.
Import QaF Qao FrameIterationWork Qbd.
Import Qa3.
Import finite_map alist.
Import extra.
Import QN QT QJ QU.
Import asm.
Import QO2 QPC Qof Qsu Q8C QbJ Qcw.
Import FrameIterationWork Qer Qa5.
Import Qab QaF QgB Qj5 QdQ Qn6 Qb5k Qb5l Ql3 Qb5j Qy9 Qb4i Qj6 Qke.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qbd QaP Qao.
Import Qer QaI QaF FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal.
Import Qul PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm QiQ.
Import Qo0 QiY.
Import Qro HandlerFam3 CoreSites2 Qn5 CoreSites3.
Import Qbb SiteTracker.
Import QuG QjF QeN QqW Qws QoA Qc4 QKw Qhl Qeg Qgq Qof QhK QIc QKG QKo QbJ QrT QDB QwG QDv QGM.
Import QCH Qkq LowCells QJn.
Import QJ9 QLd Qfq Qat QKk QEz Qdr QDu QaT Qau QK5 QaN QaX QgU QbX QaE Qa7 QK6 Qp8 QKu.
Import panProps.
Import words alignment.
Import QK3 QLN QMB QNe QNf QMM QNq QNG QjZ QhC QLr Qf1 Qva QBE Qsu Qy8 Qa5 QBf QBF QCt QBm QNk Qkz QNE Qj5 Qa3 QNZ QM6 QNF QN6.
Import Parameters SourceSemantics.
Import option.
Import Qw4 Qe3 QhS Qms Qhi Qj0 Qh8.
Import Qom LinRel LinDom.
Import QEg QAA.
Import ZArith.
Import QIe QEL QJg QKl.
Import QDC RmdEffect ShaEffect.
Import QOC QIm QOf QCz QHq.
Import Qj6 SiteTracker Qkq.
Import Qeg.
Import Classical.
Import QJ QU QbJ Qkz QeN Qom.
Import QvH QoA QDr Qao Qn5 QLG QN QaE Qbb QCA.
Import Qww Qm6 FirstDirectRows Qnr Qat Qha.
Import SiteTracker.
Import Qab Qau QQ.
Import Qiq QSz QaP QaT QjZ QCy QRp QdQ Qbs QyY Qb4h Qy9 Qb4i Qb5n.
Import FlooredDriverReturn Qb5p Q9t QaC.
  Theorem YhUr {F}(head last tailfin:state 64 F)rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo lower:let P:=fun x:state 64 F=>Yj7 x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo in mapped head ->Yc7 head bs pl rows n bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n floor<=w2n first ->w2n bs+80<=w2n log ->YGw head tx log address -> (forall a b,reached driver head Yz a ->evaluate(Yz,a)=(None,b) -> ~YetU a ->P a ->P b) -> (forall a ep fin,reached driver head Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->reached Ybq a Yf8 ep ->P ep ->evaluate(Yf8,ep)=(None,fin) ->P fin) ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yl tailfin=Yl last ->P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoN,ep)=(None,fin) /\Yl tailfin=Yl fin.
Proof.
intros P M Tables Low Fit Before Seed Other Child Run Time Exit.
destruct(Yetd head bs pl rows n bo arr tx floor log kbuf address builder msg fence first Tables Low Fit Seed)as(hp&os&fs&ws&J&Cap&Dir&Targets&Layout&Owners&Ext&Reg).
assert(Start:P head).
{ exists nil;split;[|apply Yeqx].
exists(n2w 0),nil;split;[exact J|split;[exact Cap|split;[exact Dir|split;[exact Targets|split;[exists hp,os,fs,ws;exact Layout|exact(conj Owners(conj Ext Reg))]]]]]. }
destruct Seed as(_&Addr&After&_).
assert(Log:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
unfold sourceBase in Low.
destruct(YetZ bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ltac:(lia)Addr ltac:(lia)Log Before After head last rv lower M Start Other Child Run Time)as[H|(ep&fin&Me&Pe&Eval&Fr)].
- left;exact(YWL last tailfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit H).
- right;exists ep,fin;exact(conj Me(conj Pe(conj Eval(eq_trans Exit Fr)))).
Qed.
End Qc68.
Module Qc69.
Import QaC QaI QaW Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QU.
Open Scope N_scope.
Import Parameters.
Import Qak QQ QY QG.
Import SourceSemantics.
Import Qac Qah QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac Qak QaD Qab.
Import alignment.
Import QbL Qhz Qee Qbl Qcf QaI QbK QaG.
Import Qb5p Q9t Qc68 Qy9 Qb5k FrameIterationWork QaF QgB Ql3 Qbn Qcc.
  Import Qb5w Qbq9 Q67 Qat QaC.
Theorem YhUs input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf cell directory floor(owns:word 64->N->Prop)msg fence first address lo tailfin:let P:=fun x:state 64 HostMemory.HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yce s ->lower<=clock s ->YE s child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YUW bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)s ->evaluate(Yce,s)=(Some(panSem.Return(ValWord child)),t) ->Yko s child ->YGw s tx log address ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->lower<=clock t ->Yl tailfin=Yl t ->exists head last out,reached Yce s driver head/\evaluate(driver,head)=(Some(panSem.Return out),last) /\ Yl tailfin=Yl last/\YGw head tx log address/\ YUW bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)head/\ (forall a,w2n a+8<=scratchStart ->memory head a=memory s a) /\ ((forall a b,reached driver head Yz a ->evaluate(Yz,a)=(None,b) -> ~YetU a ->P a ->P b) -> (forall a ep fin,reached driver head Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->reached Ybq a Yf8 ep ->P ep ->evaluate(Yf8,ep)=(None,fin) ->P fin) ->P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoN,ep)=(None,fin) /\Yl tailfin=Yl fin).
Proof.
intros P D start U Saved Site Time Ev Cover Catalog Run Quiet Seed Low Before Cut Back.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YYg input ctxt s0 k lower s child D U Saved Site Time Ev)as(rec&Fr&Cur&Floor&Gap).
destruct(YaE start_call YpA s t _ eq_refl Run)as(next&Call&Tail).
destruct(Ydi s next None _ _ Call)as(p&ls&sh&rv&mid&Ent&Body&End&_).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ren:reached Yce s(Yh guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached Yce s YpA next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaE drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back&Drive&Ret).
destruct(Ydi next back None _ _ Drive)as(q&ds&rt&out&last&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Yce s driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Last:Yl t=Yl back)by(rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(FLOOKUP(locals back)(strlit "child"))in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _<-;reflexivity|discriminate Ret]).
assert(EmptyE:empty_word en)by(exact(YeQ input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en(strlit "evm_empty")D(reached_trans _ _ _ _ _ _ Site Ren)ltac:(cbn;auto))).
assert(In:Yl en=Yl s)by reflexivity.
pose proof(@Yets _ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)s en In Catalog)as Beg.
pose proof(Yh2c en mid child rec rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Ms EmptyE Ev Cur Fr Floor Gap Quiet(proj1 Beg)(proj2 Beg)Body)as Started.
assert(AtHead:Yl head=Yl mid)by exact End.
pose proof(@Yets _ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)mid head AtHead Started)as Joint.
pose proof(YBW head bs tx msg fence first owns _ Cover(proj1 Joint))as Tables.
assert(Empty:empty_word s)by exact(YeQ input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:Yd4 child)by(apply Ylw;rewrite<-(proj2 Ms);apply(Ycm s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(Yete s next head child rec tx log address Ms Ev Cur Floor Gap Cells Empty Quiet Call eq_refl Seed)as HeadSeed.
pose proof(YaP _ _ _ _ Rhead)as Bound;rewrite Run,Dr in Bound;cbn[snd]in Bound.
pose proof(eq_trans Back(eq_trans Last Exit))as Final.
exists head,last,out;split;[exact Rhead|split;[exact Dr|split;[exact Final|split;[exact HeadSeed|]]]].
split;[exact Joint|]. split.
- exact(proj1(Q9V.YecH s next child rec Ms Ev Cur Floor Gap Cells Empty(or_introl Quiet)Call)).
- intros Other Child;exact(YhUr head last tailfin out bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo lower(path_mapped _ _ _ _ Ms Rhead)Tables Low(N.le_refl _)Before HeadSeed Other Child Dr ltac:(lia)Final).
Qed.
End Qc69.
Module Qc6A.
Import Qet Q8L Qkh Qc60 QbI Qc62 Qc63 Qc64 Qc67 QdS Qah Qaw Qno.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QbS Qdi Qacr Qat Qee Qcf QawP Qhz Qai Qb7 QaW QbT Qfp QZ QaI QU Qn5 QaG QY Qab QN QT Qaf QJ QQ QG QtL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb50 Qb5w.
  Import Qar.
  Import Qbqc QawP QaI Qcf Q9t Q6S Qb5E Qba.
Import Qc2g Qc69 Q2p QjN Qy9 FrameIterationWork QaF Ql3 QgB Qb5k Qb2.
  Import QaN QbqA Qb9 Qc65.
Theorem YhUt input ctxt s0 k out beacon sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO beacon ->reached YaO beacon body sys ->Yl sys=Yl beacon ->reached QG.entry_call start Yas out ->reached Yas out body sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8l sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists after tailfin child msg before last packet tx log buf directory floor fence first target stop address,YNj after tx log address/\fresh_keep_h sys after tx/\ Ya after(strlit "msg")msg/\YbD after msg/\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ reached body sys YeH before/\Ya before(strlit "out")packet/\ evaluate(YeH,before)=(Some(panSem.Return rv),last) /\ Yl fin=Yl last/\clock fin=clock last/\ Ya sys(strlit "target")target/\system_builder_geometry sys bs tx arr buf floor/\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(YUW bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)tailfin ->YUW bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)before) /\ (forall a,YA tx 72 a ->memory before a=memory tailfin a) /\ (exists launch launched head final ret,reached YaA after Yce launch/\ evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) /\ Yko launch child/\YE launch child/\YaV launch bs tx msg fence first owns/\ reached Yce launch driver head/\evaluate(driver,head)=(Some(panSem.Return ret),final) /\ Yl tailfin=Yl final/\YGw head tx log address/\ YUW bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)head/\(Ycp head/\(forall ev,YE head ev ->Yad head ev) /\Y4m head/\((forall ev,YE head ev ->YdH head ev) /\YIT head) /\(forall ev,YE head ev ->Yj head ev 112=panSem.Word msg)) /\ (YbD head msg/\Yb6 head tx) /\YhUk head tx/\ let Live:=fun x:state 64 HostMemory.HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in((forall a b,reached driver head Yz a ->evaluate(Yz,a)=(None,b) -> ~YetU a ->Live a ->Live b) -> (forall a ep fin,reached driver head Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->reached Ybq a Yf8 ep ->Live ep ->evaluate(Yf8,ep)=(None,fin) ->Live fin) ->Live tailfin \/exists ep fin,mapped ep/\Live ep/\evaluate(YoN,ep)=(None,fin) /\Yl tailfin=Yl fin)).
Proof.
intros D start Beacon Enter BSFrame Out Site U P Time Run Catalog Cell.
destruct(YhUi input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Time Run Catalog Cell)as(after&tailfin&child&msg&before&last&packet&tx&log&buf&directory&floor&fence&first&target&stop&address&AF&TA&MsgA&WarmA&JournalName&After&Tail&Before&Packet&Incorporate&End&Clock&TargetName&TargetLow&TargetNear&TargetAtChild&TargetRead&Builder&Fit&Span96&PacketPublish&TxKeep&Prep).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof AF as(AFit&LF0&_).
assert(B80:w2n bs+80<=w2n log).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tsys.
exact(YhPC input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log D Out Site ltac:(lia)U P Catalog Builder JournalName). }
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,directory,floor,fence,first,target,stop,address;split;[exact AF|];split;[exact TA|];split;[exact MsgA|];split;[exact WarmA|];split;[exact JournalName|].
split;[exact After|split;[exact Tail|split;[exact Before|split;[exact Packet|split;[exact Incorporate|split;[exact End|split;[exact Clock|]]]]]]].
split;[exact TargetName|split;[exact Builder|split;[exact Fit|split;[exact Span96|split;[exact PacketPublish|split;[exact TxKeep|]]]]]].
assert(Cut:lower<=clock tailfin).
{ pose proof(YaP _ _ _ _ After)as H;rewrite Run,Tail in H;cbn[snd]in H;lia. }
assert(Un:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YB QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
assert(Ready: (exists s,reached YaA after prepared s/\YGw s tx log address/\fresh_keep_h sys s tx/\ evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),tailfin) /\ YE s child/\YaV s bs tx msg fence first owns/\ YoQ s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after s child msg/\ (Yj s msg 168=Word(n2w 1) \/memory s target=memory after target)) -> (exists launch launched head final ret,reached YaA after Yce launch/\ evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) /\ Yko launch child/\YE launch child/\YaV launch bs tx msg fence first owns/\ reached Yce launch driver head/\evaluate(driver,head)=(Some(panSem.Return ret),final) /\ Yl tailfin=Yl final/\YGw head tx log address/\ YUW bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)head/\(Ycp head/\(forall ev,YE head ev ->Yad head ev) /\Y4m head/\((forall ev,YE head ev ->YdH head ev) /\YIT head) /\(forall ev,YE head ev ->Yj head ev 112=panSem.Word msg)) /\ (YbD head msg/\Yb6 head tx) /\YhUk head tx/\ let Live:=fun x:state 64 HostMemory.HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in((forall a b,reached driver head Yz a ->evaluate(Yz,a)=(None,b) -> ~YetU a ->Live a ->Live b) -> (forall a ep fin,reached driver head Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->reached Ybq a Yf8 ep ->Live ep ->evaluate(Yf8,ep)=(None,fin) ->Live fin) ->Live tailfin \/exists ep fin,mapped ep/\Live ep/\evaluate(YoN,ep)=(None,fin) /\Yl tailfin=Yl fin))).
{ intros(s&At&Seed&TxS&Actual&Child&Group&Bound& (Link&Flag&Code) &Operand).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ After At)))as Root.
destruct(Yg9 _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared s)Actual)as(launch&launched&Path&Visit&_&Call).
pose proof(evaluate_clock _ _ _ _ Actual)as STime.
pose proof(YaP _ _ _ _ Visit)as LTime;rewrite Actual,Call in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Call)as Earlier.
destruct(Yh2d input ctxt s0 k lower s launch bs pl rows n bo arr tx log buf cell directory floor msg fence first owns D Un Pn Root ltac:(lia)Path Cover Group Bound)as(Names&LaunchTables&LaunchCatalog).
assert(LaunchTime:lower<=clock launch)by lia.
assert(Active:YE launch child)by(unfold YE;now rewrite Names).
assert(SeedLow:YGw launch tx log address/\(forall a,w2n a+8<=scratchStart ->memory launch a=memory s a)).
{ destruct(YYg input ctxt s0 k lower launch child D Un Pn(reached_trans _ _ _ _ _ _ Root Visit)LaunchTime Active)as(recL&FrL&CurL&FloorL&GapL).
assert(BoundRecL:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord recL))by(now rewrite Names in CurL).
assert(RoomL:w2n child+280<=dimword 64).
{ destruct(YtE child FrL)as(HL&_).
change scratchEnd with 2965299200 in HL;change(dimword 64)with 18446744073709551616;lia. }
assert(CL:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ CL _ _ Root)as CsL.
assert(LowMem:forall a,w2n a+8<=scratchStart ->memory launch a=memory s a)by(intros a La;exact(YhPB s launch recL CsL BoundRecL FloorL ltac:(lia)Path a ltac:(lia))).
split;[|exact LowMem]. exact(Yesi s launch tx log address Seed(fun k _=>f_equal(fun g=>FLOOKUP g k)Names)(YbJ _ _ _ _ Visit)LowMem). }
destruct SeedLow as(SeedL&LowL).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as ToLaunch.
pose proof(evaluate_clock _ _ _ _ Run)as SysTime.
pose proof(YdYx input ctxt s0 k sys lower target beacon D Beacon Enter BSFrame TargetName ltac:(lia)U P Yce launch ToLaunch)as Miss.
assert(Quiet:Yko launch child).
{ destruct(YYg input ctxt s0 k lower launch child D Un Pn(reached_trans _ _ _ _ _ _ Root Visit)LaunchTime Active)as(rec&Fr&Cur&Floor&Gap).
assert(BoundRec:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Names in Cur).
assert(Room:w2n child+280<=dimword 64).
{ destruct(YtE child Fr)as(H&_).
change scratchEnd with 2965299200 in H;change(dimword 64)with 18446744073709551616;lia. }
pose proof Group as(hp&old&fresh&warm&_&_&High&BsEnd&TxEnd&Fence&MsgEnd&WarmEnd&_).
change(w2n hp<=scratchStart)in High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C0 _ _ Root)as C.
apply(YeFD s launch child rec msg target C BoundRec Floor Gap Room ltac:(lia)ltac:(lia)Path Link Flag).
destruct Code as[Disable|To];[now left|].
destruct Operand as[Disable|Preserved];[now left|].
right;split;[now rewrite To|intro Held;exact(Miss(eq_trans Held(eq_trans Preserved TargetRead)))]. }
destruct(Ykm _ _ _ _ _ Path _ _ Call)as(z&Back&Framed).
rewrite Actual in Back;injection Back as<-.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Actual,Call in T;cbn[snd]in T.
destruct(YhUs input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log buf cell directory floor owns msg fence first address(w2n packet+96)tailfin D Un Pn ToLaunch LaunchTime Active Cover(conj LaunchTables LaunchCatalog)Call Quiet SeedL ltac:(lia)B80 ltac:(lia)Framed)as(head&final&ret&PathH&RunH&Fr&ReadyH&Joint&LowH&Cases).
pose proof(YhUf input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell s launch launch launched child head D U P Out Site(reached_trans _ _ _ _ _ _ Out Site)Time Run(YesH sys bo arr pl rows n bs cell Catalog)Cell(reached_trans _ _ _ _ _ _ After At)ltac:(lia)Path eq_refl(reached_trans _ _ _ _ _ _ After(reached_trans _ _ _ _ _ _ At Visit))LaunchTime Active Quiet Call PathH)as(Slot&P1&P2&P3&P4).
assert(SlotHead:forall ev,YE head ev ->Yj head ev 112=panSem.Word msg)by(intros ev E;rewrite Slot by exact E;exact Link).
pose proof(conj P1(conj P2(conj P3(conj P4 SlotHead))))as Placed.
pose proof(YhUj input ctxt s0 k beacon sys fin lower rv after msg s D Beacon Enter BSFrame U P Time Run After MsgA At)as Access.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(YhUq start sys fin after s head rv bs tx msg fence first owns M(Yab _ _ _ D) (reached_trans _ _ _ _ _ _ Out Site)Run(reached_trans _ _ _ _ _ _ After(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit PathH))) (proj1 Joint)TxS(fun a K=>eq_trans(LowH a K)(LowL a K))WarmA Access)as(Orders&Marks).
exists launch,launched,head,final,ret;exact(conj(reached_trans _ _ _ _ _ _ At Visit)(conj Call(conj Quiet(conj Active(conj LaunchTables(conj PathH(conj RunH(conj Fr(conj ReadyH(conj Joint(conj Placed(conj Orders(conj Marks Cases))))))))))))). }
destruct Prep as[(_&_&_&Normal)|(raised&dispatch&ended&val&finish&post&end_&YJF&RaisedReturn&ToDispatch&_&_&ToPost&Raised&_&_&_&_&_&_&_&_&_&_&_&Normal&Exn)].
- exact(Ready Normal).
- destruct raised.
+pose proof(evaluate_clock _ _ _ _ Run)as Ct.
destruct(YhUh input ctxt s0 k beacon sys lower D Beacon Enter BSFrame ltac:(lia)U P fin rv after Run Time After)as(mid&Ok).
pose proof(eq_trans(eq_sym Ok)(RaisedReturn eq_refl))as Bad;discriminate Bad.
+exact(Ready(proj2(proj2(Normal eq_refl)))).
Qed.
End Qc6A.
Module Qc6B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QJ QN QT Qab QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qfq QKX QKO QKw.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb8F Qb8G QGi Q4h Qaa.
Lemma YhUu {F}(s t:state 64 F)lo buf(hp:word 64):initialized_builder_tables s lo buf builder_rows ->w2n buf<=w2n hp ->Y8G lo buf s t ->Yj t lo 24=Word(n2w 0).
Proof.
intros Built Bound Keep.
destruct(Ye7l s lo buf hp Built Bound)as(last&Name&Ix&Size&End&ks&ns&ord&half&Layout&_).
destruct Layout as(_&_&_&_&_&_&_&_&_& (_&Pos) &_).
change(Yj s lo 24=Word(n2w 0))in Pos;unfold Yj in*.
rewrite Keep;[exact Pos| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import QE1.
End Qc6B.
Module Qc6C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb QG Qb2 Qai5 Qsa QJ QN QT Qab QY QU Qai Qan Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qk4 Qfq QbT QKX QKO QKw.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb8F Qb8G Qar QaP Qc6B Qdr QtL QbT QaC QbS Qat Qfp.
Import Qaw5 Qaw4 QfD QAg Qaa Qan QcR.
Theorem YhUv input ctxt s0 k b sys en lower bs pl rows n bo arr tx log buf cell floor fence head packet stop target:let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence head)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->reached YaO b sys_body sys ->Yl sys=Yl b ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Ya sys(strlit "target")target ->reached sys_body sys Yba en ->YbR sys bo arr pl rows n bs cell ->system_builder_geometry sys bs tx arr buf floor ->exists nib,let lo:=N.max(w2n nib+64)(w2n YG)in FLOOKUP(globals en)YaF=Some(ValWord nib) /\w2n pl+64<=w2n bs/\w2n(YD bs)+52<=w2n bo/\w2n bo+72<=dimword 64/\ forall a,Ygt pl bo a ->(104<=w2n a/\w2n a+8<=floor) /\Yfd owns lo bs arr buf a.
Proof.
intros owns D start Beacon Local At Frame Cut U P Target Here Prior Geometry.
pose proof(reached_trans _ _ _ _ _ _ Beacon At)as Root.
destruct(YeEh input ctxt s0 k b sys Yba en pl target lower D Beacon Local Root Target Cut U P Here)as(nib&Name&N0&N1&TP).
destruct(YeEg input ctxt s0 k sys lower target D Root Cut U P Target)as(b2&hdr&bo2&ar&pl2&r2&n2&bs2&Earlier&B2&First& (BO&Hb&_) &_&_& (_&BS&_) &Order&_).
assert(b2=b)by exact(Yfl start b2 b(evaluate_decls_functions _ guestAst s0 D)B2 Beacon);subst b2.
destruct Prior as((Bs&PlLow&PlEnd&_) & (idx&hp&key&journal&bl&tab&_&_&_&_&_&_&_&Arr& (Bo&_) &_) &_).
assert(G:globals sys=globals b)by exact(f_equal(@globals 64 _)Frame).
rewrite<-G,Bs in BS;injection BS as<-. rewrite<-G,Bo in BO;injection BO as<-.
destruct Geometry as[Key[BL TL]Bound Buf Al End Floor].
assert(PL:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BE:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
assert(Scratch:w2n(YD bs)+52<=w2n bo)by lia.
exists nib;cbn zeta;refine(conj Name(conj PlEnd(conj Scratch(conj BE _)))).
intros a Field;destruct(YyO bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PL BE Field)as(p&len&R&W).
assert(Cover:exists p len,owns p len/\YA p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yfd;rewrite Yo by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover.
Qed.
End Qc6C.
Module Qc6D.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import Qau.
Import ListNotations.
Open Scope N_scope.
Import string.
Import mlstring.
Import Parameters.
Import QaT Qa7 QaP.
  Import Ast.
Import Qfp QJ QT.
  End Qc6D.
Module Qc6E.
Import Qbpn Qaa QbpQ Qb7Z QboW Qew QU QGF Qno QN Qaf Qbqp Qbqq Qb5E Qavx Qfp Qb2 Qc49 QwL Qb7c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ QG QY Qab QT QJ Qb7.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import QaC QZ Qat QbS QU QbT QfA QcA QfD Qaa QJ.
Import alignment.
Import QAg QgI Qew Qan Qai QaW.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import panLang.
Import QAg.
Local Abbreviation YHu:=(While outer_guard YcB).
Import QL7 Qau Qar Qae.
Import QzN QDm QwL QaQ.
  Import QCr QwX QtL Qew Qaw Qai QzB.
Import list.
Import pan_commonProps.
Import Qan Qau Qar Qae QBr QaC QU QY QQ QT QJ QZ QaQ Qat.
Import Base.
Import words alignment.
Import QT QU QQ Qab QJ Qar Qae.
Import QbS QaC QG QgI QfA Qat QwL Qbow.
Import QzN QaQ Quu QzB QAg QwX Qvp Qtr QCr Qau QZ Qc3g Qy9 Ql3 Qno Qb7c QBr QdS Qxr Qaa Qc6C Qc5s QKZ QaCp QbT QtL QaW.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qbpp.
Theorem first_joined_incorporation input ctxt s0 k out beacon(sys en t tailfin last returned after:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower livefloor kbuf address target rv child:let wanted:=Ygt pl bo in let seed:=YWK en dir buf packet in let owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YPq u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydf u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached QG.entry_call start YaO beacon ->Ya beacon(strlit "pl")pl ->reached YaO beacon sys_body sys ->Yl sys=Yl beacon ->Ya sys(strlit "target")target ->Y8l sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->system_builder_geometry sys bs tx arr buf floor ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->evaluate(sys_body,sys)=(Some(panSem.Return rv),returned) ->lower<=clock returned ->reached sys_body sys YeH en ->Ya en(strlit "out")packet ->evaluate(Yba,en)=(None,t) ->evaluate(YoD,t)=(Some(panSem.Return rv),last) ->Yl returned=Yl last ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Tables en ->YjC en bs tx buf arr ->YeZ en bs arr ->reached sys_body sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) ->let P:=fun t=>Yj7 t bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in((exists h0 o,Yn tailfin h0/\YhW tailfin tx h0 o nil) \/P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoN,ep)=(None,fin) /\Yl tailfin=Yl fin) ->let bytes:=w2n stop-w2n packet in 96<=bytes ->w2n msg+176<=w2n packet ->YFx en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yj en dir 24=Word(n2w 0) ->YbD tailfin msg ->Yb6 tailfin tx ->YvV tailfin bs ->exists b final hp0 outer sources,reached Yba en Ybp b/\ evaluate(Ybp,b)=(None,final) /\Yl b=Yl en/\ YhW b tx hp0 outer sources/\ ((exists h0 o,Yn tailfin h0/\YhW tailfin tx h0 o nil) ->sources=nil) /\ (((exists v,Ygm sources v) ->wanted(pl+n2w 48)%w/\ Yh1v b bs pl tx msg fence first seed/\ forall mid,reached Ybp b YbH mid ->let Loop:=fun X u=>YkK u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Ydf u bs tx buf arr msg owns X/\YhC u hp0 sources X/\YlS u bs bo buf(Ydd sources) /\YjC u bs tx buf arr) /\YbG u msg) /\YmW b u tx wanted/\Yj4 mid u tx in(forall s X,reached YbH mid(Yh guestFn_idx_start_storage)s ->Done s ->Ymh s msg ->Loop X s ->Ydf s bs tx buf arr msg owns X ->Yh1K mid s bs pl msg X ->FLOOKUP(globals s)Ybt=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->YnD s tx addr) ->YUA start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YvB s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Yh1K mid t bs pl msg(Yg0 s t X))) -> (forall y,sources<>nil ->reached Yba en YUf y ->YhRx y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop) ->YNt sys returned rv bs pl rows n bo arr cell).
Proof.
intros wanted seed owns Reg Tables D start Out Site Beacon Local First Frame Target Pair Cell Geo Journal Run Cut Tail Name Inc Mark Last U P Init Cb Rb After Child Live Ret bytes Len Packet Cat Zero Warm Fields0 Em0.
pose proof(YesH sys bo arr pl rows n bs cell Pair)as Prior.
destruct(YeEV input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv en packet D Out Site U P Cut Run Prior Cell Tail Name)as(Early&_).
destruct(Yh3W input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv D Out Site U P Cut Run Pair Cell)as(a2&f2&c2&b2&p2&A2&T2&B2&O2&D2&E2&K2&G2).
destruct(Yh3Z sys after tailfin en a2 f2 b2 child c2 packet p2(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Out Site))After Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(Dom&Byte&Keep&Keys).
  assert(Rt:YZ tailfin bs tx msg fence first owns).
{ destruct Init as(X&_& ((TablesE&_) &_) &_).
pose proof TablesE as(_&_&_&_&_&_&_&BL0&TL0&MF0&_).
refine(Yh23 en tailfin bs tx msg fence first owns packet bytes TablesE(or_intror(conj eq_refl eq_refl))Len ltac:(lia)ltac:(lia)Packet ltac:(unfold bytes in Len;pose proof(w2n_lt stop);lia)_ _ _(eq_sym Dom) (eq_sym Byte) (fun a Outside=>eq_sym(Keep a Outside))).
all:symmetry;apply Keys;cbn;tauto. }
assert(Stable:YbG en msg/\w2n dir<=w2n buf).
{ destruct Init as(X&_& ((TablesE&Catalog) &Span&_) &_).
split.
- assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(W:YbD en msg).
{ refine(YrU tailfin en msg ltac:(lia)_ Warm).
intros a Within;apply Keep;intros i I E;subst a.
unfold YA in Within;rewrite Yo in Within by lia;lia. }
exact(Yemb en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns Cat TablesE(proj1 W)(proj2 W)).
- destruct Catalog as(h&parts&records&zones&old&fresh&index&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&_&ix&Nix&_&Ready&_) &_).
pose proof(Span h ix H Nix Ready(Yq ix)88(or_introl(conj eq_refl eq_refl)));lia. }
destruct Stable as(Stable&DirBuf).
assert(Here:reached sys_body sys Yba en).
{ eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Run)as FirstTime.
pose proof(YaP _ _ _ _ Here)as Time;rewrite Run,Inc in Time;cbn[snd]in Time.
destruct(YhUv input ctxt s0 k beacon sys en lower bs pl rows n bo arr tx log buf cell floor fence first packet stop target D Beacon Local First Frame ltac:(lia)U P Target Here Prior Geo)as(nib&Ni&PL&BO&BOend&Fields).
assert(KB:FLOOKUP(globals en)Ybt=Some(ValWord buf)).
{ rewrite(YRZ sys en _(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Out Site))Here).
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
rewrite Yo in Low by(pose proof(w2n_lt bs);lia).
destruct(YhUN input ctxt s0 k out sys en t tailfin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address wanted D(Yab _ _ _ D)Out(reached_trans _ _ _ _ _ _ Site Here)ltac:(lia)DirBuf Ord ltac:(lia)PL BO BOend(fun a W=>proj1(Fields a W)) (fun a W=>or_intror W)Ms Init KB Ni ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Bend Align Stable(fun a W=>proj2(Fields a W))U P ltac:(lia)Cb Rb Arr Buf Floor(reached_trans _ _ _ _ _ _ Out Site)Here BufKey O ltac:(lia)Ret Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Inc)as(b&final&hp0&outer&sources&Build&BRun&Fr&Dir&Nil&End).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Fr|split;[exact Dir|split;[exact Nil|]]]]].
intros Sites Inner;destruct(End Sites)as(Rows&Output&_&_&Post).
destruct(Post(fun _ W=>W)Inner)as(Catalog&Words).
exists en,t,last,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
refine(conj Tail(conj Name(conj Inc(conj Mark(conj Last(conj _(conj Journal(conj Early(conj Packet(conj _(conj Rows(conj Output(conj Words Catalog))))))))))))).
- constructor;assumption.
- unfold bytes in Len;lia.
Qed.
Import Qfp Qbqc Qa7.
  End Qc6E.
Module Q63.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qc0 QjD QyB QaY Qat QU Qfp QaI Qab QN QT QJ QaD QtL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation YyP:=(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]YlY).
Lemma Y0g {F}(s t:state 64 F)rv:code s=Yi ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists target,Ya s(strlit "target")target.
Proof.
intros C Run.
change(evaluate(Seq Qc0.fresh_tx_call YyP,s)=(Some(panSem.Return rv),t))in Run.
destruct(YaE Qc0.fresh_tx_call YyP s t rv eq_refl Run)as(mid&Fresh&Rest).
assert(Cm:code mid=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Fresh);exact C).
destruct(returning_ext_target mid t rv Cm Rest)as(target&Target).
exists target;unfold Ya in*;now rewrite(Yh8 _ _ _ _ Fresh)in Target.
Qed.
End Q63.
Module QV7.
Import Base.
Import words.
Import panSem.
Import QPb Qb8B Qbv QaQ QZ Qau QbA QaT Qa0 QdS QDm QCB Qb83 Qb7c QE1 Qk3.
Open Scope N_scope.
Lemma YhUw {F}(s:state 64 F)bs tx msg fence first owns(buf:word 64):YZ s bs tx msg fence first owns ->Yb6 s tx ->w2n buf<=w2n tx ->w2n buf<=w2n(Y8(memory s)tx 40).
Proof.
intros(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&Bl&Tr&_)Floor Before.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybo s tx _ _ spec Tr Member)as(xs&q&ys&E& (_&Field) &_).
pose proof(Floor spec _ Member Field);change(Yj s tx 40=Word(Yq q))in Field.
change(w2n buf<=w2n(theWord(Yj s tx 40)));rewrite Field;cbn;lia.
Qed.
Theorem YhUx {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:let X:=YWK s dir buf packet in YdW s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Yms X s dir packet) ->YeyS s dir buf packet ->YzG s ->Yeyj s(Y8(memory s)bs 72) ->w2n buf<=w2n(Y8(memory s)tx 40) ->YPq s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros X R Phys Pair Block Bound;exact(conj R(conj(YeyV s dir buf packet Phys)(conj(conj Pair Block)(conj Bound(Yez4 s dir buf packet Phys))))).
Qed.
End QV7.
Module Qc6F.
Import QpU.
Import Base Classical.
Import words.
Import panSem.
Import Qfi Qdr QaL Qbi QaT Qae QaP Qar Qa7 Qau QB2.
Open Scope N_scope.
Import Qb7c Qwj QlK QeJ QMw.
Theorem YhUy {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns:registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->owns packet bytes ->96<=bytes ->88<=w2n bs ->w2n msg+176<=w2n packet ->YjX s bs tx msg owns(YWK s dir buf packet).
Proof.
intros(Runtime&h&parts&records&zones&os&fs&ix&H&Directory&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Packet&Heat) &IX)P Wide BL Order hp old fresh warm Hp BB TT WW Group a Where.
unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Cover:forall b len,YcI parts records zones b len ->88<=w2n b ->24<=len ->w2n b+len<=w2n h ->YU b len packet 96 ->YWK s dir buf packet b len).
{ intros b len(C&_)L W E A;right;refine(conj L(conj W(conj A _)));intros top At.
unfold Yn in At;rewrite H in At;injection At as<-;split;[exact E|].
destruct Directory as(_&_&_&_&Ac&_);exists parts,(Ye2z s parts(fun _ ad=>records ad));auto. }
destruct Runtime as(heap&old0&fresh0&warm0&Ptr&A&Max&BT&TF&FM&MF&Fst&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct Where as[Cell|[Cell|[Cell|(r&b&len&I&S&Cell)]]].
- exists bs,80;split;[apply Cover;try exact(proj1 Regions);unfold YU;lia|exact Cell].
- exists tx,72;split;[apply Cover;try exact(proj1(proj2 Regions));unfold YU;lia|exact Cell].
- exists msg,176;split;[apply Cover;try exact(proj1 Heat);unfold YU;lia|exact Cell].
- assert(R:forall r,List.In r((old++fresh)++warm) ->Ybj s h r)by(intros item J;exact(proj1(proj1 Group item J))).
assert(Old:os=old)by(eapply(YhR s h h bs _ _ _ B BB);[intros item J;apply(proj1(proj1 G item(in_or_app _ _ _(or_introl J))))|intros item J;apply R;apply in_or_app;left;apply in_or_app;auto]).
assert(Fresh:fs=fresh)by(eapply(YhR s h h tx _ _ _ T TT);[intros item J;apply(proj1(proj1 G item(in_or_app _ _ _(or_intror J))))|intros item J;apply R;apply in_or_app;left;apply in_or_app;auto]).
subst os fs;assert(C:YuP parts records zones r).
{ apply in_app_or in I as[Early|Warm];[exact(Sep r Early)|].
refine(YeYe s h parts records zones msg Heat warm WW _ r Warm).
intros item J;apply R;apply in_or_app;auto. }
destruct(R r I)as(Base&Wr&Stride&Live).
destruct(YcF s h _ _ _ _ Live Base Stride b len S)as(L&Size&End).
pose proof(proj2(proj1 Group r I)packet bytes b len P S)as Safe.
exists b,len;split;[apply Cover;[exact(C b len S)|exact L|exact Size|exact End|unfold YU in*;lia]|exact Cell].
Qed.
End Qc6F.
Module Qc6G.
Import Base.
Import words.
Import panSem.
Import Qb8B Qbv QZ Qau QbA Qcv Qcy QaT Qay Qae Qbk QdS QDm QCB Qb83 Qb7c QE1.
Open Scope N_scope.
Import list.
Import QtL Qno QW2 Qb7d Qat QaL QaP Qbv Qayb QV7 QdS QwL QCB Qb83 Qb85 Qb7a Qb7c Qc6F QE1 Qb8R.
  Theorem YhUz {F}(sys en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head(owns:word 64->N->Prop):let X:=YWK en dir buf packet in YDe bs pl rows n bo arr tx log buf cell dir msg fence head floor owns en ->QE1.YzG en ->system_builder_geometry sys bs tx arr buf floor ->88<=w2n bs ->owns packet bytes ->96<=bytes ->w2n msg+176<=w2n packet ->Yb6 en tx ->YbD en msg ->Yj en dir 24=Word(n2w 0) ->YeMp(fun _ _=>False)buf dir buf en ->YPq en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns X/\ Ydf en bs tx buf arr msg owns X.
Proof.
intros X(Group&Cat& (ProtEn&_))Pairs Geometry Bs Packet Len Room Fields(Warm0&Warm1)Zero Slab.
pose proof Group as(h&os&fs&ws&H&A&Max&BL&TL&MF&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Cat as(hc&parts&records&zones&old&fresh&index&_&Dir&_&_&_&_&_&_&_&_&_&_&_&_&Floors&_).
destruct Geometry as[Key0[KeyLo KeyHi]ArrEnd BufLo Al BufHi Floor].
pose proof(proj1 Floors)as DirLow.
assert(StopBound:forall p,Yn en p ->w2n packet+96<=w2n p).
{ intros p P0;unfold Yn in H,P0;rewrite H in P0;injection P0 as<-;pose proof(Bounds packet _ Packet);lia. }
pose proof(YeyT en(fun _ _=>False)dir buf packet Slab(proj1(proj2 Dir))ltac:(lia))as Phys.
pose proof(YeyZ en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns Group Packet ltac:(lia)Cat Zero Warm0 Warm1)as Tables0.
pose proof(Yexk en(fun _ _=>False)buf dir packet bs pl rows n bo arr tx log cell floor msg fence head owns bytes Len Tables0 Slab ltac:(lia)ltac:(lia)StopBound)as Reg.
pose proof(Yeyc en(fun _ _=>False)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns X Reg Slab Zero)as Registered.
destruct(Yexh en dir buf packet(w2n arr+128)(YD bs)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros hp Ptr;specialize(StopBound hp Ptr);lia))as(Prefix&Scratch&Buffer).
assert(Mk:Yexo en bs tx X).
{ split;[now left|intros hp r Ptr Ready Slot;exact(Yexm en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns hp r(Build_record_table 40 52 56 8)Tables0 Packet Len ltac:(cbn;tauto)Ptr Ready Slot)]. }
assert(Cov:YB7 en bs X).
{ intros hp row Ptr Ready[Slot|Named].
- exact(Yexl en bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence head owns hp row YaJ true Tables0 Packet ltac:(lia)ltac:(apply in_or_app;right;left;reflexivity)Ptr(YaQ en hp row Ready)Slot).
- exact(Yexn en bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence head owns hp row Tables0 ltac:(lia)Ptr(YaQ en hp row Ready)Named). }
pose proof(YhUw en bs tx msg fence head owns buf Group Fields ltac:(lia))as ReadBound.
assert(BlockApart:Yeyj en(Y8(memory en)bs 72)).
{ intros hp ix r Hp Nix Ri Rr Er.
pose proof(proj1 Registered)as(hq&osq&fsq&wsq&Hq&_&_&_&_&_&_&_&_&_&Blq&Tlq&_&Grq&_).
assert(hq=hp)by(unfold Yn in Hq,Hp;rewrite Hp in Hq;now injection Hq);subst hq.
assert(Rdq:forall q,List.In q(osq++fsq) ->Ybj en hp q)by(intros q Iq;exact(proj1(proj1 Grq q(List.in_or_app _ _ _(or_introl Iq))))).
destruct(ProtEn hp osq fsq ix Hp Blq Tlq Rdq Nix Ri)as(_&S2&_).
destruct(Ybo en bs _ osq YaJ Blq ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& ((_&Gq) &_&_)).
assert(Iq:List.In q(osq++fsq))by(apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(r=q).
{ apply(Ya8 en hp hp r q(YaQ en hp r Rr)(Rdq q Iq)).
rewrite Er;change(theWord(Yj en bs 72)=Yq q);change(Yj en bs 72=Word(Yq q))in Gq;rewrite Gq;reflexivity. }
subst r;intros b1 len c w Sr Si;exact(S2 b1 len c w(or_intror(or_intror(ex_intro _ q(conj Iq Sr))))Si). }
pose proof(YhUx en bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence head owns Registered Phys Pairs BlockApart ReadBound)as EnState.
split;[exact EnState|].
exact(conj Mk(conj(or_introl Buffer)(conj(or_introl Prefix)(conj Cov(YhUy en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns Tables0 Packet Len Bs Room))))).
Qed.
End Qc6G.
Module Qc6H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QdT Qb2 QQ Qah QJ QN QT Qac QY Qaw Qai QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qk4 Qae QbT.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb8F Qb8G Qayb QGi Qc0 QaW QbT QaS Qc6B QTp Qc3i Q5Q Q6O Qba.
  Import QE1.
Theorem YhV0 input ctxt s0 k b first before fin rv lower lo buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->YxO Yk3 b first ->reached QG.entry_call start sys_body first ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->reached sys_body first YeH before ->FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) ->FLOOKUP(globals before)(strlit "bal_accounts")=Some(ValWord lo) -> (Y8G lo buf first before \/Yeyq start first lower lo buf) ->Yj before lo 24=Word(n2w 0) /\YeMp(fun _ _=>False)buf lo buf before/\YzG before.
Proof.
intros D start At Entry Root U P Time Run Here Buf DirName Cond.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)as M.
pose proof(Yab _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M Root)as Mf.
pose proof(evaluate_clock _ _ _ _ Run)as Tsys.
destruct(Qb8F.Yeyr input ctxt s0 k first lower D Root ltac:(lia)U P)as(b2&first2&lo2&buf2&At2&First&Same&Which&Builder&Buf2&Low& (hp&Ptr&Size) &Route).
pose proof(Yfl start b2 b(proj1 M)At2 At)as ->.
destruct Which as[Eq|Later];[subst first2|exfalso;exact(YhRQ b first2 first(path_mapped _ _ _ _ M At)Entry First Later)].
rewrite Buf in Buf2;injection Buf2 as Ebuf;subst buf2.
destruct(YeMt first before _(proj1 Mf)Here)as(Ix&Acc).
pose proof Builder as(last0&Name&_).
change(FLOOKUP(globals first)(strlit "bal_accounts")=Some(ValWord lo2))in Name.
rewrite Acc,Name in DirName;injection DirName as Elo;subst lo2.
assert(Kept:Y8G lo buf first before).
{ destruct Cond as[Ok|Msg];[exact Ok|].
destruct(Route fin rv Time Run Msg)as(other&last&Seen&_&_&_&_&Fr&_).
pose proof(YDO first other before(proj1 Mf)Seen Here)as ->;exact Fr. }
split;[exact(YhUu first before lo buf hp Builder ltac:(lia)Kept)|].
assert(Fresh:reached QG.entry_call start fresh_tx_call first)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_tx_site_heap start first fresh_tx_call M Base eq_refl Fresh)as(h&PH&_&_&Al).
unfold Yn in Ptr;rewrite Ptr in PH;injection PH as<-.
assert(Cb:lower<=clock before).
{ pose proof(YaP _ _ _ _ Here)as T;rewrite Run in T;cbn[snd]in T;destruct(evaluate(YeH,before))as[r z]eqn:E;cbn in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(Yeyv start before lower M Base U P(reached_trans _ _ _ _ _ _ Root Here)Cb)as(stop&fp&sp& (Hstop&_) &_&_&_&_&_&Align&_).
assert(Floor:YaK(w2n hp)(globals before)).
{ refine(Yeyw first before _(proj1 Mf)_ Here);exists hp;split;[exact Ptr|lia]. }
destruct Floor as(g&Hg&Span);rewrite Hstop in Hg;injection Hg as<-.
split;[|exact(Yeyx first before lo buf hp stop _(proj1 Mf)Here Low ltac:(lia)Builder Kept(YbJ _ _ _ _ Here) (YHk _ _ _ _ Here) (proj1 Span))].
refine(YeMr(fun _ _=>False)buf lo buf first before(YeMq first lo buf hp(fun _ _=>False)Builder Low Ptr Al ltac:(lia)(proj2 Size)(fun _ _ Bad=>False_rect _ Bad)) (YbJ _ _ _ _ Here) (YHk _ _ _ _ Here)Acc Ix _ Kept).
intros h H;unfold Yn in H;rewrite Ptr in H;injection H as<-;exists stop;exact(conj Hstop(conj Align Span)).
Qed.
End Qc6H.
Module Qc6I.
Import Qb8Y Qb8X.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qb4n Qb9F Qb8R QbW Qat QZ QbS Qy9 Qaa QaE Qey QQ QwS Qno QN Qae QdS Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbVe QbVf QZ6 QaF Qew Qag QGi Qb9 Qab QG QJ.
Local Example ancestor_storage_index:keeps_key(Yaf true)YhK Yz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhV1 {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo:let Inv:=YDe bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=F)in let Live:=fun x:state 64 F=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in mapped s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->mapped start ->reached QG.entry_call start Yz s ->eval s Yar=Some(ValWord(n2w 64)) ->evaluate(Yz,s)=(None,t) ->Inv s ->Ycp s ->driver_orders bs pl bo msg tx head s ->Live s -> (Inv t/\driver_orders bs pl bo msg tx head t) /\Ycp t/\Live t.
Proof.
intros Inv Live M PL Before After End BA Low M0 Site Fetch Call Pair(ev&rec&Fr&Lo&Gap&Stack) ((Warm&Fields) &Early)LiveS.
destruct LiveS as(prior& (rn&L&Facts) &Bound).
pose proof Facts as(_&_&_&_& (hp&old&fresh&warm&Lay) &_).
change(YgV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm)in Lay.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&Bs&_&_&_&_&Group&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgJH start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia)Call)as(St&G&Mem).
pose proof(YTN s t _ M Fetch YgJJ Call)as J.
pose proof(Yap _ _(proj1 system_keeps_builder_globals)(Yz,s)(proj1 M)ancestor_storage_index _ _ Call)as Index.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(W:forall a,YQy bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a B C;apply Mem;[exact B|lia]).
assert(Keep:forall a,w2n log<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a B C;apply W;[right;lia|exact C]).
assert(Pt:Yn t hp)by(unfold Yn;rewrite G by(cbn;tauto);exact H).
pose proof(YgJI s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Lay Pt A(conj(N.le_refl _)Max)ltac:(apply G;cbn;tauto)ltac:(apply G;cbn;tauto)Dom Byte W)as Post.
split.
2:{ split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|].
destruct(YgJL s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L hp old fresh warm Before After G J Dom Byte W Lay Post(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Floor).
exists next;split;[exists count,L;exact Result|exact Floor]. }
split.
- refine(Yf21 s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp hp old fresh warm M Pair Lay Pt A(conj(N.le_refl _)Max)_ _ _ _ Dom Byte Low ltac:(lia)ltac:(lia)_ Post _).
+apply G;cbn;tauto.
+apply G;cbn;tauto.
+apply G;cbn;tauto.
+intros[];[exact Index|apply G;cbn;tauto].
+intros;apply Keep;lia.
+exact(YgJK s t bs pl rows n bo arr tx log _ fence first hp _ Group W).
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+split.
*apply(YrU s t msg ltac:(lia));[intros a[Start Limit];apply Keep;lia|exact Warm].
*apply(Yh7 s t tx Fields);intros spec I;pose proof(YC9 spec I).
unfold Yj;apply Keep;rewrite Yo by lia;lia.
+intros a E;rewrite<-(Early a E);apply W.
*unfold YQy;destruct E as[[<-|[<-|[<-|[<-|[]]]]]|(_&Below&_)];try rewrite Yo by lia;lia.
*exact(Yezq head s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1 Pair)H a E).
Qed.
End Qc6I.
Module Qc6J.
Import Qb8Y Qb8X Qb8W Qan.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qb4n QbVd Qb9F Qb8R QbW Qat QZ QbS Qy9 Qaa QaE QlE Qey QQ QwS Qno QrL QN Qae QdS Qay QhH Qar Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YhV2 {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo:let Inv:=YDe bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=F)in let Live:=fun x:state 64 F=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in mapped s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(Yaf true)=FLOOKUP(globals s)(Yaf true) -> (forall k,List.In k Qb4n.rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall hp a,Yn s hp ->(w2n pl<=w2n a \/(w2n a+16<=w2n pl/\w2n YG<=w2n a/\Yezk head a)) ->w2n a+8<=w2n hp ->YgJF bs log a ->memory t a=memory s a) ->Inv s ->driver_orders bs pl bo msg tx head s ->Live s -> (Inv t/\driver_orders bs pl bo msg tx head t) /\Live t.
Proof.
intros Inv Live M PL Before After End BA Low G Index J Dom Byte W Pair((Warm&Fields) &Early)LiveS.
destruct LiveS as(prior& (rn&L&Facts) &Bound).
pose proof Facts as(_&_&_&_& (hp&old&fresh&warm&Lay) &_).
change(YgV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm)in Lay.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
assert(Keep:forall a,w2n log<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a B C;apply(W hp a H);[left;lia|exact C|unfold YgJF;lia]).
split.
2:{ destruct(YgJG s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Before After G J Dom Byte ltac:(intros top x Ptr Lx Ux Safe;exact(W top x Ptr ltac:(left;lia)Ux Safe)) (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Post) &Floor).
exists next;split;[exists count,L;exact Post|exact Floor]. }
split.
- refine(Yf22 s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp hp old fresh warm M Pair Lay _ A(conj(N.le_refl _)Max)_ _ _ _ Dom Byte Low ltac:(lia)ltac:(lia)_ _).
+unfold Yn;rewrite G by(cbn;tauto);exact H.
+apply G;cbn;tauto.
+apply G;cbn;tauto.
+apply G;cbn;tauto.
+intros[];[exact Index|apply G;cbn;tauto].
+intros;apply Keep;lia.
+intros a Cell;apply(W hp a H).
*left;pose proof(YJf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a Cell);lia.
*exact(YtT _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a Cell).
*intros K1 K2.
destruct Cell as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YA in C;try lia.
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_).
destruct(proj1 Group r I)as(_&Away).
assert(Key:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(YD bs)64)by(left;apply QhH.active_key_region).
specialize(Away _ _ b len Key Seg);unfold YU in Away;lia.
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+split.
*apply(YrU s t msg ltac:(lia));[intros a[Start Limit];apply Keep;lia|exact Warm].
*apply(Yh7 s t tx Fields);intros spec I;pose proof(YC9 spec I).
unfold Yj;apply Keep;rewrite Yo by lia;lia.
+intros a E;rewrite<-(Early a E);apply(W hp a H).
*destruct E as[Old|(LowWord&_&FrontierWord&WorkspaceWord&_)].
-- left;destruct Old as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by lia;lia.
-- right;auto.
*exact(Yezq head s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1 Pair)H a E).
*intros K1 K2;destruct E as[[<-|[<-|[<-|[<-|[]]]]]|(_&Below&_)];try rewrite Yo by lia;lia.
Qed.
End Qc6J.
Module Qc6K.
Import Qb8Y.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC BBCopy Qb4n QbVl QbSt QbSs QbSy QbSv Qb8l Qb8R QEf Qat QZ QT Qag QbS Qy9 Qcq QaF Qaa QaG QaE Qey QQ QwS QaI Qno Qbd Qac Qai Qb9 QJ QY QN Qar QGi QG QE1 QdS.
Import QbTl.
Open Scope N_scope.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhV3 start sys head s t lower op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo:let main:=Yh guestFn_process_unchecked_system_transaction in let Inv:=YDe bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=HostMemory.HostMemory)in let Live:=fun x:state 64 HostMemory.HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Inv s ->Ycp s ->driver_orders bs pl bo msg tx head s ->Live s ->YgCn s bs pl rows n bo arr tx log buf address msg fence first lo -> (Inv t/\driver_orders bs pl bo msg tx head t) /\Ycp t/\Live t.
Proof.
intros main Inv Live M Base U P Root Path At Time AtHead Range Fetch Call After PL BO Pair(child&r&Fr&Lo&Gap&E' &R' &_) ((Warm&Fields) &Early)LiveS Ready.
destruct(YYo start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
unfold YE in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgCq s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo X After LiveS Ready)as(L&hp&old&fresh&warm&Rows&Lay&Storage).
destruct(Yvr s ev Buf Arena(Copy ev E))as(H32&H64&Gas&Align&_).
pose proof(Y7R start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Ms N X Buf Arena(Ybs _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof Foot as(St&Bs&Ts&Keep&High&top&Pt&Al&Span).
pose proof(YTN s t _ Ms Fetch(YgCP op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
assert(LK:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a Hit;apply Keep;left;left.
destruct Hit as[B|[T|[Msg|(item&b&len&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists item,b,len;split;[apply in_or_app;now right|auto]. }
split.
2:{ split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|].
destruct(YgCg s t ev rec bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp old fresh warm L Rows Lay After Dom Byte J(conj St(conj Bs(conj Ts(conj(fun a K=>Keep a(or_introl K))(proj2(proj2(proj2(proj2 Foot)))))))))as(next& (count&Result) &Floor).
exists next;split;[exists count,L;exact Result|exact Floor]. }
split.
- destruct memory_route_keys as(KT&KF&KA).
refine(Yf0b s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm Ms Pair Lay Pt Al Span Bs Ts _ _ Dom Byte(fun a K=>Keep a(or_intror K))LK).
+exact(Yap _ _(proj1 accounts_key_preserved)(Yz,s)(proj1 Ms)KA _ _ Call).
+intros[].
*exact(Yap _ _(proj1 system_keeps_builder_globals)(Yz,s)(proj1 Ms)KT _ _ Call).
*exact(Yap _ _(proj1 system_account_index_name)(Yz,s)(proj1 Ms)KF _ _ Call).
- pose proof(w2n_lt hp);split.
+split.
*apply(YrU s t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(Yh7 s t tx Fields);intros spec I;pose proof(YC9 spec I).
unfold Yj;apply LK;right;left;unfold YA;rewrite Yo by lia;lia.
+intros a Hit;rewrite<-(Early a Hit);apply Keep;right.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|(_&Below&_)];try rewrite Yo by lia;lia.
Qed.
End Qc6K.
Module Qc6L.
Import QcR QdV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QeR Qjr QXJ QbI5 QbjN QPE Qzw Qt4 QbrA QbI0 Qat QfK QT QU QkL Qoo Qaw Qan Qaa QcT Qah Qql QaE Qgy QaU Qbm QsP QdN QQ QbO Qa9 QbF Qfd Qac Qai Qb61 Qcp QJ Qeq Qab QY QN QkG QG QKH Qd2 Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YhV4 input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b head buf cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxW(panLang.DecCall(if ext then strlit "code" else strlit "a")(YR7 ext)(Yxw ext)[panLang.Var Local(strlit "addr")]T))))) ->Yel(effect_function YcP 3)T=true -> (Yel(effect_function YcP 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yal bs tx ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->let Rows:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in(ext=true ->forall en z v aa ak,reached main sys(YB8 ext)en ->Y7 en ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YB8 ext,en)=(Some(panSem.Return v),z) ->Rows en ->Ya6 z ev rec/\Rows z) ->Rows h ->Rows t.
Proof.
intros D start main builder Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Before After SP Nib OriginHead PL O BA DirLow Rows Code Init.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Frame:forall x y,Yl y=Yl x ->Rows x ->Rows y)by exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(Operand:forall x y,mapped x ->YlP x y ->Rows x ->Rows y).
{ intros x y Mx(G&Dom&Byte&Words).
apply(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte);[intros;now rewrite G|now rewrite G|exact Words]. }
assert(Stack:forall stmt x y fuel o,Yel(effect_function YcP fuel)stmt=true ->mapped x ->Ya6 x ev rec ->evaluate(stmt,x)=(o,y) ->YaZ o ->Rows x ->Rows y).
{ intros stmt x y fuel o Check Mx St Call Flow.
destruct(Yt1 stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
exact(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I))) (Yeu4 stmt x y fuel o Check Mx Call Flow)Words). }
destruct(Yfe4 _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(_& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(Operand h t Ms Done Init)|apply(Frame l1 t F1)].
pose proof(Operand h u1 Ms Keep1 Init)as Rows1.
destruct(Yfe7 _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(Frame l2 l1 F2).
pose proof(Operand u1 u2 M1 Keep2 Rows1)as Rows2.
destruct(Yfe5 _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(_& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(Operand u2 l2 M2 Done Rows2)|apply(Frame l3 l2 F3)].
pose proof(Operand u2 u3 M2 Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Stack chg u3 l3 2%nat _ Cc M3(proj1 LF3)E Lf Rows3). }
pose proof(Stack chg u3 u4 2%nat _ Cc M3(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(Yt5 u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrG chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeJ _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlA _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWj u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxW u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKg start u4 lower(strlit "c")M0(Yab _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YM6 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
pose proof(Yh4F u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b c(strlit "c")head buf cell dir floor packet stop M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before DirLow ltac:(lia)ltac:(lia)Rows4)as Rows5.
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yit _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(Yxw ext)=Some([(strlit "addr",One)],(YB8 ext,YR7 ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypr(Yxw ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yin(Yxw ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Frame last l3 Ft).
pose proof(YjV u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yfo en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygr h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YB8 ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(Frame u5 en eq_refl Rows5).
assert(HZ:Ya6 z ev rec/\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:Yec en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygl en bs tx _(YdY u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YPn input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
exact(Ygpe input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ v D M0 Sys Site U P RowsE PL Before ltac:(lia)O BA DirLow SP Nib OriginHead Kp Kb Kaddr Body ltac:(lia)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(Stack T u6 last 3%nat r Ct(path_mapped _ _ _ _ Ms Next) (YiC z u6 ev rec eq_refl(proj1 HZ))Tail Lf(Frame z u6 eq_refl(proj2 HZ))).
Qed.
End Qc6L.
Module Qc6M.
Import QcR QdV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QxN Qjr QbNQ QbI4 QbjN Qzw Qt4 Qat QT QU QbI2 QbI3 Qan Qaa Qah QaE Qgy QtX QQ QbO Qa9 QbF Qac Qai Qcp QJ QaW Qeq QgS Qab QY QaL QN QG Qay Qak Qd2 Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YhV5 input ctxt s0 k sys ex ef v lower head buf cell dir floor packet stop bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Yf5 ex tx(YD bs) ->Yb1 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->G ef.
Proof.
intros D start builder G Sys Visit U P Time Sponge Gap After SP Nib OriginHead PL O BA Low Prefix RM C Idx Order Addr High Fit Run.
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
destruct(Yit _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb1 en bs tx)by exact(YdY ex en _ _ eq_refl Idx).
assert(Key:Yec en bs tx target)by(left;exact(conj High Fit)).
destruct(Ygl en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya7 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(VisitEn:reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)en).
{ exact(QY.reached_trans _ _ _ _ _ _ Visit ltac:(rewrite Sh;exact In)). }
pose proof(Ygpe input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target v1 D M0 Sys VisitEn U P(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ex en eq_refl Prefix)PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb Kaddr Body ltac:(lia))as CacheZ.
destruct(YfeI input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjB ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Yf5 u1 tx(YD bs))by exact(YjB z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yit _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycr u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Yf5 en2 tx(YD bs))by exact(YjB u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPj input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YfvU head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en2 z2 v2(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z en2 eq_refl CacheZ)C2 PL(proj1 Order)Gap ltac:(lia)O BA Low Me2 Sk Body2)as Cache2.
apply(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 last2 Final(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z2 u2 eq_refl Cache2)).
Qed.
Theorem YhV6 input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Y7 en ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G en ->Ya6 z ev rec/\G z.
Proof.
intros D start builder G main Sys Site U P Time Sponge Order Arena B Key Run Gap After SP Nib OriginHead PL O BA Low Rows.
pose proof B as(N&_&_& (R&Cache&Idx) &_).
destruct(YaM _ _ _ N)as((Fr&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
split.
- destruct(YfeR input ctxt s0 k sys en z(ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa&ak&_&_& (Stack&_) &_);exact Stack.
- pose proof(YaP _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(YhV5 input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first(ev+n2w 240)%w D Sys Site U P(N.le_trans _ _ _ Time Ck)Sponge Gap After SP Nib OriginHead PL O BA Low Rows R Cache Idx Order Key Hi Fit Run).
Qed.
End Qc6M.
Module Qc6N.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr Qzw QbW QfK Qag QiP QQH Qao QbI QzK QaE Qbm QQ QbF Qfd Qir Qb61 Qcp QJ QrL QN QG QKH Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Example expand_catalog_frame:List.Forall YdFA(Yaf true::Yi7).
Proof. repeat(apply Forall_cons;[unfold YdFA;split;vm_compute;reflexivity|]);constructor. Qed.
Lemma YhV7 {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv head buf cell dir floor packet stop:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Ycj o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->Y7 x ->QJ.entry_call x(strlit "extend_memory")args Ydb ls rt ->evaluate(Ydb,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydb u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(Ysz start u Cs Hit)as(amount&Arg&Small).
destruct(Yqm u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(Keep:forall key,List.In key(Yaf true::Yi7) ->FLOOKUP(globals t)key=FLOOKUP(globals x)key).
{ intros key I;destruct(proj1(Forall_forall _ _)expand_catalog_frame key I)as(Closed&Ok).
exact(Yap key YdF4 Closed(Ydb,u) (proj1 M)Ok _ t Body). }
intros _ _.
exact(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x t M Dom Be(fun key I=>Keep key(or_intror I))(Keep _(or_introl eq_refl))Low).
Qed.
Lemma YhV8 {F}(head:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop stmt x y ev rec fuel o:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in Yel(effect_function YcP fuel)stmt=true ->mapped x ->YH ev ->Ya6 x ev rec ->evaluate(stmt,x)=(o,y) ->YaZ o ->G x ->G y.
Proof.
intros G Check Mx Fr St Call Flow.
destruct(Yt1 stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
exact(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I))) (Yeu4 stmt x y fuel o Check Mx Call Flow)Words).
Qed.
End Qc6N.
Module Qc6O.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QbI5 QbNQ Qc6N QYV QbI6 QtI QL4 Qzw Qt4 QbrA QbI0 QrA Qat QfK QZ QU Qaw Qet QcT QbI Qah Qql QaE QaU Qbm QsP QdN QQ QbO QbF Qfd Qac Qai QJ Qab Qaj Qbl QY QN QG Qas.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YhV9 input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b head buf cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start(copy_prefix q)h ->Yad h ev ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=floor ->w2n log<=w2n arr+128 ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\(YdH h ev ->Yie h t ev rec) \/YAU(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yad u ev/\Y7 u/\ Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u/\(YdH h ev ->Yie h u ev rec) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start builder Root Buf Bh U P Before After DirLo ArrLo Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:YdH h ev ->Yie h h ev rec)by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(YfeU h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact Done|];split;[exact(YO6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h t Ms H Rows)|intro Al;exact(YqE h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K)]. }
pose proof(YO6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h u3 Ms H3 Rows)as Rows3.
assert(G3:YdH h ev ->Yie h u3 ev rec)by(intro Al;exact(YqE h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yel(effect_function YtU 2)Yfj=true)by(vm_compute;reflexivity).
assert(Ch:Yel(effect_function YcP 2)Yfj=true/\ keeps_local(strlit "addr")Yfj=true/\keeps_local(strlit "acc")Yfj=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlA _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ split.
{ exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop l3 t F3(YhV8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Yfj u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Rows3)). }
intro Al;apply(Yny h l3 t ev rec(f_equal(@Yx _)F3)).
exact(YHf h u3 l3 ev rec(G3 Al)(YEn Yfj u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(Ygr h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YP0 h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Yfj 2 _ Cc M3 B3 E Lf). }
pose proof(YhV8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Yfj u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(Yt5 u3 u4 h root stack ev rec tail l bs tx msg fence first Yfj 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrG Yfj u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytd Yfj u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeJ _(Yfj,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeJ _(Yfj,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlA _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(Yfer u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGm u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya7 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YKg start u4 lower(strlit "acc")M0(Yab _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(Yh4F u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b c(strlit "acc")head buf cell dir floor packet stop M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before DirLo ArrLo ltac:(lia)Rows4)as Rows5.
destruct(YM6 u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ys7 Yfj u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Ydi u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGm,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yj;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(YqE h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YHf h u3 u4 ev rec(G3 Al)(YEn Yfj u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
Qed.
End Qc6O.
Module Qc6P.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeR Qjr QbI5 QbNQ Qc6N QYV Q8K QbWS QPE Qzw QqN QbDR QfK QT QmF QbIC QbI QaE QaU Qbm QkD QQ QbF Qfd Qac Qcp Qaq QJ QbD Qaj QN QkG QdY Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YhVA {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r:panSem.code x=Yi ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yad z ev/\YlP x z.
Proof.
intros Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yk2 _(YkB 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfNG x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfNZ x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(Yfo x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
exact(conj G(conj D(conj B Low))). }
split;[exact N|split;[exact(Yfeu x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YUa x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.
Local Lemma YhVB {F}(x y z:state 64 F):YlP x y ->YlP y z ->YlP x z.
Proof.
intros(G&D&B&W) (G' &D' &B' &W').
exact(conj(eq_trans G' G)(conj(eq_trans D' D)(conj(eq_trans B' B)(fun a U=>eq_trans(W' a U)(W a U))))).
Qed.
Lemma YhVC {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r head buf cell dir floor packet stop:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->mapped x ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yad x ev -> (forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->Yad u ev ->copy_span u ev args) ->evaluate(YAw,x)=(r,z) ->Yah r ->Ya6 z ev rec/\Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros Before After Rows M B Buf Span Run Good.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yad u ev/\YlP x u).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G).
split;[exact(Y6U h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)|].
split;[exact(Yed s t ev E Fp)|].
apply(YhVB x s t G);exact(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s))))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yel Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcQ copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YhVA u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy(YhVB x u y K Cells))). }
pose proof(Yu9 copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
assert(Id:YlP x x)by(repeat split;reflexivity).
destruct(YlA _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Id))E Lf)as(I&_&K);exact(conj(proj1(proj1(proj2(proj2 I))))(YO6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z M K Rows)).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Id))E Logic.I)as(I&_&K).
destruct(YaM _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yel(effect_function YcP 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+exact(proj1(proj1(proj2(proj2(YP0 h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+exact(YhV8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop copy_pc y z ev rec 3 r CheckPC My Fr St R Lf(YO6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M K Rows)).
Qed.
End Qc6P.
Module Qc6Q.
Import QcR QdV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qjr Qc6O Qc6N QYV QbIB QbT1 QbT6 QbT7 Q8K QbWS Qc6M QbI4 QtI QL4 Qzw Qt4 Qc6P Qat QT QU Qoo QiP Qan Qet Qaa QbI Qah QzK QaE QaU QQ Qa9 QbF Qac Qai Qcp Qaq QJ QaW Qab Qaj Qbl QY QN QbH4 QG QdY Qay Qak Qd2 Qas Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YhVD input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b head buf cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yal bs tx ->Yad h ev ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\(YdH h ev ->Yie h t ev rec) \/YAU fb h ev(strlit "warm_after_charge") /\YAU fb h ev(strlit "ext_code_of") /\ (exists u last aa ak,reached fb h YAw u/\mapped u/\Yad u ev/\Y7 u/\ Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u/\(YdH h ev ->Yie h u ev rec) /\ evaluate(YAw,u)=(r,last) /\Yl t=Yl last).
Proof.
intros D start builder main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After SP Nib OriginHead PL O BA DirLow Rows Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
destruct(YhV9 input ctxt s0 k Yun h t r lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop D Root Buf Bh U P Before After DirLow ltac:(lia)Rows Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&RowsX&Gx&Addr&Rx&F)].
{ left;exact Done. }
unfold Yun in S,Rx.
destruct(YlA _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgCw x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YAx x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydi x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydb,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YhV7 start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv head buf cell dir floor packet stop C Hit M Bx Bf Ba Ent Eval Before After RowsX)as RowsY.
destruct(Y41 start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygr h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:Y7 u5)by(unfold Y7,YaH in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yed y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yit _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:Ypr(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yin(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygr h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaP _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YhV5 input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first(ev+n2w 240)%w D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge KeyGap After SP Nib OriginHead PL O BA DirLow(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y en Frame RowsY)RM CodeCache Idx Order Kaddr Hi Fit Body)as RowsZ.
destruct(YfeQ input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 D Sys(reached_trans _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(YfcY input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:YdH h ev ->Yie h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in*.
assert(Inside:reached QG.entry_call start Ydb dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(Ysz start dx C Inside)as(amount&Arg&Small).
pose proof(Y1E start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al) (proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(Yny h y u5 ev rec(f_equal(@Yx _)Frame)Gy)as G5.
refine(YqE h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Ygr h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z u eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
Theorem YhVE input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in Yem h ->Yad h ev ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h ->evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yah r ->Ya6 y ev rec/\Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y.
Proof.
intros D start builder main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After SP Nib OriginHead PL O BA DirLow Rows Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YhVD input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop D Sys Site Time Order Bh Live Floor U V Before KeyGap After SP Nib OriginHead PL O BA DirLow Rows Run Good Ty)as[(Done&Saved&K)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&G&Tail&Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YN site(strlit "buffer_read")args ->Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->Yad v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y9l h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl(YgDS h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YhVC u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r head buf cell dir floor packet stop Before After Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(conj(YiC last y ev rec(f_equal(@Yx _)Frame)St)(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last y Frame Cl)).
Qed.
End Qc6Q.
Module Qc6R.
Import Qm0 Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr QbW2 Qc6L QbI5 QnS Qc6M Qzw Qt4 QbNG QbT0 QbW0 QFt Qat QT QkL QWe Qan Qy9 Qvk QaF QaG QyX QaE Qn2 QQ QaI Qac Qai Qb9 Qcp QJ QaW QY QN QG Qay Qd2.
Import Qc6Q QbWT BBCopy Qaj QdY.
Import QbTl.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhVF input ctxt s0 k op lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YD bs)+64<=w2n log ->(op=49 \/op=63 \/op=59 \/op=60) ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->G s ->Live s ->G t/\Ycp t/\Live t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low KeyGap Kind Fetch Call Before(prior& (rn&items&State) &Floor).
pose proof(Yj3 input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(YYo start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Sys Path At Time AtHead)as(_&Ready&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
assert(Keep:forall x y,YU6 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->G x ->G y).
{ intros x y[Eq|(Mx&Dm&Byte&Keys&Idx)]Words Gx.
- exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(YvS head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx Words Gx). }
assert(Result:YbK t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\G t/\Ya6 t ev rec).
2:{ destruct Result as((next& (count&End) &Bound) &Gt&StT).
split;[exact Gt|split;[exists ev,rec;auto|exists next;split;[exists count,items;exact End|exact Bound]]]. }
refine(Yfuv G Keep main sys s t ev rec op bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(destruct Kind as[->|[->|[->| ->]]];cbn;auto 8)Hit Fetch Ms Fr Gap Lo B After _ Call).
intros h y out Visit Eq Run Good.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Before)as Gh.
pose proof(YcW s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items B After Eq(ex_intro _ prior(conj(ex_intro _ rn State)Floor)))as Rh.
pose proof(YjV s h h root stack ev rec tail l bs tx msg fence first N Eq(conj X(conj C(fun addr _=>f_equal(fun st:state 64 HostMemory=>memory st addr)(eq_sym Eq)))))as J.
pose proof(Ygr s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj St L)Ix))))as(_&_&LF&Ih).
assert(Bh:Ycj h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj N(conj J(conj LF Ih))).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Visit)as Ht;rewrite Run in Ht;exact(N.le_trans _ _ _ Time Ht). }
assert(BaseS:w2n YG<=w2n bs)by lia.
destruct Kind as[->|[->|[->| ->]]].
- destruct(YfeT input ctxt s0 k _ YCb Ykl false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tails_checked)Yzw Sys Visit Time Order Bh BaseS U P Run Good Ty)as(aa&ak&_&_&Ly&_).
split.
+exact(YgJp input ctxt s0 k _ YCb Ykl false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first(n2w 0)address lo items D op_balance_shape(proj1 account_tails_checked)Yzw Sys Visit Time Order Bh BaseS U P Run Good Ty B After ltac:(discriminate)Rh).
+split;[|exact(proj1 Ly)].
exact(YhV4 input ctxt s0 k _ YCb Ykl false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop D op_balance_shape(proj1 account_tails_checked)Yzw Sys Visit Time Order Bh BaseS U P Run Good Ty B After Sponge Nib OriginHead PL O BA Low ltac:(discriminate)Gh).
- destruct(YfeT input ctxt s0 k _ hash_tail Ykl false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)Yzw Sys Visit Time Order Bh BaseS U P Run Good Ty)as(aa&ak&_&_&Ly&_).
split.
+exact(YgJp input ctxt s0 k _ hash_tail Ykl false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first(n2w 0)address lo items D op_extcodehash_shape(proj2 account_tails_checked)Yzw Sys Visit Time Order Bh BaseS U P Run Good Ty B After ltac:(discriminate)Rh).
+split;[|exact(proj1 Ly)].
exact(YhV4 input ctxt s0 k _ hash_tail Ykl false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop D op_extcodehash_shape(proj2 account_tails_checked)Yzw Sys Visit Time Order Bh BaseS U P Run Good Ty B After Sponge Nib OriginHead PL O BA Low ltac:(discriminate)Gh).
- destruct(YfeT input ctxt s0 k _ size_tail YBa true sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Visit Time Order Bh BaseS U P Run Good Ty)as(aa&ak&_&_&Ly&_).
split.
+refine(YgJp input ctxt s0 k _ size_tail YBa true sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first(n2w 0)address lo items D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Visit Time Order Bh BaseS U P Run Good Ty B After _ Rh).
intros _ en z v aa' ak' SiteE Arena Ben Addr Body Rows.
exact(YgJm input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' first(n2w 0)address lo items D Sys SiteE U P Time BaseS Order Arena Ben Addr Body KeyGap After Rows).
+split;[|exact(proj1 Ly)].
refine(YhV4 input ctxt s0 k _ size_tail YBa true sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Visit Time Order Bh BaseS U P Run Good Ty B After Sponge Nib OriginHead PL O BA Low _ Gh).
intros _ en z v aa' ak' SiteE Arena Ben Addr Body Cat.
exact(YhV6 input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log msg fence first aa' ak' head buf cell dir floor packet stop D Sys SiteE U P Time BaseS Order Arena Ben Addr Body KeyGap After Sponge Nib OriginHead PL O BA Low Cat).
- change(reached main sys(Yh guestFn_op_extcodecopy)h)in Visit.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(out,y))in Run.
pose proof(Yed s h ev(f_equal(@Yx _)Eq)Buf)as Buffer.
assert(Copy:Yem h).
{ intros active Aev;change(Yzc(memory(Yl h))active=true);rewrite Eq.
apply Ready;change(YE(Yl s)active);rewrite<-Eq;exact Aev. }
destruct(YgKe input ctxt s0 k sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first(n2w 0)address lo items D Copy Buffer Sys Visit U P Time BaseS Order Bh B KeyGap After Rh Run Good)as(Stack&Rows).
split;[exact Rows|split;[|exact Stack]].
exact(proj2(YhVE input ctxt s0 k sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop D Copy Buffer Sys Visit U P Time BaseS Order Bh B KeyGap After Sponge Nib OriginHead PL O BA Low Gh Run Good)).
Qed.
End Qc6R.
Module Qc6S.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qbnx Qbnu QaX4 QG QJ Qb0 Qai Qdz QdT QaC QDf QlZ QmW QaI Qa9 Qcx Qek Qfx QZ QU QaS QT Qb2 Qfp Qan QY Qab Qbnt QbC QFo Qw3.
Import QaoF.
Open Scope N_scope.
Theorem YhVG input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists beacon first ws bs lo hi,reached QG.entry_call start YaO beacon/\ reached YaO beacon(Yh guestFn_process_unchecked_system_transaction)first/\Yl first=Yl beacon/\ (first=sys \/Y2N Yk3 beacon Yoh first sys) /\ Y9X lo hi/\Ya5 start ws/\ forall selected,reached YaO beacon(Yh guestFn_process_unchecked_system_transaction)selected ->Yl selected=Yl beacon ->forall fin ret,lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->exists en after last frame msg te tx log builder pl rows n bo arr item fence head,reached(Yh guestFn_process_unchecked_system_transaction)selected Ycl en/\ reached Ycl en YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\ opened_child_layout after frame/\YmR after frame/\ Yj after frame 112=panSem.Word msg/\Yht after msg te/\ Yc7 after bs pl rows n bo arr tx log builder msg fence head/\ Ygk after msg bs/\Ydq after frame msg/\ Yal bs tx/\w2n YG<=w2n bs/\ YbY after bs ws item/\Ysd after ws bs lo hi/\ Yn1 start after ws lo hi.
Proof.
intros D start Site Cut Prior Saved.
destruct(YgyV input ctxt s0 k sys lower D Site Cut Prior Saved)as(beacon&first&bs&pl&rows&n&bo&arr&ws&item&Beacon&First&Frame&Choice&Base&Bs&Tables&KeyOrder&Workspace&Cache&Older&lo&hi&SourceLow&Forest&Registry).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspace|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(reached_trans _ _ _ _ _ _ Beacon Selected)as Reach.
assert(SelectedFrame:Yl selected=Yl first)by(now rewrite Same,Frame).
assert(BsSelected:FLOOKUP(globals selected)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal(@globals _ _)SelectedFrame:globals selected=globals first);exact Bs).
assert(SelectedTables:YGD selected bs pl rows n bo arr)by(change(YGD(Yl selected)bs pl rows n bo arr);rewrite SelectedFrame;exact Tables).
pose proof(YgyR first selected bs ws item SelectedFrame Cache)as SelectedCache.
pose proof(YgyS first selected ws bs lo hi SelectedFrame(proj1(proj2(proj2 Forest))))as SelectedForest.
destruct(Ygyb input ctxt s0 k selected fin lower bs pl rows n bo arr ret ws item D Reach Prior Saved Enough Run Base BsSelected SelectedTables KeyOrder Workspace SelectedCache Older)as(en&after&last&frame&msg&te&tx&log&builder&Entry&At&Ret& (Child&Message) &Open&Packet&Link&Empty&Group&Cached& (Order&Floor) & (fence&head&Active&Inputs&Warm) &Preserve&OlderOpen).
destruct Group as(hp&old&new&Ptr&_&Limit&BsBefore&TxBefore&BsKeep&_).
assert(Alloc:YaK(w2n bs)(globals after))by(exists hp;split;[exact Ptr|lia]).
assert(Protected:Ysd after ws bs lo hi)by(exact(conj BsKeep(conj Alloc(conj(Preserve lo hi SelectedForest) (proj2(proj2(proj2 Forest))))))).
assert(RegistryAfter:Yn1 start after ws lo hi).
{ apply(Yd7D start first after bs ws lo hi).
- exact(Yd7A start first selected after bs(Yd7B start first selected bs SelectedFrame)OlderOpen).
- exact Registry.
- exact(YUM first bs ws item Cache).
- exact(proj2(proj2(proj2 Forest))).
- destruct(proj2(proj2(proj2 Workspace)))as(nib&Binding&_);now exists nib. }
exists en,after,last,frame,msg,te,tx,log,builder,pl,rows,n,bo,arr,item,fence,head.
repeat first[assumption|split].
Qed.
End Qc6S.
Module Qc6T.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import ffi.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc6S Qbo3 Qbnz QaX3 QG QJ QaW QY Qai Qdz QdT Qb2 Qb0 QaI Qfp QEK QaN Qcf Qcx Qab QT QN Qaf QuJ Qa8 Qag QFo Qw3.
Import QaoF.
Open Scope N_scope.
Local Opaque evaluate.
Local Example child_tail_keeps_bs:keeps_key(strlit "bs")Ydu YaA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhVH input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->exists beacon first ws bs lo hi,reached QG.entry_call start YaO beacon/\ reached YaO beacon(Yh guestFn_process_unchecked_system_transaction)first/\Yl first=Yl beacon/\ (first=sys \/Y2N Yk3 beacon Yoh first sys) /\ Y9X lo hi/\Ya5 start ws/\ forall selected,reached YaO beacon(Yh guestFn_process_unchecked_system_transaction)selected ->Yl selected=Yl beacon ->forall fin ret,lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->exists after last child,reached(Yh guestFn_process_unchecked_system_transaction)selected YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),last) /\ ((evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),last) /\ exists finish,YCV true after finish last(ValWord child)) \/exists launch launched item,reached YaA after Yce launch/\ evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) /\ hi<=w2n ws/\w2n bs<=scratchStart/\lower<=clock launch/\ FLOOKUP(globals launch)(strlit "bs")=Some(ValWord bs) /\ YbY launch bs ws item/\YGF launch ws bs lo hi/\ Yn1 start launch ws lo hi).
Proof.
intros D start Site Cut Prior Saved.
destruct(YhVG input ctxt s0 k sys lower D Site Cut Prior Saved)as(beacon&first&ws&bs&lo&hi&Beacon&First&Frame&Choice&SourceLow&Workspaces&Opens).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspaces|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(reached_trans _ _ _ _ _ _ Beacon Selected)as Reach.
destruct(Opens selected Selected Same fin ret Enough Run)as(en&after&last&child&msg&te&tx&log&builder&pl&rows&n&bo&arr&item&fence&head&Entry&At&Ret&Child&Msg&Layout&Packet&Link&Empty&Group&Inputs&Warm&Order&Floor&Cache&Forest&Registry).
pose proof(reached_trans _ _ _ _ _ _ Entry At)as Tail.
pose proof(YaP _ _ _ _ Tail)as Time;rewrite Run,Ret in Time;cbn[snd]in Time.
assert(Last:lower<=clock last)by(lia).
assert(PriorPlus:YC QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
exists after,last,child;split;[exact Tail|split;[exact Ret|]].
destruct(Ygyi input ctxt s0 k selected after last lower child bs pl rows n bo arr tx log builder msg te fence head ws item D Reach Tail Prior Saved ltac:(rewrite Run;exact Enough)Last Layout Link Empty Inputs Warm Group Order Floor Workspaces Cache Ret)as[Fail|(post&Prepared&Finishes&Cached&Protect&OlderPrep)].
- now left.
- right.
destruct(Yg9 _ _ _ _ root_frame_launch_path _ _ _ _ _ Prepared Finishes)as(launch&launched&Path&Launch&_&RunLaunch).
assert(ReachPost:reached QG.entry_call start prepared post)by(exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Reach Tail)Prepared)).
assert(PostTime:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finishes);lia).
assert(Fence:w2n bs<=scratchStart).
{ destruct(proj1(proj2 Forest))as(hp&Heap&Fit&Limit).
change(w2n hp<=scratchStart)in Limit;lia. }
destruct(Ygye input ctxt s0 k lower post launch bs ws item D PriorPlus SavedPlus ReachPost PostTime Path Fence Cached)as(LaunchCache&Keeps&OlderLaunch).
assert(TimeLaunch:lower<=clock launch).
{ pose proof(YaP _ _ _ _ Launch)as AfterLaunch.
rewrite Ret,RunLaunch in AfterLaunch;cbn[snd]in AfterLaunch.
pose proof(evaluate_clock _ _ _ _ RunLaunch);lia. }
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(proj2(Yaj _ _(proj1 block_pointer_after_init)_ _ _ _(YJ _ _ C _ _(reached_trans _ _ _ _ _ _ Reach Tail))child_tail_keeps_bs Launch))as Bs.
exists launch,launched,item;split;[exact Launch|split;[exact RunLaunch|]].
split;[exact(proj2(proj2(proj2 Forest)))|split;[exact Fence|split;[exact TimeLaunch|split;[rewrite Bs;exact(proj1 Forest)|split;[exact LaunchCache|]]]]].
split;[exact(Keeps lo hi(Protect lo hi(proj1(proj2(proj2 Forest)))))|].
apply(Yd7D start after launch bs ws lo hi).
+exact(Yd7A start after post launch bs OlderPrep OlderLaunch).
+exact Registry.
+exact(YUM after bs ws item Cache).
+exact(proj2(proj2(proj2 Forest))).
+destruct(proj2(proj2(proj2 Workspaces)))as(nib&Binding&_);now exists nib.
Qed.
End Qc6T.
Module Qc6U.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc6T Qbo6 Qk4 QXw Q1u Qbo7 QaG QaC QbS Qdi Q67 QaX4 Qcx Qb0 QaS Qb2 Qfp Qcf Qee QG Qaf QJ QY Qab QN QT Qai QaW QaI QFo Qw3.
Import QaoF.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhVI input ctxt s0 k lower b first fin rv after post launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->reached YaO b body first ->Yl first=Yl b ->lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->reached body first YaA after ->reached YaA after prepared post ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->reached Yce launch driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->YE launch child ->Yko launch child ->YaV launch bs tx msg fence tab(Yai(YS bs pl rows n bo arr tx log builder fence tab)packet stop) ->exists ws lo hi item,Y9X lo hi/\Ya5 start ws/\ lower<=clock head/\w2n bs<=scratchStart/\ YbY head bs ws item/\Ysd head ws bs lo hi/\ Yn1 start head ws lo hi.
Proof.
intros D start Prior Saved Beacon Call Frame Time Run At Prepared Launch RunLaunch Head Drive Child Quiet Own.
pose proof(reached_trans _ _ _ _ _ _ Beacon Call)as Sys.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YJ _ _ C _ _ Sys)as Cfirst.
assert(Early:lower<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YhVH input ctxt s0 k first lower D Sys Early Prior Saved)as(beacon&entry&ws&block&lo&hi&Visit&Site&InitFrame&Choice&Base&Workspace&FromEntry).
pose proof(Yfl start beacon b C Visit Beacon)as Same;subst beacon.
destruct(FromEntry first Call Frame fin rv Time Run)as(other&tailfin&frame&Other&Tail&Cases).
assert(other=after).
{ apply(YOO first other after Cfirst).
- exact(reached_trans _ _ _ _ _ _ Other(Yrf other)).
- exact(reached_trans _ _ _ _ _ _ At(Yrf after)). }
subst other.
destruct Cases as[(Raised&finish&Exit)|(original&launched&item&Orig&Returns&End&Limit&Before&Bs&Cache&Forest&Registry)].
{ destruct(Ygyp after post(YJ _ _ Cfirst _ _ At)Prepared)as(mid&Normal).
congruence. }
pose proof(reached_trans _ _ _ _ _ _ At Orig)as OrigAt.
pose proof(reached_trans _ _ _ _ _ _ At Launch)as LaunchAt.
pose proof(Ygyn first original launch Cfirst OrigAt LaunchAt)as Same;subst original.
pose proof Own as(hp&old&fresh&warm&Ptr&Align&Fit&BsBefore&TxBefore&Fence&Msg&Arr&Slot&_).
rewrite Bs in Slot;injection Slot as SameBlock;subst block.
assert(Active:Yc7 launch bs pl rows n bo arr tx log builder msg fence tab).
{ exact(YBW launch bs tx msg fence tab _(YS bs pl rows n bo arr tx log builder fence tab) (fun _ _ W=>or_introl W)Own). }
assert(PriorPlus:YC QG.entry_call start(lower+1))by(intros p x f args p0 ls sh C0 S A E B;exact(Prior p x f args p0 ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:YB QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
rewrite RunLaunch in Returns;injection Returns as FrameWord ExitState.
subst frame launched.
destruct(Ygyo input ctxt s0 k first launch launch launched_child lower child bs pl rows n bo arr tx log builder msg fence tab ws item lo hi D PriorPlus SavedPlus Sys LaunchAt LaunchAt Before RunLaunch Cache Forest Child Active Quiet Limit)as(driver_entry&final&value&DriverAt&Exec&Same&Tables&Cached&Protected&Older).
assert(driver_entry=head).
{ apply(YXt first driver_entry head Cfirst).
- exact(reached_trans _ _ _ _ _ _ LaunchAt DriverAt).
- exact(reached_trans _ _ _ _ _ _ LaunchAt Head). }
subst driver_entry.
assert(HeadTime:lower<=clock head).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ LaunchAt Head))as Order.
rewrite Run,Drive in Order;cbn[snd]in Order.
pose proof(evaluate_clock _ _ _ _ Drive);lia. }
pose proof Tables as(h&ls&fs&ws' &Heap&_&Max&Block&Tx&Gap&Message&Table&Key&_).
assert(Alloc:YaK(w2n bs)(globals head))by(exists h;split;[exact Heap|lia]).
assert(RegistryAtHead:Yn1 start head ws lo hi).
{ apply(Yd7D start launch head bs ws lo hi).
- exact Older.
- exact Registry.
- exact(YUM launch bs ws item Cache).
- exact End.
- destruct(proj2(proj2(proj2 Workspace)))as(nib&Binding&_);now exists nib. }
exists ws,lo,hi,item;exact(conj Base(conj Workspace(conj HeadTime(conj Limit(conj Cached(conj(conj Key(conj Alloc(conj Protected End)))RegistryAtHead)))))).
Qed.
End Qc6U.
Module Qc6V.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qb2 QT Qav QbS Qc6U QaG Qbo QaI Qai Qee Qaf QJ Qb0 Qab Qdi QbG Qcf Qfp QY QN QG Q1u Qcx.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Example no_driver_in_preparation:excludes_site driver_mark outside_driver preparation=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhVJ {F}(en head:state 64 F):code en=Yi ->reached YaA en driver head ->exists post,reached YaA en prepared post.
Proof.
intros C At;destruct(Ya4 _ _ _ _ At)as[(Bad&_)|(q&u&Step&Rest)];[discriminate Bad|].
change(child_run(Seq panLang.Skip(Seq preparation prepared))en q u)in Step;destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &Skip)].
{ destruct(Ya4 _ _ _ _ Rest)as[(Bad&_)|(q&u&Bad&_)];[discriminate Bad|inversion Bad]. }
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya4 _ _ _ _ Rest)as[(Bad&_)|(q&u&Edge&Fin)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Run)].
- pose proof(YaS driver_mark outside_driver(proj1 driver_unique_tables)preparation en driver head C no_driver_in_preparation Fin)as Bad;discriminate Bad.
- exists u;change(reached(Seq panLang.Skip(Seq preparation prepared))en prepared u).
eapply reached_child;[|apply seq_right_run;exact Run].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity].
Qed.
Theorem YhVK input ctxt s0 k lower b first fin rv after launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->reached YaO b body first ->Yl first=Yl b ->lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->reached body first YaA after ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->reached Yce launch driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->YE launch child ->Yko launch child ->YaV launch bs tx msg fence tab(Yai(YS bs pl rows n bo arr tx log builder fence tab)packet stop) ->exists ws item,YbY head bs ws item/\Ya5 start ws.
Proof.
intros D start U P Beacon Call Frame Time Run At Launch RunLaunch Head Drive Child Quiet Own.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YhVJ after head(YJ _ _ C _ _(reached_trans _ _ _ _ _ _ Beacon(reached_trans _ _ _ _ _ _ Call At))) (reached_trans _ _ _ _ _ _ Launch Head))as(post&Prepared).
destruct(YhVI input ctxt s0 k lower b first fin rv after post launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop D U P Beacon Call Frame Time Run At Prepared Launch RunLaunch Head Drive Child Quiet Own)as(ws&lo&hi&item&_&Work&_&_&Cache&_).
exists ws,item;exact(conj Cache Work).
Qed.
End Qc6V.
Module Qc6W.
Import QaR QbRx Qa5 QE1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qat Qfp QaI Qab QN QT QJ QtL QbXB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaI.
Import Qy9 FrameIterationWork Qb5k.
Import QN Qfp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qab QT QJ.
Open Scope N_scope.
Import Qat QfA QJ.
Import alignment.
Import panLang.
  Import QtL.
Import list.
Import pan_commonProps.
Import QT QJ Qat.
Import Base.
Import words alignment.
Import QT Qab QJ.
Import QfA Qat.
Import Qy9 QtL.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qc6E.
  Import Qab QaT Qc6H Qb8F QbRs.
  Import QbTk BBCopy.
Definition YhVL:list N:= [71;84;85;160;161;162;163;164;240;241;242;244;245;250;255].
Lemma YhVM v:List.In v YgGN ->~(v=49 \/v=63 \/v=59 \/v=60) ->List.In v YhVL.
Proof.
intros I No.
assert(Check:forallb(fun n=>existsb(N.eqb n)(49::63::59::60::YhVL))YgGN=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Check v I)as In.
apply existsb_exists in In as(n&Member&E);apply N.eqb_eq in E;subst n.
destruct Member as[<-|[<-|[<-|[<-|Rest]]]];tauto.
Qed.
End Qc6W.
Module Qc6X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qc6V Qc3l QA6 Qbo8 QC8 Qb2 Qat QT Qag QU Qaw QZy QbS Qayy Qayx Qy9 QaG Qah QaJ QaE QaxP QQ QaI Qai Qee Qaf Qc0 QJ Qab Qdi Qcf Qfp QY QaxO QN QG.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhVN input ctxt s0 k lower b first fin rv after launch launched_child head last ret child bs pl rows n bo arr tx log buf msg fence tab packet stop address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->reached YaO b body first ->Yl first=Yl b ->lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->reached body first YaA after ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->reached Yce launch driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->YE launch child ->Yko launch child ->YaV launch bs tx msg fence tab(Yai(YS bs pl rows n bo arr tx log builder fence tab)packet stop) ->Ya b(strlit "pl")pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+72<=w2n fence ->Yj7 head bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab(w2n packet+96) ->exists kb,w2n kb+128<=w2n pl/\ (forall p x,reached driver head p x ->FLOOKUP(globals x)Yeo=Some(ValWord kb)) /\ storage_layout start head bs pl rows n bo arr tx log buf address msg fence tab(w2n packet+96)kb.
Proof.
intros D start builder U P Beacon Call Frame Time Run At Launch RunLaunch Head Drive Child Quiet Own Local PL BL LT LB BF Live.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YhVJ after head(YJ _ _ C _ _(reached_trans _ _ _ _ _ _ Beacon(reached_trans _ _ _ _ _ _ Call At))) (reached_trans _ _ _ _ _ _ Launch Head))as(post&Prepared).
destruct(Ygyq input ctxt s0 k lower b first fin rv after post launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop D U P Beacon Call Frame Time Run At Prepared Launch RunLaunch Head Drive Child Quiet Own)as(ws&lo&hi&item&_&Work&_&_&Cache&Forest&Placed).
pose proof(reached_trans _ _ _ _ _ _ Beacon Call)as Sys.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Launch Head))as Path.
assert(Cut:lower<=clock b)by(pose proof(Yay _ _ _ _ Call);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(beacon_world_floor input ctxt s0 k b lower pl driver head D U P Beacon Cut Local(reached_trans _ _ _ _ _ _ Call Path))as(other&Slot&End).
rewrite(proj1 Cache)in Slot;injection Slot as<-.
pose proof(proj2(Yezj input ctxt s0 k b lower pl D U P Beacon Cut Local))as Early.
assert(M:mapped start)by exact(conj C(Qah.YQ guestAst _ s0 D)).
assert(Fresh:reached QG.entry_call start Qc0.fresh_tx_call first).
{ eapply reached_child;[exact Sys|rewrite YGg;constructor]. }
destruct(YHQ start first Qc0.fresh_tx_call M(Qaw.Yab guestAst _ s0 D)ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:forall p x,reached driver head p x ->FLOOKUP(globals x)Yeo=Some(ValWord kb)).
{ intros p x Visit;rewrite(proj2(Yaj _ _ Stable _ _ _ _(YJ _ _ C _ _ Sys)Keep(reached_trans _ _ _ _ _ _ Path Visit)));exact Ksys. }
pose proof(Early kb Init)as Kpl.
exists kb;split;[exact Kpl|split;[exact Key|]].
pose proof Live as(prior& (rn&L&_&_&_&_&Tables&_) &_).
exact(Yfxy start head bs pl rows n bo arr tx log buf address msg fence tab(w2n packet+96)kb ws item Cache Work Placed ltac:(lia) (Key _ _(reached_root _ _))ltac:(lia)Tables Live PL BL LT LB BF).
Qed.
End Qc6X.
Module Qc6Y.
Import Qb8Y QbS Qb5k.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import FrameIterationWork QaC Qat Qae Qag Qab QN QJ QQ.
Import Qzw Qb8T Qao Qcp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QGi Qag QaF FrameIterationWork QaI.
Import Qb9 Qb6P Qb8R Qb8S.
Lemma YhVO {F}(head x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev rec(op:word 8):let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped x ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 x ev rec ->Ye5 x op ->eval x Yar=Some(ValWord(w2w op)) ->evaluate(Yz,x)=(None,y) ->G x ->G y.
Proof.
intros G Mx Fr Small Gap St Price Fetch E((Tables&Catalog&Storage) &Orders).
pose proof Tables as(hp&os&fs&ws&H&A&Max&_).
destruct(YGE x y ev rec hp op Price Fetch Mx Fr Small Gap St H Max E)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
set(owns:=Yai(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
destruct(YezR x y hp bs pl rows n bo arr tx log buf cell dir floor(w2n fence)msg fence first owns Mx Dom Byte Keys H Words(fun _ _ W=>or_introl W)Tables Catalog)as(T' &C').
split;[|exact(Yezs head x y bs pl rows n bo arr tx log buf msg fence first packet stop hp H Words Tables Orders)].
split;[exact T'|split;[exact C'|]].
apply(YezP x y bs tx buf arr msg fence first owns Tables Storage Dom Byte).
- intros h P;unfold Yn;rewrite Keys by(cbn;tauto);exact P.
- exact(Yap _ _(proj1 system_keeps_builder_globals)(Yz,x)(proj1 Mx)ProofBatch0080.Qb8T.dispatch_keeps_storage_name _ _ E).
- intros h P a L _;pose proof(eq_trans(eq_sym H)P)as Ep;injection Ep as<-;exact(Words a L).
Qed.
End Qc6Y.
Module Qc6Z.
Import QbTl QeD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnS Qjv Qat QT QqU QdQ QJ3 QU QZy QaF FrameIterationWork Qa5 Qao QbU Qr8 Qbr QaR QQ QyR QaI Qb8 Qac QaB Qb9 Qaf QJ Qab QpW Qb5t QY QN QG.
Import QbTo QbTn Qqs.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Import BBCopy QnS Qe4 Qzw QA6 Qat QT Qan QaF QaE Qn2 QQ QaI Qai Qb9 QJ QY QN QG Qay Qd2.
Import QC8 QZy QbVU QbVV QbVW QlQ.
Import HostMemory.
Import QbVc QdS QbVg QbVm QbTk Qg6 QgG QgC Qb5s QbVn QbVw QbWC QbWU QbWV.
Import ListNotations.
  Theorem YhVP input ctxt s0 k lower cut sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->lower<=cut ->YAZ start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yq6 head cut ->w2n YG<=w2n pl ->Ybc start pl ->Yh6 start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n(YD bs)+64<=w2n log ->YNs start pl ->w2n kb+128<=w2n pl -> (forall p x,reached driver head p x ->FLOOKUP(globals x)Yeo=Some(ValWord kb)) ->let C:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in C head ->forall Aux:state 64 HostMemory.HostMemory->Prop,Aux head -> (forall x y,Yl y=Yl x ->Aux x ->Aux y) -> (forall a b,reached driver head Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->cut<clock b ->YZ0 head a b ->Yetm head a b ->~Yeu3 a -> ~Ya b(strlit "go")(n2w 0) ->YgKi head(fun x=>C x/\Aux x)a b ->C a ->Aux a ->C b/\Aux b) -> (forall a b(op:word 8),reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->cut<clock b ->YZ0 head a b ->YgKi head(fun x=>C x/\Aux x)a b ->C a ->Aux a ->Aux b) -> (forall a b(op:word 8),reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->cut<clock b ->YZ0 head a b ->YqV(w2n op)=false ->storage_pending a op -> (w2n op=71 ->~selfbalance_ready a bs tx) -> (160<=w2n op<=164 ->~YgCU a/\~YgGT a bs pl rows n bo arr tx log buf address msg fence first lo) ->YgKi head(fun x=>C x/\Aux x)a b ->C a ->Aux a ->Aux b -> (w2n op=84/\G a/\Yfxx a bs tx pl) \/ (w2n op=85/\G a/\YgJ3 a bs pl) \/ (w2n op=93/\Yb6 a tx) \/C b) ->forall x,Qbr.driver_prefix head x ->cut<clock x ->Yan Yaq x=true ->(C x/\Aux x) /\layout_trace head(fun y=>C y/\Aux y)x.
Proof.
intros D start G builder main M Base U P Sys Path Time LeCut Prior Credit Sponge Nib Digits PL Before After O BA Low Older Above Packet KeyGap Early Kpl Stable C Seed Aux Initial Transport Finish Step Other.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Path))as Mh.
assert(Move:forall x y,Yl y=Yl x ->C x ->C y).
{ intros x y;exact(YjF start x y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After). }
assert(All:forall x,Qbr.driver_prefix head x ->cut<clock x ->reached driver head Yb7 x/\layout_trace head(fun y=>C y/\Aux y)x/\(Yan Yaq x=true ->C x/\Aux x)).
2:{ intros x Pr Bound On;destruct(All x Pr Bound)as(_&Trace&Now);exact(conj(Now On)Trace). }
intros x Pr.
induction Pr as[|u v Past IH On Iter];intro Bound.
- split;[apply YaxI|split;[constructor|];intro;split;[exact(Move head(Yc8 head)eq_refl Seed)|exact(Transport head(Yc8 head)eq_refl Initial)]].
- destruct(Ye8 u On)as(w&Guard&NZ&Cl).
pose proof(evaluate_clock _ _ _ _ Iter)as Clock;change(clock v<=clock u-1)in Clock.
assert(Strict:clock v<clock u)by lia.
destruct(IH ltac:(lia))as(At&Trace&Live).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
split;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))]|].
split;[exact(layout_next head(fun y=>C y/\Aux y)u v Trace Past On(Live On)Iter)|].
intro Again.
assert(Origin:forall a b,Yl a=Yl(dec_clock u) ->Yl b=Yl v ->clock b=clock v ->YZ0 head a b).
{ intros a b A B E;assert(Lt:clock b<clock u)by lia;exists u,v;exact(conj Past(conj On(conj Iter(conj Again(conj A(conj B(conj E Lt))))))). }
specialize(Live On);destruct Live as(Live&Companion).
destruct(YbMV driver head _ v(YJ _ _(proj1 Mh)_ _ Inside)Inside Iter)as[(mid&fin&Site&Select&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
+assert(Go:~Ya fin(strlit "go")(n2w 0)).
{ intro Stop;destruct(Ye8 _ Again)as(ww&Test&Pos&_).
pose proof(Ycw(dec_clock u)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yaq eval]in Test;rewrite Go in Test;injection Test as<-;contradiction Pos;reflexivity. }
assert(Continue:C fin/\Aux fin).
2:{ split;[eapply(Move fin);[reflexivity|exact(proj1 Continue)]|eapply(Transport fin);[reflexivity|exact(proj2 Continue)]]. }
assert(MidClock:clock mid<=clock u).
{ pose proof(evaluate_clock _ _ _ _ Select)as Ck;change(clock mid<=clock u-1)in Ck;lia. }
apply(Finish mid fin Site Done End Bound(Origin mid fin Frame eq_refl eq_refl) (ex_intro _ u(conj Past(conj On(conj Frame(conj(N.le_trans _ _ _ Clock(N.le_sub_l _ _))MidClock))))));[|exact Go|exact(ex_intro _ u(conj Trace(conj On(conj Frame Strict))))|exact(Move u mid Frame Live)|exact(Transport u mid Frame Companion)].
intros(Kind&Clean);apply Go.
assert(Epi:forall ep,evaluate(QdQ.epilogue_call,mid)=(None,ep) ->Yl ep=Yl mid).
{ destruct Clean as[Ok|(z&Snap&Count)];intro ep;[exact(YdC9 mid ep(YJ _ _(proj1 Mh)_ _ Site)Ok)|exact(YdCO mid ep z(YJ _ _(proj1 Mh)_ _ Site)Snap Count)]. }
destruct(Yetp mid fin Done Epi Kind End)as(ep&Same&Exit).
exact(YbMN ep fin Exit).
+set(a:=Ybg(YaX(dec_clock u))pc)in*.
destruct(YTW a out Body)as(op&Fetch).
assert(Ca:C a)by exact(Move u a eq_refl Live).
pose proof(Origin a out eq_refl eq_refl eq_refl)as Orig.
pose proof(Transport u a eq_refl Companion)as Aa.
pose proof(Step a out op Site Fetch Body Bound Orig(ex_intro _ u(conj Trace(conj On(conj eq_refl Strict))))Ca Aa)as Ao.
split.
2:{ eapply(Transport out);[reflexivity|exact Ao]. }
eapply(Move out);[reflexivity|].
assert(Funding:Yve start head a lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,u;refine(conj _(conj Past(conj On(conj _(conj eq_refl(conj Prior Credit))))));lia. }
pose proof(YpD bs pl rows n bo arr tx log builder msg fence first(dec_clock u)a eq_refl(proj2(proj2(Prior u Past On ltac:(lia)))))as Joint.
destruct(YqV(w2n op))eqn:Test.
*destruct Joint as(_& (ev&rec&ca&cb&Fr&Lo&Gap&Stack&_) &_).
exact(YgJ7 start a out bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec op(path_mapped _ _ _ _ Mh Site)Fr Lo Gap Stack Test Fetch Body Before After Ca).
*destruct(classic((Yk0 op \/w2n op=92) \/Ym8 a(w2n op)))as[Read|Rest].
{ exact(YgJV input ctxt s0 k lower sys head a out bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb op D M Base U P Sys Path Site Time Funding Joint Sponge Digits PL Before After KeyGap Early Fetch Body Read Ca). }
destruct(N.eq_dec(w2n op)64)as[Hash|NoHash].
{ destruct Joint as(_& (ev&rec&ca&cb&Fr&Lo&Gap&Stack&_) &_).
unfold w2w in Fetch;rewrite Hash in Fetch.
exact(YgJM start a out bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Path Site))Fetch Fr Lo Gap Stack Body Before After Ca). }
destruct(classic(w2n op=49 \/w2n op=63 \/w2n op=59))as[Account|NoAccount].
{ exact(YgKG input ctxt s0 k sys head a out lower bs pl rows n bo arr tx log buf address msg fence first lo kb(w2n op)D M Base U P Sys Path Site Time Funding ltac:(lia)Fetch Body After Before Joint KeyGap Account Ca). }
destruct(N.eq_dec(w2n op)60)as[CopyCode|NoCopy].
{ unfold w2w in Fetch;rewrite CopyCode in Fetch.
exact(YgKg input ctxt s0 k sys head a out lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Sys Path Site Time Funding ltac:(lia)Fetch Body After Before Joint KeyGap Ca). }
assert(Choice:C out \/storage_pending a op).
{ destruct(classic(Ye5 a op))as[Price|NoPrice].
- destruct Joint as(_& (ev&rec&ca&cb&Fr&Lo&Gap&Stack&_) &_).
pose proof(path_mapped _ _ _ _ Mh Site)as Ma.
left;exact(YgJ6 start a out bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec op Ma Fr Lo Gap Stack Price Fetch Body(YgJW a out ev rec op Ma Fr Stack Price Fetch Body)Before After Ca).
- right;split;[exact NoPrice|apply(YgKh _ NoAccount NoCopy)].
destruct(N.eq_dec(w2n op)93)as[Transient|NoTransient];[now left|right].
destruct(Yry u a(Credit u Past On ltac:(lia))eq_refl)as(_&_&Safe).
refine(YgGO a _ NoTransient _ Safe).
apply(YgDa a _(fun Mem=>Rest(or_intror Mem))).
exact(YgAk a op(fun Ar=>Rest(or_introl(or_introl Ar)))NoHash(fun T=>Rest(or_introl(or_intror T)))NoPrice). }
destruct Choice as[Done|Pending];[exact Done|].
destruct(classic(160<=w2n op<=164/\YgGT a bs pl rows n bo arr tx log buf address msg fence first lo))as[(Range&Logs)|NoLog].
{ exact(YgGW start sys head a out lower(w2n op)bs pl rows n bo arr tx log buf address msg fence first lo kb M Base U P Sys Path Site Time Funding Range Fetch Body After Logs Ca). }
assert(Missing:160<=w2n op<=164 ->~YgCU a/\~YgGT a bs pl rows n bo arr tx log buf address msg fence first lo).
{ intros Range;split;intro ProofLog;apply NoLog;split;try exact Range;[apply YgGU;exact ProofLog|exact ProofLog]. }
destruct(classic(w2n op=71/\selfbalance_ready a bs tx))as[(SelfCode&SelfReady)|SelfMiss].
{ unfold w2w in Fetch;rewrite SelfCode in Fetch.
exact(YgJi input ctxt s0 k sys head a out lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Sys Path Site Time Funding ltac:(lia)Fetch Body After Before Joint SelfReady Ca). }
pose proof(Stable _ _ Site)as Key.
destruct(Other a out op Site Fetch Body Bound Orig Test Pending(fun Eq Rdy=>SelfMiss(conj Eq Rdy))Missing(ex_intro _ u(conj Trace(conj On(conj eq_refl Strict))))Ca Aa Ao)as[(Code&Ga&Target)|[(Code&Ga&Target)|[(Code&Fields)|Else]]];[| | |exact Else].
3:{ unfold w2w in Fetch;rewrite Code in Fetch.
destruct Joint as(_& (ev&rec&ca&cb&Fr&Lo&Gap&Stack&_) &_).
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R;cbn in Time;pose proof(evaluate_clock _ _ _ _ R);lia. }
exact(YgJE input ctxt s0 k sys a out ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb D M Base Sys(reached_trans _ _ _ _ _ _ Path Site)Cut U P After Fr Gap Lo Stack Fields Key Kpl PL Ca Fetch Body). }
2:{ change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Code in Fetch.
exact(YgJ4 input ctxt s0 k lower sys head a out bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M Base U P Sys Path Site Time Funding Joint Sponge Nib PL Before After O BA Low KeyGap Early Fetch Body Ga Key(proj2(proj2(proj1(proj1 Joint))))Older Above Packet Target Ca). }
change(eval a Yar=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Code in Fetch.
exact(YgJ5 input ctxt s0 k lower sys head a out bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M Base U P Sys Path Site Time Funding Joint Sponge Nib PL Before After ltac:(lia)BA ltac:(lia)KeyGap Early Fetch Body Ga Key ltac:(lia)Target Ca).
Qed.
End Qc6Z.
Module Qc6a.
Import Qbrq Qpu Qcs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QnS Qe4 Qzw QA6 Qjv QbXB QbVU QC8 QbWV Qc6X Qb2 Qat QZ QT QU Qaw QZy QlQ QbS Qan Qy9 QaF FrameIterationWork Qa5 QaG Qah QaJ QaE Qbr QaR QQ QaI Qai Qee QJ Qab Qdi QpW Qcf Qfp QY QN QgC QG Qay Qd2.
Import QgG QbTn Qqs Qt4 QbTk Qc6Y Qb9 Qac Qn2 Qb5s Qc6Z Qbpt QaW.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhVQ input ctxt s0 k lower cut b first fin rv after launch launched_child head last ret child bs pl rows n bo arr tx log buf msg fence tab packet stop address cell dir floor dst(Extra:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaO b ->reached YaO b body first ->Yl first=Yl b ->lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->reached body first YaA after ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->reached Yce launch driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->YE launch child ->Yko launch child ->YaV launch bs tx msg fence tab(Yai(YS bs pl rows n bo arr tx log builder fence tab)packet stop) ->Ya b(strlit "pl")pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+72<=w2n fence ->Yj7 head bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab(w2n packet+96) ->Yj head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->w2n msg+40<=scratchStart ->let lo:=w2n packet+96 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence tab floor packet stop in lower<=cut ->YAZ start head bs pl rows n bo arr tx log buf address msg fence tab lo cut ->Yq6 head cut ->w2n YG<=w2n pl ->Ybc start pl ->Yh6 start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n(YD bs)+64<=w2n log ->G head -> (forall kb,w2n kb+128<=w2n pl -> (forall p x,reached driver head p x ->FLOOKUP(globals x)Yeo=Some(ValWord kb)) ->let C:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence tab lo kb in let Active:=fun x=>Ycp x/\Yj7 x bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab lo in C head -> (forall a b p,reached driver head p a ->cut<=clock b ->YgKi head(fun x=>C x/\G x)a b ->C a ->G a ->Extra a) /\ (forall a b,reached driver head Ybq a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybq,a)=(None,b) ->cut<clock b ->YZ0 head a b ->Yetm head a b ->~Yeu3 a -> ~Ya b(strlit "go")(n2w 0) ->YgKi head(fun x=>C x/\G x)a b ->C a ->G a ->Active a ->C b/\G b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->cut<clock b ->YZ0 head a b ->~Ye5 a op ->Extra a ->C a ->G a ->Active a ->G b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yar=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->cut<clock b ->YZ0 head a b ->YqV(w2n op)=false ->storage_pending a op -> (w2n op=71 ->YgMF head a msg/\~selfbalance_ready a bs tx) -> (160<=w2n op<=164 ->~YgCU a/\~YgGT a bs pl rows n bo arr tx log buf address msg fence tab lo) ->YgKi head(fun x=>C x/\G x)a b ->C a ->G a ->Active a ->G b ->w2n op<>93 -> (w2n op=84 ->YgMF head a msg/\~Yfxx a bs tx pl) -> (w2n op=85 ->YgMF head a msg/\~YgJ3 a bs pl) ->C b)) -> (forall z,Qbr.driver_prefix head z ->Yan Yaq z=true ->cut<clock z ->G z/\Extra z/\YOG start(Yl z)bs pl rows n bo arr tx log builder msg fence tab) /\ (cut=lower -> ((forall x,reached driver head Yz x ->Extra x) /\ (forall z,Qbr.driver_prefix head z ->Yan Yaq z=true ->G z/\Yj7 z bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab lo)) /\ (forall x y,reached driver head Yz x ->evaluate(Yz,x)=(None,y) ->Ycp y/\Yj7 y bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab lo)).
Proof.
intros D start builder U P Beacon Call Frame Time Run At Launch RunLaunch Head Drive Child Quiet Own Local PL BL LT LB BF Live To End Fit lo G LeCut Prior Credit Sponge Nib Digits O BA Low Older Above Packet KeyGap Initial Steps.
destruct(YhVN input ctxt s0 k lower b first fin rv after launch launched_child head last ret child bs pl rows n bo arr tx log buf msg fence tab packet stop address D U P Beacon Call Frame Time Run At Launch RunLaunch Head Drive Child Quiet Own Local PL BL LT LB BF Live)as(kb&Kpl&Stable&Seed).
destruct(Steps kb Kpl Stable Seed)as(Recover&Finish&Advance&Other).
assert(Code0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by exact(conj Code0(Qah.YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Beacon Call)as Sys.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Launch Head))as Path.
assert(Cut:lower<=clock b)by(pose proof(Yay _ _ _ _ Call);pose proof(evaluate_clock _ _ _ _ Run);lia).
pose proof(proj2(Yezj input ctxt s0 k b lower pl D U P Beacon Cut Local))as Early.
assert(Bound:lower<=clock(snd(evaluate(body,first))))by(rewrite Run;exact Time).
assert(Msg:w2n pl<=w2n msg).
{ pose proof Live as(prior& (rn&L&_&_&_&_&Tables&_) &_).
destruct Tables as(hp&old&fresh&warm&_&_&_&BT&TF&FM&_);lia. }
assert(Operands:forall x,~YgMF head x msg ->Yfxx x bs tx pl/\YgJ3 x bs pl).
{ intros x Same;destruct(YgMG head x msg Same)as(Link&Eq).
split;intros ev Active;exists msg,dst;split;[exact Msg| |exact Msg|];split;[exact Fit| |exact Fit|];split;[exact(Link ev Active)| |exact(Link ev Active)|];split;[rewrite Eq;exact To|now left|rewrite Eq;exact To|exact End]. }
assert(Active:forall x y,cut<clock y ->YZ0 head x y ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence tab lo kb ->Ycp x/\Yj7 x bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab lo).
{ intros x y BoundY(pre&next&Pr&On&_&_&Eq&_&_&Lt) (ws&item&items&_&_&_&_&_&_&prior& (rn&State) &Floor).
split.
- destruct(YpD bs pl rows n bo arr tx log builder msg fence tab(dec_clock pre)x Eq(proj2(proj2(Prior pre Pr On ltac:(lia)))))as(_& (ev&rec&ca&cb&Fr&Small&Gap&St&_) &_).
exists ev,rec;exact(conj Fr(conj Small(conj Gap St))).
- exists prior;split;[exists rn,items;exact State|exact Floor]. }
assert(Prefix:forall x,Qbr.driver_prefix head x ->cut<clock x ->Yan Yaq x=true -> (storage_layout start x bs pl rows n bo arr tx log buf address msg fence tab lo kb/\G x) /\ layout_trace head(fun z=>storage_layout start z bs pl rows n bo arr tx log buf address msg fence tab lo kb/\G z)x).
{ intros current Pr Cut0 On;refine(YhVP input ctxt s0 k lower cut first head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence tab address lo kb D M(Qaw.Yab guestAst _ s0 D)U P Sys Path Bound LeCut Prior Credit Sponge Nib Digits PL BL LT O BA Low Older Above Packet KeyGap Early Kpl Stable Seed G Initial(Yct head bs pl rows n bo arr tx log buf cell dir msg fence tab floor packet stop)_ _ _ current Pr Cut0 On).
{ intros x y Site Done R T Orig FOrigin NS Go History Cx Gx.
exact(Finish x y Site Done R T Orig FOrigin NS Go History Cx Gx(Active x y T Orig Cx)). }
{ intros x y op Site Fetch Body T Orig Hx Cx Gx.
destruct(classic(Ye5 x op))as[Price|Nonpriced].
{ destruct(Active x y T Orig Cx)as((ev&rec&Fr&Small&Gap&St) &_).
exact(YhVO head x y bs pl rows n bo arr tx log buf cell dir msg fence tab floor packet stop ev rec op(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Path Site)))Fr Small Gap St Price Fetch Body Gx). }
exact(Advance x y op Site Fetch Body T Orig Nonpriced(Recover x y _ Site(N.lt_le_incl _ _ T)Hx Cx Gx)Cx Gx(Active x y T Orig Cx)). }
intros x y op Site Fetch Body T Orig Test Pending Self Missing History Cx Gx Gy.
assert(Changed:w2n op=71 ->YgMF head x msg/\~selfbalance_ready x bs tx).
{ intro Code;split;[|exact(Self Code)].
apply NNPP;intro Same;apply(Self Code).
exact(YgME head x bs msg dst To End Fit tx(YgMG head x msg Same)). }
destruct(N.eq_dec(w2n op)93)as[Code|Not93].
{ right;right;left;exact(conj Code(proj2(proj1(proj2 Gx)))). }
destruct(classic(w2n op=84/\Yfxx x bs tx pl))as[(Code&Target)|Not84].
{ left;exact(conj Code(conj Gx Target)). }
destruct(classic(w2n op=85/\YgJ3 x bs pl))as[(Code&Target)|Not85].
{ right;left;exact(conj Code(conj Gx Target)). }
right;right;right;apply(Other x y op Site Fetch Body T Orig Test Pending Changed Missing History Cx Gx(Active x y T Orig Cx)Gy Not93).
- intro Code;split;[apply NNPP;intro Same;exact(Not84(conj Code(proj1(Operands x Same))))|intro Target;exact(Not84(conj Code Target))].
- intro Code;split;[apply NNPP;intro Same;exact(Not85(conj Code(proj2(Operands x Same))))|intro Target;exact(Not85(conj Code Target))]. }
split.
{ intros z Trace On High.
destruct(Prefix z Trace High On)as((Cz&Gz) &History).
pose proof(Yck head z Trace)as Site.
refine(conj Gz(conj _(layout_head_cache start z bs pl rows n bo arr tx log buf address msg fence tab lo kb(Stable _ _ Site)Cz))).
exact(Recover z(set_clock cut z)_ Site(N.le_refl _) (ex_intro _ z(conj History(conj On(conj eq_refl High))))Cz Gz). }
intros ->.
split.
{ split.
2:{ intros z Trace On.
pose proof(Yh2F head z lower(N.le_trans _ _ _ Bound(YaP _ _ _ _ Path))Trace On)as High.
destruct(Prefix z Trace High On)as(((ws&item&items&_&_&_&_&_&_&prior& (rn&State) &Floor) &Gz) &_).
split;[exact Gz|exists prior;split;[exists rn,items;exact State|exact Floor]]. }
intros x Site;destruct(YgGM start first head x lower M Sys Path Site Bound)as(pre&Pr&On&CutPre&FramePre).
destruct(Prefix pre Pr CutPre On)as((Cp&Gp) &Trace).
refine(Recover x(set_clock lower x)_ Site(N.le_refl _) (ex_intro _ pre(conj Trace(conj On(conj FramePre CutPre))))_ _).
- exact(YjF start pre x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LT FramePre Cp).
- exact(Yct head bs pl rows n bo arr tx log buf cell dir msg fence tab floor packet stop pre x FramePre Gp). }
intros x y Site Eval.
destruct(Yh2E start first head x y last ret Code0 Sys Path Drive Site Eval)as(z&Trace&On&Eq&Clock).
assert(High:lower<clock z).
{ apply(Yh2F head z lower);[|exact Trace|exact On].
exact(N.le_trans _ _ _ Bound(YaP _ _ _ _ Path)). }
destruct(YpD bs pl rows n bo arr tx log builder msg fence tab(dec_clock z)y(eq_sym Eq) (proj2(proj2(Prior z Trace On High))))as(_& (ev&rec&ca&cb&Fr&Small&Gap&St&_) &_).
split;[exists ev,rec;exact(conj Fr(conj Small(conj Gap St)))|].
destruct(YjF start z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LT(eq_sym Eq) (proj1(proj1(Prefix z Trace High On))))as(ws&item&items&_&_&_&_&_&_&prior& (rn&State) &Floor).
exists prior;split;[exists rn,items;exact State|exact Floor].
Qed.
End Qc6a.
Module Qc6b.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qbb8 Qbdd QbW3 QbWB QnS Qbdf QbYm Qfk QbWZ QbSK QbYc QC8 Qat QT Qan QbQy Qnn QaF QaG QyX QaE Qn2 QQ QaI Qbd Qai QJ QY QaQ QN QG Qay QbOZ Qwk QbTl.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhVR input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n(YD bs)+64<=w2n log ->(op=49 \/op=63 \/op=59) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->YfW t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint KeyGap Kind(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live) ((Res&Pack) &Clear&Capacity).
destruct(YYo start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(YgKF input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Work(conj Placed Prefix))as(Pt&Ct).
destruct(Ygbe input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Buf Fetch Call)as(((Xt&_) &_) &_).
pose proof(proj1(proj1 Xt))as(Et&_).
assert(Id:forall e,YE t e ->e=ev).
{ intros e Ae;unfold YE in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
assert(KeepCap:forall x,Yep s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{
intros x Own High.
destruct(YFq s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
exact(YgUx input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Cls Hand Unt Rx Cell Fetch Call). }
pose proof(YgQl s t ev rec Fr Full KeepCap)as Stable.
assert(Transfer:forall b len,YcK t ev b len -> (exists owns,YZ s bs tx msg fence first owns/\owns b len) ->exists owns,YZ t bs tx msg fence first owns/\owns b len).
{ intros b len Alloc Owned.
destruct Owned as(owns&Rt&O).
destruct(Ygbh input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo L0 D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Before After KeyGap Live Fetch Call owns Rt)as(more&T&Add).
exists more;exact(conj T(Add b len O)). }
split;[split|split].
4:{ exact(Yfyc s t ev rec E Id Capacity Fr Full KeepCap). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcK t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
refine(conj _(Transfer _ _ Alloc _));destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
+destruct C as(owns&Rt&O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+exact(proj1(Res ev E q data c S D0 Z Low High)).
+destruct C as(owns&Rt&O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
+rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(YMC s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items&Rows&Apart).
refine(Y5U t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact(YgJq input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Before After KeyGap Rows Fetch Call).
+intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w&q&b&len&c&z&Cache&Alloc&Seg&Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Ct)Cache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj(proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Qc6b.
Module Qc6c.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qlt Q3h Qbaf QbWT QnS QbYm Qfk QbWZ QbSK QbYc QbWP QC8 Qat QUt QT Qan QbQy Qnn QaF Qaa QfI QaG QyX QaE Qn2 QQ QaI Qbd Qwk Qai QJ QY QaQ QN QG Qay QbOZ QbTl.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhVS input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yar=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n(YD bs)+64<=w2n log ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->YfW t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint KeyGap(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live) ((Res&Pack) &Clear&Capacity).
destruct(YYo start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(YgKY input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Work(conj Placed Prefix))as(Pt&Ct).
destruct(YgDW input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call)as(((Xt&_) &_) &_).
pose proof(proj1(proj1 Xt))as(Et&_).
assert(Id:forall e,YE t e ->e=ev).
{ intros e Ae;unfold YE in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,Yep s ev x ->scratchStart<=w2n x ->Yfk s t bs tx msg fence first/\memory t x=memory s x).
{ intros x Own High.
destruct(YFq s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(Yzx s ev rec hp x(Yfg s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(YgUC input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Before KeyGap After(conj Cls(conj Unt(conj Rx Skip)))Hand Cell). }
pose proof(YgQl s t ev rec Fr Full(fun x A H=>proj2(Keep x A H)))as Stable.
assert(Transfer:Yfk s t bs tx msg fence first).
{ destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj1(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- rewrite Off by lia;lia. }
split;[split|split].
4:{ exact(Yfyc s t ev rec E Id Capacity Fr Full(fun x A H=>proj2(Keep x A H))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcK t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,YZ s bs tx msg fence first owns/\owns data(8*cap)).
{ destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
- destruct C as(owns&Rt&O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns&Rt&Own).
destruct(Transfer owns Rt)as(more&T&Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
+destruct C as(other&Ro&O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(YMC s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items&Rows&Apart).
refine(Y5U t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact(YgKf input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Before KeyGap After Rows).
+intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w&q&b&len&c&z&Cache&Alloc&Seg&Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Ct)Cache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj(proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Qc6c.
Module Qc6d.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC QbFW Qlt QbYq QC9 QZ QT QkL Qan Qah Qql Qgy QaU QsP QdI QdN QyO QQ Qa9 QbF Qe8 Qac Qai QJ QaW QY QN QkG QbFY QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhVT input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->YeN ev rec addr ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yj h ev 112=Word cm ->Yj h cm 32=Word target -> (w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached body h(Yh guestFn_get_account)en ->Yec en bs tx target) ->let P:=fun s=>Ylk h s bs tx msg fence first ev rec addr/\rj_inv h ev rec tail l bs tx msg fence first s/\ YeT s bs pl rows n bo arr tx log builder msg fence first/\ Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Clear N Lim C Target TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
refine(YfYn body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Rows&J&Ix&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(watch_frame h x y _ _ _ _ _ _ _ _ F Rows)|].
exact(conj(YjV x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkF x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (proj2(Yhw x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Rows&J&Ix&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(watch_stack stmt h x y ev rec fuel o _ _ _ _ _ addr Check Mx Fr Gap Clear Call Flow Rows)|].
exact(conj(Yt5 x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(YrG stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (proj2(Ytd stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Rows&J&Ix&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yfo en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(Mode:Yec en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(YddD en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(Ygl en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
pose proof(YPn input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)as Jz.
destruct(Y84 input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key)as(Reg&High).
split.
{ destruct Rows as(R&Cell).
exact(conj(YqH h en z _ _ _ _ _ R Reg) (YPp en z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Cell(proj1(proj1 Jz))High)). }
split;[exact Jz|].
exact(YfYj input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
End Qc6d.
Module Qc6e.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlt Q9p QC9 Qc6d QZ QT QU QkL QfX Qd3 Qan QaF Qah Qql Qgy QaU QfJ QsP QdI QdN QQ Qa9 QbF Qbd Qe8 QxQ Qac Qai QaA QJ Qab Qaj QrL QgM QY QN QJV QG Qap Qf0 Qae Qad.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhVU input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yj s ev 112=Word cm ->Yj s cm 32=Word target -> (forall h,reached main sys body h ->Yl h=Yl s ->w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached body h(Yh guestFn_get_account)en ->Yec en bs tx target) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->YeT s bs pl rows n bo arr tx log builder msg fence first ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->YeN ev rec addr ->Ye3 ev rec addr ->cellP s ev rec addr(memory s addr) ->Yfk s t bs tx msg fence first/\memory t addr=memory s addr.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call Clear Hand Cell.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
set(op:=71).
assert(Byte:List.In op YB2)by(now left).
set(en:=YaY s(n2w op)).
pose proof(Yix _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(YuK op))h ->Yl h=Yl s ->evaluate(Yh(YuK op),h)=(r,y) ->Yah r ->Ylk s y bs tx msg fence first ev rec addr).
{
intros h y r Site Eq Run Good.
pose proof(YkF s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yhw s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
change(reached main sys(Yh guestFn_op_selfbalance)h)in Site.
change(evaluate(Yh guestFn_op_selfbalance,h)=(r,y))in Run.
destruct(YjV s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yj h ev 112=Word cm)by(unfold Yj;rewrite Mem;exact C).
assert(Th:Yj h cm 32=Word target)by(unfold Yj;rewrite Mem;exact Target).
assert(Bh:Ylk h h bs tx msg fence first ev rec addr).
{ split;[intros owns Q;exists owns;auto|rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)]. }
destruct(YhVT input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr D Sys Site U V Time Floor Order Clear N Lim Ch Th(TK h Site Eq) (conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih(proj2 LF))))Run Good)as((Reg&Cy) &Jy&_).
split;[|now rewrite Mem in Cy].
refine(YqH s h y _ _ _ _ _(Yvk s s h _ _ _ _ _ Eq _)Reg).
intros owns Q;exists owns;auto. }
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Ylk s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAG main sys en z op _ _ ret(YGT op Byte)(YGS op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAF main sys en z op _ _ exn(YGT op Byte)(YGS op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(YaD YF Yz s)as(kk&W).
destruct(YgS s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&Work& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Action z _ Run Logic.I)as(Reg&_&_&Keep).
split;[exact(Yvk s z(set_locals(locals s)z)_ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg&Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
split.
+refine(Yvk s u t _ _ _ _ _ End _).
refine(YqH s z u _ _ _ _ _ Reg _).
destruct(Yup entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp&_&_&_&Hp&Al&Max&_).
refine(YtW z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qc6e.
Module Qc6f.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qlt QnS QbYm Qfk QbWZ QgG QbSK QbYc Qc6e Qbrh QbVq QbVv QC8 Qat QUt QT Qan QbQy Qnn QaF Qaa QfI QaG QyX QaE Qn2 QQ QaI Qbd Qwk Qai QJ QY QaQ QN QG QbOZ QbTl.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhVV input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->selfbalance_ready s bs tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->YfW t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Ready(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live) ((Res&Pack) &Clear&Capacity).
destruct(YYo start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(Ready ev E)as(cm&target&Lim&Msg&Tgt&TK).
destruct(YgJa input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak ws item kb D Root Site U P Time Floor Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Work Placed Prefix)as(Pt&Ct).
destruct(Yh50 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak D Root Site U P Time Floor Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Buf Fetch Call)as(((Xt&_) &_) &_).
pose proof(proj1(proj1 Xt))as(Et&_).
assert(Id:forall e,YE t e ->e=ev).
{ intros e Ae;unfold YE in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,Yep s ev x ->scratchStart<=w2n x ->Yfk s t bs tx msg fence first/\memory t x=memory s x).
{ intros x Own High.
destruct(YFq s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(Yzx s ev rec hp x(Yfg s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(YhVU input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak x D Root Site U P Time Floor Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call(conj Cls(conj Unt(conj Rx Skip)))Hand Cell). }
pose proof(YgQl s t ev rec Fr Full(fun x A H=>proj2(Keep x A H)))as Stable.
assert(Transfer:Yfk s t bs tx msg fence first).
{ destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj1(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- rewrite Off by lia;lia. }
split;[split|split].
4:{ exact(Yfyc s t ev rec E Id Capacity Fr Full(fun x A H=>proj2(Keep x A H))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcK t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,YZ s bs tx msg fence first owns/\owns data(8*cap)).
{ destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
- destruct C as(owns&Rt&O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns&Rt&Own).
destruct(Transfer owns Rt)as(more&T&Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
+destruct C as(other&Ro&O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(YMC s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items&Rows&Apart).
refine(Y5U t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact(YgJh input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo items D Root Site U P Time Floor Order Before After N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Rows Fetch Call).
+intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w&q&b&len&c&z&Cache&Alloc&Seg&Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Ct)Cache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj(proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Qc6f.
Module Qc6g.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qlt QcC QnS QbYm Qfk QbWZ QbSK QbYc QC8 QbmC QbY1 Qat QUt QZ QT QZy Qan QbQy Qnn QaF Qaa QfI QaG QaE Qn2 QQ QaI QbF Qbd Qwk Qai QJ QY QaQ QN QG QaT QdS QbOZ QbTl.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhVW input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->Yb6 s tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->YfW t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Fields Key Kpl PL Layout((Res&Pack) &Clear&Capacity).
destruct(YYo start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YE in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
destruct(YaM _ _ _ N)as((_&Gap&_) &_).
assert(FloorT:forall tab,Yj s tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
destruct(YMC s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items&Rows&Apart).
destruct(YgOj input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower first(n2w 0)address lo items D M Base Root Site Cut U P After Fr Gap Lo(proj1(proj1 X))FloorT Rows Fetch Call)as(RowsT&_&_&_&Et&_).
assert(Id:forall e,YE t e ->e=ev).
{ intros e Ae;unfold YE in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,Yep s ev x ->scratchStart<=w2n x -> (exists w q,Yaz s w q/\Yaz t w q) /\Yfk s t bs tx msg fence first/\memory t x=memory s x).
{ intros x Own High.
destruct(YFq s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(Yzx s ev rec hp x(Yfg s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(Yguq input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb x D M Base Root Site Cut U P After Fr Gap Lo(proj1(proj1 X))Fields Key Kpl PL Layout Fetch Call(conj Cls(conj Unt(conj Rx Skip)))Hand Cell). }
pose proof(YgQl s t ev rec Fr Full(fun x A H=>proj2(proj2(Keep x A H))))as Stable.
assert(Shared:(exists w q,Yaz s w q/\Yaz t w q) /\Yfk s t bs tx msg fence first).
{ destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(O:Yep s ev(ev+n2w 88)%w).
2:{ destruct(Keep _ O ltac:(rewrite Off by lia;lia))as(W&Reg&_);auto. }
- left;exists tab;split;[exact Name|now left].
}
destruct Shared as((ws&item&Prefix&Ct) &Transfer).
split;[split|split].
4:{ exact(Yfyc s t ev rec E Id Capacity Fr Full(fun x A H=>proj2(proj2(Keep x A H)))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcK t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,YZ s bs tx msg fence first owns/\owns data(8*cap)).
{ destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
- destruct C as(owns&Rt&O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)). }
destruct Owned as(owns&Rt&Own).
destruct(Transfer owns Rt)as(more&T&Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
+destruct C as(other&Ro&O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+exact(proj1(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
refine(Y5U t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact RowsT.
+intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w&q&b&len&c&z&Cache&Alloc&Seg&Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q Ct Cache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj Prefix(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Qc6g.
Module Qc6h.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QhU QcC Qb4n QnS QbSt QbTn QbSs QbSv QC8 Qat QT Qag Qcq QaF QaE Qey QQ QaI Qbd Qac Qai QJ QY QN QG Qae.
Import QbdP QbdO QbWY QbWZ Qfk QbOa QbSK QbQy Qb3 QaG QnA QZ QbTl.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhVX start sys head s t lower op bs pl rows n bo arr tx log buf address msg fence first lo kb:let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros main builder M Base U P Root Path At Time AtHead Range Fetch Call After Head Layout.
assert(Ready:YgGT s bs pl rows n bo arr tx log buf address msg fence first lo).
{ destruct(classic(YgGT s bs pl rows n bo arr tx log buf address msg fence first lo))as[Yes|No];[exact Yes|].
exfalso;apply(YgKy s bs pl rows n bo arr tx log buf address msg fence first lo(proj1 Head)(proj1(proj2 Head))).
refine(YgKu start s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout _ No).
intro Scr;apply No;exact(YgGU s bs pl rows n bo arr tx log buf address msg fence first lo Scr). }
destruct Head as((Res&Pack) &Clear&Capacity).
destruct Layout as(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live).
pose proof Prefix as(Cache&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
destruct(YYo start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YMC s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(R&ReadyR&Safe).
destruct(YgGV s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo L0 ws item kb hp old fresh warm X After Prefix Lay Gap0 Live Ready)as(L&Gap&Rows&Storage).
destruct(Yvr s ev Buf Arena(Copy ev E))as(H32&H64&Gas&Align&_).
pose proof(Y7R start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Ms N X Buf Arena(Ybs _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof Foot as(St&Bs&Ts&Keep&High&top&Pt&Al&Span).
pose proof(YTN s t _ Ms Fetch(YgCP op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
pose proof Lay as(H&_&Max&BT&TF&FM&MF&FH&_).
assert(LK:forall a,YiD bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a Hit;apply Keep;left;left.
destruct Hit as[B|[T|[Msg|(row0&b&len&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists row0,b,len;split;[apply in_or_app;now right|auto]. }
pose proof X as(_&_&_&Slot).
pose proof(YgbA start s t root stack ev rec tail l op _ _ bs tx msg fence first hp C H Max(Res ev E)M Site Range Fetch Ms N X Buf Arena(Ybs _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Origin.
pose proof(YrP s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Al Span Bs Ts Dom Byte LK)as Post.
pose proof(Y1t s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Al Span Bs Ts Dom Byte LK)as Saved.
assert(Unique:forall e,YE t e ->e=ev).
{ intros e A;assert(B:YE t ev)by exact(proj1(proj1(proj1(proj1 Origin))));unfold YE in A,B;rewrite B in A;now injection A. }
assert(Big:Yj s l 16<>panSem.Word(n2w 1)).
{ destruct Storage as(d&n0&c&_&_& (Data&_) &_).
exact(Capacity ev E l d Slot Data). }
split.
- split.
+intros e A;rewrite(Unique e A).
exact(YgbC s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm ev rec l Lay Post Saved Slot(Res ev E)Origin Big).
+intros e A;rewrite(Unique e A).
destruct(Yfyy s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L R Rows ReadyR)as(Q&Common&Sub).
apply(Y5U t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Q).
*apply(YgCg s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm Q Common Lay After Dom Byte J).
refine(conj St(conj Bs(conj Ts(conj _(proj2(proj2(proj2(proj2 Foot)))))))).
intros a Hit;apply Keep;left.
destruct Hit as[[B|[T|[Msg|(r&b&len&I&Seg&Cell)]]]|D];[left;now left|left;right;now left|left;right;right;now left| |now right].
left;right;right;right;exists r,b,len;split;[|auto].
apply in_or_app;apply in_app_or in I as[I|I];[left;exact(proj1(Sub r I))|now right].
*intros r I;refine(YgbE s t ev rec l hp r Slot Origin _(Safe r(proj2(Sub r I)))).
destruct Common as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
intros c k;exact(YRL s hp r c k(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))).
- split.
2:{ intros e A v d S D Tiny;rewrite(Unique e A)in S.
destruct Origin as((_&_&_&Name) &_&stop&_&O).
rewrite Name in S;injection S as<-.
destruct(O d 1 D Tiny ltac:(change(dimword 64)with 18446744073709551616;lia))as[(_&Old)|(_&_&Size&_)];[contradiction|lia]. }
intros e A;rewrite(Unique e A).
assert(Ct:Yaz t ws item).
{ pose proof Cache as(h&H0&_&_&Low&C0).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
exists top;split;[exact Pt|split;[exact Al|split;[exact(proj2 Span)|split;[exact Low|]]]].
refine(YiR s t hp top ws item C0(proj1 Span)_ Dom Byte _).
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Call).
- intros base len a W Fit;apply Keep;right;right;exists base,len;auto. }
intros(w&q&b&len&c&k&Cq&Alloc&Seg&Low&Above&Bad).
destruct(live_cache_unique t ws item w q Ct Cq)as(-> & ->).
destruct(YgbD s t ev rec l hp Slot Origin b len Alloc)as[Prev|Fresh].
+apply(Clear ev E);exists ws,item,b,len,c,k;auto 8.
+destruct Cache as(h&H0&_&_&Ws&C0).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
destruct(YlB s hp ws item Ws C0 c k(or_intror Seg))as(_&_&End).
apply Bad;right;lia.
Qed.
End Qc6h.
Module Qc6i.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjC BBCopy Qlt Qbk9 QnS QbOZ QbYm QbWZ QbSK QbYc Qzw QA6 QbOa Qpu QbaT QbhJ QbaU QbTv QbNy QC8 Qat QT QZy Qan Qy9 QbQy Qnn QaF QaG QaE Qgy Qn2 QyO QQ QaI Qwk Qai QJ QY QaQ QN QG Qay Qd2.
Import QbTl.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhVY input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YD bs)+64<=w2n log ->YNs start pl ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n kb+32<=w2n pl ->Yfxx s bs tx pl ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Kpl Target((Res&Pack) &Clear&Capacity)Layout.
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
destruct(YYo start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Sys Path At Time AtHead)as(Arena&Ready&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(Yvr s ev Buf Arena(Ready ev E))as(H32&_&_&Al&_).
destruct(Target ev E)as(cm&target&PC&Fit&Ptr&Cell&Where).
assert(K:Yec s bs tx target).
{ destruct Where as[LowT|Known];[exact(YddD s bs pl rows n bo arr tx log _ msg fence first target(proj1 Ix)LowT)|exact Known]. }
pose proof(proj2(Ygl s bs tx target(proj2(proj2(proj1 Ix)))K))as Account.
destruct(YMC s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0&Live0&Safe).
destruct(Yfyy s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:Yhe bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(YglL input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target D M Base Sys(reached_trans _ _ _ _ _ _ Path At)Time U P Sponge Nib(or_introl Early)PL KeyGap After O BA Low Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key ltac:(right;split;[exact Fit|right;lia])Ptr Cell Account Work Prefix Sep Loc Rows Before Fetch Call)as KeptRegions.
assert(Transfer:Yfk s t bs tx msg fence first).
{ intros X0 R0;exists X0;split;[exact(KeptRegions X0 R0)|auto]. }
destruct(YgGf input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target D M Base Sys(reached_trans _ _ _ _ _ _ Path At) (ex_intro _ driver Path)Time U P Sponge Nib Early PL KeyGap After O BA Low Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key Fit ltac:(right;lia)Ptr Cell Account Work PW Placed Loc Prefix Sep Rows Before Fetch Call)as(RowsT&Pt&next&Ct&GapT&LocT&Carry).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
destruct(YgDj input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower D M Base Sys Site Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Time U P CacheHead Fetch Call)as((((Et&_) &_) &_) &_).
assert(Id:forall e,YE t e ->e=ev).
{ intros e Ae;unfold YE in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,Yep s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros x Own High.
destruct(YFq s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Watch).
exact(YgTw input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x D M Base Sys Site Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Time U P CacheHead Fetch Call Cls Rx Hand Watch). }
pose proof(YgQl s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(Yfyc s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcK t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,YZ s bs tx msg fence first owns/\owns data(8*cap)).
{ destruct Old as[Del|(q&c&S&D0&Z&SmallC&High&Eq)].
- destruct C as(owns&Rt&DelOwned);exists owns;exact(conj Rt(proj1(DelOwned ev rec(or_introl eq_refl)_ _ Del))).
- rewrite Eq;exact(proj2(Res ev E q data c S D0 Z SmallC High)). }
destruct Owned as(owns&Rt&Own).
destruct(Transfer owns Rt)as(more&T&Add).
split;[|exists more;exact(conj T(Add _ _ Own))].
destruct Old as[Del|(q&c&S&D0&Z&SmallC&High&Eq)].
+destruct C as(other&Ro&DelOwned);exact(proj2(DelOwned ev rec(or_introl eq_refl)_ _ Del)).
+exact(proj1(Res ev E q data c S D0 Z SmallC High)).
- intros e Ae;rewrite(Id e Ae).
refine(Y5U t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact RowsT.
+intros r I region len c z Alloc Seg;exact(Safe r(proj2(Both r I))region len c z(Stable region len Alloc)Seg).
- intros e Ae;rewrite(Id e Ae).
exact(Ygqk s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C(Res ev E) (proj1 Prefix)Loc(Clear ev E) (Carry hp Hp) (proj1 Ct)Stable).
Qed.
End Qc6i.
Module Qc6j.
Import QcR QdV Qb9h.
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
Import QFe Qjn Qhb QbUX Qyx Qzw Qb3 Qt4 QbOJ QbUY QbUZ QbUj QbUf QbUg QFt QbNy QbhE Qih Qat QZ QT QU Qan Qvk Qao QaE QdI QQ Qa9 Qt5 Qb9l Qac Qai Qaq QJ Qb0 Qeq Qab QY QN SiteTracker QG Qay Qbx Qd2 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YhVZ input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Ya5 start ws ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Yfm h bs target ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n pl+64<=w2n ws ->Ych h ws bs ->Yk9 pl bs msg cache -> (w2n target+20<=w2n bs \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64)) ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yb1 x bs tx ->Ycc x t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib PW Placed Loc Position Gh Rh At Here En Run Time Ix.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YMU h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(YBL pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(YgHz input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target YpG read_args op ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)as((Gz&Rz) &_).
destruct(YgHv head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b YpG read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YgHw h u ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell Visit)as Tu.
destruct(YNL u target read_args op ol ort(Yda _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(Yhn h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgGL input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(YiP u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcW u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&_).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(YgHd z bs pl rows n bo arr tx log builder msg fence first target RMz(proj2(YdY x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgHl x target args p ls rt(Yda _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
apply(Yfa x c t bs tx msg fence first(Ya3 x c bs tx msg fence first eq_refl)).
exact(YglG input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(YiP z c bs target Close Kz) (YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcW z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time).
Qed.
End Qc6j.
Module Qc6k.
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
Import QFe Qjn Qbht Qzw Qb3 Qt4 QbUf QbUg QFt QbNy Qih Qat QZ QT Qan Qvk Qao QaE QdI QQ Qa9 Qt5 Qb9l Qac Qai Qaq QJ Qb0 QY QN SiteTracker QG Qay Qbx Qd2 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhVa input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Ya5 start ws ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Yfm h bs target ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Ycc x t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YgHv head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YgHw h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(YNL x target args p ls rt(Yda _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
apply(Yfa x c t bs tx msg fence first(Ya3 x c bs tx msg fence first eq_refl)).
exact(Ygmy input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YiP x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcW x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
Qed.
End Qc6k.
Module Qc6l.
Import Qau Qb9g QcR QdV.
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
Import QbUx QbhA QFe Qjn QbNQ QbOK Qhb QPE Qyx Qzw Qb3 Qt4 QbVE Qbhr QbNo QbOJ QbUY Qc6j QbUZ QbUb QbUw QbUc QbUj Qc6k QbUs QbUf QbVI QbVK QFt QbNy QbNv QbhG QbVN Qih QaX4 Qat QZ QT Qxm Qcl Qww Qan Qvk Qao Qhq QaE QaU QAJ QdI QQ Qa9 Qt5 Qac Qai QJ Qb0 Qeq Qab QY QnA QaQ QN Qau SiteTracker QG Qay Qbx Qd2 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YhVb input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior address lo items ev kb a b ws cache cm target r X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbK s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Ya5 start ws ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Yfm h bs target ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yau(YKd pl)cache ->w2n target+20<=w2n bs ->w2n log+YP<=w2n bo ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n pl+64<=w2n ws ->Ych h ws bs ->Yk9 pl bs msg cache ->G h ->R h items ->Yb1 h bs tx ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->YZ h bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) ->G t/\YZ t bs tx msg fence first X/\exists L,R t L/\(forall q,List.In q L ->Yau X q).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib InputGap Target LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time RH Away0.
assert(Position:w2n target+20<=w2n bs \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64))by now left.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Forest:exists beg last,88<=beg/\Ysd h ws bs beg last).
{ pose proof(proj1 Links)as(hp&_&_&_&Hp&_&Limit&BT&TF&FM&MF&FH&Bs&_).
pose proof(proj1 Cache)as(_&_&_&_&_&W&_).
destruct Ph as(beg&last&Min&tab&bound&kinds&live&child&_&_&_&Graph).
exists beg,last;split;[exact Min|].
refine(Yfxp h h ws bs beg last bound kinds live child Graph Bs _ W(fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
set(RO:=fun u:state 64 HostMemory.HostMemory=>YZ u bs tx msg fence first X).
set(Inv:=fun u=>G u/\RO u/\exists L,R u L/\(forall q,List.In q L ->Yau X q)).
refine(YgIF h t ev Inv r lower M Ev Fr _ _(conj Gh(conj RH(ex_intro _ items(conj Rh Away0))))Run Good Time).
- intros x y Mx Op(Gx&RX&L&Rx&Ax).
split;[exact(YO6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[|exists L;exact(conj(Yzk x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After Op Rx)Ax)].
destruct Op as(Gl&Dm&B&W).
refine(Yjg x y bs tx msg fence first X RX Dm B _ W);intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here(Gx&RX&L&Rx&Ax)En Body Bound.
assert(Keep:(G z/\ R z items) /\(Yb1 x bs tx ->Yb1 z bs tx) ->Ycc x z bs tx msg fence first ->Inv z)by(intros((A&B) &_)Cz;exact(conj A(conj(Cz X RX)(ex_intro _ items(conj B Away0))))).
cbn[YXl List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCB At))Ev)as Ex.
destruct(YH0 h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(Yfw8 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z prior(n2w 0)address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz&Rz&_&CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(Yux ev ptr Fr Bad);lia.
- split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(YJB x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia)Order Gl Dom Byte _ X RX).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(Yux ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(proj2(YgHu head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCB At))Ev)as Ex.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YwR)as ->.
set(e:=set_locals ls(dec_clock x))in*.
destruct(YfwN head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl c d prior(n2w 0)address lo L v Mx Fr Ex(All site x At) (YiU x e fl ev c d eq_refl Car)ML Order PL Gap After O BA Low(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx) (YcW x e bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After eq_refl Rx)Body)as(Wz&Gz&Rz&_&Cz).
split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
exact(YglI head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl c d prior(n2w 0)address lo L v ltac:(lia)Mx Fr Ex(All site x At) (YiU x e fl ev c d eq_refl Car)ML Order PL Gap After O BA Low(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx) (YcW x e bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After eq_refl Rx)Body X(Ya3 x e bs tx msg fence first eq_refl X RX)).
+apply Keep.
*exact(YgHz input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Body Bound).
*exact(YhVa input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound).
+assert(Ix:Yb1 x bs tx).
{ destruct(YMU h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgIG head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache YpG u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_&_&Iu).
apply(YdY end0 x bs tx Close).
exact(proj2(YgHz input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache cm target YpG read_args op ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)Iu). }
apply Keep.
2:{ exact(YhVZ input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib PW Ph Loc Position Gh Rh At Here En Body Bound Ix). }
destruct(YgI9 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position ltac:(lia)Forest Gh Rh At Here En Body Bound)as(Post&CurIx&_);exact(conj Post CurIx).
+pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YgIm h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Top Away Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
destruct(YgIs input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib InputGap Position PW Ph Loc Gh Rh Ih Run Time At Here)as(_&R0&Ix&P0&q&C0&S0&Loc0).
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Site.
pose proof(YcW x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(YgIc input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx) (YC7 y bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Ry)PL Before After LB BA LF Sponge Nib OriginHead(YdY x y bs tx eq_refl Ix)Target Addr KeyArg Work(YoJ x y ws bs eq_refl P0) (YcT x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)S0 Kpl Older Above Packet Body Bound)as(Gz&_).
destruct(Ygmv input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v X D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx) (YC7 y bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Ry)PL Before After LB BA LF Sponge Nib OriginHead(YdY x y bs tx eq_refl Ix)Target Addr KeyArg(Ya3 x y bs tx msg fence first eq_refl X RX)Away0 Kpl Older Above Packet Body Bound)as(RZ&next&Wz&SepZ).
split;[exact Gz|split;[exact RZ|exists next;split;[|exact SepZ]]].
refine(YC7 z bs pl rows n bo arr tx prior log kb(n2w 0)address builder msg fence first lo next _ Wz).
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End Qc6l.
Module Qc6m.
Import Qb9h Qm0.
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
Import QFe Qjn QbOK Qhb QbTw Qy7 QbNP Qyx QbU0 Qzw QA6 Qb3 Qt4 QbNG QbUO QbOJ QbUP Qc6l QbUW QbUs QbUf QbVI QbUI QbVR QbUg QbO2 QbVK QFt QbNy QbVS QbU1 Qih QaX4 Qat QZ QT Qag QZy Qfb QSb Qayy Qayx Qan Qvk QaF Qao QyX QaE QaxP QdI QQ QxQ Qb9l Qac Qai Qcp Qaf Qc0 QJ QaW Qb0 Qeq Qab Qaj QY QaxO QaQ QN Qau SiteTracker Qds QG Qay Qbx Qae Qd2 Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YhVc input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target X items ws cache:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->(exists p,reached main sys p head) ->YNs start pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yb1 s bs tx ->YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n pl<=w2n cm ->w2n cm+40<=scratchStart ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->w2n target+20<=w2n bs ->Ya5 start ws ->w2n pl+64<=w2n ws ->Ych s ws bs ->Yk9 pl bs msg cache ->YbQ s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache ->YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->YZ s bs tx msg fence first X ->(forall q,List.In q items ->Yau X q) ->Ya6 t ev rec/\YZ t bs tx msg fence first X/\ exists L,YbK t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\ (forall q,List.In q L ->Yau X q).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run RX Away0.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YId input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc0.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGg;constructor]. }
destruct(YHQ start sys Qc0.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeo=Some(ValWord kb0)).
{ rewrite(proj2(Yaj _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
destruct HeadPath as(phead&AtHead).
pose proof(Yj3 input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)Yeo=Some(ValWord kb)).
{ rewrite(proj2(Yaj _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YBL pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
pose proof(Early kb Init)as Kpl.
assert(Away:w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32)by(right;lia).
assert(Below:w2n pl<=w2n ws)by lia.
assert(Forest0:exists beg last,88<=beg/\Ysd s ws bs beg last).
{ pose proof(proj1 Prefix)as(_&_&_&_&_&W&_).
destruct Placed as(beg&last&Min&tab&bound&kinds&live&child&_&_&_&Graph).
exists beg,last;split;[exact Min|].
refine(Yfxp s s ws bs beg last bound kinds live child Graph Bs _ W(fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
destruct Forest0 as(beg&last&Lbeg&Forest).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>YZ t bs tx msg fence first X/\(forall q,List.In q items ->Yau X q)).
set(Q:=fun items(x:state 64 HostMemory.HostMemory)=>memaddrs t=memaddrs x ->be t=be x -> (forall name,List.In name YmO ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items).
assert(KeepQ:forall items x y,YU6 x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,YbK t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\Q L t) /\Ya6 t ev rec).
2:{ destruct Result as((L&Rt&Qt) &St).
destruct(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))as(RtX&AtL).
exact(conj St(conj RtX(ex_intro _ L(conj Rt AtL)))). }
refine(YgHP Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnF s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ysb s h ev rec Data Live)as Stack.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcW s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeo=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(Fh:Ysd h ws bs beg last).
{ change(Ysd(Yl h)ws bs beg last);rewrite Eq;exact Forest. }
pose proof(proj2(YgGg h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdY s h bs tx Eq Reads)Position))as BK.
destruct(YhVb input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first address lo items ev kb a b ws cache cm target r X D M Sys Body U P Sponge Nib OriginHead Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Room Away Ptr Cell BK Ch Sep OriginHead InputGap Position O LowFloor Older Above Packet PW(YoJ s h ws bs Eq Placed)Loc Gh Rh(YdY s h bs tx Eq Reads)Eval Good End(Ya3 s h bs tx msg fence first Eq X RX)Away0)as(Gy&RY&L0&Ry&Ay).
split.
{ exists L0;split;[exact Ry|].
intros Dm Byte Keys Words;split;[|exact Ay].
pose proof RY as(top&_&_&_&H&A&Lim&_).
refine(YtW y t bs tx msg fence first X top top RY _).
constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim). }
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YD bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
refine(YgIz h y ev rec r lower kb bs Mh Fr Kh Fit RoomSk(fun q u L=>Sk q u(Yaa _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px En Call Bound.
- destruct(proj2(YgHu head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)as(_&_&c&d&Tables).
exact(Yfwc x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))Fr Px Tables(Sk _ _(Yaa _ _ _ _ At))Order En Call).
- destruct(YgHv head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YgHw h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Room Away Ptr Cell At)as T.
destruct(YNL x target args p ls rt(Yda _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
pose proof(proj2(YgGg h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdY s h bs tx Eq Reads)Position))as BlockKey.
set(c:=set_locals ls(dec_clock x))in*.
exact(YgGo input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Fr(Yra x c ev rec eq_refl Px) (YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (YiP x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
- pose proof(proj2(YgGg h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdY s h bs tx Eq Reads)Position))as BlockKey.
destruct(YgI9 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead KeyHead InputGap(or_introl Position)Below(ex_intro _ beg(ex_intro _ last(conj Lbeg Fh)))Gh Rh At Here En Call Bound)as(_&_&Stay).
exact(Stay rec Base Bs0 Px).
- pose proof(proj2(YgGg h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdY s h bs tx Eq Reads)Position))as BlockKey.
destruct(YgJ0 input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead InputGap(or_introl Position)Below(ex_intro _ beg(ex_intro _ last(conj Lbeg Fh)))Gh Rh(YdY s h bs tx Eq Reads)Eval End At Here)as(Gx&Rx&Ix).
destruct(YgIm h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Room Away Ptr Cell At Here En)as(-> &Addr&KeyArg).
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcW x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
destruct(YgGg c bs pl rows n bo arr tx log builder msg fence first target(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc) (proj2(proj1(proj2 Gc))) (YdY x c bs tx eq_refl Ix)Position)as(Phase&Block).
destruct(YgHc input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v D M Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Gc(YC7 c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr KeyArg Call Bound)as(mid&lastWrite&WidthQuery&KeepQuery&Mm&Gm&Rm&Target&KeyM&Outer&Tail&Exit).
destruct(YgHH head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v Mm Gm Rm Before After Target KeyM Outer Tail)as(en&fin&hp0&outer&registry&count&WidthLookup&Frame&Me&Ge&Re&A&K&T&Selected&Update&Finish).
apply(Yra fin z ev rec(eq_trans Exit Finish)).
exact(YgHO en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After ltac:(lia)A K T(WidthLookup(WidthQuery(YgGp x args ls rt(Yda _ _ _ _(proj1 Mh)At)En)))Fr(Yra mid en ev rec Frame(KeepQuery ev rec Fr(Yra x c ev rec eq_refl Px)))Update).
Qed.
End Qc6m.
Module Qc6n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import alignment.
Import extra.
Import QaC QaD Qba5 Qba7 QbU7 QbUN QbUM QbUI QbU1 QeB Qat Qag QU QPg QQD Qvk Qao Qa8 QaE QQ QbB QaL QN Qau QG3 QGh Qae QcI.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import panProps.
Import Parameters.
Theorem YhVd {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret:let builder:=BuilderKeyBuffer buf in mapped s ->YbK s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->YGO s tx prior log kb address lo items hp outer registry count ->w2n log+YP<=w2n tx ->w2n target<=w2n log ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->YFU s ->evaluate(Yrp,s)=(Some(panSem.Return ret),t) ->forall watch,scratchStart<=w2n watch ->memory t watch=memory s watch.
Proof.
intros builder M(prev& (rn&_&_&_&_& (top&old&fresh&warm&Lay) &Owners&Ext&_) &_) (Count&_&Id&Live&Targets&Ptr&Keys&Inner&PF&Cover&Choice)After Low Addr K Table Four Run watch High.
subst address.
pose proof Live as(_&Slot&Base&Al&H&Fit&J&Cap& (Ro&_&Each&_) &_).
pose proof Lay as(P&_).
unfold Yn in H,P;rewrite H in P;injection P as<-.
destruct(Ext hp old fresh warm Lay)as(Gr&Ne).
set(owns:=YS bs pl rows n bo arr tx log builder fence first).
set(active:=(old++fresh)++warm)in*.
assert(Log:owns log YP)by(left;left;right;right;right;left;right;split;reflexivity).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Lay as(_&_&_&_&TxEnd&FM&MF&FH&_).
assert(Room:w2n log+YP<=w2n hp)by lia.
destruct Choice as[Miss|(r&I&W&Pair)].
- destruct(YeWu s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
pose proof(YgHM s tx hp log kb outer registry target Live Low)as Q.
set(rest:=YUp outer active).
assert(Group:Ydc s hp owns(outer::(items++rest))).
{ apply(YxE s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YsL _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yq outer<>Yq q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YsL _ _ _)I0)))]. }
destruct(YaE YBd _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YBd in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(Yqo,s)=(None,u))in Sel.
destruct(YgGz s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log Sel)as(h&row&src&PtrU&A&Grow&Id&Width&New&Size&Ready&Empty&Name&Loc&Gu&Nu&Keep&Rest).
assert(Stable:forall k,Y7r k ->keeps_key k Ydu Yqo=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Closed)Checked;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
rewrite<-(YgTM s u tx hp log kb outer registry target M Live Room Table Addr Sel watch High).
refine(YgTL u t h log src kb ret(YI _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)_ ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail watch High).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read.
- destruct(Each r I)as(Tr&Earlier&Far&_).
destruct(YaE YBd _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YBd in Sel;rewrite evaluate_eqn in Sel;cbn[YEw evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcZ _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yq r))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yq r))s)in*.
assert(T:Ya u(strlit "inner")(Yq r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")kb)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
refine(YgTL u t hp log r kb ret M H Fit(YiF s u hp r eq_refl Tr)Far Room _ J Cap T Ku Tail watch High).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read.
Qed.
End Qc6n.
Module Qc6o.
Import QcR QdV Qb9h.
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
Import QFe Qjn QbZm Qhb QbUX Qyx Qzw Qt4 QbOJ QbUY QbUZ QbUj QbUf QbUg QFt QbNy Qih Qat QZ QT QU Qan Qvk Qao QaE QdI QQ Qa9 Qt5 Qb9l Qac Qai Qaq QJ Qb0 Qeq Qab QFz QY QN SiteTracker QG Qay Qbx Qd2 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YhVe input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v sp watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbK s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->Ya5 start ws ->Ydg h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yj h ev 112=Word cm ->Yj h cm 32=Word target ->Yfm h bs target ->YbQ h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->w2n pl+64<=w2n ws ->Ych h ws bs ->Yk9 pl bs msg cache -> (w2n target+20<=w2n bs \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64)) ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yb1 x bs tx ->base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->Ymz sp(globals x) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->memory t watch=memory x watch.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib PW Placed Loc Position Gh Rh At Here En Run Time Ix Base Bs HighPtr High Below.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YMU h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(YBL pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(YgHz input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target YpG read_args op ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)as((Gz&Rz) &_).
destruct(YgHv head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b YpG read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YgHw h u ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell Visit)as Tu.
destruct(YNL u target read_args op ol ort(Yda _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(Yhn h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgGL input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(YiP u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcW u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&_).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(YgHd z bs pl rows n bo arr tx log builder msg fence first target RMz(proj2(YdY x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgHl x target args p ls rt(Yda _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
exact(YgSy input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb sp watch D Map Base Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Work Bs ltac:(lia)HighPtr High Below Ax(All _ _ At)Order PL Gap After O BA Low(YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) (YiP z c bs target Close Kz) (Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcW z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time).
Qed.
End Qc6o.
Module Qc6p.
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
Import Q35 QT QU QaF Qao QaU QQ Qbd QaA Qcp QJ Qab Qaj QgM QN QJV Qap Qau QfX Qd3 QfJ Qf0.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Local Lemma sstore_route:exists n,Yf6(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP Yi(strlit "op_sstore")=Some([], (Yh guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YhVf {F} main(start a out:state 64 F)ev rec watch:reached main start Yz a ->eval a Yar=Some(ValWord(n2w 85)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->Ye3 ev rec watch -> (forall h y r,reached main start(Yh guestFn_op_sstore)h ->Yl h=Yl a ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yah r ->Ya6 y ev rec/\memory y watch=memory h watch) ->evaluate(Yz,a)=(None,out) ->memory out watch=memory a watch.
Proof.
intros Site Fetch M Fe Gap Hand Body Call.
set(en_d:=YaY a(n2w 85)).
pose proof(Yix main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,Yl y=Yl x ->Ya6 x ev rec/\memory x watch=memory a watch ->Ya6 y ev rec/\memory y watch=memory a watch).
{ intros x y SF(St&Mem);split;[exact(YiC x y ev rec(f_equal(@Yx _)SF)St)|].
now rewrite(f_equal(@memory 64 _)SF:memory y=memory x). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->Ya6 z ev rec/\memory z watch=memory a watch).
2:{ destruct(YaD YF Yz a)as(k&W).
destruct(YgS a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- exact(proj2(Transfer z _ Run Logic.I)).
- destruct(Transfer z _ Run eq_refl)as((Ev&Cur&Empty&_) &Az).
pose proof(YI _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Act&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YoS entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fe Gap Arg Act)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory out=memory u),(Keep2 watch Hand);exact Az. }
intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAG main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
apply(Pcl y z Fin);rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval Logic.I).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAF main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
apply(Pcl y z Fin);rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval eq_refl).
Qed.
End Qc6p.
Module Qc6q.
Import Qb9h QcR QdV.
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
Import QbUx QFe Qjn QbOK Qhb Qba4 QbTw Qy7 QbNP Qyx QbU0 QbZk Qzw QA6 Qt4 QbUO Qc6n QbOJ QbUY QbUZ Qc6o QbZf QbUj QbUs QbUf QbVI QbUI QbUg QbO2 Qc6p QbaN QbVK QFt QbNy QbFN QbVS QbU1 Qih QaX4 Qat QZ QT Qag QZy Qd3 FirstDirectRows QSb Qww Qayy Qayx Qan Qvk QaF Qao QyX Qhq QaE QaxP QdI QQ Qb9l Qac Qai Qaf Qc0 QJ QaW Qb0 Qeq Qab Qaj QY QaxO QN SiteTracker QG Qay Qbx Qd2 Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem sstore_dispatch_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target items ws cache watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->(exists p,reached main sys p head) ->YNs start pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yb1 s bs tx ->YH ev ->w2n rec+104<=w2n ev ->Yh4 s ev rec ->Ydg s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n pl<=w2n cm ->w2n cm+40<=scratchStart ->Yj s ev 112=Word cm ->Yj s cm 32=Word target ->w2n target+20<=w2n bs ->Ya5 start ws ->w2n pl+64<=w2n ws ->Ych s ws bs ->Yk9 pl bs msg cache ->YbQ s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhe bs pl bo tx log msg fence items cache ->YbK s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->YL3 ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->Ye3 ev rec watch ->memory t watch=memory s watch.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead(phead&AtHead)Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level Hand.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YId input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc0.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGg;constructor]. }
destruct(YHQ start sys Qc0.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeo=Some(ValWord kb0)).
{ rewrite(proj2(Yaj _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
assert(KeyHead:FLOOKUP(globals head)Yeo=Some(ValWord kb)).
{ rewrite(proj2(Yaj _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YBL pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
pose proof(Early kb Init)as Kpl.
assert(Away:w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32)by(right;lia).
assert(Below:w2n pl<=w2n ws)by lia.
assert(Forest0:exists beg last,88<=beg/\Ysd s ws bs beg last).
{ pose proof(proj1 Prefix)as(_&_&_&_&_&W&_).
destruct Placed as(beg&last&Min&tab&bound&kinds&live&child&_&_&_&Graph).
exists beg,last;split;[exact Min|].
refine(Yfxp s s ws bs beg last bound kinds live child Graph Bs _ W(fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
destruct Forest0 as(beg&last&Lbeg&Forest).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(YhVf main sys s t ev rec watch Path Fetch Ms Fr Gap Hand _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnF s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Ysb s h ev rec Data Live)as Stack.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcW s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeo=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yj in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(Fh:Ysd h ws bs beg last).
{ change(Ysd(Yl h)ws bs beg last);rewrite Eq;exact Forest. }
pose proof(proj2(YgGg h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdY s h bs tx Eq Reads)Position))as BK.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YD bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base&cap&sp&_&_&Sp&LeSp&_).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(YgTp h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk(fun q u L=>Sk q u(Yaa _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YgHu head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)as(_&_&c&d&Tables).
split;[exact(Yfwc x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))Fr Px Tables(Sk _ _(Yaa _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(Qhq.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En YwR)as ->.
destruct Tables as(Rx&_&Links).
pose proof(Yhd x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YfYE(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yaa _ _ _ _ At))Order Call watch High).
- destruct(YgHv head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YgHw h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Room Away Ptr Cell At)as T.
destruct(YNL x target args p ls rt(Yda _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
pose proof(proj2(YgGg h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdY s h bs tx Eq Reads)Position))as BlockKey.
set(c:=set_locals ls(dec_clock x))in*.
split.
+exact(YgGo input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Fr(Yra x c ev rec eq_refl Px) (YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (YiP x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+exact(YgSw input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Sx High BelowSp(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (YiP x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
- pose proof(proj2(YgGg h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdY s h bs tx Eq Reads)Position))as BlockKey.
destruct(YgI9 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead KeyHead InputGap(or_introl Position)Below(ex_intro _ beg(ex_intro _ last(conj Lbeg Fh)))Gh Rh At Here En Call Bound)as(_&_&Stay).
split;[exact(Stay rec Base Bs0 Px)|].
assert(Ix:Yb1 x bs tx).
{ destruct(YMU h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yl x=Yl end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgIG head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache YpG u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Ch Gh Rh(YdY s h bs tx Eq Reads)Visit Called)as(_&_&Iu).
apply(YdY end0 x bs tx Close).
exact(proj2(YgHz input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target YpG read_args op ol ort value D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead KeyHead InputGap Gh Rh Visit Called Enter Read Tz)Iu). }
exact(YhVe input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead PW(YoJ s h ws bs Eq Placed)Loc(or_introl Position)Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp).
- pose proof(proj2(YgGg h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (YdY s h bs tx Eq Reads)Position))as BlockKey.
destruct(YgJ0 input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead InputGap(or_introl Position)Below(ex_intro _ beg(ex_intro _ last(conj Lbeg Fh)))Gh Rh(YdY s h bs tx Eq Reads)Eval End At Here)as(Gx&Rx&Ix).
destruct(YgIm h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Room Away Ptr Cell At Here En)as(-> &Addr&KeyArg).
pose proof(YeS _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcW x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
destruct(YgGg c bs pl rows n bo arr tx log builder msg fence first target(YkG bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc) (proj2(proj1(proj2 Gc))) (YdY x c bs tx eq_refl Ix)Position)as(Phase&Block).
destruct(YgTK input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v D M Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Gc(YC7 c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr KeyArg Call Bound)as(mid&lastWrite&WidthQuery&KeepQuery&KeepWord&Mm&Gm&Rm&Target&KeyM&Outer&Tail&Exit).
destruct(YgHH head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v Mm Gm Rm Before After Target KeyM Outer Tail)as(en&fin&hp0&outer&registry&count&WidthLookup&Frame&Me&Ge&Re&A&K&T&Selected&Update&Finish).
split.
2:{ rewrite(f_equal(@memory 64 _) (eq_trans Exit Finish):memory z=memory fin).
rewrite(YhVd en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v Me Re Selected After ltac:(lia)A K T(WidthLookup(WidthQuery(YgGp x args ls rt(Yda _ _ _ _(proj1 Mh)At)En)))Update watch High).
rewrite(f_equal(@memory 64 _)Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High). }
apply(Yra fin z ev rec(eq_trans Exit Finish)).
exact(YgHO en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After ltac:(lia)A K T(WidthLookup(WidthQuery(YgGp x args ls rt(Yda _ _ _ _(proj1 Mh)At)En)))Fr(Yra mid en ev rec Frame(KeepQuery ev rec Fr(Yra x c ev rec eq_refl Px)))Update).
Qed.
End Qc6q.
Module Qc6r.
Import Qm0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qbk9 QnS QbOZ QbYm QbWZ QbSK QbYc Qzw QA6 QbkM QbOa Qc6m Qc6q QbVU QbVT QbNy QC8 Qat QUt QT QZy Qan Qy9 QbQy Qnn QaF Qaa QfI QaG QaE Qn2 QQ QaI Qwk Qai QJ Qeq QY QN QG Qay Qd2.
Import QbTl.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhVg input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yve start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->YNs start pl ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->Yb1 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YgJ3 s bs pl ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->YfW t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Reads Older Above Packet Target Layout((Res&Pack) &Clear&Capacity).
pose proof(Yj3 input ctxt s0 k sys driver head D Sys Path)as OriginHead.
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
destruct(YYo start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Sys Path At Time AtHead)as(Arena&Ready&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(Yvr s ev Buf Arena(Ready ev E))as(H32&_&_&Al&_).
destruct(Target ev E)as(cm&target&PC&Fit&Ptr&Cell&Where).
destruct(YMC s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0&Live0&Safe).
destruct(Yfyy s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:Yhe bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(Ygr9 s bs tx msg fence first ev rec tail C(Res ev E))as RX.
destruct(YhVc input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target(YcK s ev)items ws cache D M Base Sys(reached_trans _ _ _ _ _ _ Path At)Time U P Sponge Nib(ex_intro _ driver Path)Early PL KeyGap After O BA Low Older Above Packet Reads Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key PC Fit Ptr Cell Where Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q I=>Safe q(proj2(Both q I))))as((Et&_) &RT&advanced&RowsT&Apart).
assert(Id:forall e,YE t e ->e=ev).
{ intros e Ae;unfold YE in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Limit&_).
change(w2n hp<=scratchStart)in Limit.
assert(Keep:forall x,Yep s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros watch Owned High.
destruct(YFq s root stack ev rec tail l hp N X Hp Limit watch Owned High)as(_&Hand&_&Level&_).
refine(sstore_dispatch_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target initial ws cache watch D M Base Sys(reached_trans _ _ _ _ _ _ Path At)Time U P Sponge Nib OriginHead(ex_intro _ driver Path)Early PL KeyGap After O BA Low Older Above Packet Reads Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key PC Fit Ptr Cell Where Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ High Level Hand).
intros i I Eq;subst watch.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct(Yzx s ev rec hp _(Yfg s ev rec Full)Fr Hp Owned)as[H|[H|[H|H]]];try apply(f_equal w2n)in H;cbn[List.In]in I;rewrite !Off in H by lia;lia. }
pose proof(YgQl s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(Yfyc s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcK t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
split;[exact(proj1(Ygqj s bs tx msg fence first ev rec tail hp Hp C(Res ev E)_ _ Old))|].
exists(YcK s ev);exact(conj RT Old).
- intros e Ae;rewrite(Id e Ae).
refine(Y5U t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT _).
intros q I region len c z Alloc Seg;exact(Apart q I region len c z(Stable region len Alloc)Seg).
- intros e Ae;rewrite(Id e Ae);destruct(YgJ1 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache initial D M Base Sys(reached_trans _ _ _ _ _ _ Path At)Time U P Sponge Nib(ex_intro _ driver Path)Early PL KeyGap After O BA Low Older Above Packet Reads Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key PC Fit Ptr Cell Where Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call)as(_&_&_&next&Ct&_&_&Carry).
exact(Ygqk s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C(Res ev E) (proj1 Prefix)Loc(Clear ev E) (Carry hp Hp) (proj1 Ct)Stable).
Qed.
End Qc6r.
Module Qc6s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnS Qc6b Qc6c Qc6f QgG QbiT QbiY QbWZ Qe4 QC8 Qat QT Qaw Qan Qah Qcs QaE Qn2 QQ QaI Qb8 Qbd Qac Qai Qlk QJ QY QN QG Qay Qc6g QZy Qbr Qc6h Qc6i QEZ QbXB Qt4 Qzw QA6 Qd2 QZ QbVU Qc6r Qeq QbTl.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section LogCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb(x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Definition YhVh(head a:S)(b:word 8):Prop:=YgoK a b/\ (~(w2n b=49 \/w2n b=63 \/w2n b=59)) /\ w2n b<>60/\ w2n b<>93/\ (w2n b=71 ->YgMF head a msg/\ ~selfbalance_ready a bs tx) /\ (w2n b=84 ->YgMF head a msg/\ ~Yfxx a bs tx pl) /\ (w2n b=85 ->YgMF head a msg/\ ~YgJ3 a bs pl) /\ ~(160<=w2n b<=164).
Lemma YhVi input ctxt s0 k sys head lower bound cut kb cell dir floor packet stop dst:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lower<=bound ->bound<cut ->YAZ start head bs pl rows n bo arr tx log buf address msg fence first lo bound ->Yq6 head bound ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs -> (forall p x,reached driver head p x ->FLOOKUP(globals x)Yeo=Some(ValWord kb)) ->w2n YG<=w2n pl ->Ybc start pl ->YNs start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yj head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->w2n msg+40<=scratchStart -> (forall x,Qbr.driver_prefix head x ->cut<clock x ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x) ->Ygo6 bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb)YgoK ->Ygo6 bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb) (YhVh head).
Proof.
intros D start main U P Root Path Time Floor Key Before After BoundLe Lt Past Credit Kpl PL Stable SP Nib Early O BA Low Older Above Packet To DstEnd Fit Prior Loss.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Path)as At.
refine(Ygo8 bs pl rows n bo arr tx log buf address msg fence first lo start head bound cut kb YgoK(YhVh head)M At Before After Lt(fun x Pr On L=>proj1(Past x Pr On L))_ Loss).
intros x y j pc b u root stack ev rec tail l en Pr On Step Next Bound W NC Pc Other Site Men Fetch Call Nest Xen Cen Prefix LayoutEn Hen Bad.
split;[exact Other|].
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Past x Pr On ltac:(lia))as(_&_&Joint).
pose proof(Yck head x Pr)as Loop.
destruct(Ye8 x On)as(w&G&Pos&Eq).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Eq))as Iter.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Iter))as Mx.
pose proof(Yka _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Dispatch.
assert(AtHead:Yve start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists bound,x;refine(conj BoundLe(conj Pr(conj On(conj _(conj eq_refl(conj Past Credit))))));lia. }
pose proof(Prior x Pr ltac:(lia))as Gx.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
split;[|split;[|split;[|split;[|split;[|split]]]]];intro Kind.
- apply Bad;refine(YhVR input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb(w2n b)D M(Yab guestAst _ s0 D)U P Root Path Dispatch Time AtHead Floor Fetch Call After Before(YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)Key Kind LayoutEn Hen).
- apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(YhVS input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yab guestAst _ s0 D)U P Root Path Dispatch Time AtHead Floor Fetch Call After Before(YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)Key LayoutEn Hen).
- apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(YhVW input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yab guestAst _ s0 D)U P Root Path Dispatch Time AtHead Floor Fetch Call After Before(YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint) (proj2(proj1(proj2 Gx))) (Stable _ _ Dispatch)Kpl PL LayoutEn Hen).
- assert(No:~selfbalance_ready(dec_clock x)bs tx).
2:{ split;[|exact No]. apply NNPP;intro Same;apply No.
exact(YgME head(dec_clock x)bs msg dst To DstEnd Fit tx(YgMG head(dec_clock x)msg Same)). }
intro Ready;apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(YhVV input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yab guestAst _ s0 D)U P Root Path Dispatch Time AtHead Floor Fetch Call After Before(YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)Ready LayoutEn Hen).
- assert(No:~Yfxx(dec_clock x)bs tx pl).
2:{ split;[|exact No]. apply NNPP;intro Same;apply No.
destruct(YgMG head(dec_clock x)msg Same)as(Link&Eq32).
pose proof(proj1(proj1 Gx))as(hp&_&_&_&_&_&_&BT&TF&FM&_).
intros child Active;exists msg,dst;split;[lia|split;[exact Fit|split;[exact(Link child Active)|]]].
split;[rewrite Eq32;exact To|now left]. }
intro Target;apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(YhVY input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M(Yab guestAst _ s0 D)U P Root Path Dispatch Time AtHead(YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)SP Nib PL Before After ltac:(lia)BA ltac:(lia)Key Early Fetch Call Ge(Stable _ _ Dispatch)ltac:(lia)_ Hen LayoutEn).
intros child Active.
destruct(Target child Active)as(cm&target&LowCm&TopCm&C1&C2&Where).
exists cm,target;refine(conj LowCm(conj TopCm(conj C1(conj C2 _)))).
destruct Where as[Small|Known];[now left|right].
exact(YCn(dec_clock x)en bs tx target Known eq_refl eq_refl eq_refl).
- assert(No:~YgJ3(dec_clock x)bs pl).
2:{ split;[|exact No]. apply NNPP;intro Same;apply No.
destruct(YgMG head(dec_clock x)msg Same)as(Link&Eq32).
pose proof(proj1(proj1 Gx))as(hp&_&_&_&_&_&_&BT&TF&FM&_).
intros child Active;exists msg,dst;split;[lia|split;[exact Fit|split;[exact(Link child Active)|]]].
split;[rewrite Eq32;exact To|exact DstEnd]. }
intro Target;apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
exact(YhVg input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M(Yab guestAst _ s0 D)U P Root Path Dispatch Time AtHead(YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)SP Nib PL Before After O BA Low Key Early Fetch Call Ge(Stable _ _ Dispatch) (YdY(dec_clock x)en bs tx eq_refl(proj2(proj2(proj1(proj1 Joint)))))Older Above Packet Target LayoutEn Hen).
- apply Bad.
refine(YhVX start sys head en u lower(w2n b)bs pl rows n bo arr tx log buf address msg fence first lo kb M(Yab guestAst _ s0 D)U P Root Path Dispatch Time AtHead Kind Fetch Call After Hen LayoutEn).
Qed.
End LogCases.
End Qc6s.
Module Qc6t.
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
Import QbWa QbWZ QbWb QbWV Qat FrameIterationWork Qbr Qb8 Qab QN.
Import QbWc.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Trace.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Lemma YhVj head(C:S->Prop)pre x:layout_trace head C pre ->Qbr.driver_prefix head x ->clock pre<clock x ->C x.
Proof.
intros T P.
assert(Tail:clock pre<=clock x ->layout_path C x pre).
{ pose proof(YgL3 _ _ _ T)as Path.
induction P as[|u v Pr IH On Step];intro Bound;[exact Path|].
destruct(Ye8 u On)as(w&G&Pos&Eq).
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock v<=clock u-1)in Le.
specialize(IH ltac:(lia)).
inversion IH;subst;[lia|].
match goal with H:evaluate(YR,dec_clock u)=(None,?y) |- _=>first[exact H|congruence]end. }
intro Lt;specialize(Tail ltac:(lia));inversion Tail;subst;[lia|assumption].
Qed.
End Trace.
Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
End Head.
End Qc6t.
Module Qc6u.
Import Base Classical.
Import words.
Import panSem.
Import HostMemory.
Import Qbm6 Qc6s Qe5.
Open Scope N_scope.
  Lemma YhVk bs pl rows n bo arr tx log buf address msg fence first lo head cut C G:Yguf bs pl rows n bo arr tx log buf address msg fence first lo head cut C G(YhVh bs pl tx msg head) ->Ygue bs pl rows n bo arr tx log buf address msg fence first lo head cut C G.
Proof.
intros(x&y&j&Trace&On&Iter&Next&Bound&Cx&Gx&Cy&Gy&Shape&Old&Lost&Work&Cases).
exists x,y,j;do 13(split;[assumption|]).
destruct Cases as[Done|(NC&pc&b&Pc&Fetch&Filter&Ready&Rest)];[exact Done|].
exfalso.
destruct Filter as((_&In) &Small&Copy&Transient&_&_&_&Logs).
destruct Rest as(Destruct&Create&Store&Read&Self& (Delegate&Static) &Calls).
cbn[YfP List.In]in In.
repeat destruct In as[Eq|In];try lia;contradiction.
Qed.
End Qc6u.
Module Qc6v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ Qd3 Qnn Qaa Qao QfI Qbd QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhVl {F}(x y:state 64 F)ev rec:YH ev ->YcC y ev rec -> (forall p,Ye3 ev rec p ->memory y p=memory x p) -> (forall b len,YcK y ev b len ->YcK x ev b len) /\ forall v d cap,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->Yj y v 16=panSem.Word(n2w cap) ->Yj x ev 88=panSem.Word v/\Yj x v 0=panSem.Word d/\Yj x v 16=panSem.Word(n2w cap).
Proof.
intros(_&Roof&_) (tab&keys&nodes&ord&cap&size&stride&Init&_& (Lo&ON&NK&KT&TE) & (l&data&n0&count&Read&_&High&Gap&_) &Rec&Head&_)Keep.
specialize(Head l Read).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall p, (w2n rec+104<=w2n p/\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/w2n p=w2n ev+136) ->memory y p=memory x p).
{ intros p H;apply Keep;split;[|intro E;apply(f_equal w2n)in E;lia];intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off in E by lia;lia. }
assert(Pub:Yj y ev 136=Yj x ev 136)by(apply Kp;rewrite Off by lia;lia).
assert(Log:forall v d c,Yj y ev 88=panSem.Word v ->Yj y v 0=panSem.Word d ->Yj y v 16=panSem.Word(n2w c) ->Yj x ev 88=panSem.Word v/\Yj x v 0=panSem.Word d/\Yj x v 16=panSem.Word(n2w c)).
{ intros v d c S0 Data Size;rewrite Read in S0;injection S0 as<-.
assert(Slot:Yj y ev 88=Yj x ev 88)by(apply Kp;rewrite Off by lia;lia).
assert(Copy:forall i,i<=16 ->Yj y l i=Yj x l i).
{ intros i I;apply Kp;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-Slot,<-!Copy by lia;auto. }
split;[|exact Log].
intros b len[(d&k&n&o&c&S0&K&N&O&C&Rest)|(v&c&S0&D&Size&More)].
- rewrite Init in S0;injection S0 as<-.
assert(Copy:forall i,i<=80 ->Yj y tab i=Yj x tab i).
{ intros i Small;apply Kp;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,k,n,o,c;rewrite<-Pub;auto 8.
- destruct(Log v b c S0 D Size)as(A&B&C);right;exists v,c;auto 8.
Qed.
End Qc6v.
Module Qc6w.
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
Import QcC Qc6v Qb4n QbWa QbWZ QbSK QbNG QbW Qat QgB Qag QfX Qhj QbQy QbL Qao QfI QaG QaE QQ Qcp QrL QnA QN Qar Qf0 Qae Qaz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhVm(s t:state 64 F):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->(exists ev rec,YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\ Ya6 t ev rec/\YcC t ev rec) ->evaluate(YxA,s)=(None,t) ->Good s ->Good t.
Proof.
intros Before After Ms Stack Run Old.
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Ynl,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(YayM _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(ev&rec&Fr&Lo&Gap& (Ev&Cur& (ew&Empty) &_) &Packet).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yaf true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Ynl,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YE en ev)by(unfold YE;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(Yup en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
assert(J:forall key,List.In key Qb4n.rollback_counter_keys ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _(Ynl,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
destruct(YoS en u ev rec err rv[strlit "ev"]ltac:(vm_compute;reflexivity)Ms E A C Fr Gap eq_refl Body)as(_&Keep).
destruct(YhVl en u ev rec Fr Packet Keep)as(Alloc&Header).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(Ywm bs pl rows n bo arr tx log buf address msg fence first lo u(set_locals(locals s)u)eq_refl).
destruct(Ywm bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Old)as((Logs&Active) &Clear&Capacity).
assert(Id:forall e,YE u e ->e=ev).
{ intros e Ae;change(YE u ev)in Ev;unfold YE in Ae,Ev;rewrite Ev in Ae;now injection Ae. }
split;[split|split].
- intros e Ae;rewrite(Id e Ae);intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1&H2&H3).
destruct(Logs ev A v d c H1 H2 H3 Small Heap)as(Floor&owns&R&Has).
split;[exact Floor|exists owns;split;[|exact Has]].
refine(Yjg en u bs tx msg fence first owns R D B0 Keys _).
intros;apply Words;lia.
- intros e Ae;rewrite(Id e Ae).
destruct(YMC en en ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo(Active ev A))as(L&Rows&Sep).
refine(Y5U u ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L _ _).
+refine(Yfut bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Before After en u Ynl _ Rows Body _ J _).
*intros key I;apply Keys;apply in_or_app;now left.
*intros;apply Words;lia.
+intros r I b len c k Hit;exact(Sep r I b len c k(Alloc b len Hit)).
- intros e Ae;rewrite(Id e Ae);intros(ws&item&b&len&c&k& (hp&H&Al&Max&Low&R) &Hit&Rest).
apply(Clear ev A);exists ws,item,b,len,c,k;refine(conj _(conj(Alloc b len Hit)Rest)).
exists hp;split;[unfold Yn in H;rewrite Keys in H by(apply in_or_app;left;cbn;tauto);exact H|].
refine(conj Al(conj Max(conj Low(YiR u en hp hp ws item R(N.le_refl _)_(eq_sym D) (eq_sym B0)_)))).
+symmetry;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap(strlit "ws")allow _(Ynl,en)(proj1 Ms)_ _ _ Body);vm_compute;reflexivity.
+intros b0 n0 p Seg Fit;symmetry;apply Words.
pose proof(YlB u hp ws item Low R b0 n0 Seg)as(_&_&End).
unfold YA in Fit;change(w2n hp<=scratchStart)in Max;lia.
- intros e Ae;rewrite(Id e Ae);intros v d S0 Data Size.
destruct(Header v d 1 S0 Data Size)as(H1&H2&H3);exact(Capacity ev A v d H1 H2 H3).
Qed.
End CatchPacket.
End Qc6w.
Module Qc6x.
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
Import QaC Qb4m Qb99 QoD QbRx Qnf QbR0 Qzw QbRd Qbfw Qt4 QXe Qb8i QcM Qat QZ Qge QbQy Ql3 QbR QaE Qn2 QQ Qwk Qh3 Qab QeK QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Theorem YhVn(pre x ep en:S)child rec parent prev kind message rest:mapped x ->G x ->G en ->YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yl x=Yl pre ->clock x<=clock pre ->YfY start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->YbX start pre ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->YeW bs tx msg fence first pre ->evaluate(epilogue_call,x)=(None,ep) ->eval ep YlE=Some(ValWord(n2w 0)) ->Yl en=Yl ep ->Ysr pre en child rec parent prev kind message rest ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same Target.
destruct(Yf17 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(Yps x ep en High(Ynk ep en Same))as Hentry.
destruct(Yn6 bs tx msg fence first pre x X Ready)as(_&_&Fields&_).
pose proof(YtZ start pre x X Cut Buffer)as Bank.
destruct(YAR start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)X Bank Sep)as(Head&_&All).
pose proof(Yf0L x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:Yg7t bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(Yf1g x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)owns b len Lx RT O S). }
destruct Target as((Act&Cur&Chain) &_&_&_&Floor&Gap&Above&Fp&_).
assert(Ch:YaI x child rec((parent,prev)::rest)).
{ unfold YaI;rewrite(f_equal globals X:globals x=globals pre).
exact(conj Act(conj Cur(YhJ pre x _ _ _(f_equal memory X)Chain))). }
destruct(Fields rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest) (conj Ch(or_introl eq_refl))))))as((_&_&Logx) &_).
pose proof(All child rec _ Ch parent prev(or_introl eq_refl))as Live.
pose proof(YerH x ep en log Same Pass)as PassEnd.
destruct(Yg7x bs tx log msg fence first start x en child rec parent prev rest Head ReservedWords PassEnd Seed Ch Fp ltac:(lia) (fun b len Seg=>or_introl(packet_journal x parent bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)b len Live(or_introl Seg))))as(Cx&Fullx&LowKeep).
assert(Reg:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
refine(Yg5R x ep en parent bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)M ltac:(lia)Addr Low Reg Before After Epi Same PassEnd _ Live).
destruct Hentry as(Hi&_).
intros b len Alloc.
assert(K:forall a,Yep x parent a ->memory en a=memory x a).
{ intros a A;destruct(N.lt_ge_cases(w2n a)scratchStart)as[L|H];[exact(LowKeep a A L)|exact(Hi a H)]. }
destruct Alloc as[T|(l&cap&Slot&Data&Cap&Small&Heap& ->)].
- pose proof(YfGQ x en parent prev b len Fullx K T)as Old.
destruct Cx as(O&Rt&Seg);split;[now left|exists O;exact(conj Rt(proj1(Seg parent prev(or_introl eq_refl)b len Old)))].
- destruct Fullx as(tab&keys&nodes&ord&max&size&stride&Tab&_).
assert(P:Yj x parent 88=panSem.Word l).
{ rewrite<-Slot;unfold Yj;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i[0;8;16] ->Yj en l i=Yj x l i).
{ intros i I;unfold Yj;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
split;[right;exists l,cap;auto 8|exact(proj2(Logx l b cap P Data Cap Small Heap))].
Qed.
End Entry.
End Qc6x.
Module Qc6y.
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
Import Qc6w Qbm7 QbmF QbWa QbSw QbWZ Qzw Qb3 Qt4 QC8 QZ Qfb Qcw Qc1 FrameIterationWork Qa5 QfI QbR Qcs QaE Qbr QaR QQ QbO QbF Qac Qcp QJ Qab QY QN.
Import Qbfw Qbfv QXe Qbbk QbmH QbRd QoD QaJ QbmG QbQy Qat QbxT QaG QcC QbmI Qbge Qbjw QLn Qa3 Qc6x.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBB bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcw.finish_body).
Definition YhVo cut:Prop:=exists x y en z result,Qbr.driver_prefix head x/\Yan Yaq x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yan Yaq y=true/\cut<=clock y/\ Layout y/\G y/\Boundary y/\~Good y/\ Layout x/\G x/\Good(dec_clock x) /\Boundary x/\ reached YR(dec_clock x)body en/\mapped en/\G en/\Layout en/\ YkO x en/\Ycc x en bs tx msg fence first/\ evaluate(body,en)=(Some result,z) /\cut<=clock z/\~Good z/\ ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) /\ (forall rv,result=panSem.Return rv ->Yl y=Yl z) /\ (forall e r,YE z e ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r) ->return_view z e r) /\ (exists ws item,Yaz x ws item/\Yaz en ws item) /\ exists child rec parent prev kind message rest,YaI x child rec((parent,prev)::rest) /\Yjd x rec parent prev kind message/\ kind<>n2w 0/\w2n child+280<=w2n prev/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ Yj en rec 16=panSem.Word kind/\ YDw bs pl rows n bo arr tx log buf msg fence first en/\ YfV x en tx msg/\Ysr x en child rec parent prev kind message rest/\ packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo/\ (kind<>n2w 2 ->Yg7s bs pl rows n bo arr tx log buf msg fence first en) /\ YgVo x bs tx msg fence first parent rec/\ YgCh x child parent bs pl rows n bo arr tx log buf address msg fence first lo.
Theorem YhVp cut:mapped head ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yguh bs pl rows n bo arr tx log buf address msg fence first lo start head cut Layout G ->YhVo cut.
Proof.
intros M Fit Before After Low Addr(x&y&Trace&On&Iter&Next&Bound&Cx&Gx&Cy&Gy&Shape&Old&Bad&Bx&By&Ready&mid&fin&ep&en&z&At&X&Done&End&Go&Y&Epi&Test&Arm&Eval&Same&Visit&Exit).
pose proof(path_mapped _ _ _ _ M(Yck head x Trace))as Mx.
destruct(Ygv1 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)as(Me&Ge&Ce&H&R&Cache&Rows).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Arm Visit))as Hit.
assert(Fy:Yl y=Yl fin)by(rewrite Y;reflexivity).
assert(Out:exists result,evaluate(body,en)=(Some result,z) /\~Good z/\ ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn)).
{ destruct Exit as[(rv&Return&Frame)|(exn&Throw&h&u&Hz&Catch&U)].
- exists(panSem.Return rv);split;[exact Return|split;[|left;now exists rv]].
intro Ok;apply Bad;exact(Ywm bs pl rows n bo arr tx log buf address msg fence first lo z y(eq_trans Fy Frame)Ok).
- exists(Exception(strlit "EvmErr")exn);split;[exact Throw|split;[|right;now exists exn]].
intro Ok;apply Bad.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite Hz;exact(YI _ _ _ _ Throw Me)).
pose proof(eq_trans Fy U)as Yu.
apply(Ywm bs pl rows n bo arr tx log buf address msg fence first lo u y Yu).
refine(YhVm bs pl rows n bo arr tx log buf address msg fence first lo h u Before After Mh _ Catch(Ywm bs pl rows n bo arr tx log buf address msg fence first lo z h Hz Ok)).
destruct By as(((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &Inv) &_) &_) &_).
pose proof(proj1 Live)as St;pose proof St as(Ev&Cur&_).
destruct(Inv ev rec tail(conj Ev(conj Cur Spill)))as((l&_& (Full&_) &_) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
exists ev,rec;refine(conj Fr(conj(YcS y ev rec Live)(conj Gap _))).
change(Ya6(Yl u)ev rec/\YcC(Yl u)ev rec);rewrite<-Yu;exact(conj St Full). }
destruct Out as(result&Run&Lost&Flow).
assert(ReturnFrame:forall rv,result=panSem.Return rv ->Yl y=Yl z).
{ intros rv Eq;rewrite Eq in Run;destruct Exit as[(v&E&Fz)|(ex&E&_)].
- exact(eq_trans Fy Fz).
- rewrite Run in E;discriminate. }
pose proof(Ya7 _ _ _ _ _ _ _ _ Hit Iter Run)as Le.
exists x,y,en,z,result;do 20(split;[assumption|]);split;[lia|];refine(conj Lost(conj Flow(conj ReturnFrame _))).
split.
{ refine(YhGb start y z bs pl rows n bo arr tx log buf address msg fence first lo By _).
destruct Exit as[(rv&Return&Frame)|(exn&Throw&h&u&Hz&Catch&U)].
- left;exact(eq_trans Fy Frame).
- right;exists h,u;split;[|exact(conj Hz(conj Catch(eq_trans Fy U)))].
change(mapped(Yl h));rewrite Hz;exact(YI _ _ _ _ Throw Me). }
split;[exact Cache|].
destruct Rows as(child&rec&parent&prev&kind&message&rest&Chain&Link&Nk&Ahead&Cur&Tag&JointRows).
exists child,rec,parent,prev,kind,message,rest;do 6(split;[assumption|]).
assert(L:YhG bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(YyH bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)mid X).
destruct Old as((_&Active) &_).
destruct(Active child(proj1 Chain))as(prior&Reg&Fl&_);exists prior;exact(conj Reg Fl). }
pose proof(Yay _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep&Bank&Joint).
split.
{ exact(Ygv4 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en(path_mapped _(dec_clock x)_ _ Mx At) (Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same). }
split.
{ pose proof(YgqQ bs pl rows n bo arr tx log buf msg fence first address lo mid ep(path_mapped _(dec_clock x)_ _ Mx At)L Before After Low Addr Epi)as Restore.
exact(Yhg x mid en tx msg(YgP x mid tx msg X) (Yhg mid ep en tx msg Restore(YgP ep en tx msg Same))). }
assert(Selected:Ysr x en child rec parent prev kind message rest).
{ destruct(Y0n start x ep en Bank Test Same H)as(c&r&p&v&tag&m&tail&Target).
pose proof Target as((A&B&Sp) & (_&_&T0&M0) &_).
pose proof Chain as(Ev&Rc&Sc).
rewrite Ev in A;injection A as<-;rewrite Rc in B;injection B as<-.
pose proof(Ymq x child rec _ Sc _ Sp)as Eq;injection Eq as<- <- <-.
destruct Link as(_&_&T1&M1).
rewrite T1 in T0;injection T0 as<-;rewrite M1 in M0;injection M0 as<-;exact Target. }
split;[exact Selected|].
split.
{ exact(YhVn start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en child rec parent prev kind message rest(path_mapped _(dec_clock x)_ _ Mx At) (Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same Selected). }
split.
{ intro Kind.
destruct(Ygv3 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en(path_mapped _(dec_clock x)_ _ Mx At) (Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same)as[(Entry&Live)|(r&Rc&Two)].
{ exact Entry. }
rewrite Cur in Rc;injection Rc as<-;rewrite Tag in Two;exfalso;apply Kind;now injection Two. }
destruct Ready as(_&_&Saved&_).
split;[|exact JointRows].
apply(proj1(Saved rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest) (conj Chain(or_introl eq_refl))))))).
Qed.
End Cleanup.
End Qc6y.
Module Qc6z.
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
Import HostMemory.
Import asm.
Import extra.
Import Qtn QLn QdU Qb3 Qt4 QXe QcM QZ Qaa QaG QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YhVq(before s:state 64 HostMemory.HostMemory)start bs tx msg fence first child rec parent prev message rest:YbX start before ->YkO before s ->YfV before s tx msg ->Ycc before s bs tx msg fence first ->YcD bs tx msg fence first before child ->Yj before child 112=panSem.Word message ->Ysr before s child rec parent prev(n2w 2)message rest ->YcD bs tx msg fence first s child/\Yj s child 112=panSem.Word message/\ Yu8 s child rec.
Proof.
intros Bank Protection Calls Pass Loc Msg Return.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YE in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yj s child i=Yj before child i).
{ intros i Small;unfold Yj;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yy)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia. }
assert(LocS:YcD bs tx msg fence first s child).
{ refine(Yggx bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia. }
assert(ExS:Yu8 s child rec).
{ destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto. }
exact(conj LocS(conj(eq_trans(WordKeep 112 ltac:(lia))Msg)ExS)).
Qed.
End Qc6z.
Module Qc70.
Import QcR QdV.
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
Import HostMemory.
Import asm.
Import extra.
Import QLn Qbgk Q3W QoD Qbjs Qzw Qbge QdU Qb3 Qt4 Qbgd QXe Qbj7 QbgL QcM QZ QT QU Qcw Qr6 Qan QaE QQ QP5 Qa9 Qai QJ Qab Qbv QN QG Qd2 Qjk Qbgj Qc6z.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YhVr(head s z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result:Prop:=let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in exists sn mid u last,reached finish_body s YcA sn/\Yl sn=Yl s/\ Ya sn(strlit "kind")(n2w 2) /\Ya sn(strlit "child")child/\Ya sn(strlit "msg")message/\ evaluate(YcA,sn)=(None,mid) /\ G mid/\mapped mid/\YfV s mid tx msg/\YrN s mid bs tx msg/\ (forall a,w2n rec<=w2n a ->Ygjl child a ->memory mid a=memory s a) /\ (forall name,List.In name[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals mid)name=FLOOKUP(globals s)name) /\ (Yj mid child 160<>panSem.Word(n2w 0) \/ (Yj mid child 160=panSem.Word(n2w 0) /\returned_deposit s sn mid child message/\Live mid/\YCz mid child rec bs tx msg/\ YFz s mid bs tx msg fence first)) /\ reached finish_body s Yef u/\ Ya u(strlit "child")child/\Ya u(strlit "kind")(n2w 2) /\Ya u(strlit "msg")message/\ Yl u=Yl(YfL mid parent prev) /\ evaluate(Yef,u)=(Some result,last) /\Yl last=Yl z/\ Ya u(strlit "child_mark")(Y8(memory s)rec 48) /\ Ya u(strlit "child_mem_mark")(Y8(memory s)rec 56) /\ YJm s u parent prev bs tx msg fence first.
Theorem YhVs input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->YbX start before ->YkO before s ->YfV before s tx msg ->Ycc before s bs tx msg fence first ->YcD bs tx msg fence first before child ->Yj before child 112=panSem.Word message ->YDw bs pl rows n bo arr tx log buf msg fence first s ->Ysr before s child rec parent prev(n2w 2)message rest ->mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->evaluate(finish_body,s)=(Some result,z) ->YhVr head s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Msg Parked Return M Gs Ls Fit Low Addr Flow Run.
destruct(classic(YRD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result))as[Normal|Failed].
2:{ destruct(YgkA head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run)as(en&mid&Site&Frame&Kind&Ch&Ms&Pre&_&_&Next).
destruct(Next Failed)as(Gm& (High&Keys) &Records&Flag&Pres&Replay&u&last&Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
exists en,mid,u,last;do 6(split;[assumption|]).
refine(conj Gm(conj(YI _ _ _ _ Pre Me) (conj(Yhg s en mid tx msg(YgP s en tx msg Frame)Records) (conj(YAO s en mid bs tx msg(YzK s en bs tx msg Frame)Replay) (conj _(conj _(conj(or_introl Flag)Rest))))))).
- intros q I Away;rewrite<- (f_equal memory Frame:memory en=memory s).
destruct Return as(_&_&_&_&Bottom&_);exact(High q ltac:(lia)Away).
- intros key I;rewrite(Keys key I),(f_equal globals Frame:globals en=globals s);reflexivity. }
destruct(YhVq before s start bs tx msg fence first child rec parent prev message rest Bank Protection Calls Pass Loc Msg Return)as(LocS&MatchS&ExS).
destruct(YgqN input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS MatchS ExS Parked Return Normal)as(mid&u&last& (sn&Site&Frame&Kind&Ch&Ms&Pre&Ret) &Kept&Dom&Grow&Gm&Lm&Cm&Zero&Mm&Records&Replay&Upper&Globals&Rest).
exists sn,mid,u,last;do 6(split;[assumption|]).
exact(conj Gm(conj Mm(conj Records(conj Replay(conj Upper(conj Globals(conj(or_intror(conj Zero(conj Ret(conj Lm(conj Cm Kept)))))Rest))))))).
Qed.
End Qc70.
Module Qc71.
Import alignment.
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
Import QcC Qb4n QbWZ QbxP QbSK QFt QbWW Qat QbQy Qao QfI QaG QaE QxQ QN Qar Qds Qae Qbs Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhVt(en u:state 64 F)ev rec:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->YE en ev ->YE u ev ->YcC u ev rec ->memaddrs u=memaddrs en ->be u=be en -> (forall k,List.In k storage_keys ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) -> (forall p,w2n p+8<=scratchStart ->memory u p=memory en p) -> (forall p,YQz ev rec p ->memory u p=memory en p) ->Good en ->Good u.
Proof.
intros Before After Fr A Ev Packet D B0 Keep Words Band((Logs&Active) &Clear&Capacity).
destruct(YhGS en u ev rec Fr Packet Band)as(Alloc&Header).
assert(J:forall k,List.In k rollback_counter_keys ->FLOOKUP(globals u)k=FLOOKUP(globals en)k)by(intros k I;apply Keep;right;apply in_or_app;now right).
assert(Keys:forall k,List.In k YmO ->FLOOKUP(globals u)k=FLOOKUP(globals en)k)by(intros k I;apply Keep;right;apply in_or_app;now left).
assert(HeapStep:forall hp,Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->table_heap_frame en u hp hp).
{ intros hp H Al Max;constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B0|].
intros;apply Words;change(w2n hp<=scratchStart)in Max;lia. }
assert(Id:forall e,YE u e ->e=ev).
{ intros e Ae;change(YE u ev)in Ev;unfold YE in Ae,Ev;rewrite Ev in Ae;now injection Ae. }
split;[split|split].
- intros e Ae;rewrite(Id e Ae);intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1&H2&H3).
destruct(Logs ev A v d c H1 H2 H3 Small Heap)as(Floor&owns&R&Has).
split;[exact Floor|exists owns;split;[|exact Has]].
pose proof R as(hp&_&_&_&H&Al&Max&_).
exact(YtW en u bs tx msg fence first owns hp hp R(HeapStep hp H Al Max)).
- intros e Ae;rewrite(Id e Ae).
destruct(YMC en en ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo(Active ev A))as(L&Rows&Sep).
refine(Y5U u ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L _ _).
+pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&Al&Max&_) &_) &_).
exact(Yxr en u hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows(HeapStep hp H Al Max)J Before After).
+intros r I b len c k Hit;exact(Sep r I b len c k(Alloc b len Hit)).
- intros e Ae;rewrite(Id e Ae);intros(ws&item&b&len&c&k& (hp&H&Al&Max&Low&R) &Hit&Rest).
apply(Clear ev A);exists ws,item,b,len,c,k;refine(conj _(conj(Alloc b len Hit)Rest)).
exists hp;split;[unfold Yn in H;rewrite Keys in H by(cbn;tauto);exact H|].
refine(conj Al(conj Max(conj Low(YiR u en hp hp ws item R(N.le_refl _)_(eq_sym D) (eq_sym B0)_)))).
+symmetry;apply Keep;now left.
+intros b0 n0 p Seg Fit;symmetry;apply Words.
pose proof(YlB u hp ws item Low R b0 n0 Seg)as(_&_&End).
unfold YA in Fit;change(w2n hp<=scratchStart)in Max;lia.
- intros e Ae;rewrite(Id e Ae);intros v d S0 Data Size.
destruct(Header v d 1 S0 Data Size)as(H1&H2&H3);exact(Capacity ev A v d H1 H2 H3).
Qed.
End CatchPacket.
End Qc71.
Module Qc72.
Import asm.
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
Import QbWZ QbxP Qc71 QbWW Qa2 Qye Qaa Qao Qcd QfI Qbz QaG QaE QQ QJ QN Qco.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Ys8)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yjx)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_writes_checked:Yqk Yjx=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhVu(s t:state 64 F) (ev rec:word 64)r:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YE t ev ->YcC t ev rec ->evaluate(Yjx,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Et Packet Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yfs Yjx s a).
{ destruct Yax7 as(Calls&Glob&Body).
apply(YCR _ _ _ _ _ _(proj1 M)Ev(YzP _ _ Glob)(Yw9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhB Yjx s a(proj1 M)Safe(Yjx,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbP _ _(YbL _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
refine(YhVt bs pl rows n bo arr tx log buf address msg fence first lo s t ev rec Before After Fe Ev Et Packet Dom Be Keys _ _ Gi).
- intros;apply HK;lia.
- intros p H;apply HK;unfold YQz in H;lia.
Qed.
End CatchPacket.
End Qc72.
Module Qc73.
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
Import Qbm7 Qc72 QbWZ Qzw QC8 QA9 Qag Qcl Qcw Qr6 Qye QfI QaG QaE QKU QQ QbF Qab QN QcE.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBB bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcw.finish_body).
Lemma YhVv u last result parent prev:mapped u ->YE u parent ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord prev) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yef,u)=(Some result,last) ->~Good last -> (forall rv,result=panSem.Return rv ->exists y,Boundary y/\Yl y=Yl last) ->exists v o,evaluate(Yjz,u)=(o,v) /\~Good v/\ ((o=None/\evaluate(Yjx,v)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (o=Some result/\v=last/\exists exn,result=Exception(strlit "EvmErr")exn)).
Proof.
intros M A Cur Before After Flow Run Bad Packet.
destruct(Yb6B u last _(proj1 M)Run)as(Evr&Cvr).
change(evaluate(Seq Yjz Yjx,u)=(Some result,last))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yjz,u))as[[q|]v]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiI Yjz eq_refl _ _ _ Prefix).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Prefix|split;[exact Bad|]].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- pose proof(YI _ _ _ _ Prefix M)as Mv.
destruct Flow as[(rv& ->)|(exn& ->)].
2:{ exfalso;exact(Yni Yjx ltac:(unfold Ym5;cbn[List.In];tauto)v last exn(proj1 Mv)Run). }
destruct(Packet rv eq_refl)as(y& (((((e&r&tail&root&stack&Live&Nest&Spill&_) &Inv) &_) &_) &_) &Y).
pose proof(proj1 Live)as(Act&Rc&_);unfold YE in Act.
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Evr in Act.
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Cvr,Cur in Rc;injection Rc as<-.
unfold YE in A;rewrite A in Act;injection Act as<-.
destruct(YaM _ _ _ Nest)as((Fr&_) &_).
pose proof(proj1 Live)as(Ay&Cy&_).
destruct(Inv parent prev tail(conj Ay(conj Cy Spill)))as((l&_& (Fy&_) &_) &_).
assert(Full:YcC last parent prev)by(change(YcC(Yl last)parent prev);rewrite<-Y;exact Fy).
assert(Ev:YE v parent).
{ unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(Yjz,u)(proj1 M)dispatch_before_release_check None v Prefix);exact A. }
assert(Et:YE last parent)by(unfold YE;rewrite Evr;exact A).
exists v,None;split;[exact Prefix|split].
+intro Ok;apply Bad;exact(YhVu bs pl rows n bo arr tx log buf address msg fence first lo Before After v last parent prev _ Mv Fr Ev Et Full Run Ok).
+left;split;[reflexivity|split;[exact Run|now exists rv]].
Qed.
End Cleanup.
End Qc73.
Module Qc74.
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
Import Qc73 Qbm7 Qbx9 QbWa QbWZ QbxP Qzw QbxQ QbxT QC8 QZ Qag QU QXn Qcl Qcw Qr6 Qye Qcd Qbz QaG QaE QKU QQ QbF Quz QJ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBB bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcw.finish_body).
Local Example release_writes_checked:Yqk Yjx=true.
Proof. vm_compute;reflexivity. Qed.
Definition YhVw en s child parent prev:Prop:=exists p x v o,Yl x=Yl s/\Ya x(strlit "child")child/\ ((Yj s child 160<>panSem.Word(n2w 0) /\p=Yke) \/ (Yj s child 160=panSem.Word(n2w 0) /\p=YAi)) /\ reached body en p x/\evaluate(p,x)=(o,v) /\ (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) /\ ~Good v/\return_view v parent prev.
Lemma YhVx en s last result parent prev child empty:mapped s ->YE s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached body en Yef s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yef,s)=(Some result,last) ->~Good last -> (forall rv,result=panSem.Return rv ->exists y,Boundary y/\Yl y=Yl last) ->return_view last parent prev ->YhVw en s child parent prev.
Proof.
intros M A Cur K Child Empty At Before After Result Dispatch Bad Packet View.
destruct(YhVv start bs pl rows n bo arr tx log buf msg fence first packet address s last result parent prev M A Cur Before After Result Dispatch Bad Packet)as(t&r&Run&Lost&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
destruct(YhFy body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
exists p,(set_var(strlit "empty")(ValWord empty)s),v,r.
refine(conj eq_refl(conj C(conj CasesP(conj Site(conj Arm(conj Flow(conj _ _))))))).
- intro Ok;apply Lost;exact(Ywm bs pl rows n bo arr tx log buf address msg fence first lo v t Frame Ok).
- refine(YhGa v last parent prev _ View).
intros q Obs;rewrite<-(f_equal(@memory 64 _)Frame:memory t=memory v).
destruct Cases as[(-> &Release&rv&Return)|(_& -> &_)];[|reflexivity].
destruct(Packet rv Return)as(y& (((((e&rec&tail&root&stack&Live&Nest&_) &_) &_) &_) &_) &Y).
pose proof(proj1 Live)as(Act&_);unfold YE in Act,A.
destruct(Yb6B s last _(proj1 M)Dispatch)as(Evr&_).
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Evr,A in Act;injection Act as<-.
destruct(YaM _ _ _ Nest)as(((_&Roof&_) &_) &_).
change scratchEnd with 2965299200 in Roof.
assert(Ev:YE t parent).
{ unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(Yjz,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(YI _ _ _ _ Run M)as Mt.
refine(YhB Yjx t q(proj1 Mt)_(Yjx,t)(reached_root _ _)release_writes_checked _ last Release).
destruct Yax7 as(Calls&Glob&Checked).
apply(YCR _ _ _ _ _ _(proj1 Mt)Ev(YzP _ _ Glob)(Yw9 _ _ Calls)Checked).
intros i[<-|[]]Eq.
unfold YhGT,YQz in Obs;rewrite Eq,(proj1 WORD_ADD_0)in Obs;lia.
Qed.
End Cleanup.
End Qc74.
Module Qc75.
Import asm.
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
Import QbWZ QbxP Qc71 QbWW Qa2 Qye Qaa Qao Qcd QfI Qbz QaG QaE QQ QJ QN QSd Qco.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Ys8)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Yjx)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_writes_checked:Yqk Yjx=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YhVy(x s t:state 64 F) (ev rec:word 64)r:mapped x ->YH ev ->YE x ev ->YE s ev ->YE t ev ->YcC t ev rec ->w2n rec+104<=w2n ev ->YxJ x scratchStart(w2n rec) ->evaluate(Ys8,x)=(None,s) ->evaluate(Yjx,s)=(r,t) ->Good x ->Good t.
Proof.
intros Mx Fe Ex Ev Et Packet Gap Range Copy Run Gi.
pose proof(YI _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Yddk x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yfs Yjx s a).
{ destruct Yax7 as(Calls&Glob&Body).
apply(YCR _ _ _ _ _ _(proj1 M)Ev(YzP _ _ Glob)(Yw9 _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhB Yjx s a(proj1 M)Safe(Yjx,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbP _ _(YbL _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
refine(YhVt bs pl rows n bo arr tx log buf address msg fence first lo x t ev rec Before After Fe Ex Et Packet(eq_trans Dom Dx) (eq_trans Be Bx)_ _ _ Gi).
- intros k I;rewrite Keys by exact I.
exact(YbP _ _(YbL _ 8)_((proj1(forallb_forall _ _))copy_registered _ I)x s _(proj1 Mx)Copy).
- intros;rewrite HK by lia;apply K;now left.
- intros p H;unfold YQz in H;rewrite HK by lia;apply K;right;lia.
Qed.
End CatchPacket.
End Qc75.
Module Qc76.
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
Import Qc73 Qbm7 Qc75 QbWZ Qzw QC8 QA9 Qag QU Qcw Qr6 Qye Ql8 QfI QaE QKU QQ Qzs QbF Quz QJ Qab QN QBl QSd QbxT Qbxv Qcl QaG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBB bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcw.finish_body).
Definition YhVz en s parent(prev:word 64):Prop:=exists p u o,(p=Yke \/p=YlQ) /\reached body en p s/\ evaluate(p,s)=(o,u) /\(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) /\ ((~Good u/\return_view u parent prev) \/ (o=None/\~YxJ u scratchStart(w2n prev))).
Lemma YhW0 en s last result parent prev kind:mapped s ->YE s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached body en Yef s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yef,s)=(Some result,last) ->~Good last -> (forall rv,result=panSem.Return rv ->exists y,Boundary y/\Yl y=Yl last) ->return_view last parent prev ->YhVz en s parent prev.
Proof.
intros M A Cur K NC At Before After Result Dispatch Bad Packet View.
destruct(YhVv start bs pl rows n bo arr tx log buf msg fence first packet address s last result parent prev M A Cur Before After Result Dispatch Bad Packet)as(t&r&Run&Lost&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold Yjz in Run;apply(Yawy _ _ _ _ _ _ G)in Run.
pose proof(YbNZ _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) -> ((~Good u/\return_view u parent prev) \/ (o=None/\~YxJ u scratchStart(w2n prev))) ->YhVz en s parent prev).
{ intros u o Pick OK Fail;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists Yke,u,o;exact(conj(or_introl eq_refl)(conj Arm(conj Pick(conj OK Fail)))).
- exists YlQ,u,o;exact(conj(or_intror eq_refl)(conj Arm(conj Pick(conj OK Fail)))). }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
exact(Transfer u(Some q)Pick Flow(or_introl(conj Lost View))).
- refine(Transfer u None Pick(or_introl eq_refl)_).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(Yni Ys8 ltac:(unfold Ym5;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_&Release&rv& ->)|(E&_)];[|discriminate E].
destruct(classic(YxJ u scratchStart(w2n prev)))as[Range|No];[|right;auto].
destruct(Yb6B s last _(proj1 M)Dispatch)as(Evr&Cvr).
destruct(Packet rv eq_refl)as(y& (((((e&r&tail&root&stack&Live&Nest&Spill&_) &Inv) &_) &_) &_) &Y).
pose proof(proj1 Live)as(Act&Rc&_);unfold YE in Act.
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Evr in Act.
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Cvr,Cur in Rc;injection Rc as<-.
unfold YE in A;rewrite A in Act;injection Act as<-.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(Ay&Cy&_).
destruct(Inv parent prev tail(conj Ay(conj Cy Spill)))as((l&_& (Fy&_) &_) &_).
assert(Full:YcC last parent prev)by(change(YcC(Yl last)parent prev);rewrite<-Y;exact Fy).
assert(Ev:YE t parent).
{ unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(Yjz,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
assert(Et:YE last parent)by(unfold YE;rewrite Evr;exact A).
assert(Eu:YE u parent).
{ unfold YE;rewrite(Yap _ _(proj1 active_writer_table)(choice,s)(proj1 M)ltac:(vm_compute;reflexivity)None u Pick);exact A. }
left;split.
2:{ refine(YhGa u last parent prev _ View).
exact(YhHM u t last parent prev _(YI _ _ _ _ Pick M)Fr Ev Gap Range Run Release). }
intro Ok;apply Bad.
exact(YhVy bs pl rows n bo arr tx log buf address msg fence first lo Before After u t last parent prev _(YI _ _ _ _ Pick M)Fr Eu Ev Et Full Gap Range Run Release Ok).
Qed.
End Cleanup.
End Qc76.
Module Qc77.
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
Import QbWY QbRd Qat QZ QbQy Qc1 QaG QP5 Qab QnA QN Qds.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YhW1 {F}(s u:state 64 F)child rec parent previous kind message bs pl rows n bo arr tx log buf address msg fence first lo:Yg7s bs pl rows n bo arr tx log buf msg fence first s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjd s rec parent previous kind message ->YE s child ->YE u parent ->Yl u=Yl(YfL s parent previous) ->packet_live u u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&Old)Cur(Pa&Pr&Ki&Ms)Act New Frame Safe.
pose proof Stack as(Ev&Rc&_);unfold YE in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Unique:forall e,YE u e ->e=parent).
{ intros e H;unfold YE in H,New;rewrite New in H;now injection H. }
split;intros e E;rewrite(Unique e E);[|exact Safe].
intros l data cap Slot Data Cap Small Cold.
unfold Yj in Slot,Data,Cap;rewrite Mem in Slot,Data,Cap.
destruct(Old l data cap Slot Data Cap Small Cold)as(Fit&owns&Rt&O).
split;[exact Fit|exists owns;split;[|exact O]].
apply(Yjg s u bs tx msg fence first owns Rt Dom(f_equal(@be 64 F)Frame)).
- intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfL s parent previous)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold YmO in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity.
- intros;now rewrite Mem.
Qed.
End Qc77.
Module Qc78.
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
Import Qbm7 QbWZ Qzw QbRd Qt4 Qbxh QbmL QbxT Q9c Q95 QbW Qat QZ QU Qye Qc1 QfI QbR QaG QbI Qql QaE QQ QK4 QP5 Qzs Quz QXV Qab QrL QeK QN Qds QdY Qbxi QC8 QbWW QbWY QbWX Qbxl QbOZ Qbxn QbxR Qbxa Qae Qbm8 QcC.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhW2(start:S)kb(u:S)parent previous:Prop:=storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\ YcC u parent previous/\ (YgKr u parent msg \/ ~Yfyb u).
Theorem YhW3(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop kb:let builder:=BuilderKeyBuffer buf in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YBB bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaI x child rec((parent,previous)::rest) ->YkO x s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Yg7s bs pl rows n bo arr tx log buf msg fence first s ->YE s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjd s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yl u=Yl(YfL s parent previous) ->Ya u(strlit "child")child -> (p=Yke \/p=YlQ) ->evaluate(p,u)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent previous ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo -> ~Good v ->(exists ws item,Yaz x ws item/\Yaz s ws item) ->YKe x parent msg/\YhW2 start kb u parent previous.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&_)Act Cur(Pa&Pr&Ki&Ms)Ahead Pl Bo Frame Ch Which Arm Flow ViewEnd Layout Active Lost Caches.
pose proof Stack as(Ev&Rc&_);unfold YE in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yaf true::Yi7) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfL s parent previous)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yi7,YmO in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply YvS;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yer u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YRH s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yad u parent).
{ apply(Yjm s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfL s parent previous));unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGM;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcC u parent previous).
{ apply(Yoi s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvf u parent fence)by(unfold Yvf,Yj;rewrite Mem;exact Floor).
pose proof(Ygv8 start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yj u parent 216=Word(n2w 0))by(unfold Yj;rewrite Mem;exact(proj1 SO)).
pose proof(YgKk start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s u parent previous Frame Layout)as Lu.
enough(BadStart:YgKr u parent msg \/ ~Yfyb u).
{ exact(conj(Yguj x s u parent previous msg Prot Frame Caches(proj1(proj1 Iu))Fr Pu BadStart) (conj Lu(conj Pu BadStart))). }
destruct(classic(YgKr u parent msg))as[Conflict|Clear];[now left|right].
destruct(classic(Yfyb u))as[Capacity|Small];[exfalso|exact Small].
assert(Gu0:Good u).
{ refine(conj Active(conj _ Capacity)).
intros ev E;pose proof(proj1(proj1 Iu))as A;unfold YE in E,A.
rewrite A in E;injection E as<-;exact Clear. }
destruct Which as[->| ->].
- destruct(Ygv9 s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
destruct(YhH0 start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s u a c child parent Joint Act Mu Ch Fr(proj1(proj1 Ic))View Lu Roll Account)as(La&Lc).
exfalso;apply Lost.
pose proof(YhH5 start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s u a c child parent previous Joint Act Mu Ch Fr Low Gap Parent Iu Bu Zero Pu View Lu La Roll Account Gu0)as Ok.
destruct Lc as(ws&item&L&_&_&_&_& (Cache&_) &_).
exact(YhGz c v YA1 parent previous o bs pl rows n bo arr tx log buf address msg fence first lo Before After(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd(ex_intro _ ws(ex_intro _ item Cache))Ok).
- destruct(YgvA head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
destruct(YhH1 start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u c child parent previous Mu Fr Above Ch Iu Cu Pu(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Active Lu Succ)as[Lc|Conflict];[|contradiction].
assert(Bad:~Good c).
{ intro Ok;apply Lost.
destruct Lc as(ws&item&L&_&_&_&_& (Cache&_) &_).
exact(YhGz c v YuQ parent previous o bs pl rows n bo arr tx log buf address msg fence first lo Before After(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd(ex_intro _ ws(ex_intro _ item Cache))Ok). }
destruct(YhH8 start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Mu Fr Above Ch Iu Cu Pu(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Lu Succ(proj1(proj1 Ic))Gu0 Bad)as(hp&Hhp&Missing).
apply Missing.
refine(YhGW u c hp child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVC s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ Capacity Hhp _).
destruct(proj1(proj1(proj2 Iu)))as(h&_&_&_&Ptr&Al&Max&_).
unfold Yn in Hhp,Ptr;rewrite Hhp in Ptr;injection Ptr as<-.
exact(YhGl u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch Hhp Max Al Pu Succ).
Qed.
End Return.
End Qc78.
Module Qc79.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSc QbiT QOG Qbbk Qbbp QC8 QbmA Qbmi QOr QlQ Qfb QaF Qcn FrameIterationWork QbU QaG QU6 QwR QQ QbF Qbd QaA Qb9 QCI Qlk QJ Qab Qaj Q3U QY QN Q8S QG Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhW4 input ctxt s0 clock0(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock clock0 s0 in let s:=dec_clock x in reached QG.entry_call start YR s ->mapped x ->Yv6 start x bs tx msg fence first ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->evaluate(YR,s)=(None,t) ->source_work YF YR s=Some k ->Yyi t r p ->YYS x t pl bs msg r p ->YrY s t k Ygo7.
Proof.
intros D start s At M(((ev&rec&tail&root&stack&Live&Nest&Spill&_) &_) &_) (ws&item&_&_&_&_&Loc& (Cache&_) &_)Run Work Edge Bad.
pose proof(proj1 Live)as(Ev&Cur&_).
pose proof Cache as(hp&H&A&Max&_).
destruct(classic(YbE s t k))as[Finish|Go];[now left|right].
destruct(YlL s t k(proj1 M)Run Work)as[Finish|(pc&u&op&j&Pc&Fetch&Call&Grade&End&Cost)];[contradiction|].
set(en:=Ybg(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj(Yka YR s s t k pc(proj1 M)(reached_root _ _)Run Work Go Pc) (conj Call(conj End _))))).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS x ev rec Live)as Low.
assert(Fail:Ye5 en op ->YdL en u ev rec ->False).
{ intros Price Bank.
assert(Bt:YdL x t ev rec).
{ refine(Ysc x u t ev rec _ Bank).
change(Qaj.Yx(Yl t)=Qaj.Yx(Yl u));now rewrite End. }
refine(Ygvl x t ev rec tail root stack r p pl bs msg(conj Ev(conj Cur Spill))Nest(proj1(proj1 Bt))(proj2 Bt)_ Edge Bad).
change(cache_step x(Yl t)pl bs msg);rewrite End.
exact(Ygvm en u ev rec hp ws item pl bs msg op Cache Loc H Price Fetch M Fr Low Gap(proj1 Live)Call). }
assert(No:~(w2n op=53 \/exists c,w2n op=YGu c)).
{ intro Test.
assert(Price:Ye5 en op)by(left;right;right;right;destruct Test as[Hit|Hit];[now left|right;now left]).
apply(Fail Price).
change(eval en Yar=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Test as[Data|(c&Jump)].
- rewrite Data in Fetch.
exact(YfKN input ctxt s0 clock0 en u ev rec D(reached_trans _ _ _ _ _ _ At(Yka YR s s t k pc(proj1 M)(reached_root _ _)Run Work Go Pc))Fetch M Fr Gap Live Call).
- rewrite Jump in Fetch;exact(YfJO c en u ev rec Fetch M Fr Gap Live Call). }
split.
- destruct(YqV(w2n op))eqn:C;[|exact(YgBE op C)].
exfalso;apply(Fail(or_introl(YfKQ op C))).
exact(Ye1V en u ev rec hp(w2n op)C Fetch M Fr Low Gap H Max Live Call).
- split.
+intro E;exact(Fail(or_intror(or_introl E))(Yfdw en u ev rec op E Fetch M Fr Gap Live Call)).
+split.
2:{ exact(conj(fun E=>No(or_introl E))(conj(fun E=>No(or_intror(ex_intro _ false E)))(fun E=>No(or_intror(ex_intro _ true E))))). }
intro Short;apply(Fail(or_intror(or_intror Short))).
destruct Short as(other&Active&Test);unfold YE in Active;change(YE x other)in Active.
unfold YE in Active,Ev;rewrite Ev in Active;injection Active as<-.
exact(Yg1p en u ev rec op M Fr Gap Live Test Fetch Call).
Qed.
End Qc79.
Module Qc7A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QyS QhU QbiT QbiU QbiX Qfk Qnf QbRt Qbbk Qbbp QC8 QbWV Qbmn QbmA Qbmi QcM Qag QZy QlQ Qfb QaF FrameIterationWork QbU QaG QaE QQ QWk QmL QbF Qbd Qir QJ Qab Qaj QY QN QG Qae QUS Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhW5 input ctxt s0 k(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped x ->reached QG.entry_call start YR(dec_clock x) ->FLOOKUP(globals x)Yeo=Some(ValWord kb) ->Y7 x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n pl+64<=w2n bs ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yyi t r p ->YYS x t pl bs msg r p ->YrY(dec_clock x)t j Ygo9 ->YrY(dec_clock x)t j YgoI.
Proof.
intros D start M At Key Arena Before After PL((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &_) &_) &Pre&_)BufHead Layout Edge Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybg(YaX(dec_clock x))pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj(conj Other _)_)))))).
all:pose proof(proj1 Live)as(Ev&Cur&_);destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_);pose proof(YcS x ev rec Live)as Low;pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit;change(eval en Yar=Some(ValWord(n2w(w2n op))))in Fetch;intro Test.
all:assert(Fail:YdL en u ev rec ->cache_step en u pl bs msg ->False)by(intros Bank Keep;assert(Bt:YdL x t ev rec)by(refine(Ysc x u t ev rec _ Bank);change(Yx(Yl t)=Yx(Yl u));now rewrite End);refine(Ygvl x t ev rec tail root stack r p pl bs msg(conj Ev(conj Cur Spill))Nest(proj1(proj1 Bt))(proj2 Bt)_ Edge Bad);change(cache_step x(Yl t)pl bs msg);rewrite End;exact Keep).
- destruct(YgoB input ctxt s0 k en u ev rec(w2n op)bs pl rows n bo arr tx log buf address msg fence first lo kb D Hit Test Fetch M Fr Gap Live(owned_packet_frame x en _ _ _ _ _ eq_refl Pre) (YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)Key Call)as(ws&item&Cache&Late).
apply Fail.
+destruct Test as[E|E];rewrite E in Fetch.
*exact(YUT input ctxt s0 k en u ev rec(n2w 64)D Hit ltac:(vm_compute;reflexivity)Fetch M Fr Gap Live Call).
*exact(YfS0 input ctxt s0 k en u ev rec D Hit Fetch M Fr Gap Live Call).
+destruct Layout as(w&q&_&_&_&_&Loc& (Old&_) &_).
destruct(live_cache_unique en ws item w q Cache Old)as(-> & ->).
pose proof Cache as(h&H&_).
exists h,ws,item,item;split;[exact H|split;[exact Cache|split;[exact Loc|split;[intros X Away _;exact Away|exact Late]]]].
- destruct BufHead as(e&a0&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YE in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
destruct Pre as(_& (_&_&_&_&_&_&_&BT&TF&FM&_) &_).
destruct Layout as(ws&item&_&_&PW&_&Loc& (Cache&_) &_).
pose proof Cache as(hp&H&_).
pose proof Hit as HitSite;clear Hit.
assert(Facts:YdL en u ev rec/\ (forall key,List.In key[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)key=FLOOKUP(globals en)key) /\ forall a,w2n a+8<=scratchStart ->memory u a=memory en a).
{ destruct Test as[Hit|(rev&Hit)];rewrite Hit in Fetch.
- exact(conj(YfLC en u ev rec Fetch M Fr Gap Live Buf Arena Call) (proj2(YfLc en u ev rec Fetch M Fr Low Gap(proj1 Live)Buf Arena Call))).
- exact(conj(YfN9 input ctxt s0 k en u rev ev rec D HitSite Fetch M Fr Gap Live Buf Arena Call) (proj2(YfN7 input ctxt s0 k en u rev ev rec D HitSite Fetch M Fr Low Gap Live Buf Arena Call))). }
destruct Facts as(Bank&Keys&Keep).
apply(Fail Bank).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
refine(Ygw4 en u hp ws item pl bs msg ltac:(lia)ltac:(lia)Cache Loc H _ _ Dom Be _).
+unfold Yn;rewrite Keys by(cbn;tauto);exact H.
+exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,en) (proj1 M)eq_refl _ _ Call).
+intros a _;apply Keep.
Qed.
End Qc7A.
Module Qc7B.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QhU QbiX QbiY QgG QeD Qnf Qbbk Qbgq Qbbp QC8 Qbmn QbmA Qbmi QcM Qag Qaw QlQ Qfb Qan QaF FrameIterationWork QbU QaG Qm8 QQ QbF Qbd QJ Qab Qaj QY QN QG Qae Qas.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhW6 input ctxt s0 k(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->mapped x ->reached QG.entry_call start YR(dec_clock x) ->Y7 x ->Yli x ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yyi t r p ->YYS x t pl bs msg r p ->YrY(dec_clock x)t j YgoI ->YrY(dec_clock x)t j YgoK.
Proof.
intros D start M Mx At Arena Meter Sponge PL((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &_) &_) &Pre&_)BufHead(ws&item&_&_&PW&_&Loc& (Cache&_) &_)Edge Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybg(YaX(dec_clock x))pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
destruct(classic(Ym8 en(w2n op)))as[Test|No].
2:{ destruct(YgDa en(w2n op)No(YgoL _ _ Other))as[In|(_&Fail)];[exact In|].
exfalso;exact(proj2(proj2(Yry x en Meter eq_refl))_ Fail). }
exfalso.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS x ev rec Live)as Low.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit.
destruct BufHead as(e&r0&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YE in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval en Yar=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Pre as(_& (_&_&_&_&_&_&_&BT&TF&FM&_) &_).
pose proof Cache as(hp&H&_&Max&_).
pose proof(YT4 start en M(Yab guestAst _ s0 D)Hit)as KR.
destruct(YgDX input ctxt s0 k en u(w2n op)ev rec hp D Hit Test KR Mx Arena Live Buf Fetch Fr Low Gap H Max Call)as(_&Keys&Keep).
destruct(Ygkb input ctxt s0 k en u(w2n op)ev rec D Hit Test(proj2 Other)KR Mx Arena Live Buf Fetch Fr Low Gap Call)as(Bank&_).
assert(Bt:YdL x t ev rec).
{ refine(Ysc x u t ev rec _ Bank).
change(Yx(Yl t)=Yx(Yl u));now rewrite End. }
refine(Ygvl x t ev rec tail root stack r p pl bs msg(conj Ev(conj Cur Spill))Nest(proj1(proj1 Bt))(proj2 Bt)_ Edge Bad).
change(cache_step x(Yl t)pl bs msg);rewrite End.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
refine(Ygw3 en u hp ws item pl bs msg ltac:(lia)ltac:(lia)Cache Loc H _ _ Dom Be _).
- unfold Yn;rewrite Keys by(cbn;tauto);exact H.
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,en) (proj1 Mx)eq_refl _ _ Call).
- intros a A Bound;apply Keep;lia.
Qed.
End Qc7B.
Module Qc7C.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy Qlt Qfk QeD Qy7 QbRx Qnf QbYc Qbbk QbgW Qbig Qbdi Qbbp Qbii Qbh2 QC8 QbWV Qbmj QbmA Qbmi QbmC QcM Qat QZ QT Qaw QZy QlQ Qcq QaF Qaa FrameIterationWork QaG Qah QaE Qn2 QQ Qbd Qwk Qai QJ Qab QY QN QG QdS.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhW7 input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yem s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock sys ->w2n log+YP<=w2n tx ->Yb6 s tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->Ygvn s t pl bs msg.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YE in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yab guestAst _ s0 D)as Base.
assert(Align:Yh4 s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yzc in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybs s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->YdL s t ev rec/\Yfk s t bs tx msg fence first/\Yj t rec i=Yj s rec i).
{ intros i Choice;destruct(YA9 ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YUx ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(Ygl0 input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand(YK2 s ev rec a _ Slot(conj Live eq_refl))). }
destruct(Watch 72(or_introl eq_refl))as((Xt&Obs) &_).
intros q v Edge.
refine(Ygvl s t ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N(proj1 Xt)Obs _ Edge).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(O:Yep s ev(ev+n2w 88)%w)by(left;exists tab;split;[exact Name|now left]).
destruct(YFq s root stack ev rec tail l hp N X Hp Hi _ O ltac:(rewrite Off by lia;lia))as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:(ev+n2w 88)%w<>(ev+n2w 32)%w/\(ev+n2w 88)%w<>(ev+n2w 40)%w).
{ split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
destruct(Yguq input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb _ D M Base Root Site Cut U P After Fr Gap Lo(proj1 Live)Fields Key Kpl PL Layout Fetch Call(conj Cls(conj Unt(conj Rx Skip)))Hand Cell)as((ws&item&Old&Late) &_).
destruct Layout as(w&z&_&_&_&_&Loc& (Cache&_) &_).
destruct(live_cache_unique s ws item w z Old Cache)as(-> & ->).
exists hp,ws,item,item;split;[exact Hp|split;[exact Old|split;[exact Loc|split;[intros Z Away _;exact Away|exact Late]]]].
Qed.
Theorem YhW8 input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yb6 s tx ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yli x ->Yyi t r p ->YYS x t pl bs msg r p ->YrY s t j Ygoa ->YrY s t j Ygod.
Proof.
intros s D start main Sys At U P Time Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Edge Bad Pending.
refine(Ygvp x t j pl bs msg r p Ygoa(fun v=>v=93)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhW7 input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D(proj1(Yry x en Fuel Eq))Sys(reached_trans _ _ _ _ _ _ At Site)U P Cut After _ _ Kpl PL(YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call).
- change(Yb6(Yl en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End Qc7C.
Module Qc7D.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlt QLn QC9 Qbbt QbRx Qnf Qbfw Qbk7 Qbbk QbgW Qbik Qbh4 Qbbp Qbii QbbF Qbh7 QC8 QbWV Qbmj QbmA Qbmi QcM Qat QT Qd3 QlQ Qan QaF Qaa FrameIterationWork QaG QyX QaE Qn2 QfJ QsP Qai QJ Qab QY QN QG QdS.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Theorem YhW9 input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb6 s tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->YeW bs tx msg fence first s ->Ygvn s t pl bs msg.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&LiveRows) (((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &_)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
unfold YE in E,Ev;rewrite Ev in E;injection E as Ec;subst c.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(W:forall a,(YUx ev rec a \/YeN ev rec a) ->Ye3 ev rec a ->cellP s ev rec a(memory s a) ->YfV s t tx msg/\YdL s t ev rec/\Yfk s t bs tx msg fence first/\memory t a=memory s a).
{ intros a Clear Hand Cell;destruct TK as[Sep|Resident].
- split.
+refine(proj2(proj1(YgV8 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Root Site U P Time Floor Order N _ Lo J Ix L Fetch Call _(or_introl eq_refl)))).
exists cm,target;exact(conj Ptr(conj Tgt(conj Sep Place))).
+exact(Ygl3 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a D Root Site U P Time Floor Order N Lim Ptr Tgt Sep Lo J Ix L Fetch Call Clear Hand Cell).
- exact(Ygl7 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a D Root Site U P Time Floor Order N Lim Ptr Tgt Resident Fields Lo J Ix L Fetch Call Clear Hand Cell). }
destruct(YkJ s ev rec 112 Fr Gap(proj1 X)eq_refl)as(Cls0&Hand0&Unt0&Rx0&Cell0).
assert(Clear0:YeN ev rec(ev+n2w 112)%w).
{ refine(conj Cls0(conj Unt0(conj Rx0 _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(W _(or_intror Clear0)Hand0 Cell0)as(_& ((Xt&_) &Obs) &_).
pose proof(proj1(Ygqh input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo L0 ws item kb D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo J Ix L Work Prefix LiveRows Fetch Call))as Ct.
intros q v Edge.
refine(Ygvl s t ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N Xt Obs _ Edge).
exists hp,ws,item,item;split;[exact Hp|split;[exact(proj1 Prefix)|split;[exact Loc|split;[intros Z Away _;exact Away|exact(proj1 Ct)]]]].
Qed.
Theorem YhWA input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb6 x tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->YeW bs tx msg fence first x ->Yyi t r p ->YYS x t pl bs msg r p ->YrY s t j Ygod ->YrY s t j saved_self_left.
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Edge Bad Pending.
refine(Ygvp x t j pl bs msg r p Ygod(fun v=>v=71)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhW9 input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor _ Before After(YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Yn6 bs tx msg fence first x en Eq Read)).
change(Yb6(Yl en)tx);rewrite Eq;exact Fields.
Qed.
End Qc7D.
Module Qc7E.
Import Qzw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy QeD Qy7 QbRx Qnf Qzw QbhK Qbfw QbkB Qt4 Qbbk Qbik Qbbp Qbim Qpu QbaU QC8 QbWV Qbmj QbmA Qbmi QcM Qat QT QZy Qan Qy9 Qcq QaF FrameIterationWork QaG QaE Qn2 QQ Qai QJ QY QN QG Qay Qd2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Theorem YhWB input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yem s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygvn s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time(((Bank&Xs) &Chain) &_)Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Target Layout.
destruct Bank as(ev&rec&tail&root&stack&Exec&N&Spill&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yh4 s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzc in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybs s ev 32)A). }
destruct(YFH s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&SlotSafe&Account).
assert(LocalG:Yby s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 Before)(conj(proj1(proj2 Before))(fun _ _=>eq_refl))). }
destruct(Ygqp input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib(ex_intro _ _ Site) (or_intror Early)PL KeyGap After O BA Low Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account Work PW Placed Loc Prefix Sep Rows LocalG Fetch Call)as(_&_&RowsT&Pt&next&Ct&GapT&LocT&Carry).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.
destruct(YgDj input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call)as((Xt&Obs) &_).
intros q v Edge.
refine(Ygvl s t ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N(proj1 Xt)Obs _ Edge).
exists hp,ws,cache,next;exact(conj Hp(conj(proj1 Prefix)(conj Loc(conj(Carry hp Hp)(proj1 Ct))))).
Qed.
Theorem YhWC input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR s ->lower<=clock(snd(evaluate(main,sys))) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yli x ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->G x ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->YeW bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yyi t r p ->YYS x t pl bs msg r p ->YrY s t j saved_self_left ->YrY s t j Ygoi.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib PL B After O BA Low KeyGap Early Before Key Ready Layout Edge Bad Pending.
refine(Ygvp x t j pl bs msg r p saved_self_left(fun v=>v=84)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhWB input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M Base U P Sys(reached_trans _ _ _ _ _ _ At Site)Time(YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep) (proj1(Yry x en Fuel Eq)) (YpD bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)SP Nib PL B After O BA Low KeyGap Early Fetch Call(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before)_(Yn6 bs tx msg fence first x en Eq Ready) (YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)).
rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End Qc7E.
Module Qc7F.
Import QcR QdV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qbhi QbkJ QbkL Qbhn Qbkd Qbkf QbaP QbZn QbWa QbWZ Qbbt QeD Qy7 QbRx Qnf QbWm Qzw QbhK Qbfw QbkM Qt4 QbOa Qbbk Qbbp Qbim Qbio QbZf QbNy QC8 QbWV Qbmj QbmA Qbmi Qr2 QcM Qat QT QZy Qd5 Qan Qy9 QbQy Qnn Qcq QaF Qaa FrameIterationWork QbR QaG QaE Qn2 QQ QbF Qai QJ Qeq QeK QY QN QG Qay Qd2.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhWD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yem s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->Ygg s tx ->Yb1 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yy7 s ev msg bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->Ygvn s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout((Res&Pack) &Clear&Capacity).
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yh4 s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzc in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybs s ev 32)A). }
destruct(YgSz s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix)Target)as(cm&target&Ptr&Cell&SlotSafe&Lookup).
destruct Target as(pm&addr&Ep&Ec&K0&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
destruct(YkJ s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_&_&_&Lev&_).
assert(Off112:YL3 ev(ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YMC s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0&Live0&Safe).
destruct(Yfyy s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:Yhe bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(Ygr9 s bs tx msg fence first ev rec tail C(Res ev E))as RX.
destruct(Ygrh input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target(YcK s ev)items ws cache(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q I=>Safe q(proj2(Both q I)))Off112 ltac:(lia)Lev)as(Stt&_).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Limit&_).
destruct(Ygrj input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache initial(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia)Lev)as(_&_&_&_&_&next&Ct&_&_&Carry).
intros q v Edge.
refine(Ygvl s t ev rec tail root stack q v pl bs msg Chain N Stt _ _ Edge).
2: { exists hp,ws,cache,next;exact(conj Hp(conj(proj1 Prefix)(conj Loc(conj(Carry hp Hp)(proj1 Ct))))). }
intros watch(Obs&Diff).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Bound:w2n rec<=w2n watch/\(w2n watch<w2n ev \/w2n ev+280<=w2n watch)).
{ destruct Obs as[(i&I& ->)|Hi];[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia. }
refine(proj2(YgTs input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target initial ws cache watch D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia)BA ltac:(lia)Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ ltac:(lia) (proj1 Bound) (conj _ Diff))).
all:intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite Off in Eq by lia;lia.
Qed.
Theorem YhWE input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yem s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->Ygg s tx ->Yb1 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Ygmb s ev bs tx msg fence first ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->Ygvn s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout((Res&Pack) &Clear&Capacity).
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YE in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yh4 s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzc in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybs s ev 32)A). }
pose proof Target as(pm0&addr0&P0&C0&K0&Linit).
destruct(YFH s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj(or_intror K0)Linit))))))as(cm&target&Ptr&Cell&SlotSafe&Account).
rewrite Ptr in P0;injection P0 as<-;rewrite Cell in C0;injection C0 as<-.
destruct(YkJ s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_&_&_&Lev&_).
assert(Off112:YL3 ev(ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YMC s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0&Live0&Safe).
destruct(Yfyy s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:Yhe bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(Ygr9 s bs tx msg fence first ev rec tail C(Res ev E))as RX.
destruct(Ygr5 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target(YcK s ev)items ws cache(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q I=>Safe q(proj2(Both q I)))Off112 ltac:(lia)Lev)as(Stt&_).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Limit&_).
destruct(Ygr7 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache initial(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia)Lev)as(_&_&_&_&_&next&Ct&_&_&Carry).
intros q v Edge.
refine(Ygvl s t ev rec tail root stack q v pl bs msg Chain N Stt _ _ Edge).
2: { exists hp,ws,cache,next;exact(conj Hp(conj(proj1 Prefix)(conj Loc(conj(Carry hp Hp)(proj1 Ct))))). }
intros watch(Obs&Diff).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Bound:w2n rec<=w2n watch/\(w2n watch<w2n ev \/w2n ev+280<=w2n watch)).
{ destruct Obs as[(i&I& ->)|Hi];[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia. }
refine(proj2(Ygmq input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target initial ws cache watch D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia)BA ltac:(lia)Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ ltac:(lia) (proj1 Bound) (conj _ Diff))).
all:intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite Off in Eq by lia;lia.
Qed.
Theorem YhWF input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YaI s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yem s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yar=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YeW bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->Ygvn s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Older Above Packet Saved.
pose proof(proj1(proj1 X))as(E&_).
pose proof(proj2(proj2(proj1(proj1 Joint))))as Reads.
destruct(proj1 Saved ev E)as(pm&addr&Ptr&Cell& [K|K] &Place).
- refine(YhWD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key(proj1(proj2 Saved))Reads Older Above Packet _).
exists pm,addr;auto.
- refine(YhWE input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key(proj1(proj2 Saved))Reads Older Above Packet _).
exists pm,addr;auto.
Qed.
Theorem YhWG input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Yj7 x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR s ->lower<=clock(snd(evaluate(main,sys))) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yli x ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->G x ->FLOOKUP(globals s)Yeo=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YfW x bs pl rows n bo arr tx log buf address msg fence first lo ->YeW bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yyi t r p ->YYS x t pl bs msg r p ->YrY s t j Ygoi ->YrY s t j Ygol.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Good Ready Layout Edge Bad Pending.
refine(Ygvp x t j pl bs msg r p Ygoi(fun v=>v=85)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(YtZ start x en Eq Le Bank)Sep)as(((H&Xs) &C) &_).
destruct H as(ev&rec&tail&root&stack&Exec&N&Spill&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(conj Ev(conj Cur Spill))as Chain.
destruct(Xs ev rec tail Chain)as((l&X) &_).
refine(YhWF input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys(reached_trans _ _ _ _ _ _ At Site)Time Chain N X(C ev rec tail Chain) (proj1(Yry x en Fuel Eq)) (YpD bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before)_ Older Above Stop(Yn6 bs tx msg fence first x en Eq Ready) (YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout) (Ywm bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)).
rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End Qc7F.
Module Qc7G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QhU QbTm QcC QbSq QbSt QbWa QbTn QbWY Qfk QbWZ QeD QbRx Qnf Qbbk Qbip Qbbp Qbio QC8 QbWV Qbmj QbmA Qbmi QcM Qat Qag Qet Qcq QaF FrameIterationWork QaG QbI QaE QQ QbF Qbd Qac QJ Qab QY QN QG Qae Qas.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhWH(start x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:let s:=dec_clock x in mapped start ->reached QG.entry_call start YR s ->Y7 x ->YfW x bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yli x ->Yyi t r p ->YYS x t pl bs msg r p ->YrY s t j Ygol ->YrY s t j saved_log_left.
Proof.
intros s M At Ax Good La Before After Sep Bank Fuel Edge Bad Pending.
refine(Ygvp x t j pl bs msg r p Ygol(fun v=>160<=v<=164)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
pose proof(Ywm bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)as Head.
pose proof(YjF start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq La)as Layout.
assert(Arena:Y7 en)by(change(Y7(Yl en));rewrite Eq;exact Ax).
pose proof(proj1(Yry x en Fuel Eq))as Copy.
assert(Ready:YgGT en bs pl rows n bo arr tx log buf address msg fence first lo).
{ destruct(classic(YgGT en bs pl rows n bo arr tx log buf address msg fence first lo))as[Yes|No];[exact Yes|].
exfalso;apply(YgKy en bs pl rows n bo arr tx log buf address msg fence first lo(proj1 Head)(proj1(proj2 Head))).
refine(YgKu start en bs pl rows n bo arr tx log buf address msg fence first lo kb Layout _ No).
intro Scr;apply No;exact(YgGU en bs pl rows n bo arr tx log buf address msg fence first lo Scr). }
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Men.
pose proof(YtZ start x en Eq Le Bank)as Bn.
destruct(YAR start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq Bn Sep)as(((B&Xs) &_) & (P&Rt&_) &_).
destruct B as(ev&rec&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(Buf:Yad en ev).
{ destruct Bn as(e&rr&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YE in E,Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
destruct(Yvr en ev Buf Arena(Copy ev Ev))as(H32&H64&Gas&Align&_).
pose proof(Ybs en ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):YdH en ev)as Al.
destruct(YgCM start en u root stack ev rec tail l(w2n op)_ _ M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St&Obs) &_).
intros q v Park.
refine(Ygvl en u ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N(proj1 St)Obs _ Park).
destruct Layout as(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Rows).
destruct Prefix as(Cache&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep0).
pose proof X as(_& (Act&_) &_&L88).
pose proof(YgGQ en ev rec l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ws item Act L88 Ev(proj1 Ready)Cache Lay)as Storage.
destruct(Y7R start en u root stack ev rec tail l(w2n op)_ _ hp _ Storage M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_&Bs&Ts&Keep&_&stop&Ptr&A&Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Be&_).
exists hp,ws,item,item;split;[exact(proj1 Lay)|split;[exact Cache|split;[exact Loc|split;[intros F Away _;exact Away|]]]].
destruct Cache as(h&H&_&_&Low&C).
pose proof(proj1 Lay)as H0;unfold Yn in H,H0;rewrite H0 in H;injection H as<-.
exists stop;split;[exact Ptr|split;[exact A|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(YiR en u hp stop ws item C(proj1 Bounds)_ D Be _).
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,en)(proj1 Men)eq_refl _ _ Call).
- intros base len a Region Fit;apply Keep;right;exists base,len;auto.
Qed.
End Qc7G.
Module Qc7H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbkl QblH Qb8T QbWa Qfk QbWZ QbRx Qnf QbiF QbiL Qbfw Qbbk Qbis Qbip Qbbp QC8 QbWV Qbmj QbmA Qbmi QcM Qat QT Qan QaF FrameIterationWork QbU QaG Qah QyX QaE Qn2 QsP QQ Qbd Qac Qai QJ Qab QY QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhWI input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yr6 msg tx s ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfh bs pl rows n bo arr tx log builder msg fence first t ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfh bs pl rows n bo arr tx log builder msg fence first s ->eval s Yar=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->YeW bs tx msg fence first s ->Ygvn s t pl bs msg.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
pose proof(proj1(proj1 Good))as Res.
pose proof Saved as(Loc&Marks&_).
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YE in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfN input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(Ygnr input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as(Pres&Et&Ct&Keep).
destruct(Ygnd input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as((Msg&Mark) &_&Slot&High).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&Tables&_&Links) &_).
pose proof Stt as(Epost&Cpost&_).
unfold YE in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
intros q v Edge.
refine(Ygvl s t ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N Stt _ _ Edge).
- intros a([(i&I& ->)|HiA] &Diff);[|exact(High _ HiA)].
apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
- pose proof(Ygsq s bs pl rows n bo arr tx log buf address msg fence first lo kb input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Fetch Call)as Step.
destruct(Y9A s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good Ev)as(ws&item&items&Placed&Gap0&Common&Prefix).
pose proof(proj2(Step ws item items Placed Gap0 Common Prefix))as PostCache.
destruct Layout as(w&row&_&_&_&_&Position&Original&_).
destruct(live_cache_unique s ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
exists hp,ws,item,item;refine(conj Hp(conj(proj1 Original)(conj Position(conj _(proj1 PostCache))))).
intros F Away _;exact Away.
Qed.
Theorem YhWJ input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->YeW bs tx msg fence first s ->Yr6 msg tx s ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbX start s ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yyi t r p ->YYS x t pl bs msg r p ->YrY s t j saved_log_left ->YrY s t j Ygor.
Proof.
intros s D start main Sys At U P Time Floor Ready Orders Good Before After Layout Post Sep Bank Live Edge Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybg(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit.
unfold w2w in Fetch;rewrite Hit in Fetch.
refine(YhWI input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After(Y8a msg tx s en eq_refl Orders) (Ywm bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Good) (YjF start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post) (YAR start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(YtZ start s en eq_refl(N.le_refl _)Bank)Sep) (YpD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(Yn6 bs tx msg fence first s en eq_refl Ready)r p(Ygvo t u r p(eq_sym End)Edge)_).
destruct Bad as[No|[(ev&Act&Fail)|Fail]].
- left;intro E;exact(No(Ygvo en x r p eq_refl E)).
- right;left;exists ev;split;[exact Act|].
intro Hi;apply Fail;intros q Above;rewrite(f_equal memory End:memory t=memory u);exact(Hi q Above).
- right;right;intro Keep;apply Fail;change(cache_step x(Yl t)pl bs msg);rewrite End;exact Keep.
Qed.
End Qc7H.
Module Qc7I.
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
Import Qbm7 QbmF QbmH QbmP QbmG QoD QbWa QbWZ Qzw Qbfw Qt4 QC8 QbmA Qbml QbmO QZ Qcw FrameIterationWork QaJ QaE QQ Qac QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBB bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcw.finish_body).
Theorem YhWK x y r p:mapped x ->G x ->Layout x ->Layout y ->Good x ->Boundary x ->YeW bs tx msg fence first x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(YR,dec_clock x)=(None,y) ->~cache_step x y pl bs msg ->Ygvv(dec_clock x)y r p msg(fun _ _=>True) ->Ygvv(dec_clock x)y r p msg(fun en z=>YgvG en z pl bs/\ exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\Yj en ptr 16=panSem.Word(n2w 2)).
Proof.
intros Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache(mid&ep&en&z&result&At&X&Epi&Test&Same&Hit&Run&Exit&Tail&_&Park&Damage).
exists mid,ep,en,z,result;do 9(split;[assumption|]);split;[|exact(conj Park Damage)].
pose proof(Ywm bs pl rows n bo arr tx log buf address msg fence first lo x(dec_clock x)eq_refl GoodX)as Old.
destruct(Ygv1 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)as(Me&Ge&Ce&H&R&Cache&Rows).
assert(Write:YgvG en z pl bs).
{ refine(YgvH start x y en z bs pl rows n bo arr tx log buf address msg fence first lo kb Mx Iter Cx Cy Cache _ NoCache).
intros q End;apply Tail.
destruct(proj1(proj1(proj1(proj2(proj2 Bx)))))as(hp&_&_&_&_&_&Cap&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Cap;lia. }
split;[exact Write|].
destruct Rows as(child&rec&parent&prev&kind&message&rest&Chain&Link&Nk&Ahead&Cur&Tag&JointRows).
destruct(classic(kind=n2w 2))as[->|Kind];[exists rec;auto|].
destruct(Ygv2 start bs pl rows n bo arr tx log buf msg fence first packet address x en child rec _ parent prev kind message Bx H Chain Link)as(Act&LinkEn).
exfalso;refine(YgvI bs pl rows n bo arr tx log buf address msg fence first lo start head x en z child rec parent prev kind message rest result cell dir floor packet stop kb Bx Chain H Before After Me Ge _ Act Cur LinkEn Ahead Fence Pl Bo Ce Kind _ Run Write).
2:{ destruct Exit as[(rv&T&_)|E];[left;now exists rv|now right]. }
assert(L:YhG bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(YyH bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)mid X).
destruct Old as((_&Active) &_).
destruct(Active child(proj1 Chain))as(prior&Reg&Fl&_);exists prior;exact(conj Reg Fl). }
pose proof(Yay _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep&Bank&Joint).
destruct(Ygv3 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en(path_mapped _(dec_clock x)_ _ Mx At) (Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same)as[(Entry&Live)|(ptr&Rc&Two)].
- exact Entry.
- rewrite Cur in Rc;injection Rc as<-;rewrite Tag in Two;exfalso;apply Kind;now injection Two.
Qed.
End Cleanup.
End Qc7I.
Module Qc7J.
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
Import Qbm7 QbmF QbmI Qbgk QbmT QoD QbWa QbWZ Qzw Qbge Qbfw Qt4 QbmL QXe QC8 QbmA Qbml QbmO Qc7I QZ Qcw Qaa FrameIterationWork QaJ QaE QQ Qac QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBB bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcw.finish_body).
Definition YhWL x en z:Prop:=YgvG en z pl bs/\ exists child rec parent prev message result rest,Ysr x en child rec parent prev(n2w 2)message rest/\ YDw bs pl rows n bo arr tx log buf msg fence first en/\ evaluate(body,en)=(Some result,z) /\ YRD head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en z child rec parent prev message result.
Theorem YhWM x y r p:mapped x ->G x ->Layout x ->Layout y ->Good x ->Boundary x ->YeW bs tx msg fence first x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(YR,dec_clock x)=(None,y) ->~cache_step x y pl bs msg ->Ygvv(dec_clock x)y r p msg(fun _ _=>True) ->Ygvv(dec_clock x)y r p msg(YhWL x).
Proof.
intros Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache Lost.
destruct(YhWK start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y r p Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache Lost)as(mid&ep&en&z&result&At&X&Epi&Test&Same&Hit&Run&Exit&Tail& (Write&ptr&Rc&Two) &Park&Damage).
exists mid,ep,en,z,result;do 9(split;[assumption|]);split;[|exact(conj Park Damage)].
pose proof(Ywm bs pl rows n bo arr tx log buf address msg fence first lo x(dec_clock x)eq_refl GoodX)as Old.
destruct(Ygv1 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)as(Me&Ge&Ce&H&R&Cache&Rows).
split;[exact Write|].
destruct(Y0n start x ep en(proj1(proj2 Bx))Test Same H)as(child&rec&parent&prev&kind&message&rest&Target).
pose proof Target as(Chain&Link&Nk&Fc&Rlo&Rhi&Ahead&Fr&Gap&Act&Cur&Lk).
rewrite Cur in Rc;injection Rc as<-;rewrite(proj1(proj2(proj2 Lk)))in Two;injection Two as ->.
assert(Flow:(exists rv,result=panSem.Return rv) \/exists ex,result=Exception(strlit "EvmErr")ex).
{ destruct Exit as[(rv&T&_)|E];[left;now exists rv|now right]. }
pose proof(Ygv8 start x en en child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain H eq_refl Fr)as Bank0.
assert(L:YhG bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(YyH bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)mid X).
destruct Old as((_&Active) &_).
destruct(Active child(proj1 Chain))as(prior&Reg&Fl&_);exists prior;exact(conj Reg Fl). }
pose proof(Yay _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep&Bank&Joint).
pose proof(Ygv4 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en(path_mapped _(dec_clock x)_ _ Mx At) (Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same)as Entry.
exists child,rec,parent,prev,message,result,rest;refine(conj Target(conj Entry(conj Run _))).
apply NNPP;intro Fail.
assert(Le:YhG bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(w&t&ls&_&_&_&_&_&_&prior& (rn&State) &Floor).
exists prior;split;[now exists rn,ls|exact Floor]. }
pose proof(YgvP x en z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest Me Ge Le Fit Before After Low Addr Bank0 Entry Target Flow Run Fail)as Keep.
destruct Write as(ws&item& (hp&_&_&_&Base&_) &Early&Tab&EndTab&Bad).
unfold sourceBase in Base.
destruct Bad as[Change|(i&I&Change)];apply Change;unfold Yj;apply Keep;try(cbn in I);rewrite Yo by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Cleanup.
End Qc7J.
Module Qc7K.
Import QcR QdV.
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
Import QLn Qbm7 QbmF Qbbq Qbjw QoD QbWa Qfk QbWZ Qbmh Qzw Qbfw QbmL QC8 Qbml Qc7J QZ QT Qan Qaa FrameIterationWork QaE QQ Qa9 Qbd Qac Qai QJ QY QN QG Qd2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhWN input ctxt s0 k lower sys head pre t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let lo:=w2n packet+96 in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->YBB bs pl rows n bo arr tx log buf address msg fence first lo start pre ->YeW bs tx msg fence first pre ->YfW pre bs pl rows n bo arr tx log buf address msg fence first lo ->forall r p,~Ygvv(dec_clock pre)t r p msg(YhWL head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre).
Proof.
intros D start main lo M0 Base Sys SysIter U P Time PL Before After Output Array Height SP Nib OriginHead StorageOrder Fit Low Addr Pl Bo G Layout Bx Ready GoodX r p(mid&ep&en&z&result&At&X&Epi&Test&Same&Hit&Run&Exit&Tail&Q&Park&Damage).
destruct Q as(Write&child&rec&parent&prev&message&ret&rest&Target&Entry&Finish&Normal).
rewrite Run in Finish;injection Finish as<-.
pose proof Target as(Chain&Link&Nk&Fc&Rlo&Rhi&Ahead&Fr&Gap&Act&Cur&Lk).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Sys)SysIter)as Mp.
pose proof(Ywm bs pl rows n bo arr tx log buf address msg fence first lo pre(dec_clock pre)eq_refl GoodX)as Old.
destruct(Ygv1 start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb pre mid ep en Mp G Layout Bx Old Fit Before After Low Addr X Epi Test Same)as(Me&Ge&Ce&H&R&Cache&Rows).
pose proof(Ygv8 start pre en en child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain H eq_refl Fr)as Bank0.
assert(Flow:(exists rv,result=panSem.Return rv) \/exists ex,result=Exception(strlit "EvmErr")ex).
{ destruct Exit as[(rv&T&_)|E];[left;now exists rv|now right]. }
destruct Layout as(w&t0&items&Work0&_&_&_&_&_&prior& (rn&Data) &Base0).
assert(L:YhG bs pl rows n bo arr tx log buf address msg fence first lo pre).
{ exists prior;split;[now exists rn,items|exact Base0]. }
pose proof(YgqQ bs pl rows n bo arr tx log buf msg fence first address lo mid ep(path_mapped _ _ _ _ Mp At) (YyH bs pl rows n bo arr tx log buf address msg fence first lo pre mid X L)Before After Low Addr Epi)as Restore.
pose proof(Yhg pre mid en tx msg(YgP pre mid tx msg X) (Yhg mid ep en tx msg Restore(YgP ep en tx msg Same)))as Calls.
assert(Matched:Yj pre child 112=panSem.Word message).
{ apply NNPP;intro Bad;apply(YgWV pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
destruct Write as(ws&item&C&Early&Tab&EndTab&Bad).
destruct Ce as(w1&t1&ls&Work&_&_&_&Pref&_).
destruct(live_cache_unique en ws item w1 t1 C(proj1 Pref))as(-> & ->).
assert(BaseWs:88<=w2n ws).
{ destruct C as(_&_&_&_&Bound&_);unfold sourceBase in Bound;lia. }
pose proof(Ygvk ws input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Work BaseWs ltac:(lia)ltac:(lia)M0 Base Sys(reached_trans _ _ _ _ _ _ SysIter Hit)U P Time PL Before After Output Array Height SP Nib OriginHead StorageOrder(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Entry Target Normal Bank0 Pl Bo Flow)as Keep.
destruct Bad as[Change|(i&I&Change)];apply Change;unfold Yj;apply Keep;try(cbn in I);rewrite Yo by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Qc7K.
Module Qc7L.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QnD Qve Qbk9 QbRv Qbfv Qbbk Qbbl QbmA Qbm9 QZ Qgi Qhv Qaa QfI QbR QaG QbF Q3U QeK Qa3 QiA Qru.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem suspended_pop(start s t:S)child top ev rec tail bs pl tx msg fence first:Yv6 start s bs tx msg fence first ->YaI s child top((ev,rec)::tail) ->YVK bs tx msg fence first s ->YxN s msg ->YE t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yd9 s t ev rec ->cache_step s t pl bs msg ->YxN t msg.
Proof.
intros(((e&cr&fs&root&stack0&Ex&Nested&Spill&_) &All) &Reservations)Chain Old Clear Et Ct Obs(hp&ws&item&next&Ptr&Live&Loc&Carry&New)r p(e0&rt&tl& (E0&R0&Sp) &Edge).
pose proof(proj1 Ex)as(E0' &Rc&_).
pose proof Chain as(Act&Cur&Ch).
unfold YE in E0';rewrite Act in E0';injection E0' as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof(Ymq _ _ _ _ Spill _ Ch)as Eq0;injection Eq0 as ->.
destruct(All _ _ _ Chain)as((label&_& (_&Full0&_) &_) &_).
pose proof(Reservations _ _ _ Chain)as C.
inversion Nested as[|? stack ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(Full:Yzu s tail)by(intros q v I;exact(Full0 q v(or_intror I))).
assert(Prev:spill_chain s ev rec((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest&Eq);injection Eq as<- <- <-;exact Sub. }
pose proof(Yqp s t ev rec _ _ Prev(proj1(YqF _ _ _ _ _ N))Obs)as Post.
unfold YE in Et;rewrite Et in E0;injection E0 as<-;rewrite Ct in R0;injection R0 as<-.
pose proof(Ymq _ _ _ _ Post _ Sp)as Eq1;injection Eq1 as<-.
assert(Park:Yyi s r p).
{ exists child,top,((ev,rec)::tail);split;[exact Chain|now right]. }
assert(Hi:YpO s t ev).
{ destruct(YaM _ _ _ N)as(((_&Roof&_) &Gap1&_) &_).
change scratchEnd with 2965299200 in Roof.
intros q H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yo in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Old r p Park)as((_&_&Log) &_).
destruct(YgWF root stack ev rec tail r p N Edge)as(prev&I&Fit&Bound&Pos).
destruct(Ymt _ _ _ _ _ N p prev I)as(Gap&Fr).
pose proof(Full p prev I)as Pk.
assert(Single:Ycx s bs tx msg fence first[(p,prev)]).
{ destruct C as(owns&T&R);exists owns;split;[exact T|].
intros q v[Eq|[]];injection Eq as<- <-;apply R with(r:=prev);right;now right. }
intros[Bad|(l&L&Tiny)].
- refine(Ygqk s t bs pl tx msg fence first p prev[]hp ws item next Ptr Single Log Live Loc _ Carry New(Y3U s t ev p prev Hi Fr Gap Pk)Bad).
intro Fail;exact(Clear r p Park(or_introl Fail)).
- destruct Pk as(tab&k&n&o&cap&size&stride&Tab&_& (A&B&D&E&F) & (v&data&count&max&V&_&_&Room&_) &Lower&Above&_).
specialize(Above v V).
pose proof Fr as(_&Roof&_);change(w2n p+280<=2965299200)in Roof.
assert(High:forall q i,w2n prev<=w2n q ->w2n q+i<=w2n p+280 ->Yj t q i=Yj s q i).
{ intros q i H End;unfold Yj;apply Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite High in L by lia;rewrite V in L;injection L as<-.
rewrite High in Tiny by lia;apply(Clear r p Park);right;exists v;auto.
Qed.
End Qc7L.
Module Qc7M.
Import QcR QdV.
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
Import QLn QbY6 Qbm7 QbY3 Qbbq Qbjw QoD QbRx Qzw Qbfw Qt4 Qbjv Q9c QC8 QbmA Qbm9 Qc7L QbY5 QT Qan FrameIterationWork QaE QQ Qa9 Qbd Qac Qh3 Qai Qb9 QJ Qab QN QG Qae Qd2.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhWO input ctxt s0 k lower sys head pre t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let lo:=w2n packet+96 in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->YBB bs pl rows n bo arr tx log buf address msg fence first lo start pre ->YBB bs pl rows n bo arr tx log buf address msg fence first lo start t ->YeW bs tx msg fence first pre ->YxN pre msg ->YgOm(dec_clock pre)t ->cache_step pre t pl bs msg ->YxN t msg.
Proof.
intros D start main lo M0 Base Sys SysIter U P Time PL LogStart JournalEnd Output Array Height SP Nib OriginHead StorageOrder Fit Low Addr PlFence BoFence G Layout(Sep&Bank&J) (_&_&Jt)Ready Clear Clean Cache.
pose proof(Yn6 bs tx msg fence first pre(dec_clock pre)eq_refl Ready)as(Located&Links&Saved&Matched).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Sys)SysIter)as Mp.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl G)as Gpre.
destruct Layout as(ws&item&items&_&_&_&_&_&_&prior& (rn&Data) &Base0).
assert(LiveZ:YhG bs pl rows n bo arr tx log buf address msg fence first lo pre).
{ exists prior;split;[exists rn,items;exact Data|exact Base0]. }
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 J)))as(hp&old&fresh&warm&Hp&_&Cap&_&T&F&A&B0&_);change(w2n hp<=scratchStart)in Cap;lia. }
assert(Stack:Ycp t).
{ destruct Jt as(_& (ev&rec&aa&ak&Fr&Lo&Gap&St&_) &_).
exists ev,rec;exact(conj Fr(conj Lo(conj Gap St))). }
assert(Heap:exists hp,Yn t hp/\w2n hp<=scratchStart/\w2n msg+176<=w2n hp/\w2n tx+72<=w2n hp).
{ destruct(proj1(proj1(proj1 Jt)))as(hp&old&fresh&warm&Hp&_&Cap&_&T&F&A&B0&_).
exists hp;split;[exact Hp|split;[exact Cap|split;lia]]. }
intros r p Edge Loss.
apply(YgWV _ Matched).
refine(YgqP input ctxt s0 k lower sys head(dec_clock pre)t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D M0 Base Sys SysIter U P Time PL LogStart JournalEnd Output Array Height SP Nib OriginHead StorageOrder(YtZ start pre(dec_clock pre)eq_refl ltac:(change(clock pre-1<=clock pre);lia)Bank)Located _).
refine(YgkK bs pl rows n bo arr tx log buf address msg fence first start head pre t cell dir floor packet stop Mp Gpre LiveZ Fit LogStart JournalEnd Low Addr PlFence BoFence Sep Bank J Links Limit Stack(fun q v Park=>proj1(Saved q v Park))_ _).
- intros child rec parent prev tail Chain((A&C&_) &Obs&_)_ _ _.
refine(suspended_pop start pre t child rec parent prev tail bs pl tx msg fence first(proj1 Sep)_(proj1(proj2(proj2 Ready)))Clear A C Obs Cache r p Edge Loss).
destruct Chain as(Ev&Cur&Spill);exact(conj Ev(conj Cur(YhJ(dec_clock pre)pre _ _ _ eq_refl Spill))).
- destruct Clean as(mid&fin&ep&en&z&Site&Frame&Done&Finish&_&Final&Epi&Test&At&Arm&Same&Visit&Exit).
assert(End:Yl t=Yl fin)by(rewrite Final;reflexivity).
pose proof(path_mapped _ _ _ _ Mp Site)as Mid.
pose proof(YI _ _ _ _ Epi Mid)as Me.
pose proof(YgqQ bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mid(YyH bs pl rows n bo arr tx log buf address msg fence first lo pre mid Frame LiveZ)LogStart JournalEnd Low Addr Epi)as Restore.
pose proof(Yhg(dec_clock pre)mid en tx msg(YgP(dec_clock pre)mid tx msg Frame) (Yhg mid ep en tx msg Restore(YgP ep en tx msg Same)))as Keep.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ Me Visit).
assert(Suffix:YfV z t tx msg/\ (Ywl z msg bs ->Ywl t msg bs)).
{ destruct Exit as[(v&R&Eq)|(ex&R&h&u&H&Catch&Ut)].
- apply(YgOs z t tx msg bs(YI _ _ _ _ R Men)Stack Heap).
left;exact(eq_trans End Eq).
- apply(YgOs z t tx msg bs(YI _ _ _ _ R Men)Stack Heap).
right;exists h,u;exact(conj H(conj Catch(eq_trans End Ut))). }
exists mid,fin,ep,en,z;exact(conj Site(conj Frame(conj Done(conj Finish(conj End(conj(f_equal(@clock 64 _)Final) (conj Epi(conj Test(conj At(conj Arm(conj Same(conj Visit(conj Keep(conj(proj1 Suffix)(conj(proj2 Suffix)Exit))))))))))))))).
Qed.
End Qc7M.
Module Qc7N.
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
Import Qbgh QbXJ Qc08 Qbgj QoD Qzw QC8 QbWW Qat QT Qcw Qao QaE QJ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Variable start:state 64 F.
Variable kb:word 64.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb.
Lemma YhWP(x y:state 64 F)child:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH child ->YOA x y child ->Layout x ->Layout y.
Proof.
intros Before After Fr R.
pose proof R as(G0&D&B&_).
exact(YgKj start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After x y D B ltac:(intros;now rewrite G0) (Ygjr x y child Fr R)).
Qed.
End Handler.
End Qc7N.
Module Qc7O.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import alignment.
Import QX2 QcC Qbc9 QbWZ QbxV QbxQ QbxU Qbxg QbxT Q9c Qbiu QbWW Qat QZ Qa2 Qaa Qao QaG Qql QaE Qbm QQ Qcp Qab QN QKH Qbc8 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhWQ(s t:S)ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:let builder:=BuilderKeyBuffer buf in let Good:=fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->YlW s ev rec ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJG,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->return_view t ev rec -> (exists ws item,Yaz s ws item) ->Good s ->Good t.
Proof.
intros builder Good Before After M Fr Low Gap Bank Ix Run Flow(v&l&Pz&Slot&Place&Post)Old Ok.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgXd s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yj x ev i=Yj s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yo in Eq by lia;lia. }
pose proof(YAb s x ev rec Slots Bank)as Bk.
assert(Sx:Ya6 x ev rec).
{ split;[unfold YE;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yt1 push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)Mx Fr Sx Push Flow')as((Ez&Cz&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yo in A by lia;lia. }
assert(PlaceT:YDI t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->Yj v ev i=Yj t ev i).
{ intros i I;unfold Yj;apply Post;unfold YhGT;right.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-!K by auto;apply Place. }
assert(High:forall a,YhGe ev rec l a ->memory t a=memory s a).
{ intros a Small;rewrite(f_equal(@memory _ _)End:memory t=memory z).
transitivity(memory x a).
- refine(YhGy x z[Var Local(strlit "av")]ev rec l r Mx Fr Sx Gap Bk _ Push Flow a Small).
unfold YDI in*;unfold Yj in*;rewrite<-(f_equal(@memory _ _)End:memory t=memory z);exact PlaceT.
- apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;unfold YhGe in Small;rewrite Yo in Eq by lia;lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G.
refine(YbP k _(YbL k 8)push_address _ x z _(proj1 Mx)Push).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
pose proof Old as(ws&item&hp&H&A&Cap&_).
assert(Et:YE t ev)by(change(YE(Yl t)ev);rewrite End;exact Ez).
refine(YhGd bs pl rows n bo arr tx log buf address msg fence first lo s t ev hp hp Before After Act Et _ _ Old(YhGf s t v ev rec l Fr Pz Slot(fun a Q=>Post a(or_introl Q))High)Ok).
- constructor;[exact H|unfold Yn;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Cap)|apply K;cbn;tauto|apply K;cbn;tauto|exact(eq_trans(f_equal(@memaddrs _ _)End)(eq_trans D Dx))|exact(eq_trans(f_equal(@be _ _)End)(eq_trans B Bx))|].
intros a Fit;rewrite(f_equal(@memory _ _)End:memory t=memory z);apply W;change(w2n hp<=scratchStart)in Cap;lia.
- intros k I;apply K;destruct I as[<-|I];[now left|right;apply in_or_app;now right].
Qed.
End Qc7O.
Module Qc7P.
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
Import Qc7O Qbxq QbWY QbWZ Qbxa QbxR Qbxi Qbxn QbxT Q9c Qbiu QC8 QbOW Q95 Qat QA9 QU QC0 QXn Ql8 Qao QaG QaE QQ QN Q84 Qbc8 Qae.
Open Scope N_scope.
Local Opaque Yi evaluate guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhWR(start head u v:S)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:let builder:=BuilderKeyBuffer buf in let lo:=w2n packet+96 in let Good:=fun s:S=>YfW s bs pl rows n bo arr tx log buf address msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhHF head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->evaluate(YAi,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent previous ->~Good v -> ~(storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\ active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo).
Proof.
intros builder lo Good Before After Mu Fr Low Gap Above Ch Pl Bo(Gu&Iu&Bank&Cu&Pu&Logs&Fu&ReservedLog&Clear&Capacity)Arm Ok ViewEnd Lost(Lu&Active).
assert(Gu0:Good u).
{ refine(conj Active(conj _ Capacity)).
intros ev E;pose proof(proj1(proj1 Iu))as A;unfold YE in E,A.
rewrite A in E;injection E as<-;exact Clear. }
pose proof(Y9e u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqs Ydl YJG _ _ _ ltac:(apply Yni;unfold Ym5;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(YfyU head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(Bc:YlW c parent previous).
{ apply(YAb u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YBe;cbn in Hit|- *;tauto. }
pose proof(YI _ _ _ _ Succ Mu)as Mc.
destruct(YhH1 start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u c child parent previous Mu Fr Above Ch Iu Cu Pu Logs Fu Active Lu Succ)as[Lc|Conflict];[|contradiction].
assert(Bad:~Good c).
{ intro GC;apply Lost.
destruct Lc as(ws&item&L&_&_&_&_& (Cache&_) &_).
exact(YhWQ c v parent previous o bs pl rows n bo arr tx log buf address msg fence first lo Before After Mc Fr Low Gap Bc Ic Tail Ok ViewEnd(ex_intro _ ws(ex_intro _ item Cache))GC). }
destruct(YhH8 start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Mu Fr Above Ch Iu Cu Pu Logs Fu Lu Succ(proj1(proj1 Ic))Gu0 Bad)as(hp&Hhp&Missing).
apply Missing.
refine(YhGW u c hp child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu Succ Capacity Hhp _).
destruct(proj1(proj1(proj2 Iu)))as(h&_&_&_&Ptr&Al&Max&_).
unfold Yn in Hhp,Ptr;rewrite Hhp in Ptr;injection Ptr as<-.
exact(YhGl u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch Hhp Max Al Pu Succ).
Qed.
Import QbbY QbQy QP5 QbWW Qab.
Lemma YhWS(start head mid u v:S)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:let lo:=w2n packet+96 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yl u=Yl(YfL mid parent previous) ->YhHF head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->evaluate(YAi,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent previous ->~YfW v bs pl rows n bo arr tx log buf address msg fence first lo -> ~(storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb/\ packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo).
Proof.
intros lo Before After Mu Fr Low Gap Above Ch Pl Bo Frame Ready Arm Ok View Lost(Layout&Live).
apply(YhWR start head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb Before After Mu Fr Low Gap Above Ch Pl Bo Ready Arm Ok View Lost).
split;[exact(YgKk start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After mid u parent previous Frame Layout)|].
destruct Ready as(_&Ix&_&_&_&_&_&Res&_).
assert(Unique:forall e,YE u e ->e=parent).
{ intros e E;pose proof(proj1(proj1 Ix))as A;unfold YE in E,A;rewrite A in E;now injection E. }
split;intros ev E;rewrite(Unique ev E);[exact Res|].
exact(switch_packet_live mid u parent previous bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Frame Before After Live).
Qed.
End Qc7P.
Module Qc7Q.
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
Import QaC QcC Qbgh Qc09 Qb4m Qfk Qb3 Qat QbQy Qnn Qao QaE Qm4 QQ Qab QjZ QnA QaQ QN Qar Qae.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi.
  Section Rollback.
Context {F:Type}(p:state 64 F)(parent bs pl rows n bo arr tx log address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Let Alloc:=YcK p parent.
Definition YhWT(x:state 64 F):Prop:=packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\ (forall b len,Alloc b len ->exists owns,YZ x bs tx msg fence first owns/\owns b len) /\ (forall b len,Alloc b len ->forall a,YA b len a ->memory x a=memory p a) /\ exists ws item,Yaz p ws item/\Yaz x ws item.
Lemma YhWU(x y:state 64 F)child:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH child ->YOA x y child ->YhWT x ->YhWT y.
Proof.
intros Before After Fr R(Live&Own&Keep&ws&item&Seed&hp&H&A&Cap&Low&Ready).
pose proof R as(G&D&B&_).
pose proof(Ygjr _ _ _ Fr R)as W.
split;[exact(YhKv p x y parent child bs pl rows n bo arr tx log address builder msg fence first lo Before After Fr R Live)|].
split.
- intros b len Seg;destruct(Own b len Seg)as(o&Rt&O).
exists o;split;[|exact O].
exact(Yjg x y bs tx msg fence first o Rt D B ltac:(intros;now rewrite G)W).
- split.
+intros b len Seg a C;rewrite<- (Keep b len Seg a C).
destruct(Own b len Seg)as(o& (h&os&fs&warm&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O).
destruct(Bounds b len O)as(_&_&Fit).
change(w2n h<=scratchStart)in Lim;apply W;unfold YA in C;lia.
+exists ws,item;split;[exact Seed|exists hp;split;[unfold Yn;now rewrite G|]].
refine(conj A(conj Cap(conj Low _))).
refine(YiR x y hp hp ws item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a Seg C;apply W.
pose proof(YlB x hp ws item Low Ready b len Seg)as(_&_&Fit).
change(w2n hp<=scratchStart)in Cap;unfold YA in C;lia.
Qed.
Lemma YhWV(x y e w:state 64 F):mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yl e=Yl x ->witer Qm4.journal_guard Qm4.journal_body e w ->Yl y=Yl w ->YJK x y log ->Ycc x y bs tx msg fence first -> (exists ws item,Yaz x ws item/\Yaz y ws item) ->YhWT x ->YhWT y.
Proof.
intros M Tx Ord Low Before After E W T Pass Pres(z&q&Old&New) (Live&Own&Keep&ws&item&Seed&At).
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YP)by(left;left;right;right;right;left;right;split;reflexivity).
destruct(YhKu p x y e w parent bs pl rows n bo arr tx log address builder msg fence first lo M Tx Ord Low Reg Before After E W T Pass Own Live)as(Post&Same).
split;[exact Post|split].
- intros b len Seg;destruct(Own b len Seg)as(o&Rt&O).
exists o;exact(conj(Pres o Rt)O).
- split;[intros b len Seg a C;exact(eq_trans(Same b len Seg a C)(Keep b len Seg a C))|].
destruct(live_cache_unique x ws item z q At Old)as(-> & ->).
exists ws,item;exact(conj Seed New).
Qed.
End Rollback.
End Qc7Q.
Module Qc7R.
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
Import Q3W Qc0i Qbge Q7c Qc7Q QXe QC8 Qat QbQy QaG QaE Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Parent.
Context {F:Type}(start before s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb child rec parent prev message:word 64)(rest:list(word 64*word 64)).
Let builder:=BuilderKeyBuffer buf.
Let Packet:=fun y:state 64 F=>packet_live y y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Let Saved:=YhWT s parent bs pl rows n bo arr tx log address builder msg fence first lo.
Hypothesis Parked:YDw bs pl rows n bo arr tx log buf msg fence first s.
Hypothesis Target:Ysr before s child rec parent prev(n2w 2)message rest.
Lemma YhWW(en:state 64 F):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Packet s ->Yl en=Yl s ->Saved en.
Proof.
intros Before After(ws&item&L&_&_&_&_& (Cache&_) &_)Live Frame.
pose proof Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&StackSaved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
pose proof Target as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YE in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
refine(YhWU s parent bs pl rows n bo arr tx log address builder msg fence first lo s en child Before After Fc _ _).
- refine(conj(f_equal(@globals _ _)Frame)(conj(f_equal(@memaddrs _ _)Frame)(conj(f_equal(@be _ _)Frame)_))).
intros a _;now rewrite(f_equal(@memory _ _)Frame:memory en=memory s).
- split;[exact Live|split].
+intros b len[Rel|(l&cap&Slot&Data&Cap&Small&Heap& ->)].
*destruct Chain as(owns&Rt&Seg);exists owns;exact(conj Rt(proj1(Seg parent prev(or_introl eq_refl)b len Rel))).
*exact(proj2(Rlog l b cap Slot Data Cap Small Heap)).
+split;[intros;reflexivity|exists ws,item;auto].
Qed.
Lemma YhWX(mid:state 64 F): (forall a,w2n rec<=w2n a ->Ygjl child a ->memory mid a=memory s a) ->Saved mid ->Packet mid.
Proof.
intros High((prior&Rm&Fl&Apart) &_).
pose proof Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&StackSaved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
pose proof Target as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YE in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
exists prior;split;[exact Rm|split;[exact Fl|]].
intros hp r0 H Ready Reg b len c k Alloc Seg.
refine(Apart hp r0 H Ready Reg b len c k _ Seg).
refine(YhLs s mid parent prev Fr Pk _ b len Alloc).
intros a Hi;apply High;[lia|apply YMJ;[exact Fc|right;lia]].
Qed.
End Parent.
End Qc7R.
Module Qc7S.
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
Import Qbgh Qc7N QbXK QbXJ Qc08 Qbgi Qbgj Q3W QoD Qzw Qc7Q QC8 Qat QZ QT QU QPZ Q71 QDL QW7 Qjk Qcw Qao QaG QrP QaE QQ QJ Qab QaS QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhG F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Variable start:state 64 F.
Variable kb:word 64.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb.
Variable p:state 64 F.
Variable parent:word 64.
Let Saved:=YhWT p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96).
Let Grow:=fun(x y:state 64 F)=>forall low,YaK low(globals x) ->YaK low(globals y).
Theorem YhWY(s en z h last t:state 64 F)child err empty:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YE s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yl en=Yl s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yl h=Yl z ->Ya h(strlit "err")err ->evaluate(Yf1B,h)=(None,last) ->Yl t=Yl last ->Layout s ->Saved s ->Layout t/\Saved t/\Grow s t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End LayoutS SavedS.
destruct(Ygjs s en z h child err M Act Pre Run Caught)as(NZ&Fee).
pose proof(Ygju head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(Ygjv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yl h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yl en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YMR _ _ _ _ Handler)as(u&Restore&Tail).
destruct(Ygjt h u Mh Restore)as(e&w&E&W&T).
destruct(YgMW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu&Pres) &High&Replay&Records&Pass).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YE u child)by(unfold YE;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ymr _ Y1b eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(Ygjq u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YOA u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
pose proof(YhWP bs pl rows n bo arr tx log buf msg fence first packet address start kb s h child Before After Fr Fee LayoutS)as LayoutH.
destruct(YhKr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start h u kb Y1b Mh Gh Lh Fit Before After Low Ord(or_introl eq_refl)Restore LayoutH)as(LayoutU&ws&item&Old&New&_).
split;[exact(YhWP bs pl rows n bo arr tx log buf msg fence first packet address start kb u t child Before After Fr Change LayoutU)|].
split.
- refine(YhWU p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)u t child Before After Fr Change _).
refine(YhWV p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)h u e w Mh ltac:(lia)Ord Low Before After E W T Pass Pres(ex_intro _ ws(ex_intro _ item(conj Old New)))_).
exact(YhWU p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)s h child Before After Fr Fee SavedS).
- unfold Grow;rewrite(proj1 Change),<-Keys;exact(proj2(proj2(proj2 High))).
Qed.
Theorem YhWZ(s en mid:state 64 F)child message empty:code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YE en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->reached finish_body s YcA en ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->Ya en(strlit "msg")message ->evaluate(YcA,en)=(None,mid) ->Layout en ->Saved en ->returned_deposit s en mid child message \/ (Layout mid/\Saved mid/\Grow en mid).
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre La Initial.
destruct(classic(Yj en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right.
destruct(YhKr head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start en mid kb YcA Me Ge Le Fit Before After Low Ord(or_intror(conj eq_refl(ex_intro _ child(conj K(conj Ch Fail)))))Pre La)as(Post&ws&item&Old&New&_).
destruct(YgMY en mid child Me K Ch Fail Pre)as(e&w&E0&W&T).
destruct(YgMW head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en mid e w Me Ge Le Fit Before After Low Ord E0 W T)as((_&Pres) &High&_&_&Pass).
split;[exact Post|split;[|exact(proj2(proj2(proj2 High)))]].
exact(YhWV p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)en mid e w Me ltac:(lia)Ord Low Before After E0 W T Pass Pres(ex_intro _ ws(ex_intro _ item(conj Old New)))Initial). }
destruct(Ygk1 _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d&done&Site&C&M&Same& [(rv&Run&End)|(err&h&last&Run&_&Err&H&Handler&End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(YhWY en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End La Initial).
Qed.
End Handler.
End Qc7S.
Module Qc7T.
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
Import QcC Qbm7 Qbj4 Qbxq Q3W Qfk QbWZ Qzw Qbge QbQw Q5H Q7c Qt4 Qbxh QbmL Qbxl Qbxi QbxT Qc7Q Qbgd Q9c Qbiu QXe QC8 QbWW Qbm9 QbbY QbW Qat QZ QU QbQy Qaa QaG QbI Qql QaE Qn2 QQ QK4 QP5 Quz Qcp Qab QaS QrL QaQ QN Qds QdY QbbS QbOU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhWa(start before s mid x v:S)o kb head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in YBB bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->YkO before s ->YxN before msg -> (exists ws item,Yaz before ws item/\Yaz s ws item) ->mapped s ->mapped mid ->G mid ->YrN s mid bs tx msg ->Ygjx s mid child ->YDw bs pl rows n bo arr tx log buf msg fence first s ->Ysr before s child rec parent prev(n2w 2)message rest -> (forall a,w2n rec<=w2n a ->Ygjl child a ->memory mid a=memory s a) ->YhWT s parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)mid -> (forall low,YaK low(globals s) ->YaK low(globals mid)) ->Yl x=Yl(YfL mid parent prev) ->YJm s x parent prev bs tx msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96) ->mapped x ->Ya x(strlit "child")child ->evaluate(Yke,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) -> (w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->storage_layout start v bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\G v) /\ (return_view v parent prev ->YfW v bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Proof.
intros G builder Bx Prot Suspend(ws&item&Old&New)M Mid Gm Replay Safe Parked Return High(_&_&LowCells&w&q&Now&Post)Grow X Ix0 Before After Layout Live Mx Name Arm Flow.
destruct(live_cache_unique s ws item w q New Now)as(-> & ->).
pose proof Return as Target.
pose proof(Ygv8 start before s s child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Bx(proj1 Return)Prot eq_refl(proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Return)))))))))as Bank.
assert(Domain:memaddrs mid=memaddrs s)by now rewrite(proj2 M),(proj2 Mid).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YE in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YMJ child a Fc(or_intror L)))).
pose proof Safe as(Keep&Keys).
assert(St:Ya6 mid child rec).
{ split;[unfold YE;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygk6 s mid child child Safe Fc(or_introl eq_refl)Pl). }
destruct(Replay(YRv s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:Yfh bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Yqa mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg5L mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YE in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YE in E;rewrite A in E;injection E as<-.
exact(Ygk7 s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Ygk7 s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Slot:forall i,i<=232 ->Yj mid parent i=Yj s parent i).
{ intros i L;unfold Yj;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YV5 mid parent).
{ apply(YdeW s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YRH mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yer x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:YlW x parent prev).
{ apply(YAb s x parent prev);[|exact Bank].
intros i I;unfold Yj;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yaf true::Yi7) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfL mid parent prev)).
unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yi7,YmO in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(GrowX:forall low,YaK low(globals s) ->YaK low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(YgpC s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;exact(LowCells b len(or_introl Rel)a C)))as(Cx&Px&Lx).
destruct(YhHE before s mid x child rec parent prev message rest msg Target Suspend Prot High X(ex_intro _ ws(ex_intro _ item(conj Old Post))) (proj1 Ix0)Px)as(Clear&Capacity).
assert(BufferX:Yad x parent).
{ apply(Yjm mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(YfL mid parent prev));unfold YfL;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yj;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Zero:Yj x parent 216=panSem.Word(n2w 0)).
{ unfold Yj;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
destruct(Ygv9 mid x v child parent prev o bs pl rows n bo arr tx log buf msg fence first Jm(proj1 St)Fr Low Gap Pm Mx Name Ix BufferX Rx Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
pose proof(YgKk start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After mid x parent prev X Layout)as Lu.
assert(Gu0:YfW x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
{ assert(Unique:forall e,YE x e ->e=parent).
{ intros e E;pose proof(proj1(proj1 Ix))as Active;unfold YE in E,Active;rewrite Active in E;now injection E. }
split;[|split;[intros ev E;rewrite(Unique ev E);exact Clear|exact Capacity]].
split;intros ev E;rewrite(Unique ev E);[exact Lx|].
exact(switch_packet_live mid x parent prev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)X Before After Live). }
destruct(YhH0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After mid x a c child parent Jm(proj1 St)Mx Name Fr(proj1(proj1 Ic))View Lu Roll Account)as(La&Lc).
split.
- intros PlF BoF;split.
2:{ assert(Gx:G x).
{ eapply YvS;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
exact(YfyM head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Jm(proj1 St)Fr Low Gap Pm Mx Name Ix BufferX(or_introl Zero)View PlF BoF(or_introl Zero)Gx Arm Flow). }
exact(YgVY start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After c v YA1 parent prev o(or_introl eq_refl)Mc Fr Ic FC Lc Tail Flow).
- intro ViewEnd.
pose proof(YhH5 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After mid x a c child parent prev Jm(proj1 St)Mx Name Fr Low Gap Pm Ix BufferX Zero Px View Lu La Roll Account Gu0)as Ok.
destruct Lc as(ws1&item1&L&_&_&_&_& (Cache&_) &_).
exact(YhGz c v YA1 parent prev o bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd(ex_intro _ ws1(ex_intro _ item1 Cache))Ok).
Qed.
End Qc7T.
Module Qc7U.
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
Import HostMemory.
Import asm.
Import extra.
Import QoD Qzw Qbge QdU Qt4 Qbgd QXe QZ QT QU Qcw Qr6 QaG QaE QQ QP5 QJ Qab QN Qjk Qc74 Qc70 Qac QcC Qhb QbOJ Qjn Qat Qc7N QC8 QbWV Qbgk Qbxq Qbm7 Qbm9 QaS Qc7P QbQy Qc0i Qvk Qc7R Qc7S Qc7T Q7c Qbgj.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YhWb start before rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result:w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YBB bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->YkO before en ->YxN before msg -> (exists ws item,Yaz before ws item/\Yaz en ws item) ->YDw bs pl rows n bo arr tx log buf msg fence first en ->Ysr before en child rec parent prev(n2w 2)message rest ->Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->YhG bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->storage_layout start en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96) ->mapped en ->(forall u last,reached finish_body en Yef u ->Ya u(strlit "child")child ->Ya u(strlit "kind")(n2w 2) ->evaluate(Yef,u)=(Some result,last) ->Yl last=Yl z ->YJm en u parent prev bs tx msg fence first ->YhVw bs pl rows n bo arr tx log buf msg fence first packet address en u child parent prev) -> (forall sn mid,Yl sn=Yl en ->evaluate(YcA,sn)=(None,mid) ->returned_deposit en sn mid child message ->Yj mid child 160=panSem.Word(n2w 0) /\ (forall low,YaK low(globals en) ->YaK low(globals mid)) /\ ((exists L,YbK en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L/\ ~YbK mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->False) /\ (exists ws item,Yaz en ws item/\Ych mid ws bs/\Yk9 pl bs msg item/\ YbQ mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)) ->YhVr head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result ->False.
Proof.
intros Pl Bo Bx Prot Safe Caches Parked Target Ge Le Fit Before After Low Ord Layout ParentLive M Arm Cache(sn&mid&u&last&Site&Frame&K&Ch&Ms&Pre&Gm&Mm&Records&Replay&High&Keys&Choice&At&Child&Kind&Msg&Shift&Dispatch&End&Mark&Mem&Saved).
destruct(Arm u last At Child Kind Dispatch End Saved)as(p&x&v&o&Eq&Name&Which&Seen&Run&Flow&Lost&View).
assert(Cell:Yj u child 160=Yj mid child 160).
{ unfold Yj;rewrite(f_equal memory Shift:memory u=memory mid);reflexivity. }
rewrite Cell in Which.
{ destruct Choice as[F|(Z&Ret&Rest)],Which as[(F' &P)|(Z' &P)];try contradiction.
- subst p.
pose proof Parked as(_&ev&r&par&pr&tag&m& (_&_& (empty&Empty) &_) &_).
pose proof Target as(_&_&_&Fr&_&_&_&_&_&Act&_).
assert(Me:mapped sn)by(change(mapped(Yl sn));rewrite Frame;exact M).
assert(Ae:YE sn child)by(change(YE(Yl sn)child);rewrite Frame;exact Act).
assert(Ee:FLOOKUP(globals sn)(strlit "evm_empty")=Some(ValWord empty))by(rewrite(f_equal globals Frame:globals sn=globals en);exact Empty).
pose proof(YhWW start before en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb child rec parent prev message rest Parked Target sn Before After Layout ParentLive Frame)as Seed.
destruct(YhWZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start kb en parent en sn mid child message empty(proj1 M)Me(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge) (YyH bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre(YjF start en sn bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After Frame Layout)Seed)as[Returned|(Post&State&Grow)];[exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
destruct(Ygk3 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en sn mid child message empty(proj1 M)Me(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge) (YyH bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre)as[Returned|(_&Protect&_)];[exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
apply Lost.
refine(proj2(YhWa start before en mid x v o kb head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest Bx Prot Safe Caches M Mm Gm Replay(Ygk4 en sn mid child Frame Protect)Parked Target High State _(eq_trans Eq Shift)(YgjT en u x parent prev bs tx msg fence first Eq Saved)Before After Post _(path_mapped _ _ _ _ M Seen)Name Run Flow)View).
+intros low Al;apply Grow;rewrite(f_equal globals Frame:globals sn=globals en);exact Al.
+exact(YhWX before en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)child rec parent prev message rest Parked Target mid High State).
- exfalso;destruct(Cache sn mid Frame Pre Ret)as(_&Grow&Reduce&Prefix).
destruct Rest as(Live&Setter&Words).
pose proof Prefix as(ws&item&Old&_&_&New).
pose proof(YhHG start before en mid x head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest Bx Prot Safe Caches(ex_intro _ ws(ex_intro _ item(conj Old(proj1 New))))M Mm Gm Setter Parked Target High Words Grow(eq_trans Eq Shift)(YgjT en u x parent prev bs tx msg fence first Eq Saved))as Ready.
pose proof Target as(_&_&_&_&Bottom&Room&Ahead&Fr&Gap&_).
subst p.
pose proof(YhWS start head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb Before After(path_mapped _ _ _ _ M Seen)Fr ltac:(lia)Gap ltac:(lia)Name Pl Bo(eq_trans Eq Shift)Ready Run Flow View Lost)as Damage.
apply Reduce.
exact(YhLu start before en mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb child rec parent prev message rest Parked Target High Layout ParentLive Prefix Damage). }
Qed.
End Qc7U.
Module Qc7V.
Import QcR QdV.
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
Import HostMemory.
Import asm.
Import extra.
Import Qtn QcC QFe Qjn Qbme Qc0V Qbjr Qbgj Qhb QoD Qyx Qzw Qbge QbQw QdU Qt4 QXe Qbj7 QbgK QbOJ QC8 Qat QZ QT Qag Qjk Qcw Qan QaG QaE QQ Qa9 Qac Qai QJ Qab QY QN QG QnX Qd2 QaS Qc0X Qvk Qc0f.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhWc kb input ctxt s0 k lower sys head before s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhG HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybc start pl ->FLOOKUP(globals head)YaF=FLOOKUP(globals(YcG start))YaF ->Yal bs tx ->YcD bs tx msg fence first s child ->Yj s child 112=panSem.Word message ->Yu8 s child rec ->YDw bs pl rows n bo arr tx log buf msg fence first s ->Ysr before s child rec parent prev(n2w 2)message rest ->Yl en=Yl s ->evaluate(YcA,en)=(None,mid) ->G s ->Live s ->returned_deposit s en mid child message ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->Yj mid child 160=panSem.Word(n2w 0) /\ (forall low,YaK low(globals s) ->YaK low(globals mid)) /\ ((exists L,YbK s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L/\ ~YbK mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->False) /\ exists ws item,Yaz s ws item/\Ych mid ws bs/\Yk9 pl bs msg item/\ YbQ mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg(_&_&sp&_&_&Sp&Low&_) (J&ev&r&p&pr&kind&m&Stack&_) (_&_&_&Fc&Rlo&Rhi&Above&Fp&Top&A&Cur&Link)Frame Pre Gs Ls Ret Layout.
pose proof(YyH bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)as Le.
pose proof(Yct head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
destruct Layout as(ws&item&L&Work&PW&Placed&Location&Prefix&_).
pose proof(proj1 Prefix)as(hp&_&_&_&LowWs&_& (_&Slot) &_&Earlier&_).
pose proof Placed as(l&h&_&tab&_&_&_&_&Id&TabEnd&_).
unfold Yj in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(BaseWs:88<=w2n ws)by(unfold sourceBase in LowWs;lia).
assert(Prior:w2n pl<=w2n ws)by lia.
assert(FitWs:w2n ws+40<=w2n bs)by lia.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as M.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev&Rc0&_);unfold YE in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite Cur in Rc0;injection Rc0 as<-.
pose proof(YRv s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
assert(Child:YCz s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YE in E;rewrite A in E;injection E as<-;exact B.
- destruct J as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YE in E;rewrite A in E;injection E as<-;exact Links. }
pose proof(YgpF s en child rec bs tx msg Fc(YMS s en(Ynk s en Frame)) (YzK s en bs tx msg Frame)Child)as Ce.
assert(Loce:YcD bs tx msg fence first en child)by exact(YfD bs tx msg fence first s en child Frame Loc).
destruct(YgqM input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce ltac:(unfold Yj;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret)as(Kept&Dm&Grow&Gm&Lm&Cm&Zero&Pres&Records&Replay&High&Keys).
pose proof(Ygvd ws input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message D Work BaseWs Prior FitWs Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce ltac:(unfold Yj;rewrite Mem;exact Msg)Fc Rlo Rhi Ret)as Band.
pose proof(YcT s en ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame Prefix)as Pe.
destruct(evaluate_invariants _ _ _ _ Pre)as(_&_&Byte&_).
destruct(YhLZ en mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Pe(YoJ s en ws bs Frame Placed)Location Band Kept Pres Grow(Yap _ _(proj1 decoder_keeps_ws) (YcA,en)(proj1 Me)ltac:(vm_compute;reflexivity)_ _ Pre)Dm Byte)as(New&C).
split;[exact Zero|].
split;[intros low Bound;apply Grow;rewrite Gl;exact Bound|].
split.
{ intro Loss.
apply(YhLo input ctxt s0 k lower sys head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec D Map Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order).
exact(YhLc input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble Order Loce ltac:(unfold Yj;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret Frame Loss). }
exists ws,item;exact(conj(proj1 Prefix)(conj New(conj Location C))).
Qed.
End Qc7V.
Module Qc7W.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnD QcC Qbdo Qbdn QbdZ QbwO Qp7 QbdA Q4j Qnf Q7r QbYw QbdC QbwP QbnF Qbda Qbdb QbwQ Qbfw Qbg3 QGb QYz QbYn Q8M Qbbk QbwR QTq QC8 QbWV Qbmj Qbm9 QbwS QbdV Qbdk QcM Qat QZ QT QbZ Qan QaF FrameIterationWork Qbj QbR QaG QfE Qah QyX QaE Qn2 Qbm Qmf QQ QbF Qac Qh3 Qai Qqr QJ Qab Qaj QlC Q3U QY QN QG Qay Qld QdS Qas.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Definition YhWd(s:S):Prop:=forall d op h pre r,reached YR s Yz d ->Yl d=Yl s -> (op=244 \/op=250) ->reached Yz d(Yh(Yax op))h ->Yl h=Yl s ->evaluate(Ydz(Yh(Yax op)),h)=(r,pre) ->YaZ r ->Ygha bs tx msg fence first pre/\ (forall t,Yx pre=Yx t ->memaddrs t=memaddrs pre ->be t=be pre ->YxN t msg) /\ forall en mid rp p,Yx pre=Yx en ->reached(Yh(Yax op))h Ybm en ->Y7 en ->Ymy en ->evaluate(Ybm,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yyi mid rp p ->YhEa s mid pl bs p ->False.
Lemma YhWe input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb6 x tx ->YeW bs tx msg fence first(dec_clock x) ->log_ready x bs tx msg fence first ->YxN x msg ->YhWd(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Logs Clear d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YXf start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjF start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YE x ev)in Ev;unfold YE in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YE in E',Ev;rewrite Ev in E';now injection E').
subst child.
pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(YfN input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Ok:YD2(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgaO input ctxt s0 k sys(dec_clock x)d op lower bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(YgaL(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YgRJ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YgR3(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))h(Yax op)pre r _ eq_refl(reached_trans _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YPx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qmf.Ykx(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Ygba(dec_clock x)bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h(Yax op)ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr(proj1 Xs)Init Ix)as Pricing.
pose proof(fun site args st p ls rt v z=>YgXx input ctxt s0 k sys lower h(Yax op)site args st p ls rt v z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Sys Hit U P Time Sponge Order Gap)as Lookup.
destruct(Ygbc(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre(Yax op)r ev rec kb Kind(reached_trans _ _ _ _ _ _ Sys Hit)H Exec Flow Before After M Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick Init Safe Pricing Lookup(conj Ix(conj TxOrder(proj1(proj2 Old)))))as((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep).
pose proof(Ygby(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YXd(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- split;[|exists ev,rec;auto].
refine(YghA(dec_clock x)pre ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y4g _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
+intros t Eq Dom Byte.
refine(YhEj start(dec_clock x)pre t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb(YfW6 start x _ _ _ _ _(proj1 Sep0)) (proj1(proj2(proj2 Old)))_ LayoutTick(proj1 Xs)Stack Up Ok Eq Dom Byte).
intros rp par E Bad;exact(Clear rp par(Ygvo(dec_clock x)x rp par eq_refl E)Bad).
+intros en mid rp p Data R Aen Args Call Edge Damage.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(Yey pre en ev rec(eq_sym Data)Stack)as St.
assert(L:Ypu en ev rec).
{ unfold Ypu,Yj;rewrite<-(f_equal fst Data:memory pre=memory en).
exact(YT8 _ _ _ _ Up(YQo _ _ _(proj1(proj1(proj2 Xs))))). }
pose proof(YgbY en mid ev rec(proj1 Men)Aen Fr Gap St L Args Call)as Push.
assert(Cs:YaI(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(C:YaI en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (YhJ pre en ev rec _(eq_sym(f_equal fst Data)) (Y8V(dec_clock x)pre ev rec tail root stack Cs Nest Up)))). }
pose proof(YgcD en mid ev rec tail root stack C Nest Men Aen Fr Gap St L Push)as Entry.
destruct(YgcG input ctxt s0 k en mid ev rec tail root stack D Here Fr Gap L Entry)as(child&next&cm&Now&_&Step&_).
assert(Lift:YBJ(dec_clock x)en ev rec).
{ unfold YBJ,YpO,record_words,Yj.
rewrite<-(f_equal fst Data:memory pre=memory en);exact Up. }
destruct(YhEf(dec_clock x)mid ev rec tail root stack child next rp p pl bs Cs Nest(proj1(proj2(proj1(proj2 Xs))))Now(Ygbz _ _ _ _ _ Lift Step)Edge Damage)as[Cache|(_& -> &Del)].
2:{ exact(YhEi(dec_clock x)pre en mid ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok Data(YhEh input ctxt s0 k en mid ev rec D Here Men Aen Fr Gap St Args Call)Del). }
destruct LayoutTick as(ws&item&labels& (Front&_) &_&_&_&Prefix&_).
pose proof(proj1(proj2(proj2 Ok)ws item kb Prefix))as PreCache.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Hit))as Mh.
pose proof(YpV pre en ws item PreCache(eq_sym Data) (eq_trans(proj2 Men)(eq_trans(eq_sym(proj2 Mh))(eq_sym Dom))) (eq_trans(Qbj.reached_byte_order _ _ _ _ R)(eq_sym Byte)))as EnCache.
exact(YgxB input ctxt s0 k op h en mid ev rec tail root stack ws item(dec_clock x)pl bs D(reached_trans _ _ _ _ _ _ Sys Hit)Op R Entry Front(proj1 Prefix)EnCache Cache).
Qed.
End Setup.
End Qc7W.
Module Qc7X.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QhU Qbbw Qbbv Qbc0 Qnf Qbbz Qbg3 QbYd Qbm8 Qbbk Qbmj Qbmk QT Qag QaF Qbj QaG QfE QGa QbDy QaN QQ QjG Qbd Qac Qqr QJ Qab Qaj QlC QN Qld Qas.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhWf(s:S)r p msg:=Yyi s r p/\ YKe s p msg.
Lemma YhWg(start h t y:S)op value bs pl rows n bo arr tx log buf address msg fence first lo r p:mapped h ->(op=244 \/op=250) ->evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) ->Yl y=Yl t ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo y ->YhWf y r p msg -> (forall pre,evaluate(Ydz(Yh(Yax op)),h)=(None,pre) ->Ygha bs tx msg fence first pre) ->exists pre en mid flag,evaluate(Ydz(Yh(Yax op)),h)=(None,pre) /\ Yx pre=Yx en/\reached(Yh(Yax op))h Ybm en/\ evaluate(Ybm,en)=(Some(panSem.Return flag),mid) /\ Ymy en/\ (YhWf en r p msg \/ (flag=ValWord(n2w 1) /\Yl t=Yl mid/\ YhWf mid r p msg)).
Proof.
intros M Op Run Exit Post(Edge&Loss)Setup.
set(body:=Yh(Yax op))in*.
assert(Args:fst(Ylj body)=fst(Ylj(Ypn op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target YgO[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylj body))QGa.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(YgX3 op body h t value eq_refl Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&R&Call&Recipient&Qg&One&Fp&Mp&Tail&End).
exists pre,en,mid,flag;refine(conj Pre(conj Data(conj R(conj Call(conj Qg _))))).
pose proof(Setup _ Pre)as Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D&_&B&_).
pose proof(Yghb bs tx msg fence first pre en Data(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(Qbj.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct(classic(flag=ValWord(n2w 1)))as[H|Reject].
- right;refine(conj H(conj(One H)_)).
pose proof(eq_trans Exit(One H))as F.
split;[exact(Ygvo y mid r p(eq_sym F)Edge)|].
change(YKe(Yl mid)p msg);rewrite<-F;exact Loss.
- left;destruct New as(Old&ev&rec&Fr&Gap&Live).
pose proof(proj1 Live)as(A&C& (empty&Empty) &_).
pose proof(YgQN en mid ev empty flag(proj1 Me)A Empty Call Reject)as Depth.
refine(Ygvs start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r p Post A C(YgWr ev rec Fr Gap en mid post fin y flag value Me Live Depth Fp Mp Tail(eq_trans Exit End))_ Edge Loss).
rewrite(f_equal globals Exit:globals y=globals t),(f_equal globals End:globals t=globals fin).
transitivity(FLOOKUP(globals post)(strlit "ws")).
+exact(Yap _ _(proj1 ws_pointer_after_init) (QGa.after_started,post)(proj1 Mp)eq_refl _ _ Tail).
+rewrite(f_equal globals Fp:globals post=globals mid).
exact(Yap _ _(proj1 ws_pointer_after_init) (Ybm,en)(proj1 Me)eq_refl _ _ Call).
Qed.
Lemma YhWh(start h t y z u:S)op exn bs pl rows n bo arr tx log buf address msg fence first lo r p:mapped h ->(op=244 \/op=250) ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) -> (forall en,reached(Yh(Yax op))h Ybm en ->Y7 en) ->Yl z=Yl t ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(YwF,z)=(None,u) ->Yl y=Yl u ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo y ->YhWf y r p msg -> (forall pre,evaluate(Ydz(Yh(Yax op)),h)=(None,pre) ->Ygha bs tx msg fence first pre) -> (evaluate(Ydz(Yh(Yax op)),h)=(Some(Exception(strlit "EvmErr")exn),t) /\ YhWf t r p msg) \/exists pre en mid,evaluate(Ydz(Yh(Yax op)),h)=(None,pre) /\ Yx pre=Yx en/\reached(Yh(Yax op))h Ybm en/\ Ymy en/\evaluate(Ybm,en)=(Some(Exception(strlit "EvmErr")exn),mid) /\ Yl t=Yl mid/\ YhWf en r p msg.
Proof.
intros M Op Run Arena Z Err Catch Fin Post(Edge&Loss)Setup.
pose proof(YI _ _ _ _ Run M)as Mt.
set(body:=Yh(Yax op))in*.
assert(Args:fst(Ylj body)=fst(Ylj(Ypn op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target YgO[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylj body))QGa.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(YfQY op body h t exn Op Args Cut M Run)as[Early|(pre&en&mid&Pre&Data&R&Qg&Call&End)].
- left;split;[exact Early|].
destruct(YgWt start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post)as(ev&rec&A&C&W).
refine(Ygvs start t y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r p Post A C W _ Edge Loss).
rewrite(f_equal globals Fin:globals y=globals u),<-(f_equal globals Z:globals z=globals t).
assert(Mz:mapped z)by(change(mapped(Yl z));rewrite Z;exact Mt).
exact(Yap _ _(proj1 ws_pointer_after_init) (YwF,z)(proj1 Mz)eq_refl _ _ Catch).
- right;exists pre,en,mid;refine(conj Pre(conj Data(conj R(conj Qg(conj Call(conj End _)))))).
pose proof(Setup _ Pre)as Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D&_&B&_).
pose proof(Yghb bs tx msg fence first pre en Data(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(Qbj.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct New as(Old&ev&rec&Fr&Gap&Live).
pose proof(proj1 Live)as(A&C&_).
pose proof(YgX5 ev rec Fr Gap en mid exn Me(Arena en R)Live Call)as W.
pose proof(YKZ ev rec mid t End(proj1(proj1 W)))as Wt.
destruct(YgWt start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post)as(e&rt&Et&Ct&Wy).
pose proof(proj1(proj1(proj1 Wt)))as(Ev&Cur&_).
unfold YE in Et,Ev;rewrite Ev in Et;injection Et as<-;rewrite Cur in Ct;injection Ct as<-.
refine(Ygvs start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r p Post A C(Yxp ev rec _ _ _ W(Yxp ev rec _ _ _ Wt Wy))_ Edge Loss).
rewrite(f_equal globals Fin:globals y=globals u).
assert(Mz:mapped z)by(change(mapped(Yl z));rewrite Z;exact Mt).
transitivity(FLOOKUP(globals z)(strlit "ws")).
+exact(Yap _ _(proj1 ws_pointer_after_init) (YwF,z)(proj1 Mz)eq_refl _ _ Catch).
+rewrite(f_equal globals Z:globals z=globals t),(f_equal globals End:globals t=globals mid).
exact(Yap _ _(proj1 ws_pointer_after_init) (Ybm,en)(proj1 Me)eq_refl _ _ Call).
Qed.
End Qc7X.
Module Qc7Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbwO Qbc2 Qnf Qc7X Qc7W Qbg3 Qbm8 Qbbk Qbmj QbmA Qbm9 QT FrameIterationWork Qbj QfE QQ Qbd Qac QJ Qab Qaj QlC QY QN Qld Qas.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhWi(start s y:S)bs pl rows n bo arr tx log buf address msg fence first lo rp p:mapped(dec_clock s) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo y -> (forall en,reached YR(dec_clock s)Ybm en ->Y7 en) ->YhWd bs pl tx msg fence first(dec_clock s) ->YhWf y rp p msg ->YyT(dec_clock s)y(fun op h t r=>Yyi t rp p/\YKe t p msg/\YYS h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhEa s t pl bs p) ->YyT(dec_clock s)y(fun op h t r=>(Yyi t rp p/\YKe t p msg/\YYS h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhEa s t pl bs p) /\(op=240 \/op=241 \/op=242 \/op=245)).
Proof.
intros M Post Arena Setup Damage(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Park&Lost0&W&Ws&Changes) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj(conj Park(conj Lost0(conj W(conj Ws Changes))))_)End))))))))).
enough(Exclude:~(w2n b=244 \/w2n b=250))by(clear - Kind Exclude;lia).
intro Op.
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite E;exact M).
pose proof(fun pre r=>Setup _(w2n b)h pre r Site eq_refl Op Path E)as Step.
assert(Ready:forall pre,evaluate(Ydz(Yh(Yax(w2n b))),h)=(None,pre) ->Ygha bs tx msg fence first pre).
{ intros pre Pre;exact(proj1(Step pre None Pre Logic.I)). }
assert(Clear:forall pre en,evaluate(Ydz(Yh(Yax(w2n b))),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh(Yax(w2n b)))h Ybm en ->YxN en msg).
{ intros pre en Pre Data R.
pose proof(path_mapped _ _ _ _ Mh R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D&_&B&_).
exact(proj1(proj2(Step pre None Pre Logic.I))en Data(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 Mh))(eq_sym D))) (eq_trans(Qbj.reached_byte_order _ _ _ _ R)(eq_sym B))). }
destruct End as[(v&Ret&Fin)|(exn&z&u&Ret&Z&Err&Catch&Fin)].
- destruct(YhWg start h t y(w2n b)v bs pl rows n bo arr tx log buf address msg fence first lo rp p Mh Op(eq_trans Run(f_equal(fun a=>(a,t))Ret))Fin Post Damage Ready)as(pre&en&mid&flag&Pre&Data&R&Call&Args&Loss).
pose proof(Clear pre en Pre Data R)as Good.
destruct Loss as[(Edge&Lost)|(-> &Exit&Bad)];[exact(False_rect _(Good rp p Edge Lost))|].
refine(proj2(proj2(Step pre None Pre Logic.I))en mid rp p Data R(Arena en(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path R)))Args Call(proj1 Bad)_).
change(YhEa(dec_clock s) (Yl mid)pl bs p);rewrite<-Exit.
destruct Changes as[Cache|[Pkt|(No&Old)]].
+left;exact Cache.
+right;left;exact Pkt.
+right;right;split;[exact No|].
intros rp1 Parked;exact(Old rp1(Ygvo(dec_clock s)s rp1 p eq_refl Parked)).
- destruct(YhWh start h t y z u(w2n b)exn bs pl rows n bo arr tx log buf address msg fence first lo rp p Mh Op(eq_trans Run(f_equal(fun a=>(a,t))Ret)) (fun en R=>Arena en(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path R)))Z Err Catch Fin Post Damage Ready)as[(Early&Edge&Lost)|(pre&en&mid&Pre&Data&R&_&_&_&Edge&Lost)].
+exact(proj1(proj2(Step t _ Early eq_refl))t eq_refl eq_refl eq_refl rp p Edge Lost).
+exact(Clear pre en Pre Data R rp p Edge Lost).
Qed.
End Qc7Y.
Module Qc7Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbdx Qnf Qbdv Q7r QbcD QQx Qbdu Qbfw QbgC Qbg3 QbgA QbYn Q8M QC8 QbWV Qbmj Qbm9 QbwS Qbdk QcM Qat Qzr QZ QT Qan QaF FrameIterationWork Qbp QaG QfE Qah QyX QaE Qn2 Qbm Qmf QQ QbF Qac Qai QJ Qab Qaj Q3U QY QN QG Qay QdS Qas.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhWj(s:S):Prop:=forall d op h pre r,reached YR s Yz d ->Yl d=Yl s -> (op=241 \/op=242) ->reached Yz d(Yh(Yax op))h ->Yl h=Yl s ->evaluate(before_mark Yb4(Yh(Yax op)),h)=(r,pre) ->YaZ r ->Ygha bs tx msg fence first pre/\ forall t,Yx pre=Yx t ->memaddrs t=memaddrs pre ->be t=be pre ->YxN t msg.
Lemma YhWk input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb6 x tx ->YeW bs tx msg fence first(dec_clock x) ->YxN x msg ->YhWj(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Clear d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YXf start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjF start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YE x ev)in Ev;unfold YE in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YE in E',Ev;rewrite Ev in E';now injection E').
subst child.
pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(YfN input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YPx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qmf.Ykx(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YE h ev)by(change(YE(Yl h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):YkL bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Ok:YD2(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgcX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Yghx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(YgcU(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YgcS(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YgXw(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgRR(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
destruct(Yghz(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op r ev rec kb D Sys Hit U P Time Sponge Order Op H Exec Flow Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)as(((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep) &Sender&Watch).
pose proof(Ygby(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yj pre msg i=Yj(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YXd(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- split;[|exists ev,rec;auto].
refine(YghA(dec_clock x)pre ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y4g _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- intros t Eq Dom Byte.
refine(YhEj start(dec_clock x)pre t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb(YfW6 start x _ _ _ _ _(proj1 Sep0)) (proj1(proj2(proj2 Old)))_ LayoutTick(proj1 Xs)Stack Up Ok Eq Dom Byte).
intros rp par E Bad;exact(Clear rp par(Ygvo(dec_clock x)x rp par eq_refl E)Bad).
Qed.
End Setup.
End Qc7Z.
Module Qc7a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QhU QbeU Qbbw QbwO Qbc2 Qbbv Qnf Qc7Z QbeZ Qc7X Qbg3 Qbm8 Qbbk QbmA Qbm9 Qbmk Qzr QT Qag QaF FrameIterationWork Qbj Qbp QaG QfE QGP QDV QSL Qbm QaN QQ Qbd Qac QJ Qab Qaj QY QN Qld Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhWl(f:decl 64) (h t:S) (r:option(result 64))msg:Prop:=exists pre u target ev,evaluate(before_mark Yb4(Yh f),h)=(None,pre) /\ caller_path Yb4 target u(Yh f)h/\Yx pre=Yx u/\ YxN u msg/\YgeB f h u t ev r.
Lemma YhWm(start h t y:S)f r bs pl rows n bo arr tx log buf address msg fence first lo rp p: (f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->evaluate(Yh f,h)=(r,t) -> ((exists val,r=Some(panSem.Return val) /\Yl y=Yl t) \/ (exists ex z v,r=Some(Exception(strlit "EvmErr")ex) /\Yl z=Yl t/\ FLOOKUP(locals z)(strlit "err")=Some ex/\evaluate(YwF,z)=(None,v) /\Yl y=Yl v)) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo y -> (forall en,reached(Yh f)h Ybm en ->Y7 en) -> (forall pre rr,evaluate(before_mark Yb4(Yh f),h)=(rr,pre) ->YaZ rr ->Ygha bs tx msg fence first pre/\ forall u,Yx pre=Yx u ->memaddrs u=memaddrs pre ->be u=be pre ->YxN u msg) ->YhWf t rp p msg ->YhWf y rp p msg ->YhWl f h t r msg.
Proof.
intros Kind M Run End Post Arena Setup(Et&Lt) (Ey&Ly).
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v&Eq&_)|(ex&z&q&Eq&_)];[left;now exists v|right;now exists ex]. }
destruct(Ygdr h t f r bs(fun _=>True)Kind Flow Run(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Exec&Data&Path&At&Bind&Exit&_)].
{ destruct(Setup t _ Early eq_refl)as(_&Clear).
exact(False_rect _(Clear t eq_refl eq_refl eq_refl rp p Et Lt)). }
destruct(Setup pre None Exec Logic.I)as(Ok&Clear).
pose proof(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Yghb bs tx msg fence first pre u Data(eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B))Ok)as New.
destruct New as(Old&ev&rec&Fr&Gap&Stack).
pose proof(Clear u Data(eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B)))as Good.
exists pre,u,target,ev;refine(conj Exec(conj Path(conj Data(conj Good _)))).
assert(No:~YwK ev rec u last).
{ intro W.
assert(Same:FLOOKUP(globals last)(strlit "ws")=FLOOKUP(globals u)(strlit "ws")).
{ exact(Yap _ _(proj1 ws_pointer_after_init) (_,u) (proj1 Mu) (proj1(Yaj _ _(proj1 ws_pointer_after_init) (Yh f)h _ u(proj1 M)ltac:(destruct Kind as[->| ->];reflexivity)At))_ _ Bind). }
assert(Fail:YwK ev rec u y ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->False).
{ intros Ref Key.
destruct(Ygvs start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo rp p Post(proj1(proj1 Stack))(proj1(proj2(proj1 Stack)))Ref Key Ey Ly)as(E&L).
exact(Good rp p E L). }
destruct End as[(v&_&Eq)|(ex&z&v&_&Z&Err&Catch&Fin)].
- apply(Fail(Yxp ev rec u last y W(YKZ ev rec last y(eq_trans Eq Exit)(proj1(proj1 W))))).
rewrite(f_equal globals(eq_trans Eq Exit):globals y=globals last);exact Same.
- pose proof(YI _ _ _ _ Bind Mu)as Ml.
destruct(YgWt start last y z v ex bs pl rows n bo arr tx log buf address msg fence first lo Ml(eq_trans Z Exit)Err Catch Fin Post)as(e&rc&E&C&W2).
pose proof(proj1(proj1(proj1 W)))as(A&Cur&_).
unfold YE in E;rewrite A in E;injection E as<-;rewrite Cur in C;injection C as<-.
apply(Fail(Yxp ev rec u last y W W2)).
assert(Mz:mapped z)by(change(mapped(Yl z));rewrite Z,Exit;exact Ml).
rewrite(f_equal globals Fin:globals y=globals v).
transitivity(FLOOKUP(globals z)(strlit "ws")).
+exact(Yap _ _(proj1 ws_pointer_after_init) (YwF,z)(proj1 Mz)eq_refl _ _ Catch).
+rewrite(f_equal globals(eq_trans Z Exit):globals z=globals last);exact Same. }
enough(YgeB f h u last ev r)as(en&mid&val&Eq&Reach&A&G&Gen&E&Addr).
{ exists en,mid,val;exact(conj Eq(conj Reach(conj A(conj G(conj Gen(conj(eq_trans Exit E)Addr)))))). }
destruct Kind as[->| ->].
- destruct call_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,call_tail_shape in At,Bind.
exact(YgeE _ h u last ev rec M Fr Gap Stack No YCK YvG r(or_intror eq_refl)(or_intror eq_refl)Ft At Bind Flow Arena).
- destruct cc_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,cc_tail_shape in At,Bind.
exact(YgeE _ h u last ev rec M Fr Gap Stack No YzV cc_pay r(or_introl eq_refl)(or_introl eq_refl)Ft At Bind Flow Arena).
Qed.
Lemma YhWn(start s y:S)bs pl rows n bo arr tx log buf address msg fence first lo rp p:mapped(dec_clock s) ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo y -> (forall en,reached YR(dec_clock s)Ybm en ->Y7 en) ->YhWj bs tx msg fence first(dec_clock s) ->YhWf y rp p msg ->YyT(dec_clock s)y(fun op h t r=>(Yyi t rp p/\YKe t p msg/\YYS h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhEa s t pl bs p) /\(op=240 \/op=241 \/op=242 \/op=245)) ->YyT(dec_clock s)y(fun op h t r=>(Yyi t rp p/\YKe t p msg/\YYS h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhEa s t pl bs p) /\((op=240 \/op=245) \/ ((op=241 \/op=242) /\YhWl(Yax op)h t r msg))).
Proof.
intros M Post Arena Setup Damage(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Old&Ops) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Old _)End))))))))).
destruct(classic(w2n b=240 \/w2n b=245))as[Yes|No];[now left|right].
assert(Op:w2n b=241 \/w2n b=242)by lia.
split;[exact Op|].
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite E;exact M).
refine(YhWm start h t y(Yax(w2n b))r bs pl rows n bo arr tx log buf address msg fence first lo rp p _ Mh Run End Post(fun en R=>Arena en(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path R))) (fun pre rr Exec=>Setup _(w2n b)h pre rr Site eq_refl Op Path E Exec) (conj(proj1 Old)(proj1(proj2 Old)))Damage).
destruct Op as[->| ->];[now left|now right].
Qed.
End Qc7a.
Module Qc7b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnD QcC Qbdn QbwO Qbc2 Qfk Q4j Qbdx Qnf Qbdv Q7r QbcD Qc7a QQx Qbwj Qbdu QbwP Qbfy Qbg6 Qbfw QbnU QbgC QGQ Qbg9 Qbg8 QbgA QGb QbYn Qbm8 Qbbk QbwR QC8 QbWV Qbmj QbmA QbmO QbdV Qbdk Qr2 QcM Qat QZ QT QbZ Qan QaF FrameIterationWork Qbj QbR QaG QfE Qah QyX QaE Qn2 Qbm Qmf QQ QbF Qac Qai QJ QaW Qab Qaj QY QN QG Qay Qld QdS Qas.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhWo input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb6 x tx ->YeW bs tx msg fence first(dec_clock x) ->forall d op h t rv rp p,reached YR(dec_clock x)Yz d ->Yl d=Yl(dec_clock x) -> (op=241 \/op=242) ->reached Yz d(Yh(Yax op))h ->Yl h=Yl(dec_clock x) -> (forall site,reached YR(dec_clock x)Ybm site ->Y7 site) ->YhWl(Yax op)h t rv msg ->Yyi t rp p ->YhEa x t pl bs p ->False.
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old d op h t rv rp p LocalSite Frame Op LocalHit H Arenas(pre&u&target&e&Exec&Path&Eq&_&en&mid&value&Ret&Reach&Act&Data&Gen&Out&Addresses&_)Edge Damage.
assert(Flow:YaZ(@None(result 64)))by exact Logic.I.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YXf start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjF start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YE x ev)in Ev;unfold YE in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YE in E',Ev;rewrite Ev in E';now injection E').
subst child.
pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(YfN input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YPx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qmf.Ykx(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YE h ev)by(change(YE(Yl h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):YkL bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Ok:YD2(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgcX(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Yghx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(YgcU(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YgcS(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YgXw(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgRR(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
destruct(Yghz(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op None ev rec kb D Sys Hit U P Time Sponge Order Op H Exec Flow Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)as(((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep) &Sender&Watch).
pose proof(Ygby(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(Arenas en(reached_trans _ _ _ _ _ _ LocalSite(reached_trans _ _ _ _ _ _ LocalHit Reach)))as Aen.
assert(Same:Yx en=Yx pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(Yey pre en ev rec Same Stack)as St.
pose proof(YT8 _ _ _ _ Up(YQo _ _ _(proj1(proj1(proj2 Xs)))))as Log.
assert(L:Ypu en ev rec)by(unfold Ypu,Yj;rewrite(f_equal fst Same:memory en=memory pre);exact Log).
assert(Cs:YaI(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Chain:YaI pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Y8V(dec_clock x)pre ev rec tail root stack Cs Nest Up))). }
destruct LayoutTick as(ws&item&labels&Work&_&_&_&Prefix&_&Regions).
destruct(Y6i pre bs pl rows n bo arr tx log buf address msg fence first lo labels(proj1(proj2 Ok)labels Regions) (proj1 IxPre)OrderPre Marks)as(Tables&Journal).
pose proof(Y1z(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:YA8 en).
{ refine(Y5j _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(YZ3 h pre u ev(Yax op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Kind Mh Fr Eh Path Tables Journal Input). }
pose proof(Yght pre en mid ev rec tail root stack Men Aen Same Fr Gap Stack Chain Nest Log Rows Gen)as Entry.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as Clock.
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low.
destruct(Yghv input ctxt s0 k lower en mid ev rec tail root stack D U P Low Gen Here Fr Gap L Entry)as(child&next&cm&Now&_&Step&_).
assert(Lift:YBJ(dec_clock x)en ev rec).
{ unfold YBJ,YpO,record_words,Yj.
rewrite(f_equal fst Same:memory en=memory pre);exact Up. }
assert(Dmg:YhEa(dec_clock x)mid pl bs p).
{ unfold YhEa,YgvG,Y9x,YhEY,Yj in Damage.
rewrite(f_equal memory Out:memory t=memory mid)in Damage.
destruct Damage as[(w&q&Live0&Rest)|[Bad|[Inactive NoneParked]]].
- left;exists w,q;split;[exact(YpV x(dec_clock x)w q Live0 eq_refl eq_refl eq_refl)|exact Rest].
- right;left;exact Bad.
- right;right;split;[exact Inactive|].
intros j E;exact(NoneParked j(Ygvo(dec_clock x)x j p eq_refl E)). }
destruct(YhEf(dec_clock x)mid ev rec tail root stack child next rp p pl bs Cs Nest(proj1(proj2(proj1(proj2 Xs))))Now(Ygbz _ _ _ _ _ Lift Step) (Ygvo t mid rp p(eq_sym Out)Edge)Dmg)as[Cache|(_& -> &Del)].
2:{ exact(YhEi(dec_clock x)pre en mid ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok(eq_sym Same) (YhFC input ctxt s0 k lower en mid ev rec D Here Men Aen Fr Gap St Rows U P Low Gen)Del). }
pose proof(proj1(proj2(proj2 Ok)ws item kb Prefix))as PreCache.
pose proof Cache as(w&q&Other&_&Base&Fit&_).
destruct(live_cache_unique(dec_clock x)ws item w q(proj1 Prefix)Other)as(-> & ->).
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YVB h pre u en ev(Yax op)target bs tx msg fence first Kind Mh Fr Eh Path Eq Addresses Input)as Keys.
pose proof(YpV pre en ws item PreCache Same De Be)as(hp1&_&_&_&Floor&Name&_).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
destruct(YgxZ pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws sys input ctxt s0 k lower en mid ev rec tail root stack D U P Sys At ltac:(unfold sourceBase in Floor;lia)ltac:(lia)Work(proj1 Work)Name Same De Be Clock BaseLow Tables Journal Keys Entry Dt Bt)as(_&Band).
exact(Ygxa(dec_clock x)pre mid ws item pl bs(proj1 Prefix)PreCache Band Cache).
Qed.
Lemma YhWp y rp p input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Y7 x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbX start x ->Yfh bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb6 x tx ->YeW bs tx msg fence first(dec_clock x) -> (forall site,reached YR(dec_clock x)Ybm site ->Y7 site) ->YyT(dec_clock x)y(fun op h t r=>(Yyi t rp p/\YKe t p msg/\YYS h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhEa x t pl bs p) /\((op=240 \/op=245) \/ ((op=241 \/op=242) /\YhWl(Yax op)h t r msg))) ->YyT(dec_clock x)y(fun op h t r=>(Yyi t rp p/\YKe t p msg/\YYS h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhEa x t pl bs p) /\(op=240 \/op=245)).
Proof.
intros D start main U P Sys Iter Time Sponge KeyGap Before After Arena Layout Sep Bank Joint Fields Old Arenas(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Facts&Ops) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Facts _)End))))))))).
destruct Ops as[Yes|(Op&Push)];[exact Yes|exfalso].
destruct Facts as(Edge&_&_&_&Damage).
exact(YhWo input ctxt s0 k sys lower x kb D U P Sys Iter Time Sponge KeyGap Before After Arena Layout Sep Bank Joint Fields Old _(w2n b)h t r rp p Site eq_refl Op Path E Arenas Push Edge Damage).
Qed.
End Setup.
End Qc7b.
Module Qc7c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Q7r Qbfv QGb QC8 QbmA Qbm9 QbdV Qhv QbZ QbR QaG Q3U Qa3 QiA.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhWq(start s pre t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:Yv6 start s bs tx msg fence first ->YVK bs tx msg fence first s ->YxN s msg ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaB s ev rec ->YBJ s pre ev rec ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w t ->record_words pre t rec ->YxN t msg.
Proof.
intros(((e&top&tail&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain)Read Clear(ws&item&L&_&_&_&Loc&Prefix&_) ((A&C&_) &_)Up(((_& ((Et&Ct&_) &_) &_) & ((_&Cache) &_) &_&_&Hi) &_)Keep r p(e1&rec1&tail1& (A1&C1&Sp) &Edge)Loss.
unfold YE in Act,A,Et;rewrite A in Act;injection Act as<-.
rewrite C in Cur;injection Cur as<-.
rewrite Et in A1;injection A1 as<-;rewrite Ct in C1;injection C1 as<-.
assert(Cs:YaI s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(Yqp s t ev rec _ _ Spill(proj1(YqF _ _ _ _ _ N)))as Trans.
assert(V:spill_chain t ev rec((ev,rec)::tail)).
{ apply Trans;intros q([(i&Small& ->)|Above] &_).
- exact(eq_trans(Keep i ltac:(lia))(proj1(proj2 Up)i ltac:(lia))).
- exact(Hi q Above). }
pose proof(Ymq t ev rec _ V _ Sp)as Same;injection Same as<-.
destruct(Full ev rec tail Cs)as((_&_& (_&Tf&_) &_) &_).
pose proof(proj1 Prefix)as Live.
pose proof Live as(hp&Ptr&_).
refine(Ygun s t ev rec tail root stack r p bs pl tx msg fence first hp ws item item Cs N Tf Edge Hi(Chain ev rec tail Cs)Read Clear Ptr Live Loc _(proj1(Cache ws item kb Prefix))Loss).
intros X Away _;exact Away.
Qed.
End Qc7c.
Module Qc7d.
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
Import QhU Qbcv QZZ Qbbw Qbbv Qnf Qbm8 Qbbk Qbm9 Qbmk Qag QbZ QaF Qao QaG Qbm QQ Qab QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhWr(start h t y u en mid a last:S)second ev rec r bs pl rows n bo arr tx log buf address msg fence first lo rp p:YfY start bs pl rows n bo arr tx log buf address msg fence first lo y ->Yyi y rp p ->YKe y p msg ->mapped h ->evaluate(creation_body second,h)=(r,t) -> ((exists v,r=Some(panSem.Return v) /\Yl y=Yl t) \/ (exists ex z q,r=Some(Exception(strlit "EvmErr")ex) /\Yl z=Yl t/\ FLOOKUP(locals z)(strlit "err")=Some ex/\evaluate(YwF,z)=(None,q) /\Yl y=Yl q)) ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->Y21 u en mid t r ->Yl mid=Yl last ->YaB a ev rec ->YxN a msg ->FLOOKUP(globals a)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") ->YwK ev rec a last ->False.
Proof.
intros Head Edge Damage M Run End Me Fr Gap Out Exit St Clear World Reject.
assert(Fl:YaZ r)by(destruct End as[(v& -> &_)|(ex&w&q& -> &_)];[exact I|reflexivity]).
pose proof(YgZi u en mid t a last ev rec r Me Fr Gap Fl Out Exit Reject)as Back.
assert(W:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals a)(strlit "ws")).
{ rewrite World;exact(Yap _ _(proj1 ws_pointer_after_init)(creation_body second,h) (proj1 M)ltac:(destruct second;reflexivity)_ _ Run). }
enough(R:YwK ev rec t y/\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals t)(strlit "ws")).
{ destruct(Ygvs start a y ev rec bs pl rows n bo arr tx log buf address msg fence first lo rp p Head(proj1(proj1 St)) (proj1(proj2(proj1 St))) (Yxp ev rec a t y Back(proj1 R)) (eq_trans(proj2 R)W)Edge Damage)as(E&Bad).
exact(Clear rp p E Bad). }
destruct End as[(v&_&Fin)|(exn&z&q&_&Z&Err&Catch&Fin)].
- split;[exact(YKZ ev rec t y Fin(proj1(proj1 Back)))|now rewrite(f_equal globals Fin:globals y=globals t)].
- pose proof(YI _ _ _ _ Run M)as Mt.
destruct(YgWt start t y z q exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Head)as(e&cr&A&C&R).
pose proof(proj1(proj1(proj1 Back)))as(E&Cur&_).
unfold YE in E,A;rewrite E in A;injection A as<-.
rewrite Cur in C;injection C as<-.
split;[exact R|].
rewrite(f_equal globals Fin:globals y=globals q),<-(f_equal globals Z:globals z=globals t).
assert(Mz:mapped z)by(change(mapped(Yl z));rewrite Z;exact Mt).
exact(Yap _ _(proj1 ws_pointer_after_init) (YwF,z)(proj1 Mz)eq_refl _ _ Catch).
Qed.
End Qc7d.
Module Qc7e.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QY8 QgW Qblh Q7r QdU QC8 Q1d Qr2 Qat QT QD4 QU QaF Qao QyM QaE QQ Qa9 Qac QJ QY QN QG.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhWs input ctxt s0 k d kb ev rec(u t:S)v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)u ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Ycv bs tx msg fence first u addr ->Live ev rec(ev+n2w 112)%w u ->evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory u a.
Proof.
intros D start Site Path Order Before After Layout Fr Gap M Arg Key LiveU Run.
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct LiveU as(((_&Stack&_) & ((Rows&_) &_) & ((Ix&_) &Fields&Links) &_) &_).
pose proof(Rows L Seed)as At.
destruct(Y6i u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)as((RM&Index&Floor&All) &J).
destruct At as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&_&Cap&_).
pose proof RM as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YkZ input ctxt s0 k d _ u D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
assert(Range:YoB tx addr \/Yci u bs tx msg fence first addr).
{ destruct Key as[[Low|High]|Own];[left;left;lia|left;now right|now right]. }
destruct(YgxJ u t bs pl rows n bo arr tx log builder msg fence first v addr M RM Index Floor All Order K Before After J Cap Arg Range Run)as(_&_&_&_&_&_&Early).
intros a Low Upper;exact(Early a(conj Low Upper)).
Qed.
Lemma YhWt input ctxt s0 k d kb ev rec(post u after:S)addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d after_sender post ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped post ->Live ev rec(ev+n2w 112)%w u ->Ygtf s bs pl rows n bo arr tx log buf address msg fence first lo post u after ev rec addr ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory after a=memory u a.
Proof.
intros D start Site Path Order Before After Layout Fr Gap Mp Lu(_&At&A&Key&v&t&Edit&E)q Low Upper.
rewrite(f_equal memory E:memory after=memory t).
exact(YhWs input ctxt s0 k d kb ev rec u t v addr D Site(reached_trans _ _ _ _ _ _ Path At)Order Before After Layout Fr Gap(path_mapped _ _ _ _ Mp At)A Key Lu Edit q Low Upper).
Qed.
End Loss.
End Qc7e.
Module Qc7f.
Import string.
Import mlstring.
Import lemmas.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QnD QbwO QbWZ Q7r QbwP QbnU Qbfv QGb Qbbl QC8 Qbm9 QbdV Qhv QbZ Qaa QbR QaG QbF Q3U Qa3 QiA Qru.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhWu(start s pre u t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:Yv6 start s bs tx msg fence first ->YVK bs tx msg fence first s ->YxN s msg ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaB s ev rec ->YBJ s pre ev rec ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w u ->record_words pre u rec ->YaB t ev rec -> (forall q,w2n rec<=w2n q ->memory t q=memory u q) -> (forall q,88<=w2n q ->w2n q+8<=w2n bs ->memory t q=memory u q) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->YxN t msg.
Proof.
intros FullHead Read Clear Layout((A&C&_) &_)Up(((_&_&_) & ((_&Cache) &_) &_&_&Hi) &_)Keep((Et&Ct&_) &_)High Band World Good r p(e1&rec1&tail1& (A1&C1&Sp) &Edge)Loss.
pose proof FullHead as(((e&top&tail&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain).
pose proof Layout as(ws&item&labels&_&_&_&Loc&Prefix&_).
unfold YE in Act,A,Et;rewrite A in Act;injection Act as<-.
rewrite C in Cur;injection Cur as<-.
rewrite Et in A1;injection A1 as<-;rewrite Ct in C1;injection C1 as<-.
assert(Cs:YaI s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(Yqp s t ev rec _ _ Spill(proj1(YqF _ _ _ _ _ N)))as Trans.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
assert(AboveAll:YpO s t ev).
{ intros q I;rewrite High by lia;exact(Hi q I). }
assert(V:spill_chain t ev rec((ev,rec)::tail)).
{ apply Trans;intros q([(i&Small& ->)|Above] &_).
- rewrite High by(rewrite Yo by(pose proof(w2n_lt ev);lia);lia).
exact(eq_trans(Keep i ltac:(lia))(proj1(proj2 Up)i ltac:(lia))).
- exact(AboveAll q Above). }
pose proof(Ymq t ev rec _ V _ Sp)as Same;injection Same as<-.
destruct(Full ev rec tail Cs)as((_&_& (_&Tf&_) &_) &_).
destruct(YhEb start s t bs pl rows n bo arr tx log buf address msg fence first lo kb p World Layout FullHead Read Good Clear Loss)as[Change|[Diff|(_&No)]].
- refine(Ygxa s u t ws item pl bs(proj1 Prefix) (proj1(Cache ws item kb Prefix))_ Change).
intros q Low Top;apply Band;[|exact Top].
pose proof(proj1 Prefix)as(_&_&_&_&Floor&_);unfold sourceBase in Floor;lia.
- destruct(YgWF root stack ev rec tail r p N Edge)as(prev&I&_).
destruct(Ymt _ _ _ _ _ N p prev I)as(Gap0&Fr0).
exact(YhEe s t ev p prev AboveAll Fr0 Gap0(Tf p prev I)Diff).
- apply(No r);exists ev,rec,tail;auto.
Qed.
End Qc7f.
Module Qc7g.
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
Import QbcT QbcU QHE Qblc Qblg Qbld QJb Qbbv Q7r Qat QZ QU Qao Q6L QaE QQ Qac QJ QY QN Qblf.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Watched:=(creation_watched s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhWv post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Watched ev rec post ->YgYQ s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o -> (exists v,Live ev rec(ev+n2w 112)%w v/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yj v ev i=Yj post ev i) /\YwK ev rec v last) \/YgtX s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o.
Proof.
intros M Fr Gap Before After F Old(v&final&At&Key&L&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(YgYf ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St)) (reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YSx post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Rec(conj Fields _))).
assert(Back:YwK ev rec v final).
{ refine(YgWn ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Ykb List.In]in*;tauto. }
exact(Yxp ev rec v final last Back(YKZ ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(YgYT s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(YgtW post v u ev rec Fr Gap High Move)as(Rec&Fields).
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj _(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exact(creation_watch_gas s bs pl rows n bo arr tx log buf address msg fence first lo v u ev rec Fr Gap(YgtP s bs pl rows n bo arr tx log buf address msg fence first lo post v ev rec Fr Gap Old L High)Lu Move).
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qc7g.
Module Qc7h.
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
Import QhU QbfA QbcT Qbcc Qbcq QbcB QbcU QY8 Qbc7 Qbcu QBJ Qbcv QbdQ QZZ QbcA Qbc6 QbdS QVL Qc7c Qc7d QbdU QbwO Qbc2 Qbbv QbWZ Qc7e Qc7f Qnf Q7r Qbcs QbgH QbgN Qbg1 Qbfw QbgP Qbfv QdU QGb Qbm8 Qbbk QC8 QbmA Qbm9 Qat QZ QT Qag Qaw QvH Qan QaF Qaa FrameIterationWork QbL Qao QaG Qah QaE QbEz Qcm QaN QQ Qa9 Qac Qai QJ Qab Q3U QY QN QG.
Import Qblh Qblv Qblc Qblg Qc7g Qblf.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(Yfy s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ready:=(YghT bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(YeW bs tx msg fence first).
Definition YhWw:=Ygu3 s bs pl rows n bo arr tx log buf address msg fence first lo.
Theorem YhWx(base y d h t:S)rp p r second input ctxt s0 k sys lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yv6 start s bs tx msg fence first ->YVK bs tx msg fence first s ->YxN s msg ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->YfY base bs pl rows n bo arr tx log buf address msg fence first lo y ->Yyi y rp p ->YKe y p msg ->reached YR s Yz d ->Yl d=Yl s ->reached Yz d(creation_body second)h ->Yl h=Yl s ->evaluate(creation_body second,h)=(r,t) -> ((exists v,r=Some(panSem.Return v) /\Yl y=Yl t) \/ (exists ex w q,r=Some(Exception(strlit "EvmErr")ex) /\Yl w=Yl t/\ FLOOKUP(locals w)(strlit "err")=Some ex/\evaluate(YwF,w)=(None,q) /\Yl y=Yl q)) ->Launch h ->YgiJ bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->YhWw h t second r.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout Full Saved Clean Packet Head Edge Damage Site Frame Via E Run End Good.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Iter Site)Via)as Handler.
intros(pre&u&ls&rt&mid&o&Exec&Eq&Origin&Entry&At&Out&Setup&Body&Flow&Get).
pose proof Setup as(ev&rec&Fr&Gap&Stack&PreStack&Slot&_&Quiet&_& (Current&_) &_& (tail&root&stack&_&_&hp&_&_&_&_&_&Up&_) &LivePre&Early&Resume&Commit&_).
pose proof(proj1(proj1 PreStack))as Act.
destruct(Get ev Act)as(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A& (Key&pm&Ptr&MsgAt) &Read&Post&Tail&Exit).
assert(OriginKey:Ycv bs tx msg fence first s addr).
{ pose proof(Yn6 bs tx msg fence first h s(eq_sym E)Good)as Initial.
destruct(proj1 Initial ev(proj1(proj1 Stack)))as(pm0&addr0&P0&A0&K0&_).
destruct Current as(pm1&addr1&P1&_&A1&B1&_).
unfold Yj in P0,A0,P1,A1,Slot,Ptr,MsgAt,B1.
rewrite(f_equal memory E:memory h=memory s)in P1,A1.
rewrite<-(f_equal memory Eq:memory pre=memory(set_locals ls(dec_clock u)))in Ptr,MsgAt.
rewrite Slot,P0 in Ptr;injection Ptr as<-.
rewrite P0 in P1;injection P1 as<-.
rewrite A0 in A1;injection A1 as<-.
rewrite B1 in MsgAt;now injection MsgAt as<-. }
exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
split;[exact Exec|];split;[exact Eq|];split;[exact Origin|];split;[exact Entry|];split;[exact At|].
split;[exact Out|];split;[exact Setup|];split;[exact Body|];split;[exact Flow|].
split;[exact Act|];split;[exact Fr|];split;[exact Gap|];split;[exact PreStack|].
split;[exact Caller|];split;[exact Visit|];split;[exact Read|];split;[exact Post|];split;[exact Tail|];split;[exact Exit|].
pose proof(YgtV s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(reached_trans _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as Slots.
destruct(YgiW s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(reached_trans _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L&Record&Fields&Zero&Preserve&Transfer).
assert(AllSlots:forall i,(i=168 \/i=176) \/i=88 \/i=16 \/i=232 ->Yj(set_var(strlit "sender")val(set_locals(locals x)z))ev i=Yj pre ev i).
{ intros i[old|[logslot|roomslot]];[apply Fields;tauto|apply Fields;tauto|apply Slots;assumption]. }
assert(Rpre:forall i,i<=96 ->Yj(set_var(strlit "sender")val(set_locals(locals x)z))rec i=Yj pre rec i).
{ intros i I;apply Record;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Resume _ L Rpre(fun i I=>Fields i(or_introl I)))as Go.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
pose proof(YgtL s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(reached_trans _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read Quiet)as WatchPost.
split;[exact WatchPost|].
assert(NoRefund:forall a,Live ev rec(ev+n2w 112)%w a ->record_words pre a rec ->YwK ev rec a last ->False).
{ intros a La Ra Reject.
refine(YhWr base h t y u _ mid a last second ev rec r bs pl rows n bo arr tx log buf address msg fence first lo rp p Head Edge Damage Mh Run End Me Fr Gap Out Exit(proj1(proj2(proj1(proj1 La)))) (YhWq start s pre a ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb Full Saved Clean Layout Stack Up La Ra)_ Reject).
destruct Layout as(ws&item&labels&_&_&_&_&Prefix&_).
pose proof(proj1 Prefix)as(_&_&_&_&_&Name&_).
pose proof La as((_& ((_&Cache) &_) &_) &_).
pose proof(proj1(Cache ws item kb Prefix))as(_&_&_&_&_&NameA&_).
now rewrite(f_equal globals E:globals h=globals s),NameA,Name. }
destruct(YgZh _ _ ev rec o Mp Fr Gap St Flow Tail)as[Reject|Warm].
{ exfalso;exact(NoRefund _ L Rpre Reject). }
assert(Cap:Yj x ev 216=panSem.Word(n2w 0)).
{ refine(YgbL _ _ _(proj1 Me)_ _ Caller).
- unfold YE;rewrite<-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact Act.
- unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact(proj1(proj2(proj2(proj1 PreStack)))). }
refine(conj(conj L(conj Record(conj Go(conj Warm(conj AllSlots(eq_trans Zero Cap))))))_).
destruct(YgZg h u x z second ls rt val Mh Origin Entry Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Yde prior ca q Hp Q)as Equal;subst q.
exists prior,ca;refine(conj Cut(conj BeforeAlloc(conj Hp(conj Align(conj(Room Bound)(conj Limit(conj LocalKey(conj Clear _)))))))).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yab _ _ _ D);reflexivity. }
pose proof(YHM start _ Yz M0 Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Iter Site)))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb5 h Yc2 Yc1 YG).
{ unfold Yb5;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals Frame:globals d=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(YgbF h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first Mh ScratchH Origin Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgbJ h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak Mh ScratchH Origin Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
refine(conj Allocated(conj(Transfer ca Safe)_)).
pose proof(YgYR s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow(YgY2 s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Stack Before After LocalKey(Transfer ca Safe)L Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Warm))as Alive.
split;[exact Alive|].
destruct(YhWv s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Before After Flow WatchPost Alive)as[(v&Lv&Rec&Handles&Reject)|Done].
2:{ enough(ExitCase:exists hit,Ygtg s bs pl rows n bo arr tx log buf address msg fence first lo(set_var(strlit "sender")val(set_locals(locals x)z))last ev rec ca o hit).
{ destruct ExitCase as([] &Case);[|exact Case].
destruct Case as(q&after&stop&who&Edit&Lq&RecQ&_&_&_&StA&Hi&_&_&_&_&Next&RunA&Last).
pose proof(YhWt s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec _ q after who D(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Iter Site)) (reached_trans _ _ _ _ _ _ Via(reached_trans _ _ _ _ _ _ At Post))Order Before After Layout Fr Gap Mp Lq Edit)as Band.
assert(World:FLOOKUP(globals after)(strlit "ws")=FLOOKUP(globals h)(strlit "ws")).
{ exact(proj2(Yaj _ _(proj1 ws_pointer_after_init) (creation_body second)h _ after(proj1 Mh)ltac:(destruct second;reflexivity) (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Post Next)))). }
assert(OldQ:record_words pre q rec).
{ intros i I;refine(eq_trans _(Rpre i I));apply RecQ;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
pose proof(YhWu start s pre q after ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb Full Saved Clean Layout Stack Up Lq OldQ StA Hi Band(eq_trans World(f_equal(fun g=>FLOOKUP g(strlit "ws"))(f_equal globals E:globals h=globals s)))Packet)as SafeA.
pose proof(YgfY after stop ev rec o(path_mapped _ _ _ _ Mp Next)Fr Gap StA Flow RunA)as Refund.
exfalso;exact(YhWr base h t y u _ mid after last second ev rec r bs pl rows n bo arr tx log buf address msg fence first lo rp p Head Edge Damage Mh Run End Me Fr Gap Out Exit StA SafeA World(Yxp ev rec after stop last Refund(YKZ ev rec stop last Last(proj1(proj1 Refund))))). }
refine(Ygth s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last _ ca o D Sys(reached_trans _ _ _ _ _ _ Iter Site) (reached_trans _ _ _ _ _ _ Via(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack _).
refine(Ygte s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Gap Before After Flow _).
refine(Ygtc s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Before After Layout Mp Fr Gap Stack Align _).
exact(Ygta s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow Done). }
exfalso;refine(NoRefund v Lv _ Reject).
intros i I;refine(eq_trans _(Rpre i I));apply Rec;rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
Qed.
Theorem YhWy(base y origin:S)rp p input ctxt s0 k sys lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yv6 start s bs tx msg fence first ->YVK bs tx msg fence first s ->YxN s msg ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->YfY base bs pl rows n bo arr tx log buf address msg fence first lo y ->Yyi y rp p ->YKe y p msg ->Launch s ->YyT(s)y(fun op h t r=>(Yyi t rp p/\YKe t p msg/\YYS h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhEa origin t pl bs p) /\((op=240/\YgiJ bs pl rows n bo arr tx log buf address msg fence first lo s h t false r) \/ (op=245/\YgiJ bs pl rows n bo arr tx log buf address msg fence first lo s h t true r))) ->YyT(s)y(fun op h t r=>(Yyi t rp p/\YKe t p msg/\YYS h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhEa origin t pl bs p) /\((op=240/\YhWw h t false r) \/ (op=245/\YhWw h t true r))).
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout Full Saved Clean Packet Head Edge Damage Old(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Facts&Ops) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Facts _)End))))))))).
pose proof(Yn6 bs tx msg fence first s h E Old)as Good.
destruct Ops as[(Op&Sender)|(Op&Sender)];rewrite Op in Path,Run.
- left;split;[exact Op|].
exact(YhWx base y _ h t rp p r false input ctxt s0 k sys lower kb D Sys Iter U P Time Floor Order Before After Layout Full Saved Clean Packet Head Edge Damage Site eq_refl Path E Run End Good Sender).
- right;split;[exact Op|].
exact(YhWx base y _ h t rp p r true input ctxt s0 k sys lower kb D Sys Iter U P Time Floor Order Before After Layout Full Saved Clean Packet Head Edge Damage Site eq_refl Path E Run End Good Sender).
Qed.
End Loss.
End Qc7h.
Module Qc7i.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QnD Qbkk QbwO QbWZ QbwP QbnU Qbfv QZ Qbbl QC8 Qbm9 Qhv QbZ QbR QaG QbF Q3U Qa3 QiA Qru.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhWz(start s t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:Yv6 start s bs tx msg fence first ->YVK bs tx msg fence first s ->YxN s msg ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaB s ev rec ->YaB t ev rec -> (forall i,i<64 ->(rec+n2w i)%w<>(rec+n2w 32)%w ->Yj t rec i=Yj s rec i) ->YpO s t ev ->Ygrq s t bs pl rows n bo arr tx log buf address msg fence first lo kb ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->YxN t msg.
Proof.
intros FullHead Read Clear Layout((A&C&_) &_) ((Et&Ct&_) &_)Keep AboveAll Step World Good r p(e1&rec1&tail1& (A1&C1&Sp) &Edge)Loss.
pose proof FullHead as(((e&top&tail&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain).
pose proof Layout as(ws&item&labels&_&_&Placed&Loc&Prefix&Sep&Rows).
unfold YE in Act,A,Et;rewrite A in Act;injection Act as<-.
rewrite C in Cur;injection Cur as<-.
rewrite Et in A1;injection A1 as<-;rewrite Ct in C1;injection C1 as<-.
assert(Cs:YaI s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(Yqp s t ev rec _ _ Spill(proj1(YqF _ _ _ _ _ N)))as Trans.
assert(V:spill_chain t ev rec((ev,rec)::tail)).
{ apply Trans;intros q([(i&Small& ->)|Above] &Away).
- exact(Keep i ltac:(lia)Away).
- exact(AboveAll q Above). }
pose proof(Ymq t ev rec _ V _ Sp)as Same;injection Same as<-.
destruct(Full ev rec tail Cs)as((_&_& (_&Tf&_) &_) &_).
destruct(YhEb start s t bs pl rows n bo arr tx log buf address msg fence first lo kb p World Layout FullHead Read Good Clear Loss)as[Change|[Diff|(_&No)]].
- destruct(Step ws item labels Placed Sep Rows Prefix)as(_&End).
exact(Ygxa s t t ws item pl bs(proj1 Prefix) (proj1 End) (fun _ _ _=>eq_refl)Change).
- destruct(YgWF root stack ev rec tail r p N Edge)as(prev&I&_).
destruct(Ymt _ _ _ _ _ N p prev I)as(Gap0&Fr0).
exact(YhEe s t ev p prev AboveAll Fr0 Gap0(Tf p prev I)Diff).
- apply(No r);exists ev,rec,tail;auto.
Qed.
End Qc7i.
Module Qc7j.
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
Import QZZ Qbm0 Qblv Qc7i QbwO Qbc2 QbWZ Qbfv Qbm8 Qbbk QC8 QbmA Qbm9 Qat QT Qan QaF FrameIterationWork QbU Qah QaE QQ Qa9 Qac Qai QJ QaW Q3U QY QN QG Qay.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Lost:=(Ygu3 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhX0(y origin:S)rp p input ctxt s0 k sys lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yv6 start s bs tx msg fence first ->YVK bs tx msg fence first s ->YxN s msg ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->YyT(s)y(fun op h t r=>(Yyi t rp p/\YKe t p msg/\YYS h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhEa origin t pl bs p) /\((op=240/\Lost h t false r) \/ (op=245/\Lost h t true r))) ->YyT(s)y(fun op h t r=>(exists v,r=Some(panSem.Return v)) /\(Yyi t rp p/\YKe t p msg/\YYS h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhEa origin t pl bs p) /\((op=240/\Lost h t false r) \/ (op=245/\Lost h t true r))).
Proof.
intros D start main Sys Iter U P Time Floor Order Before After KeyGap Layout Full Saved Clean Packet(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Facts&Ops) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj _(conj Facts Ops))End))))))))).
destruct End as[(v&R&_)|(ex&z&u&Err&_)];[now exists v|].
exfalso.
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Dispatch Path))as Handler.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Handler)as Mh.
destruct Facts as(Edge&Loss&_&World&_).
assert(Reject:forall second,reached Yz(Ybg(YaX s)pc)(creation_body second)h ->Lost h t second r ->False).
{ intros second Via L.
destruct(YguD input ctxt s0 k sys _ s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Time(N.le_trans _ _ _ Time(YaP _ _ _ _ Dispatch))Layout eq_refl Mh Floor Order KeyGap After L(ex_intro _ ex Err))as(ev&rec&Orig&Now&Keep&High&_&Step).
exact(YhWz start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb Full Saved Clean Layout Orig Now(fun i I _=>Keep i ltac:(lia))High Step(eq_trans World(f_equal(fun g=>FLOOKUP g(strlit "ws"))(f_equal globals E:globals h=globals s)))Packet rp p Edge Loss). }
destruct Ops as[(Op&L)|(Op&L)];rewrite Op in Path.
- exact(Reject false Path L).
- exact(Reject true Path L).
Qed.
End Loss.
End Qc7j.
Module Qc7k.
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
Import QhU QDI QZZ Qbnf QxL QJO Qblv Qbfh QJP Qbwo Qbwq Qbfg QA3 QbWZ QbgR Qbg9 Qbg8 Qbfv QdU Qb3 QbmU QC8 Qbm9 QeB Qat QZ QT Qag Qan Qc1 QaF Qaa QbL Qbj QaG Qah QaE QQ Qa9 Qac Qai QJ QaW Qab Qaj Q3U QY QN QG Qay Qae Qba Qas.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhX1 input ctxt s0 k sys d(s h t:S)second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(creation_body second)h ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yl d=Yl s ->mapped h ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ygu3 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r -> (exists x,r=Some(panSem.Return x)) ->Yv6 boot s bs tx msg fence first ->YVK bs tx msg fence first s ->YxN s msg ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YxN t msg.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret Full Read Clear Packet World.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YhFH input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret)as(a&z&last&ev&rec&ca&sender&sp&m&v&Reach&Eval&Back&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&Orig&ActiveA&RoomA&Saved&Above&Commit&LayoutZ).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(Yggg Yz d z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YZj input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWE op opened entry m ca ev rec child cr Mop ltac:(change(Y7(Yl op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YNE bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YWD op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:YnX z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya3 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yj;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach(proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper by(rewrite Yo by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgU z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Start:Yzn entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(Yghu input ctxt s0 k lower entry final child cr m out D U P TimeE(reached_trans _ _ _ _ _ _ Site At)Act C Fc Bottom Gap Link Start Call)as(Active&Continuation&Watch&Extra&ChildMsg).
pose proof(eq_trans(f_equal(@Yx _)Back:Yx t=Yx last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(AboveChild:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite Yo in I by lia;lia. }
assert(Live:Yjd t cr ev rec(n2w 2)m).
{ assert(Q:forall i,i<64 ->i<>32 ->Yj t cr i=Yj entry cr i).
{ intros i Small Diff;unfold Yj;rewrite Memory;apply Watch.
split;[left;exists i;auto|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Yo in Bad by(pose proof(w2n_lt child);lia);lia. }
pose proof(Q 0 ltac:(lia)ltac:(lia))as Base;unfold Yj in Base;rewrite !(proj1 WORD_ADD_0)in Base.
unfold Yjd;rewrite Base,!Q by lia;exact Record. }
refine(YhFJ boot s a z t ev rec child cr m bs pl rows n bo arr tx log buf address msg fence first lo kb Full Read Clear Layout Orig Saved Above Commit _ _ _ Live LayoutZ _ World Packet).
- intros q I;rewrite AboveChild by lia;apply High;lia.
- unfold YE;rewrite(f_equal snd Exit:globals t=globals final);exact Active.
- rewrite(f_equal snd Exit:globals t=globals final);exact Continuation.
- intros ws item Cache Work PL Top.
destruct Cache as(hp0&_&_&_&Low&Name&_).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(EntryName:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yaj _ _(proj1 ws_pointer_after_init)Yz d _ _(proj1(path_mapped _ _ _ _ M0 Site))eq_refl At)).
rewrite(f_equal globals Eq:globals d=globals s);exact Name. }
assert(Initial:Yr1 z entry ws bs).
{ intros q I Jq;apply Lower.
pose proof(proj1 Tbl)as(hp1&old&fresh&warm&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n hp1<=scratchStart)in Lim;lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log builder msg fence first ws sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)ltac:(unfold sourceBase in Low;lia)Top Work(proj1 Work)EntryName Initial Call TimeE(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor)Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as(_&Band).
intros q I H;rewrite Memory;exact(Band q I H).
Qed.
End Qc7k.
Module Qc7l.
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
Import QZZ Qc7k Qblv Qc7i QbwO Qbc2 QbWZ Qbfv Qbm8 Qbbk QC8 QbmA Qbm9 Qat QT Qan QaF FrameIterationWork QbU Qah QaE QQ Qa9 Qac Qai QJ QaW Q3U QY QN QG Qay.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Lost:=(Ygu3 s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhX2(y origin:S)rp p input ctxt s0 k sys lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yv6 start s bs tx msg fence first ->YVK bs tx msg fence first s ->YxN s msg ->YfW s bs pl rows n bo arr tx log buf address msg fence first lo ->YyT(s)y(fun op h t r=>(exists v,r=Some(panSem.Return v)) /\(Yyi t rp p/\YKe t p msg/\YYS h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhEa origin t pl bs p) /\((op=240/\Lost h t false r) \/ (op=245/\Lost h t true r))) ->False.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After KeyGap Layout Full Saved Clean Packet(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Returned&Facts&Ops) &End).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Dispatch Path))as Handler.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Handler)as Mh.
destruct Facts as(Edge&Loss&_&World&_).
assert(Reject:forall second,reached Yz(Ybg(YaX s)pc)(creation_body second)h ->Lost h t second r ->False).
{ intros second Via L.
exact(YhX1 input ctxt s0 k sys _ s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Time(N.le_trans _ _ _ Time(YaP _ _ _ _ Dispatch))Layout eq_refl Mh Floor Order KeyGap After L Returned Full Saved Clean Packet(eq_trans World(f_equal(fun g=>FLOOKUP g(strlit "ws"))(f_equal globals E:globals h=globals s)))rp p Edge Loss). }
destruct Ops as[(Op&L)|(Op&L)];rewrite Op in Path.
- exact(Reject false Path L).
- exact(Reject true Path L).
Qed.
End Loss.
End Qc7l.
Module Qc7m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbc7 QBJ QZZ QbwO Qbc2 QbgH Qbg1 Qbfw Qbfv Qbm8 Qbbk QC8 QbmA Qbm9 QbwS QRU QkL QaF FrameIterationWork QbL QaG QQ Qbd Qac QJ Qab Qaj Q3U QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Section Loss.
Context(start s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation Ready:=(YghT bs pl rows n bo arr tx log buf address msg fence first lo).
Hypotheses(Full:Yv6 start s bs tx msg fence first) (Read:YVK bs tx msg fence first s) (Clear:YxN s msg) (Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhX3 h pre second:Ready s h pre second ->forall t,Yl t=Yl pre ->YxN t msg.
Proof.
intros(ev&rec&_&_&St&Stack&_&_&Ok&_&_&_& (tail&root&stack&_&_&hp&_&_&_&_&_&Up&_) &_)t F.
exact(YhEj start s pre t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb Full Read Clear Layout St Stack Up Ok(eq_sym(f_equal(@Yx _)F)) (f_equal memaddrs F) (f_equal be F)).
Qed.
Lemma YhX4(h t:S)second r rp p:mapped h ->Yyi t rp p ->YKe t p msg ->YgiD bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->YgiJ bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros M Edge Bad(pre&u&ls&rt&mid&Exec&_&Path&Entry&Site&Out&Setup).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YAr _ _ _ _ _ Path)as(z&E&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as<-.
change(Yl pre=Yl en)in Eq.
pose proof Setup as(ev&rec&Fr&_&_& ((Ev&_&Emp&_) &_) &_&_&_&Good&_&_& (tail&root&stack&_&_&hp&_&_&Room&Cap&_) &_).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(Yn6 bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YE en ev)by(unfold YE;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbT,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yl t=Yl mid))as(o&Body&Flow&Throw).
{ destruct(YgXa en mid o Me Flow Body)as[(Back&ex&Fail)|Run].
- exfalso;pose proof(eq_trans Eq(eq_sym(eq_trans(Throw ex Fail)Back)))as F.
pose proof(YhX3 h pre second Setup)as Clean.
exact(Clean t(eq_sym F)rp p Edge Bad).
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YE in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(YgiI en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
Lemma YhX5 d h t second r rp p:YghU bs pl rows n bo arr tx log buf address msg fence first lo s ->reached YR s Yz d ->Yl d=Yl s ->reached Yz d(creation_body second)h ->Yl h=Yl s ->mapped h ->creation_trace h t second r ->Yyi t rp p ->YKe t p msg ->YgiJ bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Setup Site Frame Hit E M[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Origin&Enter&Root&Outcome)]Edge Loss.
- exfalso;exact(YhX3 h t second(Setup _ second _ _ _ Site Frame Hit E Early eq_refl)t eq_refl rp p Edge Loss).
- apply(YhX4 h t second r rp p M Edge Loss).
exists pre,u,ls,rt,mid.
exact(conj Exec(conj Data(conj Origin(conj Enter(conj Root(conj Outcome(Setup _ second _ _ _ Site Frame Hit E Exec Logic.I))))))).
Qed.
Lemma YhX6(origin y:S)rp p:mapped s ->YghU bs pl rows n bo arr tx log buf address msg fence first lo s ->YyT(s)y(fun op h t r=>(Yyi t rp p/\YKe t p msg/\YYS h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhEa origin t pl bs p) /\(op=240 \/op=245)) ->YyT(s)y(fun op h t r=>(Yyi t rp p/\YKe t p msg/\YYS h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhEa origin t pl bs p) /\((op=240/\YgiJ bs pl rows n bo arr tx log buf address msg fence first lo s h t false r) \/ (op=245/\YgiJ bs pl rows n bo arr tx log buf address msg fence first lo s h t true r))).
Proof.
intros M Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Facts&Ops) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Facts _)End))))))))).
assert(Mh:mapped h)by(change(mapped(Yl h));rewrite E;exact M).
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v&Eq&_)|(ex&z&q&Eq&_)];[left;now exists v|right;now exists ex]. }
destruct Facts as(Edge&Loss&_).
destruct Ops as[Op|Op];rewrite Op in Path,Run.
- left;split;[exact Op|].
exact(YhX5 _ h t false r rp p Setup Site eq_refl Path E Mh(YRe h t false r Mh Flow Run)Edge Loss).
- right;split;[exact Op|].
exact(YhX5 _ h t true r rp p Setup Site eq_refl Path E Mh(YRe h t true r Mh Flow Run)Edge Loss).
Qed.
End Loss.
End Qc7m.
Module Qc7n.
Import Qm0.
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
Import Qbm7 Qc70 Qbge Qbbq Qbgd Qc6y QbWZ Qzw Qt4 QC8 QZ Qcw FrameIterationWork Qa5 QaE Qbr QaR QQ QJ QN.
Import Qc74 QbK Qc76 QU QP5 Qab QbWa Qc73 Qr6 Qbfw Qbfv Qbbk QbmH QbRd QoD QbxC QbRh Qzs QbmG Qat QbbY QbWY Qc77 QbxT Qcl QaG Qc78 Qbm8 Qbm9 Qg3 QbmA Qc79 Qbbp Qac QaI QY QG QbiT Qb8 Qcs QaA Qap Qbmn Qc7A QbiX QgC Qas QZy Qc7B QbiY Qan QeD QT Qbmj Qbig Qai Qay Qc7C Qc7D Qbik Qc7E Qbim Qd2 Qaw Qc7F Qbio Qc7G Qbip QbRx Qnf QbWV Qbit Qc7H Qbis QbbO Qbmk QbY3 Qbc2 QbwO Qbml QbmO Qc7J Qc7K Qc7M Qa9 Qc7U QdU Qc6z Qc7V.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qld Qc7W Qc7Y Qc7Z Qc7a Qc7b Q3U Qbmj Qc7h Qc7j Qc7l Qc7m Qbg1 QbgH QQ7 Qgq.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Yby head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfW x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBB bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcw.finish_body).
Local Abbreviation Valid:=(fun x:S=>Layout x/\G x/\Good x/\Boundary x/\ YeW bs tx msg fence first x/\Y7 x/\Yli x/\FLOOKUP(globals x)Yeo=Some(ValWord kb)).
Lemma YhX7 traceCut input ctxt s0 k sys lower:let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n(YD bs)+64<=w2n log ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start driver head ->mapped head ->mapped start ->Yh6 start pl ->w2n pl+64<=w2n bs ->w2n YG<=w2n pl ->w2n kb+128<=w2n pl ->Ybc start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yal bs tx ->lo<=w2n stop ->0<traceCut ->(exists depth,YAa 1 head=Some depth) -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->traceCut<clock x ->Valid x) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->traceCut<clock x ->YxN x msg.
Proof.
intros main Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Positive(depth&Meter)Prior Pl Bo Fit Before After Low Addr x Trace On Strict.
apply NNPP;intro Fail.
destruct(Ygum head msg traceCut Valid depth Meter Prior x Trace On ltac:(lia)Fail)as(a&b&r&p0&P&O&I&N&Lt&Rest).
destruct Rest as(Va&Vb&Clear&Edge&Loss).
pose proof Va as(La&Ga&GoodA& (Sep&Bank&Joint) &Ready&Arena&Fuel&Key).
pose proof(proj1(proj2(proj2 Ready)))as Read.
pose proof(proj2(proj1(proj2 Ga)))as Fields.
pose proof(proj1 Sep)as ReservedHead.
pose proof(Yguo start a b r p0 bs pl tx msg fence first ReservedHead Read Clear Loss)as Writer.
destruct(YaD YF YR(dec_clock a))as(j&W).
destruct(Ye8 a O)as(w&Enter&Pos&Cl).
pose proof(reached_trans _ _ _ _ _ _ Seen(Yck head a P))as Loop.
assert(AtA:reached QG.entry_call start YR(dec_clock a))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl)).
pose proof(path_mapped _ _ _ _ Mh(Yck head a P))as Ma.
rewrite Start in AtA,ReservedHead,La,Sep,Bank,Mstart,Digits,Sys,Unpaired,Pairs,Nib.
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head a P))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
enough(Pending:YrY(dec_clock a)b j Ygor).
{ destruct(Ygow _ _ _ Pending)as[Finish|Launch].
- exfalso;pose proof(QbY3.continuing_cleanup(dec_clock a)b j Ma I N Finish)as Clean.
assert(NoCache:~cache_step a b pl bs msg).
{ intro Keep.
pose proof(proj1(proj2(proj2(proj2 Vb))))as PostB.
unfold Boundary in PostB;rewrite Start in PostB.
exact(YhWO input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb D Mstart(Yab guestAst _ s0 D)Sys MainIter Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib(Yj3 input ctxt s0 k sys driver head D Sys Path)OrderK Fit Low Addr Pl Bo Ga La(conj Sep(conj Bank Joint))PostB Ready Clear Clean Keep r p0 Edge Loss). }
apply(YhWN input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb D Mstart(Yab guestAst _ s0 D)Sys MainIter Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib(Yj3 input ctxt s0 k sys driver head D Sys Path)OrderK Fit Low Addr Pl Bo Ga La(conj Sep(conj Bank Joint))Ready GoodA r p0).
refine(YhWM start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb a b r p0 Ma Ga(proj1 Va) (proj1 Vb)GoodA(proj1(proj2(proj2(proj2 Va))))Ready Fit Before After Low Addr ltac:(lia)Pl Bo I NoCache _).
exact(Ygvw start(dec_clock a)b bs pl rows n bo arr tx log buf address msg fence first lo r p0 Ma Clean(proj1(proj1(proj2(proj2(proj2 Vb)))))Edge Loss).
- pose proof(YhEc start a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 Ma Launch(proj1(proj1(proj2(proj2(proj2 Vb))))) (proj1(proj1(proj1(proj2(proj2(proj2 Va))))))Read(proj1 Va)GoodA Clear Edge Loss)as Class.
pose proof(YhWe bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia)KeyGap Before After Arena La Sep Bank Joint Fields(Yn6 bs tx msg fence first a(dec_clock a)eq_refl Ready) (proj1(proj1 GoodA))Clear)as Setup.
pose proof(YhWk bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia)KeyGap Before After Arena La Sep Bank Joint Fields(Yn6 bs tx msg fence first a(dec_clock a)eq_refl Ready)Clear)as Paid.
assert(ArenasAt:forall site,reached YR(dec_clock a)Ybm site ->Y7 site).
{ intros site SiteR.
pose proof(reached_trans _ _ _ _ _ _ MainIter SiteR)as AtSite.
refine(Ywj input ctxt s0 k lower site D Unpaired Pairs(reached_trans _ _ _ _ _ _ Sys AtSite)_).
exact(N.le_trans _ _ _ TimeSys(Yw5 _ _ _ _ AtSite)). }
pose proof(YghV bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia)KeyGap Before After Arena La Sep Bank Joint Fields(Yn6 bs tx msg fence first a(dec_clock a)eq_refl Ready) (proj1(proj1 GoodA)))as Creation.
pose proof(Yn6 bs tx msg fence first a(dec_clock a)eq_refl Ready)as TickReady.
pose proof(YfW6(set_clock k s0)a _ _ _ _ _(proj1 Sep))as TickHead.
pose proof(YjF _ a(dec_clock a)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl La)as TickLayout.
assert(TickClear:YxN(dec_clock a)msg).
{ intros rp par E0 BadEdge;exact(Clear rp par(Ygvo(dec_clock a)a rp par eq_refl E0)BadEdge). }
refine(YhX2(dec_clock a)bs pl rows n bo arr tx log buf address msg fence first lo b a r p0 input ctxt s0 k sys lower kb D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)OrderK Before After KeyGap TickLayout TickHead(proj1(proj2(proj2 TickReady)))TickClear(Ywm bs pl rows n bo arr tx log buf address msg fence first lo a(dec_clock a)eq_refl GoodA)_).
refine(YhX0(dec_clock a)bs pl rows n bo arr tx log buf address msg fence first lo b a r p0 input ctxt s0 k sys lower kb D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)OrderK Before After KeyGap TickLayout TickHead(proj1(proj2(proj2 TickReady)))TickClear(Ywm bs pl rows n bo arr tx log buf address msg fence first lo a(dec_clock a)eq_refl GoodA)_).
refine(YhWy(dec_clock a)bs pl rows n bo arr tx log buf address msg fence first lo start b a r p0 input ctxt s0 k sys lower kb D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)OrderK Before After TickLayout TickHead(proj1(proj2(proj2 TickReady)))TickClear(Ywm bs pl rows n bo arr tx log buf address msg fence first lo a(dec_clock a)eq_refl GoodA) (proj1(proj1(proj2(proj2(proj2 Vb)))))Edge Loss TickReady _).
refine(YhX6(set_clock k s0) (dec_clock a)bs pl rows n bo arr tx log buf address msg fence first lo kb TickHead(proj1(proj2(proj2 TickReady)))TickClear TickLayout a b r p0 Ma Creation _).
refine(YhWp bs pl rows n bo arr tx log buf address msg fence first lo b r p0 input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia)KeyGap Before After Arena La Sep Bank Joint Fields(Yn6 bs tx msg fence first a(dec_clock a)eq_refl Ready)ArenasAt _).
refine(YhWn start a b bs pl rows n bo arr tx log buf address msg fence first lo r p0 Ma(proj1(proj1(proj2(proj2(proj2 Vb)))))ArenasAt Paid(conj Edge Loss)_).
exact(YhWi start a b bs pl rows n bo arr tx log buf address msg fence first lo r p0 Ma(proj1(proj1(proj2(proj2(proj2 Vb)))))ArenasAt Setup(conj Edge Loss)Class). }
refine(YhWJ input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Sys MainIter Unpaired Pairs TimeSys ltac:(lia) (Yn6 bs tx msg fence first a(dec_clock a)eq_refl Ready) (proj1(proj2 Ga)) (Ywm bs pl rows n bo arr tx log buf address msg fence first lo a(dec_clock a)eq_refl GoodA)Before After(YjF _ a(dec_clock a)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl La) (proj2(proj2(proj1(proj2(proj2(proj2 Vb)))))) (YXf(set_clock k s0)bs pl rows n bo arr tx log buf address msg fence first lo a Sep) (YtZ _ a(dec_clock a)eq_refl ltac:(change(clock a-1<=clock a);lia)Bank)Joint Edge Writer _).
refine(YhWH(set_clock k s0)a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j Mstart AtA Arena GoodA La Before After Sep Bank Fuel Edge Writer _).
refine(YhWG input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p0 j D Mstart(Yab guestAst _ s0 D)Unpaired Pairs Sys MainIter TimeSys Sep Bank Fuel Joint SP Nib(Yj3 input ctxt s0 k sys driver head D Sys Path) (ex_intro _ driver Path)PL Before After OutOrder BA Limit KeyGap Kpl Ga Key Addr ltac:(lia)Len GoodA Ready La Edge Writer _).
refine(YhWC input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p0 j D Mstart(Yab guestAst _ s0 D)Unpaired Pairs Sys MainIter TimeSys Sep Bank Fuel Joint SP Nib PL Before After ltac:(lia)BA ltac:(lia)KeyGap Kpl Ga Key Ready La Edge Writer _).
refine(YhWA input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)Fields Before After La Sep Bank Joint Ready Edge Writer _).
refine(YhW8 input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Sys MainIter Unpaired Pairs TimeSys Before After Fields Key Kpl PL La Sep Bank Joint Fuel Edge Writer _).
refine(Ygvr input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Sys(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))Unpaired Pairs TimeSys ltac:(lia)Before After KeyGap Sep Bank Joint La Fuel Edge Writer _).
refine(YhW6 input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Mstart Ma AtA Arena Fuel SP PL Sep Bank La Edge Writer _).
refine(YhW5 input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Ma AtA Key Arena Before After PL Sep Bank La Edge Writer _).
refine(Ygw5 input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Mstart Ma AtA Digits PL ReservedHead La Edge Writer _).
exact(YhW4 input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D AtA(path_mapped _ _ _ _ Mh(Yck head a P))ReservedHead La I W Edge Writer).
Qed.
Lemma YhX8 cut traceCut input ctxt s0 k sys lower:let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n(YD bs)+64<=w2n log ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start driver head ->mapped head ->mapped start ->Yh6 start pl ->w2n pl+64<=w2n bs ->w2n YG<=w2n pl ->w2n kb+128<=w2n pl ->Ybc start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yal bs tx ->lo<=w2n stop ->0<traceCut ->cut<=traceCut ->(exists depth,YAa 1 head=Some depth) -> (forall x,Qbr.driver_prefix head x ->Yan Yaq x=true ->traceCut<clock x ->Valid x) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YhVo start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb traceCut ->False.
Proof.
intros main Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Positive BoundCut(depth&Meter)Prior Pl Bo Fit Before After Low Addr(x&y&en&z&result&Trace&On&Iter&Next&Bound&Cy&Gy&By&Bad&Cx&Gx&Old&Bx&At&M&Ge&Ce&H&R&Run&Time&Lost&Flow&ReturnFrame&View&Cache&child&rec&parent&prev&kind&message&rest&Chain&Link&Nk&Ahead&Cur&Tag&Parked&Calls&Target&ParentLive&Entry&ParentReady&Rows).
assert(ArmLoss:(forall u last,reached body en Yef u ->Ya u(strlit "child")child ->Ya u(strlit "kind")(n2w 2) ->evaluate(Yef,u)=(Some result,last) ->Yl last=Yl z ->YJm en u parent prev bs tx msg fence first ->YhVw bs pl rows n bo arr tx log buf msg fence first packet address en u child parent prev)).
{ intros u last Visit Ch Kind Dispatch End(Ev&Rc&_).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
assert(NotGood:~Good last).
{ intro Ok;apply Lost;exact(Ywm bs pl rows n bo arr tx log buf address msg fence first lo last z(eq_sym End)Ok). }
destruct(Ye8 x On)as(w&Enter&Pos&Cl).
pose proof(reached_trans _ _ _ _ _ _ Seen(Yck head x Trace))as Loop.
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as BodyAt.
pose proof(reached_trans _ _ _ _ _ _ BodyAt(reached_trans _ _ _ _ _ _ At Visit))as Site.
rewrite Start in Site.
destruct(YeQ input ctxt s0 k _ _ u(strlit "evm_empty")D Site(or_introl eq_refl))as(empty&Empty).
refine(YhVx start bs pl rows n bo arr tx log buf msg fence first packet address en u last result parent prev child empty Mu Ev Rc Kind Ch Empty Visit Before After Flow Dispatch NotGood _ _).
- intros rv E;exists y;exact(conj By(eq_trans(ReturnFrame rv E)(eq_sym End))).
- destruct(Yb6B u last _(proj1 Mu)Dispatch)as(Evr&Cvr).
refine(YhGa last z parent prev _(View parent prev _ _)).
+intros;rewrite(f_equal memory End:memory last=memory z);reflexivity.
+unfold YE;rewrite<-(f_equal globals End:globals last=globals z),Evr;exact Ev.
+rewrite<-(f_equal globals End:globals last=globals z),Cvr;exact Rc. }
assert(Safe:YxN x msg).
{ pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock y<=clock x-1)in Le.
exact(YhX7 traceCut input ctxt s0 k sys lower Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Positive(ex_intro _ depth Meter)Prior Pl Bo Fit Before After Low Addr x Trace On ltac:(lia)). }
destruct(classic(kind=n2w 2))as[->|Other].
- pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock y<=clock x-1)in Le.
destruct(Prior x Trace On ltac:(lia))as(_&_&_&_&Ready&_).
assert(Matched:Yj x child 112=panSem.Word message).
{ apply NNPP;intro Mismatch;apply(YgWV x(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
assert(Live:YhG bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(ws&item&L&_&_&_&_&_&_&prior& (rn&Data) &Base).
exists prior;split;[now exists rn,L|exact Base]. }
destruct(Ye8 x On)as(w&Enter&Pos&Cl).
pose proof(reached_trans _ _ _ _ _ _ Path(Yck head x Trace))as Loop.
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as BodyAt.
pose proof Bx as OldBoundary.
rewrite Start in Sys,Mstart,Unpaired,Pairs,Nib,Bx.
refine(YhWb start x rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result Pl Bo OldBoundary H Safe Cache Parked Target Ge Live Fit Before After Low Addr Ce ParentLive M ArmLoss _ _).
{ intros sn mid Frame Pre Ret.
destruct(YhVq x en(set_clock k s0)bs tx msg fence first child rec parent prev message rest(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Target)as(LocS&MatchS&ExS).
rewrite Start in Ce.
exact(YhWc kb input ctxt s0 k lower sys head x en sn mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest D Mstart(Yab guestAst _ s0 D)Sys(reached_trans _ _ _ _ _ _ BodyAt At)Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib(Yj3 input ctxt s0 k sys driver head D Sys Path)OrderK LocS MatchS ExS Parked Target Frame Pre Ge Live Ret Ce). }
exact(YhVs input ctxt s0 k lower sys head x en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Mstart(Yab guestAst _ s0 D)Sys(reached_trans _ _ _ _ _ _ BodyAt At)Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib(Yj3 input ctxt s0 k sys driver head D Sys Path)OrderK(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Parked Target M Ge Live Fit Low Addr Flow Run).
- exfalso.
destruct(Ygv2 start bs pl rows n bo arr tx log buf msg fence first packet address x en child rec _ parent prev kind message Bx H Chain Link)as(Act&LinkEn).
assert(Ok:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg83 en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)as(u&last&Site&Ev&Rc&Ch&K&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(BadLast:~Good last)by(intro Yes;apply Lost;exact(Ywm bs pl rows n bo arr tx log buf address msg fence first lo last z(eq_sym End)Yes)).
pose proof(switch_packet_live en u parent prev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Frame Before After ParentLive)as LiveU.
pose proof(YhW1 en u child rec parent prev kind message bs pl rows n bo arr tx log buf address msg fence first lo(Entry Other)Cur LinkEn Act Ev Frame LiveU)as Active.
assert(Vlast:return_view last parent prev).
{ destruct(Yb6B u last _(proj1 Mu)Dispatch)as(Evr&Cvr).
refine(YhGa last z parent prev _(View parent prev _ _)).
- intros;rewrite(f_equal memory End:memory last=memory z);reflexivity.
- unfold YE;rewrite<-(f_equal globals End:globals last=globals z),Evr;exact Ev.
- rewrite<-(f_equal globals End:globals last=globals z),Cvr;exact Rc. }
destruct(YhW0 start bs pl rows n bo arr tx log buf msg fence first packet address en u last result parent prev kind Mu Ev Rc K Other Site Before After Flow Dispatch BadLast(fun rv E=>ex_intro _ y(conj By(eq_trans(ReturnFrame rv E)(eq_sym End))))Vlast)as(p&v&o&Which&ArmSite&Arm&OkArm&Fail).
destruct Fail as[(BadArm&ViewArm)|(-> &Range)].
{
destruct(YhW3 bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop kb Bx Chain H Before After M Ge(Entry Other)Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm ViewArm Ce Active BadArm Cache)as(Damage&_).
refine(Safe rec parent _ Damage).
exists child,rec,((parent,prev)::rest);split;[exact Chain|now left]. }
apply Range.
exact(YhG0 head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Ge(Entry Other)Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
Qed.
End Cleanup.
End Qc7n.
