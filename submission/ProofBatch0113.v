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
Module Qc5l.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QJ QQ QbY Qab Qiz Qay Qhj QN QT QaX Qxb QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QjC Qbl Qay QaT Qau Qhj QJ Qeg.
Import alignment.
Import Q0X.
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
Import QN QT QQ QaP Qh5 Qeg QJ QmM QG Qhl Qgv Qj7 Qab.
Import alignment.
Import Qh7 Ql0 Qoi Qoj.
Import QaZ Qqz QZG QZg QaN3 Qnx Qj7 QpS Qa0 Qa8 Qau Qbl QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qw1 QlP.
  Lemma YhUi {F}(s:state 64 F)hp owns bs tx arr old others:YhU s hp owns bs tx arr old others ->YhU s hp(fun b k=>owns b k \/YDy bs arr b k)bs tx arr old others.
Proof.
intros(H&A&Max&B&T&O&R&Strong& (G&Peer) &ND&Apart&Bounds&L&K&U&Bs&Tx).
split;[exact H|split;[exact A|split;[exact Max|split;[exact B|split;[exact T|split;[exact O|split;[exact R|split;[exact Strong|split]]]]]]]].
- split;[|exact Peer];intros r I;split;[exact(proj1(G r I))|].
intros b n c k[Owned|Gap];[exact(proj2(G r I)b n c k Owned)|exact(Apart r I b n c k Gap)].
- split;[exact ND|split;[exact Apart|split]].
+intros b n[Owned|(-> & ->)];[exact(Bounds b n Owned)|unfold Ydl;lia].
+exact(conj L(conj K(conj U(conj(or_introl Bs)(or_introl Tx))))).
Qed.
Import Qb9O.
Theorem YhUj {F}(initial s t:state 64 F)hp owns bs ts arr old others off bspec tspec:mapped initial ->reached QG.entry_call initial(Yyn off)s ->List.In bspec(block_rows++[YaJ]) ->record_offset bspec=off ->List.In tspec tx_rows ->record_offset tspec=off ->record_key_size tspec=record_key_size bspec ->YhU s hp owns bs ts arr old others ->evaluate(Yyn off,s)=(None,t) ->Ycd owns s t.
Proof.
intros M At Ib Ob It Ot Wd Top Run.
destruct(Yf3C initial s t hp owns bs ts arr old others off bspec tspec M At Ib Ob It Ot Wd Top Run)as(h&pre&dst&post&a&_&_&_&_&Keep&_).
intros b n x O C;exact(Keep b n x(or_introl O)C).
Qed.
Theorem YhUk {F}(initial x y:state 64 F)hp owns bs ts arr old others:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route YewW(Yh guestFn_merge_tx_into_block)x YtJ y ->YhU x hp owns bs ts arr old others ->Ycd owns x y.
Proof.
intros M At Route T0.
rewrite installed_union_order in At,Route;cbn[fold_right YSF]in At,Route.
destruct Route as(q1&u1&D1&E1&q2&u2&D2&E2&q3&u3&D3&E3&q4&u4&D4&E4&q5&u5&D5&E5&Q& <-).
cbn[descend]in D1;injection D1 as<-.
destruct(YNg initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1&R1).
pose proof(YhUj initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T0 R1)as K1.
destruct(YewV initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T0 R1)as(h1&o1&L1&T1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as<-.
destruct(YNg initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2&R2).
pose proof(YhUj initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T1 R2)as K2.
destruct(YewV initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T1 R2)as(h2&o2&L2&T2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as<-.
destruct(YNg initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3&R3).
pose proof(YhUj initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T2 R3)as K3.
destruct(YewV initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T2 R3)as(h3&o3&L3&T3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as<-.
destruct(YNg initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4&R4).
pose proof(YhUj initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T3 R4)as K4.
destruct(YewV initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T3 R4)as(h4&o4&L4&T4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as<-.
destruct(YNg initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5&R5).
pose proof(YhUj initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T4 R5)as K5.
destruct(YewV initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl T4 R5)as(h5&o5&L5&T5).
intros b n a O Cw;rewrite(K5 b n a O Cw),(K4 b n a O Cw),(K3 b n a O Cw),(K2 b n a O Cw);exact(K1 b n a O Cw).
Qed.
End Qc5l.
Module Qc5m.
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
Import Qa8 Qau QT QU QN Qhl Qab QaT QJ Qaf.
Import Qeg Qawp.
Import SiteTracker.
Import Permutation.
Import Qaws.
Import lemmas.
Import Qb9H Qb9I Qb9J.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaws Qawp Qf9 QcZ Qab Qw1 Qb9K QlP.
Theorem YhUl {F}(root:prog 64)(start:state 64 F)owns bs ts arr o b:code start=Yi -> (forall u v r flag key src,reached root start YGH u ->FLOOKUP(locals u)(strlit "outer")=Some o ->FLOOKUP(locals u)(strlit "bouter")=Some b ->FLOOKUP(locals u)(strlit "s")=Some(panSem.RStruct[ValWord flag;ValWord key;ValWord src]) ->flag<>n2w 0 ->evaluate(YGH,u)=(r,v) ->YYG r ->Yf2q owns bs ts arr o b key src(Yj u) ->YJE owns bs ts arr o b(Yj v) /\Ycd owns(Yj u)(Yj v)) ->forall s t r,reached root start storage_body s ->FLOOKUP(locals s)(strlit "outer")=Some o ->FLOOKUP(locals s)(strlit "bouter")=Some b ->evaluate(storage_body,s)=(r,t) ->YYG r ->YJE owns bs ts arr o b(Yj s) ->YJE owns bs ts arr o b(Yj t) /\Ycd owns(Yj s)(Yj t).
Proof.
intros C0 Arm s t r R Lo Lb E N Inv.
rewrite storage_body_iteration in R,E.
pose proof(YJ _ _ C0 _ _ R)as C.
unfold YRY in R,E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;exact(False_ind _ N)].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact(False_ind _ N)].
destruct(clock s=?0)eqn:Cl;[injection E as<- <-;exact(False_ind _ N)|apply N.eqb_neq in Cl].
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "outer");Var Local(strlit "i")]pc ls sh)by(exists vs;auto).
destruct(YeGe s pc ls sh C Entry)as(-> &aw&idx&Ho&Lt&Li).
rewrite fix_clock_evaluate in E.
destruct(evaluate(Yh guestFn_htab_item,set_locals ls(dec_clock s)))as[res u0]eqn:Run.
destruct res as[[| | | |v| |]|];try solve[injection E as<- <-;exact(False_ind _ N)].
destruct(_&&_)%bool eqn:Sh;[|injection E as<- <-;exact(False_ind _ N)].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2.
destruct(evaluate(YeGd,set_var(strlit "s")v(set_locals(locals s)u0)))as[r' z]eqn:Tail;injection E as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
assert(Same:Yj u0=Yj en)by exact(YCb(fun x:state 64 F=>x)no_reads(fun _ bad=>False_rect _(Bool.diff_false_true bad))_ Qb9J.item_read_only en u0 _ C Run).
set(u:=set_var(strlit "s")v(set_locals(locals s)u0))in*.
assert(Fu:Yj u=Yj s)by(change(Yj u0=Yj s);rewrite Same;reflexivity).
assert(Ru:reached root start YeGd u)by(eapply reached_child;[exact R|exact(continuation_run _ _ _ _ _ s _ _ _ v u0 Entry Run S1 S2)]).
assert(Back:forall z',Yj z'=Yj u ->YJE owns bs ts arr o b(Yj z')).
{ intros z' Fz;apply(Yf2p _ _ _ _ _ _ s z');[rewrite Fz;exact Fu|exact Inv]. }
destruct(Yf2k u z r' Tail N)as[Fz|(w&r1&z1&G&Nz&Arm1&N1&Fz)]; [split;[exact(Back z Fz)|change(Ycd owns(Yj s)(Yj z));rewrite Fz,Fu;unfold Ycd;intros;reflexivity]|].
destruct Inv as(x0&Fx&h&old&others&Src&bw&ow&Tx&Eb&Cb&Eo&Co&SrcP&Ov&Iv&Lnk).
assert(Ea:aw=ow)by(unfold Ya in Ho;rewrite Lo,Eo in Ho;injection Ho as ->;reflexivity).
subst aw.
destruct(Yf2t x0 en(eq_trans Fx eq_refl))as(Dm&Mm).
destruct(Yf2s x0 h owns bs ts arr old others ow Tx Co)as(q&_&Aq&Rq).
destruct(Yf2r x0 h q Rq)as(keys&stride&K&S);rewrite Aq in K,S.
assert(Ien:Y8c en ow Src)by exact(Yf2b x0 en ow Src Dm Mm Iv).
destruct(Yf2m en u0 ow idx keys stride Src v Lt Li(slot_same _ _ _ _ _ Dm Mm K)(slot_same _ _ _ _ _ Dm Mm S)Ien Run)as[->|(key&src& -> &Psrc&Krow)].
- exfalso;apply Nz;cbn[YeGc eval u set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G.
cbn in G;injection G as<-;reflexivity.
- assert(Rg:reached root start YGH u).
{ assert(Hb:bool_decide(w=n2w 0)=false)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ Ru(seq_left_run _ _ _)) (branch_run _ YGH panLang.Skip u w G))as Rb.
rewrite Hb in Rb;exact Rb. }
assert(Lu:forall k,k<>strlit "s" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k)by(intros k K';cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
change(YJE owns bs ts arr o b(Yj z) /\Ycd owns(Yj s)(Yj z));rewrite Fz,<-Fu.
apply(Arm u z1 r1(n2w 1)key src Rg);[rewrite Lu;[exact Lo|discriminate]|rewrite Lu;[exact Lb|discriminate]| |exact Qb9J.one_nonzero|exact Arm1|exact N1|].
+cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(Yf2t en x0(eq_sym(eq_trans Fx eq_refl)))as(Dx&Mx).
exists x0,h,old,others,Src,bw,ow;split;[rewrite Fu;exact Fx|].
do 9(split;[assumption|]);split;[exact Psrc|exact(Yf2u en x0 _ _ Dx Mx Krow)].
Qed.
End Qc5m.
Module Qc5n.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QJ Qaf QQ QY QbY Qab Qiz Qay Qhj QN QT QaX Qxb QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QjC QuB Qbl Qay QaT Qau Qhj QJ Qeg.
Import alignment.
Import Q0X QuB.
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
Import QN QT QQ QaP Qh5 Qeg QJ Qaf QmM QG Qhl Qgv QY Qj7 Qab.
Import alignment.
Import Qh7 Ql0 Qoi Qoj.
Import Qqz QwA QZG QZg QaN3 Qnx Qj7 QpS Qa0 Qa8 Qau Qbl QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qw1 Qb9G Qb9I Qb9K Qawp Q0V QwA QbL QGI.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation Yp9:=(Yh guestFn_htab_get).
Import Qb9L Qb9M Qbx.
Import Qb9N.
Import Qb9O Qc5l Qc5m QlP.
Definition YhUm {F}(z:state 64 F)owns bs ts arr:=exists w h old others,Yj w=Yj z/\YhU w h owns bs ts arr old others.
Theorem YhUn {F}(initial x y z:state 64 F)h owns bs ts arr old others Src bw ow ret:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->reached(Yh guestFn_merge_tx_into_block)x YtJ y ->YhU y h owns bs ts arr old others ->YTv y h old others Src bs ts bw ow ->evaluate(YtJ,y)=(Some(panSem.Return ret),z) ->Ye7 z bs arr/\Ycd owns y z/\YhUm z owns bs ts arr.
Proof.
intros M At Ry Ty(Cb&Co&SrcP&Own&Iv&Lnk)Run.
pose proof(YJ _ _(proj1 M)_ _ At)as Cx.
destruct storage_declarations as(_&Eo&Eb).
destruct(Yf2i _ x y z(fun o b st=>YJE owns bs ts arr o b st/\Ycd owns y st)ret Cx Ry)as(o&b& (w&Fw&h' &o' &ot&Src' &bw' &ow' &Tw&_) &Kept);[|exact Run|].
- intros o b Ro Rb.
destruct(load_word y _ o ltac:(rewrite<-Eo;exact Ro))as(ow2& ->).
destruct(load_word y _ b ltac:(rewrite<-Eb;exact Rb))as(bw2& ->).
pose proof Ty as(_&_&_&Gb&Gt&_).
pose proof(Yf2j y _ bs bw2 Gb ltac:(rewrite<-Eb;exact Rb))as Cb2.
pose proof(Yf2j y _ ts ow2 Gt ltac:(rewrite<-Eo;exact Ro))as Co2.
rewrite Cb in Cb2;injection Cb2 as<-;rewrite Co in Co2;injection Co2 as<-.
split.
+split;[|unfold Ycd;intros;reflexivity]. exists y;split;[reflexivity|].
exists h,old,others,Src,bw,ow;exact(conj Ty(conj eq_refl(conj Cb(conj eq_refl(conj Co(conj SrcP(conj Own(conj Iv Lnk)))))))).
+intros s t r Rs Lo Lb E N(Inv&Prior).
destruct(YhUl _ x owns bs ts arr(ValWord ow) (ValWord bw)Cx(fun u v r' flag key src Ru=>Yf33 initial owns bs ts arr _ _ M(miss_arm initial owns bs ts arr _ _ M)u v r' flag key src(reached_trans _ _ _ _ _ _ At Ru))s t r Rs Lo Lb E N Inv)as(Next&Step).
split;[exact Next|intros p k a O C;exact(eq_trans(Step p k a O C)(Prior p k a O C))].
- split;[|split;[exact Kept|exists w,h',o',ot;exact(conj Fw Tw)]]. apply(YqJ w z bs _(eq_sym Fw)).
exact(Yewe w h' owns bs ts arr o' ot Tw).
Qed.
Import QMw.
Theorem YhUo {F}(initial x y:state 64 F)hp owns bs ts arr old others Src bw ow:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route YewW(Yh guestFn_merge_tx_into_block)x YtJ y ->YhU x hp owns bs ts arr old others ->YTv x hp old others Src bs ts bw ow ->forall z ret,evaluate(YtJ,y)=(Some(panSem.Return ret),z) ->Ye7 z bs arr/\Ycd owns x z/\ YhUm z owns bs ts arr/\((forall v,~Src v) ->Yql y).
Proof.
intros M At Route T0 F0 z ret Run.
pose proof(YhUk initial x y hp owns bs ts arr old others M At Route T0)as Early.
pose proof At as At0;pose proof(YdH _ _ _ _ _ Route)as Ry.
rewrite installed_union_order in At,Route;cbn[fold_right YSF]in At,Route.
destruct Route as(q1&u1&D1&E1&q2&u2&D2&E2&q3&u3&D3&E3&q4&u4&D4&E4&q5&u5&D5&E5&Q& <-).
cbn[descend]in D1;injection D1 as<-.
destruct(YNg initial x u1 24 _ _ At E1 eq_refl ltac:(vm_compute;discriminate))as(A1&R1).
destruct(Yf3G initial x u1 hp owns bs ts arr old others 24(Build_record_table 24 52 56 128)(Build_record_table 24 52 56 32)Src bw ow M A1 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T0 F0 R1)as(h1&o1&L1&T1&F1).
pose proof(reached_child _ _ _ _ _ _ At E1)as At1.
cbn[descend]in D2;injection D2 as<-.
destruct(YNg initial u1 u2 8 _ _ At1 E2 eq_refl ltac:(vm_compute;discriminate))as(A2&R2).
destruct(Yf3G initial u1 u2 h1 owns bs ts arr o1 others 8(Build_record_table 8 20 24 128)(Build_record_table 8 20 24 32)Src bw ow M A2 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T1 F1 R2)as(h2&o2&L2&T2&F2).
pose proof(reached_child _ _ _ _ _ _ At1 E2)as At2.
cbn[descend]in D3;injection D3 as<-.
destruct(YNg initial u2 u3 40 _ _ At2 E3 eq_refl ltac:(vm_compute;discriminate))as(A3&R3).
destruct(Yf3G initial u2 u3 h2 owns bs ts arr o2 others 40(Build_record_table 40 52 56 32)(Build_record_table 40 52 56 8)Src bw ow M A3 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T2 F2 R3)as(h3&o3&L3&T3&F3).
pose proof(reached_child _ _ _ _ _ _ At2 E3)as At3.
cbn[descend]in D4;injection D4 as<-.
destruct(YNg initial u3 u4 16 _ _ At3 E4 eq_refl ltac:(vm_compute;discriminate))as(A4&R4).
destruct(Yf3G initial u3 u4 h3 owns bs ts arr o3 others 16(Build_record_table 16 20 24 128)(Build_record_table 16 20 24 32)Src bw ow M A4 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T3 F3 R4)as(h4&o4&L4&T4&F4).
pose proof(reached_child _ _ _ _ _ _ At3 E4)as At4.
cbn[descend]in D5;injection D5 as<-.
destruct(YNg initial u4 u5 48 _ _ At4 E5 eq_refl ltac:(vm_compute;discriminate))as(A5&R5).
destruct(Yf3G initial u4 u5 h4 owns bs ts arr o4 others 48(Build_record_table 48 32 32 32)(Build_record_table 48 32 32 8)Src bw ow M A5 ltac:(cbn;tauto)eq_refl ltac:(cbn;tauto)eq_refl eq_refl ltac:(lia)T4 F4 R5)as(h5&o5&L5&T5&F5).
destruct(YhUn initial x u5 z h5 owns bs ts arr o5 others Src bw ow ret M At0 Ry T5 F5 Run)as(Rows&Late&Last).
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
Theorem YhUp {F}(initial x y:state 64 F)hp owns bs ts arr old others Src bw ow:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)x ->follows_route YewW(Yh guestFn_merge_tx_into_block)x YtJ y ->YhU x hp owns bs ts arr old others ->YTv x hp old others Src bs ts bw ow ->forall z ret,evaluate(YtJ,y)=(Some(panSem.Return ret),z) ->Ye7 z bs arr/\Ycd owns x z/\ ((forall v,~Src v) ->Yql y).
Proof.
intros M At Route T0 F0 z ret Run.
destruct(YhUo initial x y hp owns bs ts arr old others Src bw ow M At Route T0 F0 z ret Run)as(Rows&Kept&_&Empty).
exact(conj Rows(conj Kept Empty)).
Qed.
End Qc5n.
Module Qc5o.
Import QMw.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qau QZ Qae QJ QQ QbY Qab Qiz Qay Qhj QN QT QaX Qxb QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QjC QuB QcA Qcy Qbl Qay QaT Qau Qhj QJ Qeg.
Import alignment.
Import Q0X QaK QuB.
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
Import QN QT QQ QaP Qh5 Qeg QJ QmM QG Qhl Qgv Qdj Qae Qj7 Qab.
Import alignment.
Import Qh7 Ql0 Qoi Qoj QZ.
Import Qqz QZG QZg QaN3 Qnx Qj7 QRi QpS Qa0 Qa8 Qau Qbl QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qw1 QdJ Qhj Qay.
Import QtF Qc5h QuB.
Import QMQ Qb9O Qc5i QvH Qdj.
Import Qc5j Qc5k QKh QAd Qlt QoL Qae.
Definition merge_records(bs tx b:word 64)(n:N):=(b=bs/\n=80) \/ (b=tx/\n=72).
Import Qc5T QCK Qxk QCV Qbos Qcy Qa8 Qc5l Qc5n QlP.
Theorem YhUq {F}(initial s z:state 64 F)ret bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns hp0 outer sources X:mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)s ->YdZ s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ymz X s dir packet) ->Ydg s bs tx buf arr msg owns X ->YXC s bs tx sources ->YlX s bs bo buf(Yde sources) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->owns bs 80 ->owns tx 72 ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Ye7 s bs arr ->Yb8 s tx ->Yh5 s tx hp0 outer sources ->YhG s hp0 sources X -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) -> (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yav(YV r)q) -> (forall bw,Yl s bs 32=panSem.Word bw ->Yep s bw) ->evaluate(Yh guestFn_merge_tx_into_block,s)=(Some(panSem.Return ret),z) ->Ye7 z bs arr/\Ycd(YDy bs arr)s z/\ exists y,follows_route YewW(Yh guestFn_merge_tx_into_block)s YtJ y/\ evaluate(YtJ,y)=(Some(panSem.Return ret),z) /\(sources=nil ->Yql y).
Proof.
intros M At Reg Work St Peers Order Front Small Before Fit OB OT K L T Rows Fields D R Floor Pair Empty Run.
destruct(YW7 s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X Reg Work Order Front Small Before Fit)as(origin&registry&reg&ks&ns&ord&half&parts1&records1&zones1&hpt&row&st&Name&Size& (Live&_) &Ht&_&_&_&_&_&SlotRow&ReadyRow&_&_&_&_&_&RetRow&_).
destruct(Peers hpt row st Ht RetRow Name Size Live)as(End&_&ReadApart&_).
destruct Reg as((hp&old&fresh&warm&H&A&Max&BL&_&_&_&_&Bs&Ts&Old&Fresh&_&Group&ND&Bounds) &top&parts&records&zones&os&fs&ix&Pt&_&Os&_&Gr&Strong&_).
assert(Eh:hpt=hp)by(unfold Yn in Ht,H;rewrite H in Ht;now injection Ht);subst hpt.
assert(Et:top=hp)by(unfold Yn in Pt,H;rewrite H in Pt;now injection Pt);subst top.
assert(Eo:os=old).
{ refine(YtE s hp hp bs _ os old Os Old _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
subst os.
assert(Rd:forall r,List.In r old ->YaD s hp r).
{ intros r I;exact(Strong r(in_or_app _ _ _(or_introl I))(or_introl I)). }
assert(Inc:forall b k,merge_records bs tx b k ->owns b k).
{ intros b k[(-> & ->)|(-> & ->)];assumption. }
assert(Avoid:forall r,List.In r(old++fresh) ->Yav(Yde sources)r).
{ destruct(List.Forall2_app_inv_l _ _ Old)as(o1&o2&B1&B2& ->).
inversion B2 as[|spec r' sl ol Br Bnil];subst;inversion Bnil;subst.
assert(Er:r'=row).
{ apply(Ya9 s hp hp r' row(proj1(proj1 Group r' ltac:(apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;left;reflexivity)))(YaQ s hp row ReadyRow)).
destruct Br as((_&S1) &_);destruct SlotRow as(_&S2);change(Yl s bs 72=panSem.Word(Yq r'))in S1;rewrite S1 in S2;now injection S2. }
subst r'.
assert(R1:forall r,List.In r(o1++fresh) ->Ybi s hp r).
{ intros r I;refine(proj1(proj1 Group r _));apply in_or_app;left;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right]. }
pose proof(YhUC s bs tx sources hp o1 fresh St B1 Fresh R1)as Gap.
intros r I;apply in_app_or in I as[J|J];[apply in_app_or in J as[J|[<-|[]]]|].
- exact(Gap r(in_or_app _ _ _(or_introl J))).
- exact ReadApart.
- exact(Gap r(in_or_app _ _ _(or_intror J))). }
assert(Sub:Ydd s hp(fun b k=>merge_records bs tx b k \/Yde sources b k)(old++fresh)).
{ split.
- intros r I;destruct(proj1 Group r(in_or_app _ _ _(or_introl I)))as(G&Apart).
split;[exact G|intros b k c l[O|S];[exact(Apart b k c l(Inc b k O))|exact(Avoid r I b k c l S)]].
- intros r q I J;exact(proj2 Group r q(in_or_app _ _ _(or_introl I))(in_or_app _ _ _(or_introl J))). }
assert(U:List.NoDup(map Yq(old++fresh))).
{ rewrite map_app in ND;exact(proj1(YOH _ _ ND)). }
assert(Src:forall r,List.In r sources ->Yau r=32 ->Ybi s hp r/\w2n tx+72<=w2n(Yq r)).
{ intros r I W;split;[|exact(Floor r I)].
destruct(proj1(R r I W))as(B&Key&Str&Cont).
split;[exact B|split;[exact Key|split;[exact Str|]]].
destruct Cont as(Min&Ak&An&Ao&_&Shape).
split;[exact Min|split;[exact Ak|split;[exact An|split;[exact Ao|split;[|exact Shape]]]]].
exact(proj1(proj2(proj2(End _ _(ex_intro _ r(conj I(conj W(or_intror(or_intror(or_intror(conj eq_refl eq_refl))))))))))). }
assert(Low:forall b k,merge_records bs tx b k ->w2n b+k<=w2n tx+72).
{ intros b k[(-> & ->)|(-> & ->)];lia. }
destruct(YhUc s hp(merge_records bs tx)bs tx arr old fresh sources H A Max Bs Ts Old Fresh Rd Sub U(fun b k O=>Bounds b k(Inc b k O))K L T(or_introl(conj eq_refl eq_refl))(or_intror(conj eq_refl eq_refl))Rows Fields Src Pair Low)as(others&Top&Cover).
destruct(YhUg s hp _ bs tx arr old others hp0 outer sources Top D Cover Empty)as(bw&Seed).
destruct(YhUh s z ret Run)as(y&Route&Tail).
destruct(YhUp initial s y hp _ bs tx arr old others _ bw _ M At Route(YhUi s hp _ bs tx arr old others Top)Seed z ret Tail)as(EndRows&Words&Zero).
split;[exact EndRows|split;[intros b k a G C;exact(Words b k a(or_intror G)C)|]].
exists y;split;[exact Route|split;[exact Tail|]].
intros Nil;apply Zero;rewrite Nil;intros v(r&I&_);contradiction.
Qed.
End Qc5o.
Module Qc5p.
Import QMw.
Import Base Classical.
Import words.
Import panLang.
Import panSem panProps.
Import SourceSemantics Parameters.
Import Ast.
Import Qat Qau QZ QJ QQ QbY Qab Qiz Qay Qhj QN QT QaX Qxb QG.
Import finite_map.
Import string.
Import mlstring.
Import Qa8 QjC QuB Qat Qbl Qay Qaa QaT Qau Qhj QJ Qeg.
Import alignment.
Import Q0X QuB.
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
Import QN QT QQ QaP Qaa Qh5 Qeg QJ QmM QG Qhl Qgv Qdj Qj7 Qab.
Import alignment.
Import Qh7 Ql0 Qoi Qoj QZ.
Import Qqz Qat QZG QZg QaN3 Qnx Qj7 QRi QpS Qa0 Qa8 Qau Qbl QaT QaX QJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Import Qw1 QdJ Qhj Qay.
Import QtF Qc5h QuB.
Import QMQ Qb9O Qc5i QvH Qdj.
Import Qc5j QoL.
Import Qc5T QCK Qxk Qa8 Qc5o Qc4a QzW Qxc QbU Qab QaC Qaa Qas QKb.
  Import QlP.
Theorem YhUr(initial b next en z t:state 64 HostMemory.HostMemory)ret bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in mapped initial ->reached QG.entry_call initial(Yh guestFn_merge_tx_into_block)en ->Yj en=Yj next ->evaluate(Yh guestFn_merge_tx_into_block,en)=(Some(panSem.Return ret),z) ->Yj t=Yj z -> (exists Z,YkN next bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns Z/\ YhG next hp0 sources Z/\Yh5 next tx hp0 outer sources/\ Ydg next bs tx buf arr msg owns Z/\YXC next bs tx sources/\ YlX next bs bo buf(Yde sources)) ->Yow b bs bo arr tx buf lo next -> (forall a,YC tx 72 a ->memory next a=memory b a) ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->88<=w2n(YD bs) ->w2n(YD bs)+24<=w2n arr+128 ->w2n arr+128<=w2n tx ->Yb8 b tx -> (forall r,List.In r sources ->w2n tx+72<=w2n(Yq r)) -> (forall r q,List.In r sources ->List.In q sources ->Yq r<>Yq q ->Yav(YV r)q) -> (forall bw,Yl next bs 32=panSem.Word bw ->Yep next bw) ->Ye7 t bs arr/\Ycd(YDy bs arr)next t/\ exists y,follows_route YewW(Yh guestFn_merge_tx_into_block)en YtJ y/\ evaluate(YtJ,y)=(Some(panSem.Return ret),z) /\(sources=nil ->Yql y).
Proof.
intros owns M At E Run Exit(X&Loop&R&D&W&St&Peer) (_&Rows&_)Tx Order Front Low Before Fit K L T Fields Floor Pair Empty.
pose proof(Y5N next en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X E Loop)as En.
pose proof(proj1(proj1 En))as(hp&os&fs&ws&_&_&_&_&TF&_&_&_&_&Ts&_).
assert(FieldsE:Yb8 en tx).
{ apply(Yih b en tx Fields).
intros spec I;pose proof(YDe spec I).
transitivity(Yl next tx(record_offset spec));[exact(f_equal(fun x=>Yl x tx(record_offset spec))E)|].
unfold Yl;apply Tx;unfold YC;rewrite Yo by(pose proof(w2n_lt fence);lia);lia. }
assert(OB:owns bs 80)by(left;left;left;left;split;reflexivity).
assert(OT:owns tx 72)by(left;left;right;split;reflexivity).
assert(EmptyEn:forall bw,Yl en bs 32=panSem.Word bw ->Yep en bw).
{ change(forall bw,Yl(Yj en)bs 32=panSem.Word bw ->Yep(Yj en)bw);now rewrite E. }
destruct(YhUq initial en z ret bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns hp0 outer sources X M At(proj1 En) (Yx6 next en bs tx buf arr msg owns X E W) (YhUF next en bs tx sources E St)(YX1 next en bs bo buf _ E Peer)Order Front Low Before Fit OB OT K L T(YqJ next en bs _ E Rows)FieldsE(YMg next en tx hp0 outer sources D(YEJ next next en tx E(YTA next tx))Ts) (YUX next en hp0 sources X E R)Floor Pair EmptyEn Run)as(Final&Words&Route).
split;[exact(YqJ z t bs _ Exit Final)|split;[|exact Route]].
intros base len a G C.
exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(Words base len a G C)(f_equal(fun x=>memory x a)E))).
Qed.
End Qc5p.
Module Qc5q.
Import Qbpl Qaa QlP QbpO Qb7X QboU QeD QU QHd QnO Qc48 Qlt Qc47 QawZ Qbx Qxk QW0 Qb7a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qfr QaQ QQ QG QY Qab QT Qaf QJ QqP Qcb Qay Qeg Qa9 Qah.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import Qc4A Qb7P QaC QZ Qas QbU QU QbV Qfy Qcz QfQ Qaf SiteTracker Qaa QJ.
Import alignment.
Import Qc4B QAG Qg8 Qb6W QboN QUq QauK QeD QcY Qan Qai QaV.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import Qc4C Qc4D.
Import panLang.
Import Qc4E QfR QAG QaT QbC.
Local Abbreviation scan_loop:=(While outer_guard Ycz).
Import QCN QMw Qau Qat Qae.
Import Qc4W Qc4X QAd QDA Qxk Qb6W QaQ Qlt.
  Import QboU QCK Qxc Qt8 Qah QeD Qai QzW.
Import list.
Import pan_commonProps.
Import Qay Qan Qe3 Qcy Qau Qat Qfw Qae QBU QaC QaT Qa8 QU QY QQ QT Qaf QJ QZ QaP QaQ Qit QdB Qbl QbC Qas.
Import Base.
Import words alignment.
Import QT QU Qit QQ Qab QJ Qat Qae Qa8 QayT QlP.
Import QbU QaC ProtectedGlobal Qaa.
Import QaP QG Qb6W Qg8 Qfy Qas Qfr Qxk Qbou QaV Qb7X QAd Qboq QaQ Qlt.
Import QKb QuB Qay QzW QAG Qxc QvH QtF.
Import Qc5S QCK QPu Qbl QbC Qcy Qau QZ.
  Lemma source_peers {F}(s:state 64 F)bs tx msg fence first bo buf dir(owns X:word 64->N->Prop):Y7 s bs tx msg fence first(fun b n=>owns b n \/X b n) ->YOG s dir buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx -> (forall p k,X p k ->w2n fence<=w2n p) ->YlX s bs bo buf X.
Proof.
intros(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&Bs&Ts&Block&Tx&Warm&Gr&ND&Bounds)Span Before Hi Above hp r ix Ptr(_& (_&Slot) &_&_&_&Ready&_)Name Width Live.
assert(h=hp)by(unfold Yn in H,Ptr;rewrite H in Ptr;now injection Ptr);subst h.
destruct(Ybq s bs _ os YaJ Block ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& (_&Field) &_).
assert(I:List.In q((os++fs)++ws))by(apply List.in_or_app;left;apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
destruct(proj1 Gr q I)as(Rq&Apart).
change(Yl s bs 72=Word(Yq q))in Field.
assert(r=q)by(apply(Ya9 s hp hp r q Ready Rq);congruence);subst r.
split;[|split;[|split]].
- intros b m S;specialize(Above b m S);pose proof(Bounds b m(or_intror S));lia.
- intros b m S;specialize(Above b m S);unfold YU;lia.
- intros b m c k S P;exact(Apart b m c k(or_intror S)P).
- intros b m c k S P;specialize(Above b m S);pose proof(Span hp ix Ptr Name Live c k P);unfold YU;lia.
Qed.
  Import Qc5T Qc5W Qc3e Qc5f QXF Qc5p QyZ QzJ QlE QnO QKn Qb7a QBU QdJ Qxr Qw1 Qhj QlP Qaa.
Definition YhUs(en t:state 64 HostMemory.HostMemory)bs bo:= (forall off,16<=off/\off+8<=72 ->memory t(bo+n2w off)%w=memory en(bo+n2w off)%w) /\ forall a,w2n(YD bs)+52<=w2n a ->w2n a+8<=w2n bo ->memory t a=memory en a.
Lemma YhUt(en b final t:state 64 HostMemory.HostMemory)bs bo arr tx buf lo:Yj b=Yj en ->Yow b bs bo arr tx buf lo final ->Ycd(YDy bs arr)final t ->lo<=w2n bs ->w2n bs+80<=w2n(YD bs) ->w2n(YD bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->YhUs en t bs bo.
Proof.
intros Frame(_&_&Gap&Out)Merge Low Key BO Above.
assert(Keep:forall a,w2n(YD bs)<=w2n a ->w2n a+8<=w2n arr+128 ->memory t a=memory final a).
{ intros a L U;apply(Merge _ _ a(conj eq_refl eq_refl));unfold YC,Ydl;lia. }
split.
- intros off FitOff;assert(Fit:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yo by(pose proof(w2n_lt arr);lia);lia).
rewrite Keep by lia;rewrite(Out off FitOff);exact(f_equal(fun x=>memory x(bo+n2w off)%w)Frame).
- intros a L U;rewrite Keep by lia;rewrite(Gap a ltac:(unfold YC;lia)ltac:(lia)L).
exact(f_equal(fun x=>memory x a)Frame).
Qed.
Theorem YhUu input ctxt s0 k out(sys en t tailfin:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address(wanted:word 64->Prop):let seed:=YW3 en dir buf packet in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YPN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydg u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in base_addr start=n2w sourceBase ->reached QG.entry_call start Yas out ->reached Yas out Yba en ->w2n(YD bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yal bs tx ->w2n(YD bs)+52<=w2n arr+128 ->w2n pl+64<=w2n bs ->w2n(YD bs)+52<=w2n bo ->w2n bo+72<=dimword 64 -> (forall a,wanted a ->104<=w2n a/\w2n a+8<=floor) -> (forall a,wanted a ->(88<=w2n a/\w2n a+8<=w2n bs) \/YgA pl bo a) ->sourceBase<=w2n msg ->Tables en ->FLOOKUP(globals en)Ybw=Some(ValWord buf) ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->let lo:=N.max(w2n nib+64)(w2n YG)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbI en msg -> (forall a,wanted a ->Yfh owns lo bs arr buf a) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock t ->YjK en bs tx buf arr ->Ye7 en bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yba en ->FLOOKUP(globals sys)Ybw=Some(ValWord buf) ->w2n bs+80<=w2n(YD bs) ->w2n bo+72<=floor ->let P:=fun t=>Ykf t bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in((exists h0 o,Yn tailfin h0/\Yh5 tailfin tx h0 o nil) \/P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoT,ep)=(None,fin) /\Yj tailfin=Yj fin) ->let bytes:=w2n stop-w2n packet in Y7 tailfin bs tx msg fence first owns ->96<=bytes ->w2n msg+176<=w2n packet ->memaddrs en=memaddrs tailfin ->be en=be tailfin -> (forall a,(forall i,i<96 ->a<>(packet+n2w i)%w) ->memory en a=memory tailfin a) -> (forall k,List.In k YrY ->FLOOKUP(globals en)k=FLOOKUP(globals tailfin)k) ->YFL en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yl en dir 24=Word(n2w 0) ->YbG tailfin msg ->Yb8 tailfin tx ->Yv6 tailfin bs ->evaluate(Yba,en)=(None,t) ->exists b final hp0 outer sources,reached Yba en Ybs b/\ evaluate(Ybs,b)=(None,final) /\Yj b=Yj en/\ Yh5 b tx hp0 outer sources/\ ((exists h0 o,Yn tailfin h0/\Yh5 tailfin tx h0 o nil) ->sources=nil) /\ ( ((exists v,Ygu sources v) ->wanted(pl+n2w 48)%w/\ Yh2S b bs pl tx msg fence first seed/\ forall mid,reached Ybs b YbB mid ->let Loop:=fun X u=>YkN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Ydg u bs tx buf arr msg owns X/\YhG u hp0 sources X/\YlX u bs bo buf(Yde sources) /\YjK u bs tx buf arr) /\YbI u msg) /\Ym3 b u tx wanted/\Ykb mid u tx in(forall s X,reached YbB mid(Yh guestFn_idx_start_storage)s ->Done s ->Ymp s msg ->Loop X s ->Ydg s bs tx buf arr msg owns X ->Yh1r mid s bs pl msg X ->FLOOKUP(globals s)Ybw=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->YnK s tx addr) ->YUQ start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YvH s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Yh1r mid t bs pl msg(Yg3 s t X))) ->Ye7 t bs arr/\YhUs en t bs bo/\Yow b bs bo arr tx buf lo final/\Ym3 b final tx wanted/\ ((forall a,YgA pl bo a ->wanted a) -> (forall y,sources<>nil ->reached Yba en YUu y ->YhSU y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop) ->YOw bs pl rows n bo arr tx log buf cell dir msg fence first floor owns packet(w2n stop-w2n packet)t/\ (forall a,YgA pl bo a ->memory t a=memory en a))).
Proof.
intros seed owns Reg Tables D start Base Root Sys KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg(X&Ext&RegE&Work)KB Nib lo L F I Before Hi Align Stable Words U P Cut Cb Rb BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor Live Ret bytes Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Run.
destruct(YhUJ tailfin en bs tx msg fence first owns packet bytes Rt(or_intror(conj eq_refl eq_refl))Len Packet Keep Fields0 Em0)as(Fields&Em).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Sys)as At.
destruct(Y2y en t(YJ _ _(proj1 M)_ _ At)Run)as(b&final&x&z&rv&Build&BRun&Frame&Merge&Ex&Eval&Exit&Time).
destruct(YhUW tailfin en b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first livefloor kbuf address Ret Rt Len Packet Hi Dom Byte Keep Keys Cat Zero Warm Frame)as(hp0&outer&sources&HeapB&WarmB&FitB&Nil&Floor&Pair&Dir&Rows&Inside&Seed).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Frame|split;[exact Dir|split;[exact Nil|]]]]].
intros Sites.
pose proof(YaP _ _ _ _ Build)as Ct;rewrite Run,BRun in Ct;cbn[snd]in Ct.
assert(Init:Tables b).
{ exists X;split;[exact Ext|split;[exact(YezV en b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Frame RegE)|exact(Yx6 en b bs tx buf arr msg owns X Frame Work)]]. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
destruct(YhUX input ctxt s0 k out sys en b final bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib wanted seed hp0 outer sources(w2n hp0-w2n fence)D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Range Selected Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align(YnT en b msg Frame Stable)Words U P(N.le_trans _ _ _ Cut Ct) (YN4 en b bs tx buf arr Frame Cb)(YqJ en b bs _ Frame Rb)BoArr88 ArrBuf ArrFloor SysR SiteS BufKey BsKey BoFloor(YhRp en b bs Frame Em)Dir Rows Inside WarmB FitB Seed(Yh2W en b bs pl rows n bo arr tx log buf cell dir floor fence Frame Cat)ltac:(intros q Q;unfold Yn in Q,HeapB;rewrite HeapB in Q;injection Q as<-;lia)Sites BRun)as(Post&Carry&Tx&Obs).
assert(Empty:Yv6 final bs).
{ destruct Post as(Z&_&_&_&_&St&_);exact(YhUB final bs tx sources St). }
assert(FB:Yb8 b tx).
{ change(Yb8(Yj b)tx);now rewrite Frame. }
unfold lo in L;change(w2n YG)with 2701132496 in L.
destruct(YhUr start b final x z t rv bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first hp0 outer sources lo M(reached_trans _ _ _ _ _ _ At Merge)Ex Eval Exit Post Carry Tx ltac:(lia)ArrFloor ltac:(lia)ltac:(lia)BOend ltac:(lia)ltac:(lia)ltac:(lia)FB Floor Pair Empty)as(Result&Gap&y&Route&Tail&ZeroTail).
split;[exact Result|split;[exact(YhUt en b final t bs bo arr tx buf lo Frame Carry Gap L BsKey BO BoArr88)|split;[exact Carry|split;[exact Obs|]]]].
intros All Pairs.
destruct Post as(Z&Loop&_).
pose proof(Y0v final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(Yed final _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Loop)))as CatalogEnd.
assert(Side:Yql y \/YhSU y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop).
{ destruct(classic(sources=nil))as[NilS|Used];[left;exact(ZeroTail NilS)|right].
exact(Pairs y Used(reached_trans _ _ _ _ _ _ Merge(YdH _ _ _ _ _ Route))). }
destruct(YhSW start x y z bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop rv M(reached_trans _ _ _ _ _ _ At Merge)Route Tail Packet(Y7Y final x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ex CatalogEnd)Side)as(End&Rest).
split;[exact(Y7Y z t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit End)|].
intros a W;change(memory(Yj t)a=memory(Yj en)a);rewrite Exit,<-Frame.
exact(eq_trans(Rest a W)(eq_trans(f_equal(fun st=>memory st a)Ex)(proj2 Obs a(All a W)))).
Qed.
End Qc5q.
Module Qc5r.
Import Qan QeG.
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
Import Qat Qae Qaa Qau QG QQ QJ QU.
Open Scope N_scope.
Import QaQ QIo Qbh QbC Qbl.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qan Qau Qbh Qat Qae Qa8 QU QQ QJ Qbi QaQ Qbl QbC Qdi.
Import Base.
Import words alignment.
Import QU Qaa QQ QJ Qat Qae Qbi Qbh Qbl QbC Qdi Qa8 QaQ.
Import QIo QeG QbpU QuB Qqv Qc2n QaCr Qeb Qai.
  Theorem YhUv {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first(owns:word 64->N->Prop):Y7 s bs tx msg fence first owns ->YzJ s bs pl rows n bo arr tx log buf cell dir floor packet bytes ->w2n msg+176<=w2n packet ->owns packet bytes ->memaddrs t=memaddrs s ->be t=be s -> (forall h,Yn s h ->forall a,w2n a+8<=w2n h ->(w2n a+8<=w2n packet \/w2n packet+bytes<=w2n a) ->memory t a=memory s a) ->Ye7 s bs arr ->Ye7 t bs arr.
Proof.
intros Runtime(hp&parts&records&zones&old&fresh&ix&H&Dir&B&T&G&Strong&_)After Own Dom Byte WriteAll R0.
pose proof Runtime as(h&os&fs&ws&Ptr&Al&Max&BsTx&TxF&FM&MF&FH&_&_&Bl&Tr&Warm&Gr&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
pose proof(WriteAll hp H)as Write.
assert(Frame:forall a,YiJ bs tx msg((os++fs)++ws)a ->memory t a=memory s a).
{ intros a[BB|[TT|[Msg| (r&b&size&I&Seg&Cell)]]];apply Write;unfold YC in*;try lia;try(left;lia).
- destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcI s hp _ _ _ _ Live Base Wide b size Seg)as(_&_&End);lia.
- pose proof(proj2(proj1 Gr r I)packet bytes b size Own Seg)as Ext;unfold YU in Ext;destruct Ext;[right|left];lia. }
assert(BoEq:old=os).
{ apply(YhY s hp hp bs _ _ _ B Bl);intros r I;[exact(proj1(proj1 G r(in_or_app _ _ _(or_introl I))))|exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I))))))]. }
subst os.
assert(BlT:List.Forall2(YaV t bs)(block_rows++[YaJ])old).
{ apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros a C;apply Frame;left;exact C]|exact B].
intros spec I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity]. }
assert(ReadyT:forall r,List.In r old ->YaD t hp r).
{ intros r I;destruct(Strong r(in_or_app _ _ _(or_introl I))(or_introl I))as(L&W&Wide&Live).
split;[exact L|split;[exact W|split;[exact Wide|]]].
apply(Yf8 s t hp hp _ _ _(table_lanes r)_ Live(N.le_refl _)W eq_refl Dom Byte).
intros b len a Seg C;apply Frame;right;right;right;exists r,b,len;split;[apply in_or_app;left;apply in_or_app;left;exact I|exact(conj Seg C)]. }
exact(rows_transfer_same_old s t hp hp bs arr old B BlT(fun r I=>Strong r(in_or_app _ _ _(or_introl I))(or_introl I))ReadyT R0).
Qed.
Import Parameters.
Import QG.
Theorem YhUw {F}(start s t:state 64 F)lower rv bs pl rows n bo arr tx log buf cell dir floor packet(stop:word 64)msg fence first(owns:word 64->N->Prop):w2n YG<=w2n bs ->mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YoK s ->Ya s(strlit "out")packet ->evaluate(YoK,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Y7 s bs tx msg fence first owns ->YzJ s bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet) ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->owns packet(w2n stop-w2n packet) ->Ye7 s bs arr ->Ye7 t bs arr.
Proof.
intros Sponge M Base U P Site Out Done Cut Tables Catalog Msg Ext Own R.
pose proof Tables as(hp&os&fs&ws&H&Al&Max&BH&TH&Fence&MH&First&_&_&_&_&_&_&_&Bounds).
pose proof(proj2(proj2(Bounds packet _ Own)))as RoomEnd.
assert(Valid:Yus hp).
{ unfold Yus;change(w2n hp<=scratchStart)in Max;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Max Al)]. }
destruct(YhPz start s t lower packet hp rv M Base U P Site Out H Valid Done Cut)as(top&Top&AlTop&Span&Dom&Byte&Names&Write).
refine(YhUv s t bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence first owns Tables Catalog Msg Own Dom Byte _ R).
intros h Ptr a Small Away.
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
apply Write;[exact Small|intros ->;rewrite Yo in Away by(pose proof(w2n_lt hp);lia);lia].
Qed.
End Qc5r.
Module QK4.
Import Qan Qay.
Import finite_map.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QaC Qas QbU Qb8 QaH QU QbV Qab QaV Qai Qah QY QG QQ QN QT Qaf QJ Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qcc Qaw.
Import finite_map.
Import QaCr QfQ QaY Qc2j Qavy Qc2r QawX Q6j QaG QZ Qc2s Qc5q QuB Qc5r QawZ Q5U.
  Definition YNK {F}(sys fin:state 64 F)rv bs pl rows n bo arr cell:Prop:=exists before mark last packet tx log buf directory floor msg fence tab(stop:word 64),reached body sys YeJ before/\Ya before(strlit "out")packet/\ evaluate(Yba,before)=(None,mark) /\ evaluate(YoK,mark)=(Some(panSem.Return rv),last) /\Yj fin=Yj last/\ system_builder_geometry sys bs tx arr buf floor/\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ w2n arr+128<=w2n packet/\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ Ye7 mark bs arr/\ ((forall off,16<=off/\off+8<=72 ->memory mark(bo+n2w off)%w=memory before(bo+n2w off)%w) /\ forall a,w2n(YD bs)+52<=w2n a ->w2n a+8<=w2n bo ->memory mark a=memory before a) /\ (forall a,YgA pl bo a ->memory mark a=memory before a) /\ let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence tab)packet stop in YOw bs pl rows n bo arr tx log buf cell directory msg fence tab floor owns packet(w2n stop-w2n packet)mark.
Theorem YhUx input ctxt s0 k b sys fin rv lower bs pl rows n bo arr cell:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->reached QG.entry_call start body sys ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->lower<=clock fin ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n cell+8<=w2n bs -> (forall s t child,reached body sys prepared s ->YF s child ->evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),t) ->lower<=clock t ->forall a,YgA pl bo a ->memory t a=memory s a) ->YNK sys fin rv bs pl rows n bo arr cell ->YbT sys bo arr pl rows n bs cell ->YbT fin bo arr pl rows n bs cell/\Yl fin bo 64=Yl sys bo 64/\ Ye7 fin bs arr/\ forall u v,reached body sys YeJ u ->evaluate(Yba,u)=(None,v) ->YhUs u v bs bo.
Proof.
intros D start Beacon Local Root Run Cut U P Cell Words Merge C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
destruct(YUY start sys body(proj1 M)eq_refl eq_refl Root)as(out&Out&Site).
destruct Merge as(before&mark&last&packet&tx&log&buf&directory&floor&msg&fence&tab&stop&At&Packet&Inc&Mark&RetFrame&Geo&J&Early&Room&Ext&Rows&Output&Keep&Gr&Safe).
assert(Visit:reached body sys YoK mark)by(eapply reached_child;[exact At|rewrite system_incorporate_shape;apply seq_right_run;exact Inc]).
assert(OutM:Ya mark(strlit "out")packet)by(unfold Ya;rewrite(Yig _ _ _ _ Inc);exact Packet).
pose proof(YaP _ _ _ _ Visit)as Time;rewrite Run,Mark in Time;cbn[snd]in Time.
assert(Sponge:w2n YG<=w2n bs).
{ pose proof C as((BG&_) & (old0&h0&key0&j0&owner0&tab0&_&_&_&_&_&_&_&_&_&B0&_&Sp&_) &_).
rewrite BG in B0;injection B0 as<-;exact Sp. }
pose proof(YhUw start mark last lower rv bs pl rows n bo arr tx log buf cell directory floor packet stop msg fence tab _ Sponge M(Yac _ _ _ D)U P(reached_trans _ _ _ _ _ _ Root Visit)OutM Mark ltac:(lia)Gr Safe Room Ext(or_intror(conj eq_refl eq_refl))Rows)as LastRows.
assert(Block:w2n bs<=w2n packet).
{ destruct Gr as(h&os&fs&ws&H&A&Max&BL&TL&MF&Fst&Limit&_);lia. }
pose proof(YeFk input ctxt s0 k b out sys lower bs pl rows n bo arr cell D Beacon Local Out Site ltac:(rewrite Run;exact Cut)C Cell U P Words)as ProcessCells.
pose proof(YhPq input ctxt s0 k b out sys fin lower bs pl rows n bo arr cell rv before D Beacon Local Out Site U P Cut Run C Cell At(YeEy input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv(YgA pl bo)D Out Site U P Cut Run C Cell ProcessCells))as Earlier.
pose proof C as(Payload& (old&Journal) &_);pose proof(proj1 Payload)as Bs.
destruct(YhQ4 sys mark bs pl rows n bo arr tx buf floor old msg fence tab _(YJ _ _(proj1 M)_ _ Root)Visit Geo Gr Payload Journal(fun a F=>eq_trans(Keep a F)(Earlier a F)))as(Inputs&Fields).
pose proof(YhQ3 input ctxt s0 k sys fin mark last rv packet bs pl rows n bo arr tx log buf cell directory floor old old msg fence tab stop lower D U P Cut Root Run Visit Mark RetFrame Geo Journal Bs J OutM Early ltac:(lia)Inputs Fields Room Ext Gr Safe)as Fin.
destruct Fin as(Cf&Count);split;[exact Cf|split].
- destruct Journal as(h&key&j&hdr&t0&_&_&_&_&_&_&_&_& (_&_&_&Read) &_).
destruct(Read 64 old(or_intror(or_introl eq_refl)))as(_&_&V);rewrite Count;exact(eq_sym V).
- split;[exact(YqJ last fin bs _ RetFrame LastRows)|].
intros u v Ru RunU.
assert(u=before)by exact(YDY sys u before(YJ _ _(proj1 M)_ _ Root)Ru At).
subst u;rewrite Inc in RunU;injection RunU as<-;exact Output.
Qed.
End QK4.
Module Qc5s.
Import Qao Qaa QdZ.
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
Import QZ QU QJ QQ QbK QbJ.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import Qah Qac.
Import asm.
Import panLang.
Import Parameters.
Import Qaw.
Import SourceSemantics Parameters.
Import QaG Qai QCQ QBa QSw QaYZ Qfv Qp2 Qcl Qju Qk6 QYz QfC QbE4 QwD QbBu QaS QNj.
Definition YhUy(ev rec a:word 64):= (exists i,List.In i[8;16;88;136;232] /\a=(ev+n2w i)%w) \/ (w2n rec+104<=w2n a/\w2n a<w2n ev).
Definition YhUz {F}(s:state 64 F)ev rec:=YcF s ev rec/\(exists l,Yl s ev 88=panSem.Word l/\YDQ s ev rec l/\Yl s l 16=panSem.Word(n2w 4)) /\ (forall a,Yev s ev a ->YhUy ev rec a) /\ forall l data,Yl s ev 88=panSem.Word l ->Yl s l 0=panSem.Word data ->w2n rec+104<=w2n data.
Lemma YhV0 {F}(s t:state 64 F)ev rec:YhUz s ev rec ->memaddrs t=memaddrs s -> (forall low,YaK low(globals s) ->YaK low(globals t)) -> (forall a,YhUy ev rec a ->memory t a=memory s a) ->YhUz t ev rec.
Proof.
intros(Pk& (l&Slot&Pl&Cap) &Loc&Data)Dom Heap Keep.
assert(W:forall a,Yev s ev a ->memory t a=memory s a)by(intros a A;exact(Keep a(Loc a A))).
assert(E:forall i,List.In i[8;16;88;136;232] ->Yl t ev i=Yl s ev i)by(intros i I;apply Keep;left;exists i;auto).
split;[exact(Yop s t ev rec Pk Dom Heap W)|split].
- exists l;rewrite E by(cbn;auto);split;[exact Slot|split].
2:{ unfold Yl;rewrite W;[exact Cap|right;exists l;split;[exact Slot|exists 16;cbn;auto]]. }
intros b c B C;rewrite E in B,C by(cbn;auto 7);exact(Pl b c B C).
- split;[intros a A;exact(Loc a(Y8C s t ev rec a Pk W A))|].
intros header data Name Start;rewrite E in Name by(cbn;auto).
apply(Data header data Name).
unfold Yl in Start;rewrite W in Start;[exact Start|].
right;exists header;split;[exact Name|exists 0;cbn;auto].
Qed.
Theorem YhV1 input ctxt s0 k lower s ev rec0:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec0) ->YhUz s ev rec0.
Proof.
intros D start U P Site Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as B.
destruct(Yd7l start s(proj1 M)Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(YcvL start s lower M B U P Site Time)as(m&W&Ext);unfold Ya in W,Msg;rewrite Msg in W;injection W as<-.
pose proof(YXd op z ret Run)as Tick;pose proof(Y59 start op(lower+1)M B U P Open ltac:(lia))as Arena.
pose proof(YeV input ctxt s0 k QG.entry_call YfN op(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeV input ctxt s0 k QG.entry_call YfN op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
pose proof Arena as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&Top&_&Af&As_).
assert(A:YbQn op)by(exists fp,sp;auto 7).
destruct(YbQo op z ret(YJ _ _(proj1 M)_ _ Open)A Run)as(c&Ret&Fr).
pose proof(path_mapped _ _ _ _ M Open)as Mo.
pose proof(YeV input ctxt s0 k _ _ op(strlit "evm_empty")D Open ltac:(cbn;auto))as Em.
pose proof(YeV input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto))as Es.
assert(Room:w2n msg+176<=dimword 64)by(change scratchStart with 2952790016 in Ext;change(dimword 64)with 18446744073709551616;lia).
assert(Sep:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by lia.
pose proof(YHC op z parent msg fp sp _ ret Mo Ev Arg Fp Sp Order Sep Room(Ybt op msg 120)Run)as Len.
pose proof(YH2 op z _ Mo Arena Run Logic.I)as Az.
destruct(YVO op z parent(n2w 0)msg fp sp _ ret Mo Em Ev Cur K Arg Fp Sp Order Sep Room(Ybt op msg 120)Len Run Az)as(ch&rec&Ret' &Ac&C&Low&Gap&Stack&_);rewrite Ret in Ret';injection Ret' as<-.
intros E R.
unfold YF in E,Ac;rewrite(f_equal(@globals _ _)End:globals s=globals z),Ac in E;injection E as<-.
rewrite(f_equal(@globals _ _)End:globals s=globals z),C in R;injection R as<-.
assert(Ez:empty_word z)by(unfold empty_word in*;rewrite<-(f_equal(@globals _ _)End:globals s=globals z);exact Es).
destruct(Yf8X input ctxt s0 k op z(n2w 0)msg ret D Open K Arg Run Az Ez)as(child&r&Ret0&Cr&_&Full).
rewrite Ret in Ret0;injection Ret0 as<-;rewrite C in Cr;injection Cr as<-.
destruct(YfRO input ctxt s0 k op z(n2w 0)msg ret D Open K Arg Run Az Ez)as(child&r&Ret0&Cr&Where).
rewrite Ret in Ret0;injection Ret0 as<-;rewrite C in Cr;injection Cr as<-.
destruct(Yf8t op z parent(n2w 0)msg ret Mo Em Ev Cur K Arg Run)as(child&r&l&Ret0&Cr&L88&Pl).
rewrite Ret in Ret0;injection Ret0 as<-;rewrite C in Cr;injection Cr as<-.
destruct(YcNj op z parent(n2w 0)msg ret Mo Ev Cur K Arg Run)as(c1&r1&Rc1&_&_&_&_& (l1&d1&_&_&_&Slot1&_&_&Cap1) &_).
rewrite Ret in Rc1;injection Rc1 as<-;rewrite L88 in Slot1;injection Slot1 as<-.
apply(YhV0 z s c rec).
- split;[apply Full;destruct Fr as(_&Roof&_);lia|split;[exists l;auto|]].
split.
2:{ destruct(YcNj op z parent(n2w 0)msg ret Mo Ev Cur K Arg Run)as(c0&r0&Rc&_&Rr&_&_&_&Data).
rewrite Ret in Rc;injection Rc as<-;rewrite C in Rr;injection Rr as<-;exact Data. }
intros a A';destruct(Where a A')as[->|[->|W]];[left;exists 88;cbn;auto|left;exists 136;cbn;auto 7|now right].
- exact(f_equal(@memaddrs 64 _)End).
- rewrite(f_equal(@globals _ _)End:globals s=globals z);auto.
- intros;rewrite(f_equal(@memory _ _)End:memory s=memory z);reflexivity.
Qed.
Import Qni Qch QbI Qfe Qfj Qav Qdg Qaz Qap.
Local Example prepare_heap_checks:check_marks[]Ya1=true/\Yg5 Ya1=true/\ excludes_site YmI YmR Ya1=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhV2 {F}(s t:state 64 F):mapped s ->evaluate(preparation,s)=(None,t) ->forall low,YaK low(globals s) ->YaK low(globals t).
Proof.
intros M Run low L.
destruct(Qaz.YaB YE preparation s)as(cost&Work).
destruct(YCC s t cost(proj1 M)Run Work)as[(Same&_)|(en&z&value&i&Ce&In&Call&W&Out&Cost&Dom&Visit)].
- now rewrite(f_equal snd Same:globals t=globals s).
- rewrite(f_equal snd Out:globals t=globals z).
destruct prepare_heap_checks as(Marks&Pure&No).
rewrite<-(f_equal snd In:globals en=globals s)in L.
exact(YNX Ya1 en z low _ Ce Marks Pure No L Call I).
Qed.
Lemma YhV3 ev rec a:YH ev ->w2n rec+104<=w2n ev ->YhUy ev rec a ->Ye9 ev rec a/\a<>(rec+n2w 24)%w/\scratchStart<=w2n ev.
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
End Qc5s.
Module Qc5t.
Import QDm Qbs QaC QaH QaV Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa Qac Qhf Qan QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbL QsJ Qnh Qfv QfG Qbm Qmm QA0 QxQ Qca QkG Qa9 QET QhN Qa2 Qac QaG.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yl t child 112=Word msg/\Yl t msg 136=Word(n2w 0) /\(Yl t msg 168=Word(n2w 1) \/Yl t msg 104=Yl s msg 24).
Import Qaie Qaif Qej QcQ ProtectedGlobal.
Import QXB QawR.
Theorem YhV4 input ctxt s0 k sys s t post lower child msg te bs pl rows n bo arr tx log builder fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->opened_child_layout s child ->Yl s child 112=Word msg ->Yhv s msg te ->Ygt s msg bs ->Yc8 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydu s child msg ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->Yg8 s child ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post ->YF post child/\Yg8 post child.
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run Stack AtPost.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Success:evaluate(preparation,s)=(None,post)).
{ apply(YeFf sys s post(YJ _ _(proj1 M0)_ _ Sys));[eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact AtPost]. }
assert(Placed:forall finish,YC1 false s finish t(ValWord child) ->YF finish child ->Yg8 finish child ->YF post child/\Yg8 post child).
{ intros finish(z&Site&Eq&Tail)Ac S. assert(z=post)by(exact(YdZd sys z post(YJ _ _(proj1 M0)_ _ Sys)(reached_trans _ _ _ _ _ _ Child Site)AtPost));subst z.
split;[unfold YF;rewrite(f_equal snd Eq:globals post=globals finish);exact Ac|exact(Yd91 finish post child Eq S)]. }
destruct(Yd83 s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Cause)].
{ exact(Placed s Skip(proj1(proj2 Layout))Stack). }
assert(Normal:raised=false)by(destruct raised;[pose proof(Cause eq_refl);congruence|reflexivity]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yl depth child 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Env:Yhv depth msg te)by(unfold Yhv,Yl in*;now rewrite Mem).
assert(Args:Ygt depth msg bs)by(unfold Ygt,Yl in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold Yn;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite<-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(YDs s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycn depth child 112 Md Rec);[lia|reflexivity]).
destruct(YRE raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yao dispatch child 112 msg)by(change(Yao(Yj dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:Ygt dispatch msg bs)by(change(Ygt(Yj dispatch)msg bs);now rewrite Frame).
assert(Ge:Yc8 dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Ydu dispatch child msg).
{ change(Ydu(Yj dispatch)child msg);rewrite Frame;change(Ydu depth child msg);unfold Ydu,Yl in*;now rewrite Mem,Gl. }
assert(Cells:Yd9 child)by(apply Ylw;rewrite<-(proj2 Me);apply(Ycn dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YB QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YA QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaP _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:YgG dispatch(child+n2w 168)%w)by(apply(Yu1 start s depth dispatch lower child _ M0(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);lia);lia).
subst raised;apply(Placed finish Exit).
{ unfold YF;rewrite(YbN _ _(@YnJ _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun);exact Ev. }
assert(Words:forall j,List.In j[8;16;232] ->Yl finish child j=Yl s child j).
{ intros j Member;assert(O:YgG dispatch(child+n2w j)%w).
{ apply(Yu1 start s depth dispatch lower child _ M0(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At).
assert(j<=232)by(destruct Member as[<-|[<-|[<-|[]]]];lia);rewrite Yo by(pose proof(proj1 Cells);lia);lia. }
pose proof(YdZj input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord Member O Eval)as Held.
change(Yl(Yj finish)child j=Yl s child j);rewrite End;change(Yl ended child j=Yl s child j);rewrite Held.
change(Yl(Yj dispatch)child j=Yl s child j);rewrite Frame;change(Yl depth child j=Yl s child j);unfold Yl;now rewrite Mem. }
destruct Stack as(base&h&cap&fp&sp&Ptr&Ht&Cap&Size&Limit&Low&Fits&Sp&Fp&Floor0&Ordered&Upper).
assert(O:Yeq(w2n child)(globals depth))by(exists fp,sp;rewrite Gl;auto).
destruct(YdZk depth finish rv _(proj1 Md)O PrepRun)as(f&p&Fz&Sz&Both).
pose proof(YbN _ _(@YnJ _ _)_ depth_keeps_frame_floor depth finish _(proj1 Md)PrepRun)as Keep.
rewrite Gl,Fp in Keep;rewrite Keep in Fz;injection Fz as<-.
exists base,h,cap,fp,p;rewrite !Words by(cbn;auto);repeat first[assumption|split|lia].
Qed.
End Qc5t.
Module Qc5u.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavT QavX Qcc Qas QfG Qfv QaH Qcb Qai Qab QaV Qah QN QT QJ QQ QG Qac QY Qavp QaG QaC QbU Q7e Qow Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qc5t QNs Qbo5 Qej.
Theorem YhV5 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys prepared post ->YF post frame ->Yg8 post frame.
Proof.
intros D start Out Site U P Cut Run S CellFit Post Ev.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct(YeEE input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Yco process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YB QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeEM input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as System.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as ChildSite.
assert(Prep:reached QG.entry_call start preparation after)by(exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out After)(Yrl after))).
assert(TimeA:lower<=clock after)by(pose proof(YaP _ _ _ _ TailAt)as Bt;rewrite Process,Tail in Bt;cbn[snd]in Bt;pose proof(evaluate_clock _ _ _ _ Tail);lia).
destruct(YdfO input ctxt s0 k lower after D Un Pn Prep TimeA)as(c&rec&_&_&_&A&_&_&Stack).
pose proof(proj1(proj2 Layout))as Actual;unfold YF in A,Actual;rewrite Actual in A;injection A as<-.
assert(Active:Yc8 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exact(YB8 after bs tx msg fence first _ _ Cover Wa)).
destruct(YhV4 input ctxt s0 k sys after tailfin post lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first D System ChildSite U P ltac:(rewrite Run;exact Cut)Layout Link Env Recipient Active Order Front Handle Tail Stack Post)as(V&Placed).
unfold YF in Ev,V;rewrite Ev in V;injection V as<-;exact Placed.
Qed.
End Qc5u.
Module Qc5v.
Import QQl QaC QaV Qai Qaa.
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
Import Qac Qah QaL.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qan Qar Qab Qat.
Import alignment.
Import QUK Qa9 QbU QhA Qbm Qmm QacH QacK QacN Qca Qao Q2s QMu Qace QkG Qacj Qack QZU Qaic.
Theorem YhV6 input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->reached YaM en YfL gate ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->YH child ->Yl en child 112=Word msg ->Yc8 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->List.In j[8;16;88;136;232] ->YgG en(child+n2w j)%w ->Ydu gate child msg ->evaluate(YfL,gate)=(Some(panSem.Return rv),ended) -> (Yl ended msg 136=Yl gate msg 136/\Yl ended child j=Yl gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Safe:YZa j/\ j<>64/\ j<>184)by(destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];unfold YZa;cbn;intuition lia).
destruct Safe as(Safe&D64&D184);pose proof(proj1 Safe)as Max.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YT9 start en u ended lower child msg rv a M(Yac _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yo by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Yll en msg x/\Yll en msg y).
{ split;[left;unfold YC;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YdZg en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YIv gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached YfL gate Yf1 end_arm/\evaluate(Yf1,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yaj base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMt gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycn copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd8K copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd8M input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yo in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YdZh en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Yll en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YIy owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YUa en msg a O)))).
change(memory(Yj end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
Import QBa QaH.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QSw Qk6 QaEy QYX QaEv QfG Qdg.
Theorem YhV7 {F}(start x en entry:state 64 F)lower child rec a:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start preparation x ->lower<=clock x ->opened_child_layout x child ->reached preparation x Ya1 en ->Yx en=Yx x ->reached Ya1 en YaM entry ->FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec) ->w2n rec<=w2n a ->YgG entry a.
Proof.
intros M B U P Rx T(Fr&Ev&r&Cur&Gap)Re Eq Visit Rc Above;pose proof(proj1 M)as C;rewrite Rc in Cur;injection Cur as<-.
destruct(Yd7l start x C Rx)as(op&z&msg&ret&Open&_&_&_&Run&End&Clock).
pose proof(YXd op z ret Run)as Tick.
pose proof(Y59 start op(lower+1)M B U P Open ltac:(lia))as Arena.
destruct(YH2 op z _(path_mapped _ _ _ _ M Open)Arena Run Logic.I)as(hp&fp&sp&Ptr&Ordered).
assert(G:globals en=globals x)by exact(f_equal snd Eq).
assert(A:YZ en).
{ exists hp,fp,sp;split;[unfold YaI;rewrite G,(f_equal(@globals _ _)End:globals x=globals z);exact Ptr|exact Ordered]. }
pose proof(reached_trans _ _ _ _ _ _ Rx Re)as Depth;pose proof(YJ _ _ C _ _ Depth)as Ce.
destruct(YGj start en C Depth)as(_&other&R&Init);rewrite G,Rc in R;injection R as<-.
intros q u Seen Observer;pose proof(reached_trans _ _ _ _ _ _ Visit Seen)as Path.
split;[|exact(Ybqq start en u q M B Depth A Path Observer)].
destruct(Ybqk en u(w2n rec)q Ce Init Path Observer)as(lo&hi&Lo&Hi&Bound).
exists lo,hi;split;[exact Lo|split;[exact Hi|lia]].
Qed.
End Qc5v.
Module Qc5w.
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
Import Qac Qah QaL.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qan Qab Qcw Qat.
Import alignment.
Import QbC QcX.
Import alignment.
Import Qa9 QhA Qmm Qca Qao Qlh QMu Q6h QZU Q7l QND QDm Qck QEC Qod QkG Qc5v.
Theorem YhV8 input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd9 child ->YH child ->Yao en child 112 msg ->Ydu en child msg ->Ygt en msg bs ->Yc8 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgG en(child+n2w 168)%w ->List.In j[8;16;88;136;232] ->YgG en(child+n2w j)%w ->evaluate(YaM,en)=(YdN false rv,ended) ->Yl ended child j=Yl en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFq false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFX en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHy),site)=(YdN false rv,last))in Eval.
destruct(YFY false YaM en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yis(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc8 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcM ptr 20 a ->exists b len,base b len/\YC b len a).
{ intros a Owned;destruct(Yyw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd81 input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaM en YfL gate/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN false rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaM en YfL gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN false rv,z) /\Yj end_post=Yj z).
{ exact(YLf _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc8 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Yll en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydu gate child msg).
{ exists tab;split;[rewrite(proj2(Yai _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(YhV6 input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(_&Held).
change(Yl(Yj ended)child j=Yl en child j);rewrite Final,Exit,Z;change(Yl z child j=Yl en child j).
rewrite Held;unfold Yl;apply Obs;right;split;[assert(j<=232)by(destruct J as[<-|[<-|[<-|[<-|[<-|[]]]]]];lia);rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End Qc5w.
Module Qc5x.
Import Qaz9 QazD Qc5s Qc5v Qc5w QakU Q29 QDm Qbs QaC QaH QaV Qai Qaa.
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
Import Qac Qah QaL.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qan Qcb Qab.
Import alignment.
Import Qnh Qfv QfG QxQ Qbm Qmm QA0 Qca QkG Qa9 QET QhN Qa2 QaG.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yl t child 112=Word msg/\Yl t msg 136=Word(n2w 0) /\(Yl t msg 168=Word(n2w 1) \/Yl t msg 104=Yl s msg 24).
Import QXB QawR QazA QdS QbE QNs.
Definition YhV9 {F}(s:state 64 F)child(rec:word 64):=exists base cap,Yl s child 8=Word base/\Yl s child 232=Word cap/\ (w2n base+32*w2n cap<=w2n rec \/w2n rec+104<=w2n base).
Theorem YhVA input ctxt s0 k sys s t post lower child msg te bs pl rows n bo arr tx log builder fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaA s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->opened_child_layout s child ->Yl s child 112=Word msg ->Yhv s msg te ->Ygt s msg bs ->Yc8 s bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->Ydu s child msg ->evaluate(YaA,s)=(Some(panSem.Return(ValWord child)),t) ->Yae s child ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post ->YF post child/\Yl post child 32=Yl s child 32/\Yae post child/\ (forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->scratchStart<=w2n r ->forall a,YhUy child r a ->memory post a=memory s a).
Proof.
intros D start Sys Child U P Time Layout Link Empty Inputs Group Order Floor Handle Run Buf AtPost.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Child)as Root;pose proof(path_mapped _ _ _ _ M0 Root)as M.
assert(Success:evaluate(preparation,s)=(None,post)).
{ apply(YeFf sys s post(YJ _ _(proj1 M0)_ _ Sys));[eapply reached_child;[eapply reached_child;[exact Child|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact AtPost]. }
assert(Placed:forall finish,YC1 false s finish t(ValWord child) ->YF finish child ->Yl finish child 32=Yl s child 32 ->Yae finish child -> (forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->scratchStart<=w2n r ->forall a,YhUy child r a ->memory finish a=memory s a) ->YF post child/\Yl post child 32=Yl s child 32/\Yae post child/\ (forall r,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord r) ->scratchStart<=w2n r ->forall a,YhUy child r a ->memory post a=memory s a)).
{ intros finish(z&Site&Eq&Tail)Ac Len S W. assert(z=post)by(exact(YdZd sys z post(YJ _ _(proj1 M0)_ _ Sys)(reached_trans _ _ _ _ _ _ Child Site)AtPost));subst z.
split;[unfold YF;rewrite(f_equal snd Eq:globals post=globals finish);exact Ac|split;[unfold Yl;rewrite(f_equal fst Eq:memory post=memory finish);exact Len|split;[exact(Yee finish post child Eq S)|]]].
intros r C L a A;rewrite(f_equal fst Eq:memory post=memory finish);exact(W r C L a A). }
destruct(Yd83 s t(ValWord child)(proj1 M)Run)as[Skip|(raised&depth&finish&rv&Prep&Visit&Eq&PrepRun&Exit&Cause)].
{ exact(Placed s Skip(proj1(proj2 Layout))eq_refl Buf(fun _ _ _ _ _=>eq_refl)). }
assert(Normal:raised=false)by(destruct raised;[pose proof(Cause eq_refl);congruence|reflexivity]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Prep Visit))as Md.
pose proof(f_equal fst Eq:memory depth=memory s)as Mem;pose proof(f_equal snd Eq:globals depth=globals s)as Gl.
assert(L:opened_child_layout depth child)by(destruct Layout as(Fr&B&rec&G&E);split;[exact Fr|rewrite Gl;split;[exact B|exists rec;auto]]).
assert(K:Yl depth child 112=Word msg)by(unfold Yl;rewrite Mem;exact Link).
assert(Env:Yhv depth msg te)by(unfold Yhv,Yl in*;now rewrite Mem).
assert(Args:Ygt depth msg bs)by(unfold Ygt,Yl in*;now rewrite Mem).
pose proof Group as(hp&old&fresh&warm&H&Al&Hi&_).
assert(Fr:table_heap_frame s depth hp hp).
{ constructor;try assumption;try lia;try now rewrite Gl.
- unfold Yn;rewrite Gl;exact H.
- now rewrite(proj2 Md),(proj2 M).
- pose proof(reached_trans _ _ _ _ _ _ Prep Visit)as Route;clear -Route;induction Route;[reflexivity|];rewrite<-IHRoute;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end.
- intros;now rewrite Mem. }
pose proof(YDs s depth bs pl rows n bo arr tx log builder msg fence first hp hp Group Fr)as GD.
pose proof L as(Rec&Ev&_);pose proof Env as(Sized&_&Te&Zero).
assert(Dom:memaddrs depth(child+n2w 112)%w)by(apply(Ycn depth child 112 Md Rec);[lia|reflexivity]).
destruct(YRE raised depth finish child msg te rv(proj1 Md)Ev Dom K Te Zero PrepRun)as(dispatch&ended&val&At&Frame&Eval&End).
pose proof(path_mapped _ _ _ _ Md At)as Me.
assert(LinkE:Yao dispatch child 112 msg)by(change(Yao(Yj dispatch)child 112 msg);rewrite Frame;exact(conj Dom K)).
assert(InputsE:Ygt dispatch msg bs)by(change(Ygt(Yj dispatch)msg bs);now rewrite Frame).
assert(Ge:Yc8 dispatch bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj dispatch)bs pl rows n bo arr tx log builder msg fence first);now rewrite Frame).
assert(HandleE:Ydu dispatch child msg).
{ change(Ydu(Yj dispatch)child msg);rewrite Frame;change(Ydu depth child msg);unfold Ydu,Yl in*;now rewrite Mem,Gl. }
assert(Cells:Yd9 child)by(apply Ylw;rewrite<-(proj2 Me);apply(Ycn dispatch child _ Me Rec);[lia|reflexivity|lia|reflexivity]).
assert(U':YB QG.entry_call start(lower+1))by(intros p a f args b ls sh Pair R Here Enter Cut Aren;exact(U p a f args b ls sh Pair R Here Enter ltac:(lia)Aren)).
assert(P':YA QG.entry_call start(lower+1))by(intros tag a sp fp R Cut;exact(P tag a sp fp R ltac:(lia))).
pose proof(YaP _ _ _ _ Child)as EndTime;rewrite Run in EndTime;cbn[snd]in EndTime;pose proof(evaluate_clock _ _ _ _ Run)as T.
assert(Ord:YgG dispatch(child+n2w 168)%w)by(apply(Yu1 start s depth dispatch lower child _ M0(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);lia);lia).
subst raised;apply(Placed finish Exit).
{ unfold YF;rewrite(YbN _ _(@YnJ _ _)_(proj1 depth_frame_keys)depth finish _(proj1 Md)PrepRun);exact Ev. }
{ assert(O:YgG dispatch(child+n2w 32)%w)by(apply(Yu1 start s depth dispatch lower child _ M0(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);lia);lia).
pose proof(YeYT input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first 32 D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord(or_intror(or_introl eq_refl))O Eval)as Word.
change(Yl(Yj finish)child 32=Yl s child 32);rewrite End;change(Yl ended child 32=Yl s child 32);rewrite Word;change(Yl(Yj dispatch)child 32=Yl s child 32);rewrite Frame;change(Yl depth child 32=Yl s child 32);unfold Yl;now rewrite Mem. }
2:{ intros r C Low a W.
assert(O:YgG dispatch a).
{ apply(YhV7 start s depth dispatch lower child r a M0(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At C).
destruct Layout as(_&_&r0&Cr&Gap);rewrite C in Cr;injection Cr as<-.
destruct W as[(j&I& ->)|R];[assert(j<=232)by(cbn in I;intuition lia);rewrite Yo by(pose proof(proj1 Cells);lia)|];lia. }
assert(Held:memory ended a=memory dispatch a).
{ destruct W as[(j&I& ->)|R].
- exact(YhV8 input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first j D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord I O Eval).
- exact(Yddr input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first a D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord ltac:(lia)O Eval). }
rewrite(f_equal(@memory _ _)End:memory finish=memory ended),Held,(f_equal(@memory _ _)Frame:memory dispatch=memory depth),Mem;reflexivity. }
assert(O:YgG dispatch(child+n2w 8)%w)by(apply(Yu1 start s depth dispatch lower child _ M0(Yac _ _ _ D)U' P' (reached_trans _ _ _ _ _ _ Root Prep)ltac:(lia)Layout Visit Eq At);rewrite Yo by(pose proof(proj1 Cells);lia);lia).
assert(B:Yae dispatch child).
{ change(Yae(Yj dispatch)child);rewrite Frame;exact(Yee s depth child Eq Buf). }
change(Yae(Yj finish)child);rewrite End.
exact(YeYU input ctxt s0 k sys dispatch ended val lower child bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Child(reached_trans _ _ _ _ _ _ Prep(reached_trans _ _ _ _ _ _ Visit At)))U P Time Cells Rec LinkE HandleE InputsE Ge Order Floor Ord O Eval B).
Qed.
Import QavT QavX Qcc Qas QbU Q7e.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import Qbo5.
Theorem YhVB input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post frame:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached body sys prepared post ->YF post frame ->Yl post frame 32=Word(n2w 0) /\Yae post frame/\ (forall r,FLOOKUP(globals post)(strlit "cur_cont")=Some(ValWord r) ->YhV9 post frame r/\YhUz post frame r).
Proof.
intros D start Out Site U P Cut Run S CellFit Post Ev.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qah.YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Out)as Mo.
destruct(YeEE input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Cut Run S CellFit)as(process&mid&child&msg&te&wrapper&returned&before&last&packet&tx&log&buf&directory&floor&fence&first&JournalName&WSite&Wrap&PSite&Process&Before&Remain&WrapperFrame&Exit&Cl&Time&Result&Name&Empty&Order&Front&Floor&ArrBuf&Align&BufFit&G&Warm&Inputs&C&First&Builder& (target&Target&TargetWord&TargetRead) &stop&Reservation&Results).
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof(reached_trans _ _ _ _ _ _ WSite PSite)as Body.
assert(At:reached Yas out Yco process)by(exact(reached_trans _ _ _ _ _ _ Site Body)).
assert(Un:YB QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
destruct(YeEM input ctxt s0 k lower process mid child msg te bs pl rows n bo arr tx log buf cell directory floor fence first(w2n fence)owns D Un Pn Cover(reached_trans _ _ _ _ _ _ Out At)Name Empty Reservation Inputs C Process Time)as(after&tailfin&TailAt&Tail&MidFrame&_&Child&Msg&Layout&_&Link&Env&Handle&Recipient&Ga&Wa&Ca&FirstChild&MessageFields&BeforeBlock).
pose proof(reached_trans _ _ _ _ _ _ At TailAt)as After.
pose proof(path_mapped _ _ _ _ Mo After)as Ma.
pose proof(reached_trans _ _ _ _ _ _ Out Site)as System.
pose proof(reached_trans _ _ _ _ _ _ Body TailAt)as ChildSite.
assert(Prep:reached QG.entry_call start preparation after)by(exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Out After)(Yrl after))).
assert(TimeA:lower<=clock after)by(pose proof(YaP _ _ _ _ TailAt)as Bt;rewrite Process,Tail in Bt;cbn[snd]in Bt;pose proof(evaluate_clock _ _ _ _ Tail);lia).
destruct(YeYW input ctxt s0 k lower after D Un Pn Prep TimeA)as(c&rec&_&_&_& ((A&_) &Stack) &Zero).
pose proof(proj1(proj2 Layout))as Actual;unfold YF in A,Actual;rewrite Actual in A;injection A as<-.
assert(Active:Yc8 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)by(exact(YB8 after bs tx msg fence first _ _ Cover Wa)).
destruct(YhVA input ctxt s0 k sys after tailfin post lower child msg te bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first D System ChildSite U P ltac:(rewrite Run;exact Cut)Layout Link Env Recipient Active Order Front Handle Tail Stack Post)as(V&KeepLen&Placed&W).
unfold YF in Ev,V;rewrite Ev in V;injection V as<-;split;[now rewrite KeepLen|split;[exact Placed|]].
destruct(YdfN input ctxt s0 k lower after D Un Pn Prep TimeA)as(c&r&_&Low&_& (Ac&Cur&_) &base&cap&top&B&L&_&_&Side).
unfold YF in Ac;rewrite Actual in Ac;injection Ac as<-.
assert(Success:evaluate(preparation,after)=(None,post)).
{ apply(YeFf sys after post(YJ _ _(proj1 M)_ _ System));[eapply reached_child;[eapply reached_child;[exact ChildSite|apply seq_right_run;rewrite evaluate_eqn;reflexivity]|apply seq_left_run]|exact Post]. }
intros r' Cr;rewrite(YMO after post(proj1 Ma)Success),Cur in Cr by auto;injection Cr as<-.
split.
- assert(H:forall i,List.In i[8;16;88;136;232] ->Yl post frame i=Yl after frame i).
{ intros i I;apply(W r Cur Low);left;exists i;auto. }
exists base,cap;rewrite !H by(cbn;auto 7);auto.
- apply(YhV0 after post frame r(YhV1 input ctxt s0 k lower after frame r D Un Pn Prep TimeA Actual Cur) (YBf after post Ma(YI _ _ _ _ Success Ma)) (YhV2 after post Ma Success) (W r Cur Low)).
Qed.
End Qc5x.
Module Qc5y.
Import QazG Qem QdZ Qc5s Q8M Q29 QZ Qaa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import finite_map.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcb Qd7 QaG Qai Qcd QaM QY Qab QaH QaD QN QT Qaf QJ QQ QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QawL QawM QbK Qah Qac Qg1 QbJ Qb5 Q1U Qc5u Qcc Qc5x QazF Qsa QbE QfN Qka Qrs Qcx QhD QjT Qao.
Theorem YhVC input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell post launch0 launch launched child head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yas out ->reached Yas out(Yh guestFn_process_unchecked_system_transaction)sys ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),fin) ->YbT sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared post ->lower<=clock post ->caller_path(YkZ "frame_start")Yce launch0 prepared post ->Yj launch=Yj launch0 ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yce launch ->lower<=clock launch ->YF launch child ->Ykt launch child ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) ->reached Yce launch driver head ->(forall ev,YF head ev ->Yl head ev 112=Yl post child 112) /\Ycr head/\(forall ev,YF head ev ->Yae head ev) /\Y4K head/\((forall ev,YF head ev ->YdK head ev) /\YI1 head).
Proof.
intros D start U P Out OutSys System Cut Run Prior CellFit Scope PostTime Path Frame0 LaunchIn LTime Active Quiet Actual Head.
assert(Un:YB QG.entry_call start(lower+1))by(intros p x f args q ls sh Pair R Here E TimeAt Aren;exact(U p x f args q ls sh Pair R Here E ltac:(lia)Aren)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp R TimeAt;exact(P tag x sp fp R ltac:(lia))).
pose proof(reached_trans _ _ _ _ _ _ System Scope)as At.
pose proof(reached_trans _ _ _ _ _ _ System LaunchIn)as Launch.
destruct(YeFZ input ctxt s0 k lower post launch0 D Un Pn At PostTime Path)as(Names&_).
assert(G0:globals launch=globals launch0)by(change(globals(Yj launch)=globals(Yj launch0));now rewrite Frame0).
assert(Ev:YF post child)by(unfold YF in*;rewrite<-Names,<-G0;exact Active).
destruct(YYr input ctxt s0 k lower launch child D Un Pn Launch LTime Active)as(rec&Fr&Cur&Low&Gap).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(Empty:empty_word post)by(exact(YeV input ctxt s0 k _ _ post(strlit "evm_empty")D At ltac:(cbn;auto))).
pose proof(YhV5 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post child D Out OutSys U P Cut Run Prior CellFit Scope Ev)as Stack.
pose proof(YhVB input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv post child D Out OutSys U P Cut Run Prior CellFit Scope Ev)as(Zero&Buf&Side).
assert(Ss:Yjo post child rec).
{ refine(conj(conj Ev(conj _(conj Empty Stack)))Buf);rewrite<-Names,<-G0;exact Cur. }
pose proof(YeYY post launch0 child rec(proj1 Ms)Fr Gap Ss Path)as Sl0.
assert(Sl:Yjo launch child rec)by(change(Yjo(Yj launch)child rec);rewrite Frame0;exact Sl0).
destruct(YeFa input ctxt s0 k lower launch launched child D Un Pn Launch LTime Active Actual)as(en&mid&v&h&last&ret&En&EnFrame&Body&H&HFrame&_).
assert(h=head).
{ exact(YXI sys h head(YJ _ _(proj1 M)_ _ System)(reached_trans _ _ _ _ _ _ LaunchIn H)(reached_trans _ _ _ _ _ _ LaunchIn Head)). }
subst h.
assert(Me:mapped en)by(exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Launch En))).
assert(Se:Yjo en child rec)by(change(Yjo(Yj en)child rec);now rewrite EnFrame).
assert(Qe:Ykt en child)by(change(Ykt(Yj en)child);now rewrite EnFrame).
pose proof(YeYZ en mid child rec v Me Fr Gap Se Qe Body)as Sm.
assert(Sh:Yjo head child rec)by(change(Yjo(Yj head)child rec);now rewrite HFrame).
split.
{ intros ev E;pose proof(proj1(proj1 Sh))as A;unfold YF in E,A;rewrite A in E;injection E as<-.
pose proof(proj1 Ss)as(_&Rp&_).
destruct(YfM _ _ _ _ _ Path)as(z&Snap&Same).
destruct(YWh post z rec(proj1 Ms)Rp Snap)as(_&Keep).
pose proof(proj1 Se)as(Ee&Ce&Em&_).
pose proof(proj2(Yd8m en mid child rec v Me Em Ee Ce Fr Gap Qe Body))as Protect.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(O:forall i,i<=232 ->w2n(child+n2w i)%w=w2n child+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Away:forall i,i<=32 ->(child+n2w 112)%w<>(rec+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite O in Eq by lia.
rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Outside:Ye9 child rec(child+n2w 112)%w).
{ split;[|apply Away;lia]. intros i I Eq;apply(f_equal w2n)in Eq.
rewrite !O in Eq by(cbn in I;intuition lia);cbn in I;intuition lia. }
unfold Yl;rewrite(f_equal(@memory 64 _)HFrame:memory head=memory mid),Protect by exact Outside.
rewrite(f_equal(@memory 64 _)EnFrame:memory en=memory launch),(f_equal(@memory 64 _)Frame0:memory launch=memory launch0).
rewrite<-(f_equal fst Same:memory z=memory launch0);apply Keep,Away;lia. }
split.
- exists child,rec;exact(conj Fr(conj Low(conj Gap(proj1 Sh)))).
- split.
+intros ev E;pose proof(proj1(proj1 Sh))as A;unfold YF in E,A;rewrite A in E;injection E as<-;exact(proj2 Sh).
+refine(conj _(conj _ _));swap 1 2.
{ intros ev E;pose proof(proj1(proj1 Sh))as A;unfold YF in E,A;rewrite A in E;injection E as<-.
exists(n2w 0);split;[|reflexivity].
pose proof(proj1 Se)as(Ee&Ce&Em&_).
assert(Snap:Yl launch0 child 32=Yl post child 32)by(exact(YeYa post launch0 child rec(proj1 Ms)Fr Gap(proj1(proj2(proj1 Ss)))Path)).
change(Yl(Yj head)child 32=panSem.Word(n2w 0));rewrite HFrame.
change(Yl mid child 32=panSem.Word(n2w 0)).
rewrite(YeYb en mid child rec v Me Em Ee Ce Fr Gap Qe Body).
change(Yl(Yj en)child 32=panSem.Word(n2w 0));rewrite EnFrame,Frame0.
exact(eq_trans Snap Zero). }
all:intros ev r E R;pose proof(proj1 Sh)as(A&C&_&StackH);unfold YF in E,A;rewrite A in E;injection E as<-;rewrite C in R;injection R as<-.
2:{ pose proof(proj1 Ss)as(_&Rp&_).
destruct(Side rec Rp)as(_&Packet).
destruct(YfM _ _ _ _ _ Path)as(z&Snap&Same).
destruct(YWh post z rec(proj1 Ms)Rp Snap)as(G&Keep).
pose proof(proj1 Se)as(Ee&Ce&Em&_).
destruct(Yd8m en mid child rec v Me Em Ee Ce Fr Gap Qe Body)as(Keys&Protect).
assert(Mh:mapped head)by exact(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Launch Head)).
assert(PH:YhUz head child rec).
{ apply(YhV0 post head child rec Packet(YBf post head Ms Mh)).
- intros low(hp&Hp&Bounds);exists hp;split;[|exact Bounds].
rewrite(f_equal(@globals _ _)HFrame:globals head=globals mid),Keys by(unfold Yd8j;cbn;auto).
rewrite(f_equal(@globals _ _)EnFrame:globals en=globals launch),G0,<-(f_equal snd Same:globals z=globals launch0),G;exact Hp.
- intros a Where;destruct(YhV3 child rec a Fr Gap Where)as(Outside&Avoid&_).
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
destruct(YdyI start head(proj1 M)(reached_trans _ _ _ _ _ _ Launch Head))as(r0&R0&fp&top&Fp&Top&Order).
rewrite C in R0;injection R0 as<-.
pose proof(proj1 Ss)as(_&Rp&_).
destruct(Side rec Rp)as((base&cap&B&L&Apart) &_).
destruct(YfM _ _ _ _ _ Path)as(z&Snap&Same).
destruct(YWh post z rec(proj1 Ms)Rp Snap)as(_&Keep).
pose proof(proj1 Se)as(Ee&Ce&Em&_).
pose proof(proj2(Yd8m en mid child rec v Me Em Ee Ce Fr Gap Qe Body))as Protect.
assert(W:forall i,List.In i[8;16;232] ->Yl head child i=Yl post child i).
{ intros i I;destruct(Yetk child rec(child+n2w i)%w Fr Gap(ex_intro _ i(conj I eq_refl)))as(Outside&High).
unfold Yl;rewrite(f_equal(@memory 64 _)HFrame:memory head=memory mid),Protect by exact Outside.
rewrite(f_equal(@memory 64 _)EnFrame:memory en=memory launch),(f_equal(@memory 64 _)Frame0:memory launch=memory launch0).
rewrite<-(f_equal fst Same:memory z=memory launch0).
apply Keep;intro Eq;rewrite Eq in High;rewrite Yo in High by(pose proof(w2n_lt child);lia);lia. }
exists base,cap,top;rewrite !W by(cbn;auto);exact(conj B(conj L(conj Top(conj(proj2 Order)Apart)))).
Qed.
End Qc5y.
Module Qc5z.
Import Qbs QaH Qay Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qgy QaX QG.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf Qan QbY Qab Qay Qau Qfw Qa8.
Import alignment.
Import QbG QbL QsJ Qfv QfG Qa3 Qakz QhS QXB Qbo5.
Theorem YhVD input ctxt s0 k sys fin lower bs pl rows n bo arr ret en:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->sourceBase<=w2n bs ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YGU sys bs pl rows n bo arr ->w2n YG<=w2n bs ->w2n bs+80<=w2n(YD bs) ->reached(Yh guestFn_process_unchecked_system_transaction)sys preparation en ->exists mid,evaluate(preparation,en)=(None,mid).
Proof.
intros D start Sys U P Time Run Base Bs Init Floor Lo At.
destruct(YdfT input ctxt s0 k sys fin lower bs pl rows n bo arr ret D Sys U P Time Run Base Bs Init Floor Lo)as(after&last&frame&msg&rec&gas&Visit&Exec&_&_&_&_&_&_&_&finish&fee&value& (post&Path&_) &_).
assert(C:code sys=Yi)by(exact(YJ QG.entry_call start(evaluate_decls_functions _ guestAst s0 D)_ _ Sys)).
assert(after=en)by(exact(YPc sys after en C Visit At));subst after.
exact(YgzM en post(YJ _ _ C _ _ At)Path).
Qed.
End Qc5z.
Module Qc60.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb8 QT QcJ QfU Qcg QaH Qai QbG QJ Qab Qfv QY QN QG Qk7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import Qgt Qgd Qc5z Qbo5.
Theorem YhVE input ctxt s0 k b first lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached YaO b(Yh guestFn_process_unchecked_system_transaction)first ->Yj first=Yj b ->lower<=clock first ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->forall fin ret after,evaluate(Yh guestFn_process_unchecked_system_transaction,first)=(Some(panSem.Return ret),fin) ->lower<=clock fin ->reached(Yh guestFn_process_unchecked_system_transaction)first YaA after ->exists mid,evaluate(preparation,after)=(None,mid).
Proof.
intros D start At First Frame Cut U P.
pose proof(reached_trans _ _ _ _ _ _ At First)as Root.
destruct(Ycxi input ctxt s0 k first lower D Root Cut U P)as(b0&f0&hdr&bo&arr&pl&rows&n&bs&At0&_&Frame0&_&J0&Input&KeyEnd&Head&I0&B0).
assert(b0=b)by exact(Yfo start b0 b(evaluate_decls_functions _ guestAst s0 D)At0 At);subst b0.
assert(F:Yj first=Yj f0)by congruence.
assert(Journal:YFx first bo arr(n2w 0)).
{ change(YFx(Yj first)bo arr(n2w 0));rewrite F;exact J0. }
assert(Initial:YsG first bs).
{ change(YsG(Yj first)bs);rewrite F;exact I0. }
assert(Builder:YUj first(w2n arr+128)).
{ change(YUj(Yj first)(w2n arr+128));rewrite F;exact B0. }
pose proof(Ym4 input ctxt s0 k first _ first D(reached_trans _ _ _ _ _ _ At First)(reached_root _ _))as Key.
pose proof(Ycxr b first hdr bs pl rows n bo arr Frame Input Initial KeyEnd Head Key Journal Builder)as Group.
pose proof(proj1(proj2 Initial))as KeyLo.
intros fin ret after Run Time Visit.
pose proof Input as(_&Bs&Lo&Fit&Rlo&Rhi&_).
assert(B:FLOOKUP(globals first)(strlit "bs")=Some(ValWord bs))by(change(FLOOKUP(globals(Yj first))(strlit "bs")=Some(ValWord bs));rewrite Frame;exact Bs).
destruct Journal as(hp&key&journal&owner&tab&_&_&_&_&_&_&_&_&_&Owner&Slot&Floor&_).
rewrite B in Owner;injection Owner as<-.
exact(YhVD input ctxt s0 k first fin lower bs pl rows n bo arr ret after D Root U P Time Run ltac:(lia)B Group Floor KeyLo(reached_trans _ _ _ _ _ _ Visit(Yrl after))).
Qed.
End Qc60.
Module Qc61.
Import QnO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QavT Qavh Qcq Qas QfG Qfv QhA Qlh QET Qacn QZ QbV QaH Qcb Qai Qab QU QN QT QJ QG Qavp QaG QaC Qdl QbU QaL Qmm Qow Qt8.
Open Scope N_scope.
Import Qbqa.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:= (Yh guestFn_process_unchecked_system_transaction).
Import QawP QawQ Qb4y Qb55 Qb56 Qb57 Qb5C Qb5u Qbq4 QbqB QbqE QbqJ Qb5t.
  Import Qat.
  Import Qbqk Qbqh Q9E Q6W.
Theorem YhVF input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8K sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists after tailfin child msg before last packet tx log buf directory floor fence first target stop address,YNC after tx log address/\fresh_keep_h sys after tx/\ Ya after(strlit "msg")msg/\YbG after msg/\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ reached body sys YeJ before/\Ya before(strlit "out")packet/\ evaluate(YeJ,before)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ Ya sys(strlit "target")target/\sourceBase<=w2n target/\w2n target+24<=w2n bs/\ Yl after msg 24=Word target/\memory after target=memory sys target/\ system_builder_geometry sys bs tx arr buf floor/\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(YVe bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)tailfin ->YVe bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)before) /\ (forall a,YC tx 72 a ->memory before a=memory tailfin a) /\ (YC1 false after after tailfin(ValWord child) /\ Ya3 after bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YoW after bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ (exists launch,reached YaA after prepared launch/\YGN launch tx log address/\fresh_keep_h sys launch tx/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaW launch bs tx msg fence first owns/\ YoW launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) \/exists raised dispatch ended val finish post end_ YJQ, (raised=true ->evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),tailfin)) /\ reached YaA after YaM dispatch/\ YoW dispatch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ Yao dispatch msg 152 first/\ reached YaM dispatch Yxo post/\ evaluate(Yxo,post)=(YdN raised val,end_) /\ Yj ended=Yj end_/\Yj finish=Yj ended/\ YC1 raised after finish tailfin(ValWord child) /\ Ya post(strlit "msg")msg/\FLOOKUP(locals post)(strlit "rcode")=Some YJQ/\ Ya3 post bs pl rows n bo arr tx log(BuilderKeyBuffer buf) /\ YoW post bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\Yao post msg 152 first/\ Ydu post child msg/\ YaW post bs tx msg fence first owns/\ Yh3N post end_ raised val child msg fence first bs pl rows n bo arr tx log buf cell directory floor owns/\ (raised=false ->YaW finish bs tx msg fence first owns/\ YoW finish bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ exists launch,reached YaA after prepared launch/\YGN launch tx log address/\fresh_keep_h sys launch tx/\ evaluate(prepared,launch)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF launch child/\ YaW launch bs tx msg fence first owns/\ YoW launch bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after launch child msg/\ (Yl launch msg 168=Word(n2w 1) \/memory launch target=memory after target)) /\ (raised=true ->YaW tailfin bs tx msg fence first owns/\ YoW tailfin bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ YbG tailfin msg/\fresh_keep_h sys tailfin tx)).
Proof.
intros D start Out Site U U2 Cut Run S CellFit.
set(P:=fun(tx log buf directory msg fence first:word 64)(floor:N)(packet stop:word 64)(mid returned:state 64 HostMemory.HostMemory)=>let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(YaW mid bs tx msg fence first owns ->YoW mid bs pl rows n bo arr tx log buf cell directory floor(w2n fence) ->YaW returned bs tx msg fence first owns/\ YoW returned bs pl rows n bo arr tx log buf cell directory floor(w2n fence)) /\ (forall a,YC tx 72 a ->memory returned a=memory mid a) /\w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop).
destruct(Yh40 input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv P D Out Site U U2 Cut Run S CellFit(Yh3u input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U U2 Cut Run S CellFit))as(after&tailfin&child&msg&before&last&packet&tx&log&buf&dir&floor&fence&first&target&stop&address&AF&TA&MsgA&WarmA&Journal&A&T&B&OutWord&R&Ef&Cl&Target&Lo&Hi&Op&Saved&Geo& (mid&returned&Mid&Frame&Result&Keep&Fit&Span96) &Cases).
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,dir,floor,fence,first,target,stop,address.
split;[exact AF|];split;[exact TA|];split;[exact MsgA|];split;[exact WarmA|].
refine(conj Journal(conj A(conj T(conj B(conj OutWord(conj R(conj Ef(conj Cl(conj Target(conj Lo(conj Hi(conj Op(conj Saved(conj Geo(conj Fit(conj Span96(conj _(conj _ Cases)))))))))))))))))).
2:{ intros a0 A0;change(memory(Yj before)a0=memory(Yj tailfin)a0);rewrite Frame,<-Mid;exact(Keep a0 A0). }
intro Layout.
destruct(YeuI bs pl rows n bo arr tx log buf cell dir msg fence first floor _(w2n fence)tailfin mid Mid Layout)as(Tables&Catalog).
exact(YeuI bs pl rows n bo arr tx log buf cell dir msg fence first floor _(w2n fence)returned before Frame(Result Tables Catalog)).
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
Import Qb8 QZ QT QU QaH Qai Qaf QJ Qab Qfv QY QN Qau QG QXB.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import Q8S QbWs QXB Qbo5.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhVG input ctxt s0 k b sys fin lower rv after msg post:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->reached YaO b body sys ->Yj sys=Yj b ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->reached body sys YaA after ->Ya after(strlit "msg")msg ->reached YaA after prepared post ->Yl post msg 152=Yl after msg 152/\Yl post msg 160=Yl after msg 160.
Proof.
intros D start At Entry Frame U P Ord SysRun After Msg Path.
pose proof(evaluate_clock _ _ _ _ SysRun)as Clock.
destruct(YgMK input ctxt s0 k b sys lower D At Entry Frame ltac:(lia)U P)as(bo&arr&pl&rows&n&bs&Input&Journal&Rows).
destruct(Rows fin rv SysRun Ord)as(en&last&child&m&te&before&returned&out&tx&log&builder&operand&InitialGas&Credit&Target&CodeAtOpen&Test&Site&Run& (Ch&Name) &Layout&Packet&Link&Empty& (Order&Floor) &Block& (fence&first&G&Ix&hp&other&Hp&Linked&Links& (a&z&Both&LA&LB) &Sa&Sb) & (Inputs&Handle) &Inc).
pose proof(reached_trans _ _ _ _ _ _ At Entry)as Sys.
pose proof(YJ _ start(evaluate_decls_functions _ guestAst s0 D)_ _ Sys)as C.
assert(en=after)by(eapply YPc;[exact C|eapply reached_trans;[exact Site|apply Yrl]|eapply reached_trans;[exact After|apply Yrl]]).
subst en;unfold Ya in Name,Msg;rewrite Msg in Name;injection Name as<-.
destruct(YgzM after post(YJ _ _ C _ _ After)Path)as(mid&Prep).
assert(Mid:reached YaA after prepared mid).
{ change(reached(Seq Skip(Seq preparation prepared))after prepared mid). eapply reached_child;[|exact(seq_right_run _ _ _ _ Prep)].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity]. }
assert(mid=post)by(exact(YdZd sys mid post C(reached_trans _ _ _ _ _ _ After Mid)(reached_trans _ _ _ _ _ _ After Path)));subst mid.
destruct Both as(A&B&Bytes&_&Ta&Tz&_).
destruct Links as(La&Lz);rewrite La in A;rewrite Lz in B.
destruct Linked as(x&y&RowsM&_).
inversion RowsM as[|? ? ? ? Ra Rest];subst;inversion Rest as[|? ? ? ? Rz End];subst.
destruct Ra as((_&Wa) &_),Rz as((_&Wz) &_).
change(Yl after msg 152=Word(Yq x))in Wa.
change(Yl after msg 160=Word(Yq y))in Wz.
assert(Wa':Yl after msg 152=Word(Yq a)).
{ rewrite A;change(Yl after msg 152=Word(theWord(Yl after msg 152)));rewrite Wa;reflexivity. }
assert(Wz':Yl after msg 160=Word(Yq z)).
{ rewrite B;change(Yl after msg 160=Word(theWord(Yl after msg 160)));rewrite Wz;reflexivity. }
assert(Time:lower<=clock(snd(evaluate(body,sys))))by(rewrite SysRun;exact Ord).
destruct(Yecg 152(or_introl eq_refl)input ctxt s0 k sys after post lower child msg te bs pl rows n bo arr tx log builder fence first hp a D Sys After U P Time Layout Link Empty Inputs G Order Floor Handle Ta Wa' Hp ltac:(intros;lia)Prep)as(_&_&_&_&_&_&_&KeepA&_).
destruct(Yecg 160(or_intror eq_refl)input ctxt s0 k sys after post lower child msg te bs pl rows n bo arr tx log builder fence first hp z D Sys After U P Time Layout Link Empty Inputs G Order Floor Handle Tz Wz' Hp ltac:(discriminate)Prep)as(_&_&_&_&_&_&_&KeepZ&_).
exact(conj(eq_trans KeepA(eq_sym Wa'))(eq_trans KeepZ(eq_sym Wz'))).
Qed.
End Qc62.
Module Qc63.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import QZ Qdj QTx Qdl Qa8 Qgm QbC Qkh Qa0 Qau QaT QeK Qad.
Import ListNotations.
Open Scope N_scope.
Definition YhVH {F}(head:state 64 F)tx:Prop:=Ygy head tx(Build_record_table 24 52 56 32) /\ Ygy head tx(Build_record_table 56 20 24 8).
Lemma YhVI {F}(mid head:state 64 F)bs tx msg fence first owns lo hi:records_in_order mid tx lo hi tx_rows ->YaW head bs tx msg fence first owns -> (forall j,List.In j[24;56] ->Yl head tx j=Yl mid tx j) -> (forall j tab,List.In j[24;56] ->Yl mid tx j=panSem.Word tab ->w2n tab+88<=scratchStart ->Yl head tab 56=Yl mid tab 56) ->YhVH head tx.
Proof.
intros Init(hp&old&fresh&warm&Ptr&_&Limit&_&_&_&_&_&_&_&_&Tx&_&Group&_)Slot Header.
change(w2n Yy)with scratchStart in Limit.
assert(Find:forall r,List.In r tx_rows ->List.In(record_offset r)[24;56] ->Ygy head tx r).
{ intros r Mem Off.
destruct(YeY0 mid tx _ _ _ Init r Mem)as(tab&Before&Empty).
destruct(Ybq head tx _ fresh r Tx Mem)as(xs&q&ys&Eq& ((_&Field) &_)).
assert(Member:List.In q((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Eq;apply in_elt).
destruct(proj1(proj1 Group q Member))as(Base&Width&Stride&Contents).
assert(Seg:YV q(Yq q)88)by(left;split;reflexivity).
destruct(YhM head hp _ _ _ _ Contents Base Stride _ _ Seg)as(_&_&End).
exists hp,q;split;[exact Ptr|split;[exact Field|split]].
- exact(conj Base(conj Width(conj Stride(YKU _ _ _ _ _ _ Contents)))).
- left;rewrite Slot,Before in Field by exact Off;injection Field as EqTab;subst tab.
unfold Yep;rewrite(Header _ _ Off Before ltac:(lia));exact Empty. }
split;apply Find;cbn[tx_rows List.In record_offset];tauto.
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
Import SourceSemantics.
Import QN QT QJ Qaf Qag Qav Q1U Qayv Qi7 Qc4 Qfv QaH Qbg.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
  Fixpoint mentions(f:funname)(p:prog 64):bool:=match p with|Seq a b|If _ a b=>mentions f a||mentions f b|While _ b|Dec _ _ _ b=>mentions f b|DecCall _ _ g _ b=>bool_decide(g=f) ||mentions f b|Call k g _=>bool_decide(g=f) ||match k with Some(_,Some(_,(_,b)))=>mentions f b|_=>false end|_=>false end.
Definition YhVJ:=outside_names(map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";
"process_checked_system_transaction";"process_general_purpose_requests";"process_transaction";
"process_unchecked_system_transaction";"process_withdrawals";"run_attempt";"state_fresh_tx";"state_init";
"validate_transaction";"verify_stateless_new_payload"]).
Definition YhVK:=outside_names(map strlit["attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";"execute_block";"main";
"process_checked_system_transaction";"process_create_message";"process_general_purpose_requests";"process_message";
"process_message_call";"process_transaction";"process_unchecked_system_transaction";"run_attempt";"run_frames";
"verify_stateless_new_payload"]).
Example ts_checks:forallb(Qag.entry_ok(strlit "ts")YhVJ)(functions guestAst)=true/\ keeps_key(strlit "ts")YhVJ YeWI=true/\keeps_key(strlit "ts")YhVJ YaA=true/\ excludes_site driver_mark outside_driver Qc4.fresh_tx_call=true/\ forallb(YaF(mentions(strlit "run_frames"))YhVK)(functions guestAst)=true/\ excludes_site(mentions(strlit "run_frames"))YhVK Qc4.fresh_tx_call=true/\ mentions(strlit "run_frames")YaA=true/\mentions(strlit "run_frames")body=false/\ driver_mark driver=true/\driver_mark body=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YhVL {F}(first mid u:state 64 F)q:code first=Yi ->evaluate(Qc4.fresh_tx_call,first)=(None,mid) ->reached body first q u -> (driver_mark q=true/\driver_mark body=false \/mentions(strlit "run_frames")q=true/\mentions(strlit "run_frames")body=false) ->reached YeWI mid q u/\FLOOKUP(globals u)(strlit "ts")=FLOOKUP(globals mid)(strlit "ts").
Proof.
intros C Fresh R Mark.
destruct ts_checks as(Closed&Rest&_&FreshD&ClosedF&FreshF&_).
assert(Cm:code mid=Yi).
{ refine(YJ _ _ C _ _(_:reached(Seq Qc4.fresh_tx_call YeWI)first YeWI mid)).
eapply reached_child;[apply reached_root|apply seq_right_run;exact Fresh]. }
rewrite YGw in R.
destruct(rs_seq _ _ _ _ _ R)as[(Eq&_)|[Inside|(m&Em&Rr)]].
- exfalso;rewrite Eq,<-YGw in Mark;destruct Mark as[(A&B)|(A&B)];congruence.
- exfalso;destruct Mark as[(A&_)|(A&_)].
+pose proof(YaU driver_mark outside_driver(proj1 driver_unique_tables)_ first q u C FreshD Inside);congruence.
+pose proof(YaU(mentions(strlit "run_frames"))YhVK ClosedF _ first q u C FreshF Inside);congruence.
- rewrite Fresh in Em;injection Em as<-.
split;[exact Rr|exact(proj2(Yai(strlit "ts")YhVJ Closed YeWI mid q u Cm Rest Rr))].
Qed.
Corollary YhVM {F}(first mid head:state 64 F):code first=Yi ->evaluate(Qc4.fresh_tx_call,first)=(None,mid) ->reached body first driver head ->FLOOKUP(globals head)(strlit "ts")=FLOOKUP(globals mid)(strlit "ts").
Proof.
intros C Fresh R;destruct ts_checks as(_&_&_&_&_&_&_&_&Dm&Db).
exact(proj2(YhVL first mid head driver C Fresh R(or_introl(conj Dm Db)))).
Qed.
End Qc64.
Module Qc65.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import QZ Qc63.
Import ListNotations.
Open Scope N_scope.
Import string.
Import mlstring.
Import Parameters.
Import Qad Qdl QdJ Qaa Qw1 Qat.
Import Ast.
Import Qayv QaD Q0r Qc4 Qc64 Qbqa QQ Qaf QG QJ QN QT QaH QnO.
Local Opaque Yi guestAst evaluate.
Theorem YhVN {F}(start sys fin after prepared_state head:state 64 F)rv bs tx msg fence first owns:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return rv),fin) ->reached(Yh guestFn_process_unchecked_system_transaction)sys driver head ->YaW head bs tx msg fence first owns ->fresh_keep_h sys prepared_state tx -> (forall a,w2n a+8<=scratchStart ->memory head a=memory prepared_state a) ->YbG after msg ->Yl prepared_state msg 152=Yl after msg 152/\Yl prepared_state msg 160=Yl after msg 160 -> (YbG head msg/\Yb8 head tx) /\YhVH head tx.
Proof.
intros M Base Sys Run Driver Tables K Low Warm(A&B).
pose proof(YJ _ _(proj1 M)_ _ Sys)as C.
rewrite YGw in Run,Sys.
destruct(YaE Qc4.fresh_tx_call YeWI sys fin rv eq_refl Run)as(mid&Fresh&_).
assert(Visit:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|apply seq_left_run]. }
destruct(YeWH start sys mid M Base Visit Fresh)as(tx0&Ts&Fields).
pose proof Tables as(hp&_&_&_&_&_&High&_&Tx&Fence&Msg&Bound&_&T&_).
rewrite(YhVM sys mid head C Fresh Driver),Ts in T;injection T as<-.
change(w2n Yy)with scratchStart in High.
assert(Fit:scratchStart<dimword 64)by(vm_compute;reflexivity).
split.
2:{ destruct(YcQ6 start sys mid M Base Visit Fresh)as(base&stop&Slot&_&_&_&Init).
rewrite Ts in Slot;injection Slot as<-.
refine(YhVI mid head bs tx0 msg fence first owns _ _ Init Tables _ _).
- intros j I;assert(J:j<=56)by(cbn[List.In]in I;lia).
unfold Yl;rewrite Low by(rewrite Yo by lia;lia).
apply(K mid Fresh);left;unfold YC;rewrite Yo by lia;lia.
- intros j tab I Cell End.
unfold Yl;rewrite Low by(rewrite Yo by lia;lia).
apply(K mid Fresh);right;exists j,tab;split;[cbn[List.In]in I|-*;tauto|split;[exact Cell|]].
unfold YC;rewrite Yo by lia;lia. }
split.
- apply(Yr2 prepared_state head msg ltac:(lia));[intros a[_ End];apply Low;lia|].
change(w2n msg+176<=w2n(theWord(Yl prepared_state msg 152)) /\w2n(theWord(Yl prepared_state msg 152))+88<=w2n(theWord(Yl prepared_state msg 160))).
rewrite A,B;exact Warm.
- apply(Yih mid head tx0 Fields);intros spec I;pose proof(YDe spec I).
unfold Yl;rewrite Low by(rewrite Yo by lia;lia).
apply(K mid Fresh);left;unfold YC;rewrite Yo by lia;lia.
Qed.
End Qc65.
Module Qc66.
Import Qbd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Parameters.
Import QcB QaF FrameIterationWork Qao QQ Qbs QaC Qab.
Import QJ.
Open Scope N_scope.
Import RegisteredStackPhrase QaF.
Import Ast.
Import QN QT.
Local Opaque evaluate Yi dispatcher guestAst.
Import QaE Qas Qzt Qex QU.
Import ProtectedGlobal.
Import Qb5W Qb5T Qgj QdE Qbq Qa4 QaR QaH FrameIterationWork.
Import panLang.
Import QT QN QQ QfG QaH QJ Qa4 QaR Qab QU QaC.
Import QaF Qao FrameIterationWork Qbd.
Import Qa3.
Import finite_map alist.
Import extra.
Import QN QT QJ QU.
Import asm.
Import QPa QPO Qoz Qtb Q8v QbL Qcu.
Import FrameIterationWork Qex Qa4.
Import Qab QaF Qgj Qkt QdE Qnp Qb5i Qb5j QlE Qb5h QzJ Qb4g Qko QkC.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QN QU Qbd QaP Qao.
Import Qex QaH QaF FrameIterationWork QJ Qab QaC.
Import Qbs QQ ProtectedGlobal.
Import Quw PlacedSites.
Import Qa6 RunInvCont.
Import SiteEm Qi7.
Import QpC QiP.
Import Qr0 HandlerFam3 CoreSites2 Qow CoreSites3.
Import Qbb SiteTracker.
Import QuY Qj4 QeL QrD QwC Qo7 Qc7 QKY Qhx Qeg Qgv Qoz QhS QIy QK9 QKL QbL QsC QDU Qw5 QDy QHa.
Import QCC Qj0 LowCells QJK.
Import QKy QLG Qfw Qas QKF QEU QdB QDH QaT Qau QLw QaM QaX Qhf QbY QaE Qa8 QLx QqP QKW.
Import panProps.
Import words alignment.
Import QLv QMe QMV QNw QNx QM6 QNK QNV QjN Qhz QLU Qgb QvB QBW Qtb QzD Qa4 QBy QBX QCD QBG QNF Qkm QNT Qkt Qa3 QOa QNo QNU QOi.
Import Parameters SourceSemantics.
Import option.
Import QwZ Qe7 Qh5 QmM Qhl Qj7 Qh7.
Import Qo3 LinRel LinDom.
Import QEw QAT.
Import ZArith.
Import QIB QEW QJy QKG.
Import QDL RmdEffect ShaEffect.
Import QOL QIJ QOu QCJ QHP.
Import Qko SiteTracker Qj0.
Import Qeg.
Import Classical.
Import QJ QU QbL Qkm QeL Qo3.
Import Qv8 Qo7 QDD Qao Qow QL7 QN QaE Qbb QCO.
Import Qw6 Qmx FirstDirectRows QnJ Qas Qg7.
Import SiteTracker.
Import Qab Qau QQ.
Import Qit QSM QaP QaT QjN QCF QRz QdE Qbs Qzt Qb4f QzJ Qb4g Qb5l.
Import FlooredDriverReturn Qb5n Q9E QaC.
  Theorem YhVO {F}(head last tailfin:state 64 F)rv bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo lower:let P:=fun x:state 64 F=>Ykf x bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo in mapped head ->Yc8 head bs pl rows n bo arr tx log builder msg fence first ->sourceBase<=w2n bs ->w2n floor<=w2n first ->w2n bs+80<=w2n log ->YGN head tx log address -> (forall a b,reached driver head Yz a ->evaluate(Yz,a)=(None,b) -> ~Yetu a ->P a ->P b) -> (forall a ep fin,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->reached Ybo a Ygg ep ->P ep ->evaluate(Ygg,ep)=(None,fin) ->P fin) ->evaluate(driver,head)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yj tailfin=Yj last ->P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoT,ep)=(None,fin) /\Yj tailfin=Yj fin.
Proof.
intros P M Tables Low Fit Before Seed Other Child Run Time Exit.
destruct(Yeu3 head bs pl rows n bo arr tx floor log kbuf address builder msg fence first Tables Low Fit Seed)as(hp&os&fs&ws&J&Cap&Dir&Targets&Layout&Owners&Ext&Reg).
assert(Start:P head).
{ exists nil;split;[|apply YerN].
exists(n2w 0),nil;split;[exact J|split;[exact Cap|split;[exact Dir|split;[exact Targets|split;[exists hp,os,fs,ws;exact Layout|exact(conj Owners(conj Ext Reg))]]]]]. }
destruct Seed as(_&Addr&After&_).
assert(Log:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
unfold sourceBase in Low.
destruct(Yetz bs pl rows n bo arr tx floor log kbuf address builder msg fence first lo ltac:(lia)Addr ltac:(lia)Log Before After head last rv lower M Start Other Child Run Time)as[H|(ep&fin&Me&Pe&Eval&Fr)].
- left;exact(YW4 last tailfin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Exit H).
- right;exists ep,fin;exact(conj Me(conj Pe(conj Eval(eq_trans Exit Fr)))).
Qed.
End Qc66.
Module Qc67.
Import QaC QaH QaV Qai.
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
Import QbK Qg1 Qd7 Qbk Qcd QaH QbJ QaG.
Import Qb5n Q9E Qc66 QzJ Qb5i FrameIterationWork QaF Qgj QlE Qbm Qca.
  Import Qb5u Qbq7 Q7e Qas QaC.
Theorem YhVP input ctxt s0 k lower s t child bs pl rows n bo arr tx log buf cell directory floor(owns:word 64->N->Prop)msg fence first address lo tailfin:let P:=fun x:state 64 HostMemory.HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start Yce s ->lower<=clock s ->YF s child -> (forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->YVe bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)s ->evaluate(Yce,s)=(Some(panSem.Return(ValWord child)),t) ->Ykt s child ->YGN s tx log address ->sourceBase<=w2n bs ->w2n bs+80<=w2n log ->lower<=clock t ->Yj tailfin=Yj t ->exists head last out,reached Yce s driver head/\evaluate(driver,head)=(Some(panSem.Return out),last) /\ Yj tailfin=Yj last/\YGN head tx log address/\ YVe bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)head/\ (forall a,w2n a+8<=scratchStart ->memory head a=memory s a) /\ ((forall a b,reached driver head Yz a ->evaluate(Yz,a)=(None,b) -> ~Yetu a ->P a ->P b) -> (forall a ep fin,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->reached Ybo a Ygg ep ->P ep ->evaluate(Ygg,ep)=(None,fin) ->P fin) ->P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoT,ep)=(None,fin) /\Yj tailfin=Yj fin).
Proof.
intros P D start U Saved Site Time Ev Cover Catalog Run Quiet Seed Low Before Cut Back.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YYr input ctxt s0 k lower s child D U Saved Site Time Ev)as(rec&Fr&Cur&Floor&Gap).
destruct(YaE start_call YpM s t _ eq_refl Run)as(next&Call&Tail).
destruct(Ydi s next None _ _ Call)as(p&ls&sh&rv&mid&Ent&Body&End&_).
assert(Fn:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
pose proof Ent as(vs&Args&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lookup)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Ren:reached Yce s(Yh guestFn_frame_start)en)by(eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Ent]).
assert(Step:reached Yce s YpM next)by(eapply reached_child;[apply reached_root|apply seq_right_run;exact Call]).
pose proof(path_mapped _ _ _ _ Ms Step)as Mn.
destruct(YaE drive(panLang.Return(Var Local(strlit "child")))next t _ eq_refl Tail)as(back&Drive&Ret).
destruct(Ydi next back None _ _ Drive)as(q&ds&rt&out&last&Enter&Dr&Exit&_).
assert(Fd:FLOOKUP Yi(strlit "run_frames")=Some([],(driver,One)))by(vm_compute;reflexivity).
pose proof Enter as(ws&As&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mn)Fd L)as ->.
set(head:=set_locals ds(dec_clock next))in*.
assert(Rhead:reached Yce s driver head)by(eapply reached_child;[eapply reached_child;[exact Step|apply seq_left_run]|eapply called_run;exact Enter]).
assert(Last:Yj t=Yj back)by(rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(FLOOKUP(locals back)(strlit "child"))in Ret;[|discriminate Ret];destruct(_<=?_)in Ret;[injection Ret as _<-;reflexivity|discriminate Ret]).
assert(EmptyE:empty_word en)by(exact(YeV input ctxt s0 k QG.entry_call(Yh guestFn_frame_start)en(strlit "evm_empty")D(reached_trans _ _ _ _ _ _ Site Ren)ltac:(cbn;auto))).
assert(In:Yj en=Yj s)by reflexivity.
pose proof(@YeuI _ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)s en In Catalog)as Beg.
pose proof(Yh39 en mid child rec rv bs pl rows n bo arr tx log buf cell directory floor msg fence first owns Cover Ms EmptyE Ev Cur Fr Floor Gap Quiet(proj1 Beg)(proj2 Beg)Body)as Started.
assert(AtHead:Yj head=Yj mid)by exact End.
pose proof(@YeuI _ bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)mid head AtHead Started)as Joint.
pose proof(YB8 head bs tx msg fence first owns _ Cover(proj1 Joint))as Tables.
assert(Empty:empty_word s)by exact(YeV input ctxt s0 k _ _ s(strlit "evm_empty")D Site ltac:(cbn;auto)).
assert(Cells:Yd9 child)by(apply Ylw;rewrite<-(proj2 Ms);apply(Ycn s child _ Ms Fr);[lia|reflexivity|lia|reflexivity]).
pose proof(Yeu4 s next head child rec tx log address Ms Ev Cur Floor Gap Cells Empty Quiet Call eq_refl Seed)as HeadSeed.
pose proof(YaP _ _ _ _ Rhead)as Bound;rewrite Run,Dr in Bound;cbn[snd]in Bound.
pose proof(eq_trans Back(eq_trans Last Exit))as Final.
exists head,last,out;split;[exact Rhead|split;[exact Dr|split;[exact Final|split;[exact HeadSeed|]]]].
split;[exact Joint|]. split.
- exact(proj1(Q9W.Yech s next child rec Ms Ev Cur Floor Gap Cells Empty(or_introl Quiet)Call)).
- intros Other Child;exact(YhVO head last tailfin out bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo lower(path_mapped _ _ _ _ Ms Rhead)Tables Low(N.le_refl _)Before HeadSeed Other Child Dr ltac:(lia)Final).
Qed.
End Qc67.
Module Qc68.
Import Qem Q8M QjT Qc5y QbE Qc60 Qc61 Qc62 Qc65 QdJ Qah Qaw QnO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC QbU Qdl Qacn Qas Qd7 Qcd QawO Qg1 Qai Qcb QaV QbV Qfv QZ QaH QU Qow QaG QY Qab QN QT Qaf QJ QQ QG Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb4y Qb5u.
  Import Qat.
  Import Qbqa QawO QaH Qcd Q9E Q6W Qb5C Qba.
Import Qc2e Qc67 Q2A QjP QzJ FrameIterationWork QaF QlE Qgj Qb5i Qb8.
  Import QaM Qbq8 Qb5 Qc63.
Theorem YhVQ input ctxt s0 k out beacon sys fin lower bs pl rows n bo arr cell rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO beacon ->reached YaO beacon body sys ->Yj sys=Yj beacon ->reached QG.entry_call start Yas out ->reached Yas out body sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(body,sys)=(Some(panSem.Return rv),fin) ->Y8K sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->exists after tailfin child msg before last packet tx log buf directory floor fence first target stop address,YNC after tx log address/\fresh_keep_h sys after tx/\ Ya after(strlit "msg")msg/\YbG after msg/\ FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\ reached body sys YaA after/\evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) /\ reached body sys YeJ before/\Ya before(strlit "out")packet/\ evaluate(YeJ,before)=(Some(panSem.Return rv),last) /\ Yj fin=Yj last/\clock fin=clock last/\ Ya sys(strlit "target")target/\system_builder_geometry sys bs tx arr buf floor/\ w2n msg+176<=w2n packet/\w2n packet+96<=w2n stop/\ let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in(YVe bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)tailfin ->YVe bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)before) /\ (forall a,YC tx 72 a ->memory before a=memory tailfin a) /\ (exists launch launched head final ret,reached YaA after Yce launch/\ evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) /\ Ykt launch child/\YF launch child/\YaW launch bs tx msg fence first owns/\ reached Yce launch driver head/\evaluate(driver,head)=(Some(panSem.Return ret),final) /\ Yj tailfin=Yj final/\YGN head tx log address/\ YVe bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)head/\(Ycr head/\(forall ev,YF head ev ->Yae head ev) /\Y4K head/\((forall ev,YF head ev ->YdK head ev) /\YI1 head) /\(forall ev,YF head ev ->Yl head ev 112=panSem.Word msg)) /\ (YbG head msg/\Yb8 head tx) /\YhVH head tx/\ let Live:=fun x:state 64 HostMemory.HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in((forall a b,reached driver head Yz a ->evaluate(Yz,a)=(None,b) -> ~Yetu a ->Live a ->Live b) -> (forall a ep fin,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->reached Ybo a Ygg ep ->Live ep ->evaluate(Ygg,ep)=(None,fin) ->Live fin) ->Live tailfin \/exists ep fin,mapped ep/\Live ep/\evaluate(YoT,ep)=(None,fin) /\Yj tailfin=Yj fin)).
Proof.
intros D start Beacon Enter BSFrame Out Site U P Time Run Catalog Cell.
destruct(YhVF input ctxt s0 k out sys fin lower bs pl rows n bo arr cell rv D Out Site U P Time Run Catalog Cell)as(after&tailfin&child&msg&before&last&packet&tx&log&buf&directory&floor&fence&first&target&stop&address&AF&TA&MsgA&WarmA&JournalName&After&Tail&Before&Packet&Incorporate&End&Clock&TargetName&TargetLow&TargetNear&TargetAtChild&TargetRead&Builder&Fit&Span96&PacketPublish&TxKeep&Prep).
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop)in*.
assert(Cover:forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len)by(intros b len H;now left).
pose proof AF as(AFit&LF0&_).
assert(B80:w2n bs+80<=w2n log).
{ pose proof(evaluate_clock _ _ _ _ Run)as Tsys.
exact(YhPj input ctxt s0 k out sys lower bs pl rows n bo arr cell tx buf floor log D Out Site ltac:(lia)U P Catalog Builder JournalName). }
exists after,tailfin,child,msg,before,last,packet,tx,log,buf,directory,floor,fence,first,target,stop,address;split;[exact AF|];split;[exact TA|];split;[exact MsgA|];split;[exact WarmA|];split;[exact JournalName|].
split;[exact After|split;[exact Tail|split;[exact Before|split;[exact Packet|split;[exact Incorporate|split;[exact End|split;[exact Clock|]]]]]]].
split;[exact TargetName|split;[exact Builder|split;[exact Fit|split;[exact Span96|split;[exact PacketPublish|split;[exact TxKeep|]]]]]].
assert(Cut:lower<=clock tailfin).
{ pose proof(YaP _ _ _ _ After)as H;rewrite Run,Tail in H;cbn[snd]in H;lia. }
assert(Un:YB QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S0 A E B Arenas;exact(U p x f args b ls sh C0 S0 A E ltac:(lia)Arenas)).
assert(Pn:YA QG.entry_call start(lower+1))by(intros tag x sp fp S0 B;exact(P tag x sp fp S0 ltac:(lia))).
assert(Ready: (exists s,reached YaA after prepared s/\YGN s tx log address/\fresh_keep_h sys s tx/\ evaluate(prepared,s)=(Some(panSem.Return(ValWord child)),tailfin) /\ YF s child/\YaW s bs tx msg fence first owns/\ YoW s bs pl rows n bo arr tx log buf cell directory floor(w2n fence) /\ dispatch_startup_fields after s child msg/\ (Yl s msg 168=Word(n2w 1) \/memory s target=memory after target)) -> (exists launch launched head final ret,reached YaA after Yce launch/\ evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) /\ Ykt launch child/\YF launch child/\YaW launch bs tx msg fence first owns/\ reached Yce launch driver head/\evaluate(driver,head)=(Some(panSem.Return ret),final) /\ Yj tailfin=Yj final/\YGN head tx log address/\ YVe bs pl rows n bo arr tx log buf cell directory msg fence first floor owns(w2n fence)head/\(Ycr head/\(forall ev,YF head ev ->Yae head ev) /\Y4K head/\((forall ev,YF head ev ->YdK head ev) /\YI1 head) /\(forall ev,YF head ev ->Yl head ev 112=panSem.Word msg)) /\ (YbG head msg/\Yb8 head tx) /\YhVH head tx/\ let Live:=fun x:state 64 HostMemory.HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in((forall a b,reached driver head Yz a ->evaluate(Yz,a)=(None,b) -> ~Yetu a ->Live a ->Live b) -> (forall a ep fin,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(epilogue_call,a)=(None,ep) ->reached Ybo a Ygg ep ->Live ep ->evaluate(Ygg,ep)=(None,fin) ->Live fin) ->Live tailfin \/exists ep fin,mapped ep/\Live ep/\evaluate(YoT,ep)=(None,fin) /\Yj tailfin=Yj fin))).
{ intros(s&At&Seed&TxS&Actual&Child&Group&Bound& (Link&Flag&Code) &Operand).
pose proof(reached_trans _ _ _ _ _ _ Out(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ After At)))as Root.
destruct(Yhd _ _ _ _ root_frame_launch_path _ _ _ _ _(reached_root prepared s)Actual)as(launch&launched&Path&Visit&_&Call).
pose proof(evaluate_clock _ _ _ _ Actual)as STime.
pose proof(YaP _ _ _ _ Visit)as LTime;rewrite Actual,Call in LTime;cbn[snd]in LTime.
pose proof(evaluate_clock _ _ _ _ Call)as Earlier.
destruct(Yh3A input ctxt s0 k lower s launch bs pl rows n bo arr tx log buf cell directory floor msg fence first owns D Un Pn Root ltac:(lia)Path Cover Group Bound)as(Names&LaunchTables&LaunchCatalog).
assert(LaunchTime:lower<=clock launch)by lia.
assert(Active:YF launch child)by(unfold YF;now rewrite Names).
assert(SeedLow:YGN launch tx log address/\(forall a,w2n a+8<=scratchStart ->memory launch a=memory s a)).
{ destruct(YYr input ctxt s0 k lower launch child D Un Pn(reached_trans _ _ _ _ _ _ Root Visit)LaunchTime Active)as(recL&FrL&CurL&FloorL&GapL).
assert(BoundRecL:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord recL))by(now rewrite Names in CurL).
assert(RoomL:w2n child+280<=dimword 64).
{ destruct(YtQ child FrL)as(HL&_).
change scratchEnd with 2965299200 in HL;change(dimword 64)with 18446744073709551616;lia. }
assert(CL:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ CL _ _ Root)as CsL.
assert(LowMem:forall a,w2n a+8<=scratchStart ->memory launch a=memory s a)by(intros a La;exact(YhPi s launch recL CsL BoundRecL FloorL ltac:(lia)Path a ltac:(lia))).
split;[|exact LowMem]. exact(Yet8 s launch tx log address Seed(fun k _=>f_equal(fun g=>FLOOKUP g k)Names)(YbJ _ _ _ _ Visit)LowMem). }
destruct SeedLow as(SeedL&LowL).
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as ToLaunch.
pose proof(evaluate_clock _ _ _ _ Run)as SysTime.
pose proof(YdZL input ctxt s0 k sys lower target beacon D Beacon Enter BSFrame TargetName ltac:(lia)U P Yce launch ToLaunch)as Miss.
assert(Quiet:Ykt launch child).
{ destruct(YYr input ctxt s0 k lower launch child D Un Pn(reached_trans _ _ _ _ _ _ Root Visit)LaunchTime Active)as(rec&Fr&Cur&Floor&Gap).
assert(BoundRec:FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Names in Cur).
assert(Room:w2n child+280<=dimword 64).
{ destruct(YtQ child Fr)as(H&_).
change scratchEnd with 2965299200 in H;change(dimword 64)with 18446744073709551616;lia. }
pose proof Group as(hp&old&fresh&warm&_&_&High&BsEnd&TxEnd&Fence&MsgEnd&WarmEnd&_).
change(w2n hp<=scratchStart)in High.
assert(C0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YJ _ _ C0 _ _ Root)as C.
apply(YeFc s launch child rec msg target C BoundRec Floor Gap Room ltac:(lia)ltac:(lia)Path Link Flag).
destruct Code as[Disable|To];[now left|].
destruct Operand as[Disable|Preserved];[now left|].
right;split;[now rewrite To|intro Held;exact(Miss(eq_trans Held(eq_trans Preserved TargetRead)))]. }
destruct(Ykr _ _ _ _ _ Path _ _ Call)as(z&Back&Framed).
rewrite Actual in Back;injection Back as<-.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Actual,Call in T;cbn[snd]in T.
destruct(YhVP input ctxt s0 k lower launch launched child bs pl rows n bo arr tx log buf cell directory floor owns msg fence first address(w2n packet+96)tailfin D Un Pn ToLaunch LaunchTime Active Cover(conj LaunchTables LaunchCatalog)Call Quiet SeedL ltac:(lia)B80 ltac:(lia)Framed)as(head&final&ret&PathH&RunH&Fr&ReadyH&Joint&LowH&Cases).
pose proof(YhVC input ctxt s0 k lower out sys fin rv bs pl rows n bo arr cell s launch launch launched child head D U P Out Site(reached_trans _ _ _ _ _ _ Out Site)Time Run(Yesh sys bo arr pl rows n bs cell Catalog)Cell(reached_trans _ _ _ _ _ _ After At)ltac:(lia)Path eq_refl(reached_trans _ _ _ _ _ _ After(reached_trans _ _ _ _ _ _ At Visit))LaunchTime Active Quiet Call PathH)as(Slot&P1&P2&P3&P4).
assert(SlotHead:forall ev,YF head ev ->Yl head ev 112=panSem.Word msg)by(intros ev E;rewrite Slot by exact E;exact Link).
pose proof(conj P1(conj P2(conj P3(conj P4 SlotHead))))as Placed.
pose proof(YhVG input ctxt s0 k beacon sys fin lower rv after msg s D Beacon Enter BSFrame U P Time Run After MsgA At)as Access.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ guestAst _ s0 D)).
pose proof(YhVN start sys fin after s head rv bs tx msg fence first owns M(Yac _ _ _ D) (reached_trans _ _ _ _ _ _ Out Site)Run(reached_trans _ _ _ _ _ _ After(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Visit PathH))) (proj1 Joint)TxS(fun a K=>eq_trans(LowH a K)(LowL a K))WarmA Access)as(Orders&Marks).
exists launch,launched,head,final,ret;exact(conj(reached_trans _ _ _ _ _ _ At Visit)(conj Call(conj Quiet(conj Active(conj LaunchTables(conj PathH(conj RunH(conj Fr(conj ReadyH(conj Joint(conj Placed(conj Orders(conj Marks Cases))))))))))))). }
destruct Prep as[(_&_&_&Normal)|(raised&dispatch&ended&val&finish&post&end_&YJQ&RaisedReturn&ToDispatch&_&_&ToPost&Raised&_&_&_&_&_&_&_&_&_&_&_&Normal&Exn)].
- exact(Ready Normal).
- destruct raised.
+pose proof(evaluate_clock _ _ _ _ Run)as Ct.
destruct(YhVE input ctxt s0 k beacon sys lower D Beacon Enter BSFrame ltac:(lia)U P fin rv after Run Time After)as(mid&Ok).
pose proof(eq_trans(eq_sym Ok)(RaisedReturn eq_refl))as Bad;discriminate Bad.
+exact(Ready(proj2(proj2(Normal eq_refl)))).
Qed.
End Qc68.
Module Qc69.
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
Import Qfw QLn QLc QKY.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb8D Qb8E QGE Q4L Qaa.
Lemma YhVR {F}(s t:state 64 F)lo buf(hp:word 64):initialized_builder_tables s lo buf builder_rows ->w2n buf<=w2n hp ->Y85 lo buf s t ->Yl t lo 24=Word(n2w 0).
Proof.
intros Built Bound Keep.
destruct(Ye8B s lo buf hp Built Bound)as(last&Name&Ix&Size&End&ks&ns&ord&half&Layout&_).
destruct Layout as(_&_&_&_&_&_&_&_&_& (_&Pos) &_).
change(Yl s lo 24=Word(n2w 0))in Pos;unfold Yl in*.
rewrite Keep;[exact Pos| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Import QFx.
End Qc69.
Module Qc6A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qcc QG Qb8 Qai1 QsR QJ QN QT Qab QY QU Qai Qan Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qk7 Qfw QbV QLn QLc QKY.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb8D Qb8E Qat QaP Qc69 QdB Qt8 QbV QaC QbU Qas Qfv.
Import Qaw4 Qaw3 QfQ QAG Qaa Qan QcY.
Theorem YhVS input ctxt s0 k b sys en lower bs pl rows n bo arr tx log buf cell floor fence head packet stop target:let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence head)packet stop in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Ya b(strlit "pl")pl ->reached YaO b sys_body sys ->Yj sys=Yj b ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Ya sys(strlit "target")target ->reached sys_body sys Yba en ->YbT sys bo arr pl rows n bs cell ->system_builder_geometry sys bs tx arr buf floor ->exists nib,let lo:=N.max(w2n nib+64)(w2n YG)in FLOOKUP(globals en)YaG=Some(ValWord nib) /\w2n pl+64<=w2n bs/\w2n(YD bs)+52<=w2n bo/\w2n bo+72<=dimword 64/\ forall a,YgA pl bo a ->(104<=w2n a/\w2n a+8<=floor) /\Yfh owns lo bs arr buf a.
Proof.
intros owns D start Beacon Local At Frame Cut U P Target Here Prior Geometry.
pose proof(reached_trans _ _ _ _ _ _ Beacon At)as Root.
destruct(YeF6 input ctxt s0 k b sys Yba en pl target lower D Beacon Local Root Target Cut U P Here)as(nib&Name&N0&N1&TP).
destruct(YeF5 input ctxt s0 k sys lower target D Root Cut U P Target)as(b2&hdr&bo2&ar&pl2&r2&n2&bs2&Earlier&B2&First& (BO&Hb&_) &_&_& (_&BS&_) &Order&_).
assert(b2=b)by exact(Yfo start b2 b(evaluate_decls_functions _ guestAst s0 D)B2 Beacon);subst b2.
destruct Prior as((Bs&PlLow&PlEnd&_) & (idx&hp&key&journal&bl&tab&_&_&_&_&_&_&_&Arr& (Bo&_) &_) &_).
assert(G:globals sys=globals b)by exact(f_equal(@globals 64 _)Frame).
rewrite<-G,Bs in BS;injection BS as<-. rewrite<-G,Bo in BO;injection BO as<-.
destruct Geometry as[Key[BL TL]Bound Buf Al End Floor].
assert(PL:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BE:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
assert(Scratch:w2n(YD bs)+52<=w2n bo)by lia.
exists nib;cbn zeta;refine(conj Name(conj PlEnd(conj Scratch(conj BE _)))).
intros a Field;destruct(Yy4 bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PL BE Field)as(p&len&R&W).
assert(Cover:exists p len,owns p len/\YC p len a)by(exists p,len;split;[left;left;left;exact R|exact W]).
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yfh;rewrite Yo by lia;repeat split;try lia;try(left;lia);try(right;lia);exact Cover.
Qed.
End Qc6A.
Module Qc6B.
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
Import QaT Qa8 QaP.
  Import Ast.
Import Qfv QJ QT.
  End Qc6B.
Module Qc6C.
Import Qbpl Qaa QbpO Qb7X QboU QeD QU QHd QnO QN Qaf Qbqn Qbqo Qb5C Qavw Qfv Qb8 Qc47 Qxk Qb7a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaQ QQ QG QY Qab QT QJ Qcb.
Open Scope N_scope.
Local Abbreviation body:= (Yh guestFn_get_code).
Import QaC QZ Qas QbU QU QbV Qfy Qcz QfQ Qaa QJ.
Import alignment.
Import QAG Qg8 QeD Qan Qai QaV.
Local Abbreviation index_body:=(Yh guestFn_idx_start_account).
Import panLang.
Import QAG.
Local Abbreviation scan_loop:=(While outer_guard Ycz).
Import QMw Qau Qat Qae.
Import QAd QDA Qxk QaQ.
  Import QCK Qxc Qt8 QeD Qaw Qai QzW.
Import list.
Import pan_commonProps.
Import Qan Qau Qat Qae QBU QaC QU QY QQ QT QJ QZ QaQ Qas.
Import Base.
Import words alignment.
Import QT QU QQ Qab QJ Qat Qae.
Import QbU QaC QG Qg8 Qfy Qas Qxk Qbou.
Import QAd QaQ QuB QzW QAG Qxc QvH QtF QCK Qau QZ Qc3e QzJ QlE QnO Qb7a QBU QdJ Qxr Qaa Qc6A Qc5q QK4 QaCr QbV Qt8 QaV.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
  Import Qbpn.
Theorem first_joined_incorporation input ctxt s0 k out beacon(sys en t tailfin last returned after:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower livefloor kbuf address target rv child:let wanted:=YgA pl bo in let seed:=YW3 en dir buf packet in let owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in let Reg:=fun u X=>YPN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Tables:=fun u=>exists X,(forall p k,seed p k ->X p k) /\Reg u X/\Ydg u bs tx buf arr msg owns X in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yas out ->reached Yas out sys_body sys ->reached QG.entry_call start YaO beacon ->Ya beacon(strlit "pl")pl ->reached YaO beacon sys_body sys ->Yj sys=Yj beacon ->Ya sys(strlit "target")target ->Y8K sys bo arr pl rows n bs cell ->w2n cell+8<=w2n bs ->system_builder_geometry sys bs tx arr buf floor ->FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->evaluate(sys_body,sys)=(Some(panSem.Return rv),returned) ->lower<=clock returned ->reached sys_body sys YeJ en ->Ya en(strlit "out")packet ->evaluate(Yba,en)=(None,t) ->evaluate(YoK,t)=(Some(panSem.Return rv),last) ->Yj returned=Yj last ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Tables en ->YjK en bs tx buf arr ->Ye7 en bs arr ->reached sys_body sys YaA after ->evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),tailfin) ->let P:=fun t=>Ykf t bs pl rows n bo arr tx livefloor log kbuf address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)in((exists h0 o,Yn tailfin h0/\Yh5 tailfin tx h0 o nil) \/P tailfin \/exists ep fin,mapped ep/\P ep/\evaluate(YoT,ep)=(None,fin) /\Yj tailfin=Yj fin) ->let bytes:=w2n stop-w2n packet in 96<=bytes ->w2n msg+176<=w2n packet ->YFL en bs pl rows n bo arr tx log buf cell dir floor(w2n fence) ->Yl en dir 24=Word(n2w 0) ->YbG tailfin msg ->Yb8 tailfin tx ->Yv6 tailfin bs ->exists b final hp0 outer sources,reached Yba en Ybs b/\ evaluate(Ybs,b)=(None,final) /\Yj b=Yj en/\ Yh5 b tx hp0 outer sources/\ ((exists h0 o,Yn tailfin h0/\Yh5 tailfin tx h0 o nil) ->sources=nil) /\ (((exists v,Ygu sources v) ->wanted(pl+n2w 48)%w/\ Yh2S b bs pl tx msg fence first seed/\ forall mid,reached Ybs b YbB mid ->let Loop:=fun X u=>YkN u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in let Done:=fun u=>((exists X,Loop X u/\Ydg u bs tx buf arr msg owns X/\YhG u hp0 sources X/\YlX u bs bo buf(Yde sources) /\YjK u bs tx buf arr) /\YbI u msg) /\Ym3 b u tx wanted/\Ykb mid u tx in(forall s X,reached YbB mid(Yh guestFn_idx_start_storage)s ->Done s ->Ymp s msg ->Loop X s ->Ydg s bs tx buf arr msg owns X ->Yh1r mid s bs pl msg X ->FLOOKUP(globals s)Ybw=Some(ValWord buf) -> (forall addr,Ya s(strlit "addr")addr ->YnK s tx addr) ->YUQ start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YvH s sources) /\ forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->Yh1r mid t bs pl msg(Yg3 s t X))) -> (forall y,sources<>nil ->reached Yba en YUu y ->YhSU y bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop) ->YNK sys returned rv bs pl rows n bo arr cell).
Proof.
intros wanted seed owns Reg Tables D start Out Site Beacon Local First Frame Target Pair Cell Geo Journal Run Cut Tail Name Inc Mark Last U P Init Cb Rb After Child Live Ret bytes Len Packet Cat Zero Warm Fields0 Em0.
pose proof(Yesh sys bo arr pl rows n bs cell Pair)as Prior.
destruct(YeEu input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv en packet D Out Site U P Cut Run Prior Cell Tail Name)as(Early&_).
destruct(Yh43 input ctxt s0 k out sys returned lower bs pl rows n bo arr cell rv D Out Site U P Cut Run Pair Cell)as(a2&f2&c2&b2&p2&A2&T2&B2&O2&D2&E2&K2&G2).
destruct(Yh46 sys after tailfin en a2 f2 b2 child c2 packet p2(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Out Site))After Child Tail Name A2 T2 B2 O2 D2 E2 K2 G2)as(Dom&Byte&Keep&Keys).
  assert(Rt:Y7 tailfin bs tx msg fence first owns).
{ destruct Init as(X&_& ((TablesE&_) &_) &_).
pose proof TablesE as(_&_&_&_&_&_&_&BL0&TL0&MF0&_).
refine(Yh2a en tailfin bs tx msg fence first owns packet bytes TablesE(or_intror(conj eq_refl eq_refl))Len ltac:(lia)ltac:(lia)Packet ltac:(unfold bytes in Len;pose proof(w2n_lt stop);lia)_ _ _(eq_sym Dom) (eq_sym Byte) (fun a Outside=>eq_sym(Keep a Outside))).
all:symmetry;apply Keys;cbn;tauto. }
assert(Stable:YbI en msg/\w2n dir<=w2n buf).
{ destruct Init as(X&_& ((TablesE&Catalog) &Span&_) &_).
split.
- assert(Fit:w2n packet+96<=dimword 64)by(unfold bytes in Len;pose proof(w2n_lt stop);lia).
assert(W:YbG en msg).
{ refine(Yr2 tailfin en msg ltac:(lia)_ Warm).
intros a Within;apply Keep;intros i I E;subst a.
unfold YC in Within;rewrite Yo in Within by lia;lia. }
exact(Yen1 en bs pl rows n bo arr tx log buf cell dir floor msg fence first owns Cat TablesE(proj1 W)(proj2 W)).
- destruct Catalog as(h&parts&records&zones&old&fresh&index&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_& (_&_&ix&Nix&_&Ready&_) &_).
pose proof(Span h ix H Nix Ready(Yq ix)88(or_introl(conj eq_refl eq_refl)));lia. }
destruct Stable as(Stable&DirBuf).
assert(Here:reached sys_body sys Yba en).
{ eapply reached_child;[exact Tail|rewrite system_incorporate_shape;apply seq_left_run]. }
pose proof(evaluate_clock _ _ _ _ Run)as FirstTime.
pose proof(YaP _ _ _ _ Here)as Time;rewrite Run,Inc in Time;cbn[snd]in Time.
destruct(YhVS input ctxt s0 k beacon sys en lower bs pl rows n bo arr tx log buf cell floor fence first packet stop target D Beacon Local First Frame ltac:(lia)U P Target Here Prior Geo)as(nib&Ni&PL&BO&BOend&Fields).
assert(KB:FLOOKUP(globals en)Ybw=Some(ValWord buf)).
{ rewrite(YSj sys en _(YJ _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(reached_trans _ _ _ _ _ _ Out Site))Here).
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
destruct(YhUu input ctxt s0 k out sys en t tailfin bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib livefloor kbuf address wanted D(Yac _ _ _ D)Out(reached_trans _ _ _ _ _ _ Site Here)ltac:(lia)DirBuf Ord ltac:(lia)PL BO BOend(fun a W=>proj1(Fields a W)) (fun a W=>or_intror W)Ms Init KB Ni ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Bend Align Stable(fun a W=>proj2(Fields a W))U P ltac:(lia)Cb Rb Arr Buf Floor(reached_trans _ _ _ _ _ _ Out Site)Here BufKey O ltac:(lia)Ret Rt Len Packet Dom Byte Keep Keys Cat Zero Warm Fields0 Em0 Inc)as(b&final&hp0&outer&sources&Build&BRun&Fr&Dir&Nil&End).
exists b,final,hp0,outer,sources;split;[exact Build|split;[exact BRun|split;[exact Fr|split;[exact Dir|split;[exact Nil|]]]]].
intros Sites Inner;destruct(End Sites)as(Rows&Output&_&_&Post).
destruct(Post(fun _ W=>W)Inner)as(Catalog&Words).
exists en,t,last,packet,tx,log,buf,dir,floor,msg,fence,first,stop.
refine(conj Tail(conj Name(conj Inc(conj Mark(conj Last(conj _(conj Journal(conj Early(conj Packet(conj _(conj Rows(conj Output(conj Words Catalog))))))))))))).
- constructor;assumption.
- unfold bytes in Len;lia.
Qed.
Import Qfv Qbqa Qa8.
  End Qc6C.
Module Q6Q.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qc4 QjY Qy0 QaY Qas QU Qfv QaH Qab QN QT QJ QaD Qt8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation Yy5:=(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of") [Var Local(strlit "target")]Yl5).
Lemma Y0A {F}(s t:state 64 F)rv:code s=Yi ->evaluate(body,s)=(Some(panSem.Return rv),t) ->exists target,Ya s(strlit "target")target.
Proof.
intros C Run.
change(evaluate(Seq Qc4.fresh_tx_call Yy5,s)=(Some(panSem.Return rv),t))in Run.
destruct(YaE Qc4.fresh_tx_call Yy5 s t rv eq_refl Run)as(mid&Fresh&Rest).
assert(Cm:code mid=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Fresh);exact C).
destruct(returning_ext_target mid t rv Cm Rest)as(target&Target).
exists target;unfold Ya in*;now rewrite(Yig _ _ _ _ Fresh)in Target.
Qed.
End Q6Q.
Module QWp.
Import Base.
Import words.
Import panSem.
Import QPu Qb89 Qbu QaQ QZ Qau QbC QaT Qa0 QdJ QDA QCV Qb81 Qb7a QFx Qlt.
Open Scope N_scope.
Lemma YhVT {F}(s:state 64 F)bs tx msg fence first owns(buf:word 64):Y7 s bs tx msg fence first owns ->Yb8 s tx ->w2n buf<=w2n tx ->w2n buf<=w2n(Y8(memory s)tx 40).
Proof.
intros(top&old&fresh&warm&_&_&_&_&_&_&_&_&_&_&Bl&Tr&_)Floor Before.
set(spec:=Build_record_table 40 52 56 8).
assert(Member:List.In spec tx_rows)by(cbn;tauto).
destruct(Ybq s tx _ _ spec Tr Member)as(xs&q&ys&E& (_&Field) &_).
pose proof(Floor spec _ Member Field);change(Yl s tx 40=Word(Yq q))in Field.
change(w2n buf<=w2n(theWord(Yl s tx 40)));rewrite Field;cbn;lia.
Qed.
Theorem YhVU {F}(s:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns:let X:=YW3 s dir buf packet in YdZ s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns(Ymz X s dir packet) ->Yeys s dir buf packet ->YzX s ->Yez9 s(Y8(memory s)bs 72) ->w2n buf<=w2n(Y8(memory s)tx 40) ->YPN s bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X.
Proof.
intros X R Phys Pair Block Bound;exact(conj R(conj(Yeyv s dir buf packet Phys)(conj(conj Pair Block)(conj Bound(YezU s dir buf packet Phys))))).
Qed.
End QWp.
Module Qc6D.
Import Qqv.
Import Base Classical.
Import words.
Import panSem.
Import Qfr QdB QaK Qbi QaT Qae QaP Qat Qa8 Qau QCh.
Open Scope N_scope.
Import Qb7a QwM Ql5 QeN QNh.
Theorem YhVV {F}(s:state 64 F)bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns:registered_scan_tables s bs pl rows count bo arr tx log buf cell dir floor packet bytes msg fence first owns ->owns packet bytes ->96<=bytes ->88<=w2n bs ->w2n msg+176<=w2n packet ->Yj5 s bs tx msg owns(YW3 s dir buf packet).
Proof.
intros(Runtime&h&parts&records&zones&os&fs&ix&H&Directory&B&T&G&Strong&Sep&Name&Width&Start&Ready&Apart&Scratch&SI&Floor&Limit&Regions& (Packet&Heat) &IX)P Wide BL Order hp old fresh warm Hp BB TT WW Group a Where.
unfold Yn in H,Hp;rewrite H in Hp;injection Hp as<-.
assert(Cover:forall b len,YcL parts records zones b len ->88<=w2n b ->24<=len ->w2n b+len<=w2n h ->YU b len packet 96 ->YW3 s dir buf packet b len).
{ intros b len(C&_)L W E A;right;refine(conj L(conj W(conj A _)));intros top At.
unfold Yn in At;rewrite H in At;injection At as<-;split;[exact E|].
destruct Directory as(_&_&_&_&Ac&_);exists parts,(Ye3P s parts(fun _ ad=>records ad));auto. }
destruct Runtime as(heap&old0&fresh0&warm0&Ptr&A&Max&BT&TF&FM&MF&Fst&_).
unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct Where as[Cell|[Cell|[Cell|(r&b&len&I&S&Cell)]]].
- exists bs,80;split;[apply Cover;try exact(proj1 Regions);unfold YU;lia|exact Cell].
- exists tx,72;split;[apply Cover;try exact(proj1(proj2 Regions));unfold YU;lia|exact Cell].
- exists msg,176;split;[apply Cover;try exact(proj1 Heat);unfold YU;lia|exact Cell].
- assert(R:forall r,List.In r((old++fresh)++warm) ->Ybi s h r)by(intros item J;exact(proj1(proj1 Group item J))).
assert(Old:os=old)by(eapply(YhY s h h bs _ _ _ B BB);[intros item J;apply(proj1(proj1 G item(in_or_app _ _ _(or_introl J))))|intros item J;apply R;apply in_or_app;left;apply in_or_app;auto]).
assert(Fresh:fs=fresh)by(eapply(YhY s h h tx _ _ _ T TT);[intros item J;apply(proj1(proj1 G item(in_or_app _ _ _(or_intror J))))|intros item J;apply R;apply in_or_app;left;apply in_or_app;auto]).
subst os fs;assert(C:YuV parts records zones r).
{ apply in_app_or in I as[Early|Warm];[exact(Sep r Early)|].
refine(YeZ4 s h parts records zones msg Heat warm WW _ r Warm).
intros item J;apply R;apply in_or_app;auto. }
destruct(R r I)as(Base&Wr&Stride&Live).
destruct(YcI s h _ _ _ _ Live Base Stride b len S)as(L&Size&End).
pose proof(proj2(proj1 Group r I)packet bytes b len P S)as Safe.
exists b,len;split;[apply Cover;[exact(C b len S)|exact L|exact Size|exact End|unfold YU in*;lia]|exact Cell].
Qed.
End Qc6D.
Module Qc6E.
Import Base.
Import words.
Import panSem.
Import Qb89 Qbu QZ Qau QbC Qcy QcA QaT Qay Qae Qbl QdJ QDA QCV Qb81 Qb7a QFx.
Open Scope N_scope.
Import list.
Import Qt8 QnO QW0 Qb7b Qas QaK QaP Qbu QayZ QWp QdJ Qxk QCV Qb81 Qb83 Qb7Y Qb7a Qc6D QFx Qb8P.
  Theorem YhVW {F}(sys en:state 64 F)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head(owns:word 64->N->Prop):let X:=YW3 en dir buf packet in YDj bs pl rows n bo arr tx log buf cell dir msg fence head floor owns en ->QFx.YzX en ->system_builder_geometry sys bs tx arr buf floor ->88<=w2n bs ->owns packet bytes ->96<=bytes ->w2n msg+176<=w2n packet ->Yb8 en tx ->YbG en msg ->Yl en dir 24=Word(n2w 0) ->YeNF(fun _ _=>False)buf dir buf en ->YPN en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns X/\ Ydg en bs tx buf arr msg owns X.
Proof.
intros X(Group&Cat& (ProtEn&_))Pairs Geometry Bs Packet Len Room Fields(Warm0&Warm1)Zero Slab.
pose proof Group as(h&os&fs&ws&H&A&Max&BL&TL&MF&_&_&_&_&_&_&_&_&_&Bounds).
pose proof Cat as(hc&parts&records&zones&old&fresh&index&_&Dir&_&_&_&_&_&_&_&_&_&_&_&_&Floors&_).
destruct Geometry as[Key0[KeyLo KeyHi]ArrEnd BufLo Al BufHi Floor].
pose proof(proj1 Floors)as DirLow.
assert(StopBound:forall p,Yn en p ->w2n packet+96<=w2n p).
{ intros p P0;unfold Yn in H,P0;rewrite H in P0;injection P0 as<-;pose proof(Bounds packet _ Packet);lia. }
pose proof(Yeyt en(fun _ _=>False)dir buf packet Slab(proj1(proj2 Dir))ltac:(lia))as Phys.
pose proof(Yeyz en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns Group Packet ltac:(lia)Cat Zero Warm0 Warm1)as Tables0.
pose proof(YeyA en(fun _ _=>False)buf dir packet bs pl rows n bo arr tx log cell floor msg fence head owns bytes Len Tables0 Slab ltac:(lia)ltac:(lia)StopBound)as Reg.
pose proof(Yez2 en(fun _ _=>False)bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns X Reg Slab Zero)as Registered.
destruct(Yey7 en dir buf packet(w2n arr+128)(YD bs)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(intros hp Ptr;specialize(StopBound hp Ptr);lia))as(Prefix&Scratch&Buffer).
assert(Mk:YeyE en bs tx X).
{ split;[now left|intros hp r Ptr Ready Slot;exact(YeyC en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns hp r(Build_record_table 40 52 56 8)Tables0 Packet Len ltac:(cbn;tauto)Ptr Ready Slot)]. }
assert(Cov:YCl en bs X).
{ intros hp row Ptr Ready[Slot|Named].
- exact(YeyB en bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence head owns hp row YaJ true Tables0 Packet ltac:(lia)ltac:(apply in_or_app;right;left;reflexivity)Ptr(YaQ en hp row Ready)Slot).
- exact(YeyD en bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence head owns hp row Tables0 ltac:(lia)Ptr(YaQ en hp row Ready)Named). }
pose proof(YhVT en bs tx msg fence head owns buf Group Fields ltac:(lia))as ReadBound.
assert(BlockApart:Yez9 en(Y8(memory en)bs 72)).
{ intros hp ix r Hp Nix Ri Rr Er.
pose proof(proj1 Registered)as(hq&osq&fsq&wsq&Hq&_&_&_&_&_&_&_&_&_&Blq&Tlq&_&Grq&_).
assert(hq=hp)by(unfold Yn in Hq,Hp;rewrite Hp in Hq;now injection Hq);subst hq.
assert(Rdq:forall q,List.In q(osq++fsq) ->Ybi en hp q)by(intros q Iq;exact(proj1(proj1 Grq q(List.in_or_app _ _ _(or_introl Iq))))).
destruct(ProtEn hp osq fsq ix Hp Blq Tlq Rdq Nix Ri)as(_&S2&_).
destruct(Ybq en bs _ osq YaJ Blq ltac:(apply List.in_or_app;right;now left))as(xs&q&ys&Eq& ((_&Gq) &_&_)).
assert(Iq:List.In q(osq++fsq))by(apply List.in_or_app;left;rewrite Eq;apply List.in_elt).
assert(r=q).
{ apply(Ya9 en hp hp r q(YaQ en hp r Rr)(Rdq q Iq)).
rewrite Er;change(theWord(Yl en bs 72)=Yq q);change(Yl en bs 72=Word(Yq q))in Gq;rewrite Gq;reflexivity. }
subst r;intros b1 len c w Sr Si;exact(S2 b1 len c w(or_intror(or_intror(ex_intro _ q(conj Iq Sr))))Si). }
pose proof(YhVU en bs pl rows n bo arr tx log buf cell dir floor packet _ msg fence head owns Registered Phys Pairs BlockApart ReadBound)as EnState.
split;[exact EnState|].
exact(conj Mk(conj(or_introl Buffer)(conj(or_introl Prefix)(conj Cov(YhVV en bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence head owns Tables0 Packet Len Bs Room))))).
Qed.
End Qc6E.
Module Qc6F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QdW Qb8 QQ Qah QJ QN QT Qac QY Qaw Qai QZ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qk7 Qae QbV.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qb8D Qb8E QayZ QGE Qc4 QaV QbV QaS Qc69 QTs Qc3g Q5U Q6P Qba.
  Import QFx.
Theorem YhVX input ctxt s0 k b first before fin rv lower lo buf:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start YaO b ->Yx1 Yk7 b first ->reached QG.entry_call start sys_body first ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock fin ->evaluate(sys_body,first)=(Some(panSem.Return rv),fin) ->reached sys_body first YeJ before ->FLOOKUP(globals first)(strlit "bal_key_buf")=Some(ValWord buf) ->FLOOKUP(globals before)(strlit "bal_accounts")=Some(ValWord lo) -> (Y85 lo buf first before \/YezG start first lower lo buf) ->Yl before lo 24=Word(n2w 0) /\YeNF(fun _ _=>False)buf lo buf before/\YzX before.
Proof.
intros D start At Entry Root U P Time Run Here Buf DirName Cond.
pose proof(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D):mapped start)as M.
pose proof(Yac _ _ _ D)as Base.
pose proof(path_mapped _ _ _ _ M Root)as Mf.
pose proof(evaluate_clock _ _ _ _ Run)as Tsys.
destruct(Qb8D.YezH input ctxt s0 k first lower D Root ltac:(lia)U P)as(b2&first2&lo2&buf2&At2&First&Same&Which&Builder&Buf2&Low& (hp&Ptr&Size) &Route).
pose proof(Yfo start b2 b(proj1 M)At2 At)as ->.
destruct Which as[Eq|Later];[subst first2|exfalso;exact(YhRx b first2 first(path_mapped _ _ _ _ M At)Entry First Later)].
rewrite Buf in Buf2;injection Buf2 as Ebuf;subst buf2.
destruct(YeNJ first before _(proj1 Mf)Here)as(Ix&Acc).
pose proof Builder as(last0&Name&_).
change(FLOOKUP(globals first)(strlit "bal_accounts")=Some(ValWord lo2))in Name.
rewrite Acc,Name in DirName;injection DirName as Elo;subst lo2.
assert(Kept:Y85 lo buf first before).
{ destruct Cond as[Ok|Msg];[exact Ok|].
destruct(Route fin rv Time Run Msg)as(other&last&Seen&_&_&_&_&Fr&_).
pose proof(YDY first other before(proj1 Mf)Seen Here)as ->;exact Fr. }
split;[exact(YhVR first before lo buf hp Builder ltac:(lia)Kept)|].
assert(Fresh:reached QG.entry_call start fresh_tx_call first)by(eapply reached_child;[exact Root|apply seq_left_run]).
destruct(fresh_tx_site_heap start first fresh_tx_call M Base eq_refl Fresh)as(h&PH&_&_&Al).
unfold Yn in Ptr;rewrite Ptr in PH;injection PH as<-.
assert(Cb:lower<=clock before).
{ pose proof(YaP _ _ _ _ Here)as T;rewrite Run in T;cbn[snd]in T;destruct(evaluate(YeJ,before))as[r z]eqn:E;cbn in T;pose proof(evaluate_clock _ _ _ _ E);lia. }
destruct(YezL start before lower M Base U P(reached_trans _ _ _ _ _ _ Root Here)Cb)as(stop&fp&sp& (Hstop&_) &_&_&_&_&_&Align&_).
assert(Floor:YaK(w2n hp)(globals before)).
{ refine(YezM first before _(proj1 Mf)_ Here);exists hp;split;[exact Ptr|lia]. }
destruct Floor as(g&Hg&Span);rewrite Hstop in Hg;injection Hg as<-.
split;[|exact(YezN first before lo buf hp stop _(proj1 Mf)Here Low ltac:(lia)Builder Kept(YbJ _ _ _ _ Here) (YHw _ _ _ _ Here) (proj1 Span))].
refine(YeNH(fun _ _=>False)buf lo buf first before(YeNG first lo buf hp(fun _ _=>False)Builder Low Ptr Al ltac:(lia)(proj2 Size)(fun _ _ Bad=>False_rect _ Bad)) (YbJ _ _ _ _ Here) (YHw _ _ _ _ Here)Acc Ix _ Kept).
intros h H;unfold Yn in H;rewrite Ptr in H;injection H as<-;exists stop;exact(conj Hstop(conj Align Span)).
Qed.
End Qc6F.
Module Qc6G.
Import Qb8W Qb8V.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qb4l Qb9D Qb8P Qb2 Qas QZ QbU QzJ Qaa QaE QeG QQ Qw1 QnO QN Qae QdJ Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QbVc QbVd Q0J QaF QeD Qag QGE Qb5 Qab QG QJ.
Local Example ancestor_storage_index:keeps_key(Yag true)YhP Yz=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhVY {F}(start head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo:let Inv:=YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=F)in let Live:=fun x:state 64 F=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in mapped s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->mapped start ->reached QG.entry_call start Yz s ->eval s Yaq=Some(ValWord(n2w 64)) ->evaluate(Yz,s)=(None,t) ->Inv s ->Ycr s ->driver_orders bs pl bo msg tx head s ->Live s -> (Inv t/\driver_orders bs pl bo msg tx head t) /\Ycr t/\Live t.
Proof.
intros Inv Live M PL Before After End BA Low M0 Site Fetch Call Pair(ev&rec&Fr&Lo&Gap&Stack) ((Warm&Fields) &Early)LiveS.
destruct LiveS as(prior& (rn&L&Facts) &Bound).
pose proof Facts as(_&_&_&_& (hp&old&fresh&warm&Lay) &_).
change(Yg0 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm)in Lay.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&Bs&_&_&_&_&Group&_).
change(w2n hp<=scratchStart)in Max.
destruct(YgJn start s t ev rec _ bs M0 Site ancestor_byte_checked Fetch Fr Lo Gap Stack Bs ltac:(lia)Call)as(St&G&Mem).
pose proof(YT4 s t _ M Fetch YgJp Call)as J.
pose proof(Yap _ _(proj1 system_keeps_builder_globals)(Yz,s)(proj1 M)ancestor_storage_index _ _ Call)as Index.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
assert(W:forall a,YQT bs a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a B C;apply Mem;[exact B|lia]).
assert(Keep:forall a,w2n log<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a B C;apply W;[right;lia|exact C]).
assert(Pt:Yn t hp)by(unfold Yn;rewrite G by(cbn;tauto);exact H).
pose proof(YgJo s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp hp old fresh warm Lay Pt A(conj(N.le_refl _)Max)ltac:(apply G;cbn;tauto)ltac:(apply G;cbn;tauto)Dom Byte W)as Post.
split.
2:{ split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|].
destruct(YgJr s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L hp old fresh warm Before After G J Dom Byte W Lay Post(ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Result) &Floor).
exists next;split;[exists count,L;exact Result|exact Floor]. }
split.
- refine(Yf2R s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp hp old fresh warm M Pair Lay Pt A(conj(N.le_refl _)Max)_ _ _ _ Dom Byte Low ltac:(lia)ltac:(lia)_ Post _).
+apply G;cbn;tauto.
+apply G;cbn;tauto.
+apply G;cbn;tauto.
+intros[];[exact Index|apply G;cbn;tauto].
+intros;apply Keep;lia.
+exact(YgJq s t bs pl rows n bo arr tx log _ fence first hp _ Group W).
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+split.
*apply(Yr2 s t msg ltac:(lia));[intros a[Start Limit];apply Keep;lia|exact Warm].
*apply(Yih s t tx Fields);intros spec I;pose proof(YDe spec I).
unfold Yl;apply Keep;rewrite Yo by lia;lia.
+intros a E;rewrite<-(Early a E);apply W.
*unfold YQT;destruct E as[[<-|[<-|[<-|[<-|[]]]]]|(_&Below&_)];try rewrite Yo by lia;lia.
*exact(Yf0G head s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1 Pair)H a E).
Qed.
End Qc6G.
Module Qc6H.
Import Qb8W Qb8V Qb8U Qan.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qb4l QbVb Qb9D Qb8P Qb2 Qas QZ QbU QzJ Qaa QaE Qlb QeG QQ Qw1 QnO QsB QN Qae QdJ Qay QhV Qat Qau.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YhVZ {F}(head s t:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo:let Inv:=YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=F)in let Live:=fun x:state 64 F=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in mapped s ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall k,List.In k Yjb ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->FLOOKUP(globals t)(Yag true)=FLOOKUP(globals s)(Yag true) -> (forall k,List.In k Qb4l.rollback_counter_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s -> (forall hp a,Yn s hp ->(w2n pl<=w2n a \/(w2n a+16<=w2n pl/\w2n YG<=w2n a/\Yf0A head a)) ->w2n a+8<=w2n hp ->YgJl bs log a ->memory t a=memory s a) ->Inv s ->driver_orders bs pl bo msg tx head s ->Live s -> (Inv t/\driver_orders bs pl bo msg tx head t) /\Live t.
Proof.
intros Inv Live M PL Before After End BA Low G Index J Dom Byte W Pair((Warm&Fields) &Early)LiveS.
destruct LiveS as(prior& (rn&L&Facts) &Bound).
pose proof Facts as(_&_&_&_& (hp&old&fresh&warm&Lay) &_).
change(Yg0 s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm)in Lay.
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
assert(Keep:forall a,w2n log<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a)by(intros a B C;apply(W hp a H);[left;lia|exact C|unfold YgJl;lia]).
split.
2:{ destruct(YgJm s t bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Before After G J Dom Byte ltac:(intros top x Ptr Lx Ux Safe;exact(W top x Ptr ltac:(left;lia)Ux Safe)) (ex_intro _ prior(conj(ex_intro _ rn Facts)Bound)))as(next& (count&Post) &Floor).
exists next;split;[exists count,L;exact Post|exact Floor]. }
split.
- refine(Yf2S s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp hp old fresh warm M Pair Lay _ A(conj(N.le_refl _)Max)_ _ _ _ Dom Byte Low ltac:(lia)ltac:(lia)_ _).
+unfold Yn;rewrite G by(cbn;tauto);exact H.
+apply G;cbn;tauto.
+apply G;cbn;tauto.
+apply G;cbn;tauto.
+intros[];[exact Index|apply G;cbn;tauto].
+intros;apply Keep;lia.
+intros a Cell;apply(W hp a H).
*left;pose proof(YJm _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a Cell);lia.
*exact(Yt4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Lay a Cell).
*intros K1 K2.
destruct Cell as[C|[C|[C|(r&b&len&I&Seg&C)]]];unfold YC in C;try lia.
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&_&_&Group&_).
destruct(proj1 Group r I)as(_&Away).
assert(Key:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first(YD bs)64)by(left;apply QhV.active_key_region).
specialize(Away _ _ b len Key Seg);unfold YU in Away;lia.
- pose proof(w2n_lt hp);pose proof(w2n_lt arr);split.
+split.
*apply(Yr2 s t msg ltac:(lia));[intros a[Start Limit];apply Keep;lia|exact Warm].
*apply(Yih s t tx Fields);intros spec I;pose proof(YDe spec I).
unfold Yl;apply Keep;rewrite Yo by lia;lia.
+intros a E;rewrite<-(Early a E);apply(W hp a H).
*destruct E as[Old|(LowWord&_&FrontierWord&WorkspaceWord&_)].
-- left;destruct Old as[<-|[<-|[<-|[<-|[]]]]];rewrite Yo by lia;lia.
-- right;auto.
*exact(Yf0G head s bs pl rows n bo arr tx log buf msg fence first packet stop hp(proj1 Pair)H a E).
*intros K1 K2;destruct E as[[<-|[<-|[<-|[<-|[]]]]]|(_&Below&_)];try rewrite Yo by lia;lia.
Qed.
End Qc6H.
Module Qc6I.
Import Qb8W.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC BBCopy Qb4l QbVj QbSr QbSq QbSw QbSt Qb8j Qb8P QEH Qas QZ QT Qag QbU QzJ Qcl QaF Qaa QaG QaE QeG QQ Qw1 QaH QnO Qbd Qac Qai Qb5 QJ QY QN Qat QGE QG QFx QdJ.
Import QbTj.
Open Scope N_scope.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhVa start sys head s t lower op bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo:let main:=Yh guestFn_process_unchecked_system_transaction in let Inv:=YDj bs pl rows n bo arr tx log buf cell dir msg fence first floor(Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop) (F:=HostMemory.HostMemory)in let Live:=fun x:state 64 HostMemory.HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Inv s ->Ycr s ->driver_orders bs pl bo msg tx head s ->Live s ->YgDJ s bs pl rows n bo arr tx log buf address msg fence first lo -> (Inv t/\driver_orders bs pl bo msg tx head t) /\Ycr t/\Live t.
Proof.
intros main Inv Live M Base U P Root Path At Time AtHead Range Fetch Call After PL BO Pair(child&r&Fr&Lo&Gap&E' &R' &_) ((Warm&Fields) &Early)LiveS Ready.
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YgDM s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo X After LiveS Ready)as(L&hp&old&fresh&warm&Rows&Lay&Storage).
destruct(Yvx s ev Buf Arena(Copy ev E))as(H32&H64&Gas&Align&_).
pose proof(Y8i start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Ms N X Buf Arena(Ybt _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof Foot as(St&Bs&Ts&Keep&High&top&Pt&Al&Span).
pose proof(YT4 s t _ Ms Fetch(YgCv op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
pose proof Lay as(H&A&Max&BT&TF&FM&MF&FH&_).
assert(LK:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a Hit;apply Keep;left;left.
destruct Hit as[B|[T|[Msg|(item&b&len&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists item,b,len;split;[apply in_or_app;now right|auto]. }
split.
2:{ split;[exists ev,rec;exact(conj Fr(conj Lo(conj Gap St)))|].
destruct(YgDC s t ev rec bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo hp old fresh warm L Rows Lay After Dom Byte J(conj St(conj Bs(conj Ts(conj(fun a K=>Keep a(or_introl K))(proj2(proj2(proj2(proj2 Foot)))))))))as(next& (count&Result) &Floor).
exists next;split;[exists count,L;exact Result|exact Floor]. }
split.
- destruct memory_route_keys as(KT&KF&KA).
refine(Yf11 s t bs pl rows n bo arr tx log buf cell dir msg fence first floor _ hp top old fresh warm Ms Pair Lay Pt Al Span Bs Ts _ _ Dom Byte(fun a K=>Keep a(or_intror K))LK).
+exact(Yap _ _(proj1 accounts_key_preserved)(Yz,s)(proj1 Ms)KA _ _ Call).
+intros[].
*exact(Yap _ _(proj1 system_keeps_builder_globals)(Yz,s)(proj1 Ms)KT _ _ Call).
*exact(Yap _ _(proj1 system_account_index_name)(Yz,s)(proj1 Ms)KF _ _ Call).
- pose proof(w2n_lt hp);split.
+split.
*apply(Yr2 s t msg ltac:(lia));[intros a K;apply LK;right;right;now left|exact Warm].
*apply(Yih s t tx Fields);intros spec I;pose proof(YDe spec I).
unfold Yl;apply LK;right;left;unfold YC;rewrite Yo by lia;lia.
+intros a Hit;rewrite<-(Early a Hit);apply Keep;right.
destruct Hit as[[<-|[<-|[<-|[<-|[]]]]]|(_&Below&_)];try rewrite Yo by lia;lia.
Qed.
End Qc6I.
Module Qc6J.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI QeU Qjc QXk QbI3 QbjL QNq QzT Qui Qbr8 QbHy Qas QfX QT QU Qky Qod Qaw Qan Qaa QcV Qah QqO QaE Qgo QaU Qbn QsY QdD QQ QbM Qa9 Qbz Qff Qac Qai Qb5z Qcn QJ Qeh Qab QY QN Qkl QG QLm Qd3 Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YhVb input ctxt s0 k fb T chg(ext:bool)sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b head buf cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in fb=panLang.DecCall(strlit "av")(Comb[One;One;One;One])(strlit "stack_pop")[] (panLang.DecCall(strlit "addr")One(strlit "to_address_masked")[panLang.Var Local(strlit "av")] (panLang.DecCall(strlit "c")One(strlit "access_gas_cost")[panLang.Var Local(strlit "addr")] (panLang.Seq chg(panLang.Seq YxL(panLang.DecCall(if ext then strlit "code" else strlit "a")(YSp ext)(YxJ ext)[panLang.Var Local(strlit "addr")]T))))) ->Yeh(effect_function YcP 3)T=true -> (Yeh(effect_function YcP 2)chg=true/\ keeps_local(strlit "addr")chg=true/\keeps_local(strlit "c")chg=true) ->reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yal bs tx ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->let Rows:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in(ext=true ->forall en z v aa ak,reached main sys(YCm ext)en ->YZ en ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(YCm ext,en)=(Some(panSem.Return v),z) ->Rows en ->Ya7 z ev rec/\Rows z) ->Rows h ->Rows t.
Proof.
intros D start main builder Shape Ct Ch Sys At Time Order Bh Sponge U P Run Good Low Before After SP Nib OriginHead PL O BA DirLow Rows Code Init.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaL _ _ _ N)as((Fr&_&_) &_).
rewrite Shape in Root,Run.
pose proof Run as Run0.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 h)as S0 end.
assert(Frame:forall x y,Yj y=Yj x ->Rows x ->Rows y)by exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
assert(Operand:forall x y,mapped x ->YlS x y ->Rows x ->Rows y).
{ intros x y Mx(G&Dom&Byte&Words).
apply(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte);[intros;now rewrite G|now rewrite G|exact Words]. }
assert(Stack:forall stmt x y fuel o,Yeh(effect_function YcP fuel)stmt=true ->mapped x ->Ya7 x ev rec ->evaluate(stmt,x)=(o,y) ->YaZ o ->Rows x ->Rows y).
{ intros stmt x y fuel o Check Mx St Call Flow.
destruct(Yub stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
exact(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I))) (YeuU stmt x y fuel o Check Mx Call Flow)Words). }
destruct(YfeZ _ h h t h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ r Ms S0 Bh Run Good)as[(_& (_&Done) &_)|(u1&l1&_&S1&M1&B1& (_&Keep1) &_&_&R1&F1)];[exact(Operand h t Ms Done Init)|apply(Frame l1 t F1)].
pose proof(Operand h u1 Ms Keep1 Init)as Rows1.
destruct(Yfec _ h u1 l1 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S1 B1 R1 Good)as(u2&l2&S2&M2&B2& (_&Keep2) &_&A2&_&R2&F2);apply(Frame l2 l1 F2).
pose proof(Operand u1 u2 M1 Keep2 Rows1)as Rows2.
destruct(Yfea _ h u2 l2 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b _ _ _ _ r Ms S2 B2 R2 Good)as[(_& (_&Done) &_)|(u3&l3&c&S3&M3&B3& (_&Keep3) &_&Loc3&R3&F3)];[exact(Operand u2 l2 M2 Done Rows2)|apply(Frame l3 l2 F3)].
pose proof(Operand u2 u3 M2 Keep3 Rows2)as Rows3.
assert(A3:Ya u3(strlit "addr")(ev+n2w 240)%w).
{ unfold Ya in*;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;discriminate|exact A2]. }
assert(C3:Ya u3(strlit "c")c)by(unfold Ya;rewrite Loc3,FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|exfalso;exact(Ne eq_refl)]).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ exact(Stack chg u3 l3 2%nat _ Cc M3(proj1 LF3)E Lf Rows3). }
pose proof(Stack chg u3 u4 2%nat _ Cc M3(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(Yue u3 u4 h root stack ev rec tail l bs tx msg fence first chg 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrN chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytm chg u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeN _(chg,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "c")c)by(unfold Ya in*;rewrite(YeN _(chg,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YWC u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YxL u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya8 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YJF start u4 lower(strlit "c")M0(Yac _ _ _ D)U P WarmSite ltac:(lia))as Arena.
destruct(YMp u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "c")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&_&Keep5&aa&ak&B5).
pose proof(Yh4m u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b c(strlit "c")head buf cell dir floor packet stop M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before DirLow ltac:(lia)ltac:(lia)Rows4)as Rows5.
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
destruct(Yiz _ h u5 l3 _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(YxJ ext)=Some([(strlit "addr",One)],(YCm ext,YSp ext)))by(destruct ext;vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&last&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(YxJ ext)=true)by(destruct ext;vm_compute;reflexivity).
exact(Yis(YxJ ext)Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
apply(Frame last l3 Ft).
pose proof(Yj0 u5 en h root stack ev rec tail l bs tx msg fence first N eq_refl I5)as Ien.
destruct(Yfq en ev rec(proj1(proj1 Ien)))as(sp&Spen&SpLo&SpRec).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
pose proof(Ygq h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl B5)as Ben.
assert(Site:reached main sys(YCm ext)en).
{ eapply reached_trans;[exact At|rewrite Shape;exact In]. }
assert(RowsE:Rows en)by exact(Frame u5 en eq_refl Rows5).
assert(HZ:Ya7 z ev rec/\Rows z).
{ destruct ext.
- exact(Code eq_refl en z v aa ak Site Arena5 Ben Kaddr Body RowsE).
- assert(Key:Yem en bs tx(ev+n2w 240)%w)by(left;auto).
destruct(Ygr en bs tx _(Yd1 u5 en _ _ eq_refl Idx5)Key)as(Kp&Kb).
pose proof(YPL input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(QY.reached_trans _ _ _ _ _ _ Root In)U P Body ltac:(lia)N Ien(proj1(proj2(proj1(proj2(proj2 Ben)))))Sponge _ Kp Kb Kaddr Spen SpLo SpRec)as Iz.
split;[exact(proj1(proj1(proj1 Iz)))|].
exact(YgqA input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ v D M0 Sys Site U P RowsE PL Before ltac:(lia)O BA DirLow SP Nib OriginHead Kp Kb Kaddr Body ltac:(lia)). }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u6:=st)in*end.
exact(Stack T u6 last 3%nat r Ct(path_mapped _ _ _ _ Ms Next) (YiI z u6 ev rec eq_refl(proj1 HZ))Tail Lf(Frame z u6 eq_refl(proj2 HZ))).
Qed.
End Qc6J.
Module Qc6K.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI Qxx Qjc QbNO QbI2 QbjL QzT Qui Qas QT QU QbI0 QbI1 Qan Qaa Qah QaE Qgo QtD QQ QbM Qa9 Qbz Qac Qai Qcn QJ QaV Qeh QgT Qab QY QaK QN QG Qay Qak Qd3 Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YhVc input ctxt s0 k sys ex ef v lower head buf cell dir floor packet stop bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock ef ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G ex ->Yam ex bs pl rows n bo arr tx log builder msg fence first ->Ygb ex tx(YD bs) ->Yb2 ex bs tx ->Yal bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->G ef.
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
destruct(Yiz _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:Yb2 en bs tx)by exact(Yd1 ex en _ _ eq_refl Idx).
assert(Key:Yem en bs tx target)by(left;exact(conj High Fit)).
destruct(Ygr en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya8 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
assert(VisitEn:reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_get_account)en).
{ exact(QY.reached_trans _ _ _ _ _ _ Visit ltac:(rewrite Sh;exact In)). }
pose proof(YgqA input ctxt s0 k lower sys head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first target v1 D M0 Sys VisitEn U P(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ex en eq_refl Prefix)PL Before ltac:(lia)O BA Low SP Nib OriginHead Kp Kb Kaddr Body ltac:(lia))as CacheZ.
destruct(Yfen input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D(QY.reached_trans _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(YjJ ex en _ _ eq_refl C)Idxen Order Kaddr High Fit Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:Ygb u1 tx(YD bs))by exact(YjJ z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last1 ef Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yiz _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(exists[(strlit "code_hash",One);(strlit "addr",One)];vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycs u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:Ygb en2 tx(YD bs))by exact(YjJ u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YPJ input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(Yfvz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en2 z2 v2(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z en2 eq_refl CacheZ)C2 PL(proj1 Order)Gap ltac:(lia)O BA Low Me2 Sk Body2)as Cache2.
apply(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last2 last1 Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yj last2=Yj u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u2 last2 Final(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z2 u2 eq_refl Cache2)).
Qed.
Theorem YhVd input ctxt s0 k sys en z v lower o root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->YZ en ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b en ->Ya en(strlit "addr")(ev+n2w 240)%w ->evaluate(Yh guestFn_ext_code_of,en)=(Some(panSem.Return v),z) ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->G en ->Ya7 z ev rec/\G z.
Proof.
intros D start builder G main Sys Site U P Time Sponge Order Arena B Key Run Gap After SP Nib OriginHead PL O BA Low Rows.
pose proof B as(N&_&_& (R&Cache&Idx) &_).
destruct(YaL _ _ _ N)as((Fr&_) &_).
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
split.
- destruct(Yfew input ctxt s0 k sys en z(ev+n2w 240)%w v lower o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D Sys Site U P Time Sponge Order Arena B Key Hi Fit Run)as(aa&ak&_&_& (Stack&_) &_);exact Stack.
- pose proof(YaP _ _ _ _ Site)as Ck;rewrite Run in Ck.
exact(YhVc input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first(ev+n2w 240)%w D Sys Site U P(N.le_trans _ _ _ Time Ck)Sponge Gap After SP Nib OriginHead PL O BA Low Rows R Cache Idx Order Key Hi Fit Run).
Qed.
End Qc6K.
Module Qc6L.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeU Qjc QzT Qb2 QfX Qag QiH QQP Qao QbE Qzn QaE Qbn QQ Qbz Qff QhK Qb5z Qcn QJ QsB QN QG QLm Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Example expand_catalog_frame:List.Forall YdFZ(Yag true::Yjb).
Proof. repeat(apply Forall_cons;[unfold YdFZ;split;vm_compute;reflexivity|]);constructor. Qed.
Lemma YhVe {F}(start x t o:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args ls rt rv head buf cell dir floor packet stop:let site:=panLang.Call(Some(None,None))(strlit "extend_memory")args in panSem.code start=Yi ->reached QG.entry_call start site x ->mapped x ->Yck o root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yae x ev ->YZ x ->QJ.entry_call x(strlit "extend_memory")args Ydc ls rt ->evaluate(Ydc,set_locals ls(dec_clock x))=(Some(panSem.Return rv),t) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t.
Proof.
intros site Cs Root M(N& (Xx&Res&Ox) & (_&Links) &Handles)Bf Ba Enter Body.
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Ydc u).
{ eapply reached_child;[exact Root|econstructor;exact Enter]. }
pose proof(proj1 Xx)as Sx.
destruct(YsH start u Cs Hit)as(amount&Arg&Small).
destruct(Yqp u t ev rec amount rv M Fe Gap Ba Bf Sx Arg Small Body)as(Sz&_&_&Keys&Hz&Low).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(Keep:forall key,List.In key(Yag true::Yjb) ->FLOOKUP(globals t)key=FLOOKUP(globals x)key).
{ intros key I;destruct(proj1(Forall_forall _ _)expand_catalog_frame key I)as(Closed&Ok).
exact(Yap key YdFT Closed(Ydc,u) (proj1 M)Ok _ t Body). }
intros _ _.
exact(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x t M Dom Be(fun key I=>Keep key(or_intror I))(Keep _(or_introl eq_refl))Low).
Qed.
Lemma YhVf {F}(head:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop stmt x y ev rec fuel o:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in Yeh(effect_function YcP fuel)stmt=true ->mapped x ->YH ev ->Ya7 x ev rec ->evaluate(stmt,x)=(o,y) ->YaZ o ->G x ->G y.
Proof.
intros G Check Mx Fr St Call Flow.
destruct(Yub stmt x y ev rec fuel o Check Mx Fr St Call Flow)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
exact(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dom Byte(fun k I=>Keys k(in_or_app _ _ _(or_intror I))) (YeuU stmt x y fuel o Check Mx Call Flow)Words).
Qed.
End Qc6L.
Module Qc6M.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QeU Qjc QbI3 QbNO Qc6L QXU QbI4 QtO QLz QzT Qui Qbr8 QbHy Qsa Qas QfX QZ QU Qaw Qem QcV QbE Qah QqO QaE QaU Qbn QsY QdD QQ QbM Qbz Qff Qac Qai QJ Qab Qaj Qbk QY QN QG Qar.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YhVg input ctxt s0 k q h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b head buf cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start(copy_prefix q)h ->Yae h ev ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=floor ->w2n log<=w2n arr+128 ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h ->evaluate(copy_prefix q,h)=(r,t) ->Yah r ->lower<=clock t ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\(YdK h ev ->Yik h t ev rec) \/YA4(copy_prefix q)h ev(strlit "warm_after_charge") /\ (exists u last aa ak,reached(copy_prefix q)h q u/\mapped u/\Yae u ev/\YZ u/\ Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u/\(YdK h ev ->Yik h u ev rec) /\ Ya u(strlit "addr")(ev+n2w 240)%w/\evaluate(q,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start builder Root Buf Bh U P Before After DirLo ArrLo Rows Run0 Good Low.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Root)as Ms.
pose proof Bh as(N&_).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
unfold copy_prefix in Run0,Root.
assert(Gh:YdK h ev ->Yik h h ev rec)by(intro Al;exact(conj(conj(proj1(proj1(proj1(proj2 Bh))))Al)(N.le_refl _))).
destruct(Yfez h t _ r root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Ms Buf Bh Run0 Good)as[(Done& (K&H) &_)|(u3&l3&c&S3&M3&Buf3&B3& (K3&H3) &A3&C3&R3&F3)].
{ left;split;[exact Done|];split;[exact(YPv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h t Ms H Rows)|intro Al;exact(YqF h h t ev rec(Gh Al) (proj1(proj1(proj1(proj2 Done))))K)]. }
pose proof(YPv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h u3 Ms H3 Rows)as Rows3.
assert(G3:YdK h ev ->Yik h u3 ev rec)by(intro Al;exact(YqF h h u3 ev rec(Gh Al) (proj1(proj1(proj1(proj2 B3))))K3)).
assert(Fee:Yeh(effect_function Yt5 2)Yfb=true)by(vm_compute;reflexivity).
assert(Ch:Yeh(effect_function YcP 2)Yfb=true/\ keeps_local(strlit "addr")Yfb=true/\keeps_local(strlit "acc")Yfb=true)by(vm_compute;repeat split;reflexivity).
pose proof B3 as(_&I3&LF3&LH3).
destruct Ch as(Cc&Ka&Kc).
destruct(YlH _ h u3 l3 _ _ r S3 R3)as[(o&E& ->)|(u4&E&S4&R4)].
{ left;split.
2:{ split.
{ exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop l3 t F3(YhVf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Yfb u3 l3 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Lf Rows3)). }
intro Al;apply(YnH h l3 t ev rec(f_equal(@Yx _)F3)).
exact(YHr h u3 l3 ev rec(G3 Al)(YEA Yfb u3 l3 ev rec 2 _ Fee M3 Fr Gap(proj1(G3 Al))E Lf)). }
apply(Ygq h l3 t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b F3);exact(YPo h u3 l3 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Yfb 2 _ Cc M3 B3 E Lf). }
pose proof(YhVf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Yfb u3 u4 ev rec 2 _ Cc M3 Fr(proj1 LF3)E Logic.I Rows3)as Rows4.
pose proof(Yue u3 u4 h root stack ev rec tail l bs tx msg fence first Yfb 2 None Cc M3 N I3 E Logic.I)as I4.
pose proof(YrN Yfb u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first Cc M3 Fr(conj(proj1 LF3)LH3)E Logic.I)as IS4.
pose proof(Ytm Yfb u3 u4 ev rec 2 None bs pl rows n bo arr tx log builder msg fence first a b Cc M3 Fr LF3 E Logic.I)as LF4.
pose proof(path_mapped _ _ _ _ Ms S4)as M4.
assert(A4:Ya u4(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite(YeN _(Yfb,u3)Ka None u4 E(or_introl eq_refl));exact A3).
assert(C4:Ya u4(strlit "acc")c)by(unfold Ya in*;rewrite(YeN _(Yfb,u3)Kc None u4 E(or_introl eq_refl));exact C3).
destruct(YlH _ h u4 l3 _ _ r S4 R4)as[(o&E5& ->)|(u5&E5&S5&R5)].
{ exfalso;exact(YffM u4 l3 o M4 E5 Good). }
assert(WarmSite:reached QG.entry_call start YGD u4).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S4)|apply seq_left_run]. }
pose proof(Ya8 _ _ _ _ _ _ _ _ S4 Run0 R4)as T4.
pose proof(evaluate_clock _ _ _ _ R4)as Ck.
pose proof(YJF start u4 lower(strlit "acc")M0(Yac _ _ _ D)U P WarmSite ltac:(lia))as Arena.
pose proof(Yh4m u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b c(strlit "acc")head buf cell dir floor packet stop M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5 Before DirLo ArrLo ltac:(lia)Rows4)as Rows5.
destruct(YMp u4 u5 h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b c(strlit "acc")Arena M4(conj N(conj I4(conj LF4(proj2 IS4))))A4 C4 E5)as(Loc5&Arena5&High5&Keep5&aa&ak&B5).
pose proof B5 as(_&I5& (_&RM5&_) & ((_&_&Idx5) &_)).
pose proof(path_mapped _ _ _ _ Ms S5)as M5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya in*;rewrite Loc5;exact A4).
pose proof(proj2(Ys7 Yfb u3 u4 ev rec 2 None Cc M3 Fr(conj(proj1 LF3)Buf3)E Logic.I))as Buf4.
right;split.
{ destruct(Ydi u4 u5 None _ _ E5)as(p&ls&rt&rv&z&Entry&Body&Eq&_).
exists YGD,u4,[(panLang.Var Local(strlit "addr"));(panLang.Var Local(strlit "acc"))],p,ls,rt,rv,z.
split;[eapply reached_child;[exact S4|apply seq_left_run]|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;unfold Yl;rewrite<-(f_equal(@memory 64 _)Eq:memory u5=memory z);apply High5;intuition lia. }
exists u5,l3,aa,ak;split;[exact S5|split;[exact M5|split;[exact(Keep5 Buf4)|split;[exact Arena5|split;[exact B5|]]]]].
split;[exact Rows5|].
split;[|exact(conj A5(conj R5 F3))].
intro Al;refine(YqF h u4 u5 ev rec _(proj1(proj1 I5))ltac:(intros i I;apply High5;lia)).
exact(YHr h u3 u4 ev rec(G3 Al)(YEA Yfb u3 u4 ev rec 2 None Fee M3 Fr Gap(proj1(G3 Al))E Logic.I)).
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
Import QeU Qjc QbI3 QbNO Qc6L QXU Q8L QbWQ QNq QzT Qq0 QbDP QfX QT Ql8 QbIA QbE QaE QaU Qbn QjZ QQ Qbz Qff Qac Qcn Qaq QJ QbD Qaj QN Qkl QdS Qak.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Lemma YhVh {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt r:panSem.code x=Yi ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yae x ev ->copy_span x ev args ->QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yah r ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b z/\Yae z ev/\YlS x z.
Proof.
intros Cy(N&J&LF&LH)Buf Span En Body Flow.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yak _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yk6 _(YkF 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body). }
destruct(YfNg x z args p ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a b Cy Fr En Span LF Buf Body)as(Lz&Bz).
destruct(YfNz x z args p ls rt rv ev Cy En Span Buf Body)as(G&W).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
destruct(Buf)as(fp&Fp&Base&Len&Cap).
destruct(Yfq x ev rec(proj1(proj1 J)))as(sp&Top&_&Bound).
destruct(proj1 LF)as(_&_&_&base&ht&cap&fp0&top&_&_&_&_&_&_&_&T&Fp0&_&Le&_).
rewrite T in Top;injection Top as<-;rewrite Fp0 in Fp;injection Fp as<-.
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory x addr)by(intros;apply W;left;lia).
assert(High:forall addr,w2n rec<=w2n addr ->memory z addr=memory x addr)by(intros;apply W;right;lia).
split.
2:{ split;[exact Bz|].
exact(conj G(conj D(conj B Low))). }
split;[exact N|split;[exact(YffP x z h root stack ev rec tail l bs tx msg fence first N J G D B Low High)|split;[exact Lz|]]].
apply(YUp x z bs pl rows n bo arr tx log builder msg fence first LH);[intros;rewrite G;reflexivity|exact D|exact B|exact Low].
Qed.
Local Lemma YhVi {F}(x y z:state 64 F):YlS x y ->YlS y z ->YlS x z.
Proof.
intros(G&D&B&W) (G' &D' &B' &W').
exact(conj(eq_trans G' G)(conj(eq_trans D' D)(conj(eq_trans B' B)(fun a U=>eq_trans(W' a U)(W a U))))).
Qed.
Lemma YhVj {F}(x z h:state 64 F)root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b r head buf cell dir floor packet stop:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x ->mapped x ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b x ->Yae x ev -> (forall site args u,reached copy_guard x site u ->YN site(strlit "buffer_read")args ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u ->Yae u ev ->copy_span u ev args) ->evaluate(YAf,x)=(r,z) ->Yah r ->Ya7 z ev rec/\Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z.
Proof.
intros Before After Rows M B Buf Span Run Good.
assert(Lf:YaZ r)by(destruct r as[o|];[exact Good|contradiction]).
set(P:=fun u:state 64 F=>Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b u/\Yae u ev/\YlS x u).
assert(Move:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t).
{ intros s t E D H(I&Fp&G).
split;[exact(Y7j h s t root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b E D H I)|].
split;[exact(Yee s t ev E Fp)|].
apply(YhVi x s t G);exact(conj(f_equal snd E)(conj D(conj H(fun a _=>f_equal(fun m=>m a)(f_equal fst E:memory t=memory s))))). }
set(Allow:=fun f=>bool_decide(f=strlit "buffer_read")).
assert(Check:Yeh Allow copy_guard=true)by(vm_compute;reflexivity).
assert(Calls:forall site f args,Allow f=true ->YN site f args ->YcR copy_guard x P site f args).
{ intros site f args A Here u p ls rt o y At(I&Fp&K)Entry Body Flow.
unfold Allow in A;apply bool_decide_spec in A;subst f.
destruct(YhVh u y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b args p ls rt o(proj1(path_mapped _ _ _ _ M At))I Fp(Span site args u At Here I Fp)Entry Body Flow)as(By&Fy&Cells).
exact(conj By(conj Fy(YhVi x u y K Cells))). }
pose proof(Yvj copy_guard x P Move Allow Calls M copy_guard Check x)as Guard.
assert(Id:YlS x x)by(repeat split;reflexivity).
destruct(YlH _ x x z copy_guard copy_pc r(reached_root _ _)Run)as[(o&E& ->)|(y&E&S&R)].
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Id))E Lf)as(I&_&K);exact(conj(proj1(proj1(proj2(proj2 I))))(YPv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z M K Rows)).
- destruct(Guard _ _(reached_root _ _)(conj B(conj Buf Id))E Logic.I)as(I&_&K).
destruct(YaL _ _ _(proj1 B))as((Fr&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M S)as My.
pose proof(proj1(proj1(proj2(proj2 I))))as St.
assert(CheckPC:Yeh(effect_function YcP 3)copy_pc=true)by(vm_compute;reflexivity).
split.
+exact(proj1(proj1(proj2(proj2(YPo h y z root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b copy_pc 3 r CheckPC My I R Lf))))).
+exact(YhVf head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop copy_pc y z ev rec 3 r CheckPC My Fr St R Lf(YPv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y M K Rows)).
Qed.
End Qc6N.
Module Qc6O.
Import QcY Qd1.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qjc Qc6M Qc6L QXU QbI9 QbSz QbT4 QbT5 Q8L QbWQ Qc6K QbI2 QtO QLz QzT Qui Qc6N Qas QT QU Qod QiH Qan Qem Qaa QbE Qah Qzn QaE QaU QQ Qa9 Qbz Qac Qai Qcn Qaq QJ QaV Qab Qaj Qbk QY QN QbH2 QG QdS Qay Qak Qd3 Qar Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Theorem YhVk input ctxt s0 k sys h t r lower root stack ev rec tail l bs(pl rows n bo arr:word 64)tx(log:word 64)msg fence first a b head buf cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in let fb:=Yh guestFn_op_extcodecopy in reached QG.entry_call start main sys ->reached main sys fb h ->lower<=clock(snd(evaluate(main,sys))) ->Yal bs tx ->Yae h ev ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n YG<=w2n bs ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h ->evaluate(fb,h)=(r,t) ->Yah r ->lower<=clock t ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b t/\Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop t/\(YdK h ev ->Yik h t ev rec) \/YA4 fb h ev(strlit "warm_after_charge") /\YA4 fb h ev(strlit "ext_code_of") /\ (exists u last aa ak,reached fb h YAf u/\mapped u/\Yae u ev/\YZ u/\ Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak u/\Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u/\(YdK h ev ->Yik h u ev rec) /\ evaluate(YAf,u)=(r,last) /\Yj t=Yj last).
Proof.
intros D start builder main fb Sys At Time Order Buf Bh Sponge U P Before KeyGap After SP Nib OriginHead PL O BA DirLow Rows Run Good Low.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
pose proof Bh as(N&_).
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
destruct(YhVg input ctxt s0 k Ytw h t r lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop D Root Buf Bh U P Before After DirLow ltac:(lia)Rows Run Good Low)as[Done|(Warm&x&last&a1&b1&S&M&Bf&Ba&Bx&RowsX&Gx&Addr&Rx&F)].
{ left;exact Done. }
unfold Ytw in S,Rx.
destruct(YlH _ h x last _ _ r S Rx)as[(o&E& ->)|(u5&E&S5&R5)].
{ exfalso;exact(YgDS x last o M E Good). }
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Hit:reached QG.entry_call start YyF x).
{ eapply reached_child;[exact(reached_trans _ _ _ _ _ _ Root S)|apply seq_left_run]. }
destruct(Ydi x u5 None _ _ E)as(p&ls0&rt0&rv&y&Ent&Eval&Frame&Names).
pose proof Ent as(vs0&_&L0&_).
assert(Fn0:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydc,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn0 L0)as ->.
pose proof(YhVe start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv head buf cell dir floor packet stop C Hit M Bx Bf Ba Ent Eval Before After RowsX)as RowsY.
destruct(Y3m start x y h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 _ ls0 rt0 rv C Hit M Bx Bf Ba Ent Eval)as(By&Bfy&Bay).
pose proof(Ygq h y u5 root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 Frame By)as B5.
assert(Arena5:YZ u5)by(unfold YZ,YaI in*;rewrite(f_equal(@globals 64 _)Frame:globals u5=globals y);exact Bay).
pose proof(Yee y u5 ev(f_equal(@Yx _)Frame)Bfy)as Buf5.
assert(A5:Ya u5(strlit "addr")(ev+n2w 240)%w)by(unfold Ya;rewrite Names;exact Addr).
assert(Ms:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)S5)as M5.
destruct(Yiz _ h u5 last _ _ _ _ _ r S5 R5 Good)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in A5;rewrite A5 in Av;injection Av as<-.
assert(Lg:=L);rewrite(proj1 M5)in Lg.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M5),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct Cases as[(v& -> &Next&fin&Tail&Ft)|(tag&ex& -> & -> &Ft)].
2:{ change(tag=strlit "EvmErr")in Fl0;subst tag;exfalso.
assert(Dn:YpA(strlit "ext_code_of")=true)by(vm_compute;reflexivity).
exact(Yis(strlit "ext_code_of")Dn _ _ _ _ Lg en z ex(proj1 M5)Body). }
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:w2n(ev+n2w 240)%w=w2n ev+240)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Hi:w2n Yy<=w2n(ev+n2w 240)%w)by(rewrite Off;change(w2n Yy)with scratchStart;lia).
assert(Fit:w2n(ev+n2w 240)%w+20<=dimword 64)by(rewrite Off;change(dimword 64)with 18446744073709551616;lia).
assert(Kaddr:Ya en(strlit "addr")(ev+n2w 240)%w)by exact eq_refl.
pose proof(Ygq h u5 en root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 eq_refl B5)as Ben.
pose proof Ben as(_&_&_& (RM&CodeCache&Idx) &_).
pose proof(reached_trans _ _ _ _ _ _ At In)as CodeSite.
pose proof(YaP _ _ _ _ CodeSite)as Ct;rewrite Body in Ct.
pose proof(YhVc input ctxt s0 k sys en z v lower head buf cell dir floor packet stop bs pl rows n bo arr tx log msg fence first(ev+n2w 240)%w D Sys CodeSite U P(N.le_trans _ _ _ Time Ct)Sponge KeyGap After SP Nib OriginHead PL O BA DirLow(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y en Frame RowsY)RM CodeCache Idx Order Kaddr Hi Fit Body)as RowsZ.
destruct(Yfev input ctxt s0 k sys en z(ev+n2w 240)%w v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a1 b1 D Sys(reached_trans _ _ _ _ _ _ At In)U P Time Sponge Order Arena5 Ben Kaddr Hi Fit Body)as(Az&Keep&aa&ak&Bz).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in*end.
pose proof Ben as(_&_& ((_&_&_&Stack) &_) &Ix&_).
destruct(Yfd3 input ctxt s0 k sys en en z(ev+n2w 240)%w v ev lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ At In) (reached_root _ _)U P Time Sponge Ix Order Kaddr(or_introl(conj Hi Fit))Stack Fr Body)as(Cells&_).
right;split;[exact Warm|split].
{ eexists;exists u5,[(panLang.Var Local(strlit "addr"))],(Yh guestFn_ext_code_of);eexists;exists rt,v,z.
split;[exact S5|split;[split;reflexivity|split;[exact Entry|split;[exact Body|]]]].
intros i Cases;exact(Cells i ltac:(intuition lia)). }
assert(Gu:YdK h ev ->Yik h u ev rec).
{ intro Al.
set(dx:=set_locals ls0(dec_clock x))in*.
assert(Inside:reached QG.entry_call start Ydc dx).
{ eapply reached_child;[exact Hit|econstructor;exact Ent]. }
destruct(YsH start dx C Inside)as(amount&Arg&Small).
pose proof(Y12 start h ev rec Ms Fr Gap dx y amount rv Inside M(Gx Al) (proj1(proj1(proj1(proj2 Bx))))Bf Ba Arg Small Eval)as Gy.
pose proof(YnH h y u5 ev rec(f_equal(@Yx _)Frame)Gy)as G5.
refine(YqF h u5 u ev rec G5(proj1(proj1(proj1(proj2 Bz))))_).
intros i I;exact(Cells i ltac:(lia)). }
exists u,fin,aa,ak;split;[exact Next|split;[exact(path_mapped _ _ _ _(path_mapped _ _ _ _ Ms Root)Next)|]].
split;[exact(Keep Buf5)|split;[exact Az|split;[exact(Ygq h z u root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak eq_refl Bz)|exact(conj(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z u eq_refl RowsZ)(conj Gu(conj Tail(eq_trans F Ft))))]]].
Qed.
Theorem YhVl input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in Yer h ->Yae h ev ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_extcodecopy)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h ->w2n bs+80<=w2n log ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n bs ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop h ->evaluate(Yh guestFn_op_extcodecopy,h)=(r,y) ->Yah r ->Ya7 y ev rec/\Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop y.
Proof.
intros D start builder main Ready Bh Sys Site U V Time Floor Order Live Before KeyGap After SP Nib OriginHead PL O BA DirLow Rows Run Good.
pose proof Live as(N&J&_).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Site)as H;rewrite Run in H;exact(N.le_trans _ _ _ Time H). }
destruct(YhVk input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop D Sys Site Time Order Bh Live Floor U V Before KeyGap After SP Nib OriginHead PL O BA DirLow Rows Run Good Ty)as[(Done&Saved&K)|(Warm&Code&u&last&aa&ak&Su&Mu&Bu&Au&Iu&Cu&G&Tail&Frame)].
- exact(conj(proj1(proj1(proj2(proj2 Done))))Saved).
- assert(Span:forall site args v,reached copy_guard u site v ->YN site(strlit "buffer_read")args ->Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak v ->Yae v ev ->copy_span v ev args).
{ intros site args v Here AtCall _ Bv.
exact(Y9J h ev rec Ms Fr Gap(proj1(proj1 J))Bh Ready h eq_refl(YgDy h ev(proj1 Ms)Warm Code)u Su site args v Here AtCall Bv). }
destruct(YhVj u last h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak r head buf cell dir floor packet stop Before After Cu Mu Iu Bu Span Tail Good)as(St&Cl).
exact(conj(YiI last y ev rec(f_equal(@Yx _)Frame)St)(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop last y Frame Cl)).
Qed.
End Qc6O.
Module Qc6P.
Import Qno Qab.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjc QbW0 Qc6J QbI3 Qnd Qc6K QzT Qui QbNE QbSy QbVy QFj Qas QT Qky QVM Qan QzJ Qvx QaF QaG Qzy QaE Qos QQ QaH Qac Qai Qb5 Qcn QJ QaV QY QN QG Qay Qd3.
Import Qc6O QbWR BBCopy Qaj QdS.
Import QbTj.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhVm input ctxt s0 k op lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YD bs)+64<=w2n log ->(op=49 \/op=63 \/op=59 \/op=60) ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->G s ->Live s ->G t/\Ycr t/\Live t.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low KeyGap Kind Fetch Call Before(prior& (rn&items&State) &Floor).
pose proof(Yka input ctxt s0 k sys driver head D Sys Path)as OriginHead.
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Sys Path At Time AtHead)as(_&Ready&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Hit.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
pose proof(proj1(proj1 Before))as(hp&os&fs&ws&H&A&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
assert(Keep:forall x y,YVo x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->G x ->G y).
{ intros x y[Eq|(Mx&Dm&Byte&Keys&Idx)]Words Gx.
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Eq Gx).
- exact(Yv2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Dm Byte Keys Idx Words Gx). }
assert(Result:YbL t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items/\G t/\Ya7 t ev rec).
2:{ destruct Result as((next& (count&End) &Bound) &Gt&StT).
split;[exact Gt|split;[exists ev,rec;auto|exists next;split;[exists count,items;exact End|exact Bound]]]. }
refine(YfvQ G Keep main sys s t ev rec op bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ltac:(destruct Kind as[->|[->|[->| ->]]];cbn;auto 8)Hit Fetch Ms Fr Gap Lo B After _ Call).
intros h y out Visit Eq Run Good.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Before)as Gh.
pose proof(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items B After Eq(ex_intro _ prior(conj(ex_intro _ rn State)Floor)))as Rh.
pose proof(Yj0 s h h root stack ev rec tail l bs tx msg fence first N Eq(conj X(conj C(fun addr _=>f_equal(fun st:state 64 HostMemory=>memory st addr)(eq_sym Eq)))))as J.
pose proof(Ygq s s h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b Eq(conj N(conj(conj X(conj C(fun _ _=>eq_refl)))(conj(conj St L)Ix))))as(_&_&LF&Ih).
assert(Bh:Yck h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b h)by exact(conj N(conj J(conj LF Ih))).
assert(Ty:lower<=clock y).
{ pose proof(YaP _ _ _ _ Visit)as Ht;rewrite Run in Ht;exact(N.le_trans _ _ _ Time Ht). }
assert(BaseS:w2n YG<=w2n bs)by lia.
destruct Kind as[->|[->|[->| ->]]].
- destruct(Yfey input ctxt s0 k _ YBy Yj4 false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_balance_shape(proj1 account_tails_checked)YzO Sys Visit Time Order Bh BaseS U P Run Good Ty)as(aa&ak&_&_&Ly&_).
split.
+exact(YgKL input ctxt s0 k _ YBy Yj4 false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first(n2w 0)address lo items D op_balance_shape(proj1 account_tails_checked)YzO Sys Visit Time Order Bh BaseS U P Run Good Ty B After ltac:(discriminate)Rh).
+split;[|exact(proj1 Ly)].
exact(YhVb input ctxt s0 k _ YBy Yj4 false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop D op_balance_shape(proj1 account_tails_checked)YzO Sys Visit Time Order Bh BaseS U P Run Good Ty B After Sponge Nib OriginHead PL O BA Low ltac:(discriminate)Gh).
- destruct(Yfey input ctxt s0 k _ hash_tail Yj4 false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodehash_shape(proj2 account_tails_checked)YzO Sys Visit Time Order Bh BaseS U P Run Good Ty)as(aa&ak&_&_&Ly&_).
split.
+exact(YgKL input ctxt s0 k _ hash_tail Yj4 false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first(n2w 0)address lo items D op_extcodehash_shape(proj2 account_tails_checked)YzO Sys Visit Time Order Bh BaseS U P Run Good Ty B After ltac:(discriminate)Rh).
+split;[|exact(proj1 Ly)].
exact(YhVb input ctxt s0 k _ hash_tail Yj4 false sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop D op_extcodehash_shape(proj2 account_tails_checked)YzO Sys Visit Time Order Bh BaseS U P Run Good Ty B After Sponge Nib OriginHead PL O BA Low ltac:(discriminate)Gh).
- destruct(Yfey input ctxt s0 k _ size_tail YAt true sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Visit Time Order Bh BaseS U P Run Good Ty)as(aa&ak&_&_&Ly&_).
split.
+refine(YgKL input ctxt s0 k _ size_tail YAt true sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first(n2w 0)address lo items D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Visit Time Order Bh BaseS U P Run Good Ty B After _ Rh).
intros _ en z v aa' ak' SiteE Arena Ben Addr Body Rows.
exact(YgKI input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa' ak' first(n2w 0)address lo items D Sys SiteE U P Time BaseS Order Arena Ben Addr Body KeyGap After Rows).
+split;[|exact(proj1 Ly)].
refine(YhVb input ctxt s0 k _ size_tail YAt true sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop D op_extcodesize_shape(proj1 size_checks)(proj2 size_checks)Sys Visit Time Order Bh BaseS U P Run Good Ty B After Sponge Nib OriginHead PL O BA Low _ Gh).
intros _ en z v aa' ak' SiteE Arena Ben Addr Body Cat.
exact(YhVd input ctxt s0 k sys en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log msg fence first aa' ak' head buf cell dir floor packet stop D Sys SiteE U P Time BaseS Order Arena Ben Addr Body KeyGap After Sponge Nib OriginHead PL O BA Low Cat).
- change(reached main sys(Yh guestFn_op_extcodecopy)h)in Visit.
change(evaluate(Yh guestFn_op_extcodecopy,h)=(out,y))in Run.
pose proof(Yee s h ev(f_equal(@Yx _)Eq)Buf)as Buffer.
assert(Copy:Yer h).
{ intros active Aev;change(Yzt(memory(Yj h))active=true);rewrite Eq.
apply Ready;change(YF(Yj s)active);rewrite<-Eq;exact Aev. }
destruct(YgLA input ctxt s0 k sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first a b first(n2w 0)address lo items D Copy Buffer Sys Visit U P Time BaseS Order Bh B KeyGap After Rh Run Good)as(Stack&Rows).
split;[exact Rows|split;[|exact Stack]].
exact(proj2(YhVl input ctxt s0 k sys h y out lower root stack ev rec tail l bs pl rows n bo arr tx log msg fence first a b head buf cell dir floor packet stop D Copy Buffer Sys Visit U P Time BaseS Order Bh B KeyGap After Sponge Nib OriginHead PL O BA Low Gh Run Good)).
Qed.
End Qc6P.
Module Qc6Q.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qbnv Qbns QaX0 QG QJ QbX Qai QdG QdW QaC QDm Qmm Qnh QaH Qa9 Qct Qeo QfG QZ QU QaS QT Qb8 Qfv Qan QY Qab Qbnr QbG QFK Qxm.
Import QaoC.
Open Scope N_scope.
Theorem YhVn input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists beacon first ws bs lo hi,reached QG.entry_call start YaO beacon/\ reached YaO beacon(Yh guestFn_process_unchecked_system_transaction)first/\Yj first=Yj beacon/\ (first=sys \/Y3b Yk7 beacon Yon first sys) /\ Ydsm lo hi/\Ya6 start ws/\ forall selected,reached YaO beacon(Yh guestFn_process_unchecked_system_transaction)selected ->Yj selected=Yj beacon ->forall fin ret,lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->exists en after last frame msg te tx log builder pl rows n bo arr item fence head,reached(Yh guestFn_process_unchecked_system_transaction)selected Yco en/\ reached Yco en YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord frame)),last) /\ Ya after(strlit "child")frame/\Ya after(strlit "msg")msg/\ opened_child_layout after frame/\YmY after frame/\ Yl after frame 112=panSem.Word msg/\Yhv after msg te/\ Yc8 after bs pl rows n bo arr tx log builder msg fence head/\ Ygt after msg bs/\Ydu after frame msg/\ Yal bs tx/\w2n YG<=w2n bs/\ Yb0 after bs ws item/\Ysk after ws bs lo hi/\ Yod start after ws lo hi.
Proof.
intros D start Site Cut Prior Saved.
destruct(Ygz2 input ctxt s0 k sys lower D Site Cut Prior Saved)as(beacon&first&bs&pl&rows&n&bo&arr&ws&item&Beacon&First&Frame&Choice&Base&Bs&Tables&KeyOrder&Workspace&Cache&Older&lo&hi&SourceLow&Forest&Registry).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspace|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(reached_trans _ _ _ _ _ _ Beacon Selected)as Reach.
assert(SelectedFrame:Yj selected=Yj first)by(now rewrite Same,Frame).
assert(BsSelected:FLOOKUP(globals selected)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal(@globals _ _)SelectedFrame:globals selected=globals first);exact Bs).
assert(SelectedTables:YGU selected bs pl rows n bo arr)by(change(YGU(Yj selected)bs pl rows n bo arr);rewrite SelectedFrame;exact Tables).
pose proof(Ygyy first selected bs ws item SelectedFrame Cache)as SelectedCache.
pose proof(Ygyz first selected ws bs lo hi SelectedFrame(proj1(proj2(proj2 Forest))))as SelectedForest.
destruct(Ygz8 input ctxt s0 k selected fin lower bs pl rows n bo arr ret ws item D Reach Prior Saved Enough Run Base BsSelected SelectedTables KeyOrder Workspace SelectedCache Older)as(en&after&last&frame&msg&te&tx&log&builder&Entry&At&Ret& (Child&Message) &Open&Packet&Link&Empty&Group&Cached& (Order&Floor) & (fence&head&Active&Inputs&Warm) &Preserve&OlderOpen).
destruct Group as(hp&old&new&Ptr&_&Limit&BsBefore&TxBefore&BsKeep&_).
assert(Alloc:YaK(w2n bs)(globals after))by(exists hp;split;[exact Ptr|lia]).
assert(Protected:Ysk after ws bs lo hi)by(exact(conj BsKeep(conj Alloc(conj(Preserve lo hi SelectedForest) (proj2(proj2(proj2 Forest))))))).
assert(RegistryAfter:Yod start after ws lo hi).
{ apply(Yd7c start first after bs ws lo hi).
- exact(Yd7Z start first selected after bs(Yd7a start first selected bs SelectedFrame)OlderOpen).
- exact Registry.
- exact(YU2 first bs ws item Cache).
- exact(proj2(proj2(proj2 Forest))).
- destruct(proj2(proj2(proj2 Workspace)))as(nib&Binding&_);now exists nib. }
exists en,after,last,frame,msg,te,tx,log,builder,pl,rows,n,bo,arr,item,fence,head.
repeat first[assumption|split].
Qed.
End Qc6Q.
Module Qc6R.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import ffi.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc6Q Qbo1 Qbnx QaWz QG QJ QaV QY Qai QdG QdW Qb8 QbX QaH Qfv QET QaM Qcd Qct Qab QT QN Qaf Qu6 Qa7 Qag QFK Qxm.
Import QaoC.
Open Scope N_scope.
Local Opaque evaluate.
Local Example child_tail_keeps_bs:keeps_key(strlit "bs")Ydx YaA=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YhVo input ctxt s0 k sys lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->lower<=clock sys ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->exists beacon first ws bs lo hi,reached QG.entry_call start YaO beacon/\ reached YaO beacon(Yh guestFn_process_unchecked_system_transaction)first/\Yj first=Yj beacon/\ (first=sys \/Y3b Yk7 beacon Yon first sys) /\ Ydsm lo hi/\Ya6 start ws/\ forall selected,reached YaO beacon(Yh guestFn_process_unchecked_system_transaction)selected ->Yj selected=Yj beacon ->forall fin ret,lower<=clock fin ->evaluate(Yh guestFn_process_unchecked_system_transaction,selected)=(Some(panSem.Return ret),fin) ->exists after last child,reached(Yh guestFn_process_unchecked_system_transaction)selected YaA after/\ evaluate(YaA,after)=(Some(panSem.Return(ValWord child)),last) /\ ((evaluate(preparation,after)=(Some(panSem.Return(ValWord child)),last) /\ exists finish,YC1 true after finish last(ValWord child)) \/exists launch launched item,reached YaA after Yce launch/\ evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched) /\ hi<=w2n ws/\w2n bs<=scratchStart/\lower<=clock launch/\ FLOOKUP(globals launch)(strlit "bs")=Some(ValWord bs) /\ Yb0 launch bs ws item/\YGW launch ws bs lo hi/\ Yod start launch ws lo hi).
Proof.
intros D start Site Cut Prior Saved.
destruct(YhVn input ctxt s0 k sys lower D Site Cut Prior Saved)as(beacon&first&ws&bs&lo&hi&Beacon&First&Frame&Choice&SourceLow&Workspaces&Opens).
exists beacon,first,ws,bs,lo,hi;split;[exact Beacon|split;[exact First|split;[exact Frame|split;[exact Choice|split;[exact SourceLow|split;[exact Workspaces|]]]]]].
intros selected Selected Same fin ret Enough Run.
pose proof(reached_trans _ _ _ _ _ _ Beacon Selected)as Reach.
destruct(Opens selected Selected Same fin ret Enough Run)as(en&after&last&child&msg&te&tx&log&builder&pl&rows&n&bo&arr&item&fence&head&Entry&At&Ret&Child&Msg&Layout&Packet&Link&Empty&Group&Inputs&Warm&Order&Floor&Cache&Forest&Registry).
pose proof(reached_trans _ _ _ _ _ _ Entry At)as Tail.
pose proof(YaP _ _ _ _ Tail)as Time;rewrite Run,Ret in Time;cbn[snd]in Time.
assert(Last:lower<=clock last)by(lia).
assert(PriorPlus:YB QG.entry_call start(lower+1))by(intros p x f args b ls sh C0 S A E B;exact(Prior p x f args b ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:YA QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
exists after,last,child;split;[exact Tail|split;[exact Ret|]].
destruct(YgzF input ctxt s0 k selected after last lower child bs pl rows n bo arr tx log builder msg te fence head ws item D Reach Tail Prior Saved ltac:(rewrite Run;exact Enough)Last Layout Link Empty Inputs Warm Group Order Floor Workspaces Cache Ret)as[Fail|(post&Prepared&Finishes&Cached&Protect&OlderPrep)].
- now left.
- right.
destruct(Yhd _ _ _ _ root_frame_launch_path _ _ _ _ _ Prepared Finishes)as(launch&launched&Path&Launch&_&RunLaunch).
assert(ReachPost:reached QG.entry_call start prepared post)by(exact(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Reach Tail)Prepared)).
assert(PostTime:lower<=clock post)by(pose proof(evaluate_clock _ _ _ _ Finishes);lia).
assert(Fence:w2n bs<=scratchStart).
{ destruct(proj1(proj2 Forest))as(hp&Heap&Fit&Limit).
change(w2n hp<=scratchStart)in Limit;lia. }
destruct(YgzB input ctxt s0 k lower post launch bs ws item D PriorPlus SavedPlus ReachPost PostTime Path Fence Cached)as(LaunchCache&Keeps&OlderLaunch).
assert(TimeLaunch:lower<=clock launch).
{ pose proof(YaP _ _ _ _ Launch)as AfterLaunch.
rewrite Ret,RunLaunch in AfterLaunch;cbn[snd]in AfterLaunch.
pose proof(evaluate_clock _ _ _ _ RunLaunch);lia. }
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(proj2(Yai _ _(proj1 block_pointer_after_init)_ _ _ _(YJ _ _ C _ _(reached_trans _ _ _ _ _ _ Reach Tail))child_tail_keeps_bs Launch))as Bs.
exists launch,launched,item;split;[exact Launch|split;[exact RunLaunch|]].
split;[exact(proj2(proj2(proj2 Forest)))|split;[exact Fence|split;[exact TimeLaunch|split;[rewrite Bs;exact(proj1 Forest)|split;[exact LaunchCache|]]]]].
split;[exact(Keeps lo hi(Protect lo hi(proj1(proj2(proj2 Forest)))))|].
apply(Yd7c start after launch bs ws lo hi).
+exact(Yd7Z start after post launch bs OlderPrep OlderLaunch).
+exact Registry.
+exact(YU2 after bs ws item Cache).
+exact(proj2(proj2(proj2 Forest))).
+destruct(proj2(proj2(proj2 Workspaces)))as(nib&Binding&_);now exists nib.
Qed.
End Qc6R.
Module Qc6S.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qc6R Qbo4 Qk7 QXB Q1U Qbo5 QaG QaC QbU Qdl Q7e QaX0 Qct QbX QaS Qb8 Qfv Qcd Qd7 QG Qaf QJ QY Qab QN QT Qai QaV QaH QFK Qxm.
Import QaoC.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhVp input ctxt s0 k lower b first fin rv after post launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->reached YaO b body first ->Yj first=Yj b ->lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->reached body first YaA after ->reached YaA after prepared post ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->reached Yce launch driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->YF launch child ->Ykt launch child ->YaW launch bs tx msg fence tab(Yaj(YS bs pl rows n bo arr tx log builder fence tab)packet stop) ->exists ws lo hi item,Ydsm lo hi/\Ya6 start ws/\ lower<=clock head/\w2n bs<=scratchStart/\ Yb0 head bs ws item/\Ysk head ws bs lo hi/\ Yod start head ws lo hi.
Proof.
intros D start Prior Saved Beacon Call Frame Time Run At Prepared Launch RunLaunch Head Drive Child Quiet Own.
pose proof(reached_trans _ _ _ _ _ _ Beacon Call)as Sys.
assert(C:code start=Yi).
{ change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D). }
pose proof(YJ _ _ C _ _ Sys)as Cfirst.
assert(Early:lower<=clock first)by(pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(YhVo input ctxt s0 k first lower D Sys Early Prior Saved)as(beacon&entry&ws&block&lo&hi&Visit&Site&InitFrame&Choice&Base&Workspace&FromEntry).
pose proof(Yfo start beacon b C Visit Beacon)as Same;subst beacon.
destruct(FromEntry first Call Frame fin rv Time Run)as(other&tailfin&frame&Other&Tail&Cases).
assert(other=after).
{ apply(YPc first other after Cfirst).
- exact(reached_trans _ _ _ _ _ _ Other(Yrl other)).
- exact(reached_trans _ _ _ _ _ _ At(Yrl after)). }
subst other.
destruct Cases as[(Raised&finish&Exit)|(original&launched&item&Orig&Returns&End&Limit&Before&Bs&Cache&Forest&Registry)].
{ destruct(YgzM after post(YJ _ _ Cfirst _ _ At)Prepared)as(mid&Normal).
congruence. }
pose proof(reached_trans _ _ _ _ _ _ At Orig)as OrigAt.
pose proof(reached_trans _ _ _ _ _ _ At Launch)as LaunchAt.
pose proof(YgzK first original launch Cfirst OrigAt LaunchAt)as Same;subst original.
pose proof Own as(hp&old&fresh&warm&Ptr&Align&Fit&BsBefore&TxBefore&Fence&Msg&Arr&Slot&_).
rewrite Bs in Slot;injection Slot as SameBlock;subst block.
assert(Active:Yc8 launch bs pl rows n bo arr tx log builder msg fence tab).
{ exact(YB8 launch bs tx msg fence tab _(YS bs pl rows n bo arr tx log builder fence tab) (fun _ _ W=>or_introl W)Own). }
assert(PriorPlus:YB QG.entry_call start(lower+1))by(intros p x f args p0 ls sh C0 S A E B;exact(Prior p x f args p0 ls sh C0 S A E ltac:(lia))).
assert(SavedPlus:YA QG.entry_call start(lower+1))by(intros tag x sp fp S B;exact(Saved tag x sp fp S ltac:(lia))).
rewrite RunLaunch in Returns;injection Returns as FrameWord ExitState.
subst frame launched.
destruct(YgzL input ctxt s0 k first launch launch launched_child lower child bs pl rows n bo arr tx log builder msg fence tab ws item lo hi D PriorPlus SavedPlus Sys LaunchAt LaunchAt Before RunLaunch Cache Forest Child Active Quiet Limit)as(driver_entry&final&value&DriverAt&Exec&Same&Tables&Cached&Protected&Older).
assert(driver_entry=head).
{ apply(YXI first driver_entry head Cfirst).
- exact(reached_trans _ _ _ _ _ _ LaunchAt DriverAt).
- exact(reached_trans _ _ _ _ _ _ LaunchAt Head). }
subst driver_entry.
assert(HeadTime:lower<=clock head).
{ pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ LaunchAt Head))as Order.
rewrite Run,Drive in Order;cbn[snd]in Order.
pose proof(evaluate_clock _ _ _ _ Drive);lia. }
pose proof Tables as(h&ls&fs&ws' &Heap&_&Max&Block&Tx&Gap&Message&Table&Key&_).
assert(Alloc:YaK(w2n bs)(globals head))by(exists h;split;[exact Heap|lia]).
assert(RegistryAtHead:Yod start head ws lo hi).
{ apply(Yd7c start launch head bs ws lo hi).
- exact Older.
- exact Registry.
- exact(YU2 launch bs ws item Cache).
- exact End.
- destruct(proj2(proj2(proj2 Workspace)))as(nib&Binding&_);now exists nib. }
exists ws,lo,hi,item;exact(conj Base(conj Workspace(conj HeadTime(conj Limit(conj Cached(conj(conj Key(conj Alloc(conj Protected End)))RegistryAtHead)))))).
Qed.
End Qc6S.
Module Qc6T.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qb8 QT Qav QbU Qc6S QaG Qbp QaH Qai Qd7 Qaf QJ QbX Qab Qdl QbF Qcd Qfv QY QN QG Q1U Qct.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Example no_driver_in_preparation:excludes_site driver_mark outside_driver preparation=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhVq {F}(en head:state 64 F):code en=Yi ->reached YaA en driver head ->exists post,reached YaA en prepared post.
Proof.
intros C At;destruct(Ya5 _ _ _ _ At)as[(Bad&_)|(q&u&Step&Rest)];[discriminate Bad|].
change(child_run(Seq panLang.Skip(Seq preparation prepared))en q u)in Step;destruct(seq_child_cases _ _ _ _ _ Step)as[(-> & ->)|(-> &Skip)].
{ destruct(Ya5 _ _ _ _ Rest)as[(Bad&_)|(q&u&Bad&_)];[discriminate Bad|inversion Bad]. }
rewrite evaluate_eqn in Skip;injection Skip as<-.
destruct(Ya5 _ _ _ _ Rest)as[(Bad&_)|(q&u&Edge&Fin)];[discriminate Bad|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &Run)].
- pose proof(YaU driver_mark outside_driver(proj1 driver_unique_tables)preparation en driver head C no_driver_in_preparation Fin)as Bad;discriminate Bad.
- exists u;change(reached(Seq panLang.Skip(Seq preparation prepared))en prepared u).
eapply reached_child;[|apply seq_right_run;exact Run].
eapply reached_child;[apply reached_root|apply seq_right_run;rewrite evaluate_eqn;reflexivity].
Qed.
Theorem YhVr input ctxt s0 k lower b first fin rv after launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->reached YaO b body first ->Yj first=Yj b ->lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->reached body first YaA after ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->reached Yce launch driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->YF launch child ->Ykt launch child ->YaW launch bs tx msg fence tab(Yaj(YS bs pl rows n bo arr tx log builder fence tab)packet stop) ->exists ws item,Yb0 head bs ws item/\Ya6 start ws.
Proof.
intros D start U P Beacon Call Frame Time Run At Launch RunLaunch Head Drive Child Quiet Own.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YhVq after head(YJ _ _ C _ _(reached_trans _ _ _ _ _ _ Beacon(reached_trans _ _ _ _ _ _ Call At))) (reached_trans _ _ _ _ _ _ Launch Head))as(post&Prepared).
destruct(YhVp input ctxt s0 k lower b first fin rv after post launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop D U P Beacon Call Frame Time Run At Prepared Launch RunLaunch Head Drive Child Quiet Own)as(ws&lo&hi&item&_&Work&_&_&Cache&_).
exists ws,item;exact(conj Cache Work).
Qed.
End Qc6T.
Module Qc6U.
Import QaR QbRv Qa4 QFx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qas Qfv QaH Qab QN QT QJ Qt8 QbX9.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaH.
Import QzJ FrameIterationWork Qb5i.
Import QN Qfv.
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
Import Qas Qfy QJ.
Import alignment.
Import panLang.
  Import Qt8.
Import list.
Import pan_commonProps.
Import QT QJ Qas.
Import Base.
Import words alignment.
Import QT Qab QJ.
Import Qfy Qas.
Import QzJ Qt8.
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
Import Qc6C.
  Import Qab QaT Qc6F Qb8D QbRq.
  Import QbTi BBCopy.
Definition YhVs:list N:= [71;84;85;160;161;162;163;164;240;241;242;244;245;250;255].
Lemma YhVt v:List.In v YgGt ->~(v=49 \/v=63 \/v=59 \/v=60) ->List.In v YhVs.
Proof.
intros I No.
assert(Check:forallb(fun n=>existsb(N.eqb n)(49::63::59::60::YhVs))YgGt=true)by(vm_compute;reflexivity).
pose proof(proj1(forallb_forall _ _)Check v I)as In.
apply existsb_exists in In as(n&Member&E);apply N.eqb_eq in E;subst n.
destruct Member as[<-|[<-|[<-|[<-|Rest]]]];tauto.
Qed.
End Qc6U.
Module Qc6V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaC Qc6T Qc3j QBe Qbo6 QDp Qb8 Qas QT Qag QU Qaw QYJ QbU Qayw Qayv QzJ QaG Qah QaJ QaE QaxN QQ QaH Qai Qd7 Qaf Qc4 QJ Qab Qdl Qcd Qfv QY QaxM QN QG.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhVu input ctxt s0 k lower b first fin rv after launch launched_child head last ret child bs pl rows n bo arr tx log buf msg fence tab packet stop address:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->reached YaO b body first ->Yj first=Yj b ->lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->reached body first YaA after ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->reached Yce launch driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->YF launch child ->Ykt launch child ->YaW launch bs tx msg fence tab(Yaj(YS bs pl rows n bo arr tx log builder fence tab)packet stop) ->Ya b(strlit "pl")pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+72<=w2n fence ->Ykf head bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab(w2n packet+96) ->exists kb,w2n kb+128<=w2n pl/\ (forall p x,reached driver head p x ->FLOOKUP(globals x)Yeu=Some(ValWord kb)) /\ storage_layout start head bs pl rows n bo arr tx log buf address msg fence tab(w2n packet+96)kb.
Proof.
intros D start builder U P Beacon Call Frame Time Run At Launch RunLaunch Head Drive Child Quiet Own Local PL BL LT LB BF Live.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YhVq after head(YJ _ _ C _ _(reached_trans _ _ _ _ _ _ Beacon(reached_trans _ _ _ _ _ _ Call At))) (reached_trans _ _ _ _ _ _ Launch Head))as(post&Prepared).
destruct(YgzN input ctxt s0 k lower b first fin rv after post launch launched_child head last ret child bs pl rows n bo arr tx log builder msg fence tab packet stop D U P Beacon Call Frame Time Run At Prepared Launch RunLaunch Head Drive Child Quiet Own)as(ws&lo&hi&item&_&Work&_&_&Cache&Forest&Placed).
pose proof(reached_trans _ _ _ _ _ _ Beacon Call)as Sys.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Launch Head))as Path.
assert(Cut:lower<=clock b)by(pose proof(Yay _ _ _ _ Call);pose proof(evaluate_clock _ _ _ _ Run);lia).
destruct(beacon_world_floor input ctxt s0 k b lower pl driver head D U P Beacon Cut Local(reached_trans _ _ _ _ _ _ Call Path))as(other&Slot&End).
rewrite(proj1 Cache)in Slot;injection Slot as<-.
pose proof(proj2(Yf09 input ctxt s0 k b lower pl D U P Beacon Cut Local))as Early.
assert(M:mapped start)by exact(conj C(Qah.YQ guestAst _ s0 D)).
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call first).
{ eapply reached_child;[exact Sys|rewrite YGw;constructor]. }
destruct(YHX start first Qc4.fresh_tx_call M(Qaw.Yac guestAst _ s0 D)ltac:(vm_compute;reflexivity)Fresh)as(kb&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:forall p x,reached driver head p x ->FLOOKUP(globals x)Yeu=Some(ValWord kb)).
{ intros p x Visit;rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _ C _ _ Sys)Keep(reached_trans _ _ _ _ _ _ Path Visit)));exact Ksys. }
pose proof(Early kb Init)as Kpl.
exists kb;split;[exact Kpl|split;[exact Key|]].
pose proof Live as(prior& (rn&L&_&_&_&_&Tables&_) &_).
exact(YfyT start head bs pl rows n bo arr tx log buf address msg fence tab(w2n packet+96)kb ws item Cache Work Placed ltac:(lia) (Key _ _(reached_root _ _))ltac:(lia)Tables Live PL BL LT LB BF).
Qed.
End Qc6V.
Module Qc6W.
Import Qb8W QbU Qb5i.
Import Parameters.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import FrameIterationWork QaC Qas Qae Qag Qab QN QJ QQ.
Import QzT Qb8R Qao Qcn.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QGE Qag QaF FrameIterationWork QaH.
Import Qb5 Qb6N Qb8P Qb8Q.
Lemma YhVv {F}(head x y:state 64 F)bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev rec(op:word 8):let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped x ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya7 x ev rec ->Yfd x op ->eval x Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,x)=(None,y) ->G x ->G y.
Proof.
intros G Mx Fr Small Gap St Price Fetch E((Tables&Catalog&Storage) &Orders).
pose proof Tables as(hp&os&fs&ws&H&A&Max&_).
destruct(YGV x y ev rec hp op Price Fetch Mx Fr Small Gap St H Max E)as(_&Keys&Words).
destruct(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
set(owns:=Yaj(YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
destruct(Yezr x y hp bs pl rows n bo arr tx log buf cell dir floor(w2n fence)msg fence first owns Mx Dom Byte Keys H Words(fun _ _ W=>or_introl W)Tables Catalog)as(T' &C').
split;[|exact(Yf0I head x y bs pl rows n bo arr tx log buf msg fence first packet stop hp H Words Tables Orders)].
split;[exact T'|split;[exact C'|]].
apply(Yezp x y bs tx buf arr msg fence first owns Tables Storage Dom Byte).
- intros h P;unfold Yn;rewrite Keys by(cbn;tauto);exact P.
- exact(Yap _ _(proj1 system_keeps_builder_globals)(Yz,x)(proj1 Mx)ProofBatch0080.Qb8R.dispatch_keeps_storage_name _ _ E).
- intros h P a L _;pose proof(eq_trans(eq_sym H)P)as Ep;injection Ep as<-;exact(Words a L).
Qed.
End Qc6W.
Module Qc6X.
Import QbTj Qep.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnd Qjl Qas QT QrA QdE QJ2 QU QYJ QaF FrameIterationWork Qa4 Qao QbT QsQ Qbq QaR QQ Qzp QaH Qb6 Qac QaB Qb5 Qaf QJ Qab Qpe Qb5r QY QN QG.
Import QbTm QbTl QpA.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import SourceSemantics.
Import BBCopy Qnd QeQ QzT QBe Qas QT Qan QaF QaE Qos QQ QaH Qai Qb5 QJ QY QN QG Qay Qd3.
Import QDp QYJ QbVS QbVT QbVU Ql9.
Import HostMemory.
Import QbVa QdJ QbVe QbVk QbTi Qgw Qgx Qgu Qb5q QbVl QbVu QbWA QbWS QbWT.
Import ListNotations.
  Theorem YhVw input ctxt s0 k lower cut sys head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->lower<=cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo cut ->Yrc head cut ->w2n YG<=w2n pl ->Ybd start pl ->Yif start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n(YD bs)+64<=w2n log ->YNJ start pl ->w2n kb+128<=w2n pl -> (forall p x,reached driver head p x ->FLOOKUP(globals x)Yeu=Some(ValWord kb)) ->let C:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb in C head ->forall Aux:state 64 HostMemory.HostMemory->Prop,Aux head -> (forall x y,Yj y=Yj x ->Aux x ->Aux y) -> (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->cut<clock b ->Y0j head a b ->YeuC head a b ->~YeuT a -> ~Ya b(strlit "go")(n2w 0) ->YgLE head(fun x=>C x/\Aux x)a b ->C a ->Aux a ->C b/\Aux b) -> (forall a b(op:word 8),reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->cut<clock b ->Y0j head a b ->YgLE head(fun x=>C x/\Aux x)a b ->C a ->Aux a ->Aux b) -> (forall a b(op:word 8),reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->cut<clock b ->Y0j head a b ->Yq0(w2n op)=false ->storage_pending a op -> (w2n op=71 ->~selfbalance_ready a bs tx) -> (160<=w2n op<=164 ->~YgD0 a/\~YgGz a bs pl rows n bo arr tx log buf address msg fence first lo) ->YgLE head(fun x=>C x/\Aux x)a b ->C a ->Aux a ->Aux b -> (w2n op=84/\G a/\YfyS a bs tx pl) \/ (w2n op=85/\G a/\YgJZ a bs pl) \/ (w2n op=93/\Yb8 a tx) \/C b) ->forall x,Qbq.driver_prefix head x ->cut<clock x ->Yan Yar x=true ->(C x/\Aux x) /\layout_trace head(fun y=>C y/\Aux y)x.
Proof.
intros D start G builder main M Base U P Sys Path Time LeCut Prior Credit Sponge Nib Digits PL Before After O BA Low Older Above Packet KeyGap Early Kpl Stable C Seed Aux Initial Transport Finish Step Other.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Path))as Mh.
assert(Move:forall x y,Yj y=Yj x ->C x ->C y).
{ intros x y;exact(YjO start x y bs pl rows n bo arr tx log buf address msg fence first lo kb Before After). }
assert(All:forall x,Qbq.driver_prefix head x ->cut<clock x ->reached driver head Yb9 x/\layout_trace head(fun y=>C y/\Aux y)x/\(Yan Yar x=true ->C x/\Aux x)).
2:{ intros x Pr Bound On;destruct(All x Pr Bound)as(_&Trace&Now);exact(conj(Now On)Trace). }
intros x Pr.
induction Pr as[|u v Past IH On Iter];intro Bound.
- split;[apply Yaxo|split;[constructor|];intro;split;[exact(Move head(Yc9 head)eq_refl Seed)|exact(Transport head(Yc9 head)eq_refl Initial)]].
- destruct(Yfe u On)as(w&Guard&NZ&Cl).
pose proof(evaluate_clock _ _ _ _ Iter)as Clock;change(clock v<=clock u-1)in Clock.
assert(Strict:clock v<clock u)by lia.
destruct(IH ltac:(lia))as(At&Trace&Live).
pose proof(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ w Guard NZ Cl))as Inside.
split;[eapply reached_child;[exact At|apply(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))]|].
split;[exact(layout_next head(fun y=>C y/\Aux y)u v Trace Past On(Live On)Iter)|].
intro Again.
assert(Origin:forall a b,Yj a=Yj(dec_clock u) ->Yj b=Yj v ->clock b=clock v ->Y0j head a b).
{ intros a b A B E;assert(Lt:clock b<clock u)by lia;exists u,v;exact(conj Past(conj On(conj Iter(conj Again(conj A(conj B(conj E Lt))))))). }
specialize(Live On);destruct Live as(Live&Companion).
destruct(YbMz driver head _ v(YJ _ _(proj1 Mh)_ _ Inside)Inside Iter)as[(mid&fin&Site&Select&Done&Frame&End& ->)|(pc&out&Site&Body& ->)].
+assert(Go:~Ya fin(strlit "go")(n2w 0)).
{ intro Stop;destruct(Yfe _ Again)as(ww&Test&Pos&_).
pose proof(Ycy(dec_clock u)fin(strlit "done")(strlit "go")(n2w 0)ltac:(discriminate)Stop)as Go.
cbn[Yar eval]in Test;rewrite Go in Test;injection Test as<-;contradiction Pos;reflexivity. }
assert(Continue:C fin/\Aux fin).
2:{ split;[eapply(Move fin);[reflexivity|exact(proj1 Continue)]|eapply(Transport fin);[reflexivity|exact(proj2 Continue)]]. }
assert(MidClock:clock mid<=clock u).
{ pose proof(evaluate_clock _ _ _ _ Select)as Ck;change(clock mid<=clock u-1)in Ck;lia. }
apply(Finish mid fin Site Done End Bound(Origin mid fin Frame eq_refl eq_refl) (ex_intro _ u(conj Past(conj On(conj Frame(conj(N.le_trans _ _ _ Clock(N.le_sub_l _ _))MidClock))))));[|exact Go|exact(ex_intro _ u(conj Trace(conj On(conj Frame Strict))))|exact(Move u mid Frame Live)|exact(Transport u mid Frame Companion)].
intros(Kind&Clean);apply Go.
assert(Epi:forall ep,evaluate(QdE.epilogue_call,mid)=(None,ep) ->Yj ep=Yj mid).
{ destruct Clean as[Ok|(z&Snap&Count)];intro ep;[exact(YdCY mid ep(YJ _ _(proj1 Mh)_ _ Site)Ok)|exact(YdCn mid ep z(YJ _ _(proj1 Mh)_ _ Site)Snap Count)]. }
destruct(YeuF mid fin Done Epi Kind End)as(ep&Same&Exit).
exact(YbMr ep fin Exit).
+set(a:=Ybj(YaX(dec_clock u))pc)in*.
destruct(YUb a out Body)as(op&Fetch).
assert(Ca:C a)by exact(Move u a eq_refl Live).
pose proof(Origin a out eq_refl eq_refl eq_refl)as Orig.
pose proof(Transport u a eq_refl Companion)as Aa.
pose proof(Step a out op Site Fetch Body Bound Orig(ex_intro _ u(conj Trace(conj On(conj eq_refl Strict))))Ca Aa)as Ao.
split.
2:{ eapply(Transport out);[reflexivity|exact Ao]. }
eapply(Move out);[reflexivity|].
assert(Funding:Yvk start head a lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists cut,u;refine(conj _(conj Past(conj On(conj _(conj eq_refl(conj Prior Credit))))));lia. }
pose proof(YpP bs pl rows n bo arr tx log builder msg fence first(dec_clock u)a eq_refl(proj2(proj2(Prior u Past On ltac:(lia)))))as Joint.
destruct(Yq0(w2n op))eqn:Test.
*destruct Joint as(_& (ev&rec&ca&cb&Fr&Lo&Gap&Stack&_) &_).
exact(YgJd start a out bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec op(path_mapped _ _ _ _ Mh Site)Fr Lo Gap Stack Test Fetch Body Before After Ca).
*destruct(classic((Yk4 op \/w2n op=92) \/Ynd a(w2n op)))as[Read|Rest].
{ exact(YgK1 input ctxt s0 k lower sys head a out bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb op D M Base U P Sys Path Site Time Funding Joint Sponge Digits PL Before After KeyGap Early Fetch Body Read Ca). }
destruct(N.eq_dec(w2n op)64)as[Hash|NoHash].
{ destruct Joint as(_& (ev&rec&ca&cb&Fr&Lo&Gap&Stack&_) &_).
unfold w2w in Fetch;rewrite Hash in Fetch.
exact(YgJs start a out bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Path Site))Fetch Fr Lo Gap Stack Body Before After Ca). }
destruct(classic(w2n op=49 \/w2n op=63 \/w2n op=59))as[Account|NoAccount].
{ exact(YgKm input ctxt s0 k sys head a out lower bs pl rows n bo arr tx log buf address msg fence first lo kb(w2n op)D M Base U P Sys Path Site Time Funding ltac:(lia)Fetch Body After Before Joint KeyGap Account Ca). }
destruct(N.eq_dec(w2n op)60)as[CopyCode|NoCopy].
{ unfold w2w in Fetch;rewrite CopyCode in Fetch.
exact(YgLC input ctxt s0 k sys head a out lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Sys Path Site Time Funding ltac:(lia)Fetch Body After Before Joint KeyGap Ca). }
assert(Choice:C out \/storage_pending a op).
{ destruct(classic(Yfd a op))as[Price|NoPrice].
- destruct Joint as(_& (ev&rec&ca&cb&Fr&Lo&Gap&Stack&_) &_).
pose proof(path_mapped _ _ _ _ Mh Site)as Ma.
left;exact(YgJc start a out bs pl rows n bo arr tx log buf address msg fence first lo kb ev rec op Ma Fr Lo Gap Stack Price Fetch Body(YgK2 a out ev rec op Ma Fr Stack Price Fetch Body)Before After Ca).
- right;split;[exact NoPrice|apply(YgLD _ NoAccount NoCopy)].
destruct(N.eq_dec(w2n op)93)as[Transient|NoTransient];[now left|right].
destruct(YrF u a(Credit u Past On ltac:(lia))eq_refl)as(_&_&Safe).
refine(YgGu a _ NoTransient _ Safe).
apply(YgE6 a _(fun Mem=>Rest(or_intror Mem))).
exact(YgBG a op(fun Ar=>Rest(or_introl(or_introl Ar)))NoHash(fun T=>Rest(or_introl(or_intror T)))NoPrice). }
destruct Choice as[Done|Pending];[exact Done|].
destruct(classic(160<=w2n op<=164/\YgGz a bs pl rows n bo arr tx log buf address msg fence first lo))as[(Range&Logs)|NoLog].
{ exact(YgH2 start sys head a out lower(w2n op)bs pl rows n bo arr tx log buf address msg fence first lo kb M Base U P Sys Path Site Time Funding Range Fetch Body After Logs Ca). }
assert(Missing:160<=w2n op<=164 ->~YgD0 a/\~YgGz a bs pl rows n bo arr tx log buf address msg fence first lo).
{ intros Range;split;intro ProofLog;apply NoLog;split;try exact Range;[apply YgH0;exact ProofLog|exact ProofLog]. }
destruct(classic(w2n op=71/\selfbalance_ready a bs tx))as[(SelfCode&SelfReady)|SelfMiss].
{ unfold w2w in Fetch;rewrite SelfCode in Fetch.
exact(YgKE input ctxt s0 k sys head a out lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M Base U P Sys Path Site Time Funding ltac:(lia)Fetch Body After Before Joint SelfReady Ca). }
pose proof(Stable _ _ Site)as Key.
destruct(Other a out op Site Fetch Body Bound Orig Test Pending(fun Eq Rdy=>SelfMiss(conj Eq Rdy))Missing(ex_intro _ u(conj Trace(conj On(conj eq_refl Strict))))Ca Aa Ao)as[(Code&Ga&Target)|[(Code&Ga&Target)|[(Code&Fields)|Else]]];[| | |exact Else].
3:{ unfold w2w in Fetch;rewrite Code in Fetch.
destruct Joint as(_& (ev&rec&ca&cb&Fr&Lo&Gap&Stack&_) &_).
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R;cbn in Time;pose proof(evaluate_clock _ _ _ _ R);lia. }
exact(YgJk input ctxt s0 k sys a out ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb D M Base Sys(reached_trans _ _ _ _ _ _ Path Site)Cut U P After Fr Gap Lo Stack Fields Key Kpl PL Ca Fetch Body). }
2:{ change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Code in Fetch.
exact(YgJa input ctxt s0 k lower sys head a out bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M Base U P Sys Path Site Time Funding Joint Sponge Nib PL Before After O BA Low KeyGap Early Fetch Body Ga Key(proj2(proj2(proj1(proj1 Joint))))Older Above Packet Target Ca). }
change(eval a Yaq=Some(ValWord(n2w(w2n op))))in Fetch;rewrite Code in Fetch.
exact(YgJb input ctxt s0 k lower sys head a out bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M Base U P Sys Path Site Time Funding Joint Sponge Nib PL Before After ltac:(lia)BA ltac:(lia)KeyGap Early Fetch Body Ga Key ltac:(lia)Target Ca).
Qed.
End Qc6X.
Module Qc6Y.
Import Qbro QoP Qcm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qnd QeQ QzT QBe Qjl QbX9 QbVS QDp QbWT Qc6V Qb8 Qas QZ QT QU Qaw QYJ Ql9 QbU Qan QzJ QaF FrameIterationWork Qa4 QaG Qah QaJ QaE Qbq QaR QQ QaH Qai Qd7 QJ Qab Qdl Qpe Qcd Qfv QY QN Qgu QG Qay Qd3.
Import Qgx QbTl QpA Qui QbTi Qc6W Qb5 Qac Qos Qb5q Qc6X Qbpr QaV.
Open Scope N_scope.
Local Opaque evaluate.
Local Transparent Yi.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
Theorem YhVx input ctxt s0 k lower cut b first fin rv after launch launched_child head last ret child bs pl rows n bo arr tx log buf msg fence tab packet stop address cell dir floor dst(Extra:state 64 HostMemory.HostMemory->Prop):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaO b ->reached YaO b body first ->Yj first=Yj b ->lower<=clock fin ->evaluate(body,first)=(Some(panSem.Return rv),fin) ->reached body first YaA after ->reached YaA after Yce launch ->evaluate(Yce,launch)=(Some(panSem.Return(ValWord child)),launched_child) ->reached Yce launch driver head ->evaluate(driver,head)=(Some(panSem.Return ret),last) ->YF launch child ->Ykt launch child ->YaW launch bs tx msg fence tab(Yaj(YS bs pl rows n bo arr tx log builder fence tab)packet stop) ->Ya b(strlit "pl")pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+72<=w2n fence ->Ykf head bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab(w2n packet+96) ->Yl head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->w2n msg+40<=scratchStart ->let lo:=w2n packet+96 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence tab floor packet stop in lower<=cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence tab lo cut ->Yrc head cut ->w2n YG<=w2n pl ->Ybd start pl ->Yif start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n(YD bs)+64<=w2n log ->G head -> (forall kb,w2n kb+128<=w2n pl -> (forall p x,reached driver head p x ->FLOOKUP(globals x)Yeu=Some(ValWord kb)) ->let C:=fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence tab lo kb in let Active:=fun x=>Ycr x/\Ykf x bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab lo in C head -> (forall a b p,reached driver head p a ->cut<=clock b ->YgLE head(fun x=>C x/\G x)a b ->C a ->G a ->Extra a) /\ (forall a b,reached driver head Ybo a ->Ya a(strlit "done")(n2w 1) ->evaluate(Ybo,a)=(None,b) ->cut<clock b ->Y0j head a b ->YeuC head a b ->~YeuT a -> ~Ya b(strlit "go")(n2w 0) ->YgLE head(fun x=>C x/\G x)a b ->C a ->G a ->Active a ->C b/\G b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->cut<clock b ->Y0j head a b ->~Yfd a op ->Extra a ->C a ->G a ->Active a ->G b) /\ (forall a b(op:word 8),reached driver head Yz a ->eval a Yaq=Some(ValWord(w2w op)) ->evaluate(Yz,a)=(None,b) ->cut<clock b ->Y0j head a b ->Yq0(w2n op)=false ->storage_pending a op -> (w2n op=71 ->YgMl head a msg/\~selfbalance_ready a bs tx) -> (160<=w2n op<=164 ->~YgD0 a/\~YgGz a bs pl rows n bo arr tx log buf address msg fence tab lo) ->YgLE head(fun x=>C x/\G x)a b ->C a ->G a ->Active a ->G b ->w2n op<>93 -> (w2n op=84 ->YgMl head a msg/\~YfyS a bs tx pl) -> (w2n op=85 ->YgMl head a msg/\~YgJZ a bs pl) ->C b)) -> (forall z,Qbq.driver_prefix head z ->Yan Yar z=true ->cut<clock z ->G z/\Extra z/\YO2 start(Yj z)bs pl rows n bo arr tx log builder msg fence tab) /\ (cut=lower -> ((forall x,reached driver head Yz x ->Extra x) /\ (forall z,Qbq.driver_prefix head z ->Yan Yar z=true ->G z/\Ykf z bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab lo)) /\ (forall x y,reached driver head Yz x ->evaluate(Yz,x)=(None,y) ->Ycr y/\Ykf y bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab lo)).
Proof.
intros D start builder U P Beacon Call Frame Time Run At Launch RunLaunch Head Drive Child Quiet Own Local PL BL LT LB BF Live To End Fit lo G LeCut Prior Credit Sponge Nib Digits O BA Low Older Above Packet KeyGap Initial Steps.
destruct(YhVu input ctxt s0 k lower b first fin rv after launch launched_child head last ret child bs pl rows n bo arr tx log buf msg fence tab packet stop address D U P Beacon Call Frame Time Run At Launch RunLaunch Head Drive Child Quiet Own Local PL BL LT LB BF Live)as(kb&Kpl&Stable&Seed).
destruct(Steps kb Kpl Stable Seed)as(Recover&Finish&Advance&Other).
assert(Code0:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by exact(conj Code0(Qah.YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Beacon Call)as Sys.
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Launch Head))as Path.
assert(Cut:lower<=clock b)by(pose proof(Yay _ _ _ _ Call);pose proof(evaluate_clock _ _ _ _ Run);lia).
pose proof(proj2(Yf09 input ctxt s0 k b lower pl D U P Beacon Cut Local))as Early.
assert(Bound:lower<=clock(snd(evaluate(body,first))))by(rewrite Run;exact Time).
assert(Msg:w2n pl<=w2n msg).
{ pose proof Live as(prior& (rn&L&_&_&_&_&Tables&_) &_).
destruct Tables as(hp&old&fresh&warm&_&_&_&BT&TF&FM&_);lia. }
assert(Operands:forall x,~YgMl head x msg ->YfyS x bs tx pl/\YgJZ x bs pl).
{ intros x Same;destruct(YgMm head x msg Same)as(Link&Eq).
split;intros ev Active;exists msg,dst;split;[exact Msg| |exact Msg|];split;[exact Fit| |exact Fit|];split;[exact(Link ev Active)| |exact(Link ev Active)|];split;[rewrite Eq;exact To|now left|rewrite Eq;exact To|exact End]. }
assert(Active:forall x y,cut<clock y ->Y0j head x y ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence tab lo kb ->Ycr x/\Ykf x bs pl rows n bo arr tx tab log(n2w 0)address builder msg fence tab lo).
{ intros x y BoundY(pre&next&Pr&On&_&_&Eq&_&_&Lt) (ws&item&items&_&_&_&_&_&_&prior& (rn&State) &Floor).
split.
- destruct(YpP bs pl rows n bo arr tx log builder msg fence tab(dec_clock pre)x Eq(proj2(proj2(Prior pre Pr On ltac:(lia)))))as(_& (ev&rec&ca&cb&Fr&Small&Gap&St&_) &_).
exists ev,rec;exact(conj Fr(conj Small(conj Gap St))).
- exists prior;split;[exists rn,items;exact State|exact Floor]. }
assert(Prefix:forall x,Qbq.driver_prefix head x ->cut<clock x ->Yan Yar x=true -> (storage_layout start x bs pl rows n bo arr tx log buf address msg fence tab lo kb/\G x) /\ layout_trace head(fun z=>storage_layout start z bs pl rows n bo arr tx log buf address msg fence tab lo kb/\G z)x).
{ intros current Pr Cut0 On;refine(YhVw input ctxt s0 k lower cut first head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence tab address lo kb D M(Qaw.Yac guestAst _ s0 D)U P Sys Path Bound LeCut Prior Credit Sponge Nib Digits PL BL LT O BA Low Older Above Packet KeyGap Early Kpl Stable Seed G Initial(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence tab floor packet stop)_ _ _ current Pr Cut0 On).
{ intros x y Site Done R T Orig FOrigin NS Go History Cx Gx.
exact(Finish x y Site Done R T Orig FOrigin NS Go History Cx Gx(Active x y T Orig Cx)). }
{ intros x y op Site Fetch Body T Orig Hx Cx Gx.
destruct(classic(Yfd x op))as[Price|Nonpriced].
{ destruct(Active x y T Orig Cx)as((ev&rec&Fr&Small&Gap&St) &_).
exact(YhVv head x y bs pl rows n bo arr tx log buf cell dir msg fence tab floor packet stop ev rec op(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Path Site)))Fr Small Gap St Price Fetch Body Gx). }
exact(Advance x y op Site Fetch Body T Orig Nonpriced(Recover x y _ Site(N.lt_le_incl _ _ T)Hx Cx Gx)Cx Gx(Active x y T Orig Cx)). }
intros x y op Site Fetch Body T Orig Test Pending Self Missing History Cx Gx Gy.
assert(Changed:w2n op=71 ->YgMl head x msg/\~selfbalance_ready x bs tx).
{ intro Code;split;[|exact(Self Code)].
apply NNPP;intro Same;apply(Self Code).
exact(YgMk head x bs msg dst To End Fit tx(YgMm head x msg Same)). }
destruct(N.eq_dec(w2n op)93)as[Code|Not93].
{ right;right;left;exact(conj Code(proj2(proj1(proj2 Gx)))). }
destruct(classic(w2n op=84/\YfyS x bs tx pl))as[(Code&Target)|Not84].
{ left;exact(conj Code(conj Gx Target)). }
destruct(classic(w2n op=85/\YgJZ x bs pl))as[(Code&Target)|Not85].
{ right;left;exact(conj Code(conj Gx Target)). }
right;right;right;apply(Other x y op Site Fetch Body T Orig Test Pending Changed Missing History Cx Gx(Active x y T Orig Cx)Gy Not93).
- intro Code;split;[apply NNPP;intro Same;exact(Not84(conj Code(proj1(Operands x Same))))|intro Target;exact(Not84(conj Code Target))].
- intro Code;split;[apply NNPP;intro Same;exact(Not85(conj Code(proj2(Operands x Same))))|intro Target;exact(Not85(conj Code Target))]. }
split.
{ intros z Trace On High.
destruct(Prefix z Trace High On)as((Cz&Gz) &History).
pose proof(Ycl head z Trace)as Site.
refine(conj Gz(conj _(layout_head_cache start z bs pl rows n bo arr tx log buf address msg fence tab lo kb(Stable _ _ Site)Cz))).
exact(Recover z(set_clock cut z)_ Site(N.le_refl _) (ex_intro _ z(conj History(conj On(conj eq_refl High))))Cz Gz). }
intros ->.
split.
{ split.
2:{ intros z Trace On.
pose proof(Yh2m head z lower(N.le_trans _ _ _ Bound(YaP _ _ _ _ Path))Trace On)as High.
destruct(Prefix z Trace High On)as(((ws&item&items&_&_&_&_&_&_&prior& (rn&State) &Floor) &Gz) &_).
split;[exact Gz|exists prior;split;[exists rn,items;exact State|exact Floor]]. }
intros x Site;destruct(YgGs start first head x lower M Sys Path Site Bound)as(pre&Pr&On&CutPre&FramePre).
destruct(Prefix pre Pr CutPre On)as((Cp&Gp) &Trace).
refine(Recover x(set_clock lower x)_ Site(N.le_refl _) (ex_intro _ pre(conj Trace(conj On(conj FramePre CutPre))))_ _).
- exact(YjO start pre x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LT FramePre Cp).
- exact(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence tab floor packet stop pre x FramePre Gp). }
intros x y Site Eval.
destruct(Yh2l start first head x y last ret Code0 Sys Path Drive Site Eval)as(z&Trace&On&Eq&Clock).
assert(High:lower<clock z).
{ apply(Yh2m head z lower);[|exact Trace|exact On].
exact(N.le_trans _ _ _ Bound(YaP _ _ _ _ Path)). }
destruct(YpP bs pl rows n bo arr tx log builder msg fence tab(dec_clock z)y(eq_sym Eq) (proj2(proj2(Prior z Trace On High))))as(_& (ev&rec&ca&cb&Fr&Small&Gap&St&_) &_).
split;[exists ev,rec;exact(conj Fr(conj Small(conj Gap St)))|].
destruct(YjO start z y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ BL LT(eq_sym Eq) (proj1(proj1(Prefix z Trace High On))))as(ws&item&items&_&_&_&_&_&_&prior& (rn&State) &Floor).
exists prior;split;[exists rn,items;exact State|exact Floor].
Qed.
End Qc6Y.
Module Qc6Z.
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
Import Qbb6 Qbdb QbW1 QbW9 Qnd Qbdd QbYk Qfg QbWX QbSI QbYa QDp Qas QT Qan QbQw QmN QaF QaG Qzy QaE Qos QQ QaH Qbd Qai QJ QY QaQ QN QG Qay QbOX QwD QbTj.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhVy input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb op:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n(YD bs)+64<=w2n log ->(op=49 \/op=63 \/op=59) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->YfY t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint KeyGap Kind(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live) ((Res&Pack) &Clear&Capacity).
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(YgKl input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Work(conj Placed Prefix))as(Pt&Ct).
destruct(YgcA input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Buf Fetch Call)as(((Xt&_) &_) &_).
pose proof(proj1(proj1 Xt))as(Et&_).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
assert(KeepCap:forall x,Yev s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{
intros x Own High.
destruct(YFC s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
exact(YgVT input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Cls Hand Unt Rx Cell Fetch Call). }
pose proof(YgRH s t ev rec Fr Full KeepCap)as Stable.
assert(Transfer:forall b len,YcH t ev b len -> (exists owns,Y7 s bs tx msg fence first owns/\owns b len) ->exists owns,Y7 t bs tx msg fence first owns/\owns b len).
{ intros b len Alloc Owned.
destruct Owned as(owns&Rt&O).
destruct(YgcD input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo L0 D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Before After KeyGap Live Fetch Call owns Rt)as(more&T&Add).
exists more;exact(conj T(Add b len O)). }
split;[split|split].
4:{ exact(Yfz8 s t ev rec E Id Capacity Fr Full KeepCap). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcH t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
refine(conj _(Transfer _ _ Alloc _));destruct Old as[Del|(q&c&S&D0&Z&Low&High&Eq)].
+destruct C as(owns&Rt&O);exact(proj2(O ev rec(or_introl eq_refl)_ _ Del)).
+exact(proj1(Res ev E q data c S D0 Z Low High)).
+destruct C as(owns&Rt&O);exists owns;exact(conj Rt(proj1(O ev rec(or_introl eq_refl)_ _ Del))).
+rewrite Eq;exact(proj2(Res ev E q data c S D0 Z Low High)).
- intros e Ae;rewrite(Id e Ae).
destruct(YMR s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items&Rows&Apart).
refine(Y6g t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact(YgKM input ctxt s0 k sys s t op lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items D Kind Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Before After KeyGap Rows Fetch Call).
+intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w&q&b&len&c&z&Cache&Alloc&Seg&Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Ct)Cache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj(proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Qc6Z.
Module Qc6a.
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
Import Qlz Q3x Qbad QbWR Qnd QbYk Qfg QbWX QbSI QbYa QbWN QDp Qas QUP QT Qan QbQw QmN QaF Qaa QfC QaG Qzy QaE Qos QQ QaH Qbd QwD Qai QJ QY QaQ QN QG Qay QbOX QbTj.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhVz input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yaq=Some(ValWord(n2w 60)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n(YD bs)+64<=w2n log ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->YfY t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint KeyGap(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live) ((Res&Pack) &Clear&Capacity).
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(YgL4 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak ws item kb D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Work(conj Placed Prefix))as(Pt&Ct).
destruct(YgE2 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call)as(((Xt&_) &_) &_).
pose proof(proj1(proj1 Xt))as(Et&_).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,Yev s ev x ->scratchStart<=w2n x ->Yfm s t bs tx msg fence first/\memory t x=memory s x).
{ intros x Own High.
destruct(YFC s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(YzP s ev rec hp x(Yfi s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(YgUi input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak x D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Before KeyGap After(conj Cls(conj Unt(conj Rx Skip)))Hand Cell). }
pose proof(YgRH s t ev rec Fr Full(fun x A H=>proj2(Keep x A H)))as Stable.
assert(Transfer:Yfm s t bs tx msg fence first).
{ destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj1(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- rewrite Off by lia;lia. }
split;[split|split].
4:{ exact(Yfz8 s t ev rec E Id Capacity Fr Full(fun x A H=>proj2(Keep x A H))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcH t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,Y7 s bs tx msg fence first owns/\owns data(8*cap)).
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
destruct(YMR s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items&Rows&Apart).
refine(Y6g t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact(YgLB input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak first(n2w 0)address lo items D Copy Buf Root Site U P Time Floor Order N Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Before KeyGap After Rows).
+intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w&q&b&len&c&z&Cache&Alloc&Seg&Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Ct)Cache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj(proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Qc6a.
Module Qc6b.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI QbFU Qlz QbYo QCi QZ QT Qky Qan Qah QqO Qgo QaU QsY QdH QdD Qyl QQ Qa9 Qbz QeY Qac Qai QJ QaV QY QN Qkl QbFW QG Qad.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhW0 input ctxt s0 k sys h t r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys body h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->YeR ev rec addr ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yl h ev 112=Word cm ->Yl h cm 32=Word target -> (w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached body h(Yh guestFn_get_account)en ->Yem en bs tx target) ->let P:=fun s=>Ylr h s bs tx msg fence first ev rec addr/\rj_inv h ev rec tail l bs tx msg fence first s/\ Ye0 s bs pl rows n bo arr tx log builder msg fence first/\ Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b in P h ->evaluate(body,h)=(r,t) ->Yah r ->P t.
Proof.
intros D start main body Sys At U V Time Floor Order Clear N Lim C Target TK P Live Run End.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Root.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
refine(YfZI body h h t ev cm target r P(reached_root _ _) (path_mapped _ _ _ _ M Root)Fr Lim C Target _ _ _ _ Live Run End).
- intros x(_&J&_);exact(proj1(proj1(proj1(proj1 J)))).
- intros x y F(Rows&J&Ix&L).
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(watch_frame h x y _ _ _ _ _ _ _ _ F Rows)|].
exact(conj(Yj0 x y h root stack ev rec tail l bs tx msg fence first N F J) (conj(proj2(YkI x y ev rec bs pl rows n bo arr tx log builder msg fence first F(conj St Ix))) (proj2(Yhl x y ev rec bs pl rows n bo arr tx log builder msg fence first a b F(conj St L))))).
- intros stmt x y o fuel Check Mx(Rows&J&Ix&L)Call Flow.
pose proof(proj1(proj1(proj1 J)))as St.
split;[exact(watch_stack stmt h x y ev rec fuel o _ _ _ _ _ addr Check Mx Fr Gap Clear Call Flow Rows)|].
exact(conj(Yue x y h root stack ev rec tail l bs tx msg fence first stmt fuel o Check Mx N J Call Flow) (conj(proj2(YrN stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first Check Mx Fr(conj St Ix)Call Flow)) (proj2(Ytm stmt x y ev rec fuel o bs pl rows n bo arr tx log builder msg fence first a b Check Mx Fr(conj St L)Call Flow)))).
- intros en z v Site Key(Rows&J&Ix&L)Get.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Visit.
pose proof(YaP _ _ _ _ Visit)as T;rewrite Get in T;cbn[snd]in T.
destruct(Yfq en ev rec(proj1(proj1 J)))as(sp&Sp&Low&Cap).
assert(Mode:Yem en bs tx target).
{ destruct TK as[Lo|[Hi|Gen]];[exact(Yddc en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Lo)|now left|exact(Gen en Site)]. }
destruct(Ygr en bs tx target(proj2(proj2(proj1 Ix)))Mode)as(Kp&Kb).
pose proof(YPL input ctxt s0 k en z v lower h root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first sp D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T)N J(proj1 L)Floor target Kp Kb Key Sp Low Cap)as Jz.
destruct(Y9u input ctxt s0 k en z v lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Visit)U V Get(N.le_trans _ _ _ Time T) (proj1(proj1 J)) (proj1 L)Floor target Kp Kb Key)as(Reg&High).
split.
{ destruct Rows as(R&Cell).
exact(conj(YqA h en z _ _ _ _ _ R Reg) (YPM en z ev rec addr _ Fr Gap(proj1(proj2(proj2 Clear)))Cell(proj1(proj1 Jz))High)). }
split;[exact Jz|].
exact(YfZE input ctxt s0 k sys en z target v ev sp lower bs pl rows n bo arr tx log builder msg fence first a b D Sys Visit U V Time Floor Order Ix Key Mode Fr L Sp ltac:(lia)Get).
Qed.
End Qc6b.
Module Qc6c.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qlz Q73 QCi Qc6b QZ QT QU Qky Qf6 QdZ Qan QaF Qah QqO Qgo QaU Qfs QsY QdH QdD QQ Qa9 Qbz Qbd QeY QxJ Qac Qai Qaz QJ Qab Qaj QsB QgH QY QN QKi QG Qap QfN Qae Qad.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhW1 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let body:=Yh guestFn_op_selfbalance in reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->nested_frames root stack((ev,rec)::tail) ->w2n cm+40<=scratchStart ->Yl s ev 112=Word cm ->Yl s cm 32=Word target -> (forall h,reached main sys body h ->Yj h=Yj s ->w2n target+20<=w2n bs \/(w2n Yy<=w2n target/\w2n target+20<=dimword 64) \/forall en,reached body h(Yh guestFn_get_account)en ->Yem en bs tx target) ->scratchStart<=w2n rec ->rj_inv s ev rec tail l bs tx msg fence first s ->Ye0 s bs pl rows n bo arr tx log builder msg fence first ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->YeR ev rec addr ->Ye9 ev rec addr ->cellP s ev rec addr(memory s addr) ->Yfm s t bs tx msg fence first/\memory t addr=memory s addr.
Proof.
intros D start main body Sys At U V Time Floor Order N Lim C Target TK Lo J Ix L Fetch Call Clear Hand Cell.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys At))as Ms.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
pose proof(proj1(proj1(proj1 J)))as St.
set(op:=71).
assert(Byte:List.In op YCg)by(now left).
set(en:=YaY s(n2w op)).
pose proof(YiG _ sys s t _(proj1 Ms)At Fetch Call)as Dispatch.
assert(BodyCell:forall h y r,reached main sys(Yh(YuQ op))h ->Yj h=Yj s ->evaluate(Yh(YuQ op),h)=(r,y) ->Yah r ->Ylr s y bs tx msg fence first ev rec addr).
{
intros h y r Site Eq Run Good.
pose proof(YkI s h ev rec bs pl rows n bo arr tx log builder msg fence first Eq(conj St Ix))as(_&Ih).
pose proof(Yhl s h ev rec bs pl rows n bo arr tx log builder msg fence first a b Eq(conj St L))as LF.
change(reached main sys(Yh guestFn_op_selfbalance)h)in Site.
change(evaluate(Yh guestFn_op_selfbalance,h)=(r,y))in Run.
destruct(Yj0 s h s root stack ev rec tail l bs tx msg fence first N Eq J)as(X&R&_).
assert(Mem:memory h=memory s)by exact(f_equal(@memory 64 _)Eq).
assert(Ch:Yl h ev 112=Word cm)by(unfold Yl;rewrite Mem;exact C).
assert(Th:Yl h cm 32=Word target)by(unfold Yl;rewrite Mem;exact Target).
assert(Bh:Ylr h h bs tx msg fence first ev rec addr).
{ split;[intros owns Q;exists owns;auto|rewrite Mem;exact(cellP_data s h ev rec addr _(f_equal(@Yx _)Eq)Cell)]. }
destruct(YhW0 input ctxt s0 k sys h y r lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target a b addr D Sys Site U V Time Floor Order Clear N Lim Ch Th(TK h Site Eq) (conj Bh(conj(conj X(conj R(fun a _=>eq_refl)))(conj Ih(proj2 LF))))Run Good)as((Reg&Cy) &Jy&_).
split;[|now rewrite Mem in Cy].
refine(YqA s h y _ _ _ _ _(Yvp s s h _ _ _ _ _ Eq _)Reg).
intros owns Q;exists owns;auto. }
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->Ylr s z bs tx msg fence first ev rec addr).
{ intros z r Run Good.
assert(Hop:Ya en(strlit "op")(n2w op)).
{ unfold Ya,en,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAR main sys en z op _ _ ret(YG7 op Byte)(YG6 op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval Logic.I)).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAQ main sys en z op _ _ exn(YG7 op Byte)(YG6 op Byte)(proj1 Ms)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
exact(watch_frame s y z _ _ _ _ _ _ _ _ Fin(BodyCell h y _ Visit Eq Eval eq_refl)). }
destruct(YaB YE Yz s)as(kk&W).
destruct(Yg2 s t(n2w op)kk(proj1 Ms)Fetch Call W)as(z&j&Work& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Action z _ Run Logic.I)as(Reg&_&_&Keep).
split;[exact(Yvp s z(set_locals(locals s)z)_ _ _ _ _ eq_refl Reg)|exact Keep].
- destruct(Action z _ Run eq_refl)as(Reg&Lz&_&Az);pose proof(YI _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
split.
+refine(Yvp s u t _ _ _ _ _ End _).
refine(YqA s z u _ _ _ _ _ Reg _).
destruct(Yux entry u ev rec err v Mz Empty Ev Fr Cur Lo Gap Arg Body)as(Keys&Words).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
intros owns O;exists owns;split;[|auto].
pose proof O as(hp&_&_&_&Hp&Al&Max&_).
refine(Yt7 z u _ _ _ _ _ owns hp hp O _).
constructor;[exact Hp|unfold Yn;rewrite Keys by(apply in_or_app;left;cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;apply in_or_app;left;cbn;tauto|apply Keys;apply in_or_app;left;cbn;tauto|exact Dom|exact Be|].
intros loc EndA;apply Words;change(w2n hp<=scratchStart)in Max;lia.
+rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 addr Hand);exact Az.
Qed.
End Qc6c.
Module Qc6d.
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
Import Qlz Qnd QbYk Qfg QbWX Qgx QbSI QbYa Qc6c Qbrf QbVo QbVt QDp Qas QUP QT Qan QbQw QmN QaF Qaa QfC QaG Qzy QaE Qos QQ QaH Qbd QwD Qai QJ QY QaQ QN QG QbOX QbTj.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhW2 input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->selfbalance_ready s bs tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->YfY t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Ready(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live) ((Res&Pack) &Clear&Capacity).
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
destruct(Ready ev E)as(cm&target&Lim&Msg&Tgt&TK).
destruct(YgK6 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak ws item kb D Root Site U P Time Floor Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call Work Placed Prefix)as(Pt&Ct).
destruct(Yh5X input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak D Root Site U P Time Floor Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Buf Fetch Call)as(((Xt&_) &_) &_).
pose proof(proj1(proj1 Xt))as(Et&_).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,Yev s ev x ->scratchStart<=w2n x ->Yfm s t bs tx msg fence first/\memory t x=memory s x).
{ intros x Own High.
destruct(YFC s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(YzP s ev rec hp x(Yfi s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(YhW1 input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak x D Root Site U P Time Floor Order N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Fetch Call(conj Cls(conj Unt(conj Rx Skip)))Hand Cell). }
pose proof(YgRH s t ev rec Fr Full(fun x A H=>proj2(Keep x A H)))as Stable.
assert(Transfer:Yfm s t bs tx msg fence first).
{ destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
refine(proj1(Keep(ev+n2w 88)%w _ _)).
- left;exists tab;split;[exact Name|now left].
- rewrite Off by lia;lia. }
split;[split|split].
4:{ exact(Yfz8 s t ev rec E Id Capacity Fr Full(fun x A H=>proj2(Keep x A H))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcH t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,Y7 s bs tx msg fence first owns/\owns data(8*cap)).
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
destruct(YMR s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items&Rows&Apart).
refine(Y6g t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact(YgKD input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo items D Root Site U P Time Floor Order Before After N Lim Msg Tgt ltac:(intros h _ F;destruct TK as[KeyLow|[KeyHigh|AtKey]];[now left|right;now left|right;right;intros;apply(AtKey h);assumption])Lo(conj X(conj C(fun addr _=>eq_refl)))Ix L Rows Fetch Call).
+intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w&q&b&len&c&z&Cache&Alloc&Seg&Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q(proj1 Ct)Cache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj(proj1 Prefix)(conj(Stable b len Alloc)(conj Seg Rest))).
Qed.
End Qc6d.
Module Qc6e.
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
Import Qlz QcD Qnd QbYk Qfg QbWX QbSI QbYa QDp QbmA QbXz Qas QUP QZ QT QYJ Qan QbQw QmN QaF Qaa QfC QaG QaE Qos QQ QaH Qbz Qbd QwD Qai QJ QY QaQ QN QG QaT QdJ QbOX QbTj.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhW3 input ctxt s0 k sys head s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->w2n YG<=w2n bs ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->w2n bs+80<=w2n log ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->Yb8 s tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->YfY t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start main builder M Base U P Root Path At Time AtHead Floor Fetch Call After Before Joint Fields Key Kpl PL Layout((Res&Pack) &Clear&Capacity).
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
destruct Joint as(Ix& (child&r&aa&ak&Fr&Lo&Sep& (E' &R' &_) &L) &_).
unfold YF in E,E';rewrite E in E';injection E' as<-.
rewrite R in R';injection R' as<-.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
destruct(YaL _ _ _ N)as((_&Gap&_) &_).
assert(FloorT:forall tab,Yl s tx 64=Word tab ->w2n log+YP<=w2n tab).
{ intros tab Slot;pose proof(Fields(Build_record_table 64 52 56 8)tab ltac:(cbn;auto 10)Slot);lia. }
destruct(YMR s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(items&Rows&Apart).
destruct(YgPF input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first lower first(n2w 0)address lo items D M Base Root Site Cut U P After Fr Gap Lo(proj1(proj1 X))FloorT Rows Fetch Call)as(RowsT&_&_&_&Et&_).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,Yev s ev x ->scratchStart<=w2n x -> (exists w q,Yaz s w q/\Yaz t w q) /\Yfm s t bs tx msg fence first/\memory t x=memory s x).
{ intros x Own High.
destruct(YFC s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct(YzP s ev rec hp x(Yfi s ev rec Full)Fr Hp Own)as[H|H];[change(w2n hp<=scratchStart)in Hi;lia|].
destruct H as[H|[->| ->]];split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
exact(YgvN input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb x D M Base Root Site Cut U P After Fr Gap Lo(proj1(proj1 X))Fields Key Kpl PL Layout Fetch Call(conj Cls(conj Unt(conj Rx Skip)))Hand Cell). }
pose proof(YgRH s t ev rec Fr Full(fun x A H=>proj2(proj2(Keep x A H))))as Stable.
assert(Shared:(exists w q,Yaz s w q/\Yaz t w q) /\Yfm s t bs tx msg fence first).
{ destruct Full as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(O:Yev s ev(ev+n2w 88)%w).
2:{ destruct(Keep _ O ltac:(rewrite Off by lia;lia))as(W&Reg&_);auto. }
- left;exists tab;split;[exact Name|now left].
}
destruct Shared as((ws&item&Prefix&Ct) &Transfer).
split;[split|split].
4:{ exact(Yfz8 s t ev rec E Id Capacity Fr Full(fun x A H=>proj2(proj2(Keep x A H)))). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcH t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,Y7 s bs tx msg fence first owns/\owns data(8*cap)).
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
refine(Y6g t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact RowsT.
+intros r I b len c z Alloc Seg;exact(Apart r I b len c z(Stable b len Alloc)Seg).
- intros e Ae(w&q&b&len&c&z&Cache&Alloc&Seg&Rest);rewrite(Id e Ae)in Alloc.
destruct(live_cache_unique t ws item w q Ct Cache)as(Ew&Eq);subst w q.
apply(Clear ev E);exists ws,item,b,len,c,z;exact(conj Prefix(conj(Stable b len Alloc)(conj Seg Rest))).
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
Import BBCopy QhU QcD Qb4l Qnd QbSr QbTl QbSq QbSt QDp Qas QT Qag Qcl QaF QaE QeG QQ QaH Qbd Qac Qai QJ QY QN QG Qae.
Import QbdN QbdM QbWW QbWX Qfg QbOY QbSI QbQw Qb3 QaG Qnl QZ QbTj.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Theorem YhW4 start sys head s t lower op bs pl rows n bo arr tx log buf address msg fence first lo kb:let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->160<=op<=164 ->eval s Yaq=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,t) ->w2n log+YP<=w2n tx ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros main builder M Base U P Root Path At Time AtHead Range Fetch Call After Head Layout.
assert(Ready:YgGz s bs pl rows n bo arr tx log buf address msg fence first lo).
{ destruct(classic(YgGz s bs pl rows n bo arr tx log buf address msg fence first lo))as[Yes|No];[exact Yes|].
exfalso;apply(YgLU s bs pl rows n bo arr tx log buf address msg fence first lo(proj1 Head)(proj1(proj2 Head))).
refine(YgLQ start s bs pl rows n bo arr tx log buf address msg fence first lo kb Layout _ No).
intro Scr;apply No;exact(YgH0 s bs pl rows n bo arr tx log buf address msg fence first lo Scr). }
destruct Head as((Res&Pack) &Clear&Capacity).
destruct Layout as(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Live).
pose proof Prefix as(Cache&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep).
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Root Path At Time AtHead)as(Arena&Copy&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1(proj1 X)))as E.
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ Path At))as Site.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(YMR s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(R&ReadyR&Safe).
destruct(YgH1 s ev rec tail l bs pl rows n bo arr tx log buf address msg fence first lo L0 ws item kb hp old fresh warm X After Prefix Lay Gap0 Live Ready)as(L&Gap&Rows&Storage).
destruct(Yvx s ev Buf Arena(Copy ev E))as(H32&H64&Gas&Align&_).
pose proof(Y8i start s t root stack ev rec tail l op _ _ hp _ Storage M Site Range Fetch Ms N X Buf Arena(Ybt _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Foot.
pose proof Foot as(St&Bs&Ts&Keep&High&top&Pt&Al&Span).
pose proof(YT4 s t _ Ms Fetch(YgCv op Range)Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
pose proof Lay as(H&_&Max&BT&TF&FM&MF&FH&_).
assert(LK:forall a,YiJ bs tx msg((old++fresh)++warm)a ->memory t a=memory s a).
{ intros a Hit;apply Keep;left;left.
destruct Hit as[B|[T|[Msg|(row0&b&len&I&Seg&Cell)]]];[now left|right;now left|right;right;now left|].
right;right;right;exists row0,b,len;split;[apply in_or_app;now right|auto]. }
pose proof X as(_&_&_&Slot).
pose proof(Ygbg start s t root stack ev rec tail l op _ _ bs tx msg fence first hp C H Max(Res ev E)M Site Range Fetch Ms N X Buf Arena(Ybt _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as Origin.
pose proof(YrX s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Al Span Bs Ts Dom Byte LK)as Post.
pose proof(Y1P s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm Lay Pt Al Span Bs Ts Dom Byte LK)as Saved.
assert(Unique:forall e,YF t e ->e=ev).
{ intros e A;assert(B:YF t ev)by exact(proj1(proj1(proj1(proj1 Origin))));unfold YF in A,B;rewrite B in A;now injection A. }
assert(Big:Yl s l 16<>panSem.Word(n2w 1)).
{ destruct Storage as(d&n0&c&_&_& (Data&_) &_).
exact(Capacity ev E l d Slot Data). }
split.
- split.
+intros e A;rewrite(Unique e A).
exact(Ygbi s t bs pl rows n bo arr tx log builder msg fence first hp top old fresh warm ev rec l Lay Post Saved Slot(Res ev E)Origin Big).
+intros e A;rewrite(Unique e A).
destruct(YfzU s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L R Rows ReadyR)as(Q&Common&Sub).
apply(Y6g t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Q).
*apply(YgDC s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo hp old fresh warm Q Common Lay After Dom Byte J).
refine(conj St(conj Bs(conj Ts(conj _(proj2(proj2(proj2(proj2 Foot)))))))).
intros a Hit;apply Keep;left.
destruct Hit as[[B|[T|[Msg|(r&b&len&I&Seg&Cell)]]]|D];[left;now left|left;right;now left|left;right;right;now left| |now right].
left;right;right;right;exists r,b,len;split;[|auto].
apply in_or_app;apply in_app_or in I as[I|I];[left;exact(proj1(Sub r I))|now right].
*intros r I;refine(Ygbk s t ev rec l hp r Slot Origin _(Safe r(proj2(Sub r I)))).
destruct Common as(prior& (rn&_&_&_&_&_&_&Ext&_) &_).
intros c k;exact(YQ5 s hp r c k(proj1(proj1(proj1(Ext hp old fresh warm Lay))r(in_or_app _ _ _(or_introl I))))).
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
refine(YiZ s t hp top ws item C0(proj1 Span)_ Dom Byte _).
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,s)(proj1 Ms)eq_refl _ _ Call).
- intros base len a W Fit;apply Keep;right;right;exists base,len;auto. }
intros(w&q&b&len&c&k&Cq&Alloc&Seg&Low&Above&Bad).
destruct(live_cache_unique t ws item w q Ct Cq)as(-> & ->).
destruct(Ygbj s t ev rec l hp Slot Origin b len Alloc)as[Prev|Fresh].
+apply(Clear ev E);exists ws,item,b,len,c,k;auto 8.
+destruct Cache as(h&H0&_&_&Ws&C0).
unfold Yn in H,H0;rewrite H in H0;injection H0 as<-.
destruct(YlJ s hp ws item Ws C0 c k(or_intror Seg))as(_&_&End).
apply Bad;right;lia.
Qed.
End Qc6f.
Module Qc6g.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QjI BBCopy Qlz Qbk7 Qnd QbOX QbYk QbWX QbSI QbYa QzT QBe QbOY QoP QbaR QbhH QbaS QbTt QbNw QDp Qas QT QYJ Qan QzJ QbQw QmN QaF QaG QaE Qgo Qos Qyl QQ QaH QwD Qai QJ QY QaQ QN QG Qay Qd3.
Import QbTj.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhW5 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YD bs)+64<=w2n log ->YNJ start pl ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+32<=w2n pl ->YfyS s bs tx pl ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Kpl Target((Res&Pack) &Clear&Capacity)Layout.
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Sys Path At Time AtHead)as(Arena&Ready&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(Yvx s ev Buf Arena(Ready ev E))as(H32&_&_&Al&_).
destruct(Target ev E)as(cm&target&PC&Fit&Ptr&Cell&Where).
assert(K:Yem s bs tx target).
{ destruct Where as[LowT|Known];[exact(Yddc s bs pl rows n bo arr tx log _ msg fence first target(proj1 Ix)LowT)|exact Known]. }
pose proof(proj2(Ygr s bs tx target(proj2(proj2(proj1 Ix)))K))as Account.
destruct(YMR s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0&Live0&Safe).
destruct(YfzU s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:Yhi bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(Yglr input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target D M Base Sys(reached_trans _ _ _ _ _ _ Path At)Time U P Sponge Nib(or_introl Early)PL KeyGap After O BA Low Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key ltac:(right;split;[exact Fit|right;lia])Ptr Cell Account Work Prefix Sep Loc Rows Before Fetch Call)as KeptRegions.
assert(Transfer:Yfm s t bs tx msg fence first).
{ intros X0 R0;exists X0;split;[exact(KeptRegions X0 R0)|auto]. }
destruct(YgHB input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target D M Base Sys(reached_trans _ _ _ _ _ _ Path At) (ex_intro _ driver Path)Time U P Sponge Nib Early PL KeyGap After O BA Low Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key Fit ltac:(right;lia)Ptr Cell Account Work PW Placed Loc Prefix Sep Rows Before Fetch Call)as(RowsT&Pt&next&Ct&GapT&LocT&Carry).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.
pose proof(reached_trans _ _ _ _ _ _ Path At)as Site.
destruct(YgEF input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower D M Base Sys Site Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Time U P CacheHead Fetch Call)as((((Et&_) &_) &_) &_).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
assert(Keep:forall x,Yev s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros x Own High.
destruct(YFC s root stack ev rec tail l hp N X Hp Hi x Own High)as(Cls&Hand&Unt&Rx&Watch).
exact(YgUS input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower x D M Base Sys Site Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Time U P CacheHead Fetch Call Cls Rx Hand Watch). }
pose proof(YgRH s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(Yfz8 s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcH t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
assert(Owned:exists owns,Y7 s bs tx msg fence first owns/\owns data(8*cap)).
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
refine(Y6g t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items _ _).
+exact RowsT.
+intros r I region len c z Alloc Seg;exact(Safe r(proj2(Both r I))region len c z(Stable region len Alloc)Seg).
- intros e Ae;rewrite(Id e Ae).
exact(YgrG s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C(Res ev E) (proj1 Prefix)Loc(Clear ev E) (Carry hp Hp) (proj1 Ct)Stable).
Qed.
End Qc6g.
Module Qc6h.
Import QcY Qd1 Qb9f.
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
Import QEg Qjo Qhc QbUV Qyu QzT Qb3 Qui QbOH QbUW QbUX QbUh QbUd QbUe QFj QbNw QbhC Qh1 Qas QZ QT QU Qan Qvx Qao QaE QdH QQ Qa9 QtS Qb9j Qac Qai Qaq QJ QbX Qeh Qab QY QN SiteTracker QG Qay Qby Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YhW6 input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfn h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache -> (w2n target+20<=w2n bs \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64)) ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yb2 x bs tx ->Ycb x t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib PW Placed Loc Position Gh Rh At Here En Run Time Ix.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YNb h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(YBW pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(YgIV input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target YpR read_args op ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)as((Gz&Rz) &_).
destruct(YgIR head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b YpR read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YgIS h u ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell Visit)as Tu.
destruct(YN3 u target read_args op ol ort(Ydb _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(Yhn h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgGr input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(YiX u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcX u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&_).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(YgI9 z bs pl rows n bo arr tx log builder msg fence first target RMz(proj2(Yd1 x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgIH x target args p ls rt(Ydb _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
apply(Yfc x c t bs tx msg fence first(Ya4 x c bs tx msg fence first eq_refl)).
exact(Yglm input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Ax(All _ _ At)Order PL Gap After O BA Low(YiX z c bs target Close Kz) (YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz)GapZ(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcX z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time).
Qed.
End Qc6h.
Module Qc6i.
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
Import QEg Qjo Qbhr QzT Qb3 Qui QbUd QbUe QFj QbNw Qh1 Qas QZ QT Qan Qvx Qao QaE QdH QQ Qa9 QtS Qb9j Qac Qai Qaq QJ QbX QY QN SiteTracker QG Qay Qby Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhW7 input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfn h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage_original")args ->QJ.entry_call x(strlit "get_storage_original")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Ycb x t bs tx msg fence first.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep Gh Rh At Here En Run Time.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YgIR head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b site args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache At Here)as(_&Gx&Rx&Cx&Keys&Shape).
subst site.
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YgIS h x ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell At)as T.
destruct(YN3 x target args p ls rt(Ydb _ _ _ _(proj1 M)At)T Here En)as(-> &Addr).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
apply(Yfc x c t bs tx msg fence first(Ya4 x c bs tx msg fence first eq_refl)).
exact(YgnU input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Sponge Nib Work Addr(All _ _ At)Order PL Gap After O BA Low(YiX x c bs target eq_refl(Keys target Key)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx)Sep(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx) (YcX x c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Rx)Run Time).
Qed.
End Qc6i.
Module Qc6j.
Import Qau Qb9e QcY Qd1.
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
Import QbUv Qbh8 QEg Qjo QbNO QbOI Qhc QNq Qyu QzT Qb3 Qui QbVC Qbhp QbNm QbOH QbUW Qc6h QbUX QbUZ QbUu QbUa QbUh Qc6i QbUq QbUd QbVG QbVI QFj QbNw QbNt QbhE QbVL Qh1 QaX0 Qas QZ QT QxH Qck Qw6 Qan Qvx Qao QgY QaE QaU QzL QdH QQ Qa9 QtS Qac Qai QJ QbX Qeh Qab QY Qnl QaQ QN Qau SiteTracker QG Qay Qby Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YhW8 input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior address lo items ev kb a b ws cache cm target r X:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s L=>YbL s bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfn h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yav(YKr pl)cache ->w2n target+20<=w2n bs ->w2n log+YP<=w2n bo ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache ->G h ->R h items ->Yb2 h bs tx ->evaluate(opcode,h)=(r,t) ->Yah r ->lower<=clock t ->Y7 h bs tx msg fence first X ->(forall q,List.In q items ->Yav X q) ->G t/\Y7 t bs tx msg fence first X/\exists L,R t L/\(forall q,List.In q L ->Yav X q).
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib OriginHead Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib InputGap Target LB LF Older Above Packet PW Ph Loc Gh Rh Ih Run Good Time RH Away0.
assert(Position:w2n target+20<=w2n bs \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64))by now left.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
assert(Forest:exists beg last,88<=beg/\Ysk h ws bs beg last).
{ pose proof(proj1 Links)as(hp&_&_&_&Hp&_&Limit&BT&TF&FM&MF&FH&Bs&_).
pose proof(proj1 Cache)as(_&_&_&_&_&W&_).
destruct Ph as(beg&last&Min&tab&bound&kinds&live&child&_&_&_&Graph).
exists beg,last;split;[exact Min|].
refine(YfyK h h ws bs beg last bound kinds live child Graph Bs _ W(fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
set(RO:=fun u:state 64 HostMemory.HostMemory=>Y7 u bs tx msg fence first X).
set(Inv:=fun u=>G u/\RO u/\exists L,R u L/\(forall q,List.In q L ->Yav X q)).
refine(YgIl h t ev Inv r lower M Ev Fr _ _(conj Gh(conj RH(ex_intro _ items(conj Rh Away0))))Run Good Time).
- intros x y Mx Op(Gx&RX&L&Rx&Ax).
split;[exact(YPv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y Mx Op Gx)|].
split;[|exists L;exact(conj(YzE x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After Op Rx)Ax)].
destruct Op as(Gl&Dm&B&W).
refine(Yje x y bs tx msg fence first X RX Dm B _ W);intros;now rewrite Gl.
- intros site f args x p ls rt v z In At Here(Gx&RX&L&Rx&Ax)En Body Bound.
assert(Keep:(G z/\ R z items) /\(Yb2 x bs tx ->Yb2 z bs tx) ->Ycb x z bs tx msg fence first ->Inv z)by(intros((A&B) &_)Cz;exact(conj A(conj(Cz X RX)(ex_intro _ items(conj B Away0))))).
cbn[YXB List.map List.In]in In.
assert(Split:prefix_call f=true \/f=strlit "warm_storage_key" \/f=strlit "get_storage_original" \/f=strlit "get_storage" \/f=strlit "set_storage").
{ destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];[left;reflexivity|left;reflexivity| | | | ];right;auto. }
destruct Split as[Allowed|[->|[->|[->| ->]]]].
+ {
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCJ At))Ev)as Ex.
destruct(YH6 h x z ev kb bs site f args p ls rt v M Kb Fit ltac:(pose proof(w2n_lt log);lia)At Here Allowed En Body Ex(All site x At))as(Gl&Eff).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
destruct(Yfwd head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x z prior(n2w 0)address lo L kb Mx Gx Rx KeyHead K88 Kpl Order PL Gap After O BA Low Gl Dom Byte)as(Gz&Rz&_&CacheZ).
- destruct Eff as[S|W];[left|now right].
intros ptr H;apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia.
- split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
pose proof Rx as(_& (_&_&_&_&_&RM&_) &_).
refine(YJM x z kb bs pl rows n bo arr tx log builder msg fence first RM K88 ltac:(lia)Order Gl Dom Byte _ X RX).
intros ptr H Buf Block;destruct Eff as[S|[W|W]];[apply S;intro Bad;pose proof(YuF ev ptr Fr Bad);lia|exact(W ptr Buf)|exact(W ptr Block)]. }
+destruct(proj2(YgIQ head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache)x site args p ls rt v z At Here En Body)as(Post&Iwarm&c&d&_& (fl&Car) &ML).
pose proof(path_mapped _ _ _ _ M(Yaa _ _ _ _ At))as Mx.
pose proof(eq_trans(proj2(YpE _ _(proj1 active_writer_table)_ _ _ _(proj1 M)YCJ At))Ev)as Ex.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yw2)as ->.
set(e:=set_locals ls(dec_clock x))in*.
destruct(Yfws head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl c d prior(n2w 0)address lo L v Mx Fr Ex(All site x At) (Yi2 x e fl ev c d eq_refl Car)ML Order PL Gap After O BA Low(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx) (YcX x e bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After eq_refl Rx)Body)as(Wz&Gz&Rz&_&Cz).
split;[exact Gz|split;[|exists L;exact(conj Rz Ax)]].
exact(Yglo head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop ev fl c d prior(n2w 0)address lo L v ltac:(lia)Mx Fr Ex(All site x At) (Yi2 x e fl ev c d eq_refl Car)ML Order PL Gap After O BA Low(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x e eq_refl Gx) (YcX x e bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo L Before After eq_refl Rx)Body X(Ya4 x e bs tx msg fence first eq_refl X RX)).
+apply Keep.
*exact(YgIV input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh At Here En Body Bound).
*exact(YhW7 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep Gh Rh At Here En Body Bound).
+assert(Ix:Yb2 x bs tx).
{ destruct(YNb h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Body)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgIm head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache YpR u read_args M Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Cache Gh Rh Ih Visit Called)as(_&_&Iu).
apply(Yd1 end0 x bs tx Close).
exact(proj2(YgIV input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache cm target YpR read_args op ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)Iu). }
apply Keep.
2:{ exact(YhW6 input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib PW Ph Loc Position Gh Rh At Here En Body Bound Ix). }
destruct(YgIf input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Position ltac:(lia)Forest Gh Rh At Here En Body Bound)as(Post&CurIx&_);exact(conj Post CurIx).
+pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
destruct(YgJI h x ev cm target kb site args p ls rt M Fr Ev Kb Fit Top Away Ptr Cell At Here En)as(-> &Addr&KeyArg).
set(y:=set_locals ls(dec_clock x))in*.
destruct(YgJO input ctxt s0 k lower sys head h t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior(n2w 0)address lo items ev kb a b ws cache cm target r site x args D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib InputGap Position PW Ph Loc Gh Rh Ih Run Time At Here)as(_&R0&Ix&P0&q&C0&S0&Loc0).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Site.
pose proof(YcX x y bs pl rows n bo arr tx prior log(n2w 0)address builder msg fence first lo items Before After eq_refl R0)as Ry.
destruct(YgJ8 input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v ws q D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx) (YDc y bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Ry)PL Before After LB BA LF Sponge Nib OriginHead(Yd1 x y bs tx eq_refl Ix)Target Addr KeyArg Work(YoP x y ws bs eq_refl P0) (YcT x y ws q kb bs pl rows n bo arr tx log builder msg fence first eq_refl C0)S0 Kpl Older Above Packet Body Bound)as(Gz&_).
destruct(YgnR input ctxt s0 k lower sys head y z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first prior kb address lo items target v X D Map Sys(reached_trans _ _ _ _ _ _ Hit Site)U P(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x y eq_refl Gx) (YDc y bs pl rows n bo arr tx prior log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Ry)PL Before After LB BA LF Sponge Nib OriginHead(Yd1 x y bs tx eq_refl Ix)Target Addr KeyArg(Ya4 x y bs tx msg fence first eq_refl X RX)Away0 Kpl Older Above Packet Body Bound)as(RZ&next&Wz&SepZ).
split;[exact Gz|split;[exact RZ|exists next;split;[|exact SepZ]]].
refine(YDc z bs pl rows n bo arr tx prior log kb(n2w 0)address builder msg fence first lo next _ Wz).
change(w2n(n2w 0:word 64))with 0;lia.
Qed.
End Qc6j.
Module Qc6k.
Import Qb9f Qno.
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
Import QEg Qjo QbOI Qhc QbTu QzC QbNN Qyu QbTy QzT QBe Qb3 Qui QbNE QbUM QbOH QbUN Qc6j QbUU QbUq QbUd QbVG QbUG QbVP QbUe QbO0 QbVI QFj QbNw QbVQ QbTz Qh1 QaX0 Qas QZ QT Qag QYJ Qe0 QSn Qayw Qayv Qan Qvx QaF Qao Qzy QaE QaxN QdH QQ QxJ Qb9j Qac Qai Qcn Qaf Qc4 QJ QaV QbX Qeh Qab Qaj QY QaxM QaQ QN Qau SiteTracker Qds QG Qay Qby Qae Qd3 Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem YhW9 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target X items ws cache:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->(exists p,reached main sys p head) ->YNJ start pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yb2 s bs tx ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n pl<=w2n cm ->w2n cm+40<=scratchStart ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->w2n target+20<=w2n bs ->Ya6 start ws ->w2n pl+64<=w2n ws ->Ych s ws bs ->Ylc pl bs msg cache ->YbS s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->Y7 s bs tx msg fence first X ->(forall q,List.In q items ->Yav X q) ->Ya7 t ev rec/\Y7 t bs tx msg fence first X/\ exists L,YbL t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\ (forall q,List.In q L ->Yav X q).
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib HeadPath Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run RX Away0.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGw;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
destruct HeadPath as(phead&AtHead).
pose proof(Yka input ctxt s0 k sys phead head D Sys AtHead)as OriginHead.
assert(KeyHead:FLOOKUP(globals head)Yeu=Some(ValWord kb)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YBW pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
pose proof(Early kb Init)as Kpl.
assert(Away:w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32)by(right;lia).
assert(Below:w2n pl<=w2n ws)by lia.
assert(Forest0:exists beg last,88<=beg/\Ysk s ws bs beg last).
{ pose proof(proj1 Prefix)as(_&_&_&_&_&W&_).
destruct Placed as(beg&last&Min&tab&bound&kinds&live&child&_&_&_&Graph).
exists beg,last;split;[exact Min|].
refine(YfyK s s ws bs beg last bound kinds live child Graph Bs _ W(fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
destruct Forest0 as(beg&last&Lbeg&Forest).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
set(Post:=fun items=>Y7 t bs tx msg fence first X/\(forall q,List.In q items ->Yav X q)).
set(Q:=fun items(x:state 64 HostMemory.HostMemory)=>memaddrs t=memaddrs x ->be t=be x -> (forall name,List.In name YmU ->FLOOKUP(globals t)name=FLOOKUP(globals x)name) -> (forall a,w2n a+8<=scratchStart ->memory t a=memory x a) ->Post items).
assert(KeepQ:forall items x y,YVo x y ->(forall a,w2n a+8<=scratchStart ->memory y a=memory x a) ->Q items x ->Q items y).
{ intros L0 x y Frame W H Dm Byte Keys Words.
apply H;[rewrite Dm|rewrite Byte|intros name I;rewrite Keys by exact I|intros q L;rewrite Words by exact L;exact(W q L)];destruct Frame as[Eq|(_&D' &B' &K' &_)];try assumption.
- exact(f_equal(@memaddrs 64 _)Eq).
- exact(f_equal(@be 64 _)Eq).
- now rewrite(f_equal(@globals 64 _)Eq:globals y=globals x).
- apply K';apply in_or_app;now left. }
assert(Result:(exists L,YbL t bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo L/\Q L t) /\Ya7 t ev rec).
2:{ destruct Result as((L&Rt&Qt) &St).
destruct(Qt eq_refl eq_refl(fun _ _=>eq_refl)(fun _ _=>eq_refl))as(RtX&AtL).
exact(conj St(conj RtX(ex_intro _ L(conj Rt AtL)))). }
refine(YgHv Q KeepQ main sys s t ev rec bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo Path Fetch Ms Fr Gap(YcS s ev rec(proj1 Live))Before After _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Yry s h ev rec Data Live)as Stack.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeu=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(Fh:Ysk h ws bs beg last).
{ change(Ysk(Yj h)ws bs beg last);rewrite Eq;exact Forest. }
pose proof(proj2(YgHC h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (Yd1 s h bs tx Eq Reads)Position))as BK.
destruct(YhW8 input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first address lo items ev kb a b ws cache cm target r X D M Sys Body U P Sponge Nib OriginHead Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Room Away Ptr Cell BK Ch Sep OriginHead InputGap Position O LowFloor Older Above Packet PW(YoP s h ws bs Eq Placed)Loc Gh Rh(Yd1 s h bs tx Eq Reads)Eval Good End(Ya4 s h bs tx msg fence first Eq X RX)Away0)as(Gy&RY&L0&Ry&Ay).
split.
{ exists L0;split;[exact Ry|].
intros Dm Byte Keys Words;split;[|exact Ay].
pose proof RY as(top&_&_&_&H&A&Lim&_).
refine(Yt7 y t bs tx msg fence first X top top RY _).
constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Lim)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact Dm|exact Byte|].
intros addr Bound;apply Words;exact(N.le_trans _ _ _ Bound Lim). }
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YD bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
refine(YgJV h y ev rec r lower kb bs Mh Fr Kh Fit RoomSk(fun q u L=>Sk q u(Yaa _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px En Call Bound.
- destruct(proj2(YgIQ head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)as(_&_&c&d&Tables).
exact(Yfx7 x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))Fr Px Tables(Sk _ _(Yaa _ _ _ _ At))Order En Call).
- destruct(YgIR head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YgIS h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Room Away Ptr Cell At)as T.
destruct(YN3 x target args p ls rt(Ydb _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
pose proof(proj2(YgHC h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (Yd1 s h bs tx Eq Reads)Position))as BlockKey.
set(c:=set_locals ls(dec_clock x))in*.
exact(YgHK input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Fr(Yrh x c ev rec eq_refl Px) (YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (YiX x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
- pose proof(proj2(YgHC h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (Yd1 s h bs tx Eq Reads)Position))as BlockKey.
destruct(YgIf input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead KeyHead InputGap(or_introl Position)Below(ex_intro _ beg(ex_intro _ last(conj Lbeg Fh)))Gh Rh At Here En Call Bound)as(_&_&Stay).
exact(Stay rec Base Bs0 Px).
- pose proof(proj2(YgHC h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (Yd1 s h bs tx Eq Reads)Position))as BlockKey.
destruct(YgJW input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead InputGap(or_introl Position)Below(ex_intro _ beg(ex_intro _ last(conj Lbeg Fh)))Gh Rh(Yd1 s h bs tx Eq Reads)Eval End At Here)as(Gx&Rx&Ix).
destruct(YgJI h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Room Away Ptr Cell At Here En)as(-> &Addr&KeyArg).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcX x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
destruct(YgHC c bs pl rows n bo arr tx log builder msg fence first target(YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc) (proj2(proj1(proj2 Gc))) (Yd1 x c bs tx eq_refl Ix)Position)as(Phase&Block).
destruct(YgI8 input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v D M Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Gc(YDc c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr KeyArg Call Bound)as(mid&lastWrite&WidthQuery&KeepQuery&Mm&Gm&Rm&Target&KeyM&Outer&Tail&Exit).
destruct(YgHn head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v Mm Gm Rm Before After Target KeyM Outer Tail)as(en&fin&hp0&outer&registry&count&WidthLookup&Frame&Me&Ge&Re&A&K&T&Selected&Update&Finish).
apply(Yrh fin z ev rec(eq_trans Exit Finish)).
exact(YgHu en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After ltac:(lia)A K T(WidthLookup(WidthQuery(YgHL x args ls rt(Ydb _ _ _ _(proj1 Mh)At)En)))Fr(Yrh mid en ev rec Frame(KeepQuery ev rec Fr(Yrh x c ev rec eq_refl Px)))Update).
Qed.
End Qc6k.
Module Qc6l.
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
Import QaC QaD Qba3 Qba5 QbU5 QbUL QbUK QbUG QbTz Qez Qas Qag QU QPq QQJ Qvx Qao Qa7 QaE QQ QbB QaK QN Qau QGL QF7 Qae QcN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import panProps.
Import Parameters.
Theorem YhWA {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first prior kb address lo items hp outer registry count target ret:let builder:=BuilderKeyBuffer buf in mapped s ->YbL s bs pl rows n bo arr tx prior log kb address builder msg fence first lo items ->YG4 s tx prior log kb address lo items hp outer registry count ->w2n log+YP<=w2n tx ->w2n target<=w2n log ->Ya s(strlit "addr")target ->Ya s(strlit "key")kb ->Ya s(strlit "outer")address ->YF8 s ->evaluate(Yru,s)=(Some(panSem.Return ret),t) ->forall watch,scratchStart<=w2n watch ->memory t watch=memory s watch.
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
- destruct(YeXK s bs pl rows n bo arr tx log builder msg fence first hp old fresh warm outer Lay(proj2 Slot)Ro)as(InO&Apart).
pose proof(YgHs s tx hp log kb outer registry target Live Low)as Q.
set(rest:=YUE outer active).
assert(Group:Ydd s hp owns(outer::(items++rest))).
{ apply(YxQ s hp owns(items++active));[|exact Gr].
intros q[<-|I0];apply List.in_or_app;[right;exact InO|].
apply List.in_app_or in I0 as[I0|I0];[left;exact I0|right;exact(proj1(proj1(YsT _ _ _)I0))]. }
assert(Diff:forall q,List.In q(items++rest) ->Yq outer<>Yq q).
{ intros q I0;apply List.in_app_or in I0 as[I0|I0];[exact(not_eq_sym(Ne q outer I0 InO))|exact(not_eq_sym(proj2(proj1(YsT _ _ _)I0)))]. }
destruct(YaE YBo _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YBo in Sel;rewrite evaluate_eqn in Sel;cbn[evaluate_body]in Sel;rewrite Miss in Sel;change(evaluate(Yqs,s)=(None,u))in Sel.
destruct(YgHV s u hp log outer target owns(items++rest)M H Base Al Fit J Cap Ro Q Table Addr Group Diff Bounds Log Sel)as(h&row&src&PtrU&A&Grow&Id&Width&New&Size&Ready&Empty&Name&Loc&Gu&Nu&Keep&Rest).
assert(Stable:forall k,Y7R k ->keeps_key k Ydx Yqs=true ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k(_&Closed)Checked;exact(Yap _ _ Closed(_,s)(proj1 M)Checked _ _ Sel). }
destruct journal_globals_fixed as(Jf&Cf).
rewrite<-(YgTs s u tx hp log kb outer registry target M Live Room Table Addr Sel watch High).
refine(YgTr u t h log src kb ret(YI _ _ _ _ Sel M)PtrU(proj2 Grow)Ready ltac:(rewrite New;lia)ltac:(lia)_ ltac:(rewrite(Stable _ Jf eq_refl);exact J)ltac:(rewrite(Stable _ Cf eq_refl);exact Cap)Name ltac:(unfold Ya;rewrite Loc by discriminate;exact K)Tail watch High).
intros value Read;eapply Four;rewrite Loc in Read by discriminate;exact Read.
- destruct(Each r I)as(Tr&Earlier&Far&_).
destruct(YaE YBo _ s t ret eq_refl Run)as(u&Sel&Tail).
unfold YBo in Sel;rewrite evaluate_eqn in Sel;cbn[YEK evaluate_body eval]in Sel;rewrite Pair in Sel.
change(evaluate(Assign Local(strlit "inner")(RField 1(Var Local(strlit "m"))),s)=(None,u))in Sel.
destruct(YcZ _ _ _ _ Sel)as(value&E& ->);cbn[eval]in E;rewrite Pair in E.
change(Some(ValWord(Yq r))=Some value)in E;injection E as<-.
set(u:=set_var(strlit "inner")(ValWord(Yq r))s)in*.
assert(T:Ya u(strlit "inner")(Yq r))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ku:Ya u(strlit "key")kb)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
refine(YgTr u t hp log r kb ret M H Fit(YiL s u hp r eq_refl Tr)Far Room _ J Cap T Ku Tail watch High).
intros val Read;eapply Four;unfold u in Read;cbn[set_var set_locals locals]in Read;rewrite FLOOKUP_UPDATE in Read;exact Read.
Qed.
End Qc6l.
Module Qc6m.
Import QcY Qd1 Qb9f.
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
Import QEg Qjo QbZk Qhc QbUV Qyu QzT Qui QbOH QbUW QbUX QbUh QbUd QbUe QFj QbNw Qh1 Qas QZ QT QU Qan Qvx Qao QaE QdH QQ Qa9 QtS Qb9j Qac Qai Qaq QJ QbX Qeh Qab QEv QY QN SiteTracker QG Qay Qby Qd3 Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation opcode:=(Yh guestFn_op_sstore).
Local Abbreviation original:=(Yh guestFn_get_storage_original).
Theorem YhWB input ctxt s0 k lower sys head h x t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target site args p ls rt v sp watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let R:=fun s=>YbL s bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items in mapped start ->reached QG.entry_call start main sys ->reached main sys(Yh guestFn_op_sstore)h ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->Ya6 start ws ->Ydh h bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals h)(strlit "ev")=Some(ValWord ev) ->YH ev ->FLOOKUP(globals h)(strlit "evm_key_buf")=Some(ValWord kb) ->FLOOKUP(globals head)(strlit "evm_key_buf")=Some(ValWord kb) ->88<=w2n kb ->w2n kb+128<=w2n pl ->Yal bs tx ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor -> (forall q u,lreach(Yh guestFn_op_sstore)h q u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))) ->w2n cm+40<=scratchStart ->(w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32) ->Yl h ev 112=Word cm ->Yl h cm 32=Word target ->Yfn h bs target ->YbS h ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->w2n pl+64<=w2n ws ->Ych h ws bs ->Ylc pl bs msg cache -> (w2n target+20<=w2n bs \/ (w2n Yy<=w2n target/\ w2n target+20<=dimword 64)) ->G h ->R h ->lreach(Yh guestFn_op_sstore)h site x ->YN site(strlit "get_storage")args ->QJ.entry_call x(strlit "get_storage")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),t) ->lower<=clock t ->Yb2 x bs tx ->base_addr start=n2w sourceBase ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->YmG sp(globals x) ->scratchStart<=w2n watch ->w2n sp<=w2n watch ->memory t watch=memory x watch.
Proof.
intros D start main builder G R Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb KeyHead K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib PW Placed Loc Position Gh Rh At Here En Run Time Ix Base Bs HighPtr High Below.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Hit))as M.
destruct(YNb h x site args At Here)as(-> &u&op&ol&ort&value&z&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj z)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock z).
{ pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock t<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eq:clock x=clock z)by(rewrite Resume;reflexivity);lia. }
pose proof(proj1 Links)as(hp&_&_&_&_&_&Lim&BT&TF&FM&MF&FH&_).
pose proof(YBW pl bs msg cache ltac:(lia)ltac:(lia)Loc)as InputGap.
destruct(YgIV input ctxt s0 k lower sys head h u z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b ws cache cm target YpR read_args op ol ort value D Map Sys Hit U P Sponge Nib Work Links Ev Fr Kb K88 Kpl Order PL Gap After O BA Low All Top Away Ptr Cell Key Cache Sep HeadNib KeyHead InputGap Gh Rh Visit Called Enter Read Tz)as((Gz&Rz) &_).
destruct(YgIR head h u bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items ev kb a b YpR read_args ws cache M Links Ev Fr Kb KeyHead K88 Kpl(All _ _(lr0 _ _))Order PL Gap After O BA Low All Gh Rh Cache Visit Called)as(Slab&Gu&Ru&Cu&Keys&_).
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Lim;lia).
pose proof(YgIS h u ev cm target kb M Fr Ev Kb Fit Top Away Ptr Cell Visit)as Tu.
destruct(YN3 u target read_args op ol ort(Ydb _ _ _ _(proj1 M)Visit)Tu Called Enter)as(-> &Addr).
set(e:=set_locals ol(dec_clock u))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ Visit)Called Enter)as Original.
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
pose proof(Yhn h e ws bs cache kb pl rows n bo arr tx log builder msg fence first Cache Placed(fun a L H=>Slab a ltac:(lia)H))as Pe.
destruct(YgGr input ctxt s0 k lower sys head e z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target value ws cache kb D Map Sys(reached_trans _ _ _ _ _ _ Hit Original)U P Sponge Nib Work Addr Order PL Gap After O BA Low(YiX u e bs target eq_refl(Keys target Key)) (YcT u e ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cu)Sep K88 ltac:(lia)PW Pe Loc(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop u e eq_refl Gu) (YcX u e bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After eq_refl Ru)Read Tz)as(Pz&next&Cz&GapZ&LocZ&_).
pose proof Rz as(_& (_&_&_&_&_&RMz&_) &_).
pose proof(YgI9 z bs pl rows n bo arr tx log builder msg fence first target RMz(proj2(Yd1 x z bs tx(eq_sym Close)Ix))Position)as Kz.
assert(Tx:Ya x(strlit "target")target)by(rewrite Resume;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tu).
destruct(YgIH x target args p ls rt(Ydb _ _ _ _(proj1 M)At)Tx Here En)as(-> &Ax).
set(c:=set_locals ls(dec_clock x))in*.
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Body.
exact(YgTU input ctxt s0 k lower sys head c t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop prior kbuf address lo items target v ws next kb sp watch D Map Base Sys(reached_trans _ _ _ _ _ _ Hit Body)U P Work Bs ltac:(lia)HighPtr High Below Ax(All _ _ At)Order PL Gap After O BA Low(YcT z c ws next kb bs pl rows n bo arr tx log builder msg fence first Close Cz) (YiX z c bs target Close Kz) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop z c Close Gz) (YcX z c bs pl rows n bo arr tx prior log kbuf address builder msg fence first lo items Before After Close Rz)Run Time).
Qed.
End Qc6m.
Module Qc6n.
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
Import Q4B QT QU QaF Qao QaU QQ Qbd Qaz Qcn QJ Qab Qaj QgH QN QKi Qap Qau Qf6 QdZ Qfs QfN.
Open Scope N_scope.
Import Ast.
Local Opaque evaluate Yi dispatcher guestAst.
Local Lemma sstore_route:exists n,Yge(n2w 85)dispatcher=Some(n,Some(handler_leaf(strlit "op_sstore"))).
Proof. eexists;reflexivity. Qed.
Local Lemma sstore_fn:FLOOKUP Yi(strlit "op_sstore")=Some([], (Yh guestFn_op_sstore,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YhWC {F} main(start a out:state 64 F)ev rec watch:reached main start Yz a ->eval a Yaq=Some(ValWord(n2w 85)) ->mapped a ->YH ev ->w2n rec+104<=w2n ev ->Ye9 ev rec watch -> (forall h y r,reached main start(Yh guestFn_op_sstore)h ->Yj h=Yj a ->evaluate(Yh guestFn_op_sstore,h)=(r,y) ->Yah r ->Ya7 y ev rec/\memory y watch=memory h watch) ->evaluate(Yz,a)=(None,out) ->memory out watch=memory a watch.
Proof.
intros Site Fetch M Fe Gap Hand Body Call.
set(en_d:=YaY a(n2w 85)).
pose proof(YiG main start a out _(proj1 M)Site Fetch Call)as Dispatch.
assert(Pcl:forall x y:state 64 F,Yj y=Yj x ->Ya7 x ev rec/\memory x watch=memory a watch ->Ya7 y ev rec/\memory y watch=memory a watch).
{ intros x y SF(St&Mem);split;[exact(YiI x y ev rec(f_equal(@Yx _)SF)St)|].
now rewrite(f_equal(@memory 64 _)SF:memory y=memory x). }
assert(Transfer:forall z r,evaluate(dispatcher,en_d)=(r,z) ->Yah r ->Ya7 z ev rec/\memory z watch=memory a watch).
2:{ destruct(YaB YE Yz a)as(k&W).
destruct(Yg2 a out _ k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h0&Run&Handler&H&_)]).
- exact(proj2(Transfer z _ Run Logic.I)).
- destruct(Transfer z _ Run eq_refl)as((Ev&Cur&Empty&_) &Az).
pose proof(YI _ en_d _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught out exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Act&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YoY entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fe Gap Arg Act)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory out=memory u),(Keep2 watch Hand);exact Az. }
intros z r Run Good.
assert(Hop:Ya en_d(strlit "op")(n2w 85)).
{ unfold Ya,en_d,YaY;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct r as[[| | | |ret|tag exn|evt]|];try contradiction.
- destruct(YAR main start en_d z 85 _ _ ret sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&val&Visit&Eq&Eval&Fin).
apply(Pcl y z Fin);rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval Logic.I).
- change(tag=strlit "EvmErr")in Good;subst tag.
destruct(YAQ main start en_d z 85 _ _ exn sstore_route sstore_fn(proj1 M)Hop Dispatch Run)as(h&y&Visit&Eq&Eval&Fin).
apply(Pcl y z Fin);rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory a);exact(Body h y _ Visit Eq Eval eq_refl).
Qed.
End Qc6n.
Module Qc6o.
Import Qb9f QcY Qd1.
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
Import QbUv QEg Qjo QbOI Qhc Qba2 QbTu QzC QbNN Qyu QbTy QbZi QzT QBe Qui QbUM Qc6l QbOH QbUW QbUX Qc6m QbZd QbUh QbUq QbUd QbVG QbUG QbUe QbO0 Qc6n QbaL QbVI QFj QbNw QbFL QbVQ QbTz Qh1 QaX0 Qas QZ QT Qag QYJ QdZ FirstDirectRows QSn Qw6 Qayw Qayv Qan Qvx QaF Qao Qzy QgY QaE QaxN QdH QQ Qb9j Qac Qai Qaf Qc4 QJ QaV QbX Qeh Qab Qaj QY QaxM QN SiteTracker QG Qay Qby Qd3 Qad.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Theorem sstore_dispatch_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target items ws cache watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->(exists p,reached main sys p head) ->YNJ start pl ->w2n pl+64<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yb2 s bs tx ->YH ev ->w2n rec+104<=w2n ev ->Yid s ev rec ->Ydh s bs pl rows n bo arr tx log builder msg fence first ev a b ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n pl<=w2n cm ->w2n cm+40<=scratchStart ->Yl s ev 112=Word cm ->Yl s cm 32=Word target ->w2n target+20<=w2n bs ->Ya6 start ws ->w2n pl+64<=w2n ws ->Ych s ws bs ->Ylc pl bs msg cache ->YbS s ws cache kb bs pl rows n bo arr tx log builder msg fence first ->Yhi bs pl bo tx log msg fence items cache ->YbL s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items ->G s ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->YMf ev watch ->scratchStart<=w2n watch ->w2n rec<=w2n watch ->Ye9 ev rec watch ->memory t watch=memory s watch.
Proof.
intros D start main builder G M Base Sys Path Time U P Sponge Nib OriginHead(phead&AtHead)Early PL KeyGap After O BA LowFloor Older Above Packet Reads Fr Gap Live R K0 PC Room Ptr Cell Position Work PW Placed Loc Prefix Sep Rows Gs Fetch Run Off High Level Hand.
pose proof(reached_trans _ _ _ _ _ _ Sys Path)as Site.
pose proof(proj1 R)as(hp&_&_&_&Hp&_&Top&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D Site Bs Ts BT ltac:(lia))as Order.
destruct(YIi input ctxt s0 k sys D Sys)as(bs0&Bs0&All).
destruct(All _ _ Path)as(Bs' &_);rewrite Bs in Bs';injection Bs' as<-.
assert(Fresh:reached QG.entry_call start Qc4.fresh_tx_call sys).
{ eapply reached_child;[exact Sys|unfold main;rewrite YGw;constructor]. }
destruct(YHX start sys Qc4.fresh_tx_call M Base ltac:(vm_compute;reflexivity)Fresh)as(kb0&Low&_&Init&Ksys&_).
destruct evm_startup_checks as(_&_&Stable&_).
destruct fresh_checks as(_&_&Keep).
assert(Key:FLOOKUP(globals s)Yeu=Some(ValWord kb0)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep Path));exact Ksys. }
pose proof(path_mapped _ _ _ _ M Site)as Ms.
rewrite K0 in Key;injection Key as<-.
rename K0 into Key.
assert(KeyHead:FLOOKUP(globals head)Yeu=Some(ValWord kb)).
{ rewrite(proj2(Yai _ _ Stable _ _ _ _(YJ _ _(proj1 M)_ _ Sys)Keep AtHead));exact Ksys. }
pose proof(YBW pl bs msg cache ltac:(change(2701132496<=w2n pl)in Sponge;lia)ltac:(lia)Loc)as InputGap.
pose proof(Early kb Init)as Kpl.
assert(Away:w2n cm+40<=w2n kb \/w2n kb+32<=w2n cm+32)by(right;lia).
assert(Below:w2n pl<=w2n ws)by lia.
assert(Forest0:exists beg last,88<=beg/\Ysk s ws bs beg last).
{ pose proof(proj1 Prefix)as(_&_&_&_&_&W&_).
destruct Placed as(beg&last&Min&tab&bound&kinds&live&child&_&_&_&Graph).
exists beg,last;split;[exact Min|].
refine(YfyK s s ws bs beg last bound kinds live child Graph Bs _ W(fun _ _=>eq_refl)).
exists hp;split;[exact Hp|lia]. }
destruct Forest0 as(beg&last&Lbeg&Forest).
assert(K88:88<=w2n kb)by(change sourceBase with 2701131776 in Low;lia).
assert(Before:w2n bs+80<=w2n log)by(destruct Order;lia).
refine(YhWC main sys s t ev rec watch Path Fetch Ms Fr Gap Hand _ Run).
intros h y r Body Eq Eval Good.
change(reached main sys(Yh guestFn_op_sstore)h)in Body.
change(evaluate(Yh guestFn_op_sstore,h)=(r,y))in Eval.
pose proof(f_equal(@Yx _)Eq:Yx h=Yx s)as Data.
pose proof(YnM s h bs pl rows n bo arr tx log builder msg fence first ev a b Data(f_equal(@memaddrs 64 _)Eq)(f_equal(@be 64 _)Eq)R)as Ready.
pose proof(Yry s h ev rec Data Live)as Stack.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h Eq Gs)as Gh.
pose proof(YcX s h bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After Eq Rows)as Rh.
pose proof(YcT s h ws cache kb bs pl rows n bo arr tx log builder msg fence first Eq Prefix)as Ch.
assert(Kh:FLOOKUP(globals h)Yeu=Some(ValWord kb))by(rewrite(f_equal(@globals 64 _)Eq:globals h=globals s);exact Key).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Body))as Mh.
assert(Sk:forall p u,reached(Yh guestFn_op_sstore)h p u ->FLOOKUP(globals u)sk_key=Some(ValWord(YD bs))).
{ intros p u At;exact(proj2(All p u(reached_trans _ _ _ _ _ _ Body At))). }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ Body))as End;rewrite Eval in End.
unfold Yl in Ptr,Cell;rewrite<-(f_equal(@memory 64 _)Eq:memory h=memory s)in Ptr,Cell.
assert(Fh:Ysk h ws bs beg last).
{ change(Ysk(Yj h)ws bs beg last);rewrite Eq;exact Forest. }
pose proof(proj2(YgHC h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (Yd1 s h bs tx Eq Reads)Position))as BK.
assert(Fit:w2n kb+32<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
assert(RoomSk:w2n(YD bs)+52<=scratchStart)by(change(w2n Yy)with scratchStart in Top;lia).
pose proof(proj1(proj2(proj1 Stack)))as(base&cap&sp&_&_&Sp&LeSp&_).
assert(BelowSp:w2n sp<=w2n watch)by lia.
refine(YgUL h y ev rec r lower kb bs watch sp Sp Off High Mh Fr Kh Fit RoomSk(fun q u L=>Sk q u(Yaa _ _ _ _ L))_(proj1(proj1 Stack))Eval Good End).
intros site f args x p ls rt v z[<-|[<-|[<-|[<-|[]]]]]At Here Px Sx En Call Bound.
- destruct(proj2(YgIQ head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch)x site args p ls rt v z At Here En Call)as(_&_&c&d&Tables).
split;[exact(Yfx7 x z bs pl rows n bo arr tx log builder msg fence first ev rec c d args p ls rt v(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))Fr Px Tables(Sk _ _(Yaa _ _ _ _ At))Order En Call)|].
pose proof(path_mapped _ _ _ _ Mh(Yaa _ _ _ _ At))as Mx.
pose proof(QgY.lookup_body _ _ _ _ _ _ _ _ _(proj1 Mx)En Yw2)as ->.
destruct Tables as(Rx&_&Links).
pose proof(Yhb x(set_locals ls(dec_clock x))_ _ _ _ _ _ _ _ _ _ _ _ Rx eq_refl eq_refl eq_refl eq_refl)as Rx'.
exact(YfYj(set_locals ls(dec_clock x))z ev bs pl rows n bo arr tx log builder msg fence first v Mx Rx' (proj1 Px)Fr Links(Sk _ _(Yaa _ _ _ _ At))Order Call watch High).
- destruct(YgIR head h x bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b site args ws cache Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl(Sk _ _(reached_root _ _))Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Gh Rh Ch At Here)as(_&Gx&_&Cx&Keys&Shape).
subst site.
pose proof(YgIS h x ev cm target kb Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Room Away Ptr Cell At)as T.
destruct(YN3 x target args p ls rt(Ydb _ _ _ _(proj1 Mh)At)T Here En)as(-> &Addr).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
pose proof(proj2(YgHC h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (Yd1 s h bs tx Eq Reads)Position))as BlockKey.
set(c:=set_locals ls(dec_clock x))in*.
split.
+exact(YgHK input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb ev rec D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Fr(Yrh x c ev rec eq_refl Px) (YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (YiX x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
+exact(YgTS input ctxt s0 k lower sys c z bs pl rows n bo arr tx log builder msg fence first target v ws cache kb sp watch D M Base Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Work Bs0 ltac:(lia)Sx High BelowSp(YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)) (YcT x c ws cache kb bs pl rows n bo arr tx log builder msg fence first eq_refl Cx) (YiX x c bs target eq_refl(Keys target BlockKey))Addr Call Bound).
- pose proof(proj2(YgHC h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (Yd1 s h bs tx Eq Reads)Position))as BlockKey.
destruct(YgIf input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead KeyHead InputGap(or_introl Position)Below(ex_intro _ beg(ex_intro _ last(conj Lbeg Fh)))Gh Rh At Here En Call Bound)as(_&_&Stay).
split;[exact(Stay rec Base Bs0 Px)|].
assert(Ix:Yb2 x bs tx).
{ destruct(YNb h x site args At Here)as(_&u&op&ol&ort&value&end0&Visit&Called&Enter&Read&Resume).
assert(Close:Yj x=Yj end0)by(rewrite Resume;reflexivity).
assert(Tz:lower<=clock end0).
{ pose proof(evaluate_clock _ _ _ _ Call)as Le;change(clock z<=clock(dec_clock x))in Le.
assert(Sm:clock(dec_clock x)<=clock x)by(change(clock x-1<=clock x);lia).
assert(Eclk:clock x=clock end0)by(rewrite Resume;reflexivity);lia. }
destruct(YgIm head h bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache YpR u read_args Mh Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Ch Gh Rh(Yd1 s h bs tx Eq Reads)Visit Called)as(_&_&Iu).
apply(Yd1 end0 x bs tx Close).
exact(proj2(YgIV input ctxt s0 k lower sys head h u end0 bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target YpR read_args op ol ort value D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead KeyHead InputGap Gh Rh Visit Called Enter Read Tz)Iu). }
exact(YhWB input ctxt s0 k lower sys head h x z bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target site args p ls rt v sp watch D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead PW(YoP s h ws bs Eq Placed)Loc(or_introl Position)Gh Rh At Here En Call Bound Ix Base Bs0 Sx High BelowSp).
- pose proof(proj2(YgHC h bs pl rows n bo arr tx log builder msg fence first target(proj1 Ready) (proj2(proj1(proj2 Gh))) (Yd1 s h bs tx Eq Reads)Position))as BlockKey.
destruct(YgJW input ctxt s0 k lower sys head h y bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop first(n2w 0)address lo items ev kb a b ws cache cm target r site x args D M Sys Body U P Sponge Nib Work Ready(proj1(proj1(proj1 Stack)))Fr Kh KeyHead K88 Kpl Order PL KeyGap After ltac:(lia)BA ltac:(lia) (fun q u L=>Sk q u(Yaa _ _ _ _ L))Room Away Ptr Cell BlockKey Ch Sep OriginHead InputGap(or_introl Position)Below(ex_intro _ beg(ex_intro _ last(conj Lbeg Fh)))Gh Rh(Yd1 s h bs tx Eq Reads)Eval End At Here)as(Gx&Rx&Ix).
destruct(YgJI h x ev cm target kb site args p ls rt Mh Fr(proj1(proj1(proj1 Stack)))Kh Fit Room Away Ptr Cell At Here En)as(-> &Addr&KeyArg).
pose proof(YeX _ _ _ _ _ _ _ _ _(Yaa _ _ _ _ At)Here En)as Visit.
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x c eq_refl Gx)as Gc.
pose proof(YcX x c bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo items Before After eq_refl Rx)as Rc.
destruct(YgHC c bs pl rows n bo arr tx log builder msg fence first target(YkJ bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop head c Gc) (proj2(proj1(proj2 Gc))) (Yd1 x c bs tx eq_refl Ix)Position)as(Phase&Block).
destruct(YgTq input ctxt s0 k lower sys head c z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v D M Sys(reached_trans _ _ _ _ _ _ Body Visit)U P Gc(YDc c bs pl rows n bo arr tx first log(n2w 0)kb address builder msg fence first lo items ltac:(lia)Rc)PL Before After ltac:(lia)BA ltac:(lia)Sponge Nib OriginHead Phase Block Addr KeyArg Call Bound)as(mid&lastWrite&WidthQuery&KeepQuery&KeepWord&Mm&Gm&Rm&Target&KeyM&Outer&Tail&Exit).
destruct(YgHn head mid lastWrite bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first first kb address lo items target v Mm Gm Rm Before After Target KeyM Outer Tail)as(en&fin&hp0&outer&registry&count&WidthLookup&Frame&Me&Ge&Re&A&K&T&Selected&Update&Finish).
split.
2:{ rewrite(f_equal(@memory 64 _) (eq_trans Exit Finish):memory z=memory fin).
rewrite(YhWA en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v Me Re Selected After ltac:(lia)A K T(WidthLookup(WidthQuery(YgHL x args ls rt(Ydb _ _ _ _(proj1 Mh)At)En)))Update watch High).
rewrite(f_equal(@memory 64 _)Frame:memory en=memory mid).
exact(KeepWord sp watch Sx BelowSp High). }
apply(Yrh fin z ev rec(eq_trans Exit Finish)).
exact(YgHu en fin bs pl rows n bo arr tx log buf msg fence first first kb address lo items hp0 outer registry count target v ev rec Me Re Selected After ltac:(lia)A K T(WidthLookup(WidthQuery(YgHL x args ls rt(Ydb _ _ _ _(proj1 Mh)At)En)))Fr(Yrh mid en ev rec Frame(KeepQuery ev rec Fr(Yrh x c ev rec eq_refl Px)))Update).
Qed.
End Qc6o.
Module Qc6p.
Import Qno.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qbk7 Qnd QbOX QbYk QbWX QbSI QbYa QzT QBe QbkK QbOY Qc6k Qc6o QbVS QbVR QbNw QDp Qas QUP QT QYJ Qan QzJ QbQw QmN QaF Qaa QfC QaG QaE Qos QQ QaH QwD Qai QJ Qeh QY QN QG Qay Qd3.
Import QbTj.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Theorem YhWD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->reached driver head Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yvk start head s lower bs pl rows n bo arr tx log buf address msg fence first lo ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->YNJ start pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->Yb2 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YgJZ s bs pl ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->YfY t bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros D start G builder Live main M Base U P Sys Path At Time AtHead(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Reads Older Above Packet Target Layout((Res&Pack) &Clear&Capacity).
pose proof(Yka input ctxt s0 k sys driver head D Sys Path)as OriginHead.
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
destruct(YYz start sys head s lower bs pl rows n bo arr tx log buf address msg fence first lo M Base U P Sys Path At Time AtHead)as(Arena&Ready&root&stack&ev&rec&tail&l&N&X&C&Buf).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
destruct(Yvx s ev Buf Arena(Ready ev E))as(H32&_&_&Al&_).
destruct(Target ev E)as(cm&target&PC&Fit&Ptr&Cell&Where).
destruct(YMR s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0&Live0&Safe).
destruct(YfzU s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:Yhi bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(Ygrf s bs tx msg fence first ev rec tail C(Res ev E))as RX.
destruct(YhW9 input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target(YcH s ev)items ws cache D M Base Sys(reached_trans _ _ _ _ _ _ Path At)Time U P Sponge Nib(ex_intro _ driver Path)Early PL KeyGap After O BA Low Older Above Packet Reads Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key PC Fit Ptr Cell Where Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q I=>Safe q(proj2(Both q I))))as((Et&_) &RT&advanced&RowsT&Apart).
assert(Id:forall e,YF t e ->e=ev).
{ intros e Ae;unfold YF in Ae,Et;rewrite Et in Ae;now injection Ae. }
pose proof(proj1(proj1(proj2 X)))as Full.
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Limit&_).
change(w2n hp<=scratchStart)in Limit.
assert(Keep:forall x,Yev s ev x ->scratchStart<=w2n x ->memory t x=memory s x).
{ intros watch Owned High.
destruct(YFC s root stack ev rec tail l hp N X Hp Limit watch Owned High)as(_&Hand&_&Level&_).
refine(sstore_dispatch_word input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target initial ws cache watch D M Base Sys(reached_trans _ _ _ _ _ _ Path At)Time U P Sponge Nib OriginHead(ex_intro _ driver Path)Early PL KeyGap After O BA Low Older Above Packet Reads Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key PC Fit Ptr Cell Where Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ High Level Hand).
intros i I Eq;subst watch.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:forall j,j<=232 ->w2n(ev+n2w j)%w=w2n ev+j)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct(YzP s ev rec hp _(Yfi s ev rec Full)Fr Hp Owned)as[H|[H|[H|H]]];try apply(f_equal w2n)in H;cbn[List.In]in I;rewrite !Off in H by lia;lia. }
pose proof(YgRH s t ev rec Fr Full Keep)as Stable.
split;[split|split].
4:{ exact(Yfz8 s t ev rec E Id Capacity Fr Full Keep). }
- intros e Ae header data cap Slot Data Size Small Heap;rewrite(Id e Ae)in Slot.
assert(Alloc:YcH t ev data(8*cap)).
{ right;exists header,cap;auto 8. }
pose proof(Stable _ _ Alloc)as Old.
split;[exact(proj1(YgrF s bs tx msg fence first ev rec tail hp Hp C(Res ev E)_ _ Old))|].
exists(YcH s ev);exact(conj RT Old).
- intros e Ae;rewrite(Id e Ae).
refine(Y6g t ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo advanced RowsT _).
intros q I region len c z Alloc Seg;exact(Apart q I region len c z(Stable region len Alloc)Seg).
- intros e Ae;rewrite(Id e Ae);destruct(YgJX input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache initial D M Base Sys(reached_trans _ _ _ _ _ _ Path At)Time U P Sponge Nib(ex_intro _ driver Path)Early PL KeyGap After O BA Low Older Above Packet Reads Fr Gap(conj(proj1 X)(ex_intro _ _(conj H32 Al)))L Key PC Fit Ptr Cell Where Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call)as(_&_&_&next&Ct&_&_&Carry).
exact(YgrG s t bs pl tx msg fence first ev rec tail hp ws cache next Hp C(Res ev E) (proj1 Prefix)Loc(Clear ev E) (Carry hp Hp) (proj1 Ct)Stable).
Qed.
End Qc6p.
Module Qc6q.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qnd Qc6Z Qc6a Qc6d Qgx QbiR QbiW QbWX QeQ QDp Qas QT Qaw Qan Qah Qcm QaE Qos QQ QaH Qb6 Qbd Qac Qai QlQ QJ QY QN QG Qay Qc6e QYJ Qbq Qc6f Qc6g QEa QbX9 Qui QzT QBe Qd3 QZ QbVS Qc6p Qeh QbTj.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi dispatcher guestAst.
Import ListNotations.
Section LogCases.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 HostMemory.HostMemory=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation Layout:=(fun start kb(x:S)=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Definition YhWE(head a:S)(b:word 8):Prop:=Ygoq a b/\ (~(w2n b=49 \/w2n b=63 \/w2n b=59)) /\ w2n b<>60/\ w2n b<>93/\ (w2n b=71 ->YgMl head a msg/\ ~selfbalance_ready a bs tx) /\ (w2n b=84 ->YgMl head a msg/\ ~YfyS a bs tx pl) /\ (w2n b=85 ->YgMl head a msg/\ ~YgJZ a bs pl) /\ ~(160<=w2n b<=164).
Lemma YhWF input ctxt s0 k sys head lower bound cut kb cell dir floor packet stop dst:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys driver head ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->lower<=bound ->bound<cut ->YBa start head bs pl rows n bo arr tx log buf address msg fence first lo bound ->Yrc head bound ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs -> (forall p x,reached driver head p x ->FLOOKUP(globals x)Yeu=Some(ValWord kb)) ->w2n YG<=w2n pl ->Ybd start pl ->YNJ start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yl head msg 32=panSem.Word dst ->w2n dst+20<=w2n bs ->w2n msg+40<=scratchStart -> (forall x,Qbq.driver_prefix head x ->cut<clock x ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x) ->Ygoc bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb)Ygoq ->Ygoc bs pl rows n bo arr tx log buf address msg fence first lo head cut(Layout start kb) (YhWE head).
Proof.
intros D start main U P Root Path Time Floor Key Before After BoundLe Lt Past Credit Kpl PL Stable SP Nib Early O BA Low Older Above Packet To DstEnd Fit Prior Loss.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(reached_trans _ _ _ _ _ _ Root Path)as At.
refine(Ygoe bs pl rows n bo arr tx log buf address msg fence first lo start head bound cut kb Ygoq(YhWE head)M At Before After Lt(fun x Pr On L=>proj1(Past x Pr On L))_ Loss).
intros x y j pc b u root stack ev rec tail l en Pr On Step Next Bound W NC Pc Other Site Men Fetch Call Nest Xen Cen Prefix LayoutEn Hen Bad.
split;[exact Other|].
pose proof(evaluate_clock _ _ _ _ Step)as Cl;change(clock y<=clock x-1)in Cl.
pose proof(Past x Pr On ltac:(lia))as(_&_&Joint).
pose proof(Ycl head x Pr)as Loop.
destruct(Yfe x On)as(w&G&Pos&Eq).
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w G Pos Eq))as Iter.
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ At Iter))as Mx.
pose proof(Ykn _ _ _ _ j pc(proj1 Mx)Iter Step W NC Pc)as Dispatch.
assert(AtHead:Yvk start head en lower bs pl rows n bo arr tx log buf address msg fence first lo).
{ exists bound,x;refine(conj BoundLe(conj Pr(conj On(conj _(conj eq_refl(conj Past Credit))))));lia. }
pose proof(Prior x Pr ltac:(lia))as Gx.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en eq_refl Gx)as Ge.
split;[|split;[|split;[|split;[|split;[|split]]]]];intro Kind.
- apply Bad;refine(YhVy input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb(w2n b)D M(Yac guestAst _ s0 D)U P Root Path Dispatch Time AtHead Floor Fetch Call After Before(YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)Key Kind LayoutEn Hen).
- apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(YhVz input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yac guestAst _ s0 D)U P Root Path Dispatch Time AtHead Floor Fetch Call After Before(YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)Key LayoutEn Hen).
- apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(YhW3 input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yac guestAst _ s0 D)U P Root Path Dispatch Time AtHead Floor Fetch Call After Before(YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint) (proj2(proj1(proj2 Gx))) (Stable _ _ Dispatch)Kpl PL LayoutEn Hen).
- assert(No:~selfbalance_ready(dec_clock x)bs tx).
2:{ split;[|exact No]. apply NNPP;intro Same;apply No.
exact(YgMk head(dec_clock x)bs msg dst To DstEnd Fit tx(YgMm head(dec_clock x)msg Same)). }
intro Ready;apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(YhW2 input ctxt s0 k sys head en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D M(Yac guestAst _ s0 D)U P Root Path Dispatch Time AtHead Floor Fetch Call After Before(YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)Ready LayoutEn Hen).
- assert(No:~YfyS(dec_clock x)bs tx pl).
2:{ split;[|exact No]. apply NNPP;intro Same;apply No.
destruct(YgMm head(dec_clock x)msg Same)as(Link&Eq32).
pose proof(proj1(proj1 Gx))as(hp&_&_&_&_&_&_&BT&TF&FM&_).
intros child Active;exists msg,dst;split;[lia|split;[exact Fit|split;[exact(Link child Active)|]]].
split;[rewrite Eq32;exact To|now left]. }
intro Target;apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
refine(YhW5 input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M(Yac guestAst _ s0 D)U P Root Path Dispatch Time AtHead(YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)SP Nib PL Before After ltac:(lia)BA ltac:(lia)Key Early Fetch Call Ge(Stable _ _ Dispatch)ltac:(lia)_ Hen LayoutEn).
intros child Active.
destruct(Target child Active)as(cm&target&LowCm&TopCm&C1&C2&Where).
exists cm,target;refine(conj LowCm(conj TopCm(conj C1(conj C2 _)))).
destruct Where as[Small|Known];[now left|right].
exact(YB4(dec_clock x)en bs tx target Known eq_refl eq_refl eq_refl).
- assert(No:~YgJZ(dec_clock x)bs pl).
2:{ split;[|exact No]. apply NNPP;intro Same;apply No.
destruct(YgMm head(dec_clock x)msg Same)as(Link&Eq32).
pose proof(proj1(proj1 Gx))as(hp&_&_&_&_&_&_&BT&TF&FM&_).
intros child Active;exists msg,dst;split;[lia|split;[exact Fit|split;[exact(Link child Active)|]]].
split;[rewrite Eq32;exact To|exact DstEnd]. }
intro Target;apply Bad;unfold w2w in Fetch;rewrite Kind in Fetch.
exact(YhWD input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M(Yac guestAst _ s0 D)U P Root Path Dispatch Time AtHead(YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x)en eq_refl Joint)SP Nib PL Before After O BA Low Key Early Fetch Call Ge(Stable _ _ Dispatch) (Yd1(dec_clock x)en bs tx eq_refl(proj2(proj2(proj1(proj1 Joint)))))Older Above Packet Target LayoutEn Hen).
- apply Bad.
refine(YhW4 start sys head en u lower(w2n b)bs pl rows n bo arr tx log buf address msg fence first lo kb M(Yac guestAst _ s0 D)U P Root Path Dispatch Time AtHead Kind Fetch Call After Hen LayoutEn).
Qed.
End LogCases.
End Qc6q.
Module Qc6r.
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
Import QbWY QbWX QbWZ QbWT Qas FrameIterationWork Qbq Qb6 Qab QN.
Import QbWa.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Trace.
Context {F:Type}.
Local Abbreviation S:=(state 64 F).
Lemma YhWG head(C:S->Prop)pre x:layout_trace head C pre ->Qbq.driver_prefix head x ->clock pre<clock x ->C x.
Proof.
intros T P.
assert(Tail:clock pre<=clock x ->layout_path C x pre).
{ pose proof(YgLZ _ _ _ T)as Path.
induction P as[|u v Pr IH On Step];intro Bound;[exact Path|].
destruct(Yfe u On)as(w&G&Pos&Eq).
pose proof(evaluate_clock _ _ _ _ Step)as Le;change(clock v<=clock u-1)in Le.
specialize(IH ltac:(lia)).
inversion IH;subst;[lia|].
match goal with H:evaluate(YR,dec_clock u)=(None,?y) |- _=>first[exact H|congruence]end. }
intro Lt;specialize(Tail ltac:(lia));inversion Tail;subst;[lia|assumption].
Qed.
End Trace.
Section Head.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
End Head.
End Qc6r.
Module Qc6s.
Import Base Classical.
Import words.
Import panSem.
Import HostMemory.
Import Qbm4 Qc6q QeO.
Open Scope N_scope.
  Lemma YhWH bs pl rows n bo arr tx log buf address msg fence first lo head cut C G:YgvC bs pl rows n bo arr tx log buf address msg fence first lo head cut C G(YhWE bs pl tx msg head) ->YgvB bs pl rows n bo arr tx log buf address msg fence first lo head cut C G.
Proof.
intros(x&y&j&Trace&On&Iter&Next&Bound&Cx&Gx&Cy&Gy&Shape&Old&Lost&Work&Cases).
exists x,y,j;do 13(split;[assumption|]).
destruct Cases as[Done|(NC&pc&b&Pc&Fetch&Filter&Ready&Rest)];[exact Done|].
exfalso.
destruct Filter as((_&In) &Small&Copy&Transient&_&_&_&Logs).
destruct Rest as(Destruct&Create&Store&Read&Self& (Delegate&Static) &Calls).
cbn[YfS List.In]in In.
repeat destruct In as[Eq|In];try lia;contradiction.
Qed.
End Qc6s.
Module Qc6t.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QdZ QmN Qaa Qao QfC Qbd QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhWI {F}(x y:state 64 F)ev rec:YH ev ->YcF y ev rec -> (forall p,Ye9 ev rec p ->memory y p=memory x p) -> (forall b len,YcH y ev b len ->YcH x ev b len) /\ forall v d cap,Yl y ev 88=panSem.Word v ->Yl y v 0=panSem.Word d ->Yl y v 16=panSem.Word(n2w cap) ->Yl x ev 88=panSem.Word v/\Yl x v 0=panSem.Word d/\Yl x v 16=panSem.Word(n2w cap).
Proof.
intros(_&Roof&_) (tab&keys&nodes&ord&cap&size&stride&Init&_& (Lo&ON&NK&KT&TE) & (l&data&n0&count&Read&_&High&Gap&_) &Rec&Head&_)Keep.
specialize(Head l Read).
change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(R:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Kp:forall p, (w2n rec+104<=w2n p/\ w2n p+8<=w2n ev \/w2n p=w2n ev+88 \/w2n p=w2n ev+136) ->memory y p=memory x p).
{ intros p H;apply Keep;split;[|intro E;apply(f_equal w2n)in E;lia];intros i I E;apply(f_equal w2n)in E;cbn in I;rewrite Off in E by lia;lia. }
assert(Pub:Yl y ev 136=Yl x ev 136)by(apply Kp;rewrite Off by lia;lia).
assert(Log:forall v d c,Yl y ev 88=panSem.Word v ->Yl y v 0=panSem.Word d ->Yl y v 16=panSem.Word(n2w c) ->Yl x ev 88=panSem.Word v/\Yl x v 0=panSem.Word d/\Yl x v 16=panSem.Word(n2w c)).
{ intros v d c S0 Data Size;rewrite Read in S0;injection S0 as<-.
assert(Slot:Yl y ev 88=Yl x ev 88)by(apply Kp;rewrite Off by lia;lia).
assert(Copy:forall i,i<=16 ->Yl y l i=Yl x l i).
{ intros i I;apply Kp;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-Slot,<-!Copy by lia;auto. }
split;[|exact Log].
intros b len[(d&k&n&o&c&S0&K&N&O&C&Rest)|(v&c&S0&D&Size&More)].
- rewrite Init in S0;injection S0 as<-.
assert(Copy:forall i,i<=80 ->Yl y tab i=Yl x tab i).
{ intros i Small;apply Kp;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
rewrite Copy in K,N,O,C by lia.
left;exists tab,k,n,o,c;rewrite<-Pub;auto 8.
- destruct(Log v b c S0 D Size)as(A&B&C);right;exists v,c;auto 8.
Qed.
End Qc6t.
Module Qc6u.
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
Import QcD Qc6t Qb4l QbWY QbWX QbSI QbNE Qb2 Qas Qgj Qag Qf6 Qhy QbQw QbK Qao QfC QaG QaE QQ Qcn QsB Qnl QN Qat QfN Qae QaA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhWJ(s t:state 64 F):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->(exists ev rec,YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\ Ya7 t ev rec/\YcF t ev rec) ->evaluate(YxM,s)=(None,t) ->Good s ->Good t.
Proof.
intros Before After Ms Stack Run Old.
destruct(YbM _ _ s t None Run Logic.I)as(vs&b&ls&sh&rv&u&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "err2")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals s)(strlit "err2"))as[ex|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "frame_exception")=Some([(strlit "err",One)],(Yns,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool eqn:B;[injection Look as<- <- <-|discriminate Look].
apply andb_true_iff in B as[_ Shape];apply bool_decide_spec in Shape;destruct(Yays _ _ Shape)as(err& ->).
lazymatch type of Body with evaluate(_,?x)=_=>set(en:=x)in*end.
destruct Stack as(ev&rec&Fr&Lo&Gap& (Ev&Cur& (ew&Empty) &_) &Packet).
assert(K:forall k,List.In k[strlit "ev";strlit "cur_cont";strlit "evm_empty";Yag true] ->FLOOKUP(globals u)k=FLOOKUP(globals en)k).
{ intros k I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k allow _(Yns,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[<-|[]]]]];vm_compute;reflexivity. }
assert(A:YF en ev)by(unfold YF;rewrite<-K by(now left);exact Ev).
assert(C:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite<-K by(right;now left);exact Cur).
assert(E:empty_word en)by(exists ew;rewrite<-K by(do 2 right;now left);exact Empty).
destruct(Yux en u ev rec err rv Ms E A Fr C Lo Gap eq_refl Body)as(Keys&Words).
assert(J:forall key,List.In key Qb4l.rollback_counter_keys ->FLOOKUP(globals u)key=FLOOKUP(globals en)key).
{ intros key I;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap key allow _(Yns,en)(proj1 Ms)_ _ _ Body);destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
destruct(YoY en u ev rec err rv[strlit "ev"]ltac:(vm_compute;reflexivity)Ms E A C Fr Gap eq_refl Body)as(_&Keep).
destruct(YhWI en u ev rec Fr Packet Keep)as(Alloc&Header).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(Ywx bs pl rows n bo arr tx log buf address msg fence first lo u(set_locals(locals s)u)eq_refl).
destruct(Ywx bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Old)as((Logs&Active) &Clear&Capacity).
assert(Id:forall e,YF u e ->e=ev).
{ intros e Ae;change(YF u ev)in Ev;unfold YF in Ae,Ev;rewrite Ev in Ae;now injection Ae. }
split;[split|split].
- intros e Ae;rewrite(Id e Ae);intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1&H2&H3).
destruct(Logs ev A v d c H1 H2 H3 Small Heap)as(Floor&owns&R&Has).
split;[exact Floor|exists owns;split;[|exact Has]].
refine(Yje en u bs tx msg fence first owns R D B0 Keys _).
intros;apply Words;lia.
- intros e Ae;rewrite(Id e Ae).
destruct(YMR en en ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo(Active ev A))as(L&Rows&Sep).
refine(Y6g u ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L _ _).
+refine(YfvO bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L Before After en u Yns _ Rows Body _ J _).
*intros key I;apply Keys;apply in_or_app;now left.
*intros;apply Words;lia.
+intros r I b len c k Hit;exact(Sep r I b len c k(Alloc b len Hit)).
- intros e Ae;rewrite(Id e Ae);intros(ws&item&b&len&c&k& (hp&H&Al&Max&Low&R) &Hit&Rest).
apply(Clear ev A);exists ws,item,b,len,c,k;refine(conj _(conj(Alloc b len Hit)Rest)).
exists hp;split;[unfold Yn in H;rewrite Keys in H by(apply in_or_app;left;cbn;tauto);exact H|].
refine(conj Al(conj Max(conj Low(YiZ u en hp hp ws item R(N.le_refl _)_(eq_sym D) (eq_sym B0)_)))).
+symmetry;set(allow:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap(strlit "ws")allow _(Yns,en)(proj1 Ms)_ _ _ Body);vm_compute;reflexivity.
+intros b0 n0 p Seg Fit;symmetry;apply Words.
pose proof(YlJ u hp ws item Low R b0 n0 Seg)as(_&_&End).
unfold YC in Fit;change(w2n hp<=scratchStart)in Max;lia.
- intros e Ae;rewrite(Id e Ae);intros v d S0 Data Size.
destruct(Header v d 1 S0 Data Size)as(H1&H2&H3);exact(Capacity ev A v d H1 H2 H3).
Qed.
End CatchPacket.
End Qc6u.
Module Qc6v.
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
Import QaC Qb4k Qb97 QnK QbRv QmI QbQy QzT QbRb Qbfu Qui QXd Qb8g QcI Qas QZ QfK QbQw QlE QbN QaE Qos QQ QwD QhM Qab QeC QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Entry.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Theorem YhWK(pre x ep en:S)child rec parent prev kind message rest:mapped x ->G x ->G en ->YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->Yj x=Yj pre ->clock x<=clock pre ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)pre ->YbZ start pre ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock pre) ->Ye2 bs tx msg fence first pre ->evaluate(epilogue_call,x)=(None,ep) ->eval ep YlL=Some(ValWord(n2w 0)) ->Yj en=Yj ep ->YsA pre en child rec parent prev kind message rest ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96).
Proof.
intros M Gx Gen Lx Fit Before After Low Addr X Cut Sep Buffer Joint Ready Epi Test Same Target.
destruct(Yf1X head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x ep M Gx Lx Fit Before After Low Addr Epi)as((Ge&Pres) &High&Replay&Words&Pass).
pose proof(YpB x ep en High(Ynr ep en Same))as Hentry.
destruct(Yog bs tx msg fence first pre x X Ready)as(_&_&Fields&_).
pose proof(Yt9 start pre x X Cut Buffer)as Bank.
destruct(YA0 start start pre x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)X Bank Sep)as(Head&_&All).
pose proof(Yf0l x ep en bs tx msg fence first log Same Words)as ReservedWords.
assert(Seed:Yg8P bs tx log msg fence first x).
{ intros owns RT b len O S.
exact(Yf26 x bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)owns b len Lx RT O S). }
destruct Target as((Act&Cur&Chain) &_&_&_&Floor&Gap&Above&Fp&_).
assert(Ch:YaH x child rec((parent,prev)::rest)).
{ unfold YaH;rewrite(f_equal globals X:globals x=globals pre).
exact(conj Act(conj Cur(YhF pre x _ _ _(f_equal memory X)Chain))). }
destruct(Fields rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest) (conj Ch(or_introl eq_refl))))))as((_&_&Logx) &_).
pose proof(All child rec _ Ch parent prev(or_introl eq_refl))as Live.
pose proof(Yerh x ep en log Same Pass)as PassEnd.
destruct(Yg8T bs tx log msg fence first start x en child rec parent prev rest Head ReservedWords PassEnd Seed Ch Fp ltac:(lia) (fun b len Seg=>or_introl(packet_journal x parent bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)b len Live(or_introl Seg))))as(Cx&Fullx&LowKeep).
assert(Reg:YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first log YP).
{ left;left;right;right;right;left;right;split;reflexivity. }
refine(Yg5x x ep en parent bs pl rows n bo arr tx log address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)M ltac:(lia)Addr Low Reg Before After Epi Same PassEnd _ Live).
destruct Hentry as(Hi&_).
intros b len Alloc.
assert(K:forall a,Yev x parent a ->memory en a=memory x a).
{ intros a A;destruct(N.lt_ge_cases(w2n a)scratchStart)as[L|H];[exact(LowKeep a A L)|exact(Hi a H)]. }
destruct Alloc as[T|(l&cap&Slot&Data&Cap&Small&Heap& ->)].
- pose proof(YfGq x en parent prev b len Fullx K T)as Old.
destruct Cx as(O&Rt&Seg);split;[now left|exists O;exact(conj Rt(proj1(Seg parent prev(or_introl eq_refl)b len Old)))].
- destruct Fullx as(tab&keys&nodes&ord&max&size&stride&Tab&_).
assert(P:Yl x parent 88=panSem.Word l).
{ rewrite<-Slot;unfold Yl;symmetry;apply K;left;exists tab;split;[exact Tab|now left]. }
assert(Hd:forall i,List.In i[0;8;16] ->Yl en l i=Yl x l i).
{ intros i I;unfold Yl;apply K;right;exists l;split;[exact P|exists i;auto]. }
rewrite Hd in Data,Cap by(cbn;auto).
split;[right;exists l,cap;auto 8|exact(proj2(Logx l b cap P Data Cap Small Heap))].
Qed.
End Entry.
End Qc6v.
Module Qc6w.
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
Import Qc6u Qbm5 QbmD QbWY QbSu QbWX QzT Qb3 Qui QDp QZ Qe0 Qcu Qc5 FrameIterationWork Qa4 QfC QbN Qcm QaE Qbq QaR QQ QbM Qbz Qac Qcn QJ Qab QY QN.
Import Qbfu Qbft QXd Qbbi QbmF QbRb QnK QaJ QbmE QbQw Qas QbxR QaG QcD QbmG Qbgc Qbju QLN Qa3 Qc6v.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBM bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcu.finish_body).
Definition YhWL cut:Prop:=exists x y en z result,Qbq.driver_prefix head x/\Yan Yar x=true/\ evaluate(YR,dec_clock x)=(None,y) /\Yan Yar y=true/\cut<=clock y/\ Layout y/\G y/\Boundary y/\~Good y/\ Layout x/\G x/\Good(dec_clock x) /\Boundary x/\ reached YR(dec_clock x)body en/\mapped en/\G en/\Layout en/\ YkR x en/\Ycb x en bs tx msg fence first/\ evaluate(body,en)=(Some result,z) /\cut<=clock z/\~Good z/\ ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) /\ (forall rv,result=panSem.Return rv ->Yj y=Yj z) /\ (forall e r,YF z e ->FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord r) ->return_view z e r) /\ (exists ws item,Yaz x ws item/\Yaz en ws item) /\ exists child rec parent prev kind message rest,YaH x child rec((parent,prev)::rest) /\Yjk x rec parent prev kind message/\ kind<>n2w 0/\w2n child+280<=w2n prev/\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec) /\ Yl en rec 16=panSem.Word kind/\ YDE bs pl rows n bo arr tx log buf msg fence first en/\ YfW x en tx msg/\YsA x en child rec parent prev kind message rest/\ packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo/\ (kind<>n2w 2 ->Yg8O bs pl rows n bo arr tx log buf msg fence first en) /\ YgWK x bs tx msg fence first parent rec/\ YgDD x child parent bs pl rows n bo arr tx log buf address msg fence first lo.
Theorem YhWM cut:mapped head ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YgvE bs pl rows n bo arr tx log buf address msg fence first lo start head cut Layout G ->YhWL cut.
Proof.
intros M Fit Before After Low Addr(x&y&Trace&On&Iter&Next&Bound&Cx&Gx&Cy&Gy&Shape&Old&Bad&Bx&By&Ready&mid&fin&ep&en&z&At&X&Done&End&Go&Y&Epi&Test&Arm&Eval&Same&Visit&Exit).
pose proof(path_mapped _ _ _ _ M(Ycl head x Trace))as Mx.
destruct(YgvY start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)as(Me&Ge&Ce&H&R&Cache&Rows).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Arm Visit))as Hit.
assert(Fy:Yj y=Yj fin)by(rewrite Y;reflexivity).
assert(Out:exists result,evaluate(body,en)=(Some result,z) /\~Good z/\ ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn)).
{ destruct Exit as[(rv&Return&Frame)|(exn&Throw&h&u&Hz&Catch&U)].
- exists(panSem.Return rv);split;[exact Return|split;[|left;now exists rv]].
intro Ok;apply Bad;exact(Ywx bs pl rows n bo arr tx log buf address msg fence first lo z y(eq_trans Fy Frame)Ok).
- exists(Exception(strlit "EvmErr")exn);split;[exact Throw|split;[|right;now exists exn]].
intro Ok;apply Bad.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite Hz;exact(YI _ _ _ _ Throw Me)).
pose proof(eq_trans Fy U)as Yu.
apply(Ywx bs pl rows n bo arr tx log buf address msg fence first lo u y Yu).
refine(YhWJ bs pl rows n bo arr tx log buf address msg fence first lo h u Before After Mh _ Catch(Ywx bs pl rows n bo arr tx log buf address msg fence first lo z h Hz Ok)).
destruct By as(((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &Inv) &_) &_) &_).
pose proof(proj1 Live)as St;pose proof St as(Ev&Cur&_).
destruct(Inv ev rec tail(conj Ev(conj Cur Spill)))as((l&_& (Full&_) &_) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
exists ev,rec;refine(conj Fr(conj(YcS y ev rec Live)(conj Gap _))).
change(Ya7(Yj u)ev rec/\YcF(Yj u)ev rec);rewrite<-Yu;exact(conj St Full). }
destruct Out as(result&Run&Lost&Flow).
assert(ReturnFrame:forall rv,result=panSem.Return rv ->Yj y=Yj z).
{ intros rv Eq;rewrite Eq in Run;destruct Exit as[(v&E&Fz)|(ex&E&_)].
- exact(eq_trans Fy Fz).
- rewrite Run in E;discriminate. }
pose proof(Ya8 _ _ _ _ _ _ _ _ Hit Iter Run)as Le.
exists x,y,en,z,result;do 20(split;[assumption|]);split;[lia|];refine(conj Lost(conj Flow(conj ReturnFrame _))).
split.
{ refine(YhH8 start y z bs pl rows n bo arr tx log buf address msg fence first lo By _).
destruct Exit as[(rv&Return&Frame)|(exn&Throw&h&u&Hz&Catch&U)].
- left;exact(eq_trans Fy Frame).
- right;exists h,u;split;[|exact(conj Hz(conj Catch(eq_trans Fy U)))].
change(mapped(Yj h));rewrite Hz;exact(YI _ _ _ _ Throw Me). }
split;[exact Cache|].
destruct Rows as(child&rec&parent&prev&kind&message&rest&Chain&Link&Nk&Ahead&Cur&Tag&JointRows).
exists child,rec,parent,prev,kind,message,rest;do 6(split;[assumption|]).
assert(L:YhL bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(YyZ bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)mid X).
destruct Old as((_&Active) &_).
destruct(Active child(proj1 Chain))as(prior&Reg&Fl&_);exists prior;exact(conj Reg Fl). }
pose proof(Yay _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep&Bank&Joint).
split.
{ exact(Ygvb start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en(path_mapped _(dec_clock x)_ _ Mx At) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same). }
split.
{ pose proof(Ygqw bs pl rows n bo arr tx log buf msg fence first address lo mid ep(path_mapped _(dec_clock x)_ _ Mx At)L Before After Low Addr Epi)as Restore.
exact(Yho x mid en tx msg(YgV x mid tx msg X) (Yho mid ep en tx msg Restore(YgV ep en tx msg Same))). }
assert(Selected:YsA x en child rec parent prev kind message rest).
{ destruct(Y0H start x ep en Bank Test Same H)as(c&r&p&v&tag&m&tail&Target).
pose proof Target as((A&B&Sp) & (_&_&T0&M0) &_).
pose proof Chain as(Ev&Rc&Sc).
rewrite Ev in A;injection A as<-;rewrite Rc in B;injection B as<-.
pose proof(Ymx x child rec _ Sc _ Sp)as Eq;injection Eq as<- <- <-.
destruct Link as(_&_&T1&M1).
rewrite T1 in T0;injection T0 as<-;rewrite M1 in M0;injection M0 as<-;exact Target. }
split;[exact Selected|].
split.
{ exact(YhWK start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en child rec parent prev kind message rest(path_mapped _(dec_clock x)_ _ Mx At) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same Selected). }
split.
{ intro Kind.
destruct(Ygva start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en(path_mapped _(dec_clock x)_ _ Mx At) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same)as[(Entry&Live)|(r&Rc&Two)].
{ exact Entry. }
rewrite Cur in Rc;injection Rc as<-;rewrite Tag in Two;exfalso;apply Kind;now injection Two. }
destruct Ready as(_&_&Saved&_).
split;[|exact JointRows].
apply(proj1(Saved rec parent(ex_intro _ child(ex_intro _ rec(ex_intro _((parent,prev)::rest) (conj Chain(or_introl eq_refl))))))).
Qed.
End Cleanup.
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
Import HostMemory.
Import asm.
Import extra.
Import QtN QLN QdA Qb3 Qui QXd QcI QZ Qaa QaG QN Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YhWN(before s:state 64 HostMemory.HostMemory)start bs tx msg fence first child rec parent prev message rest:YbZ start before ->YkR before s ->YfW before s tx msg ->Ycb before s bs tx msg fence first ->YcC bs tx msg fence first before child ->Yl before child 112=panSem.Word message ->YsA before s child rec parent prev(n2w 2)message rest ->YcC bs tx msg fence first s child/\Yl s child 112=panSem.Word message/\ Yvi s child rec.
Proof.
intros Bank Protection Calls Pass Loc Msg Return.
pose proof Return as((Ev&Cur&_) &_&_&Fr&_).
destruct Bank as(e&r&tail&root&stack& ((A&C&_) &Ex&_) &_).
unfold YF in A;rewrite Ev in A;injection A as<-.
rewrite Cur in C;injection C as<-.
destruct Protection as(High&Keys&_).
assert(WordKeep:forall i,i<=232 ->Yl s child i=Yl before child i).
{ intros i Small;unfold Yl;apply High.
destruct Fr as(Lo&Hi&_);change(w2n Yy)with scratchStart.
assert(Dim:scratchEnd<dimword 64)by(vm_compute;reflexivity).
rewrite Yo by lia;lia. }
assert(LocS:YcC bs tx msg fence first s child).
{ refine(YghT bs tx msg fence first before s child _ _(WordKeep 112 ltac:(lia))Loc).
- intros owns R;exists owns;exact(conj(Pass owns R)(fun _ _ I=>I)).
- split;[exact(proj1 Calls)|intros a Bound;apply High].
change(w2n Yy)with scratchStart;pose proof(proj1 Fr);lia. }
assert(ExS:Yvi s child rec).
{ destruct Ex as(b&cap&top&B&K&T&H).
exists b,cap,top;rewrite !WordKeep by lia;rewrite Keys by(cbn;tauto);auto. }
exact(conj LocS(conj(eq_trans(WordKeep 112 ltac:(lia))Msg)ExS)).
Qed.
End Qc6x.
Module Qc6y.
Import QcY Qd1.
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
Import QLN Qbgi Q34 QnK Qbjq QzT Qbgc QdA Qb3 Qui Qbgb QXd Qbj5 QbgJ QcI QZ QT QU Qcu QsL Qan QaE QQ QP8 Qa9 Qai QJ Qab Qbu QN QG Qd3 QjD Qbgh Qc6x.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YhWO(head s z:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result:Prop:=let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in exists sn mid u last,reached finish_body s YcE sn/\Yj sn=Yj s/\ Ya sn(strlit "kind")(n2w 2) /\Ya sn(strlit "child")child/\Ya sn(strlit "msg")message/\ evaluate(YcE,sn)=(None,mid) /\ G mid/\mapped mid/\YfW s mid tx msg/\YrV s mid bs tx msg/\ (forall a,w2n rec<=w2n a ->YgkH child a ->memory mid a=memory s a) /\ (forall name,List.In name[strlit "ev";strlit "cur_cont";strlit "scratch_ptr";strlit "frame_mem_ptr";strlit "evm_empty"] ->FLOOKUP(globals mid)name=FLOOKUP(globals s)name) /\ (Yl mid child 160<>panSem.Word(n2w 0) \/ (Yl mid child 160=panSem.Word(n2w 0) /\returned_deposit s sn mid child message/\Live mid/\YCH mid child rec bs tx msg/\ YFO s mid bs tx msg fence first)) /\ reached finish_body s Yeo u/\ Ya u(strlit "child")child/\Ya u(strlit "kind")(n2w 2) /\Ya u(strlit "msg")message/\ Yj u=Yj(YfO mid parent prev) /\ evaluate(Yeo,u)=(Some result,last) /\Yj last=Yj z/\ Ya u(strlit "child_mark")(Y8(memory s)rec 48) /\ Ya u(strlit "child_mem_mark")(Y8(memory s)rec 56) /\ YJv s u parent prev bs tx msg fence first.
Theorem YhWP input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YbZ start before ->YkR before s ->YfW before s tx msg ->Ycb before s bs tx msg fence first ->YcC bs tx msg fence first before child ->Yl before child 112=panSem.Word message ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest ->mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address -> ((exists rv,result=panSem.Return rv) \/ (exists ex,result=Exception(strlit "EvmErr")ex)) ->evaluate(finish_body,s)=(Some result,z) ->YhWO head s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Bank Protection Calls Pass Loc Msg Parked Return M Gs Ls Fit Low Addr Flow Run.
destruct(classic(YRZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s z child rec parent prev message result))as[Normal|Failed].
2:{ destruct(Ygkg head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address before s z child rec parent prev message result rest M Gs Ls Fit Before After Low Addr Parked Return Flow Run)as(en&mid&Site&Frame&Kind&Ch&Ms&Pre&_&_&Next).
destruct(Next Failed)as(Gm& (High&Keys) &Records&Flag&Pres&Replay&u&last&Rest).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Frame;exact M).
exists en,mid,u,last;do 6(split;[assumption|]).
refine(conj Gm(conj(YI _ _ _ _ Pre Me) (conj(Yho s en mid tx msg(YgV s en tx msg Frame)Records) (conj(YAX s en mid bs tx msg(Yz1 s en bs tx msg Frame)Replay) (conj _(conj _(conj(or_introl Flag)Rest))))))).
- intros q I Away;rewrite<- (f_equal memory Frame:memory en=memory s).
destruct Return as(_&_&_&_&Bottom&_);exact(High q ltac:(lia)Away).
- intros key I;rewrite(Keys key I),(f_equal globals Frame:globals en=globals s);reflexivity. }
destruct(YhWN before s start bs tx msg fence first child rec parent prev message rest Bank Protection Calls Pass Loc Msg Return)as(LocS&MatchS&ExS).
destruct(Ygqt input ctxt s0 k lower sys head before s z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order LocS MatchS ExS Parked Return Normal)as(mid&u&last& (sn&Site&Frame&Kind&Ch&Ms&Pre&Ret) &Kept&Dom&Grow&Gm&Lm&Cm&Zero&Mm&Records&Replay&Upper&Globals&Rest).
exists sn,mid,u,last;do 6(split;[assumption|]).
exact(conj Gm(conj Mm(conj Records(conj Replay(conj Upper(conj Globals(conj(or_intror(conj Zero(conj Ret(conj Lm(conj Cm Kept)))))Rest))))))).
Qed.
End Qc6y.
Module Qc6z.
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
Import QcD Qb4l QbWX QbxN QbSI QFj QbWU Qas QbQw Qao QfC QaG QaE QxJ QN Qat Qds Qae Qbs Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YhWQ(en u:state 64 F)ev rec:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH ev ->YF en ev ->YF u ev ->YcF u ev rec ->memaddrs u=memaddrs en ->be u=be en -> (forall k,List.In k storage_keys ->FLOOKUP(globals u)k=FLOOKUP(globals en)k) -> (forall p,w2n p+8<=scratchStart ->memory u p=memory en p) -> (forall p,YQU ev rec p ->memory u p=memory en p) ->Good en ->Good u.
Proof.
intros Before After Fr A Ev Packet D B0 Keep Words Band((Logs&Active) &Clear&Capacity).
destruct(YhGz en u ev rec Fr Packet Band)as(Alloc&Header).
assert(J:forall k,List.In k rollback_counter_keys ->FLOOKUP(globals u)k=FLOOKUP(globals en)k)by(intros k I;apply Keep;right;apply in_or_app;now right).
assert(Keys:forall k,List.In k YmU ->FLOOKUP(globals u)k=FLOOKUP(globals en)k)by(intros k I;apply Keep;right;apply in_or_app;now left).
assert(HeapStep:forall hp,Yn en hp ->aligned 3 hp ->w2n hp<=w2n Yy ->table_heap_frame en u hp hp).
{ intros hp H Al Max;constructor;[exact H|unfold Yn;rewrite Keys by(cbn;tauto);exact H|exact Al|exact(conj(N.le_refl _)Max)|apply Keys;cbn;tauto|apply Keys;cbn;tauto|exact D|exact B0|].
intros;apply Words;change(w2n hp<=scratchStart)in Max;lia. }
assert(Id:forall e,YF u e ->e=ev).
{ intros e Ae;change(YF u ev)in Ev;unfold YF in Ae,Ev;rewrite Ev in Ae;now injection Ae. }
split;[split|split].
- intros e Ae;rewrite(Id e Ae);intros v d c S0 Data Size Small Heap.
destruct(Header v d c S0 Data Size)as(H1&H2&H3).
destruct(Logs ev A v d c H1 H2 H3 Small Heap)as(Floor&owns&R&Has).
split;[exact Floor|exists owns;split;[|exact Has]].
pose proof R as(hp&_&_&_&H&Al&Max&_).
exact(Yt7 en u bs tx msg fence first owns hp hp R(HeapStep hp H Al Max)).
- intros e Ae;rewrite(Id e Ae).
destruct(YMR en en ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo(Active ev A))as(L&Rows&Sep).
refine(Y6g u ev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo L _ _).
+pose proof Rows as(prior& (rn&_&_&_&_& (hp&old&fresh&warm&H&Al&Max&_) &_) &_).
exact(YxE en u hp hp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rows(HeapStep hp H Al Max)J Before After).
+intros r I b len c k Hit;exact(Sep r I b len c k(Alloc b len Hit)).
- intros e Ae;rewrite(Id e Ae);intros(ws&item&b&len&c&k& (hp&H&Al&Max&Low&R) &Hit&Rest).
apply(Clear ev A);exists ws,item,b,len,c,k;refine(conj _(conj(Alloc b len Hit)Rest)).
exists hp;split;[unfold Yn in H;rewrite Keys in H by(cbn;tauto);exact H|].
refine(conj Al(conj Max(conj Low(YiZ u en hp hp ws item R(N.le_refl _)_(eq_sym D) (eq_sym B0)_)))).
+symmetry;apply Keep;now left.
+intros b0 n0 p Seg Fit;symmetry;apply Words.
pose proof(YlJ u hp ws item Low R b0 n0 Seg)as(_&_&End).
unfold YC in Fit;change(w2n hp<=scratchStart)in Max;lia.
- intros e Ae;rewrite(Id e Ae);intros v d S0 Data Size.
destruct(Header v d 1 S0 Data Size)as(H1&H2&H3);exact(Capacity ev A v d H1 H2 H3).
Qed.
End CatchPacket.
End Qc6z.
Module Qc70.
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
Import QbWX QbxN Qc6z QbWU Qa2 Qyh Qaa Qao Qb9 QfC QbA QaG QaE QQ QJ QN Qcs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Ytj)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YjE)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_writes_checked:Yqo YjE=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YhWR(s t:state 64 F) (ev rec:word 64)r:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->YF t ev ->YcF t ev rec ->evaluate(YjE,s)=(r,t) ->Good s ->Good t.
Proof.
intros M Fe Ev Et Packet Run Gi.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yft YjE s a).
{ destruct Yaxd as(Calls&Glob&Body).
apply(YCY _ _ _ _ _ _(proj1 M)Ev(Yz6 _ _ Glob)(Yxj _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhE YjE s a(proj1 M)Safe(YjE,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
refine(YhWQ bs pl rows n bo arr tx log buf address msg fence first lo s t ev rec Before After Fe Ev Et Packet Dom Be Keys _ _ Gi).
- intros;apply HK;lia.
- intros p H;apply HK;unfold YQU in H;lia.
Qed.
End CatchPacket.
End Qc70.
Module Qc71.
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
Import Qbm5 Qc70 QbWX QzT QDp QBm Qag Qck Qcu QsL Qyh QfC QaG QaE QK6 QQ Qbz Qab QN QcG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBM bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcu.finish_body).
Lemma YhWS u last result parent prev:mapped u ->YF u parent ->FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord prev) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yeo,u)=(Some result,last) ->~Good last -> (forall rv,result=panSem.Return rv ->exists y,Boundary y/\Yj y=Yj last) ->exists v o,evaluate(YjG,u)=(o,v) /\~Good v/\ ((o=None/\evaluate(YjE,v)=(Some result,last) /\exists rv,result=panSem.Return rv) \/ (o=Some result/\v=last/\exists exn,result=Exception(strlit "EvmErr")exn)).
Proof.
intros M A Cur Before After Flow Run Bad Packet.
destruct(Yb6i u last _(proj1 M)Run)as(Evr&Cvr).
change(evaluate(Seq YjG YjE,u)=(Some result,last))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(YjG,u))as[[q|]v]eqn:Prefix in Run.
- injection Run as -> ->;destruct Flow as[(rv& ->)|(exn& ->)].
+exfalso;exact(YiD YjG eq_refl _ _ _ Prefix).
+exists last,(Some(Exception(strlit "EvmErr")exn));split;[exact Prefix|split;[exact Bad|]].
right;split;[reflexivity|split;[reflexivity|now exists exn]].
- pose proof(YI _ _ _ _ Prefix M)as Mv.
destruct Flow as[(rv& ->)|(exn& ->)].
2:{ exfalso;exact(Yno YjE ltac:(unfold Ynb;cbn[List.In];tauto)v last exn(proj1 Mv)Run). }
destruct(Packet rv eq_refl)as(y& (((((e&r&tail&root&stack&Live&Nest&Spill&_) &Inv) &_) &_) &_) &Y).
pose proof(proj1 Live)as(Act&Rc&_);unfold YF in Act.
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Evr in Act.
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Cvr,Cur in Rc;injection Rc as<-.
unfold YF in A;rewrite A in Act;injection Act as<-.
destruct(YaL _ _ _ Nest)as((Fr&_) &_).
pose proof(proj1 Live)as(Ay&Cy&_).
destruct(Inv parent prev tail(conj Ay(conj Cy Spill)))as((l&_& (Fy&_) &_) &_).
assert(Full:YcF last parent prev)by(change(YcF(Yj last)parent prev);rewrite<-Y;exact Fy).
assert(Ev:YF v parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,u)(proj1 M)dispatch_before_release_check None v Prefix);exact A. }
assert(Et:YF last parent)by(unfold YF;rewrite Evr;exact A).
exists v,None;split;[exact Prefix|split].
+intro Ok;apply Bad;exact(YhWR bs pl rows n bo arr tx log buf address msg fence first lo Before After v last parent prev _ Mv Fr Ev Et Full Run Ok).
+left;split;[reflexivity|split;[exact Run|now exists rv]].
Qed.
End Cleanup.
End Qc71.
Module Qc72.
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
Import Qc71 Qbm5 Qbx7 QbWY QbWX QbxN QzT QbxO QbxR QDp QZ Qag QU QXw Qck Qcu QsL Qyh Qb9 QbA QaG QaE QK6 QQ Qbz QuO QJ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBM bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcu.finish_body).
Local Example release_writes_checked:Yqo YjE=true.
Proof. vm_compute;reflexivity. Qed.
Definition YhWT en s child parent prev:Prop:=exists p x v o,Yj x=Yj s/\Ya x(strlit "child")child/\ ((Yl s child 160<>panSem.Word(n2w 0) /\p=Ykj) \/ (Yl s child 160=panSem.Word(n2w 0) /\p=YAx)) /\ reached body en p x/\evaluate(p,x)=(o,v) /\ (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) /\ ~Good v/\return_view v parent prev.
Lemma YhWU en s last result parent prev child empty:mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")(n2w 2) ->Ya s(strlit "child")child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->reached body en Yeo s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yeo,s)=(Some result,last) ->~Good last -> (forall rv,result=panSem.Return rv ->exists y,Boundary y/\Yj y=Yj last) ->return_view last parent prev ->YhWT en s child parent prev.
Proof.
intros M A Cur K Child Empty At Before After Result Dispatch Bad Packet View.
destruct(YhWS start bs pl rows n bo arr tx log buf msg fence first packet address s last result parent prev M A Cur Before After Result Dispatch Bad Packet)as(t&r&Run&Lost&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
destruct(YhGV body en s t child empty r At K Child Empty Run Flow)as(p&v&C&CasesP&Site&Arm&Frame).
exists p,(set_var(strlit "empty")(ValWord empty)s),v,r.
refine(conj eq_refl(conj C(conj CasesP(conj Site(conj Arm(conj Flow(conj _ _))))))).
- intro Ok;apply Lost;exact(Ywx bs pl rows n bo arr tx log buf address msg fence first lo v t Frame Ok).
- refine(YhH7 v last parent prev _ View).
intros q Obs;rewrite<-(f_equal(@memory 64 _)Frame:memory t=memory v).
destruct Cases as[(-> &Release&rv&Return)|(_& -> &_)];[|reflexivity].
destruct(Packet rv Return)as(y& (((((e&rec&tail&root&stack&Live&Nest&_) &_) &_) &_) &_) &Y).
pose proof(proj1 Live)as(Act&_);unfold YF in Act,A.
destruct(Yb6i s last _(proj1 M)Dispatch)as(Evr&_).
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Evr,A in Act;injection Act as<-.
destruct(YaL _ _ _ Nest)as(((_&Roof&_) &_) &_).
change scratchEnd with 2965299200 in Roof.
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None t Run);exact A. }
pose proof(YI _ _ _ _ Run M)as Mt.
refine(YhE YjE t q(proj1 Mt)_(YjE,t)(reached_root _ _)release_writes_checked _ last Release).
destruct Yaxd as(Calls&Glob&Checked).
apply(YCY _ _ _ _ _ _(proj1 Mt)Ev(Yz6 _ _ Glob)(Yxj _ _ Calls)Checked).
intros i[<-|[]]Eq.
unfold YhH0,YQU in Obs;rewrite Eq,(proj1 WORD_ADD_0)in Obs;lia.
Qed.
End Cleanup.
End Qc72.
Module Qc73.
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
Import QbWX QbxN Qc6z QbWU Qa2 Qyh Qaa Qao Qb9 QfC QbA QaG QaE QQ QJ QN QSd Qcs.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section CatchPacket.
Context {F:Type}(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:state 64 F=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Hypothesis Before:w2n bs+80<=w2n log.
Hypothesis After:w2n log+YP<=w2n tx.
Local Example copy_registered:forallb(fun k=>call_global_check k(preserves_key k 8)Ytj)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_registered:forallb(fun k=>call_global_check k(preserves_key k 8)YjE)storage_keys=true.
Proof. vm_compute;reflexivity. Qed.
Local Example release_writes_checked:Yqo YjE=true.
Proof. vm_compute;reflexivity. Qed.
  Lemma YhWV(x s t:state 64 F) (ev rec:word 64)r:mapped x ->YH ev ->YF x ev ->YF s ev ->YF t ev ->YcF t ev rec ->w2n rec+104<=w2n ev ->YxU x scratchStart(w2n rec) ->evaluate(Ytj,x)=(None,s) ->evaluate(YjE,s)=(r,t) ->Good x ->Good t.
Proof.
intros Mx Fe Ex Ev Et Packet Gap Range Copy Run Gi.
pose proof(YI _ _ _ _ Copy Mx)as M.
destruct(evaluate_invariants _ _ _ _ Copy)as(Dx&_&Bx&_).
assert(End:w2n rec+32<dimword 64)by(pose proof(w2n_lt ev);lia).
pose proof(Yde9 x s scratchStart(w2n rec)(proj1 Mx)End Range Copy)as K.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(HK:forall a,w2n a<>w2n ev ->memory t a=memory s a).
{ intros a A.
assert(Safe:Yft YjE s a).
{ destruct Yaxd as(Calls&Glob&Body).
apply(YCY _ _ _ _ _ _(proj1 M)Ev(Yz6 _ _ Glob)(Yxj _ _ Calls)Body).
intros i[<-|[]]E;apply A;rewrite E,Off by lia;lia. }
exact(YhE YjE s a(proj1 M)Safe(YjE,s)(reached_root _ _)release_writes_checked r t Run). }
assert(Keys:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k Kk;exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))release_registered _ Kk)s t _(proj1 M)Run). }
refine(YhWQ bs pl rows n bo arr tx log buf address msg fence first lo x t ev rec Before After Fe Ex Et Packet(eq_trans Dom Dx) (eq_trans Be Bx)_ _ _ Gi).
- intros k I;rewrite Keys by exact I.
exact(YbN _ _(YbK _ 8)_((proj1(forallb_forall _ _))copy_registered _ I)x s _(proj1 Mx)Copy).
- intros;rewrite HK by lia;apply K;now left.
- intros p H;unfold YQU in H;rewrite HK by lia;apply K;right;lia.
Qed.
End CatchPacket.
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
Import Qc71 Qbm5 Qc73 QbWX QzT QDp QBm Qag QU Qcu QsL Qyh Qmo QfC QaE QK6 QQ QzF Qbz QuO QJ Qab QN QBx QSd QbxR Qbxt Qck QaG.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBM bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcu.finish_body).
Definition YhWW en s parent(prev:word 64):Prop:=exists p u o,(p=Ykj \/p=YlU) /\reached body en p s/\ evaluate(p,s)=(o,u) /\(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) /\ ((~Good u/\return_view u parent prev) \/ (o=None/\~YxU u scratchStart(w2n prev))).
Lemma YhWX en s last result parent prev kind:mapped s ->YF s parent ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord prev) ->Ya s(strlit "kind")kind ->kind<>n2w 2 ->reached body en Yeo s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists rv,result=panSem.Return rv) \/exists exn,result=Exception(strlit "EvmErr")exn) ->evaluate(Yeo,s)=(Some result,last) ->~Good last -> (forall rv,result=panSem.Return rv ->exists y,Boundary y/\Yj y=Yj last) ->return_view last parent prev ->YhWW en s parent prev.
Proof.
intros M A Cur K NC At Before After Result Dispatch Bad Packet View.
destruct(YhWS start bs pl rows n bo arr tx log buf msg fence first packet address s last result parent prev M A Cur Before After Result Dispatch Bad Packet)as(t&r&Run&Lost&Cases).
pose proof Run as Prefix.
assert(Flow:r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)).
{ destruct Cases as[(H&_)|(-> &_&exn& ->)];[now left|right;now exists exn]. }
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))as A0.
assert(G:eval s(Cmp Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite K;cbn[ValWord word_cmp];unfold bool_decide;destruct(decide _);congruence||reflexivity. }
unfold YjG in Run;apply(YaxU _ _ _ _ _ _ G)in Run.
pose proof(YbO3 _ _ _ _ _ _ A0 G)as A1.
pose proof(reached_child _ _ _ _ _ _ A1(seq_left_run _ _ _))as A2.
lazymatch type of Run with evaluate(Seq ?p _,_)=_=>set(choice:=p)in*end.
assert(Transfer:forall u o,evaluate(choice,s)=(o,u) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) -> ((~Good u/\return_view u parent prev) \/ (o=None/\~YxU u scratchStart(w2n prev))) ->YhWW en s parent prev).
{ intros u o Pick OK Fail;unfold choice in Pick;rewrite evaluate_eqn in Pick;cbn[evaluate_body]in Pick.
lazymatch type of Pick with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]eqn:Test;try solve[destruct OK as[->|(exn& ->)];discriminate Pick];pose proof(reached_child _ _ _ _ _ _ A2(branch_run _ _ _ _ _ Test))as Arm end.
destruct(negb _)in Pick,Arm.
- exists Ykj,u,o;exact(conj(or_introl eq_refl)(conj Arm(conj Pick(conj OK Fail)))).
- exists YlU,u,o;exact(conj(or_intror eq_refl)(conj Arm(conj Pick(conj OK Fail)))). }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(choice,s))as[[q|]u]eqn:Pick in Run.
- injection Run as<- <-.
destruct Cases as[(E&_)|(_&Eq&_)];[discriminate E|subst last].
exact(Transfer u(Some q)Pick Flow(or_introl(conj Lost View))).
- refine(Transfer u None Pick(or_introl eq_refl)_).
destruct Flow as[->|(exn& ->)].
2:{ exfalso;exact(Yno Ytj ltac:(unfold Ynb;cbn[List.In];tauto)u t exn(eq_trans(evaluate_code_invariant _ _ _ _ Pick)(proj1 M))Run). }
destruct Cases as[(_&Release&rv& ->)|(E&_)];[|discriminate E].
destruct(classic(YxU u scratchStart(w2n prev)))as[Range|No];[|right;auto].
destruct(Yb6i s last _(proj1 M)Dispatch)as(Evr&Cvr).
destruct(Packet rv eq_refl)as(y& (((((e&r&tail&root&stack&Live&Nest&Spill&_) &Inv) &_) &_) &_) &Y).
pose proof(proj1 Live)as(Act&Rc&_);unfold YF in Act.
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Evr in Act.
rewrite(f_equal(@globals 64 _)Y:globals y=globals last),Cvr,Cur in Rc;injection Rc as<-.
unfold YF in A;rewrite A in Act;injection Act as<-.
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 Live)as(Ay&Cy&_).
destruct(Inv parent prev tail(conj Ay(conj Cy Spill)))as((l&_& (Fy&_) &_) &_).
assert(Full:YcF last parent prev)by(change(YcF(Yj last)parent prev);rewrite<-Y;exact Fy).
assert(Ev:YF t parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(YjG,s)(proj1 M)dispatch_before_release_check None t Prefix);exact A. }
assert(Et:YF last parent)by(unfold YF;rewrite Evr;exact A).
assert(Eu:YF u parent).
{ unfold YF;rewrite(Yap _ _(proj1 active_writer_table)(choice,s)(proj1 M)ltac:(vm_compute;reflexivity)None u Pick);exact A. }
left;split.
2:{ refine(YhH7 u last parent prev _ View).
exact(YhHt u t last parent prev _(YI _ _ _ _ Pick M)Fr Ev Gap Range Run Release). }
intro Ok;apply Bad.
exact(YhWV bs pl rows n bo arr tx log buf address msg fence first lo Before After u t last parent prev _(YI _ _ _ _ Pick M)Fr Eu Ev Et Full Gap Range Run Release Ok).
Qed.
End Cleanup.
End Qc74.
Module Qc75.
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
Import QbWW QbRb Qas QZ QbQw Qc5 QaG QP8 Qab Qnl QN Qds.
Open Scope N_scope.
Local Opaque Yi evaluate.
Lemma YhWY {F}(s u:state 64 F)child rec parent previous kind message bs pl rows n bo arr tx log buf address msg fence first lo:Yg8O bs pl rows n bo arr tx log buf msg fence first s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjk s rec parent previous kind message ->YF s child ->YF u parent ->Yj u=Yj(YfO s parent previous) ->packet_live u u parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo ->active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo.
Proof.
intros(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&Old)Cur(Pa&Pr&Ki&Ms)Act New Frame Safe.
pose proof Stack as(Ev&Rc&_);unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Unique:forall e,YF u e ->e=parent).
{ intros e H;unfold YF in H,New;rewrite New in H;now injection H. }
split;intros e E;rewrite(Unique e E);[|exact Safe].
intros l data cap Slot Data Cap Small Cold.
unfold Yl in Slot,Data,Cap;rewrite Mem in Slot,Data,Cap.
destruct(Old l data cap Slot Data Cap Small Cold)as(Fit&owns&Rt&O).
split;[exact Fit|exists owns;split;[|exact O]].
apply(Yje s u bs tx msg fence first owns Rt Dom(f_equal(@be 64 F)Frame)).
- intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity.
- intros;now rewrite Mem.
Qed.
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
Import Qbm5 QbWX QzT QbRb Qui Qbxf QbmJ QbxR Q9e Q97 Qb2 Qas QZ QU Qyh Qc5 QfC QbN QaG QbE QqO QaE QQ QLb QP8 QzF QuO QX4 Qab QsB QeC QN Qds QdS Qbxg QDp QbWU QbWW QbWV Qbxj QbOX Qbxl QbxP QbxY Qae Qbm6 QcD.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Return.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YhWZ(start:S)kb(u:S)parent previous:Prop:=storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\ YcF u parent previous/\ (YgLN u parent msg \/ ~Yfz7 u).
Theorem YhWa(start head x s u v:S)child rec parent previous kind message rest p o cell dir floor packet stop kb:let builder:=BuilderKeyBuffer buf in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in YBM bs pl rows n bo arr tx log buf address msg fence first lo start x ->YaH x child rec((parent,previous)::rest) ->YkR x s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->G s ->Yg8O bs pl rows n bo arr tx log buf msg fence first s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yjk s rec parent previous kind message ->w2n child+280<=w2n previous ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yj u=Yj(YfO s parent previous) ->Ya u(strlit "child")child -> (p=Ykj \/p=YlU) ->evaluate(p,u)=(o,v) -> (o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent previous ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo -> ~Good v ->(exists ws item,Yaz x ws item/\Yaz s ws item) ->YKt x parent msg/\YhWZ start kb u parent previous.
Proof.
intros builder G Bx Chain Prot Before After M Gs(Joint&c&r&par&prev&kind0&m&Stack&Link&Kind&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&C&Pk&Logs&Floor&_)Act Cur(Pa&Pr&Ki&Ms)Ahead Pl Bo Frame Ch Which Arm Flow ViewEnd Layout Active Lost Caches.
pose proof Stack as(Ev&Rc&_);unfold YF in Ev,Act;rewrite Act in Ev;injection Ev as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof Link as(P0&P8&_);rewrite Pa in P0;injection P0 as<-;rewrite Pr in P8;injection P8 as<-.
assert(Dom:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs _ _)Frame).
assert(Code:code u=code s)by exact(f_equal(@code _ _)Frame).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(Mem:memory u=memory s)by exact(f_equal(@memory _ _)Frame).
assert(Byte:be u=be s)by exact(f_equal(@be _ _)Frame).
assert(View:(memory u,memaddrs u,be u)=(memory s,memaddrs s,be s))by(now rewrite Mem,Dom,Byte).
assert(Keys:forall k,List.In k(Yag true::Yjb) ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k InK;rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(Gu:G u).
{ eapply Yv2;[exact M|exact Dom|exact Byte|intros;apply Keys;now right|apply Keys;now left|intros;now rewrite Mem|exact Gs]. }
assert(Iu:Yex u parent previous bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Frame(YR2 s child rec parent previous bs pl rows n bo arr tx log builder msg fence first Stack ltac:(lia)Saved(proj1 Joint))). }
assert(Bu:Yae u parent).
{ apply(Yjs s u parent);[rewrite(f_equal(@globals _ _)Frame:globals u=globals(YfO s parent previous));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite Mem;reflexivity|exact Buf]. }
assert(Cu:Ycx u bs tx msg fence first[(parent,previous)]).
{ eapply YfGm;[exact C| |exact Dom|exact Byte| |intros;now rewrite Mem|intros;now rewrite Mem].
- intros p0 r0[E|[]];injection E as<- <-;exact Pk.
- intros k InK;apply Keys;right;exact InK. }
assert(Pu:YcF u parent previous).
{ apply(Yop s u parent previous Pk Dom);[|intros;now rewrite Mem].
intros low(h&H&B);exists h;rewrite Keys by(right;now left);auto. }
assert(Fu:Yvl u parent fence)by(unfold Yvl,Yl;rewrite Mem;exact Floor).
pose proof(Ygvf start x s u child rec parent previous rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain Prot Mem Fr)as Bank.
assert(Zero:Yl u parent 216=Word(n2w 0))by(unfold Yl;rewrite Mem;exact(proj1 SO)).
pose proof(YgLG start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s u parent previous Frame Layout)as Lu.
enough(BadStart:YgLN u parent msg \/ ~Yfz7 u).
{ exact(conj(YgvG x s u parent previous msg Prot Frame Caches(proj1(proj1 Iu))Fr Pu BadStart) (conj Lu(conj Pu BadStart))). }
destruct(classic(YgLN u parent msg))as[Conflict|Clear];[now left|right].
destruct(classic(Yfz7 u))as[Capacity|Small];[exfalso|exact Small].
assert(Gu0:Good u).
{ refine(conj Active(conj _ Capacity)).
intros ev E;pose proof(proj1(proj1 Iu))as A;unfold YF in E,A.
rewrite A in E;injection E as<-;exact Clear. }
destruct Which as[->| ->].
- destruct(Ygvg s u v child parent previous o bs pl rows n bo arr tx log buf msg fence first Joint Act Fr Low Gap Parent Mu Ch Iu Bu Bank Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
destruct(YhHX start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s u a c child parent Joint Act Mu Ch Fr(proj1(proj1 Ic))View Lu Roll Account)as(La&Lc).
exfalso;apply Lost.
pose proof(YhHc start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After s u a c child parent previous Joint Act Mu Ch Fr Low Gap Parent Iu Bu Zero Pu View Lu La Roll Account Gu0)as Ok.
destruct Lc as(ws&item&L&_&_&_&_& (Cache&_) &_).
exact(YhHW c v YBc parent previous o bs pl rows n bo arr tx log buf address msg fence first lo Before After(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd(ex_intro _ ws(ex_intro _ item Cache))Ok).
- destruct(Ygvh head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Low Gap Above Ch Iu Bank Zero Pl Bo Gu Cu Pu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Arm Flow)as(c&Succ&Tail&Mc&Bc&Ic&FC).
destruct(YhHY start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u c child parent previous Mu Fr Above Ch Iu Cu Pu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Active Lu Succ)as[Lc|Conflict];[|contradiction].
assert(Bad:~Good c).
{ intro Ok;apply Lost.
destruct Lc as(ws&item&L&_&_&_&_& (Cache&_) &_).
exact(YhHW c v YuW parent previous o bs pl rows n bo arr tx log buf address msg fence first lo Before After(or_intror eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd(ex_intro _ ws(ex_intro _ item Cache))Ok). }
destruct(YhHf start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Mu Fr Above Ch Iu Cu Pu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Lu Succ(proj1(proj1 Ic))Gu0 Bad)as(hp&Hhp&Missing).
apply Missing.
refine(YhH3 u c hp child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu(YVT s u parent bs pl rows n bo arr tx log builder msg fence first Mem Logs)Fu Succ Capacity Hhp _).
destruct(proj1(proj1(proj2 Iu)))as(h&_&_&_&Ptr&Al&Max&_).
unfold Yn in Hhp,Ptr;rewrite Hhp in Ptr;injection Ptr as<-.
exact(YhHI u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch Hhp Max Al Pu Succ).
Qed.
End Return.
End Qc76.
Module Qc77.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbSa QbiR QN4 Qbbi Qbbn QDp Qbm8 Qbmg QOA Ql9 Qe0 QaF Qcp FrameIterationWork QbT QaG QVj Qxf QQ Qbz Qbd Qaz Qb5 QCR QlQ QJ Qab Qaj Q4y QY QN Q8V QG Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhWb input ctxt s0 clock0(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock clock0 s0 in let s:=dec_clock x in reached QG.entry_call start YR s ->mapped x ->Ywj start x bs tx msg fence first ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->evaluate(YR,s)=(None,t) ->source_work YE YR s=Some k ->Yyu t r p ->YY7 x t pl bs msg r p ->Yr6 s t k Ygod.
Proof.
intros D start s At M(((ev&rec&tail&root&stack&Live&Nest&Spill&_) &_) &_) (ws&item&_&_&_&_&Loc& (Cache&_) &_)Run Work Edge Bad.
pose proof(proj1 Live)as(Ev&Cur&_).
pose proof Cache as(hp&H&A&Max&_).
destruct(classic(YbH s t k))as[Finish|Go];[now left|right].
destruct(YlZ s t k(proj1 M)Run Work)as[Finish|(pc&u&op&j&Pc&Fetch&Call&Grade&End&Cost)];[contradiction|].
set(en:=Ybj(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj(Ykn YR s s t k pc(proj1 M)(reached_root _ _)Run Work Go Pc) (conj Call(conj End _))))).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS x ev rec Live)as Low.
assert(Fail:Yfd en op ->YdO en u ev rec ->False).
{ intros Price Bank.
assert(Bt:YdO x t ev rec).
{ refine(Ysj x u t ev rec _ Bank).
change(Qaj.Yx(Yj t)=Qaj.Yx(Yj u));now rewrite End. }
refine(YgwI x t ev rec tail root stack r p pl bs msg(conj Ev(conj Cur Spill))Nest(proj1(proj1 Bt))(proj2 Bt)_ Edge Bad).
change(cache_step x(Yj t)pl bs msg);rewrite End.
exact(YgwJ en u ev rec hp ws item pl bs msg op Cache Loc H Price Fetch M Fr Low Gap(proj1 Live)Call). }
assert(No:~(w2n op=53 \/exists c,w2n op=YGL c)).
{ intro Test.
assert(Price:Yfd en op)by(left;right;right;right;destruct Test as[Hit|Hit];[now left|right;now left]).
apply(Fail Price).
change(eval en Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Test as[Data|(c&Jump)].
- rewrite Data in Fetch.
exact(YfKn input ctxt s0 clock0 en u ev rec D(reached_trans _ _ _ _ _ _ At(Ykn YR s s t k pc(proj1 M)(reached_root _ _)Run Work Go Pc))Fetch M Fr Gap Live Call).
- rewrite Jump in Fetch;exact(YfJo c en u ev rec Fetch M Fr Gap Live Call). }
split.
- destruct(Yq0(w2n op))eqn:C;[|exact(YgBk op C)].
exfalso;apply(Fail(or_introl(YfKq op C))).
exact(Ye1v en u ev rec hp(w2n op)C Fetch M Fr Low Gap H Max Live Call).
- split.
+intro E;exact(Fail(or_intror(or_introl E))(YfeR en u ev rec op E Fetch M Fr Gap Live Call)).
+split.
2:{ exact(conj(fun E=>No(or_introl E))(conj(fun E=>No(or_intror(ex_intro _ false E)))(fun E=>No(or_intror(ex_intro _ true E))))). }
intro Short;apply(Fail(or_intror(or_intror Short))).
destruct Short as(other&Active&Test);unfold YF in Active;change(YF x other)in Active.
unfold YF in Active,Ev;rewrite Ev in Active;injection Active as<-.
exact(Yg2L en u ev rec op M Fr Gap Live Test Fetch Call).
Qed.
End Qc77.
Module Qc78.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qzq QhU QbiR QbiS QbiV Qfg QmI QbRr Qbbi Qbbn QDp QbWT Qbml Qbm8 Qbmg QcI Qag QYJ Ql9 Qe0 QaF FrameIterationWork QbT QaG QaE QQ QWg Qmh Qbz Qbd QhK QJ Qab Qaj QY QN QG Qae QU3 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhWc input ctxt s0 k(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped x ->reached QG.entry_call start YR(dec_clock x) ->FLOOKUP(globals x)Yeu=Some(ValWord kb) ->YZ x ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n pl+64<=w2n bs ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yyu t r p ->YY7 x t pl bs msg r p ->Yr6(dec_clock x)t j Ygof ->Yr6(dec_clock x)t j Ygoo.
Proof.
intros D start M At Key Arena Before After PL((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &_) &_) &Pre&_)BufHead Layout Edge Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybj(YaX(dec_clock x))pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj(conj Other _)_)))))).
all:pose proof(proj1 Live)as(Ev&Cur&_);destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_);pose proof(YcS x ev rec Live)as Low;pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit;change(eval en Yaq=Some(ValWord(n2w(w2n op))))in Fetch;intro Test.
all:assert(Fail:YdO en u ev rec ->cache_step en u pl bs msg ->False)by(intros Bank Keep;assert(Bt:YdO x t ev rec)by(refine(Ysj x u t ev rec _ Bank);change(Yx(Yj t)=Yx(Yj u));now rewrite End);refine(YgwI x t ev rec tail root stack r p pl bs msg(conj Ev(conj Cur Spill))Nest(proj1(proj1 Bt))(proj2 Bt)_ Edge Bad);change(cache_step x(Yj t)pl bs msg);rewrite End;exact Keep).
- destruct(Ygoh input ctxt s0 k en u ev rec(w2n op)bs pl rows n bo arr tx log buf address msg fence first lo kb D Hit Test Fetch M Fr Gap Live(owned_packet_frame x en _ _ _ _ _ eq_refl Pre) (YjO start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout)Key Call)as(ws&item&Cache&Late).
apply Fail.
+destruct Test as[E|E];rewrite E in Fetch.
*exact(YU9 input ctxt s0 k en u ev rec(n2w 64)D Hit ltac:(vm_compute;reflexivity)Fetch M Fr Gap Live Call).
*exact(YfSV input ctxt s0 k en u ev rec D Hit Fetch M Fr Gap Live Call).
+destruct Layout as(w&q&_&_&_&_&Loc& (Old&_) &_).
destruct(live_cache_unique en ws item w q Cache Old)as(-> & ->).
pose proof Cache as(h&H&_).
exists h,ws,item,item;split;[exact H|split;[exact Cache|split;[exact Loc|split;[intros X Away _;exact Away|exact Late]]]].
- destruct BufHead as(e&a0&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YF in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
destruct Pre as(_& (_&_&_&_&_&_&_&BT&TF&FM&_) &_).
destruct Layout as(ws&item&_&_&PW&_&Loc& (Cache&_) &_).
pose proof Cache as(hp&H&_).
pose proof Hit as HitSite;clear Hit.
assert(Facts:YdO en u ev rec/\ (forall key,List.In key[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals u)key=FLOOKUP(globals en)key) /\ forall a,w2n a+8<=scratchStart ->memory u a=memory en a).
{ destruct Test as[Hit|(rev&Hit)];rewrite Hit in Fetch.
- exact(conj(YfLc en u ev rec Fetch M Fr Gap Live Buf Arena Call) (proj2(YfM2 en u ev rec Fetch M Fr Low Gap(proj1 Live)Buf Arena Call))).
- exact(conj(YfNZ input ctxt s0 k en u rev ev rec D HitSite Fetch M Fr Gap Live Buf Arena Call) (proj2(YfNX input ctxt s0 k en u rev ev rec D HitSite Fetch M Fr Low Gap Live Buf Arena Call))). }
destruct Facts as(Bank&Keys&Keep).
apply(Fail Bank).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
refine(Ygwb en u hp ws item pl bs msg ltac:(lia)ltac:(lia)Cache Loc H _ _ Dom Be _).
+unfold Yn;rewrite Keys by(cbn;tauto);exact H.
+exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,en) (proj1 M)eq_refl _ _ Call).
+intros a _;apply Keep.
Qed.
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
Import QhU QbiV QbiW Qgx Qep QmI Qbbi Qbgo Qbbn QDp Qbml Qbm8 Qbmg QcI Qag Qaw Ql9 Qe0 Qan QaF FrameIterationWork QbT QaG QmA QQ Qbz Qbd QJ Qab Qaj QY QN QG Qae Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhWd input ctxt s0 k(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->mapped x ->reached QG.entry_call start YR(dec_clock x) ->YZ x ->Yln x ->w2n YG<=w2n pl ->w2n pl+64<=w2n bs ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yyu t r p ->YY7 x t pl bs msg r p ->Yr6(dec_clock x)t j Ygoo ->Yr6(dec_clock x)t j Ygoq.
Proof.
intros D start M Mx At Arena Meter Sponge PL((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &_) &_) &Pre&_)BufHead(ws&item&_&_&PW&_&Loc& (Cache&_) &_)Edge Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybj(YaX(dec_clock x))pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
destruct(classic(Ynd en(w2n op)))as[Test|No].
2:{ destruct(YgE6 en(w2n op)No(Ygor _ _ Other))as[In|(_&Fail)];[exact In|].
exfalso;exact(proj2(proj2(YrF x en Meter eq_refl))_ Fail). }
exfalso.
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(YcS x ev rec Live)as Low.
pose proof(reached_trans _ _ _ _ _ _ At Site)as Hit.
destruct BufHead as(e&r0&tl&rt&st&L&_&_&_&_&Buf&_).
pose proof(proj1(proj1 L))as E;unfold YF in E,Ev;rewrite Ev in E;injection E as Eq;subst e.
change(eval en Yaq=Some(ValWord(n2w(w2n op))))in Fetch.
destruct Pre as(_& (_&_&_&_&_&_&_&BT&TF&FM&_) &_).
pose proof Cache as(hp&H&_&Max&_).
pose proof(YUk start en M(Yac guestAst _ s0 D)Hit)as KR.
destruct(YgE3 input ctxt s0 k en u(w2n op)ev rec hp D Hit Test KR Mx Arena Live Buf Fetch Fr Low Gap H Max Call)as(_&Keys&Keep).
destruct(Ygl7 input ctxt s0 k en u(w2n op)ev rec D Hit Test(proj2 Other)KR Mx Arena Live Buf Fetch Fr Low Gap Call)as(Bank&_).
assert(Bt:YdO x t ev rec).
{ refine(Ysj x u t ev rec _ Bank).
change(Yx(Yj t)=Yx(Yj u));now rewrite End. }
refine(YgwI x t ev rec tail root stack r p pl bs msg(conj Ev(conj Cur Spill))Nest(proj1(proj1 Bt))(proj2 Bt)_ Edge Bad).
change(cache_step x(Yj t)pl bs msg);rewrite End.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
refine(Ygwa en u hp ws item pl bs msg ltac:(lia)ltac:(lia)Cache Loc H _ _ Dom Be _).
- unfold Yn;rewrite Keys by(cbn;tauto);exact H.
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,en) (proj1 Mx)eq_refl _ _ Call).
- intros a A Bound;apply Keep;lia.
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
Import BBCopy Qlz Qfg Qep QzC QbRv QmI QbYa Qbbi QbgU Qbie Qbdg Qbbn Qbig Qbh0 QDp QbWT Qbmh Qbm8 Qbmg QbmA QcI Qas QZ QT Qaw QYJ Ql9 Qcl QaF Qaa FrameIterationWork QaG Qah QaE Qos QQ Qbd QwD Qai QJ Qab QY QN QG QdJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhWe input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in Yer s ->reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock sys ->w2n log+YP<=w2n tx ->Yb8 s tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 93)) ->evaluate(Yz,s)=(None,t) ->YgwK s t pl bs msg.
Proof.
intros D start main builder Copy Root Site U P Cut After Fields Key Kpl PL Layout(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Qaw.Yac guestAst _ s0 D)as Base.
assert(Align:Yid s ev rec).
{ split;[exact Live|].
specialize(Copy ev Ev);unfold Yzt in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt s ev 32)A). }
assert(Watch:forall i,i=72 \/i=80 ->YdO s t ev rec/\Yfm s t bs tx msg fence first/\Yl t rec i=Yl s rec i).
{ intros i Choice;destruct(YBl ev rec i Fr Gap Choice)as(Unt&Hand).
set(a:=(rec+n2w i)%w).
assert(OffR:w2n a=w2n rec+i)by(apply Yo;pose proof(w2n_lt ev);lia).
assert(Slot:saved_slot ev rec a)by(split;[lia|split;[lia|exists i;split;[lia|reflexivity]]]).
assert(Clear:YUN ev rec a).
{ refine(conj Slot(conj Unt(conj(proj1 Slot)_))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
exact(YglW input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb a D M Base Root Site Cut U P After Fr Gap Lo Align Fields Key Kpl PL Layout Fetch Call Clear Hand(YLh s ev rec a _ Slot(conj Live eq_refl))). }
destruct(Watch 72(or_introl eq_refl))as((Xt&Obs) &_).
intros q v Edge.
refine(YgwI s t ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N(proj1 Xt)Obs _ Edge).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
destruct(proj1(proj1(proj2 X)))as(tab&keys&nodes&ord&max&size&stride&Name&_).
assert(O:Yev s ev(ev+n2w 88)%w)by(left;exists tab;split;[exact Name|now left]).
destruct(YFC s root stack ev rec tail l hp N X Hp Hi _ O ltac:(rewrite Off by lia;lia))as(Cls&Hand&Unt&Rx&Cell).
assert(Skip:(ev+n2w 88)%w<>(ev+n2w 32)%w/\(ev+n2w 88)%w<>(ev+n2w 40)%w).
{ split;intro Q;apply(f_equal(@w2n 64))in Q;rewrite !Off in Q by lia;lia. }
destruct(YgvN input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log buf msg fence first lower address lo kb _ D M Base Root Site Cut U P After Fr Gap Lo(proj1 Live)Fields Key Kpl PL Layout Fetch Call(conj Cls(conj Unt(conj Rx Skip)))Hand Cell)as((ws&item&Old&Late) &_).
destruct Layout as(w&z&_&_&_&_&Loc& (Cache&_) &_).
destruct(live_cache_unique s ws item w z Old Cache)as(-> & ->).
exists hp,ws,item,item;split;[exact Hp|split;[exact Old|split;[exact Loc|split;[intros Z Away _;exact Away|exact Late]]]].
Qed.
Theorem YhWf input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yb8 s tx ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n kb+128<=w2n pl ->w2n pl+64<=w2n bs ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yln x ->Yyu t r p ->YY7 x t pl bs msg r p ->Yr6 s t j Ygp6 ->Yr6 s t j Ygp9.
Proof.
intros s D start main Sys At U P Time Before After Fields Key Kpl PL Layout Sep Bank Live Fuel Edge Bad Pending.
refine(YgwM x t j pl bs msg r p Ygp6(fun v=>v=93)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Cut:lower<=clock sys).
{ destruct(evaluate(main,sys))as[o fin]eqn:R0;cbn in Time;pose proof(evaluate_clock _ _ _ _ R0);lia. }
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhWe input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D(proj1(YrF x en Fuel Eq))Sys(reached_trans _ _ _ _ _ _ At Site)U P Cut After _ _ Kpl PL(YjO start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YA0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt9 start x en Eq Le Bank)Sep) (YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call).
- change(Yb8(Yj en)tx);rewrite Eq;exact Fields.
- rewrite(f_equal globals Eq:globals en=globals s);exact Key.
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
Import Qlz QLN QCi Qbbr QbRv QmI Qbfu Qbk5 Qbbi QbgU Qbii Qbh2 Qbbn Qbig QbbD Qbh5 QDp QbWT Qbmh Qbm8 Qbmg QcI Qas QT QdZ Ql9 Qan QaF Qaa FrameIterationWork QaG Qzy QaE Qos Qfs QsY Qai QJ Qab QY QN QG QdJ.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Theorem YhWg input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb8 s tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 71)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->YgwK s t pl bs msg.
Proof.
intros D start main builder Root Site U P Time Floor Fields Before After(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&LiveRows) (((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &_)Fetch Call Saved.
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
unfold YF in E,Ev;rewrite Ev in E;injection E as Ec;subst c.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
pose proof(proj1 Saved ev Ev)as PlaceEv.
destruct PlaceEv as(cm&target&Ptr&Tgt&TK&Place).
assert(Lim:w2n cm+40<=scratchStart \/w2n ev+280<=w2n(cm+n2w 32)%w).
{ destruct Place as[->|High];[left|now right].
change(w2n hp<=scratchStart)in Hi;lia. }
assert(W:forall a,(YUN ev rec a \/YeR ev rec a) ->Ye9 ev rec a ->cellP s ev rec a(memory s a) ->YfW s t tx msg/\YdO s t ev rec/\Yfm s t bs tx msg fence first/\memory t a=memory s a).
{ intros a Clear Hand Cell;destruct TK as[Sep|Resident].
- split.
+refine(proj2(proj1(YgVe input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first aa ak D Root Site U P Time Floor Order N _ Lo J Ix L Fetch Call _(or_introl eq_refl)))).
exists cm,target;exact(conj Ptr(conj Tgt(conj Sep Place))).
+exact(YglZ input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a D Root Site U P Time Floor Order N Lim Ptr Tgt Sep Lo J Ix L Fetch Call Clear Hand Cell).
- exact(Ygld input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak a D Root Site U P Time Floor Order N Lim Ptr Tgt Resident Fields Lo J Ix L Fetch Call Clear Hand Cell). }
destruct(YkM s ev rec 112 Fr Gap(proj1 X)eq_refl)as(Cls0&Hand0&Unt0&Rx0&Cell0).
assert(Clear0:YeR ev rec(ev+n2w 112)%w).
{ refine(conj Cls0(conj Unt0(conj Rx0 _))).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
split;intro Q;apply(f_equal w2n)in Q;rewrite !Yo in Q by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(W _(or_intror Clear0)Hand0 Cell0)as(_& ((Xt&_) &Obs) &_).
pose proof(proj1(YgrD input ctxt s0 k sys s t lower root stack ev rec tail l bs pl rows n bo arr tx log builder msg fence first cm target aa ak first(n2w 0)address lo L0 ws item kb D Root Site U P Time Floor Order Before After N Lim Ptr Tgt TK Fields Lo J Ix L Work Prefix LiveRows Fetch Call))as Ct.
intros q v Edge.
refine(YgwI s t ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N Xt Obs _ Edge).
exists hp,ws,item,item;split;[exact Hp|split;[exact(proj1 Prefix)|split;[exact Loc|split;[intros Z Away _;exact Away|exact(proj1 Ct)]]]].
Qed.
Theorem YhWh input ctxt s0 k sys lower(x t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yb8 x tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Ye2 bs tx msg fence first x ->Yyu t r p ->YY7 x t pl bs msg r p ->Yr6 s t j Ygp9 ->Yr6 s t j saved_self_left.
Proof.
intros s D start main Sys At U P Time Floor Fields Before After Layout Sep Bank Live Read Edge Bad Pending.
refine(YgwM x t j pl bs msg r p Ygp9(fun v=>v=71)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhWg input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor _ Before After(YjO start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq Layout) (YA0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt9 start x en Eq Le Bank)Sep) (YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en Eq Live)Fetch Call(Yog bs tx msg fence first x en Eq Read)).
change(Yb8(Yj en)tx);rewrite Eq;exact Fields.
Qed.
End Qc7B.
Module Qc7C.
Import QzT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qep QzC QbRv QmI QzT QbhI Qbfu Qbk9 Qui Qbbi Qbii Qbbn Qbik QoP QbaS QDp QbWT Qbmh Qbm8 Qbmg QcI Qas QT QYJ Qan QzJ Qcl QaF FrameIterationWork QaG QaE Qos QQ Qai QJ QY QN QG Qay Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.
Theorem YhWi input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yer s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 84)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgwK s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time(((Bank&Xs) &Chain) &_)Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib PL B After O BA Low KeyGap Early Fetch Call Before Key Target Layout.
destruct Bank as(ev&rec&tail&root&stack&Exec&N&Spill&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof Layout as(ws&cache&items&Work&PW&Placed&Loc&Prefix&Sep&Rows).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yid s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzt in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt s ev 32)A). }
destruct(YFW s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (proj1 Target ev E))as(cm&target&Ptr&Cell&SlotSafe&Account).
assert(LocalG:Ybz s bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s).
{ exact(conj(proj1 Before)(conj(proj1(proj2 Before))(fun _ _=>eq_refl))). }
destruct(YgrL input ctxt s0 k lower sys s s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b ws kb cache items cm target D M Base Sys Site Time U P Sponge Nib(ex_intro _ _ Site) (or_intror Early)PL KeyGap After O BA Low Fr Gap Align L Key(or_introl SlotSafe)Ptr Cell Account Work PW Placed Loc Prefix Sep Rows LocalG Fetch Call)as(_&_&RowsT&Pt&next&Ct&GapT&LocT&Carry).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&_).
pose proof(layout_head_cache start s bs pl rows n bo arr tx log buf address msg fence first lo kb Key Layout)as CacheHead.
destruct(YgEF input ctxt s0 k sys s t ev rec bs pl rows n bo arr tx log builder msg fence first a b lower D M Base Sys Site Fr Gap Align L Time U P CacheHead Fetch Call)as((Xt&Obs) &_).
intros q v Edge.
refine(YgwI s t ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N(proj1 Xt)Obs _ Edge).
exists hp,ws,cache,next;exact(conj Hp(conj(proj1 Prefix)(conj Loc(conj(Carry hp Hp)(proj1 Ct))))).
Qed.
Theorem YhWj input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR s ->lower<=clock(snd(evaluate(main,sys))) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yln x ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log<=w2n bo ->w2n bo+88<=w2n arr ->w2n log<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->G x ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->Ye2 bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yyu t r p ->YY7 x t pl bs msg r p ->Yr6 s t j saved_self_left ->Yr6 s t j YgpE.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib PL B After O BA Low KeyGap Early Before Key Ready Layout Edge Bad Pending.
refine(YgwM x t j pl bs msg r p saved_self_left(fun v=>v=84)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
refine(YhWi input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb D M Base U P Sys(reached_trans _ _ _ _ _ _ At Site)Time(YA0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt9 start x en Eq Le Bank)Sep) (proj1(YrF x en Fuel Eq)) (YpP bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)SP Nib PL B After O BA Low KeyGap Early Fetch Call(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before)_(Yog bs tx msg fence first x en Eq Ready) (YjO start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout)).
rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End Qc7C.
Module Qc7D.
Import QcY Qd1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import BBCopy Qbhg QbkH QbkJ Qbhl Qbkb Qbkd QbaN QbZl QbWY QbWX Qbbr Qep QzC QbRv QmI QbWk QzT QbhI Qbfu QbkK Qui QbOY Qbbi Qbbn Qbik Qbim QbZd QbNw QDp QbWT Qbmh Qbm8 Qbmg Qro QcI Qas QT QYJ QdU Qan QzJ QbQw QmN Qcl QaF Qaa FrameIterationWork QbN QaG QaE Qos QQ Qbz Qai QJ Qeh QeC QY QN QG Qay Qd3.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Theorem YhWk input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yer s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->Ygm s tx ->Yb2 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Yzo s ev msg bs ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->YgwK s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout((Res&Pack) &Clear&Capacity).
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yid s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzt in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt s ev 32)A). }
destruct(YgTV s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix)Target)as(cm&target&Ptr&Cell&SlotSafe&Lookup).
destruct Target as(pm&addr&Ep&Ec&K0&_).
rewrite Ptr in Ep;injection Ep as<-;rewrite Cell in Ec;injection Ec as<-.
destruct(YkM s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_&_&_&Lev&_).
assert(Off112:YMf ev(ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YMR s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0&Live0&Safe).
destruct(YfzU s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:Yhi bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(Ygrf s bs tx msg fence first ev rec tail C(Res ev E))as RX.
destruct(YgsD input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target(YcH s ev)items ws cache(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q I=>Safe q(proj2(Both q I)))Off112 ltac:(lia)Lev)as(Stt&_).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Limit&_).
destruct(YgsF input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache initial(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib OriginHead HeadPath Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia)Lev)as(_&_&_&_&_&next&Ct&_&_&Carry).
intros q v Edge.
refine(YgwI s t ev rec tail root stack q v pl bs msg Chain N Stt _ _ Edge).
2: { exists hp,ws,cache,next;exact(conj Hp(conj(proj1 Prefix)(conj Loc(conj(Carry hp Hp)(proj1 Ct))))). }
intros watch(Obs&Diff).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Bound:w2n rec<=w2n watch/\(w2n watch<w2n ev \/w2n ev+280<=w2n watch)).
{ destruct Obs as[(i&I& ->)|Hi];[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia. }
refine(proj2(YgUO input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target initial ws cache watch D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After ltac:(lia)BA ltac:(lia)Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ ltac:(lia) (proj1 Bound) (conj _ Diff))).
all:intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite Off in Eq by lia;lia.
Qed.
Theorem YhWl input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yer s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->Ygm s tx ->Yb2 s bs tx ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Ygn7 s ev bs tx msg fence first ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->YgwK s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy(Ix& (child&r&a&b&Fr&Lo&Gap&St&L) &_)Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Marks Reads Older Above Packet Target Layout((Res&Pack) &Clear&Capacity).
pose proof Layout as(ws&cache&initial&Work&PW&Placed&Loc&Prefix&Sep0&Rows0).
pose proof(proj1(proj1 X))as(E&R&_).
pose proof St as(E' &R' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
assert(Align:Yid s ev rec).
{ split;[exact(proj1 X)|].
specialize(Copy ev E);unfold Yzt in Copy;apply andb_true_iff in Copy as(A&_);apply N.eqb_eq in A.
eexists;exact(conj(Ybt s ev 32)A). }
pose proof Target as(pm0&addr0&P0&C0&K0&Linit).
destruct(YFW s ev bs pl rows n bo arr tx log builder msg fence first kb Fr ltac:(lia) (proj1 Ix) (ex_intro _ pm0(ex_intro _ addr0(conj P0(conj C0(conj(or_intror K0)Linit))))))as(cm&target&Ptr&Cell&SlotSafe&Account).
rewrite Ptr in P0;injection P0 as<-;rewrite Cell in C0;injection C0 as<-.
destruct(YkM s ev rec 112 Fr Gap(proj1 X)eq_refl)as(_&_&_&Lev&_).
assert(Off112:YMf ev(ev+n2w 112)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
cbn[List.In]in I;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YMR s s ev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo(Pack ev E))as(L0&Live0&Safe).
destruct(YfzU s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo initial L0 Rows0 Live0)as(items&Rows&Both).
assert(Sep:Yhi bs pl bo tx log msg fence items cache).
{ intros base len c width J Seg;apply(Sep0 base len c width);[|exact Seg].
destruct J as[J|[J|[J|[J|[J|[J|[J|(row&Hit&S)]]]]]]];try tauto.
do 7 right;exists row;exact(conj(proj1(Both row Hit))S). }
pose proof(Ygrf s bs tx msg fence first ev rec tail C(Res ev E))as RX.
destruct(Ygrb input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target(YcH s ev)items ws cache(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib OriginHead Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep Rows Before Fetch Call RX(fun q I=>Safe q(proj2(Both q I)))Off112 ltac:(lia)Lev)as(Stt&_).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Limit&_).
destruct(Ygrd input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target ws cache initial(ev+n2w 112)%w D M Base Sys Site Time U P Sponge Nib HeadPath Early PL KeyGap After O BA Low Older Above Packet Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call Off112 ltac:(lia)Lev)as(_&_&_&_&_&next&Ct&_&_&Carry).
intros q v Edge.
refine(YgwI s t ev rec tail root stack q v pl bs msg Chain N Stt _ _ Edge).
2: { exists hp,ws,cache,next;exact(conj Hp(conj(proj1 Prefix)(conj Loc(conj(Carry hp Hp)(proj1 Ct))))). }
intros watch(Obs&Diff).
pose proof(proj1(proj2 Fr))as HiE;change(w2n ev+280<=2965299200)in HiE.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yo;change(dimword 64)with 18446744073709551616;lia).
assert(Bound:w2n rec<=w2n watch/\(w2n watch<w2n ev \/w2n ev+280<=w2n watch)).
{ destruct Obs as[(i&I& ->)|Hi];[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia. }
refine(proj2(YgnM input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address lo ev rec a b kb cm target initial ws cache watch D M Base Sys Site Time U P Sponge Nib Early PL KeyGap After ltac:(lia)BA ltac:(lia)Marks Reads Fr Gap Align L Key SlotSafe Ptr Cell K0 Work PW Placed Loc Prefix Sep0 Rows0 Before Fetch Call _ ltac:(lia) (proj1 Bound) (conj _ Diff))).
all:intros i I Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite Off in Eq by lia;lia.
Qed.
Theorem YhWm input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys Yz s ->lower<=clock(snd(evaluate(main,sys))) ->YaH s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Ycx s bs tx msg fence first((ev,rec)::tail) ->Yer s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->eval s Yaq=Some(ValWord(n2w 85)) ->evaluate(Yz,s)=(None,t) ->G s ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->Ye2 bs tx msg fence first s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->YgwK s t pl bs msg.
Proof.
intros D start G builder Live main M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key Older Above Packet Saved.
pose proof(proj1(proj1 X))as(E&_).
pose proof(proj2(proj2(proj1(proj1 Joint))))as Reads.
destruct(proj1 Saved ev E)as(pm&addr&Ptr&Cell& [K|K] &Place).
- refine(YhWk input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key(proj1(proj2 Saved))Reads Older Above Packet _).
exists pm,addr;auto.
- refine(YhWl input ctxt s0 k lower sys head s t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys Site Time Chain N X C Copy Joint Sponge Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call Before Key(proj1(proj2 Saved))Reads Older Above Packet _).
exists pm,addr;auto.
Qed.
Theorem YhWn input ctxt s0 k lower sys head x t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in let Live:=fun x:state 64 HostMemory=>Ykf x bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR s ->lower<=clock(snd(evaluate(main,sys))) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yln x ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->(exists p,reached main sys p head) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n(YD bs)+64<=w2n log ->w2n kb+128<=w2n pl ->G x ->FLOOKUP(globals s)Yeu=Some(ValWord kb) ->w2n tx+72<=w2n address ->w2n msg+176<=lo ->lo<=w2n stop ->YfY x bs pl rows n bo arr tx log buf address msg fence first lo ->Ye2 bs tx msg fence first x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yyu t r p ->YY7 x t pl bs msg r p ->Yr6 s t j YgpE ->Yr6 s t j YgpH.
Proof.
intros s D start G builder Live main M Base U P Sys At Time Sep Bank Fuel Joint SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Before Key Older Above Stop Good Ready Layout Edge Bad Pending.
refine(YgwM x t j pl bs msg r p YgpE(fun v=>v=85)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
unfold w2w in Fetch;rewrite Hit in Fetch.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
destruct(YA0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq(Yt9 start x en Eq Le Bank)Sep)as(((H&Xs) &C) &_).
destruct H as(ev&rec&tail&root&stack&Exec&N&Spill&_).
pose proof(proj1 Exec)as(Ev&Cur&_).
pose proof(conj Ev(conj Cur Spill))as Chain.
destruct(Xs ev rec tail Chain)as((l&X) &_).
refine(YhWm input ctxt s0 k lower sys head en u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb root stack ev rec tail l D M Base U P Sys(reached_trans _ _ _ _ _ _ At Site)Time Chain N X(C ev rec tail Chain) (proj1(YrF x en Fuel Eq)) (YpP bs pl rows n bo arr tx log builder msg fence first s en Eq Joint)SP Nib OriginHead HeadPath PL B After O BA Low KeyGap Early Fetch Call(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x en Eq Before)_ Older Above Stop(Yog bs tx msg fence first x en Eq Ready) (YjO start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B After Eq Layout) (Ywx bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)).
rewrite(f_equal globals Eq:globals en=globals s);exact Key.
Qed.
End Qc7D.
Module Qc7E.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import BBCopy QhU QbTk QcD QbSo QbSr QbWY QbTl QbWW Qfg QbWX Qep QbRv QmI Qbbi Qbin Qbbn Qbim QDp QbWT Qbmh Qbm8 Qbmg QcI Qas Qag Qem Qcl QaF FrameIterationWork QaG QbE QaE QQ Qbz Qbd Qac QJ Qab QY QN QG Qae Qar.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhWo(start x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:let s:=dec_clock x in mapped start ->reached QG.entry_call start YR s ->YZ x ->YfY x bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yln x ->Yyu t r p ->YY7 x t pl bs msg r p ->Yr6 s t j YgpH ->Yr6 s t j saved_log_left.
Proof.
intros s M At Ax Good La Before After Sep Bank Fuel Edge Bad Pending.
refine(YgwM x t j pl bs msg r p YgpH(fun v=>160<=v<=164)Edge Bad Pending _).
intros en u op Eq Clock Site _ Hit Fetch Call.
assert(Le:clock en<=clock x)by(change(clock en<=clock x-1)in Clock;lia).
pose proof(Ywx bs pl rows n bo arr tx log buf address msg fence first lo x en Eq Good)as Head.
pose proof(YjO start x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Eq La)as Layout.
assert(Arena:YZ en)by(change(YZ(Yj en));rewrite Eq;exact Ax).
pose proof(proj1(YrF x en Fuel Eq))as Copy.
assert(Ready:YgGz en bs pl rows n bo arr tx log buf address msg fence first lo).
{ destruct(classic(YgGz en bs pl rows n bo arr tx log buf address msg fence first lo))as[Yes|No];[exact Yes|].
exfalso;apply(YgLU en bs pl rows n bo arr tx log buf address msg fence first lo(proj1 Head)(proj1(proj2 Head))).
refine(YgLQ start en bs pl rows n bo arr tx log buf address msg fence first lo kb Layout _ No).
intro Scr;apply No;exact(YgH0 en bs pl rows n bo arr tx log buf address msg fence first lo Scr). }
pose proof(reached_trans _ _ _ _ _ _ At Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Men.
pose proof(Yt9 start x en Eq Le Bank)as Bn.
destruct(YA0 start start x en bs pl rows n bo arr tx log buf address msg fence first lo Eq Bn Sep)as(((B&Xs) &_) & (P&Rt&_) &_).
destruct B as(ev&rec&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
destruct(YaL _ _ _ N)as((Fe&Gap&_) &_).
assert(Buf:Yae en ev).
{ destruct Bn as(e&rr&tl&rt&st&L' &_&_&_&_&Buf&_).
pose proof(proj1(proj1 L'))as E;unfold YF in E,Ev.
rewrite Ev in E;injection E as<-;exact Buf. }
destruct(Yvx en ev Buf Arena(Copy ev Ev))as(H32&H64&Gas&Align&_).
pose proof(Ybt en ev 16)as H16.
pose proof(ex_intro _ _(conj H32 Align):YdK en ev)as Al.
destruct(YgCs start en u root stack ev rec tail l(w2n op)_ _ M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as((St&Obs) &_).
intros q v Park.
refine(YgwI en u ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N(proj1 St)Obs _ Park).
destruct Layout as(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Rows).
destruct Prefix as(Cache&Apart&KeyBuf&hp&old&fresh&warm&Lay&Sep0).
pose proof X as(_& (Act&_) &_&L88).
pose proof(YgGw en ev rec l bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm ws item Act L88 Ev(proj1 Ready)Cache Lay)as Storage.
destruct(Y8i start en u root stack ev rec tail l(w2n op)_ _ hp _ Storage M R Hit Fetch Men N X Buf Arena H16 H64 Gas Al Call)as(_&Bs&Ts&Keep&_&stop&Ptr&A&Bounds).
destruct(evaluate_invariants _ _ _ _ Call)as(D&_&Be&_).
exists hp,ws,item,item;split;[exact(proj1 Lay)|split;[exact Cache|split;[exact Loc|split;[intros F Away _;exact Away|]]]].
destruct Cache as(h&H&_&_&Low&C).
pose proof(proj1 Lay)as H0;unfold Yn in H,H0;rewrite H0 in H;injection H as<-.
exists stop;split;[exact Ptr|split;[exact A|split;[exact(proj2 Bounds)|split;[exact Low|]]]].
refine(YiZ en u hp stop ws item C(proj1 Bounds)_ D Be _).
- exact(Yap _ _(proj1 ws_pointer_after_init) (Yz,en)(proj1 Men)eq_refl _ _ Call).
- intros base len a Region Fit;apply Keep;right;exists base,len;auto.
Qed.
End Qc7E.
Module Qc7F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbkj QblF Qb8R QbWY Qfg QbWX QbRv QmI QbiD QbiJ Qbfu Qbbi Qbiq Qbin Qbbn QDp QbWT Qbmh Qbm8 Qbmg QcI Qas QT Qan QaF FrameIterationWork QbT QaG Qah Qzy QaE Qos QsY QQ Qbd Qac Qai QJ Qab QY QN QG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque dispatcher.
Theorem YhWp input ctxt s0 k sys s t lower bs pl rows n bo arr tx log buf address msg fence first lo kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start main sys ->reached main sys Yz s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Ysd msg tx s ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfk bs pl rows n bo arr tx log builder msg fence first t ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->Yfk bs pl rows n bo arr tx log builder msg fence first s ->eval s Yaq=Some(ValWord(n2w 255)) ->evaluate(Yz,s)=(None,t) ->Ye2 bs tx msg fence first s ->YgwK s t pl bs msg.
Proof.
intros D start main builder Root Site U P Time Floor Before After Orders Good Layout Post(((B&Xs) &Chain) &_) (Ix& (ev&rec&aa&ak&Fr&Lo&Gap&St&L) &e&r&_&_&Se&Buf)Fetch Call Saved.
pose proof(proj1(proj1 Good))as Res.
pose proof Saved as(Loc&Marks&_).
destruct B as(c&cr&tail&root&stack&Live&N&Spill&_).
pose proof(proj1 Live)as(E&R&_).
pose proof St as(Ev&Cur&_).
pose proof(proj1 Se)as Ee.
unfold YF in E,Ev,Ee;rewrite Ev in E,Ee;injection E as Ec;subst c;injection Ee as Ec;subst e.
rewrite Cur in R;injection R as Er;subst cr.
destruct(Xs ev rec tail(conj Ev(conj Cur Spill)))as((l&X) &_).
pose proof(Chain ev rec tail(conj Ev(conj Cur Spill)))as C.
assert(J:rj_inv s ev rec tail l bs tx msg fence first s)by exact(conj X(conj C(fun _ _=>eq_refl))).
pose proof(proj1 L)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
pose proof(YfP input ctxt s0 k s bs tx D(reached_trans _ _ _ _ _ _ Root Site)Bs Ts BT ltac:(lia))as Order.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M Root)as Ms.
destruct(YgoN input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as(Pres&Et&Ct&Keep).
destruct(Ygo9 input ctxt s0 k main sys s t start address lo kb root stack ev rec tail l bs pl rows n bo arr tx log buf msg fence first aa ak lower D Root U P Ms Site Fetch(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Floor Time Layout Orders Marks(Res ev Ev)Call)as((Msg&Mark) &_&Slot&High).
destruct Post as(_& (et&rt&atab&ktab&_&_&_&Stt&Tables&_&Links) &_).
pose proof Stt as(Epost&Cpost&_).
unfold YF in Et,Epost;rewrite Et in Epost;injection Epost as Eq;subst et.
rewrite Ct in Cpost;injection Cpost as Eq;subst rt.
intros q v Edge.
refine(YgwI s t ev rec tail root stack q v pl bs msg(conj Ev(conj Cur Spill))N Stt _ _ Edge).
- intros a([(i&I& ->)|HiA] &Diff);[|exact(High _ HiA)].
apply Keep;split;[left;exists i;split;[lia|reflexivity]|exact Diff].
- pose proof(YgtN s bs pl rows n bo arr tx log buf address msg fence first lo kb input ctxt s0 k sys t lower root stack ev rec tail l aa ak D Root Site U P Time Floor Before After Orders Marks Good Layout(conj N(conj J(conj(conj St L)Ix))) (Loc ev Ev)Order Fetch Call)as Step.
destruct(Y9Z s bs pl rows n bo arr tx log buf address msg fence first lo start ev kb Layout Good Ev)as(ws&item&items&Placed&Gap0&Common&Prefix).
pose proof(proj2(Step ws item items Placed Gap0 Common Prefix))as PostCache.
destruct Layout as(w&row&_&_&_&_&Position&Original&_).
destruct(live_cache_unique s ws item w row(proj1 Prefix)(proj1 Original))as(-> & ->).
exists hp,ws,item,item;refine(conj Hp(conj(proj1 Original)(conj Position(conj _(proj1 PostCache))))).
intros F Away _;exact Away.
Qed.
Theorem YhWq input ctxt s0 k sys lower(x t:S)bs pl rows n bo arr tx log buf address msg fence first lo kb r p j:let s:=dec_clock x in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Ye2 bs tx msg fence first s ->Ysd msg tx s ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo s ->YbZ start s ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s ->Yyu t r p ->YY7 x t pl bs msg r p ->Yr6 s t j saved_log_left ->Yr6 s t j YgpN.
Proof.
intros s D start main Sys At U P Time Floor Ready Orders Good Before After Layout Post Sep Bank Live Edge Bad[Finish|(pc&op&u&Pc&Fetch&Site&Call&End&Other)];[now left|right].
set(en:=Ybj(YaX s)pc)in*.
exists pc,op,u;refine(conj Pc(conj Fetch(conj Site(conj Call(conj End(conj Other _)))))).
intro Hit.
unfold w2w in Fetch;rewrite Hit in Fetch.
refine(YhWp input ctxt s0 k sys en u lower bs pl rows n bo arr tx log buf address msg fence first lo kb D Sys(reached_trans _ _ _ _ _ _ At Site)U P Time Floor Before After(Y8B msg tx s en eq_refl Orders) (Ywx bs pl rows n bo arr tx log buf address msg fence first lo s en eq_refl Good) (YjO start s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Layout) (YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock t)u(eq_sym End)Post) (YA0 start start s en bs pl rows n bo arr tx log buf address msg fence first lo eq_refl(Yt9 start s en eq_refl(N.le_refl _)Bank)Sep) (YpP bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first s en eq_refl Live)Fetch Call(Yog bs tx msg fence first s en eq_refl Ready)r p(YgwL t u r p(eq_sym End)Edge)_).
destruct Bad as[No|[(ev&Act&Fail)|Fail]].
- left;intro E;exact(No(YgwL en x r p eq_refl E)).
- right;left;exists ev;split;[exact Act|].
intro Hi;apply Fail;intros q Above;rewrite(f_equal memory End:memory t=memory u);exact(Hi q Above).
- right;right;intro Keep;apply Fail;change(cache_step x(Yj t)pl bs msg);rewrite End;exact Keep.
Qed.
End Qc7F.
Module Qc7G.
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
Import Qbm5 QbmD QbmF QbmN QbmE QnK QbWY QbWX QzT Qbfu Qui QDp Qbm8 Qbmj QbmM QZ Qcu FrameIterationWork QaJ QaE QQ Qac QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBM bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcu.finish_body).
Theorem YhWr x y r p:mapped x ->G x ->Layout x ->Layout y ->Good x ->Boundary x ->Ye2 bs tx msg fence first x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(YR,dec_clock x)=(None,y) ->~cache_step x y pl bs msg ->YgwS(dec_clock x)y r p msg(fun _ _=>True) ->YgwS(dec_clock x)y r p msg(fun en z=>Ygvn en z pl bs/\ exists ptr,FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ptr) /\Yl en ptr 16=panSem.Word(n2w 2)).
Proof.
intros Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache(mid&ep&en&z&result&At&X&Epi&Test&Same&Hit&Run&Exit&Tail&_&Park&Damage).
exists mid,ep,en,z,result;do 9(split;[assumption|]);split;[|exact(conj Park Damage)].
pose proof(Ywx bs pl rows n bo arr tx log buf address msg fence first lo x(dec_clock x)eq_refl GoodX)as Old.
destruct(YgvY start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)as(Me&Ge&Ce&H&R&Cache&Rows).
assert(Write:Ygvn en z pl bs).
{ refine(Ygvo start x y en z bs pl rows n bo arr tx log buf address msg fence first lo kb Mx Iter Cx Cy Cache _ NoCache).
intros q End;apply Tail.
destruct(proj1(proj1(proj1(proj2(proj2 Bx)))))as(hp&_&_&_&_&_&Cap&BT&TF&FM&MF&FH&_).
change(w2n hp<=scratchStart)in Cap;lia. }
split;[exact Write|].
destruct Rows as(child&rec&parent&prev&kind&message&rest&Chain&Link&Nk&Ahead&Cur&Tag&JointRows).
destruct(classic(kind=n2w 2))as[->|Kind];[exists rec;auto|].
destruct(YgvZ start bs pl rows n bo arr tx log buf msg fence first packet address x en child rec _ parent prev kind message Bx H Chain Link)as(Act&LinkEn).
exfalso;refine(Ygvp bs pl rows n bo arr tx log buf address msg fence first lo start head x en z child rec parent prev kind message rest result cell dir floor packet stop kb Bx Chain H Before After Me Ge _ Act Cur LinkEn Ahead Fence Pl Bo Ce Kind _ Run Write).
2:{ destruct Exit as[(rv&T&_)|E];[left;now exists rv|now right]. }
assert(L:YhL bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(YyZ bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)mid X).
destruct Old as((_&Active) &_).
destruct(Active child(proj1 Chain))as(prior&Reg&Fl&_);exists prior;exact(conj Reg Fl). }
pose proof(Yay _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep&Bank&Joint).
destruct(Ygva start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en(path_mapped _(dec_clock x)_ _ Mx At) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same)as[(Entry&Live)|(ptr&Rc&Two)].
- exact Entry.
- rewrite Cur in Rc;injection Rc as<-;rewrite Tag in Two;exfalso;apply Kind;now injection Two.
Qed.
End Cleanup.
End Qc7G.
Module Qc7H.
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
Import Qbm5 QbmD QbmG Qbgi QbmR QnK QbWY QbWX QzT Qbgc Qbfu Qui QbmJ QXd QDp Qbm8 Qbmj QbmM Qc7G QZ Qcu Qaa FrameIterationWork QaJ QaE QQ Qac QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBM bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcu.finish_body).
Definition YhWs x en z:Prop:=Ygvn en z pl bs/\ exists child rec parent prev message result rest,YsA x en child rec parent prev(n2w 2)message rest/\ YDE bs pl rows n bo arr tx log buf msg fence first en/\ evaluate(body,en)=(Some result,z) /\ YRZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en z child rec parent prev message result.
Theorem YhWt x y r p:mapped x ->G x ->Layout x ->Layout y ->Good x ->Boundary x ->Ye2 bs tx msg fence first x ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->w2n bs<=w2n fence ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->evaluate(YR,dec_clock x)=(None,y) ->~cache_step x y pl bs msg ->YgwS(dec_clock x)y r p msg(fun _ _=>True) ->YgwS(dec_clock x)y r p msg(YhWs x).
Proof.
intros Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache Lost.
destruct(YhWr start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x y r p Mx Gx Cx Cy GoodX Bx Ready Fit Before After Low Addr Fence Pl Bo Iter NoCache Lost)as(mid&ep&en&z&result&At&X&Epi&Test&Same&Hit&Run&Exit&Tail& (Write&ptr&Rc&Two) &Park&Damage).
exists mid,ep,en,z,result;do 9(split;[assumption|]);split;[|exact(conj Park Damage)].
pose proof(Ywx bs pl rows n bo arr tx log buf address msg fence first lo x(dec_clock x)eq_refl GoodX)as Old.
destruct(YgvY start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb x mid ep en Mx Gx Cx Bx Old Fit Before After Low Addr X Epi Test Same)as(Me&Ge&Ce&H&R&Cache&Rows).
split;[exact Write|].
destruct(Y0H start x ep en(proj1(proj2 Bx))Test Same H)as(child&rec&parent&prev&kind&message&rest&Target).
pose proof Target as(Chain&Link&Nk&Fc&Rlo&Rhi&Ahead&Fr&Gap&Act&Cur&Lk).
rewrite Cur in Rc;injection Rc as<-;rewrite(proj1(proj2(proj2 Lk)))in Two;injection Two as ->.
assert(Flow:(exists rv,result=panSem.Return rv) \/exists ex,result=Exception(strlit "EvmErr")ex).
{ destruct Exit as[(rv&T&_)|E];[left;now exists rv|now right]. }
pose proof(Ygvf start x en en child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain H eq_refl Fr)as Bank0.
assert(L:YhL bs pl rows n bo arr tx log buf address msg fence first lo mid).
{ apply(YyZ bs pl rows n bo arr tx log buf address msg fence first lo(dec_clock x)mid X).
destruct Old as((_&Active) &_).
destruct(Active child(proj1 Chain))as(prior&Reg&Fl&_);exists prior;exact(conj Reg Fl). }
pose proof(Yay _ _ _ _ At)as Cut;change(clock mid<=clock x-1)in Cut.
destruct Bx as(Sep&Bank&Joint).
pose proof(Ygvb start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address x mid ep en(path_mapped _(dec_clock x)_ _ Mx At) (Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop x mid X Gx)Ge L Fit Before After Low Addr X ltac:(lia)Sep Bank Joint Ready Epi Test Same)as Entry.
exists child,rec,parent,prev,message,result,rest;refine(conj Target(conj Entry(conj Run _))).
apply NNPP;intro Fail.
assert(Le:YhL bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(w&t&ls&_&_&_&_&_&_&prior& (rn&State) &Floor).
exists prior;split;[now exists rn,ls|exact Floor]. }
pose proof(Ygvw x en z head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address child rec parent prev message result rest Me Ge Le Fit Before After Low Addr Bank0 Entry Target Flow Run Fail)as Keep.
destruct Write as(ws&item& (hp&_&_&_&Base&_) &Early&Tab&EndTab&Bad).
unfold sourceBase in Base.
destruct Bad as[Change|(i&I&Change)];apply Change;unfold Yl;apply Keep;try(cbn in I);rewrite Yo by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Cleanup.
End Qc7H.
Module Qc7I.
Import QcY Qd1.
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
Import QLN Qbm5 QbmD Qbbo Qbju QnK QbWY Qfg QbWX Qbmf QzT Qbfu QbmJ QDp Qbmj Qc7H QZ QT Qan Qaa FrameIterationWork QaE QQ Qa9 Qbd Qac Qai QJ QY QN QG Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhWu input ctxt s0 k lower sys head pre t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let lo:=w2n packet+96 in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->YBM bs pl rows n bo arr tx log buf address msg fence first lo start pre ->Ye2 bs tx msg fence first pre ->YfY pre bs pl rows n bo arr tx log buf address msg fence first lo ->forall r p,~YgwS(dec_clock pre)t r p msg(YhWs head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address pre).
Proof.
intros D start main lo M0 Base Sys SysIter U P Time PL Before After Output Array Height SP Nib OriginHead StorageOrder Fit Low Addr Pl Bo G Layout Bx Ready GoodX r p(mid&ep&en&z&result&At&X&Epi&Test&Same&Hit&Run&Exit&Tail&Q&Park&Damage).
destruct Q as(Write&child&rec&parent&prev&message&ret&rest&Target&Entry&Finish&Normal).
rewrite Run in Finish;injection Finish as<-.
pose proof Target as(Chain&Link&Nk&Fc&Rlo&Rhi&Ahead&Fr&Gap&Act&Cur&Lk).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Sys)SysIter)as Mp.
pose proof(Ywx bs pl rows n bo arr tx log buf address msg fence first lo pre(dec_clock pre)eq_refl GoodX)as Old.
destruct(YgvY start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb pre mid ep en Mp G Layout Bx Old Fit Before After Low Addr X Epi Test Same)as(Me&Ge&Ce&H&R&Cache&Rows).
pose proof(Ygvf start pre en en child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first lo Bx Chain H eq_refl Fr)as Bank0.
assert(Flow:(exists rv,result=panSem.Return rv) \/exists ex,result=Exception(strlit "EvmErr")ex).
{ destruct Exit as[(rv&T&_)|E];[left;now exists rv|now right]. }
destruct Layout as(w&t0&items&Work0&_&_&_&_&_&prior& (rn&Data) &Base0).
assert(L:YhL bs pl rows n bo arr tx log buf address msg fence first lo pre).
{ exists prior;split;[now exists rn,items|exact Base0]. }
pose proof(Ygqw bs pl rows n bo arr tx log buf msg fence first address lo mid ep(path_mapped _ _ _ _ Mp At) (YyZ bs pl rows n bo arr tx log buf address msg fence first lo pre mid X L)Before After Low Addr Epi)as Restore.
pose proof(Yho pre mid en tx msg(YgV pre mid tx msg X) (Yho mid ep en tx msg Restore(YgV ep en tx msg Same)))as Calls.
assert(Matched:Yl pre child 112=panSem.Word message).
{ apply NNPP;intro Bad;apply(YgX1 pre(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
destruct Write as(ws&item&C&Early&Tab&EndTab&Bad).
destruct Ce as(w1&t1&ls&Work&_&_&_&Pref&_).
destruct(live_cache_unique en ws item w1 t1 C(proj1 Pref))as(-> & ->).
assert(BaseWs:88<=w2n ws).
{ destruct C as(_&_&_&_&Bound&_);unfold sourceBase in Bound;lia. }
pose proof(YgwH ws input ctxt s0 k lower sys head pre en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Work BaseWs ltac:(lia)ltac:(lia)M0 Base Sys(reached_trans _ _ _ _ _ _ SysIter Hit)U P Time PL Before After Output Array Height SP Nib OriginHead StorageOrder(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Entry Target Normal Bank0 Pl Bo Flow)as Keep.
destruct Bad as[Change|(i&I&Change)];apply Change;unfold Yl;apply Keep;try(cbn in I);rewrite Yo by(pose proof(w2n_lt bs);lia);lia.
Qed.
End Qc7I.
Module Qc7J.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QnC Qvy Qbk7 QbRt Qbft Qbbi Qbbj Qbm8 Qbm7 QZ Qgz Qhw Qaa QfC QbN QaG Qbz Q4y QeC Qa3 Qio Qsf.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Theorem suspended_pop(start s t:S)child top ev rec tail bs pl tx msg fence first:Ywj start s bs tx msg fence first ->YaH s child top((ev,rec)::tail) ->YV1 bs tx msg fence first s ->Yx0 s msg ->YF t ev ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) ->Yei s t ev rec ->cache_step s t pl bs msg ->Yx0 t msg.
Proof.
intros(((e&cr&fs&root&stack0&Ex&Nested&Spill&_) &All) &Reservations)Chain Old Clear Et Ct Obs(hp&ws&item&next&Ptr&Live&Loc&Carry&New)r p(e0&rt&tl& (E0&R0&Sp) &Edge).
pose proof(proj1 Ex)as(E0' &Rc&_).
pose proof Chain as(Act&Cur&Ch).
unfold YF in E0';rewrite Act in E0';injection E0' as<-.
rewrite Cur in Rc;injection Rc as<-.
pose proof(Ymx _ _ _ _ Spill _ Ch)as Eq0;injection Eq0 as ->.
destruct(All _ _ _ Chain)as((label&_& (_&Full0&_) &_) &_).
pose proof(Reservations _ _ _ Chain)as C.
inversion Nested as[|? stack ? ? ? ? ? N Fc Above0 Gap0];subst.
assert(Full:YyV s tail)by(intros q v I;exact(Full0 q v(or_intror I))).
assert(Prev:spill_chain s ev rec((ev,rec)::tail)).
{ inversion Ch as[|? ? a b k m fs Kind Link Sub];subst.
destruct(spill_head _ _ _ _ Sub)as(rest&Eq);injection Eq as<- <- <-;exact Sub. }
pose proof(Yqt s t ev rec _ _ Prev(proj1(YqG _ _ _ _ _ N))Obs)as Post.
unfold YF in Et;rewrite Et in E0;injection E0 as<-;rewrite Ct in R0;injection R0 as<-.
pose proof(Ymx _ _ _ _ Post _ Sp)as Eq1;injection Eq1 as<-.
assert(Park:Yyu s r p).
{ exists child,top,((ev,rec)::tail);split;[exact Chain|now right]. }
assert(Hi:YpI s t ev).
{ destruct(YaL _ _ _ N)as(((_&Roof&_) &Gap1&_) &_).
change scratchEnd with 2965299200 in Roof.
intros q H;apply Obs;split;[now right|].
intro Eq;rewrite Eq,Yo in H by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Old r p Park)as((_&_&Log) &_).
destruct(YgWl root stack ev rec tail r p N Edge)as(prev&I&Fit&Bound&Pos).
destruct(Ymd _ _ _ _ _ N p prev I)as(Gap&Fr).
pose proof(Full p prev I)as Pk.
assert(Single:Ycx s bs tx msg fence first[(p,prev)]).
{ destruct C as(owns&T&R);exists owns;split;[exact T|].
intros q v[Eq|[]];injection Eq as<- <-;apply R with(r:=prev);right;now right. }
intros[Bad|(l&L&Tiny)].
- refine(YgrG s t bs pl tx msg fence first p prev[]hp ws item next Ptr Single Log Live Loc _ Carry New(Y4h s t ev p prev Hi Fr Gap Pk)Bad).
intro Fail;exact(Clear r p Park(or_introl Fail)).
- destruct Pk as(tab&k&n&o&cap&size&stride&Tab&_& (A&B&D&E&F) & (v&data&count&max&V&_&_&Room&_) &Lower&Above&_).
specialize(Above v V).
pose proof Fr as(_&Roof&_);change(w2n p+280<=2965299200)in Roof.
assert(High:forall q i,w2n prev<=w2n q ->w2n q+i<=w2n p+280 ->Yl t q i=Yl s q i).
{ intros q i H End;unfold Yl;apply Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite High in L by lia;rewrite V in L;injection L as<-.
rewrite High in Tiny by lia;apply(Clear r p Park);right;exists v;auto.
Qed.
End Qc7J.
Module Qc7K.
Import QcY Qd1.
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
Import QLN QbY4 Qbm5 QbY1 Qbbo Qbju QnK QbRv QzT Qbfu Qui Qbjt Q9e QDp Qbm8 Qbm7 Qc7J QbY3 QT Qan FrameIterationWork QaE QQ Qa9 Qbd Qac QhM Qai Qb5 QJ Qab QN QG Qae Qd3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhWv input ctxt s0 k lower sys head pre t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let lo:=w2n packet+96 in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock pre) ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->w2n msg+176<=w2n packet ->88<=w2n log ->w2n tx+72<=w2n address ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre ->storage_layout start pre bs pl rows n bo arr tx log buf address msg fence first lo kb ->YBM bs pl rows n bo arr tx log buf address msg fence first lo start pre ->YBM bs pl rows n bo arr tx log buf address msg fence first lo start t ->Ye2 bs tx msg fence first pre ->Yx0 pre msg ->YgPI(dec_clock pre)t ->cache_step pre t pl bs msg ->Yx0 t msg.
Proof.
intros D start main lo M0 Base Sys SysIter U P Time PL LogStart JournalEnd Output Array Height SP Nib OriginHead StorageOrder Fit Low Addr PlFence BoFence G Layout(Sep&Bank&J) (_&_&Jt)Ready Clear Clean Cache.
pose proof(Yog bs tx msg fence first pre(dec_clock pre)eq_refl Ready)as(Located&Links&Saved&Matched).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Sys)SysIter)as Mp.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop pre(dec_clock pre)eq_refl G)as Gpre.
destruct Layout as(ws&item&items&_&_&_&_&_&_&prior& (rn&Data) &Base0).
assert(LiveZ:YhL bs pl rows n bo arr tx log buf address msg fence first lo pre).
{ exists prior;split;[exists rn,items;exact Data|exact Base0]. }
assert(Limit:w2n msg+176<=scratchStart).
{ destruct(proj1(proj1(proj1 J)))as(hp&old&fresh&warm&Hp&_&Cap&_&T&F&A&B0&_);change(w2n hp<=scratchStart)in Cap;lia. }
assert(Stack:Ycr t).
{ destruct Jt as(_& (ev&rec&aa&ak&Fr&Lo&Gap&St&_) &_).
exists ev,rec;exact(conj Fr(conj Lo(conj Gap St))). }
assert(Heap:exists hp,Yn t hp/\w2n hp<=scratchStart/\w2n msg+176<=w2n hp/\w2n tx+72<=w2n hp).
{ destruct(proj1(proj1(proj1 Jt)))as(hp&old&fresh&warm&Hp&_&Cap&_&T&F&A&B0&_).
exists hp;split;[exact Hp|split;[exact Cap|split;lia]]. }
intros r p Edge Loss.
apply(YgX1 _ Matched).
refine(Ygqv input ctxt s0 k lower sys head(dec_clock pre)t bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address D M0 Base Sys SysIter U P Time PL LogStart JournalEnd Output Array Height SP Nib OriginHead StorageOrder(Yt9 start pre(dec_clock pre)eq_refl ltac:(change(clock pre-1<=clock pre);lia)Bank)Located _).
refine(Ygkq bs pl rows n bo arr tx log buf address msg fence first start head pre t cell dir floor packet stop Mp Gpre LiveZ Fit LogStart JournalEnd Low Addr PlFence BoFence Sep Bank J Links Limit Stack(fun q v Park=>proj1(Saved q v Park))_ _).
- intros child rec parent prev tail Chain((A&C&_) &Obs&_)_ _ _.
refine(suspended_pop start pre t child rec parent prev tail bs pl tx msg fence first(proj1 Sep)_(proj1(proj2(proj2 Ready)))Clear A C Obs Cache r p Edge Loss).
destruct Chain as(Ev&Cur&Spill);exact(conj Ev(conj Cur(YhF(dec_clock pre)pre _ _ _ eq_refl Spill))).
- destruct Clean as(mid&fin&ep&en&z&Site&Frame&Done&Finish&_&Final&Epi&Test&At&Arm&Same&Visit&Exit).
assert(End:Yj t=Yj fin)by(rewrite Final;reflexivity).
pose proof(path_mapped _ _ _ _ Mp Site)as Mid.
pose proof(YI _ _ _ _ Epi Mid)as Me.
pose proof(Ygqw bs pl rows n bo arr tx log buf msg fence first address lo mid ep Mid(YyZ bs pl rows n bo arr tx log buf address msg fence first lo pre mid Frame LiveZ)LogStart JournalEnd Low Addr Epi)as Restore.
pose proof(Yho(dec_clock pre)mid en tx msg(YgV(dec_clock pre)mid tx msg Frame) (Yho mid ep en tx msg Restore(YgV ep en tx msg Same)))as Keep.
assert(Men:mapped en)by exact(path_mapped _ _ _ _ Me Visit).
assert(Suffix:YfW z t tx msg/\ (Yww z msg bs ->Yww t msg bs)).
{ destruct Exit as[(v&R&Eq)|(ex&R&h&u&H&Catch&Ut)].
- apply(YgPO z t tx msg bs(YI _ _ _ _ R Men)Stack Heap).
left;exact(eq_trans End Eq).
- apply(YgPO z t tx msg bs(YI _ _ _ _ R Men)Stack Heap).
right;exists h,u;exact(conj H(conj Catch(eq_trans End Ut))). }
exists mid,fin,ep,en,z;exact(conj Site(conj Frame(conj Done(conj Finish(conj End(conj(f_equal(@clock 64 _)Final) (conj Epi(conj Test(conj At(conj Arm(conj Same(conj Visit(conj Keep(conj(proj1 Suffix)(conj(proj2 Suffix)Exit))))))))))))))).
Qed.
End Qc7K.
Module Qc7L.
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
Import Qbgf QbXH Qc06 Qbgh QnK QzT QDp QbWU Qas QT Qcu Qao QaE QJ Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Variable start:state 64 F.
Variable kb:word 64.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb.
Lemma YhWw(x y:state 64 F)child:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH child ->YOV x y child ->Layout x ->Layout y.
Proof.
intros Before After Fr R.
pose proof R as(G0&D&B&_).
exact(YgLF start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After x y D B ltac:(intros;now rewrite G0) (YgkN x y child Fr R)).
Qed.
End Handler.
End Qc7L.
Module Qc7M.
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
Import QYz QcD Qbc7 QbWX QbxT QbxO QbxS Qbxe QbxR Q9e Qbis QbWU Qas QZ Qa2 Qaa Qao QaG QqO QaE Qbn QQ Qcn Qab QN QLm Qbc6 Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhWx(s t:S)ev rec r bs pl rows n bo arr tx log buf address msg fence first lo:let builder:=BuilderKeyBuffer buf in let Good:=fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yl3 s ev rec ->Yex s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(YJR,s)=(r,t) -> (r=None \/exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->return_view t ev rec -> (exists ws item,Yaz s ws item) ->Good s ->Good t.
Proof.
intros builder Good Before After M Fr Low Gap Bank Ix Run Flow(v&l&Pz&Slot&Place&Post)Old Ok.
pose proof(proj1 Ix)as(Act&Cur& (empty&Emp) &Stack).
destruct(YgY9 s t r ev empty(proj1 M)Act Emp Run Flow M)as(x&z&Mx&G&Dx&Bx&Clear&Push&End).
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Dim:2965299200<dimword 64)by(vm_compute;reflexivity).
assert(Slots:forall i,List.In i[8;16;232] ->Yl x ev i=Yl s ev i).
{ intros i I;apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in I,J;rewrite !Yo in Eq by lia;lia. }
pose proof(YAq s x ev rec Slots Bank)as Bk.
assert(Sx:Ya7 x ev rec).
{ split;[unfold YF;now rewrite G|split;[now rewrite G|split;[exists empty;now rewrite G|]]].
destruct Stack as(base&sp&cap&fp&top&L);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;tauto);now rewrite G. }
assert(Flow':YaZ r)by(destruct Flow as[->|(exn& ->)];[exact Logic.I|reflexivity]).
destruct(Yub push_address x z ev rec 1 r ltac:(vm_compute;reflexivity)Mx Fr Sx Push Flow')as((Ez&Cz&_) &Keys&Keep).
destruct(evaluate_invariants _ _ _ _ Push)as(D&_&B&_).
assert(W:forall a,w2n a+8<=scratchStart ->memory z a=memory s a).
{ intros a A;rewrite(Keep a A);apply Clear;intros i I Eq;subst a;cbn in I;rewrite Yo in A by lia;lia. }
assert(PlaceT:YDQ t ev rec l).
{ intros base cap;assert(K:forall i,i=8 \/i=232 ->Yl v ev i=Yl t ev i).
{ intros i I;unfold Yl;apply Post;unfold YhH0;right.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite<-!K by auto;apply Place. }
assert(High:forall a,YhHB ev rec l a ->memory t a=memory s a).
{ intros a Small;rewrite(f_equal(@memory _ _)End:memory t=memory z).
transitivity(memory x a).
- refine(YhHV x z[Var Local(strlit "av")]ev rec l r Mx Fr Sx Gap Bk _ Push Flow a Small).
unfold YDQ in*;unfold Yl in*;rewrite<-(f_equal(@memory _ _)End:memory t=memory z);exact PlaceT.
- apply Clear;intros j J Eq;apply(f_equal w2n)in Eq;cbn in J;unfold YhHB in Small;rewrite Yo in Eq by lia;lia. }
assert(K:forall k,List.In k storage_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k I;rewrite(f_equal(@globals _ _)End:globals t=globals z),<-G.
refine(YbN k _(YbK k 8)push_address _ x z _(proj1 Mx)Push).
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity. }
pose proof Old as(ws&item&hp&H&A&Cap&_).
assert(Et:YF t ev)by(change(YF(Yj t)ev);rewrite End;exact Ez).
refine(YhHA bs pl rows n bo arr tx log buf address msg fence first lo s t ev hp hp Before After Act Et _ _ Old(YhHC s t v ev rec l Fr Pz Slot(fun a Q=>Post a(or_introl Q))High)Ok).
- constructor;[exact H|unfold Yn;rewrite K by(cbn;tauto);exact H|exact A|exact(conj(N.le_refl _)Cap)|apply K;cbn;tauto|apply K;cbn;tauto|exact(eq_trans(f_equal(@memaddrs _ _)End)(eq_trans D Dx))|exact(eq_trans(f_equal(@be _ _)End)(eq_trans B Bx))|].
intros a Fit;rewrite(f_equal(@memory _ _)End:memory t=memory z);apply W;change(w2n hp<=scratchStart)in Cap;lia.
- intros k I;apply K;destruct I as[<-|I];[now left|right;apply in_or_app;now right].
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
Import Qc7M Qbxo QbWW QbWX QbxY QbxP Qbxg Qbxl QbxR Q9e Qbis QDp QbOU Q97 Qas QBm QU QC5 QXw Qmo Qao QaG QaE QQ QN Q8T Qbc6 Qae.
Open Scope N_scope.
Local Opaque Yi evaluate guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhWy(start head u v:S)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:let builder:=BuilderKeyBuffer buf in let lo:=w2n packet+96 in let Good:=fun s:S=>YfY s bs pl rows n bo arr tx log buf address msg fence first lo in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YhHm head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->evaluate(YAx,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent previous ->~Good v -> ~(storage_layout start u bs pl rows n bo arr tx log buf address msg fence first lo kb/\ active_log_packet u bs pl rows n bo arr tx log buf address msg fence first lo).
Proof.
intros builder lo Good Before After Mu Fr Low Gap Above Ch Pl Bo(Gu&Iu&Bank&Cu&Pu&Logs&Fu&ReservedLog&Clear&Capacity)Arm Ok ViewEnd Lost(Lu&Active).
assert(Gu0:Good u).
{ refine(conj Active(conj _ Capacity)).
intros ev E;pose proof(proj1(proj1 Iu))as A;unfold YF in E,A.
rewrite A in E;injection E as<-;exact Clear. }
pose proof(Y9B u child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu)as Sites.
rewrite create_success_structure in Arm.
destruct(Yqv Ydm YJR _ _ _ ltac:(apply Yno;unfold Ynb;cbn[List.In];tauto) (proj1 Mu)Arm Ok)as(c&Succ&Tail).
destruct(Yfz0 head u c child parent previous bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Mu Fr Above Ch Iu Pl Bo Gu Sites Succ)as(_&Ic&Fields).
assert(Bc:Yl3 c parent previous).
{ apply(YAq u c parent previous);[|exact Bank].
intros i Hit;apply Fields;unfold YBp;cbn in Hit|- *;tauto. }
pose proof(YI _ _ _ _ Succ Mu)as Mc.
destruct(YhHY start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After u c child parent previous Mu Fr Above Ch Iu Cu Pu Logs Fu Active Lu Succ)as[Lc|Conflict];[|contradiction].
assert(Bad:~Good c).
{ intro GC;apply Lost.
destruct Lc as(ws&item&L&_&_&_&_& (Cache&_) &_).
exact(YhWx c v parent previous o bs pl rows n bo arr tx log buf address msg fence first lo Before After Mc Fr Low Gap Bc Ic Tail Ok ViewEnd(ex_intro _ ws(ex_intro _ item Cache))GC). }
destruct(YhHf start u c child parent previous bs pl rows n bo arr tx log buf address msg fence first lo kb Before After Mu Fr Above Ch Iu Cu Pu Logs Fu Lu Succ(proj1(proj1 Ic))Gu0 Bad)as(hp&Hhp&Missing).
apply Missing.
refine(YhH3 u c hp child parent previous bs pl rows n bo arr tx log builder msg fence first[(parent,previous)]Cu(or_introl eq_refl)Pu Mu Fr Above Ch Iu Logs Fu Succ Capacity Hhp _).
destruct(proj1(proj1(proj2 Iu)))as(h&_&_&_&Ptr&Al&Max&_).
unfold Yn in Hhp,Ptr;rewrite Hhp in Ptr;injection Ptr as<-.
exact(YhHI u c parent previous hp child Mu Fr Above(proj1(proj1 Iu))Ch Hhp Max Al Pu Succ).
Qed.
Import QbbW QbQw QP8 QbWU Qab.
Lemma YhWz(start head mid u v:S)child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb:let lo:=w2n packet+96 in w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped u ->YH parent ->scratchStart<=w2n previous ->w2n previous+104<=w2n parent ->w2n child+280<=w2n parent ->Ya u(strlit "child")child ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->Yj u=Yj(YfO mid parent previous) ->YhHm head u bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first parent previous ->evaluate(YAx,u)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) ->return_view v parent previous ->~YfY v bs pl rows n bo arr tx log buf address msg fence first lo -> ~(storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first lo kb/\ packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo).
Proof.
intros lo Before After Mu Fr Low Gap Above Ch Pl Bo Frame Ready Arm Ok View Lost(Layout&Live).
apply(YhWy start head u v child parent previous o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb Before After Mu Fr Low Gap Above Ch Pl Bo Ready Arm Ok View Lost).
split;[exact(YgLG start bs pl rows n bo arr tx log buf address msg fence first lo kb Before After mid u parent previous Frame Layout)|].
destruct Ready as(_&Ix&_&_&_&_&_&Res&_).
assert(Unique:forall e,YF u e ->e=parent).
{ intros e E;pose proof(proj1(proj1 Ix))as A;unfold YF in E,A;rewrite A in E;now injection E. }
split;intros ev E;rewrite(Unique ev E);[exact Res|].
exact(switch_packet_live mid u parent previous bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Frame Before After Live).
Qed.
End Qc7N.
Module Qc7O.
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
Import QaC QcD Qbgf Qc07 Qb4k Qfg Qb3 Qas QbQw QmN Qao QaE Qng QQ Qab QjN Qnl QaQ QN Qat Qae.
Open Scope N_scope.
Import alignment.
Local Opaque evaluate Yi.
  Section Rollback.
Context {F:Type}(p:state 64 F)(parent bs pl rows n bo arr tx log address:word 64)(builder:builder_region)(msg fence first:word 64)(lo:N).
Let Alloc:=YcH p parent.
Definition YhX0(x:state 64 F):Prop:=packet_live p x parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo/\ (forall b len,Alloc b len ->exists owns,Y7 x bs tx msg fence first owns/\owns b len) /\ (forall b len,Alloc b len ->forall a,YC b len a ->memory x a=memory p a) /\ exists ws item,Yaz p ws item/\Yaz x ws item.
Lemma YhX1(x y:state 64 F)child:w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YH child ->YOV x y child ->YhX0 x ->YhX0 y.
Proof.
intros Before After Fr R(Live&Own&Keep&ws&item&Seed&hp&H&A&Cap&Low&Ready).
pose proof R as(G&D&B&_).
pose proof(YgkN _ _ _ Fr R)as W.
split;[exact(YhLS p x y parent child bs pl rows n bo arr tx log address builder msg fence first lo Before After Fr R Live)|].
split.
- intros b len Seg;destruct(Own b len Seg)as(o&Rt&O).
exists o;split;[|exact O].
exact(Yje x y bs tx msg fence first o Rt D B ltac:(intros;now rewrite G)W).
- split.
+intros b len Seg a C;rewrite<- (Keep b len Seg a C).
destruct(Own b len Seg)as(o& (h&os&fs&warm&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Bounds) &O).
destruct(Bounds b len O)as(_&_&Fit).
change(w2n h<=scratchStart)in Lim;apply W;unfold YC in C;lia.
+exists ws,item;split;[exact Seed|exists hp;split;[unfold Yn;now rewrite G|]].
refine(conj A(conj Cap(conj Low _))).
refine(YiZ x y hp hp ws item Ready(N.le_refl _)ltac:(now rewrite G)D B _).
intros b len a Seg C;apply W.
pose proof(YlJ x hp ws item Low Ready b len Seg)as(_&_&Fit).
change(w2n hp<=scratchStart)in Cap;unfold YC in C;lia.
Qed.
Lemma YhX2(x y e w:state 64 F):mapped x ->88<=w2n tx ->w2n tx+72<=w2n address ->88<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yj e=Yj x ->witer Qng.journal_guard Qng.journal_body e w ->Yj y=Yj w ->YJW x y log ->Ycb x y bs tx msg fence first -> (exists ws item,Yaz x ws item/\Yaz y ws item) ->YhX0 x ->YhX0 y.
Proof.
intros M Tx Ord Low Before After E W T Pass Pres(z&q&Old&New) (Live&Own&Keep&ws&item&Seed&At).
assert(Reg:YS bs pl rows n bo arr tx log builder fence first log YP)by(left;left;right;right;right;left;right;split;reflexivity).
destruct(YhLR p x y e w parent bs pl rows n bo arr tx log address builder msg fence first lo M Tx Ord Low Reg Before After E W T Pass Own Live)as(Post&Same).
split;[exact Post|split].
- intros b len Seg;destruct(Own b len Seg)as(o&Rt&O).
exists o;exact(conj(Pres o Rt)O).
- split;[intros b len Seg a C;exact(eq_trans(Same b len Seg a C)(Keep b len Seg a C))|].
destruct(live_cache_unique x ws item z q At Old)as(-> & ->).
exists ws,item;exact(conj Seed New).
Qed.
End Rollback.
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
Import Q34 Qc0g Qbgc Q63 Qc7O QXd QDp Qas QbQw QaG QaE Qab QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Parent.
Context {F:Type}(start before s:state 64 F)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb child rec parent prev message:word 64)(rest:list(word 64*word 64)).
Let builder:=BuilderKeyBuffer buf.
Let Packet:=fun y:state 64 F=>packet_live y y parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first lo.
Let Saved:=YhX0 s parent bs pl rows n bo arr tx log address builder msg fence first lo.
Hypothesis Parked:YDE bs pl rows n bo arr tx log buf msg fence first s.
Hypothesis Target:YsA before s child rec parent prev(n2w 2)message rest.
Lemma YhX3(en:state 64 F):w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Packet s ->Yj en=Yj s ->Saved en.
Proof.
intros Before After(ws&item&L&_&_&_&_& (Cache&_) &_)Live Frame.
pose proof Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&StackSaved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
pose proof Target as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
refine(YhX1 s parent bs pl rows n bo arr tx log address builder msg fence first lo s en child Before After Fc _ _).
- refine(conj(f_equal(@globals _ _)Frame)(conj(f_equal(@memaddrs _ _)Frame)(conj(f_equal(@be _ _)Frame)_))).
intros a _;now rewrite(f_equal(@memory _ _)Frame:memory en=memory s).
- split;[exact Live|split].
+intros b len[Rel|(l&cap&Slot&Data&Cap&Small&Heap& ->)].
*destruct Chain as(owns&Rt&Seg);exists owns;exact(conj Rt(proj1(Seg parent prev(or_introl eq_refl)b len Rel))).
*exact(proj2(Rlog l b cap Slot Data Cap Small Heap)).
+split;[intros;reflexivity|exists ws,item;auto].
Qed.
Lemma YhX4(mid:state 64 F): (forall a,w2n rec<=w2n a ->YgkH child a ->memory mid a=memory s a) ->Saved mid ->Packet mid.
Proof.
intros High((prior&Rm&Fl&Apart) &_).
pose proof Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&StackSaved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
pose proof Target as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Stack0);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
exists prior;split;[exact Rm|split;[exact Fl|]].
intros hp r0 H Ready Reg b len c k Alloc Seg.
refine(Apart hp r0 H Ready Reg b len c k _ Seg).
refine(YhMP s mid parent prev Fr Pk _ b len Alloc).
intros a Hi;apply High;[lia|apply YMZ;[exact Fc|right;lia]].
Qed.
End Parent.
End Qc7P.
Module Qc7Q.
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
Import Qbgf Qc7L QbXI QbXH Qc06 Qbgg Qbgh Q34 QnK QzT Qc7O QDp Qas QZ QT QU QPW Q7N QDP QW4 QjD Qcu Qao QaG Qsy QaE QQ QJ Qab QaS QN.
Open Scope N_scope.
Local Opaque Yi evaluate.
Section Handler.
Context {F:Type}(head:state 64 F)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address:word 64).
Let builder:=BuilderKeyBuffer buf.
Let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop.
Let Live:=@YhL F bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96).
Variable start:state 64 F.
Variable kb:word 64.
Let Layout:=fun s=>storage_layout start s bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb.
Variable p:state 64 F.
Variable parent:word 64.
Let Saved:=YhX0 p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96).
Let Grow:=fun(x y:state 64 F)=>forall low,YaK low(globals x) ->YaK low(globals y).
Theorem YhX5(s en z h last t:state 64 F)child err empty:mapped s ->G s ->Live s ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF s child ->FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->Yj en=Yj s ->evaluate(Yh guestFn_create_finish,en)=(Some(Exception(strlit "EvmErr")(ValWord err)),z) ->Yj h=Yj z ->Ya h(strlit "err")err ->evaluate(Yf1b,h)=(None,last) ->Yj t=Yj last ->Layout s ->Saved s ->Layout t/\Saved t/\Grow s t.
Proof.
intros M Gs Ls Fit Before After Low Ord Fr Act Empty Pre Run Caught Err Handler End LayoutS SavedS.
destruct(YgkO s en z h child err M Act Pre Run Caught)as(NZ&Fee).
pose proof(YgkQ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s h child M Fr Fee Gs)as Gh.
pose proof(YgkR head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address s h child Fr Fee Gs Ls Before After)as Lh.
assert(Mh:mapped h).
{ change(mapped(Yj h));rewrite Caught;apply(YI _ _ _ _ Run).
change(mapped(Yj en));rewrite Pre;exact M. }
rewrite deposit_exception_shape in Handler.
destruct(YM7 _ _ _ _ Handler)as(u&Restore&Tail).
destruct(YgkP h u Mh Restore)as(e&w&E&W&T).
destruct(YgN2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address h u e w Mh Gh Lh Fit Before After Low Ord E W T)as((Gu&Pres) &High&Replay&Records&Pass).
pose proof(YI _ _ _ _ Restore Mh)as Mu.
pose proof(proj1 Fee)as Keys;pose proof(proj1(proj2 High))as K.
assert(Au:YF u child)by(unfold YF;rewrite K by(cbn;tauto);now rewrite Keys).
assert(Eu:FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord empty))by(rewrite K by(cbn;tauto);now rewrite Keys).
assert(Erru:Ya u(strlit "err")err)by(unfold Ya;rewrite(Ymy _ Y1w eq_refl _ _ _ Restore Logic.I);exact Err).
destruct(YgkM u last child err empty Mu Fr Au Erru Eu Tail)as(G0&Flag&Keep).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&B&_).
assert(Change:YOV u t child).
{ refine(conj(eq_trans(f_equal(@globals _ _)End)G0)(conj(eq_trans(f_equal(@memaddrs _ _)End)D) (conj(eq_trans(f_equal(@be _ _)End)B)_))).
intros a A;rewrite(f_equal(@memory _ _)End:memory t=memory last);exact(Keep a A). }
pose proof(YhWw bs pl rows n bo arr tx log buf msg fence first packet address start kb s h child Before After Fr Fee LayoutS)as LayoutH.
destruct(YhLO head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start h u kb Y1w Mh Gh Lh Fit Before After Low Ord(or_introl eq_refl)Restore LayoutH)as(LayoutU&ws&item&Old&New&_).
split;[exact(YhWw bs pl rows n bo arr tx log buf msg fence first packet address start kb u t child Before After Fr Change LayoutU)|].
split.
- refine(YhX1 p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)u t child Before After Fr Change _).
refine(YhX2 p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)h u e w Mh ltac:(lia)Ord Low Before After E W T Pass Pres(ex_intro _ ws(ex_intro _ item(conj Old New)))_).
exact(YhX1 p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)s h child Before After Fr Fee SavedS).
- unfold Grow;rewrite(proj1 Change),<-Keys;exact(proj2(proj2(proj2 High))).
Qed.
Theorem YhX6(s en mid:state 64 F)child message empty:code s=Yi ->mapped en ->G en ->Live en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YH child ->YF en child ->FLOOKUP(globals en)(strlit "evm_empty")=Some(ValWord empty) ->reached finish_body s YcE en ->Ya en(strlit "kind")(n2w 2) ->Ya en(strlit "child")child ->Ya en(strlit "msg")message ->evaluate(YcE,en)=(None,mid) ->Layout en ->Saved en ->returned_deposit s en mid child message \/ (Layout mid/\Saved mid/\Grow en mid).
Proof.
intros Code Me Ge Le Fit Before After Low Ord Fr A E Path K Ch Ms Pre La Initial.
destruct(classic(Yl en child 160=panSem.Word(n2w 0)))as[Zero|Fail].
2:{ right.
destruct(YhLO head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start en mid kb YcE Me Ge Le Fit Before After Low Ord(or_intror(conj eq_refl(ex_intro _ child(conj K(conj Ch Fail)))))Pre La)as(Post&ws&item&Old&New&_).
destruct(YgN4 en mid child Me K Ch Fail Pre)as(e&w&E0&W&T).
destruct(YgN2 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en mid e w Me Ge Le Fit Before After Low Ord E0 W T)as((_&Pres) &High&_&_&Pass).
split;[exact Post|split;[|exact(proj2(proj2(proj2 High)))]].
exact(YhX2 p parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)en mid e w Me ltac:(lia)Ord Low Before After E0 W T Pass Pres(ex_intro _ ws(ex_intro _ item(conj Old New)))Initial). }
destruct(YgkX _ _ _ _ _ _ Path Code K Ch Ms Zero Pre)as(d&done&Site&C&M&Same& [(rv&Run&End)|(err&h&last&Run&_&Err&H&Handler&End)]).
- left;split;[exact Zero|exists d,done,rv;exact(conj Site(conj C(conj M(conj Same(conj Run End))))) ].
- right;exact(YhX5 en d done h last mid child err empty Me Ge Le Fit Before After Low Ord Fr A E Same Run H Err Handler End La Initial).
Qed.
End Handler.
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
Import QcD Qbm5 Qbj2 Qbxo Q34 Qfg QbWX QzT Qbgc QbQu Q5m Q63 Qui Qbxf QbmJ Qbxj Qbxg QbxR Qc7O Qbgb Q9e Qbis QXd QDp QbWU Qbm7 QbbW Qb2 Qas QZ QU QbQw Qaa QaG QbE QqO QaE Qos QQ QLb QP8 QuO Qcn Qab QaS QsB QaQ QN Qds QdS QbbQ QbOS.
Open Scope N_scope.
Local Opaque Yi evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhX7(start before s mid x v:S)o kb head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let builder:=BuilderKeyBuffer buf in YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->YkR before s ->Yx0 before msg -> (exists ws item,Yaz before ws item/\Yaz s ws item) ->mapped s ->mapped mid ->G mid ->YrV s mid bs tx msg ->YgkT s mid child ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest -> (forall a,w2n rec<=w2n a ->YgkH child a ->memory mid a=memory s a) ->YhX0 s parent bs pl rows n bo arr tx log address builder msg fence first(w2n packet+96)mid -> (forall low,YaK low(globals s) ->YaK low(globals mid)) ->Yj x=Yj(YfO mid parent prev) ->YJv s x parent prev bs tx msg fence first ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->packet_live mid mid parent bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96) ->mapped x ->Ya x(strlit "child")child ->evaluate(Ykj,x)=(o,v) ->(o=None \/exists exn,o=Some(Exception(strlit "EvmErr")exn)) -> (w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->storage_layout start v bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb/\G v) /\ (return_view v parent prev ->YfY v bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
Proof.
intros G builder Bx Prot Suspend(ws&item&Old&New)M Mid Gm Replay Safe Parked Return High(_&_&LowCells&w&q&Now&Post)Grow X Ix0 Before After Layout Live Mx Name Arm Flow.
destruct(live_cache_unique s ws item w q New Now)as(-> & ->).
pose proof Return as Target.
pose proof(Ygvf start before s s child rec parent prev rest bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Bx(proj1 Return)Prot eq_refl(proj1(proj2(proj2(proj2(proj2(proj2(proj2(proj2 Return)))))))))as Bank.
assert(Domain:memaddrs mid=memaddrs s)by now rewrite(proj2 M),(proj2 Mid).
destruct Parked as(Joint&ev&r&p&pr&tag&m&Stack&Link&Above&Saved&Fr&Low&Gap&Parent&Buf&SO&Chain&Pk&Logs&FloorL&Rlog).
destruct Return as(_&_&_&Fc&Rlo&Rhi&Ahead&Fp&Top&A&R&EnLink).
pose proof Stack as(Ev0&Cur0& (ew&Empty) &Pl);unfold YF in Ev0,A;rewrite A in Ev0;injection Ev0 as<-.
rewrite R in Cur0;injection Cur0 as<-.
destruct Link as(P0&P8&_).
pose proof EnLink as(L0&L8&_).
rewrite L0 in P0;injection P0 as<-;rewrite L8 in P8;injection P8 as<-.
assert(Hi:forall a,scratchStart<=w2n a ->w2n child+280<=w2n a ->memory mid a=memory s a)by(intros a H L;exact(High a ltac:(lia)(YMZ child a Fc(or_intror L)))).
pose proof Safe as(Keep&Keys).
assert(St:Ya7 mid child rec).
{ split;[unfold YF;rewrite Keys by(cbn;tauto);exact A|split;[rewrite Keys by(cbn;tauto);exact R|split]].
- exists ew;rewrite Keys by(cbn;tauto);exact Empty.
- exact(Ygkc s mid child child Safe Fc(or_introl eq_refl)Pl). }
destruct(Replay(YRR s bs pl rows n bo arr tx log builder msg fence first Joint))as(Reads&Cells).
assert(Jm:Yfk bs pl rows n bo arr tx log builder msg fence first mid).
{ pose proof(Yqg mid bs pl rows n bo arr tx log builder msg fence first packet stop(proj1(proj1 Gm)))as Tables.
refine(Yg5r mid child rec bs pl rows n bo arr tx log builder msg fence first Tables(proj1(proj1(proj2 Gm)))Reads Fc Rlo Rhi St _ _).
- destruct Joint as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-.
exact(recovery_buffer s mid child child Safe Fc(or_introl eq_refl)B).
- destruct Joint as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-.
exact(Ygkd s mid child child Safe Fc(or_introl eq_refl)msg Cells Links). }
pose proof(Ygkd s mid child parent Safe Fr(or_intror Above)msg Cells Parent)as Pm.
assert(Slot:forall i,i<=232 ->Yl mid parent i=Yl s parent i).
{ intros i L;unfold Yl;apply Hi;destruct Fr as(H&EndP&_);rewrite Yo by(assert(DimBound:scratchEnd<dimword 64)by(vm_compute;reflexivity);lia);lia. }
assert(Placed:YWm mid parent).
{ apply(Ydev s mid parent);[intros i I;apply Slot;cbn in I;lia|exact Saved]. }
pose proof(YR2 mid child rec parent prev bs pl rows n bo arr tx log builder msg fence first St ltac:(lia)Placed(proj1 Jm))as Idx.
assert(MemX:memory x=memory mid)by exact(f_equal(@memory _ _)X).
assert(Ix:Yex x parent prev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YkI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ X Idx). }
assert(Rx:Yl3 x parent prev).
{ apply(YAq s x parent prev);[|exact Bank].
intros i I;unfold Yl;rewrite MemX;apply Slot;cbn in I;lia. }
assert(Dom:memaddrs x=memaddrs mid)by exact(f_equal(@memaddrs _ _)X).
assert(Byte:be x=be mid)by exact(f_equal(@be _ _)X).
assert(Names:forall name,List.In name(Yag true::Yjb) ->FLOOKUP(globals x)name=FLOOKUP(globals mid)name).
{ intros name InK;rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev)).
unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
unfold Yjb,YmU in InK;cbn in InK;repeat destruct InK as[<-|InK];try contradiction;reflexivity. }
assert(GrowX:forall low,YaK low(globals s) ->YaK low(globals x)).
{ intros low Bound;destruct(Grow low Bound)as(h&H&B);exists h;rewrite Names by(right;now left);auto. }
destruct(Ygpi s x bs tx msg fence first parent prev Fr(eq_trans Dom Domain)GrowX(proj1(proj2(proj2(proj2 Ix0))))Chain Pk Rlog ltac:(intros a H;rewrite MemX;apply Hi;lia)ltac:(intros b len Rel a C W;rewrite MemX;exact(LowCells b len(or_introl Rel)a C)))as(Cx&Px&Lx).
destruct(YhHl before s mid x child rec parent prev message rest msg Target Suspend Prot High X(ex_intro _ ws(ex_intro _ item(conj Old Post))) (proj1 Ix0)Px)as(Clear&Capacity).
assert(BufferX:Yae x parent).
{ apply(Yjs mid x parent);[rewrite(f_equal(@globals _ _)X:globals x=globals(YfO mid parent prev));unfold YfO;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE;reflexivity|intros;unfold Yl;rewrite MemX;reflexivity|].
exact(recovery_buffer s mid child parent Safe Fr(or_intror Above)Buf). }
assert(Zero:Yl x parent 216=panSem.Word(n2w 0)).
{ unfold Yl;rewrite MemX;exact(eq_trans(Slot 216 ltac:(lia))(proj1 SO)). }
assert(View:(memory x,memaddrs x,be x)=(memory mid,memaddrs mid,be mid)).
{ rewrite MemX,(f_equal(@memaddrs _ _)X:memaddrs x=memaddrs mid),(f_equal(@be _ _)X:be x=be mid);reflexivity. }
destruct(Ygvg mid x v child parent prev o bs pl rows n bo arr tx log buf msg fence first Jm(proj1 St)Fr Low Gap Pm Mx Name Ix BufferX Rx Zero View Arm Flow)as(a&c&Roll&Account&Tail&Mc&Bc&Ic&FC).
pose proof(YgLG start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After mid x parent prev X Layout)as Lu.
assert(Gu0:YfY x bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)).
{ assert(Unique:forall e,YF x e ->e=parent).
{ intros e E;pose proof(proj1(proj1 Ix))as Active;unfold YF in E,Active;rewrite Active in E;now injection E. }
split;[|split;[intros ev E;rewrite(Unique ev E);exact Clear|exact Capacity]].
split;intros ev E;rewrite(Unique ev E);[exact Lx|].
exact(switch_packet_live mid x parent prev bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n packet+96)X Before After Live). }
destruct(YhHX start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After mid x a c child parent Jm(proj1 St)Mx Name Fr(proj1(proj1 Ic))View Lu Roll Account)as(La&Lc).
split.
- intros PlF BoF;split.
2:{ assert(Gx:G x).
{ eapply Yv2;[exact Mid|exact Dom|exact Byte|intros;apply Names;now right|apply Names;now left|intros;now rewrite MemX|exact Gm]. }
exact(Yfys head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop Jm(proj1 St)Fr Low Gap Pm Mx Name Ix BufferX(or_introl Zero)View PlF BoF(or_introl Zero)Gx Arm Flow). }
exact(YgW4 start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After c v YBc parent prev o(or_introl eq_refl)Mc Fr Ic FC Lc Tail Flow).
- intro ViewEnd.
pose proof(YhHc start bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After mid x a c child parent prev Jm(proj1 St)Mx Name Fr Low Gap Pm Ix BufferX Zero Px View Lu La Roll Account Gu0)as Ok.
destruct Lc as(ws1&item1&L&_&_&_&_& (Cache&_) &_).
exact(YhHW c v YBc parent prev o bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)Before After(or_introl eq_refl)Mc Fr Low Gap Bc Ic FC Tail Flow ViewEnd(ex_intro _ ws1(ex_intro _ item1 Cache))Ok).
Qed.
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
Import HostMemory.
Import asm.
Import extra.
Import QnK QzT Qbgc QdA Qui Qbgb QXd QZ QT QU Qcu QsL QaG QaE QQ QP8 QJ Qab QN QjD Qc72 Qc6y Qac QcD Qhc QbOH Qjo Qas Qc7L QDp QbWT Qbgi Qbxo Qbm5 Qbm7 QaS Qc7N QbQw Qc0g Qvx Qc7P Qc7Q Qc7R Q63 Qbgh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma YhX8 start before rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result:w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->YBM bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)start before ->YkR before en ->Yx0 before msg -> (exists ws item,Yaz before ws item/\Yaz en ws item) ->YDE bs pl rows n bo arr tx log buf msg fence first en ->YsA before en child rec parent prev(n2w 2)message rest ->Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en ->YhL bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->storage_layout start en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->packet_live en en parent bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96) ->mapped en ->(forall u last,reached finish_body en Yeo u ->Ya u(strlit "child")child ->Ya u(strlit "kind")(n2w 2) ->evaluate(Yeo,u)=(Some result,last) ->Yj last=Yj z ->YJv en u parent prev bs tx msg fence first ->YhWT bs pl rows n bo arr tx log buf msg fence first packet address en u child parent prev) -> (forall sn mid,Yj sn=Yj en ->evaluate(YcE,sn)=(None,mid) ->returned_deposit en sn mid child message ->Yl mid child 160=panSem.Word(n2w 0) /\ (forall low,YaK low(globals en) ->YaK low(globals mid)) /\ ((exists L,YbL en bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L/\ ~YbL mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->False) /\ (exists ws item,Yaz en ws item/\Ych mid ws bs/\Ylc pl bs msg item/\ YbS mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first)) ->YhWO head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result ->False.
Proof.
intros Pl Bo Bx Prot Safe Caches Parked Target Ge Le Fit Before After Low Ord Layout ParentLive M Arm Cache(sn&mid&u&last&Site&Frame&K&Ch&Ms&Pre&Gm&Mm&Records&Replay&High&Keys&Choice&At&Child&Kind&Msg&Shift&Dispatch&End&Mark&Mem&Saved).
destruct(Arm u last At Child Kind Dispatch End Saved)as(p&x&v&o&Eq&Name&Which&Seen&Run&Flow&Lost&View).
assert(Cell:Yl u child 160=Yl mid child 160).
{ unfold Yl;rewrite(f_equal memory Shift:memory u=memory mid);reflexivity. }
rewrite Cell in Which.
{ destruct Choice as[F|(Z&Ret&Rest)],Which as[(F' &P)|(Z' &P)];try contradiction.
- subst p.
pose proof Parked as(_&ev&r&par&pr&tag&m& (_&_& (empty&Empty) &_) &_).
pose proof Target as(_&_&_&Fr&_&_&_&_&_&Act&_).
assert(Me:mapped sn)by(change(mapped(Yj sn));rewrite Frame;exact M).
assert(Ae:YF sn child)by(change(YF(Yj sn)child);rewrite Frame;exact Act).
assert(Ee:FLOOKUP(globals sn)(strlit "evm_empty")=Some(ValWord empty))by(rewrite(f_equal globals Frame:globals sn=globals en);exact Empty).
pose proof(YhX3 start before en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb child rec parent prev message rest Parked Target sn Before After Layout ParentLive Frame)as Seed.
destruct(YhX6 head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address start kb en parent en sn mid child message empty(proj1 M)Me(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge) (YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre(YjO start en sn bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb Before After Frame Layout)Seed)as[Returned|(Post&State&Grow)];[exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
destruct(YgkZ head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address en sn mid child message empty(proj1 M)Me(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop en sn Frame Ge) (YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)en sn Frame Le)Fit Before After Low Ord Fr Ae Ee Site K Ch Ms Pre)as[Returned|(_&Protect&_)];[exact(F(proj1(Cache sn mid Frame Pre Returned)))|].
apply Lost.
refine(proj2(YhX7 start before en mid x v o kb head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest Bx Prot Safe Caches M Mm Gm Replay(Ygka en sn mid child Frame Protect)Parked Target High State _(eq_trans Eq Shift)(Ygjz en u x parent prev bs tx msg fence first Eq Saved)Before After Post _(path_mapped _ _ _ _ M Seen)Name Run Flow)View).
+intros low Al;apply Grow;rewrite(f_equal globals Frame:globals sn=globals en);exact Al.
+exact(YhX4 before en bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)child rec parent prev message rest Parked Target mid High State).
- exfalso;destruct(Cache sn mid Frame Pre Ret)as(_&Grow&Reduce&Prefix).
destruct Rest as(Live&Setter&Words).
pose proof Prefix as(ws&item&Old&_&_&New).
pose proof(YhHn start before en mid x head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest Bx Prot Safe Caches(ex_intro _ ws(ex_intro _ item(conj Old(proj1 New))))M Mm Gm Setter Parked Target High Words Grow(eq_trans Eq Shift)(Ygjz en u x parent prev bs tx msg fence first Eq Saved))as Ready.
pose proof Target as(_&_&_&_&Bottom&Room&Ahead&Fr&Gap&_).
subst p.
pose proof(YhWz start head mid x v child parent prev o bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb Before After(path_mapped _ _ _ _ M Seen)Fr ltac:(lia)Gap ltac:(lia)Name Pl Bo(eq_trans Eq Shift)Ready Run Flow View Lost)as Damage.
apply Reduce.
exact(YhMR start before en mid bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb child rec parent prev message rest Parked Target High Layout ParentLive Prefix Damage). }
Qed.
End Qc7S.
Module Qc7T.
Import QcY Qd1.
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
Import QtN QcD QEg Qjo Qbmc Qc0T Qbjp Qbgh Qhc QnK Qyu QzT Qbgc QbQu QdA Qui QXd Qbj5 QbgI QbOH QDp Qas QZ QT Qag QjD Qcu Qan QaG QaE QQ Qa9 Qac Qai QJ Qab QY QN QG Qoq Qd3 QaS Qc0V Qvx Qc0d.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YhX9 kb input ctxt s0 k lower sys head before s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let G:=Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop in let Live:=@YhL HostMemory bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)in let main:=Yh guestFn_process_unchecked_system_transaction in mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start main sys ->reached main sys finish_body s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n pl+64<=w2n bs ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->w2n YG<=w2n pl ->Ybd start pl ->FLOOKUP(globals head)YaG=FLOOKUP(globals(YcJ start))YaG ->Yal bs tx ->YcC bs tx msg fence first s child ->Yl s child 112=panSem.Word message ->Yvi s child rec ->YDE bs pl rows n bo arr tx log buf msg fence first s ->YsA before s child rec parent prev(n2w 2)message rest ->Yj en=Yj s ->evaluate(YcE,en)=(None,mid) ->G s ->Live s ->returned_deposit s en mid child message ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)kb ->Yl mid child 160=panSem.Word(n2w 0) /\ (forall low,YaK low(globals s) ->YaK low(globals mid)) /\ ((exists L,YbL s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L/\ ~YbL mid bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first(w2n packet+96)L) ->False) /\ exists ws item,Yaz s ws item/\Ych mid ws bs/\Ylc pl bs msg item/\ YbS mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first.
Proof.
intros D start G Live main Map Base Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order Loc Msg(_&_&sp&_&_&Sp&Low&_) (J&ev&r&p&pr&kind&m&Stack&_) (_&_&_&Fc&Rlo&Rhi&Above&Fp&Top&A&Cur&Link)Frame Pre Gs Ls Ret Layout.
pose proof(YyZ bs pl rows n bo arr tx log buf address msg fence first(w2n packet+96)s en Frame Ls)as Le.
pose proof(Ycv head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop s en Frame Gs)as Ge.
destruct Layout as(ws&item&L&Work&PW&Placed&Location&Prefix&_).
pose proof(proj1 Prefix)as(hp&_&_&_&LowWs&_& (_&Slot) &_&Earlier&_).
pose proof Placed as(l&h&_&tab&_&_&_&_&Id&TabEnd&_).
unfold Yl in Slot;rewrite Id in Slot;injection Slot as Eq;subst tab.
assert(BaseWs:88<=w2n ws)by(unfold sourceBase in LowWs;lia).
assert(Prior:w2n pl<=w2n ws)by lia.
assert(FitWs:w2n ws+40<=w2n bs)by lia.
pose proof(path_mapped _ _ _ _ Map(reached_trans _ _ _ _ _ _ Sys Path))as M.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Frame;exact M).
pose proof(f_equal(@memory _ _)Frame:memory en=memory s)as Mem.
pose proof(f_equal(@globals _ _)Frame:globals en=globals s)as Gl.
pose proof Stack as(Ev&Rc0&_);unfold YF in Ev,A;rewrite A in Ev;injection Ev as<-.
rewrite Cur in Rc0;injection Rc0 as<-.
pose proof(YRR s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first J)as Reads.
assert(Child:YCH s child rec bs tx msg).
{ split;[exact Stack|split;[|split;[|exact Reads]]].
- destruct J as(_&_& (e&rr&_&_& (E&_) &B)).
unfold YF in E;rewrite A in E;injection E as<-;exact B.
- destruct J as(_& (e&rr&a&b&_&_&_& (E&_) &_&_&Links) &_).
unfold YF in E;rewrite A in E;injection E as<-;exact Links. }
pose proof(Ygpl s en child rec bs tx msg Fc(YM9 s en(Ynr s en Frame)) (Yz1 s en bs tx msg Frame)Child)as Ce.
assert(Loce:YcC bs tx msg fence first en child)by exact(YfA bs tx msg fence first s en child Frame Loc).
destruct(Ygqs input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce ltac:(unfold Yl;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret)as(Kept&Dm&Grow&Gm&Lm&Cm&Zero&Pres&Records&Replay&High&Keys).
pose proof(YgwA ws input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message D Work BaseWs Prior FitWs Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble OriginHead Order Loce ltac:(unfold Yl;rewrite Mem;exact Msg)Fc Rlo Rhi Ret)as Band.
pose proof(YcT s en ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Frame Prefix)as Pe.
destruct(evaluate_invariants _ _ _ _ Pre)as(_&_&Byte&_).
destruct(YhM6 en mid ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Pe(YoP s en ws bs Frame Placed)Location Band Kept Pres Grow(Yap _ _(proj1 decoder_keeps_ws) (YcE,en)(proj1 Me)ltac:(vm_compute;reflexivity)_ _ Pre)Dm Byte)as(New&C).
split;[exact Zero|].
split;[intros low Bound;apply Grow;rewrite Gl;exact Bound|].
split.
{ intro Loss.
apply(YhML input ctxt s0 k lower sys head s bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec D Map Sys Path Unp P Time PL Before After Output Array Floor Sponge Nibble OriginHead Order).
exact(YhM9 input ctxt s0 k lower sys head s en mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec message sp D Map Base Sys Path Unp P Time Me Ge Le Ce PL Before After Output Array Floor Sponge Nibble Order Loce ltac:(unfold Yl;rewrite Mem;exact Msg)Fc Rlo Rhi ltac:(rewrite Gl;exact Sp)Low Ret Frame Loss). }
exists ws,item;exact(conj(proj1 Prefix)(conj New(conj Location C))).
Qed.
End Qc7T.
Module Qc7U.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QnC QcD Qbdm Qbdl QbdX QbwM Qpp Qbd8 Q19 QmI Q7I QbYu QbdA QbwN QbnD QbdY QbdZ QbwO Qbfu Qbg1 QFa QVX QbYl Q8s Qbbi QbwP QSu QDp QbWT Qbmh Qbm7 QbwQ QbdT Qbdi QcI Qas QZ QT QbW Qan QaF FrameIterationWork Qbj QbN QaG Qfo Qah Qzy QaE Qos Qbn Qml QQ Qbz Qac QhM Qai Qqp QJ Qab Qaj Qly Q4y QY QN QG Qay Qk5 QdJ Qar.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Definition YhXA(s:S):Prop:=forall d op h pre r,reached YR s Yz d ->Yj d=Yj s -> (op=244 \/op=250) ->reached Yz d(Yh(Yax op))h ->Yj h=Yj s ->evaluate(Ydw(Yh(Yax op)),h)=(r,pre) ->YaZ r ->Ygi6 bs tx msg fence first pre/\ (forall t,Yx pre=Yx t ->memaddrs t=memaddrs pre ->be t=be pre ->Yx0 t msg) /\ forall en mid rp p,Yx pre=Yx en ->reached(Yh(Yax op))h Ybl en ->YZ en ->Ymv en ->evaluate(Ybl,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Yyu mid rp p ->YhF7 s mid pl bs p ->False.
Lemma YhXB input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb8 x tx ->Ye2 bs tx msg fence first(dec_clock x) ->log_ready x bs tx msg fence first ->Yx0 x msg ->YhXA(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Logs Clear d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjO start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YF x ev)in Ev;unfold YF in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YF in E',Ev;rewrite Ev in E';now injection E').
subst child.
pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(YfP input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Ok:YEa(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygau input ctxt s0 k sys(dec_clock x)d op lower bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(Ygar(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YgRp(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YgRZ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))h(Yax op)pre r _ eq_refl(reached_trans _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YPT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qml.YkB(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(Ygc6(dec_clock x)bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h(Yax op)ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr(proj1 Xs)Init Ix)as Pricing.
pose proof(fun site args st p ls rt v z=>YgYT input ctxt s0 k sys lower h(Yax op)site args st p ls rt v z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Sys Hit U P Time Sponge Order Gap)as Lookup.
destruct(Ygc8(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre(Yax op)r ev rec kb Kind(reached_trans _ _ _ _ _ _ Sys Hit)H Exec Flow Before After M Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick Init Safe Pricing Lookup(conj Ix(conj TxOrder(proj1(proj2 Old)))))as((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep).
pose proof(YgcU(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yl pre msg i=Yl(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YXu(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- split;[|exists ev,rec;auto].
refine(Yghg(dec_clock x)pre ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y4D _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
+intros t Eq Dom Byte.
refine(YhFG start(dec_clock x)pre t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb(YfWb start x _ _ _ _ _(proj1 Sep0)) (proj1(proj2(proj2 Old)))_ LayoutTick(proj1 Xs)Stack Up Ok Eq Dom Byte).
intros rp par E Bad;exact(Clear rp par(YgwL(dec_clock x)x rp par eq_refl E)Bad).
+intros en mid rp p Data R Aen Args Call Edge Damage.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(YeB pre en ev rec(eq_sym Data)Stack)as St.
assert(L:YpD en ev rec).
{ unfold YpD,Yl;rewrite<-(f_equal fst Data:memory pre=memory en).
exact(YUn _ _ _ _ Up(YQK _ _ _(proj1(proj1(proj2 Xs))))). }
pose proof(Ygc4 en mid ev rec(proj1 Men)Aen Fr Gap St L Args Call)as Push.
assert(Cs:YaH(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(C:YaH en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (YhF pre en ev rec _(eq_sym(f_equal fst Data)) (Y9m(dec_clock x)pre ev rec tail root stack Cs Nest Up)))). }
pose proof(Ygcj en mid ev rec tail root stack C Nest Men Aen Fr Gap St L Push)as Entry.
destruct(Ygcm input ctxt s0 k en mid ev rec tail root stack D Here Fr Gap L Entry)as(child&next&cm&Now&_&Step&_).
assert(Lift:YBT(dec_clock x)en ev rec).
{ unfold YBT,YpI,record_words,Yl.
rewrite<-(f_equal fst Data:memory pre=memory en);exact Up. }
destruct(YhFC(dec_clock x)mid ev rec tail root stack child next rp p pl bs Cs Nest(proj1(proj2(proj1(proj2 Xs))))Now(YgcV _ _ _ _ _ Lift Step)Edge Damage)as[Cache|(_& -> &Del)].
2:{ exact(YhFF(dec_clock x)pre en mid ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok Data(YhFE input ctxt s0 k en mid ev rec D Here Men Aen Fr Gap St Args Call)Del). }
destruct LayoutTick as(ws&item&labels& (Front&_) &_&_&_&Prefix&_).
pose proof(proj1(proj2(proj2 Ok)ws item kb Prefix))as PreCache.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Hit))as Mh.
pose proof(Yp4 pre en ws item PreCache(eq_sym Data) (eq_trans(proj2 Men)(eq_trans(eq_sym(proj2 Mh))(eq_sym Dom))) (eq_trans(Qbj.reached_byte_order _ _ _ _ R)(eq_sym Byte)))as EnCache.
exact(Ygxi input ctxt s0 k op h en mid ev rec tail root stack ws item(dec_clock x)pl bs D(reached_trans _ _ _ _ _ _ Sys Hit)Op R Entry Front(proj1 Prefix)EnCache Cache).
Qed.
End Setup.
End Qc7U.
Module Qc7V.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QhU Qbbu Qbbt Qbby QmI Qbbx Qbg1 QbYb Qbm6 Qbbi Qbmh Qbmi QT Qag QaF Qbj QaG Qfo QFI QbDw QaM QQ Qjy Qbd Qac Qqp QJ Qab Qaj Qly QN Qk5 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhXC(s:S)r p msg:=Yyu s r p/\ YKt s p msg.
Lemma YhXD(start h t y:S)op value bs pl rows n bo arr tx log buf address msg fence first lo r p:mapped h ->(op=244 \/op=250) ->evaluate(Yh(Yax op),h)=(Some(panSem.Return value),t) ->Yj y=Yj t ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo y ->YhXC y r p msg -> (forall pre,evaluate(Ydw(Yh(Yax op)),h)=(None,pre) ->Ygi6 bs tx msg fence first pre) ->exists pre en mid flag,evaluate(Ydw(Yh(Yax op)),h)=(None,pre) /\ Yx pre=Yx en/\reached(Yh(Yax op))h Ybl en/\ evaluate(Ybl,en)=(Some(panSem.Return flag),mid) /\ Ymv en/\ (YhXC en r p msg \/ (flag=ValWord(n2w 1) /\Yj t=Yj mid/\ YhXC mid r p msg)).
Proof.
intros M Op Run Exit Post(Edge&Loss)Setup.
set(body:=Yh(Yax op))in*.
assert(Args:fst(Ylp body)=fst(Ylp(Ypv op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target YgC[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp body))QFI.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(YgXZ op body h t value eq_refl Op Args Cut M Run)as(pre&en&mid&flag&post&fin&Pre&Data&R&Call&Recipient&Qg&One&Fp&Mp&Tail&End).
exists pre,en,mid,flag;refine(conj Pre(conj Data(conj R(conj Call(conj Qg _))))).
pose proof(Setup _ Pre)as Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D&_&B&_).
pose proof(Ygi7 bs tx msg fence first pre en Data(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(Qbj.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct(classic(flag=ValWord(n2w 1)))as[H|Reject].
- right;refine(conj H(conj(One H)_)).
pose proof(eq_trans Exit(One H))as F.
split;[exact(YgwL y mid r p(eq_sym F)Edge)|].
change(YKt(Yj mid)p msg);rewrite<-F;exact Loss.
- left;destruct New as(Old&ev&rec&Fr&Gap&Live).
pose proof(proj1 Live)as(A&C& (empty&Empty) &_).
pose proof(YgQt en mid ev empty flag(proj1 Me)A Empty Call Reject)as Depth.
refine(YgwP start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r p Post A C(YgXN ev rec Fr Gap en mid post fin y flag value Me Live Depth Fp Mp Tail(eq_trans Exit End))_ Edge Loss).
rewrite(f_equal globals Exit:globals y=globals t),(f_equal globals End:globals t=globals fin).
transitivity(FLOOKUP(globals post)(strlit "ws")).
+exact(Yap _ _(proj1 ws_pointer_after_init) (QFI.after_started,post)(proj1 Mp)eq_refl _ _ Tail).
+rewrite(f_equal globals Fp:globals post=globals mid).
exact(Yap _ _(proj1 ws_pointer_after_init) (Ybl,en)(proj1 Me)eq_refl _ _ Call).
Qed.
Lemma YhXE(start h t y z u:S)op exn bs pl rows n bo arr tx log buf address msg fence first lo r p:mapped h ->(op=244 \/op=250) ->evaluate(Yh(Yax op),h)=(Some(Exception(strlit "EvmErr")exn),t) -> (forall en,reached(Yh(Yax op))h Ybl en ->YZ en) ->Yj z=Yj t ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(YwR,z)=(None,u) ->Yj y=Yj u ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo y ->YhXC y r p msg -> (forall pre,evaluate(Ydw(Yh(Yax op)),h)=(None,pre) ->Ygi6 bs tx msg fence first pre) -> (evaluate(Ydw(Yh(Yax op)),h)=(Some(Exception(strlit "EvmErr")exn),t) /\ YhXC t r p msg) \/exists pre en mid,evaluate(Ydw(Yh(Yax op)),h)=(None,pre) /\ Yx pre=Yx en/\reached(Yh(Yax op))h Ybl en/\ Ymv en/\evaluate(Ybl,en)=(Some(Exception(strlit "EvmErr")exn),mid) /\ Yj t=Yj mid/\ YhXC en r p msg.
Proof.
intros M Op Run Arena Z Err Catch Fin Post(Edge&Loss)Setup.
pose proof(YI _ _ _ _ Run M)as Mt.
set(body:=Yh(Yax op))in*.
assert(Args:fst(Ylp body)=fst(Ylp(Ypv op)))by(unfold body;destruct Op as[->| ->];reflexivity).
assert(Cut:prefix_target YgC[]body=Some(DecCall(strlit "started")One(strlit "generic_call")(fst(Ylp body))QFI.after_started))by(unfold body;destruct Op as[->| ->];reflexivity).
destruct(YfR3 op body h t exn Op Args Cut M Run)as[Early|(pre&en&mid&Pre&Data&R&Qg&Call&End)].
- left;split;[exact Early|].
destruct(YgXP start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post)as(ev&rec&A&C&W).
refine(YgwP start t y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r p Post A C W _ Edge Loss).
rewrite(f_equal globals Fin:globals y=globals u),<-(f_equal globals Z:globals z=globals t).
assert(Mz:mapped z)by(change(mapped(Yj z));rewrite Z;exact Mt).
exact(Yap _ _(proj1 ws_pointer_after_init) (YwR,z)(proj1 Mz)eq_refl _ _ Catch).
- right;exists pre,en,mid;refine(conj Pre(conj Data(conj R(conj Qg(conj Call(conj End _)))))).
pose proof(Setup _ Pre)as Ready.
pose proof(path_mapped _ _ _ _ M R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D&_&B&_).
pose proof(Ygi7 bs tx msg fence first pre en Data(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(Qbj.reached_byte_order _ _ _ _ R)(eq_sym B))Ready)as New.
destruct New as(Old&ev&rec&Fr&Gap&Live).
pose proof(proj1 Live)as(A&C&_).
pose proof(YgXb ev rec Fr Gap en mid exn Me(Arena en R)Live Call)as W.
pose proof(YLd ev rec mid t End(proj1(proj1 W)))as Wt.
destruct(YgXP start t y z u exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Post)as(e&rt&Et&Ct&Wy).
pose proof(proj1(proj1(proj1 Wt)))as(Ev&Cur&_).
unfold YF in Et,Ev;rewrite Ev in Et;injection Et as<-;rewrite Cur in Ct;injection Ct as<-.
refine(YgwP start en y ev rec bs pl rows n bo arr tx log buf address msg fence first lo r p Post A C(YxD ev rec _ _ _ W(YxD ev rec _ _ _ Wt Wy))_ Edge Loss).
rewrite(f_equal globals Fin:globals y=globals u).
assert(Mz:mapped z)by(change(mapped(Yj z));rewrite Z;exact Mt).
transitivity(FLOOKUP(globals z)(strlit "ws")).
+exact(Yap _ _(proj1 ws_pointer_after_init) (YwR,z)(proj1 Mz)eq_refl _ _ Catch).
+rewrite(f_equal globals Z:globals z=globals t),(f_equal globals End:globals t=globals mid).
exact(Yap _ _(proj1 ws_pointer_after_init) (Ybl,en)(proj1 Me)eq_refl _ _ Call).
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
Import SourceSemantics Parameters.
Import QbwM Qbc0 QmI Qc7V Qc7U Qbg1 Qbm6 Qbbi Qbmh Qbm8 Qbm7 QT FrameIterationWork Qbj Qfo QQ Qbd Qac QJ Qab Qaj Qly QY QN Qk5 Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhXF(start s y:S)bs pl rows n bo arr tx log buf address msg fence first lo rp p:mapped(dec_clock s) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo y -> (forall en,reached YR(dec_clock s)Ybl en ->YZ en) ->YhXA bs pl tx msg fence first(dec_clock s) ->YhXC y rp p msg ->Yza(dec_clock s)y(fun op h t r=>Yyu t rp p/\YKt t p msg/\YY7 h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhF7 s t pl bs p) ->Yza(dec_clock s)y(fun op h t r=>(Yyu t rp p/\YKt t p msg/\YY7 h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhF7 s t pl bs p) /\(op=240 \/op=241 \/op=242 \/op=245)).
Proof.
intros M Post Arena Setup Damage(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Park&Lost0&W&Ws&Changes) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj(conj Park(conj Lost0(conj W(conj Ws Changes))))_)End))))))))).
enough(Exclude:~(w2n b=244 \/w2n b=250))by(clear - Kind Exclude;lia).
intro Op.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite E;exact M).
pose proof(fun pre r=>Setup _(w2n b)h pre r Site eq_refl Op Path E)as Step.
assert(Ready:forall pre,evaluate(Ydw(Yh(Yax(w2n b))),h)=(None,pre) ->Ygi6 bs tx msg fence first pre).
{ intros pre Pre;exact(proj1(Step pre None Pre Logic.I)). }
assert(Clear:forall pre en,evaluate(Ydw(Yh(Yax(w2n b))),h)=(None,pre) ->Yx pre=Yx en ->reached(Yh(Yax(w2n b)))h Ybl en ->Yx0 en msg).
{ intros pre en Pre Data R.
pose proof(path_mapped _ _ _ _ Mh R)as Me.
destruct(evaluate_invariants _ _ _ _ Pre)as(D&_&B&_).
exact(proj1(proj2(Step pre None Pre Logic.I))en Data(eq_trans(proj2 Me)(eq_trans(eq_sym(proj2 Mh))(eq_sym D))) (eq_trans(Qbj.reached_byte_order _ _ _ _ R)(eq_sym B))). }
destruct End as[(v&Ret&Fin)|(exn&z&u&Ret&Z&Err&Catch&Fin)].
- destruct(YhXD start h t y(w2n b)v bs pl rows n bo arr tx log buf address msg fence first lo rp p Mh Op(eq_trans Run(f_equal(fun a=>(a,t))Ret))Fin Post Damage Ready)as(pre&en&mid&flag&Pre&Data&R&Call&Args&Loss).
pose proof(Clear pre en Pre Data R)as Good.
destruct Loss as[(Edge&Lost)|(-> &Exit&Bad)];[exact(False_rect _(Good rp p Edge Lost))|].
refine(proj2(proj2(Step pre None Pre Logic.I))en mid rp p Data R(Arena en(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path R)))Args Call(proj1 Bad)_).
change(YhF7(dec_clock s) (Yj mid)pl bs p);rewrite<-Exit.
destruct Changes as[Cache|[Pkt|(No&Old)]].
+left;exact Cache.
+right;left;exact Pkt.
+right;right;split;[exact No|].
intros rp1 Parked;exact(Old rp1(YgwL(dec_clock s)s rp1 p eq_refl Parked)).
- destruct(YhXE start h t y z u(w2n b)exn bs pl rows n bo arr tx log buf address msg fence first lo rp p Mh Op(eq_trans Run(f_equal(fun a=>(a,t))Ret)) (fun en R=>Arena en(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path R)))Z Err Catch Fin Post Damage Ready)as[(Early&Edge&Lost)|(pre&en&mid&Pre&Data&R&_&_&_&Edge&Lost)].
+exact(proj1(proj2(Step t _ Early eq_refl))t eq_refl eq_refl eq_refl rp p Edge Lost).
+exact(Clear pre en Pre Data R rp p Edge Lost).
Qed.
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
Import Qbdv QmI Qbdt Q7I QbcB QPb Qbds Qbfu QbgA Qbg1 Qbg8 QbYl Q8s QDp QbWT Qbmh Qbm7 QbwQ Qbdi QcI Qas QyV QZ QT Qan QaF FrameIterationWork Qbo QaG Qfo Qah Qzy QaE Qos Qbn Qml QQ Qbz Qac Qai QJ Qab Qaj Q4y QY QN QG Qay QdJ Qar.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhXG(s:S):Prop:=forall d op h pre r,reached YR s Yz d ->Yj d=Yj s -> (op=241 \/op=242) ->reached Yz d(Yh(Yax op))h ->Yj h=Yj s ->evaluate(before_mark Yb5(Yh(Yax op)),h)=(r,pre) ->YaZ r ->Ygi6 bs tx msg fence first pre/\ forall t,Yx pre=Yx t ->memaddrs t=memaddrs pre ->be t=be pre ->Yx0 t msg.
Lemma YhXH input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb8 x tx ->Ye2 bs tx msg fence first(dec_clock x) ->Yx0 x msg ->YhXG(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Clear d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjO start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YF x ev)in Ev;unfold YF in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YF in E',Ev;rewrite Ev in E';now injection E').
subst child.
pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(YfP input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YPT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qml.YkB(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):YkO bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Ok:YEa(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygd3(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YgiT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(Ygd0(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Ygcy(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YgYS(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgRx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
destruct(YgiV(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op r ev rec kb D Sys Hit U P Time Sponge Order Op H Exec Flow Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)as(((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep) &Sender&Watch).
pose proof(YgcU(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yl pre msg i=Yl(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YXu(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- split;[|exists ev,rec;auto].
refine(Yghg(dec_clock x)pre ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y4D _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- intros t Eq Dom Byte.
refine(YhFG start(dec_clock x)pre t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb(YfWb start x _ _ _ _ _(proj1 Sep0)) (proj1(proj2(proj2 Old)))_ LayoutTick(proj1 Xs)Stack Up Ok Eq Dom Byte).
intros rp par E Bad;exact(Clear rp par(YgwL(dec_clock x)x rp par eq_refl E)Bad).
Qed.
End Setup.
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
Import QhU QbeS Qbbu QbwM Qbc0 Qbbt QmI Qc7X QbeX Qc7V Qbg1 Qbm6 Qbbi Qbm8 Qbm7 Qbmi QyV QT Qag QaF FrameIterationWork Qbj Qbo QaG Qfo QFE QDc QRN Qbn QaM QQ Qbd Qac QJ Qab Qaj QY QN Qk5 Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YhXI(f:decl 64) (h t:S) (r:option(result 64))msg:Prop:=exists pre u target ev,evaluate(before_mark Yb5(Yh f),h)=(None,pre) /\ caller_path Yb5 target u(Yh f)h/\Yx pre=Yx u/\ Yx0 u msg/\Ygeh f h u t ev r.
Lemma YhXJ(start h t y:S)f r bs pl rows n bo arr tx log buf address msg fence first lo rp p: (f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->evaluate(Yh f,h)=(r,t) -> ((exists val,r=Some(panSem.Return val) /\Yj y=Yj t) \/ (exists ex z v,r=Some(Exception(strlit "EvmErr")ex) /\Yj z=Yj t/\ FLOOKUP(locals z)(strlit "err")=Some ex/\evaluate(YwR,z)=(None,v) /\Yj y=Yj v)) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo y -> (forall en,reached(Yh f)h Ybl en ->YZ en) -> (forall pre rr,evaluate(before_mark Yb5(Yh f),h)=(rr,pre) ->YaZ rr ->Ygi6 bs tx msg fence first pre/\ forall u,Yx pre=Yx u ->memaddrs u=memaddrs pre ->be u=be pre ->Yx0 u msg) ->YhXC t rp p msg ->YhXC y rp p msg ->YhXI f h t r msg.
Proof.
intros Kind M Run End Post Arena Setup(Et&Lt) (Ey&Ly).
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v&Eq&_)|(ex&z&q&Eq&_)];[left;now exists v|right;now exists ex]. }
destruct(YgeN h t f r bs(fun _=>True)Kind Flow Run(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Exec&Data&Path&At&Bind&Exit&_)].
{ destruct(Setup t _ Early eq_refl)as(_&Clear).
exact(False_rect _(Clear t eq_refl eq_refl eq_refl rp p Et Lt)). }
destruct(Setup pre None Exec Logic.I)as(Ok&Clear).
pose proof(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(Ygi7 bs tx msg fence first pre u Data(eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B))Ok)as New.
destruct New as(Old&ev&rec&Fr&Gap&Stack).
pose proof(Clear u Data(eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B)))as Good.
exists pre,u,target,ev;refine(conj Exec(conj Path(conj Data(conj Good _)))).
assert(No:~YwW ev rec u last).
{ intro W.
assert(Same:FLOOKUP(globals last)(strlit "ws")=FLOOKUP(globals u)(strlit "ws")).
{ exact(Yap _ _(proj1 ws_pointer_after_init) (_,u) (proj1 Mu) (proj1(Yai _ _(proj1 ws_pointer_after_init) (Yh f)h _ u(proj1 M)ltac:(destruct Kind as[->| ->];reflexivity)At))_ _ Bind). }
assert(Fail:YwW ev rec u y ->FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals u)(strlit "ws") ->False).
{ intros Ref Key.
destruct(YgwP start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo rp p Post(proj1(proj1 Stack))(proj1(proj2(proj1 Stack)))Ref Key Ey Ly)as(E&L).
exact(Good rp p E L). }
destruct End as[(v&_&Eq)|(ex&z&v&_&Z&Err&Catch&Fin)].
- apply(Fail(YxD ev rec u last y W(YLd ev rec last y(eq_trans Eq Exit)(proj1(proj1 W))))).
rewrite(f_equal globals(eq_trans Eq Exit):globals y=globals last);exact Same.
- pose proof(YI _ _ _ _ Bind Mu)as Ml.
destruct(YgXP start last y z v ex bs pl rows n bo arr tx log buf address msg fence first lo Ml(eq_trans Z Exit)Err Catch Fin Post)as(e&rc&E&C&W2).
pose proof(proj1(proj1(proj1 W)))as(A&Cur&_).
unfold YF in E;rewrite A in E;injection E as<-;rewrite Cur in C;injection C as<-.
apply(Fail(YxD ev rec u last y W W2)).
assert(Mz:mapped z)by(change(mapped(Yj z));rewrite Z,Exit;exact Ml).
rewrite(f_equal globals Fin:globals y=globals v).
transitivity(FLOOKUP(globals z)(strlit "ws")).
+exact(Yap _ _(proj1 ws_pointer_after_init) (YwR,z)(proj1 Mz)eq_refl _ _ Catch).
+rewrite(f_equal globals(eq_trans Z Exit):globals z=globals last);exact Same. }
enough(Ygeh f h u last ev r)as(en&mid&val&Eq&Reach&A&G&Gen&E&Addr).
{ exists en,mid,val;exact(conj Eq(conj Reach(conj A(conj G(conj Gen(conj(eq_trans Exit E)Addr)))))). }
destruct Kind as[->| ->].
- destruct call_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,call_tail_shape in At,Bind.
exact(Ygek _ h u last ev rec M Fr Gap Stack No YCS YvP r(or_intror eq_refl)(or_intror eq_refl)Ft At Bind Flow Arena).
- destruct cc_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,cc_tail_shape in At,Bind.
exact(Ygek _ h u last ev rec M Fr Gap Stack No YAd cc_pay r(or_introl eq_refl)(or_introl eq_refl)Ft At Bind Flow Arena).
Qed.
Lemma YhXK(start s y:S)bs pl rows n bo arr tx log buf address msg fence first lo rp p:mapped(dec_clock s) ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo y -> (forall en,reached YR(dec_clock s)Ybl en ->YZ en) ->YhXG bs tx msg fence first(dec_clock s) ->YhXC y rp p msg ->Yza(dec_clock s)y(fun op h t r=>(Yyu t rp p/\YKt t p msg/\YY7 h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhF7 s t pl bs p) /\(op=240 \/op=241 \/op=242 \/op=245)) ->Yza(dec_clock s)y(fun op h t r=>(Yyu t rp p/\YKt t p msg/\YY7 h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhF7 s t pl bs p) /\((op=240 \/op=245) \/ ((op=241 \/op=242) /\YhXI(Yax op)h t r msg))).
Proof.
intros M Post Arena Setup Damage(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Old&Ops) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Old _)End))))))))).
destruct(classic(w2n b=240 \/w2n b=245))as[Yes|No];[now left|right].
assert(Op:w2n b=241 \/w2n b=242)by lia.
split;[exact Op|].
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite E;exact M).
refine(YhXJ start h t y(Yax(w2n b))r bs pl rows n bo arr tx log buf address msg fence first lo rp p _ Mh Run End Post(fun en R=>Arena en(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path R))) (fun pre rr Exec=>Setup _(w2n b)h pre rr Site eq_refl Op Path E Exec) (conj(proj1 Old)(proj1(proj2 Old)))Damage).
destruct Op as[->| ->];[now left|now right].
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
Import QnC QcD Qbdl QbwM Qbc0 Qfg Q19 Qbdv QmI Qbdt Q7I QbcB Qc7Y QPb Qbwh Qbds QbwN Qbfw Qbg4 Qbfu QbnS QbgA QEE Qbg7 Qbg6 Qbg8 QFa QbYl Qbm6 Qbbi QbwP QDp QbWT Qbmh Qbm8 QbmM QbdT Qbdi Qro QcI Qas QZ QT QbW Qan QaF FrameIterationWork Qbj QbN QaG Qfo Qah Qzy QaE Qos Qbn Qml QQ Qbz Qac Qai QJ QaV Qab Qaj QY QN QG Qay Qk5 QdJ Qar.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhXL input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb8 x tx ->Ye2 bs tx msg fence first(dec_clock x) ->forall d op h t rv rp p,reached YR(dec_clock x)Yz d ->Yj d=Yj(dec_clock x) -> (op=241 \/op=242) ->reached Yz d(Yh(Yax op))h ->Yj h=Yj(dec_clock x) -> (forall site,reached YR(dec_clock x)Ybl site ->YZ site) ->YhXI(Yax op)h t rv msg ->Yyu t rp p ->YhF7 x t pl bs p ->False.
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old d op h t rv rp p LocalSite Frame Op LocalHit H Arenas(pre&u&target&e&Exec&Path&Eq&_&en&mid&value&Ret&Reach&Act&Data&Gen&Out&Addresses&_)Edge Damage.
assert(Flow:YaZ(@None(result 64)))by exact Logic.I.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YXv start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaL _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(YjO start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YF x ev)in Ev;unfold YF in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YF in E',Ev;rewrite Ev in E';now injection E').
subst child.
pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(YfP input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YPT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):Qml.YkB(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):YkO bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Ok:YEa(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(Ygd3(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YgiT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb h op ev D Sys Hit U P Time Sponge Order Before After LayoutTick Op Mh Eh H Arena Init Seed Target).
apply(Ygd0(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(Ygcy(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YgYS(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgRx(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ None ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
destruct(YgiV(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op None ev rec kb D Sys Hit U P Time Sponge Order Op H Exec Flow Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)as(((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep) &Sender&Watch).
pose proof(YgcU(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
pose proof(reached_trans _ _ _ _ _ _ Hit Reach)as At.
pose proof(reached_trans _ _ _ _ _ _ Sys At)as Here.
pose proof(path_mapped _ _ _ _ M Here)as Men.
pose proof(Arenas en(reached_trans _ _ _ _ _ _ LocalSite(reached_trans _ _ _ _ _ _ LocalHit Reach)))as Aen.
assert(Same:Yx en=Yx pre)by exact(eq_trans Data(eq_sym Eq)).
pose proof(YeB pre en ev rec Same Stack)as St.
pose proof(YUn _ _ _ _ Up(YQK _ _ _(proj1(proj1(proj2 Xs)))))as Log.
assert(L:YpD en ev rec)by(unfold YpD,Yl;rewrite(f_equal fst Same:memory en=memory pre);exact Log).
assert(Cs:YaH(dec_clock x)ev rec tail)by exact(conj Ev(conj Cur Spill)).
assert(Chain:YaH pre ev rec tail).
{ exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Y9m(dec_clock x)pre ev rec tail root stack Cs Nest Up))). }
destruct LayoutTick as(ws&item&labels&Work&_&_&_&Prefix&_&Regions).
destruct(Y6F pre bs pl rows n bo arr tx log buf address msg fence first lo labels(proj1(proj2 Ok)labels Regions) (proj1 IxPre)OrderPre Marks)as(Tables&Journal).
pose proof(Y1X(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed Target(conj Msg High)Pres)as Input.
assert(Rows:YBk en).
{ refine(Y5I _ _ _ _ _ _ Exec Reach Eq Same Addresses _).
exact(Y0m h pre u ev(Yax op)target bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Kind Mh Fr Eh Path Tables Journal Input). }
pose proof(YgiP pre en mid ev rec tail root stack Men Aen Same Fr Gap Stack Chain Nest Log Rows Gen)as Entry.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as Clock.
pose proof Clock as Low;rewrite Gen in Low;cbn[snd]in Low.
destruct(YgiR input ctxt s0 k lower en mid ev rec tail root stack D U P Low Gen Here Fr Gap L Entry)as(child&next&cm&Now&_&Step&_).
assert(Lift:YBT(dec_clock x)en ev rec).
{ unfold YBT,YpI,record_words,Yl.
rewrite(f_equal fst Same:memory en=memory pre);exact Up. }
assert(Dmg:YhF7(dec_clock x)mid pl bs p).
{ unfold YhF7,Ygvn,Y9W,YhF5,Yl in Damage.
rewrite(f_equal memory Out:memory t=memory mid)in Damage.
destruct Damage as[(w&q&Live0&Rest)|[Bad|[Inactive NoneParked]]].
- left;exists w,q;split;[exact(Yp4 x(dec_clock x)w q Live0 eq_refl eq_refl eq_refl)|exact Rest].
- right;left;exact Bad.
- right;right;split;[exact Inactive|].
intros j E;exact(NoneParked j(YgwL(dec_clock x)x j p eq_refl E)). }
destruct(YhFC(dec_clock x)mid ev rec tail root stack child next rp p pl bs Cs Nest(proj1(proj2(proj1(proj2 Xs))))Now(YgcV _ _ _ _ _ Lift Step) (YgwL t mid rp p(eq_sym Out)Edge)Dmg)as[Cache|(_& -> &Del)].
2:{ exact(YhFF(dec_clock x)pre en mid ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok(eq_sym Same) (YhFj input ctxt s0 k lower en mid ev rec D Here Men Aen Fr Gap St Rows U P Low Gen)Del). }
pose proof(proj1(proj2(proj2 Ok)ws item kb Prefix))as PreCache.
pose proof Cache as(w&q&Other&_&Base&Fit&_).
destruct(live_cache_unique(dec_clock x)ws item w q(proj1 Prefix)Other)as(-> & ->).
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre)by(now rewrite Dp,(proj2 Men),(proj2 Mh)).
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(YUw h pre u en ev(Yax op)target bs tx msg fence first Kind Mh Fr Eh Path Eq Addresses Input)as Keys.
pose proof(Yp4 pre en ws item PreCache Same De Be)as(hp1&_&_&_&Floor&Name&_).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
destruct(Ygy6 pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ws sys input ctxt s0 k lower en mid ev rec tail root stack D U P Sys At ltac:(unfold sourceBase in Floor;lia)ltac:(lia)Work(proj1 Work)Name Same De Be Clock BaseLow Tables Journal Keys Entry Dt Bt)as(_&Band).
exact(Ygy7(dec_clock x)pre mid ws item pl bs(proj1 Prefix)PreCache Band Cache).
Qed.
Lemma YhXM y rp p input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YD bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo x ->YbZ start x ->Yfk bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb8 x tx ->Ye2 bs tx msg fence first(dec_clock x) -> (forall site,reached YR(dec_clock x)Ybl site ->YZ site) ->Yza(dec_clock x)y(fun op h t r=>(Yyu t rp p/\YKt t p msg/\YY7 h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhF7 x t pl bs p) /\((op=240 \/op=245) \/ ((op=241 \/op=242) /\YhXI(Yax op)h t r msg))) ->Yza(dec_clock x)y(fun op h t r=>(Yyu t rp p/\YKt t p msg/\YY7 h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhF7 x t pl bs p) /\(op=240 \/op=245)).
Proof.
intros D start main U P Sys Iter Time Sponge KeyGap Before After Arena Layout Sep Bank Joint Fields Old Arenas(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Facts&Ops) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Facts _)End))))))))).
destruct Ops as[Yes|(Op&Push)];[exact Yes|exfalso].
destruct Facts as(Edge&_&_&_&Damage).
exact(YhXL input ctxt s0 k sys lower x kb D U P Sys Iter Time Sponge KeyGap Before After Arena Layout Sep Bank Joint Fields Old _(w2n b)h t r rp p Site eq_refl Op Path E Arenas Push Edge Damage).
Qed.
End Setup.
End Qc7Z.
Module Qc7a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import Q7I Qbft QFa QDp Qbm8 Qbm7 QbdT Qhw QbW QbN QaG Q4y Qa3 Qio.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhXN(start s pre t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:Ywj start s bs tx msg fence first ->YV1 bs tx msg fence first s ->Yx0 s msg ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaC s ev rec ->YBT s pre ev rec ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w t ->record_words pre t rec ->Yx0 t msg.
Proof.
intros(((e&top&tail&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain)Read Clear(ws&item&L&_&_&_&Loc&Prefix&_) ((A&C&_) &_)Up(((_& ((Et&Ct&_) &_) &_) & ((_&Cache) &_) &_&_&Hi) &_)Keep r p(e1&rec1&tail1& (A1&C1&Sp) &Edge)Loss.
unfold YF in Act,A,Et;rewrite A in Act;injection Act as<-.
rewrite C in Cur;injection Cur as<-.
rewrite Et in A1;injection A1 as<-;rewrite Ct in C1;injection C1 as<-.
assert(Cs:YaH s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(Yqt s t ev rec _ _ Spill(proj1(YqG _ _ _ _ _ N)))as Trans.
assert(V:spill_chain t ev rec((ev,rec)::tail)).
{ apply Trans;intros q([(i&Small& ->)|Above] &_).
- exact(eq_trans(Keep i ltac:(lia))(proj1(proj2 Up)i ltac:(lia))).
- exact(Hi q Above). }
pose proof(Ymx t ev rec _ V _ Sp)as Same;injection Same as<-.
destruct(Full ev rec tail Cs)as((_&_& (_&Tf&_) &_) &_).
pose proof(proj1 Prefix)as Live.
pose proof Live as(hp&Ptr&_).
refine(YgvK s t ev rec tail root stack r p bs pl tx msg fence first hp ws item item Cs N Tf Edge Hi(Chain ev rec tail Cs)Read Clear Ptr Live Loc _(proj1(Cache ws item kb Prefix))Loss).
intros X Away _;exact Away.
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
Import Parameters.
Import SourceSemantics.
Import QhU Qbct QXM Qbbu Qbbt QmI Qbm6 Qbbi Qbm7 Qbmi Qag QbW QaF Qao QaG Qbn QQ Qab QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhXO(start h t y u en mid a last:S)second ev rec r bs pl rows n bo arr tx log buf address msg fence first lo rp p:Yf0 start bs pl rows n bo arr tx log buf address msg fence first lo y ->Yyu y rp p ->YKt y p msg ->mapped h ->evaluate(creation_body second,h)=(r,t) -> ((exists v,r=Some(panSem.Return v) /\Yj y=Yj t) \/ (exists ex z q,r=Some(Exception(strlit "EvmErr")ex) /\Yj z=Yj t/\ FLOOKUP(locals z)(strlit "err")=Some ex/\evaluate(YwR,z)=(None,q) /\Yj y=Yj q)) ->mapped en ->YH ev ->w2n rec+104<=w2n ev ->Y3p u en mid t r ->Yj mid=Yj last ->YaC a ev rec ->Yx0 a msg ->FLOOKUP(globals a)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") ->YwW ev rec a last ->False.
Proof.
intros Head Edge Damage M Run End Me Fr Gap Out Exit St Clear World Reject.
assert(Fl:YaZ r)by(destruct End as[(v& -> &_)|(ex&w&q& -> &_)];[exact I|reflexivity]).
pose proof(YgaE u en mid t a last ev rec r Me Fr Gap Fl Out Exit Reject)as Back.
assert(W:FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals a)(strlit "ws")).
{ rewrite World;exact(Yap _ _(proj1 ws_pointer_after_init)(creation_body second,h) (proj1 M)ltac:(destruct second;reflexivity)_ _ Run). }
enough(R:YwW ev rec t y/\FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals t)(strlit "ws")).
{ destruct(YgwP start a y ev rec bs pl rows n bo arr tx log buf address msg fence first lo rp p Head(proj1(proj1 St)) (proj1(proj2(proj1 St))) (YxD ev rec a t y Back(proj1 R)) (eq_trans(proj2 R)W)Edge Damage)as(E&Bad).
exact(Clear rp p E Bad). }
destruct End as[(v&_&Fin)|(exn&z&q&_&Z&Err&Catch&Fin)].
- split;[exact(YLd ev rec t y Fin(proj1(proj1 Back)))|now rewrite(f_equal globals Fin:globals y=globals t)].
- pose proof(YI _ _ _ _ Run M)as Mt.
destruct(YgXP start t y z q exn bs pl rows n bo arr tx log buf address msg fence first lo Mt Z Err Catch Fin Head)as(e&cr&A&C&R).
pose proof(proj1(proj1(proj1 Back)))as(E&Cur&_).
unfold YF in E,A;rewrite E in A;injection A as<-.
rewrite Cur in C;injection C as<-.
split;[exact R|].
rewrite(f_equal globals Fin:globals y=globals q),<-(f_equal globals Z:globals z=globals t).
assert(Mz:mapped z)by(change(mapped(Yj z));rewrite Z;exact Mt).
exact(Yap _ _(proj1 ws_pointer_after_init) (YwR,z)(proj1 Mz)eq_refl _ _ Catch).
Qed.
End Qc7b.
Module Qc7c.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QW6 QgL Qblf Q7I QdA QDp Q1B Qro Qas QT QEd QU QaF Qao Qzm QaE QQ Qa9 Qac QJ QY QN QG.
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
Theorem YhXP input ctxt s0 k d kb ev rec(u t:S)v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)u ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Yct bs tx msg fence first u addr ->Live ev rec(ev+n2w 112)%w u ->evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory u a.
Proof.
intros D start Site Path Order Before After Layout Fr Gap M Arg Key LiveU Run.
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct LiveU as(((_&Stack&_) & ((Rows&_) &_) & ((Ix&_) &Fields&Links) &_) &_).
pose proof(Rows L Seed)as At.
destruct(Y6F u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)as((RM&Index&Floor&All) &J).
destruct At as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&_&Cap&_).
pose proof RM as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(Yk2 input ctxt s0 k d _ u D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
assert(Range:Yos tx addr \/Ycj u bs tx msg fence first addr).
{ destruct Key as[[Low|High]|Own];[left;left;lia|left;now right|now right]. }
destruct(Ygxq u t bs pl rows n bo arr tx log builder msg fence first v addr M RM Index Floor All Order K Before After J Cap Arg Range Run)as(_&_&_&_&_&_&Early).
intros a Low Upper;exact(Early a(conj Low Upper)).
Qed.
Lemma YhXQ input ctxt s0 k d kb ev rec(post u after:S)addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d after_sender post ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped post ->Live ev rec(ev+n2w 112)%w u ->YguC s bs pl rows n bo arr tx log buf address msg fence first lo post u after ev rec addr ->forall a,88<=w2n a ->w2n a+8<=w2n bs ->memory after a=memory u a.
Proof.
intros D start Site Path Order Before After Layout Fr Gap Mp Lu(_&At&A&Key&v&t&Edit&E)q Low Upper.
rewrite(f_equal memory E:memory after=memory t).
exact(YhXP input ctxt s0 k d kb ev rec u t v addr D Site(reached_trans _ _ _ _ _ _ Path At)Order Before After Layout Fr Gap(path_mapped _ _ _ _ Mp At)A Key Lu Edit q Low Upper).
Qed.
End Loss.
End Qc7c.
Module Qc7d.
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
Import QnC QbwM QbWX Q7I QbwN QbnS Qbft QFa Qbbj QDp Qbm7 QbdT Qhw QbW Qaa QbN QaG Qbz Q4y Qa3 Qio Qsf.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhXR(start s pre u t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:Ywj start s bs tx msg fence first ->YV1 bs tx msg fence first s ->Yx0 s msg ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaC s ev rec ->YBT s pre ev rec ->Yfy s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w u ->record_words pre u rec ->YaC t ev rec -> (forall q,w2n rec<=w2n q ->memory t q=memory u q) -> (forall q,88<=w2n q ->w2n q+8<=w2n bs ->memory t q=memory u q) ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->Yx0 t msg.
Proof.
intros FullHead Read Clear Layout((A&C&_) &_)Up(((_&_&_) & ((_&Cache) &_) &_&_&Hi) &_)Keep((Et&Ct&_) &_)High Band World Good r p(e1&rec1&tail1& (A1&C1&Sp) &Edge)Loss.
pose proof FullHead as(((e&top&tail&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain).
pose proof Layout as(ws&item&labels&_&_&_&Loc&Prefix&_).
unfold YF in Act,A,Et;rewrite A in Act;injection Act as<-.
rewrite C in Cur;injection Cur as<-.
rewrite Et in A1;injection A1 as<-;rewrite Ct in C1;injection C1 as<-.
assert(Cs:YaH s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(Yqt s t ev rec _ _ Spill(proj1(YqG _ _ _ _ _ N)))as Trans.
destruct(YaL _ _ _ N)as((Fr&Gap&_) &_).
assert(AboveAll:YpI s t ev).
{ intros q I;rewrite High by lia;exact(Hi q I). }
assert(V:spill_chain t ev rec((ev,rec)::tail)).
{ apply Trans;intros q([(i&Small& ->)|Above] &_).
- rewrite High by(rewrite Yo by(pose proof(w2n_lt ev);lia);lia).
exact(eq_trans(Keep i ltac:(lia))(proj1(proj2 Up)i ltac:(lia))).
- exact(AboveAll q Above). }
pose proof(Ymx t ev rec _ V _ Sp)as Same;injection Same as<-.
destruct(Full ev rec tail Cs)as((_&_& (_&Tf&_) &_) &_).
destruct(YhF8 start s t bs pl rows n bo arr tx log buf address msg fence first lo kb p World Layout FullHead Read Good Clear Loss)as[Change|[Diff|(_&No)]].
- refine(Ygy7 s u t ws item pl bs(proj1 Prefix) (proj1(Cache ws item kb Prefix))_ Change).
intros q Low Top;apply Band;[|exact Top].
pose proof(proj1 Prefix)as(_&_&_&_&Floor&_);unfold sourceBase in Floor;lia.
- destruct(YgWl root stack ev rec tail r p N Edge)as(prev&I&_).
destruct(Ymd _ _ _ _ _ N p prev I)as(Gap0&Fr0).
exact(YhFB s t ev p prev AboveAll Fr0 Gap0(Tf p prev I)Diff).
- apply(No r);exists ev,rec,tail;auto.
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
Import alignment.
Import QbcR QbcS QFV Qbla Qble Qblb QGM Qbbt Q7I Qas QZ QU Qao Q62 QaE QQ Qac QJ QY QN Qbld.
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
Theorem YhXS post last ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->Watched ev rec post ->YgYw s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o -> (exists v,Live ev rec(ev+n2w 112)%w v/\(forall q,w2n rec<=w2n q<w2n ev ->memory v q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl v ev i=Yl post ev i) /\YwW ev rec v last) \/Ygu4 s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o.
Proof.
intros M Fr Gap Before After F Old(v&final&At&Key&L&High& (owns&R&Own) &Run&Exit).
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(Self:gas_step v v ev)by(repeat split;intros;reflexivity).
destruct(YgZB ev v v final o(path_mapped _ _ _ _ M At)(proj1(proj1 St)) (reached_root _ _)Self(fun _ _=>eq_refl)F Run)as[(G&D&B&W)|(u&stop&Site&Move&Loc&Tail&End)].
- left;exists v.
destruct(YSO post v v ev rec Fr Gap High Self)as(Rec&Fields).
refine(conj L(conj Rec(conj Fields _))).
assert(Back:YwW ev rec v final).
{ refine(YgXJ ev rec Fr Gap v final G D B _ St).
intros a Away;apply W;intros i I;apply Away;cbn[Ykh List.In]in*;tauto. }
exact(YxD ev rec v final last Back(YLd ev rec final last Exit(proj1(proj1 Back)))).
- right;exists u,stop.
destruct(YgYz s bs pl rows n bo arr tx log buf address msg fence first lo ev rec v u Fr Gap Before After Move L)as(Lu&_&Hold).
destruct(Ygu3 post v u ev rec Fr Gap High Move)as(Rec&Fields).
refine(conj(reached_trans _ _ _ _ _ _ At Site)(conj _(conj Lu(conj _(conj Rec(conj Fields(conj _(conj Tail(eq_trans Exit End))))))))).
+unfold Ya;rewrite Loc by(left;reflexivity);exact Key.
+exact(creation_watch_gas s bs pl rows n bo arr tx log buf address msg fence first lo v u ev rec Fr Gap(Ygtw s bs pl rows n bo arr tx log buf address msg fence first lo post v ev rec Fr Gap Old L High)Lu Move).
+exists owns;exact(conj(Hold owns R)Own).
Qed.
End Loss.
End Qc7e.
Module Qc7f.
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
Import QhU Qbf8 QbcR Qbca Qbco Qbc9 QbcS QW6 Qbc5 Qbcs QB4 Qbct QbdO QXM Qbc8 Qbc4 QbdQ QUx Qc7a Qc7b QbdS QbwM Qbc0 Qbbt QbWX Qc7c Qc7d QmI Q7I Qbcq QbgF QbgL Qbfz Qbfu QbgN Qbft QdA QFa Qbm6 Qbbi QDp Qbm8 Qbm7 Qas QZ QT Qag Qaw Qv8 Qan QaF Qaa FrameIterationWork QbK Qao QaG Qah QaE QbEx Qcr QaM QQ Qa9 Qac Qai QJ Qab Q4y QY QN QG.
Import Qblf Qblt Qbla Qble Qc7e Qbld.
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
Local Abbreviation Ready:=(Yghz bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(Ye2 bs tx msg fence first).
Definition YhXT:=Ygua s bs pl rows n bo arr tx log buf address msg fence first lo.
Theorem YhXU(base y d h t:S)rp p r second input ctxt s0 k sys lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ywj start s bs tx msg fence first ->YV1 bs tx msg fence first s ->Yx0 s msg ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->Yf0 base bs pl rows n bo arr tx log buf address msg fence first lo y ->Yyu y rp p ->YKt y p msg ->reached YR s Yz d ->Yj d=Yj s ->reached Yz d(creation_body second)h ->Yj h=Yj s ->evaluate(creation_body second,h)=(r,t) -> ((exists v,r=Some(panSem.Return v) /\Yj y=Yj t) \/ (exists ex w q,r=Some(Exception(strlit "EvmErr")ex) /\Yj w=Yj t/\ FLOOKUP(locals w)(strlit "err")=Some ex/\evaluate(YwR,w)=(None,q) /\Yj y=Yj q)) ->Launch h ->Ygip bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->YhXT h t second r.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout Full Saved Clean Packet Head Edge Damage Site Frame Via E Run End Good.
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Iter Site)Via)as Handler.
intros(pre&u&ls&rt&mid&o&Exec&Eq&Origin&Entry&At&Out&Setup&Body&Flow&Get).
pose proof Setup as(ev&rec&Fr&Gap&Stack&PreStack&Slot&_&Quiet&_& (Current&_) &_& (tail&root&stack&_&_&hp&_&_&_&_&_&Up&_) &LivePre&Early&Resume&Commit&_).
pose proof(proj1(proj1 PreStack))as Act.
destruct(Get ev Act)as(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A& (Key&pm&Ptr&MsgAt) &Read&Post&Tail&Exit).
assert(OriginKey:Yct bs tx msg fence first s addr).
{ pose proof(Yog bs tx msg fence first h s(eq_sym E)Good)as Initial.
destruct(proj1 Initial ev(proj1(proj1 Stack)))as(pm0&addr0&P0&A0&K0&_).
destruct Current as(pm1&addr1&P1&_&A1&B1&_).
unfold Yl in P0,A0,P1,A1,Slot,Ptr,MsgAt,B1.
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
pose proof(Ygu2 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(reached_trans _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as Slots.
destruct(Ygj2 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(reached_trans _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L&Record&Fields&Zero&Preserve&Transfer).
assert(AllSlots:forall i,(i=168 \/i=176) \/i=88 \/i=16 \/i=232 ->Yl(set_var(strlit "sender")val(set_locals(locals x)z))ev i=Yl pre ev i).
{ intros i[old|[logslot|roomslot]];[apply Fields;tauto|apply Fields;tauto|apply Slots;assumption]. }
assert(Rpre:forall i,i<=96 ->Yl(set_var(strlit "sender")val(set_locals(locals x)z))rec i=Yl pre rec i).
{ intros i I;apply Record;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Resume _ L Rpre(fun i I=>Fields i(or_introl I)))as Go.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
pose proof(Ygts s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(reached_trans _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read Quiet)as WatchPost.
split;[exact WatchPost|].
assert(NoRefund:forall a,Live ev rec(ev+n2w 112)%w a ->record_words pre a rec ->YwW ev rec a last ->False).
{ intros a La Ra Reject.
refine(YhXO base h t y u _ mid a last second ev rec r bs pl rows n bo arr tx log buf address msg fence first lo rp p Head Edge Damage Mh Run End Me Fr Gap Out Exit(proj1(proj2(proj1(proj1 La)))) (YhXN start s pre a ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb Full Saved Clean Layout Stack Up La Ra)_ Reject).
destruct Layout as(ws&item&labels&_&_&_&_&Prefix&_).
pose proof(proj1 Prefix)as(_&_&_&_&_&Name&_).
pose proof La as((_& ((_&Cache) &_) &_) &_).
pose proof(proj1(Cache ws item kb Prefix))as(_&_&_&_&_&NameA&_).
now rewrite(f_equal globals E:globals h=globals s),NameA,Name. }
destruct(YgaD _ _ ev rec o Mp Fr Gap St Flow Tail)as[Reject|Warm].
{ exfalso;exact(NoRefund _ L Rpre Reject). }
assert(Cap:Yl x ev 216=panSem.Word(n2w 0)).
{ refine(Ygbr _ _ _(proj1 Me)_ _ Caller).
- unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact Act.
- unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact(proj1(proj2(proj2(proj1 PreStack)))). }
refine(conj(conj L(conj Record(conj Go(conj Warm(conj AllSlots(eq_trans Zero Cap))))))_).
destruct(YgaC h u x z second ls rt val Mh Origin Entry Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Ydf prior ca q Hp Q)as Equal;subst q.
exists prior,ca;refine(conj Cut(conj BeforeAlloc(conj Hp(conj Align(conj(Room Bound)(conj Limit(conj LocalKey(conj Clear _)))))))).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yac _ _ _ D);reflexivity. }
pose proof(YHT start _ Yz M0 Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Iter Site)))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb6 h Yc1 Yc0 YG).
{ unfold Yb6;rewrite(f_equal globals E:globals h=globals s),<-(f_equal globals Frame:globals d=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(Ygbl h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first Mh ScratchH Origin Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(Ygbp h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak Mh ScratchH Origin Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
refine(conj Allocated(conj(Transfer ca Safe)_)).
pose proof(YgYx s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow(YgYY s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Stack Before After LocalKey(Transfer ca Safe)L Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Warm))as Alive.
split;[exact Alive|].
destruct(YhXS s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Before After Flow WatchPost Alive)as[(v&Lv&Rec&Handles&Reject)|Done].
2:{ enough(ExitCase:exists hit,YguD s bs pl rows n bo arr tx log buf address msg fence first lo(set_var(strlit "sender")val(set_locals(locals x)z))last ev rec ca o hit).
{ destruct ExitCase as([] &Case);[|exact Case].
destruct Case as(q&after&stop&who&Edit&Lq&RecQ&_&_&_&StA&Hi&_&_&_&_&Next&RunA&Last).
pose proof(YhXQ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec _ q after who D(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Iter Site)) (reached_trans _ _ _ _ _ _ Via(reached_trans _ _ _ _ _ _ At Post))Order Before After Layout Fr Gap Mp Lq Edit)as Band.
assert(World:FLOOKUP(globals after)(strlit "ws")=FLOOKUP(globals h)(strlit "ws")).
{ exact(proj2(Yai _ _(proj1 ws_pointer_after_init) (creation_body second)h _ after(proj1 Mh)ltac:(destruct second;reflexivity) (reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Post Next)))). }
assert(OldQ:record_words pre q rec).
{ intros i I;refine(eq_trans _(Rpre i I));apply RecQ;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
pose proof(YhXR start s pre q after ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb Full Saved Clean Layout Stack Up Lq OldQ StA Hi Band(eq_trans World(f_equal(fun g=>FLOOKUP g(strlit "ws"))(f_equal globals E:globals h=globals s)))Packet)as SafeA.
pose proof(Ygg4 after stop ev rec o(path_mapped _ _ _ _ Mp Next)Fr Gap StA Flow RunA)as Refund.
exfalso;exact(YhXO base h t y u _ mid after last second ev rec r bs pl rows n bo arr tx log buf address msg fence first lo rp p Head Edge Damage Mh Run End Me Fr Gap Out Exit StA SafeA World(YxD ev rec after stop last Refund(YLd ev rec stop last Last(proj1(proj1 Refund))))). }
refine(YguE s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last _ ca o D Sys(reached_trans _ _ _ _ _ _ Iter Site) (reached_trans _ _ _ _ _ _ Via(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack _).
refine(YguB s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A OriginKey Mp Fr Gap Before After Flow _).
refine(Ygu9 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Before After Layout Mp Fr Gap Stack Align _).
exact(Ygu7 s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow Done). }
exfalso;refine(NoRefund v Lv _ Reject).
intros i I;refine(eq_trans _(Rpre i I));apply Rec;rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
Qed.
Theorem YhXV(base y origin:S)rp p input ctxt s0 k sys lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ywj start s bs tx msg fence first ->YV1 bs tx msg fence first s ->Yx0 s msg ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->Yf0 base bs pl rows n bo arr tx log buf address msg fence first lo y ->Yyu y rp p ->YKt y p msg ->Launch s ->Yza(s)y(fun op h t r=>(Yyu t rp p/\YKt t p msg/\YY7 h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhF7 origin t pl bs p) /\((op=240/\Ygip bs pl rows n bo arr tx log buf address msg fence first lo s h t false r) \/ (op=245/\Ygip bs pl rows n bo arr tx log buf address msg fence first lo s h t true r))) ->Yza(s)y(fun op h t r=>(Yyu t rp p/\YKt t p msg/\YY7 h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhF7 origin t pl bs p) /\((op=240/\YhXT h t false r) \/ (op=245/\YhXT h t true r))).
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout Full Saved Clean Packet Head Edge Damage Old(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Facts&Ops) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Facts _)End))))))))).
pose proof(Yog bs tx msg fence first s h E Old)as Good.
destruct Ops as[(Op&Sender)|(Op&Sender)];rewrite Op in Path,Run.
- left;split;[exact Op|].
exact(YhXU base y _ h t rp p r false input ctxt s0 k sys lower kb D Sys Iter U P Time Floor Order Before After Layout Full Saved Clean Packet Head Edge Damage Site eq_refl Path E Run End Good Sender).
- right;split;[exact Op|].
exact(YhXU base y _ h t rp p r true input ctxt s0 k sys lower kb D Sys Iter U P Time Floor Order Before After Layout Full Saved Clean Packet Head Edge Damage Site eq_refl Path E Run End Good Sender).
Qed.
End Loss.
End Qc7f.
Module Qc7g.
Import string.
Import mlstring.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QnC Qbki QbwM QbWX QbwN QbnS Qbft QZ Qbbj QDp Qbm7 Qhw QbW QbN QaG Qbz Q4y Qa3 Qio Qsf.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YhXW(start s t:S)ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb:Ywj start s bs tx msg fence first ->YV1 bs tx msg fence first s ->Yx0 s msg ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YaC s ev rec ->YaC t ev rec -> (forall i,i<64 ->(rec+n2w i)%w<>(rec+n2w 32)%w ->Yl t rec i=Yl s rec i) ->YpI s t ev ->YgsM s t bs pl rows n bo arr tx log buf address msg fence first lo kb ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->Yx0 t msg.
Proof.
intros FullHead Read Clear Layout((A&C&_) &_) ((Et&Ct&_) &_)Keep AboveAll Step World Good r p(e1&rec1&tail1& (A1&C1&Sp) &Edge)Loss.
pose proof FullHead as(((e&top&tail&root&stack& ((Act&Cur&_) &_) &N&Spill&_) &Full) &Chain).
pose proof Layout as(ws&item&labels&_&_&Placed&Loc&Prefix&Sep&Rows).
unfold YF in Act,A,Et;rewrite A in Act;injection Act as<-.
rewrite C in Cur;injection Cur as<-.
rewrite Et in A1;injection A1 as<-;rewrite Ct in C1;injection C1 as<-.
assert(Cs:YaH s ev rec tail)by exact(conj A(conj C Spill)).
pose proof(Yqt s t ev rec _ _ Spill(proj1(YqG _ _ _ _ _ N)))as Trans.
assert(V:spill_chain t ev rec((ev,rec)::tail)).
{ apply Trans;intros q([(i&Small& ->)|Above] &Away).
- exact(Keep i ltac:(lia)Away).
- exact(AboveAll q Above). }
pose proof(Ymx t ev rec _ V _ Sp)as Same;injection Same as<-.
destruct(Full ev rec tail Cs)as((_&_& (_&Tf&_) &_) &_).
destruct(YhF8 start s t bs pl rows n bo arr tx log buf address msg fence first lo kb p World Layout FullHead Read Good Clear Loss)as[Change|[Diff|(_&No)]].
- destruct(Step ws item labels Placed Sep Rows Prefix)as(_&End).
exact(Ygy7 s t t ws item pl bs(proj1 Prefix) (proj1 End) (fun _ _ _=>eq_refl)Change).
- destruct(YgWl root stack ev rec tail r p N Edge)as(prev&I&_).
destruct(Ymd _ _ _ _ _ N p prev I)as(Gap0&Fr0).
exact(YhFB s t ev p prev AboveAll Fr0 Gap0(Tf p prev I)Diff).
- apply(No r);exists ev,rec,tail;auto.
Qed.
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
Import QXM Qbly Qblt Qc7g QbwM Qbc0 QbWX Qbft Qbm6 Qbbi QDp Qbm8 Qbm7 Qas QT Qan QaF FrameIterationWork QbT Qah QaE QQ Qa9 Qac Qai QJ QaV Q4y QY QN QG Qay.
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
Local Abbreviation Lost:=(Ygua s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhXX(y origin:S)rp p input ctxt s0 k sys lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ywj start s bs tx msg fence first ->YV1 bs tx msg fence first s ->Yx0 s msg ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->Yza(s)y(fun op h t r=>(Yyu t rp p/\YKt t p msg/\YY7 h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhF7 origin t pl bs p) /\((op=240/\Lost h t false r) \/ (op=245/\Lost h t true r))) ->Yza(s)y(fun op h t r=>(exists v,r=Some(panSem.Return v)) /\(Yyu t rp p/\YKt t p msg/\YY7 h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhF7 origin t pl bs p) /\((op=240/\Lost h t false r) \/ (op=245/\Lost h t true r))).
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
assert(Reject:forall second,reached Yz(Ybj(YaX s)pc)(creation_body second)h ->Lost h t second r ->False).
{ intros second Via L.
destruct(Yguk input ctxt s0 k sys _ s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Time(N.le_trans _ _ _ Time(YaP _ _ _ _ Dispatch))Layout eq_refl Mh Floor Order KeyGap After L(ex_intro _ ex Err))as(ev&rec&Orig&Now&Keep&High&_&Step).
exact(YhXW start s t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb Full Saved Clean Layout Orig Now(fun i I _=>Keep i ltac:(lia))High Step(eq_trans World(f_equal(fun g=>FLOOKUP g(strlit "ws"))(f_equal globals E:globals h=globals s)))Packet rp p Edge Loss). }
destruct Ops as[(Op&L)|(Op&L)];rewrite Op in Path.
- exact(Reject false Path L).
- exact(Reject true Path L).
Qed.
End Loss.
End Qc7h.
Module Qc7i.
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
Import QhU QCT QXM Qbnd QwQ QHh Qblt Qbff QHj Qbwm Qbwo Qbfe QzY QbWX QbgP Qbg7 Qbg6 Qbft QdA Qb3 QbmS QDp Qbm7 Qez Qas QZ QT Qag Qan Qc5 QaF Qaa QbK Qbj QaG Qah QaE QQ Qa9 Qac Qai QJ QaV Qab Qaj Q4y QY QN QG Qay Qae Qba Qar.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YhXY input ctxt s0 k sys d(s h t:S)second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let boot:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let builder:=BuilderKeyBuffer buf in reached QG.entry_call boot main sys ->reached main sys Yz d ->reached Yz d(creation_body second)h ->YB QG.entry_call boot lower ->YA QG.entry_call boot lower ->lower<=clock(snd(evaluate(main,sys))) ->lower<=clock(snd(evaluate(Yz,d))) ->storage_layout boot s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yj d=Yj s ->mapped h ->w2n YG<=w2n bs ->Yal bs tx ->w2n(YD bs)+64<=w2n log ->w2n log+YP<=w2n tx ->Ygua s bs pl rows n bo arr tx log buf address msg fence first lo h t second r -> (exists x,r=Some(panSem.Return x)) ->Ywj boot s bs tx msg fence first ->YV1 bs tx msg fence first s ->Yx0 s msg ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->Yx0 t msg.
Proof.
intros D boot main builder Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret Full Read Clear Packet World.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
destruct(YhFo input ctxt s0 k sys d s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Clock Time Layout Eq M Floor SK HighGap After Loss Ret)as(a&z&last&ev&rec&ca&sender&sp&m&v&Reach&Eval&Back&Mz&Fr&Sep&Room&Cap&Empty&Ez&Cz&Ptr&Cm&Kind&Sc&Sp&Off&Size&Ca&From&Target&Tbl&Sender&K&High&Orig&ActiveA&RoomA&Saved&Above&Commit&LayoutZ).
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YghC Yz d z last m ca ev rec sp v Mz Cm Kind Sc Sp Off Size Ca Ez Cz Reach Eval)as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&Record&SavedMark&_&Output&_&Other&Call&End).
pose proof(YZA input ctxt s0 k lower _ d z D U P Site Reach Time)as Arena.
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yj op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YWX op opened entry m ca ev rec child cr Mop ltac:(change(YZ(Yj op));now rewrite E)ltac:(unfold empty_word;rewrite Ge;exact Empty)Fr ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)Bound BeforeEv ltac:(unfold Yl;rewrite Me;exact Target)Msg Tag Open G C Other)as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yn in Hp;rewrite Ge in Hp.
destruct(YNV bs pl rows n bo arr tx log buf msg fence first z op ca E Tbl K)as(Tp&Kp).
pose proof(YWW op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop(eq_trans(YbJ _ _ _ _ At)(eq_sym(YbJ _ _ _ _ Path))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Sw:Yn9 z entry bs tx msg fence first).
{ destruct Switch as(Preserve&Fields&Links).
split.
- intros owns Rt;exact(Preserve owns(Ya4 z op bs tx msg fence first E owns Rt)).
- split;[|exact Links].
intros i I;rewrite(Fields i I);unfold Yl;now rewrite Me. }
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k d _ z _ D Site Reach(proj1 journal_globals_fixed)).
rewrite(f_equal globals Eq:globals d=globals s).
destruct Layout as(ws&item&L&_&_&_&_&_&_&Seed).
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J0&_);exact J0. }
assert(Sent:Yl entry m 16=panSem.Word sender).
{ unfold Yl;rewrite Upper by(rewrite Yo by lia;lia);exact From. }
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
rewrite Call in TimeE;cbn[snd]in TimeE.
assert(SenderEntry:Yct bs tx msg fence first entry sender).
{ exact(YgL z entry _ _ _ _ _ sender(proj1 Sw)Sender). }
assert(Start:YzI entry child cr m).
{ split;[|exact(conj Order Fresh)].
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(YgiQ input ctxt s0 k lower entry final child cr m out D U P TimeE(reached_trans _ _ _ _ _ _ Site At)Act C Fc Bottom Gap Link Start Call)as(Active&Continuation&Watch&Extra&ChildMsg).
pose proof(eq_trans(f_equal(@Yx _)Back:Yx t=Yx last)End)as Exit.
pose proof(f_equal fst Exit:memory t=memory final)as Memory.
assert(AboveChild:forall a,w2n m<=w2n a ->memory t a=memory z a).
{ intros q I;rewrite Memory,Watch;[exact(Upper q I)|].
split;[right;lia|].
intro Same;subst q;rewrite Yo in I by lia;lia. }
assert(Live:Yjk t cr ev rec(n2w 2)m).
{ assert(Q:forall i,i<64 ->i<>32 ->Yl t cr i=Yl entry cr i).
{ intros i Small Diff;unfold Yl;rewrite Memory;apply Watch.
split;[left;exists i;auto|].
intro Bad;apply(f_equal(@w2n 64))in Bad;rewrite !Yo in Bad by(pose proof(w2n_lt child);lia);lia. }
pose proof(Q 0 ltac:(lia)ltac:(lia))as Base;unfold Yl in Base;rewrite !(proj1 WORD_ADD_0)in Base.
unfold Yjk;rewrite Base,!Q by lia;exact Record. }
refine(YhFq boot s a z t ev rec child cr m bs pl rows n bo arr tx log buf address msg fence first lo kb Full Read Clear Layout Orig Saved Above Commit _ _ _ Live LayoutZ _ World Packet).
- intros q I;rewrite AboveChild by lia;apply High;lia.
- unfold YF;rewrite(f_equal snd Exit:globals t=globals final);exact Active.
- rewrite(f_equal snd Exit:globals t=globals final);exact Continuation.
- intros ws item Cache Work PL Top.
destruct Cache as(hp0&_&_&_&Low&Name&_).
assert(M0:mapped boot)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(EntryName:FLOOKUP(globals entry)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yai _ _(proj1 ws_pointer_after_init)Yz d _ _(proj1(path_mapped _ _ _ _ M0 Site))eq_refl At)).
rewrite(f_equal globals Eq:globals d=globals s);exact Name. }
assert(Initial:Yr8 z entry ws bs).
{ intros q I Jq;apply Lower.
pose proof(proj1 Tbl)as(hp1&old&fresh&warm&_&_&Lim&BT&TF&FM&MF&FH&_).
change(w2n hp1<=scratchStart)in Lim;lia. }
pose proof(creation_child_band z bs pl rows n bo arr tx log builder msg fence first ws sys input ctxt s0 k lower entry final child cr m sender ca out D U P Sys(reached_trans _ _ _ _ _ _ Dispatch At)ltac:(unfold sourceBase in Low;lia)Top Work(proj1 Work)EntryName Initial Call TimeE(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor)Act C Fc Bottom Gap Link Order Fresh(conj Te Sw)Journal Sent To SenderEntry Ke)as(_&Band).
intros q I H;rewrite Memory;exact(Band q I H).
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
Import QXM Qc7i Qblt Qc7g QbwM Qbc0 QbWX Qbft Qbm6 Qbbi QDp Qbm8 Qbm7 Qas QT Qan QaF FrameIterationWork QbT Qah QaE QQ Qa9 Qac Qai QJ QaV Q4y QY QN QG Qay.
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
Local Abbreviation Lost:=(Ygua s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YhXZ(y origin:S)rp p input ctxt s0 k sys lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yal bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->w2n(YD bs)+64<=w2n log ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ywj start s bs tx msg fence first ->YV1 bs tx msg fence first s ->Yx0 s msg ->YfY s bs pl rows n bo arr tx log buf address msg fence first lo ->Yza(s)y(fun op h t r=>(exists v,r=Some(panSem.Return v)) /\(Yyu t rp p/\YKt t p msg/\YY7 h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhF7 origin t pl bs p) /\((op=240/\Lost h t false r) \/ (op=245/\Lost h t true r))) ->False.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After KeyGap Layout Full Saved Clean Packet(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Returned&Facts&Ops) &End).
pose proof(reached_trans _ _ _ _ _ _ Iter Site)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Dispatch Path))as Handler.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Handler)as Mh.
destruct Facts as(Edge&Loss&_&World&_).
assert(Reject:forall second,reached Yz(Ybj(YaX s)pc)(creation_body second)h ->Lost h t second r ->False).
{ intros second Via L.
exact(YhXY input ctxt s0 k sys _ s h t second r lower kb bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch Via U P Time(N.le_trans _ _ _ Time(YaP _ _ _ _ Dispatch))Layout eq_refl Mh Floor Order KeyGap After L Returned Full Saved Clean Packet(eq_trans World(f_equal(fun g=>FLOOKUP g(strlit "ws"))(f_equal globals E:globals h=globals s)))rp p Edge Loss). }
destruct Ops as[(Op&L)|(Op&L)];rewrite Op in Path.
- exact(Reject false Path L).
- exact(Reject true Path L).
Qed.
End Loss.
End Qc7j.
Module Qc7k.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbc5 QB4 QXM QbwM Qbc0 QbgF Qbfz Qbfu Qbft Qbm6 Qbbi QDp Qbm8 Qbm7 QbwQ QRA Qky QaF FrameIterationWork QbK QaG QQ Qbd Qac QJ Qab Qaj Q4y QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi dispatcher.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import lemmas.
Section Loss.
Context(start s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N)(kb:word 64).
Local Abbreviation Ready:=(Yghz bs pl rows n bo arr tx log buf address msg fence first lo).
Hypotheses(Full:Ywj start s bs tx msg fence first) (Read:YV1 bs tx msg fence first s) (Clear:Yx0 s msg) (Layout:storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb).
Lemma YhXa h pre second:Ready s h pre second ->forall t,Yj t=Yj pre ->Yx0 t msg.
Proof.
intros(ev&rec&_&_&St&Stack&_&_&Ok&_&_&_& (tail&root&stack&_&_&hp&_&_&_&_&_&Up&_) &_)t F.
exact(YhFG start s pre t ev rec bs pl rows n bo arr tx log buf address msg fence first lo kb Full Read Clear Layout St Stack Up Ok(eq_sym(f_equal(@Yx _)F)) (f_equal memaddrs F) (f_equal be F)).
Qed.
Lemma YhXb(h t:S)second r rp p:mapped h ->Yyu t rp p ->YKt t p msg ->Ygij bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->Ygip bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros M Edge Bad(pre&u&ls&rt&mid&Exec&_&Path&Entry&Site&Out&Setup).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YAD _ _ _ _ _ Path)as(z&E&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as<-.
change(Yj pre=Yj en)in Eq.
pose proof Setup as(ev&rec&Fr&_&_& ((Ev&_&Emp&_) &_) &_&_&_&Good&_&_& (tail&root&stack&_&_&hp&_&_&Room&Cap&_) &_).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(Yog bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(YbU,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yj t=Yj mid))as(o&Body&Flow&Throw).
{ destruct(YgY6 en mid o Me Flow Body)as[(Back&ex&Fail)|Run].
- exfalso;pose proof(eq_trans Eq(eq_sym(eq_trans(Throw ex Fail)Back)))as F.
pose proof(YhXa h pre second Setup)as Clean.
exact(Clean t(eq_sym F)rp p Edge Bad).
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YF in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(Ygio en mid ev msg bs tx fence first o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
Lemma YhXc d h t second r rp p:Ygi0 bs pl rows n bo arr tx log buf address msg fence first lo s ->reached YR s Yz d ->Yj d=Yj s ->reached Yz d(creation_body second)h ->Yj h=Yj s ->mapped h ->creation_trace h t second r ->Yyu t rp p ->YKt t p msg ->Ygip bs pl rows n bo arr tx log buf address msg fence first lo s h t second r.
Proof.
intros Setup Site Frame Hit E M[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Origin&Enter&Root&Outcome)]Edge Loss.
- exfalso;exact(YhXa h t second(Setup _ second _ _ _ Site Frame Hit E Early eq_refl)t eq_refl rp p Edge Loss).
- apply(YhXb h t second r rp p M Edge Loss).
exists pre,u,ls,rt,mid.
exact(conj Exec(conj Data(conj Origin(conj Enter(conj Root(conj Outcome(Setup _ second _ _ _ Site Frame Hit E Exec Logic.I))))))).
Qed.
Lemma YhXd(origin y:S)rp p:mapped s ->Ygi0 bs pl rows n bo arr tx log buf address msg fence first lo s ->Yza(s)y(fun op h t r=>(Yyu t rp p/\YKt t p msg/\YY7 h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhF7 origin t pl bs p) /\(op=240 \/op=245)) ->Yza(s)y(fun op h t r=>(Yyu t rp p/\YKt t p msg/\YY7 h t pl bs msg rp p/\ FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals h)(strlit "ws") /\YhF7 origin t pl bs p) /\((op=240/\Ygip bs pl rows n bo arr tx log buf address msg fence first lo s h t false r) \/ (op=245/\Ygip bs pl rows n bo arr tx log buf address msg fence first lo s h t true r))).
Proof.
intros M Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Facts&Ops) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Facts _)End))))))))).
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite E;exact M).
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v&Eq&_)|(ex&z&q&Eq&_)];[left;now exists v|right;now exists ex]. }
destruct Facts as(Edge&Loss&_).
destruct Ops as[Op|Op];rewrite Op in Path,Run.
- left;split;[exact Op|].
exact(YhXc _ h t false r rp p Setup Site eq_refl Path E Mh(YRy h t false r Mh Flow Run)Edge Loss).
- right;split;[exact Op|].
exact(YhXc _ h t true r rp p Setup Site eq_refl Path E Mh(YRy h t true r Mh Flow Run)Edge Loss).
Qed.
End Loss.
End Qc7k.
Module Qc7l.
Import Qno.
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
Import Qbm5 Qc6y Qbgc Qbbo Qbgb Qc6w QbWX QzT Qui QDp QZ Qcu FrameIterationWork Qa4 QaE Qbq QaR QQ QJ QN.
Import Qc72 QbJ Qc74 QU QP8 Qab QbWY Qc71 QsL Qbfu Qbft Qbbi QbmF QbRb QnK QbxA QbRf QzF QbmE Qas QbbW QbWW Qc75 QbxR Qck QaG Qc76 Qbm6 Qbm7 QgI Qbm8 Qc77 Qbbn Qac QaH QY QG QbiR Qb6 Qcm Qaz Qap Qbml Qc78 QbiV Qgu Qar QYJ Qc79 QbiW Qan Qep QT Qbmh Qbie Qai Qay Qc7A Qc7B Qbii Qc7C Qbik Qd3 Qaw Qc7D Qbim Qc7E Qbin QbRv QmI QbWT Qbir Qc7F Qbiq QbbM Qbmi QbY1 Qbc0 QbwM Qbmj QbmM Qc7H Qc7I Qc7K Qa9 Qc7S QdA Qc6x Qc7T.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qk5 Qc7U Qc7W Qc7X Qc7Y Qc7Z Q4y Qbmh Qc7f Qc7h Qc7j Qc7k Qbfz QbgF QPc Qgv.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Cleanup.
Context(start head:S)(bs pl rows n bo arr tx log buf cell dir msg fence first:word 64)(floor:N)(packet stop address kb:word 64).
Local Abbreviation G:=(Ybz head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop).
Local Abbreviation lo:=(w2n packet+96).
Local Abbreviation Layout:=(fun x=>storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb).
Local Abbreviation Good:=(fun x:S=>YfY x bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Boundary:=(YBM bs pl rows n bo arr tx log buf address msg fence first lo start).
Local Abbreviation body:=(Qcu.finish_body).
Local Abbreviation Valid:=(fun x:S=>Layout x/\G x/\Good x/\Boundary x/\ Ye2 bs tx msg fence first x/\YZ x/\Yln x/\FLOOKUP(globals x)Yeu=Some(ValWord kb)).
Lemma YhXe traceCut input ctxt s0 k sys lower:let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n(YD bs)+64<=w2n log ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start driver head ->mapped head ->mapped start ->Yif start pl ->w2n pl+64<=w2n bs ->w2n YG<=w2n pl ->w2n kb+128<=w2n pl ->Ybd start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yal bs tx ->lo<=w2n stop ->0<traceCut ->(exists depth,YAo 1 head=Some depth) -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->traceCut<clock x ->Valid x) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->traceCut<clock x ->Yx0 x msg.
Proof.
intros main Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Positive(depth&Meter)Prior Pl Bo Fit Before After Low Addr x Trace On Strict.
apply NNPP;intro Fail.
destruct(YgvJ head msg traceCut Valid depth Meter Prior x Trace On ltac:(lia)Fail)as(a&b&r&p0&P&O&I&N&Lt&Rest).
destruct Rest as(Va&Vb&Clear&Edge&Loss).
pose proof Va as(La&Ga&GoodA& (Sep&Bank&Joint) &Ready&Arena&Fuel&Key).
pose proof(proj1(proj2(proj2 Ready)))as Read.
pose proof(proj2(proj1(proj2 Ga)))as Fields.
pose proof(proj1 Sep)as ReservedHead.
pose proof(YgvL start a b r p0 bs pl tx msg fence first ReservedHead Read Clear Loss)as Writer.
destruct(YaB YE YR(dec_clock a))as(j&W).
destruct(Yfe a O)as(w&Enter&Pos&Cl).
pose proof(reached_trans _ _ _ _ _ _ Seen(Ycl head a P))as Loop.
assert(AtA:reached QG.entry_call start YR(dec_clock a))by exact(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl)).
pose proof(path_mapped _ _ _ _ Mh(Ycl head a P))as Ma.
rewrite Start in AtA,ReservedHead,La,Sep,Bank,Mstart,Digits,Sys,Unpaired,Pairs,Nib.
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head a P))as Sub.
pose proof(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))as MainIter.
enough(Pending:Yr6(dec_clock a)b j YgpN).
{ destruct(YgpS _ _ _ Pending)as[Finish|Launch].
- exfalso;pose proof(QbY1.continuing_cleanup(dec_clock a)b j Ma I N Finish)as Clean.
assert(NoCache:~cache_step a b pl bs msg).
{ intro Keep.
pose proof(proj1(proj2(proj2(proj2 Vb))))as PostB.
unfold Boundary in PostB;rewrite Start in PostB.
exact(YhWv input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb D Mstart(Yac guestAst _ s0 D)Sys MainIter Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib(Yka input ctxt s0 k sys driver head D Sys Path)OrderK Fit Low Addr Pl Bo Ga La(conj Sep(conj Bank Joint))PostB Ready Clear Clean Keep r p0 Edge Loss). }
apply(YhWu input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address kb D Mstart(Yac guestAst _ s0 D)Sys MainIter Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib(Yka input ctxt s0 k sys driver head D Sys Path)OrderK Fit Low Addr Pl Bo Ga La(conj Sep(conj Bank Joint))Ready GoodA r p0).
refine(YhWt start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb a b r p0 Ma Ga(proj1 Va) (proj1 Vb)GoodA(proj1(proj2(proj2(proj2 Va))))Ready Fit Before After Low Addr ltac:(lia)Pl Bo I NoCache _).
exact(YgwT start(dec_clock a)b bs pl rows n bo arr tx log buf address msg fence first lo r p0 Ma Clean(proj1(proj1(proj2(proj2(proj2 Vb)))))Edge Loss).
- pose proof(YhF9 start a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 Ma Launch(proj1(proj1(proj2(proj2(proj2 Vb))))) (proj1(proj1(proj1(proj2(proj2(proj2 Va))))))Read(proj1 Va)GoodA Clear Edge Loss)as Class.
pose proof(YhXB bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia)KeyGap Before After Arena La Sep Bank Joint Fields(Yog bs tx msg fence first a(dec_clock a)eq_refl Ready) (proj1(proj1 GoodA))Clear)as Setup.
pose proof(YhXH bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia)KeyGap Before After Arena La Sep Bank Joint Fields(Yog bs tx msg fence first a(dec_clock a)eq_refl Ready)Clear)as Paid.
assert(ArenasAt:forall site,reached YR(dec_clock a)Ybl site ->YZ site).
{ intros site SiteR.
pose proof(reached_trans _ _ _ _ _ _ MainIter SiteR)as AtSite.
refine(Ywc input ctxt s0 k lower site D Unpaired Pairs(reached_trans _ _ _ _ _ _ Sys AtSite)_).
exact(N.le_trans _ _ _ TimeSys(Yxf _ _ _ _ AtSite)). }
pose proof(Ygi1 bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia)KeyGap Before After Arena La Sep Bank Joint Fields(Yog bs tx msg fence first a(dec_clock a)eq_refl Ready) (proj1(proj1 GoodA)))as Creation.
pose proof(Yog bs tx msg fence first a(dec_clock a)eq_refl Ready)as TickReady.
pose proof(YfWb(set_clock k s0)a _ _ _ _ _(proj1 Sep))as TickHead.
pose proof(YjO _ a(dec_clock a)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl La)as TickLayout.
assert(TickClear:Yx0(dec_clock a)msg).
{ intros rp par E0 BadEdge;exact(Clear rp par(YgwL(dec_clock a)a rp par eq_refl E0)BadEdge). }
refine(YhXZ(dec_clock a)bs pl rows n bo arr tx log buf address msg fence first lo b a r p0 input ctxt s0 k sys lower kb D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)OrderK Before After KeyGap TickLayout TickHead(proj1(proj2(proj2 TickReady)))TickClear(Ywx bs pl rows n bo arr tx log buf address msg fence first lo a(dec_clock a)eq_refl GoodA)_).
refine(YhXX(dec_clock a)bs pl rows n bo arr tx log buf address msg fence first lo b a r p0 input ctxt s0 k sys lower kb D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)OrderK Before After KeyGap TickLayout TickHead(proj1(proj2(proj2 TickReady)))TickClear(Ywx bs pl rows n bo arr tx log buf address msg fence first lo a(dec_clock a)eq_refl GoodA)_).
refine(YhXV(dec_clock a)bs pl rows n bo arr tx log buf address msg fence first lo start b a r p0 input ctxt s0 k sys lower kb D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)OrderK Before After TickLayout TickHead(proj1(proj2(proj2 TickReady)))TickClear(Ywx bs pl rows n bo arr tx log buf address msg fence first lo a(dec_clock a)eq_refl GoodA) (proj1(proj1(proj2(proj2(proj2 Vb)))))Edge Loss TickReady _).
refine(YhXd(set_clock k s0) (dec_clock a)bs pl rows n bo arr tx log buf address msg fence first lo kb TickHead(proj1(proj2(proj2 TickReady)))TickClear TickLayout a b r p0 Ma Creation _).
refine(YhXM bs pl rows n bo arr tx log buf address msg fence first lo b r p0 input ctxt s0 k sys lower a kb D Unpaired Pairs Sys MainIter TimeSys ltac:(lia)KeyGap Before After Arena La Sep Bank Joint Fields(Yog bs tx msg fence first a(dec_clock a)eq_refl Ready)ArenasAt _).
refine(YhXK start a b bs pl rows n bo arr tx log buf address msg fence first lo r p0 Ma(proj1(proj1(proj2(proj2(proj2 Vb)))))ArenasAt Paid(conj Edge Loss)_).
exact(YhXF start a b bs pl rows n bo arr tx log buf address msg fence first lo r p0 Ma(proj1(proj1(proj2(proj2(proj2 Vb)))))ArenasAt Setup(conj Edge Loss)Class). }
refine(YhWq input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Sys MainIter Unpaired Pairs TimeSys ltac:(lia) (Yog bs tx msg fence first a(dec_clock a)eq_refl Ready) (proj1(proj2 Ga)) (Ywx bs pl rows n bo arr tx log buf address msg fence first lo a(dec_clock a)eq_refl GoodA)Before After(YjO _ a(dec_clock a)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl La) (proj2(proj2(proj1(proj2(proj2(proj2 Vb)))))) (YXv(set_clock k s0)bs pl rows n bo arr tx log buf address msg fence first lo a Sep) (Yt9 _ a(dec_clock a)eq_refl ltac:(change(clock a-1<=clock a);lia)Bank)Joint Edge Writer _).
refine(YhWo(set_clock k s0)a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j Mstart AtA Arena GoodA La Before After Sep Bank Fuel Edge Writer _).
refine(YhWn input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p0 j D Mstart(Yac guestAst _ s0 D)Unpaired Pairs Sys MainIter TimeSys Sep Bank Fuel Joint SP Nib(Yka input ctxt s0 k sys driver head D Sys Path) (ex_intro _ driver Path)PL Before After OutOrder BA Limit KeyGap Kpl Ga Key Addr ltac:(lia)Len GoodA Ready La Edge Writer _).
refine(YhWj input ctxt s0 k lower sys head a b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address lo kb r p0 j D Mstart(Yac guestAst _ s0 D)Unpaired Pairs Sys MainIter TimeSys Sep Bank Fuel Joint SP Nib PL Before After ltac:(lia)BA ltac:(lia)KeyGap Kpl Ga Key Ready La Edge Writer _).
refine(YhWh input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Sys MainIter Unpaired Pairs TimeSys ltac:(lia)Fields Before After La Sep Bank Joint Ready Edge Writer _).
refine(YhWf input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Sys MainIter Unpaired Pairs TimeSys Before After Fields Key Kpl PL La Sep Bank Joint Fuel Edge Writer _).
refine(YgwO input ctxt s0 k sys lower a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Sys(reached_child _ _ _ _ _ _ Sub(while_body_run _ _ _ w Enter Pos Cl))Unpaired Pairs TimeSys ltac:(lia)Before After KeyGap Sep Bank Joint La Fuel Edge Writer _).
refine(YhWd input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Mstart Ma AtA Arena Fuel SP PL Sep Bank La Edge Writer _).
refine(YhWc input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Ma AtA Key Arena Before After PL Sep Bank La Edge Writer _).
refine(Ygwc input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D Mstart Ma AtA Digits PL ReservedHead La Edge Writer _).
exact(YhWb input ctxt s0 k a b bs pl rows n bo arr tx log buf address msg fence first lo kb r p0 j D AtA(path_mapped _ _ _ _ Mh(Ycl head a P))ReservedHead La I W Edge Writer).
Qed.
Lemma YhXf cut traceCut input ctxt s0 k sys lower:let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys driver head ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n(YD bs)+64<=w2n log ->evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->start=set_clock k s0 ->reached QG.entry_call start driver head ->mapped head ->mapped start ->Yif start pl ->w2n pl+64<=w2n bs ->w2n YG<=w2n pl ->w2n kb+128<=w2n pl ->Ybd start pl ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n log+YP<=floor ->Yal bs tx ->lo<=w2n stop ->0<traceCut ->cut<=traceCut ->(exists depth,YAo 1 head=Some depth) -> (forall x,Qbq.driver_prefix head x ->Yan Yar x=true ->traceCut<clock x ->Valid x) ->w2n pl+64<=w2n fence ->w2n bo+72<=w2n fence ->w2n msg+176<=w2n packet ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->88<=w2n log ->w2n tx+72<=w2n address ->YhWL start head bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop address kb traceCut ->False.
Proof.
intros main Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Positive BoundCut(depth&Meter)Prior Pl Bo Fit Before After Low Addr(x&y&en&z&result&Trace&On&Iter&Next&Bound&Cy&Gy&By&Bad&Cx&Gx&Old&Bx&At&M&Ge&Ce&H&R&Run&Time&Lost&Flow&ReturnFrame&View&Cache&child&rec&parent&prev&kind&message&rest&Chain&Link&Nk&Ahead&Cur&Tag&Parked&Calls&Target&ParentLive&Entry&ParentReady&Rows).
assert(ArmLoss:(forall u last,reached body en Yeo u ->Ya u(strlit "child")child ->Ya u(strlit "kind")(n2w 2) ->evaluate(Yeo,u)=(Some result,last) ->Yj last=Yj z ->YJv en u parent prev bs tx msg fence first ->YhWT bs pl rows n bo arr tx log buf msg fence first packet address en u child parent prev)).
{ intros u last Visit Ch Kind Dispatch End(Ev&Rc&_).
pose proof(path_mapped _ _ _ _ M Visit)as Mu.
assert(NotGood:~Good last).
{ intro Ok;apply Lost;exact(Ywx bs pl rows n bo arr tx log buf address msg fence first lo last z(eq_sym End)Ok). }
destruct(Yfe x On)as(w&Enter&Pos&Cl).
pose proof(reached_trans _ _ _ _ _ _ Seen(Ycl head x Trace))as Loop.
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as BodyAt.
pose proof(reached_trans _ _ _ _ _ _ BodyAt(reached_trans _ _ _ _ _ _ At Visit))as Site.
rewrite Start in Site.
destruct(YeV input ctxt s0 k _ _ u(strlit "evm_empty")D Site(or_introl eq_refl))as(empty&Empty).
refine(YhWU start bs pl rows n bo arr tx log buf msg fence first packet address en u last result parent prev child empty Mu Ev Rc Kind Ch Empty Visit Before After Flow Dispatch NotGood _ _).
- intros rv E;exists y;exact(conj By(eq_trans(ReturnFrame rv E)(eq_sym End))).
- destruct(Yb6i u last _(proj1 Mu)Dispatch)as(Evr&Cvr).
refine(YhH7 last z parent prev _(View parent prev _ _)).
+intros;rewrite(f_equal memory End:memory last=memory z);reflexivity.
+unfold YF;rewrite<-(f_equal globals End:globals last=globals z),Evr;exact Ev.
+rewrite<-(f_equal globals End:globals last=globals z),Cvr;exact Rc. }
assert(Safe:Yx0 x msg).
{ pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock y<=clock x-1)in Le.
exact(YhXe traceCut input ctxt s0 k sys lower Sys Path Unpaired Pairs TimeSys KeyGap D Start Seen Mh Mstart Digits PL SP Kpl Nib OutOrder BA Limit OrderK Len Positive(ex_intro _ depth Meter)Prior Pl Bo Fit Before After Low Addr x Trace On ltac:(lia)). }
destruct(classic(kind=n2w 2))as[->|Other].
- pose proof(evaluate_clock _ _ _ _ Iter)as Le;change(clock y<=clock x-1)in Le.
destruct(Prior x Trace On ltac:(lia))as(_&_&_&_&Ready&_).
assert(Matched:Yl x child 112=panSem.Word message).
{ apply NNPP;intro Mismatch;apply(YgX1 x(proj2(proj2(proj2 Ready)))).
exists child,rec,parent,prev,message,rest;auto. }
assert(Live:YhL bs pl rows n bo arr tx log buf address msg fence first lo en).
{ destruct Ce as(ws&item&L&_&_&_&_&_&_&prior& (rn&Data) &Base).
exists prior;split;[now exists rn,L|exact Base]. }
destruct(Yfe x On)as(w&Enter&Pos&Cl).
pose proof(reached_trans _ _ _ _ _ _ Path(Ycl head x Trace))as Loop.
pose proof(reached_child _ _ _ _ _ _ Loop(while_body_run _ _ _ w Enter Pos Cl))as BodyAt.
pose proof Bx as OldBoundary.
rewrite Start in Sys,Mstart,Unpaired,Pairs,Nib,Bx.
refine(YhX8 start x rest kb head en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result Pl Bo OldBoundary H Safe Cache Parked Target Ge Live Fit Before After Low Addr Ce ParentLive M ArmLoss _ _).
{ intros sn mid Frame Pre Ret.
destruct(YhWN x en(set_clock k s0)bs tx msg fence first child rec parent prev message rest(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Target)as(LocS&MatchS&ExS).
rewrite Start in Ce.
exact(YhX9 kb input ctxt s0 k lower sys head x en sn mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message rest D Mstart(Yac guestAst _ s0 D)Sys(reached_trans _ _ _ _ _ _ BodyAt At)Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib(Yka input ctxt s0 k sys driver head D Sys Path)OrderK LocS MatchS ExS Parked Target Frame Pre Ge Live Ret Ce). }
exact(YhWP input ctxt s0 k lower sys head x en z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first address child rec parent prev message result rest D Mstart(Yac guestAst _ s0 D)Sys(reached_trans _ _ _ _ _ _ BodyAt At)Unpaired Pairs TimeSys PL Before After OutOrder BA Limit SP Nib(Yka input ctxt s0 k sys driver head D Sys Path)OrderK(proj1(proj2 Bx))H Calls R(proj1 Ready child(proj1 Chain))Matched Parked Target M Ge Live Fit Low Addr Flow Run).
- exfalso.
destruct(YgvZ start bs pl rows n bo arr tx log buf msg fence first packet address x en child rec _ parent prev kind message Bx H Chain Link)as(Act&LinkEn).
assert(Ok:result<>Error)by(destruct Flow as[(v& ->)|(v& ->)];discriminate).
destruct(Yg8Z en z child rec parent prev kind message result Ok Cur Act LinkEn Other Run)as(u&last&Site&Ev&Rc&Ch&K&Ms&Frame&Dispatch&End&Code&Dom&Mark&MemMark&Off&Size&_).
assert(Mu:mapped u)by(unfold mapped;rewrite Code,Dom;exact M).
assert(BadLast:~Good last)by(intro Yes;apply Lost;exact(Ywx bs pl rows n bo arr tx log buf address msg fence first lo last z(eq_sym End)Yes)).
pose proof(switch_packet_live en u parent prev bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first lo Frame Before After ParentLive)as LiveU.
pose proof(YhWY en u child rec parent prev kind message bs pl rows n bo arr tx log buf address msg fence first lo(Entry Other)Cur LinkEn Act Ev Frame LiveU)as Active.
assert(Vlast:return_view last parent prev).
{ destruct(Yb6i u last _(proj1 Mu)Dispatch)as(Evr&Cvr).
refine(YhH7 last z parent prev _(View parent prev _ _)).
- intros;rewrite(f_equal memory End:memory last=memory z);reflexivity.
- unfold YF;rewrite<-(f_equal globals End:globals last=globals z),Evr;exact Ev.
- rewrite<-(f_equal globals End:globals last=globals z),Cvr;exact Rc. }
destruct(YhWX start bs pl rows n bo arr tx log buf msg fence first packet address en u last result parent prev kind Mu Ev Rc K Other Site Before After Flow Dispatch BadLast(fun rv E=>ex_intro _ y(conj By(eq_trans(ReturnFrame rv E)(eq_sym End))))Vlast)as(p&v&o&Which&ArmSite&Arm&OkArm&Fail).
destruct Fail as[(BadArm&ViewArm)|(-> &Range)].
{
destruct(YhWa bs pl rows n bo arr tx log buf address msg fence first lo start head x en u v child rec parent prev kind message rest p o cell dir floor packet stop kb Bx Chain H Before After M Ge(Entry Other)Act Cur LinkEn Ahead Pl Bo Frame Ch Which Arm OkArm ViewArm Ce Active BadArm Cache)as(Damage&_).
refine(Safe rec parent _ Damage).
exists child,rec,((parent,prev)::rest);split;[exact Chain|now left]. }
apply Range.
exact(YhGX head en u v child rec parent prev kind message p bs pl rows n bo arr tx log buf cell dir msg fence first floor packet stop M Ge(Entry Other)Act Cur LinkEn Ahead Pl Bo Frame Ch Off Size Which Arm).
Qed.
End Cleanup.
End Qc7l.
