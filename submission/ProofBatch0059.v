From Candidate Require Import ProofBatch0000 ProofBatch0002 ProofBatch0003 ProofBatch0007 ProofBatch0012 ProofBatch0006 ProofBatch0005 ProofBatch0009 ProofBatch0004 ProofBatch0001 ProofBatch0010 ProofBatch0018 ProofBatch0011 ProofBatch0021 ProofBatch0023 ProofBatch0057 ProofBatch0025 ProofBatch0034 ProofBatch0046 ProofBatch0045 ProofBatch0013 ProofBatch0058 ProofBatch0032 ProofBatch0022 ProofBatch0054 ProofBatch0008 ProofBatch0035 ProofBatch0037 ProofBatch0055 ProofBatch0014 ProofBatch0036 ProofBatch0024 ProofBatch0043 ProofBatch0056 ProofBatch0047 ProofBatch0030 ProofBatch0026 ProofBatch0040 ProofBatch0039 ProofBatch0028 ProofBatch0038 ProofBatch0029 ProofBatch0020 ProofBatch0052 ProofBatch0053 ProofBatch0049 ProofBatch0044 ProofBatch0041 ProofBatch0031 ProofBatch0033 ProofBatch0042 ProofBatch0051 ProofBatch0027 ProofBatch0019 ProofBatch0017 ProofBatch0015 ProofBatch0050.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.combin Require combin.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
Module Qsr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk QFf Qv9 QQ Qau Qad.
Import Parameters.
Import QWv.
Import list.
Import alist.
Import Q8a Qad QA2 Qak Qbj Qpb QaY Qv9 Qax QBd QAL QJ Qaa Qao Qdu Qag QY QaO Qbt Qam QbI QbX.
Open Scope N_scope.
Import combin.
Import Qhv Qay QcA.
Local Opaque evaluate Yh.
 
Lemma YdJH(a:word 64)w dm m m':mem_stores a[w]dm m=Some m' ->m' a=w.
Proof.
cbn[mem_stores];unfold mem_store;destruct(classical_dec _);intro H;[|discriminate H].
injection H as<-;rewrite APPLY_UPDATE_THM;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity].
Qed.
Example mz_closed:forallb(Qag.entry_ok(strlit "frame_mem_ptr")(fun _=>false))(functions guestAst)=true/\
forallb(Qag.entry_ok(strlit "scratch_ptr")(fun _=>false))(functions guestAst)=true/\
keeps_key(strlit "frame_mem_ptr")(fun _=>false)(Yi guestFn_memzero)=true/\keeps_key(strlit "scratch_ptr")(fun _=>false)(Yi guestFn_memzero)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Theorem YdJI {F}(s4 s9:state 64 F)ev mem cap nl len x fp sp:code s4=Yh ->FLOOKUP(globals s4)(strlit "ev")=Some(ValWord ev) ->Yj s4 ev 24=panSem.Word mem ->Yj s4 ev 40=panSem.Word cap ->FLOOKUP(globals s4)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s4)(strlit "scratch_ptr")=Some(ValWord sp) ->Ya s4(strlit "cap")cap ->Ya s4(strlit "len")len ->Ya s4(strlit "nlen")nl ->Ya s4(strlit "expand_by")x ->w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n sp+64<=w2n ev ->w2n ev<1099511627776 ->w2n nl<1099511627776 ->w2n cap<1099511627776 ->evaluate(If(Cmp asm.Lower(lv "cap")(lv "nlen"))YdIU panLang.Skip,s4)=(None,s9) ->exists cap9 fp9,FLOOKUP(globals s9)(strlit "ev")=Some(ValWord ev) /\Yj s9 ev 24=panSem.Word mem/\Yj s9 ev 40=panSem.Word cap9/\
FLOOKUP(globals s9)(strlit "frame_mem_ptr")=Some(ValWord fp9) /\FLOOKUP(globals s9)(strlit "scratch_ptr")=Some(ValWord sp) /\
Ya s9(strlit "len")len/\Ya s9(strlit "nlen")nl/\Ya s9(strlit "expand_by")x/\code s9=Yh/\
w2n mem+w2n cap9<=w2n fp9/\w2n fp9<=w2n sp/\w2n nl<=w2n cap9.
Proof.
intros C Ev M24 M40 Fp Sp Hcap0 Hlen0 Hnl0 Hx0 Lm Lf Hev Bev Bnl Bc E9.
rewrite evaluate_eqn in E9;cbn[evaluate_body]in E9.
destruct(eval s4 _)as[[[w]| |]|]eqn:G;try discriminate E9.
destruct(YdIg _ _ _ _ G)as(c1&nl1&Cv&Nv&Lt&Ge).
pose proof(lv_eq _ _ _ c1 Hcap0 Cv)as ->;pose proof(lv_eq _ _ _ nl1 Hnl0 Nv)as ->.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E9.
{ rewrite evaluate_eqn in E9;cbn[evaluate_body]in E9;injection E9 as<-.
apply bool_decide_spec in Z;specialize(Ge Z).
exists cap,fp;repeat split;assumption. }
assert(Wn0:w<>n2w 0)by(intro W0;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z).
specialize(Lt Wn0).
assert(W2:w2n(cap*n2w 2)%w=w2n cap*2).
{ unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 2:word 64))with 2;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
unfold YdIU in E9;rewrite evaluate_eqn in E9;cbn[evaluate_body]in E9.
destruct(eval s4(Panop Mul[lv "cap";panLang.Const(n2w 2)]))as[v5|]eqn:V5;[|discriminate E9].
destruct(mul_inputs _ _ _ _ V5)as(c2&Cv2& ->).
pose proof(lv_eq _ _ _ c2 Hcap0 Cv2)as ->.
destruct(bool_decide _)in E9;[|discriminate E9].
destruct(evaluate(Seq _ YdIT,_))as[o t]eqn:B in E9;injection E9 as Ho He9;subst o.
set(e5:=set_locals(locals s4|+ (strlit "ncap",ValWord(cap*n2w 2)%w))s4)in B.
assert(H5:Ya e5(strlit "ncap")(cap*n2w 2)%w)by(exact(YdIb s4(strlit "ncap")(cap*n2w 2)%w)).
assert(Hc5:Ya e5(strlit "cap")cap)by(apply(YdIa s4(strlit "ncap")(ValWord(cap*n2w 2)%w));[exact Hcap0|discriminate]).
assert(Hl5:Ya e5(strlit "len")len)by(apply(YdIa s4(strlit "ncap")(ValWord(cap*n2w 2)%w));[exact Hlen0|discriminate]).
assert(Hn5:Ya e5(strlit "nlen")nl)by(apply(YdIa s4(strlit "ncap")(ValWord(cap*n2w 2)%w));[exact Hnl0|discriminate]).
assert(Hx5:Ya e5(strlit "expand_by")x)by(apply(YdIa s4(strlit "ncap")(ValWord(cap*n2w 2)%w));[exact Hx0|discriminate]).
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e5))as[o1 e6]eqn:Q1 in B;destruct o1 as[r1|];[discriminate B|].
 
assert(K6:exists nc,Ya e6(strlit "ncap")nc/\Ya e6(strlit "cap")cap/\Ya e6(strlit "len")len/\
Ya e6(strlit "nlen")nl/\Ya e6(strlit "expand_by")x/\globals e6=globals s4/\memory e6=memory s4/\code e6=Yh/\
w2n nl<=w2n nc/\w2n nc<4398046511104).
{ destruct(YdIf _ _ _ _ _ Q1)as(w' &G' & [(-> & ->)|(Hw&v&Ve& ->)]).
- destruct(YdIg _ _ _ _ G')as(c3&nl3&Cv3&Nv3&_&Ge').
pose proof(lv_eq _ _ _ c3 H5 Cv3)as ->;pose proof(lv_eq _ _ _ nl3 Hn5 Nv3)as ->.
specialize(Ge' eq_refl);rewrite W2 in Ge'.
exists(cap*n2w 2)%w;repeat split;try assumption;try reflexivity;rewrite W2;lia.
- destruct(YIw _ _ _ _ Ve)as(a4&b4&A4&B4& ->).
pose proof(lv_eq _ _ _ a4 Hn5 A4)as ->;cbn[eval]in B4;injection B4 as<-.
exists(nl+n2w 1024)%w;split;[exact(YdIb _ _ _)|].
split;[apply YdIa;[exact Hc5|discriminate]|split;[apply YdIa;[exact Hl5|discriminate]|]].
split;[apply YdIa;[exact Hn5|discriminate]|split;[apply YdIa;[exact Hx5|discriminate]|]].
split;[reflexivity|split;[reflexivity|split;[exact C|]]].
rewrite wadd by(change(w2n(n2w 1024:word 64))with 1024;change(dimword 64)with 18446744073709551616;lia).
change(w2n(n2w 1024:word 64))with 1024;lia. }
destruct K6 as(nc&Hnc&Hcap&Hlen&Hnl&Hx6&G6&M6&C6&Le6&Bn6).
unfold YdIT in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e6))as[o2 e7]eqn:Q2 in B;destruct o2 as[r2|];[discriminate B|].
 
destruct(call_none _ _ _ _ Q2)as(b&ls&rt&v&z&En&Run& ->).
assert(Dl:FLOOKUP Yh(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yi guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Ar&Look&_);rewrite C6 in Look.
destruct(Yd2 _ _ _ _ _ _ _ _ Dl Look)as(m& -> &Nm& ->).
cbn[extra.OPT_MMAP]in Ar;destruct(eval e6 _)as[vm|]eqn:Vm in Ar;[|discriminate Ar];injection Ar as ->.
destruct(Ya8W _ _ _ _ Vm)as(a5&b5&A5&B5& ->).
pose proof(lv_eq _ _ _ a5 Hnc A5)as ->;pose proof(lv_eq _ _ _ b5 Hcap B5)as ->.
assert(Fp6:FLOOKUP(globals(set_locals ls(dec_clock e6)))(strlit "frame_mem_ptr")=Some(ValWord fp))by(cbn[globals set_locals dec_clock set_clock];rewrite G6;exact Fp).
assert(Sp6:FLOOKUP(globals(set_locals ls(dec_clock e6)))(strlit "scratch_ptr")=Some(ValWord sp))by(cbn[globals set_locals dec_clock set_clock];rewrite G6;exact Sp).
destruct(YdIS(set_locals ls(dec_clock e6))z fp sp(nc-cap)%w v C6 Fp6 Sp6 Nm Lf ltac:(lia)Run)as(q&Room&Qs&Gz&Mz).
assert(Wnc:w2n(nc-cap)%w=w2n nc-w2n cap)by(rewrite word_sub_w2n by(apply WORD_LS;lia);reflexivity).
rewrite Wnc in Room.
set(e7:=set_locals(locals e6)z)in B.
assert(G7:globals e7=globals s4|+ (strlit "frame_mem_ptr",ValWord q))by(unfold e7;cbn[globals set_locals];rewrite Gz;cbn[globals set_locals dec_clock set_clock];rewrite G6;reflexivity).
assert(M7:memory e7=memory s4)by(unfold e7;cbn[memory set_locals];rewrite Mz;exact M6).
assert(L7:locals e7=locals e6)by reflexivity.
assert(C7:code e7=Yh)by(unfold e7;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Run);exact C6).
clearbody e7.
 
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e7))as[o3 e8]eqn:Q3 in B;destruct o3 as[r3|];[discriminate B|].
destruct(call_none _ _ _ _ Q3)as(bz&lz&rz&vz&z2&Ez&Rz& ->).
assert(Fz:FLOOKUP Yh(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yi guestFn_memzero,One)))by(vm_compute;reflexivity).
pose proof Ez as(vs' &Az&Lz&_);unfold lookup_code in Lz;rewrite C7,Fz in Lz.
destruct(_&&_)%bool in Lz;[|discriminate Lz];injection Lz as<- <- _.
destruct(YdId _ _ _ _ Az)as(y0&y1& -> &D1&D2).
destruct(YIw _ _ _ _ D1)as(a6&b6&A6&B6& ->).
assert(Ev7:FLOOKUP(globals e7)(strlit "ev")=Some(ValWord ev))by(rewrite G7,YdIh;exact Ev).
assert(M7c:Yj e7 ev 24=panSem.Word mem)by(unfold Yj;rewrite M7;exact M24).
pose proof(ev_load _ ev 24 _ mem Ev7 A6 M7c)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 ltac:(unfold Ya;rewrite L7;exact Hcap)B6)as ->.
destruct(YdIe _ _ _ _ D2)as(a7&b7&A7&B7& ->).
pose proof(lv_eq _ _ _ a7 ltac:(unfold Ya;rewrite L7;exact Hnc)A7)as ->.
pose proof(lv_eq _ _ _ b7 ltac:(unfold Ya;rewrite L7;exact Hcap)B7)as ->.
assert(Wmc:w2n(mem+cap)%w=w2n mem+w2n cap)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
assert(Wo:forall o,o<64 ->w2n(ev+n2w o)%w=w2n ev+o).
{ intros o Ho;rewrite wadd;rewrite w2n_n2w,N.mod_small;try reflexivity;change(dimword 64)with 18446744073709551616;lia. }
assert(Hd:Ya(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "dst",One);(strlit "n",One)],[ValWord(mem+cap)%w;ValWord(nc-cap)%w]))(dec_clock e7))(strlit "dst")(mem+cap)%w)by(unfold Ya;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hn:Ya(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "dst",One);(strlit "n",One)],[ValWord(mem+cap)%w;ValWord(nc-cap)%w]))(dec_clock e7))(strlit "n")(n2w(w2n(nc-cap)%w)))by(unfold Ya;cbn[set_locals locals ZIP List.map];rewrite n2w_w2n,FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdIj e7 z2 _ _ _ _ vz(mem+cap)%w(w2n(nc-cap)%w)(ev+n2w 24)%w C7 Ez Rz Hd Hn
ltac:(rewrite Wnc;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Wmc,Wnc,Wo by lia;lia))as(Mz24&Gzev).
destruct(YdIj e7 z2 _ _ _ _ vz(mem+cap)%w(w2n(nc-cap)%w)(ev+n2w 40)%w C7 Ez Rz Hd Hn
ltac:(rewrite Wnc;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Wmc,Wnc,Wo by lia;lia))as(Mz40&_).
destruct mz_closed as(T1&T2&K1&K2).
assert(Cze:code(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "dst",One);(strlit "n",One)],[ValWord(mem+cap)%w;ValWord(nc-cap)%w]))(dec_clock e7))=Yh)by exact C7.
pose proof(Yar(strlit "frame_mem_ptr")(fun _=>false)T1(_,_)Cze K1 _ _ Rz)as Fz2.
pose proof(Yar(strlit "scratch_ptr")(fun _=>false)T2(_,_)Cze K2 _ _ Rz)as Sz2.
 
rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval _(Yfs(strlit "ev")40))as[[[dst]| |]|]eqn:Da in B;try discriminate B.
destruct(eval _(lv "ncap"))as[val|]eqn:Vv in B;[|discriminate B].
destruct(mem_stores _ _ _ _)as[mm|]eqn:Sm in B;[|discriminate B];injection B as<-.
assert(Ev8:FLOOKUP(globals(set_locals(locals e7)z2))(strlit "ev")=Some(ValWord ev))by(cbn[globals set_locals];rewrite Gzev;cbn[globals set_locals dec_clock set_clock];exact Ev7).
rewrite(YdC _ _ ev 40 Ev8)in Da;injection Da as<-.
unfold lv in Vv;cbn[eval locals set_locals]in Vv;rewrite L7 in Vv;unfold Ya in Hnc;rewrite Hnc in Vv;injection Vv as<-.
assert(Keep:mm(ev+n2w 24)%w=memory(set_locals(locals e7)z2)(ev+n2w 24)%w).
{ refine(YCn _ _ _ _ _ _ _ Sm).
cbn[flatten ValWord misses_words];split;[|exact Logic.I].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Wo in Eq by lia;lia. }
pose proof(YdJH _ _ _ _ _ Sm)as New.
subst s9;exists nc,q;split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[|split]]]]]]]]]].
- cbn[globals set_locals set_memory];exact Ev8.
- unfold Yj;cbn[memory set_locals set_memory];rewrite Keep;cbn[memory set_locals];rewrite Mz24;unfold Yj in M7c;exact M7c.
- unfold Yj;cbn[memory set_locals set_memory];exact New.
- cbn[globals set_locals set_memory];rewrite Fz2;change(FLOOKUP(globals e7)(strlit "frame_mem_ptr")=Some(ValWord q));rewrite G7,FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity].
- cbn[globals set_locals set_memory];rewrite Sz2;change(FLOOKUP(globals e7)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G7,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact Sp].
- unfold Ya;cbn[locals set_locals set_memory];destruct(FLOOKUP(locals s4)(strlit "ncap"));
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hlen.
- unfold Ya;cbn[locals set_locals set_memory];destruct(FLOOKUP(locals s4)(strlit "ncap"));
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hnl.
- unfold Ya;cbn[locals set_locals set_memory];destruct(FLOOKUP(locals s4)(strlit "ncap"));
[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hx6.
- cbn[code set_locals set_memory];rewrite(evaluate_code_invariant _ _ _ _ Rz);exact C7.
- lia.
- exact Qs.
- lia.
Qed.
Lemma YdJJ {F} a b(s t:state 64 F)r:evaluate(Seq a b,s)=(r,t) ->
(exists r',r=Some r' /\evaluate(a,s)=(Some r',t)) \/exists u,evaluate(a,s)=(None,u) /\evaluate(b,u)=(r,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(a,s))as[[r'|]u]eqn:A;intros E.
- injection E as<- <-;left;exists r';auto.
- right;exists u;auto.
Qed.
Lemma YdJK {F} c(s t:state 64 F)r:evaluate(panLang.Return c,s)=(r,t) ->memory t=memory s/\globals t=globals s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s c);[destruct(_<=?_)|];intro H;injection H as _<-;split;reflexivity. Qed.
Lemma YdJL {F} g c(s t:state 64 F)r:evaluate(If g(panLang.Return c)panLang.Skip,s)=(Some r,t) ->memory t=memory s/\globals t=globals s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _)as[[[w]| |]|];try(intro H;injection H as _<-;split;reflexivity).
destruct(negb _);[exact(YdJK c s t(Some r))|rewrite evaluate_eqn;cbn[evaluate_body];discriminate].
Qed.
Example em_no_return:no_return(If(Cmp asm.Lower(lv "cap")(lv "nlen"))YdIU panLang.Skip)=true/\
no_return(panLang.Call(Some(None,None))(strlit "memzero")[Op asm.Add[panLang.Load One(Yfs(strlit "ev")24);lv "len"];lv "expand_by"])=true/\
no_return(panLang.Store(Yfs(strlit "ev")32)(lv "nlen"))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
End Qsr.
Module Qs7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk QFf Qv9 QQ Qau Qad.
Import Parameters.
Import QWv.
Import list.
Import alist.
Import Q8a Qad QA2 Qak Qbj Qpb QaY Qv9 Qax QBd QAL QJ Qaa Qao Qdu Qag QY QaO Qbt Qam QbI QbX.
Open Scope N_scope.
Import combin.
Import Qhv Qay QcA.
Local Opaque evaluate Yh.
Import Qsr.
 
Theorem YdJM {F}(e t:state 64 F)ev mem len cap x fp sp v:code e=Yh ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->Ya e(strlit "expand_by")x ->Yj e ev 24=panSem.Word mem ->Yj e ev 32=panSem.Word len ->Yj e ev 40=panSem.Word cap ->FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp+64<=w2n ev ->w2n ev<1099511627776 ->w2n len+w2n x<1099511627776 ->w2n cap<1099511627776 ->evaluate(YdIW,e)=(Some(panSem.Return v),t) ->exists len' cap' fp',Yj t ev 24=panSem.Word mem/\Yj t ev 32=panSem.Word len' /\Yj t ev 40=panSem.Word cap' /\
FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\w2n mem+w2n cap'<=w2n fp' /\w2n fp'<=w2n sp/\w2n len'<=w2n cap' /\len'=(len+x)%w.
Proof.
intros C Ev X M24 M32 M40 Fp Sp Lm Lf Lc Hev Bev Bl Bc E.
destruct em_no_return as(NR1&NR2&NR3).
unfold YdIW in E;destruct(YdJJ _ _ _ _ _ E)as[(r' &Er&Eg)|(u0&Eg&E1)].
{ destruct(YdJL _ _ _ _ _ Eg)as(Mt&Gt);exists len,cap,fp;unfold Yj in*;rewrite Mt,Gt.
assert(X0:x=n2w 0).
{ rewrite evaluate_eqn in Eg;cbn[evaluate_body]in Eg;unfold lv in Eg;cbn[eval]in Eg;unfold Ya in X;rewrite X in Eg.
cbn in Eg;destruct(bool_decide(x=n2w 0))eqn:B;[apply bool_decide_spec in B;exact B|].
rewrite evaluate_eqn in Eg;cbn[evaluate_body]in Eg;discriminate Eg. }
subst x;repeat split;try assumption;rewrite(proj1 WORD_ADD_0);reflexivity. }
apply YdIi in Eg;subst u0.
destruct(returned_decl _ _ _ _ _ _ _ E1)as(v1&u1&V1&E2& ->).
pose proof(ev_load e ev 32 v1 len Ev V1 M32)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E2)as(v2&u2&V2&E3& ->).
pose proof(ev_load _ ev 40 v2 cap Ev V2 M40)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(v3&u3&V3&E4& ->).
destruct(YIw _ _ _ _ V3)as(a1&b1&A1&B1& ->).
pose proof(fun H=>lv_eq _ _ len a1 H A1)as L1;specialize(L1 ltac:(hwt));subst a1.
pose proof(fun H=>lv_eq _ _ x b1 H B1)as L2;specialize(L2 ltac:(hwt));subst b1.
assert(Wnl:w2n(len+x)%w=w2n len+w2n x)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
set(e4:=set_var(strlit "nlen")(ValWord(len+x)%w)(set_var(strlit "cap")(ValWord cap)(set_var(strlit "len")(ValWord len)e)))in E4.
destruct(Ydv _ _ _ _ _(fun a b w H=>no_return_sound(_,a)NR1 _ _ H w eq_refl)E4)as(s9&E9&E5).
assert(G4:globals e4=globals e)by reflexivity.
assert(Mm4:memory e4=memory e)by reflexivity.
assert(C4:code e4=Yh)by exact C.
destruct(YdJI e4 s9 ev mem cap(len+x)%w len x fp sp C4 ltac:(rewrite G4;exact Ev)ltac:(unfold Yj;rewrite Mm4;exact M24)ltac:(unfold Yj;rewrite Mm4;exact M40)ltac:(rewrite G4;exact Fp)ltac:(rewrite G4;exact Sp)ltac:(unfold e4;hwt)ltac:(unfold e4;hwt)ltac:(unfold e4;hwt)ltac:(unfold e4;hwt)Lm Lf Hev Bev ltac:(lia)Bc E9)as(cap9&fp9&Ev9&M924&M940&Fp9&Sp9&Hl9&Hn9&Hx9&C9&Lm9&Lf9&Lc9).
rewrite Wnl in Lc9.
unfold YdIV in E5.
destruct(Ydv _ _ _ _ _(fun a b w H=>no_return_sound(_,a)NR2 _ _ H w eq_refl)E5)as(s10&Q3&E6).
destruct(call_none _ _ _ _ Q3)as(bz&lz&rz&vz&z2&Ez&Rz& ->).
assert(Fz:FLOOKUP Yh(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yi guestFn_memzero,One)))by(vm_compute;reflexivity).
pose proof Ez as(vs' &Az&Lz&_);unfold lookup_code in Lz;rewrite C9,Fz in Lz.
destruct(_&&_)%bool in Lz;[|discriminate Lz];injection Lz as<- <- _.
destruct(YdId _ _ _ _ Az)as(y0&y1& -> &D1&D2).
destruct(YIw _ _ _ _ D1)as(a6&b6&A6&B6& ->).
pose proof(ev_load _ ev 24 _ mem Ev9 A6 M924)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 Hl9 B6)as ->.
assert(y1=ValWord x)as ->by(unfold lv in D2;cbn[eval]in D2;unfold Ya in Hx9;rewrite Hx9 in D2;injection D2 as<-;reflexivity).
assert(Wml:w2n(mem+len)%w=w2n mem+w2n len)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
assert(Wo:forall o,o<64 ->w2n(ev+n2w o)%w=w2n ev+o).
{ intros o Ho;rewrite wadd;rewrite w2n_n2w,N.mod_small;try reflexivity;change(dimword 64)with 18446744073709551616;lia. }
assert(Hd:Ya(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "dst",One);(strlit "n",One)],[ValWord(mem+len)%w;ValWord x]))(dec_clock s9))(strlit "dst")(mem+len)%w)by(unfold Ya;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hn:Ya(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "dst",One);(strlit "n",One)],[ValWord(mem+len)%w;ValWord x]))(dec_clock s9))(strlit "n")(n2w(w2n x)))by(unfold Ya;cbn[set_locals locals ZIP List.map];rewrite n2w_w2n,FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Bx:w2n x+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YdIj s9 z2 _ _ _ _ vz(mem+len)%w(w2n x)(ev+n2w 24)%w C9 Ez Rz Hd Hn Bx ltac:(rewrite Wml,Wo by lia;lia))as(Mz24&Gzev).
destruct(YdIj s9 z2 _ _ _ _ vz(mem+len)%w(w2n x)(ev+n2w 40)%w C9 Ez Rz Hd Hn Bx ltac:(rewrite Wml,Wo by lia;lia))as(Mz40&_).
destruct mz_closed as(T1&T2&K1&K2).
assert(Cze:code(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "dst",One);(strlit "n",One)],[ValWord(mem+len)%w;ValWord x]))(dec_clock s9))=Yh)by exact C9.
pose proof(Yar(strlit "frame_mem_ptr")(fun _=>false)T1(_,_)Cze K1 _ _ Rz)as Fz2.
pose proof(Yar(strlit "scratch_ptr")(fun _=>false)T2(_,_)Cze K2 _ _ Rz)as Sz2.
set(s10:=set_locals(locals s9)z2)in E6.
assert(Ev10:FLOOKUP(globals s10)(strlit "ev")=Some(ValWord ev))by(unfold s10;cbn[globals set_locals];rewrite Gzev;exact Ev9).
destruct(Ydv _ _ _ _ _(fun a b w H=>no_return_sound(_,a)NR3 _ _ H w eq_refl)E6)as(s11&B&E7).
rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval _(Yfs(strlit "ev")32))as[[[dst]| |]|]eqn:Da in B;try discriminate B.
destruct(eval _(lv "nlen"))as[val|]eqn:Vv in B;[|discriminate B].
destruct(mem_stores _ _ _ _)as[mm|]eqn:Sm in B;[|discriminate B];injection B as<-.
rewrite(YdC _ _ ev 32 Ev10)in Da;injection Da as<-.
unfold lv in Vv;cbn[eval locals set_locals]in Vv;unfold s10 in Vv;cbn[locals set_locals]in Vv;unfold Ya in Hn9;rewrite Hn9 in Vv;injection Vv as<-.
assert(Keep24:mm(ev+n2w 24)%w=memory s10(ev+n2w 24)%w).
{ refine(YCn _ _ _ _ _ _ _ Sm).
cbn[flatten ValWord misses_words];split;[|exact Logic.I].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Wo in Eq by lia;lia. }
assert(Keep40:mm(ev+n2w 40)%w=memory s10(ev+n2w 40)%w).
{ refine(YCn _ _ _ _ _ _ _ Sm).
cbn[flatten ValWord misses_words];split;[|exact Logic.I].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Wo in Eq by lia;lia. }
pose proof(YdJH _ _ _ _ _ Sm)as New.
destruct(YdJK _ _ _ _ E7)as(Mt&Gt).
exists(len+x)%w,cap9,fp9;unfold Yj;cbn[memory globals set_locals];rewrite Mt,Gt;cbn[memory globals set_memory].
unfold Yj in M924,M940;unfold s10 in Keep24,Keep40,Ev10;cbn[memory globals set_locals]in Keep24,Keep40,Ev10.
rewrite Keep24,Keep40,Mz24,Mz40;unfold s10;cbn[globals set_locals];rewrite Fz2,Sz2,Gzev;cbn[globals set_locals dec_clock set_clock].
repeat split;try assumption;try lia;reflexivity.
Qed.
End Qs7.
Module Qs2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Import Qs0 Qpb QaO QcZ QkY QaL QaG QjU Quc QeY QiY Qap Qa5 Qzz Qe3 Qvy.
Import MessageFields Qiy QZ QaC.
Import alignment.
Import QNs Qlk QFf Qv9 QQ Qau Qad.
Import Parameters.
Import QWv.
Import list.
Import alist.
Import Q8a Qad QA2 Qak Qbj Qpb QaY Qv9 Qax QBd QAL QJ Qaa Qao Qdu Qag QY QaO Qbt Qam QbI QbX Qhv Qh7.
Open Scope N_scope.
Local Opaque evaluate Yh.
Example expand_is:Qh7.Yda=YdIW.
Proof. vm_compute;reflexivity. Qed.
 
End Qs2.
Module QtB.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Q2d QaY Qa1T.
Import backend_common.
Import Qadv QdU Qaw Qbc QrX Qmt Qrt Qa60.
Local Opaque Yh evaluate.
Import Qsp QaeA Qadz Qah QY QaF Qap QcY Qbl QaG QhO QaeB Qo5 QnY Qe3 QGz.
Local Opaque YSb.
Import Qti Qae1 Qbe.
Example single_quote_read_only:arithmetic_read_only(arithmetic_reader 5)(Yi guestFn_extend_memory_cost1)=true.
Proof. vm_compute;reflexivity. Qed.
Import QaeG.
 
Lemma YdJN {F}(s t:state 64 F)q rv a b c d h i j k:mapped s ->FLOOKUP(locals s)(strlit "start")=Some(Yi2 a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yi2 h i j k) ->evaluate(DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[Var Local(strlit "start");Var Local(strlit "size")]q,s)=(Some(panSem.Return rv),t) ->exists f dl(mid last:state 64 F),mapped mid/\Yy mid=Yy s/\
locals mid=locals s|+ (strlit "x",panSem.RStruct[ValWord f;ValWord dl]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\memory t=memory last/\globals t=globals last/\
w2n dl<137438953472/\w2n dl mod 32=0/\
forall ev cur,YH ev ->YF s ev ->Yj s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->f<>YjG ->Yhk h i j k=n2w 0 \/w2n(Yhk a b c d)+w2n(Yhk h i j k)<=w2n cur+w2n dl.
Proof.
intros M Sa Sz Run;destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail&Et).
cbn[extra.OPT_MMAP eval]in Args;rewrite Sa,Sz in Args;injection Args as<-.
assert(Fn:FLOOKUP Yh(strlit "extend_memory_cost1")=Some([(strlit "start",Yg7);(strlit "size",Yg7)],(Yi guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Well in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(YdHG entry z val(proj1 M)Body)as(f&dl& -> &Bound).
destruct(YdI6 entry z _(proj1 M)Body)as(f' &d' &Eq&Al);injection Eq as<- <-.
pose proof(Ydq _(YbV 5)_ single_quote_read_only entry z _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,dl,mid,u end.
split;[exact(YQ _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[rewrite Et;reflexivity|split;[rewrite Et;reflexivity|split;[exact Bound|split;[exact Al|]]]]]]]].
intros ev cur Fr Ev Cell A Fin.
eapply(YdJ0 entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Fin].
Qed.
Import Qs7 Qs2 Qhv Qsr Qih Qak Qsp Qdr QlP QcY Qbl QhO Qh7 QZ.
Local Opaque Yh evaluate.
Example add_read_only:arithmetic_read_only(arithmetic_reader 5)(Yi guestFn_add_sat)=true.
Proof. vm_compute;reflexivity. Qed.
 
End QtB.
Module Q5A.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import Qbw QjO Qax Qmt Qbj Qtw Qadw QXY QOI Qrt.
Import alist.
Import QqR Qnr Qq3 QoZ QlP QJ QbX QZ QoI QsB QAL Qdu QEa Qag Qbt Qady QA5 QEm QkY.
Import alignment.
Import QAY.
 
Definition protected_cell(rec ev a:word 64):=YKl rec ev a \/(w2n ev<=w2n a/\w2n a<w2n ev+280).
 
Lemma YdJO(a dst:word 64)ws:w2n dst+8*N.of_nat(length ws)<dimword 64 ->
(w2n a<w2n dst \/w2n dst+8*N.of_nat(length ws)<=w2n a) ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Fit Out;[exact I|].
cbn[misses_words length]in*;split.
- intro Eq;subst a;lia.
- assert(Step:w2n(dst+byte.bytes_in_word)%w=w2n dst+8).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);apply Yq;lia. }
apply IH;rewrite Step;lia.
Qed.
 
 
End Q5A.
Module Q35.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import Qbw QjO Qax Qmt Qbj Qtw Qadw QXY QOI Qrt.
Import alist.
Import QqR Qnr Qq3 QoZ QlP QJ QbX QZ QoI QsB QAL QEa Qbt Qady QA5 QEm QkY QtB Q5A Qo5 QeU Qbj QnY Qbe Qax Qag Qdu Qhv QcY Qbl QaF.
 
Definition YdJP:=Yi guestFn_op_mstore8.
Definition ms_t1:=match YdJP with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition ms_t2:=match ms_t1 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition ms_t3:=match ms_t2 with Seq _ q=>q|_=>panLang.Skip end.
Definition ms_cwm:=match ms_t2 with Seq c _=>c|_=>panLang.Skip end.
Definition ms_t4:=match ms_t3 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YdJQ:=match ms_t4 with Seq a _=>a|_=>panLang.Skip end.
Definition ms_t5:=match ms_t4 with Seq _ b=>b|_=>panLang.Skip end.
Definition quad:shape:=Comb[One;One;One;One].
Example ms_shape:YdJP=DecCall(strlit "start")quad(strlit "stack_pop")[]ms_t1/\
ms_t1=DecCall(strlit "value")quad(strlit "stack_pop")[]ms_t2/\
ms_t2=Seq ms_cwm ms_t3/\
ms_cwm=panLang.Call(Some(None,None))(strlit "charge_with_memory")[panLang.Const(n2w 3);Var Local(strlit "start");panLang.RStruct[panLang.Const(n2w 1);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]] /\
ms_t3=DecCall(strlit "s")One(strlit "sat_word")[Var Local(strlit "start")]ms_t4/\
ms_t4=Seq YdJQ ms_t5/\
YdJQ=StoreByte(Op asm.Add[panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 24)]);Var Local(strlit "s")])
(Op asm.And[RField 0(Var Local(strlit "value"));panLang.Const(n2w 255)]) /\
ms_t5=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YdJR(p:prog 64):bool:=match p with|StoreByte(Op asm.Add[panLang.Load One(Op asm.Add[Var Global g;panLang.Const k]);Var Local _])_=>bool_decide(g=strlit "ev")&&(w2n k=?24)
|_=>false end.
Definition YdJS(f:funname):list funname:=match FLOOKUP Yh f with Some(_,(b,_))=>source_callees b|None=>[]end.
Fixpoint grow_ms(n:nat)(acc:list funname):list funname:=match n with O=>acc|S n=>grow_ms n(acc++List.filter(fun it=>negb(existsb(fun g=>bool_decide(g=it))acc)&&existsb(fun g=>existsb(fun h=>bool_decide(h=g))acc)(YdJS it))(List.map fst(functions guestAst)))end.
Definition YdJT:=Eval vm_compute in grow_ms 30[strlit "op_mstore8"].
Definition mr(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))YdJT).
Example mr_table:forallb(YaG YdJR mr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example mr_callees:mr(strlit "stack_pop")=true/\mr(strlit "charge_with_memory")=true/\mr(strlit "sat_word")=true/\mr(strlit "pc_add")=true/\
YdJR YdJQ=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sat_read_only:arithmetic_read_only(arithmetic_reader 5)(Yi guestFn_sat_word)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yh evaluate.
Lemma YdJU {F}(s:state 64 F)f args body ls rt q u:code s=Yh ->entry_call s f args body ls rt ->mr f=true ->YdJR q=true ->reached body(set_locals ls(dec_clock s))q u ->False.
Proof.
intros C E A Mq R;pose proof(Yer YdJR mr mr_table s f args body ls rt C E A)as X.
pose proof(YaU YdJR mr mr_table body(set_locals ls(dec_clock s))q u C X R)as B.
congruence.
Qed.
Lemma YdJV {F}(s:state 64 F)k sh f args q tg u:code s=Yh ->mr f=true ->YdJR tg=true ->reached(DecCall k sh f args q)s tg u ->exists val z body ls rt,entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh/\reached q(set_var k val(set_locals(locals s)z))tg u.
Proof.
intros C A Mq R;destruct(Ya2 _ _ _ _ R)as[(Eq&_)|(p&st&Step&More)].
{ rewrite<-Eq in Mq;discriminate Mq. }
inversion Step;subst.
- exfalso;match goal with H:entry_call _ _ _ _ _ _|- _=>exact(YdJU _ _ _ _ _ _ _ _ C H A Mq More)end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[first[eassumption|reflexivity]|exact More]]].
Qed.
Lemma YdJW {F}(s:state 64 F)f args q tg u:code s=Yh ->mr f=true ->YdJR tg=true ->reached(Seq(panLang.Call(Some(None,None))f args)q)s tg u ->exists t',evaluate(panLang.Call(Some(None,None))f args,s)=(None,t') /\reached q t' tg u.
Proof.
intros C A Mq R;destruct(Ya2 _ _ _ _ R)as[(Eq&_)|(p&st&Step&More)].
{ rewrite<-Eq in Mq;discriminate Mq. }
inversion Step;subst.
- exfalso;destruct(Ya2 _ _ _ _ More)as[(Eq&_)|(p' &st' &Step' &More')].
{ rewrite<-Eq in Mq;discriminate Mq. }
inversion Step';subst;match goal with H:entry_call _ _ _ _ _ _|- _=>exact(YdJU _ _ _ _ _ _ _ _ C H A Mq More')end.
- exists st;split;assumption.
Qed.
Import QhI Qe3.
Lemma entry_body {F}(s:state 64 F)f args b ls rt ps body sh:code s=Yh ->entry_call s f args b ls rt ->FLOOKUP Yh f=Some(ps,(body,sh)) ->b=body.
Proof.
intros C(vs&_&L&_)D;unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L].
Qed.
End Q35.
Module QaeH.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import Qbw QjO Qax Qmt Qbj Qtw Qadw QXY QOI Qrt.
Import alist.
Import QqR Qnr Qq3 QoZ QlP QJ QbX QZ QoI QsB QAL QEa Qbt Qady QA5 QEm QkY Q5A Qae9 QpL Qqe QPz Qbj Qhv QcY Qbl QaF Qei QdZ Qc7 Qag Qdu.
 
Definition YdJX:=Yi guestFn_stack_push.
Definition sp_t1:=match YdJX with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition sp_t2:=match sp_t1 with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition sp_r1:=match sp_t2 with Seq _ r=>r|_=>panLang.Skip end.
Definition sp_r2:=match sp_r1 with Seq _ r=>r|_=>panLang.Skip end.
Definition YdJY:=match sp_r2 with Seq a _=>a|_=>panLang.Skip end.
Definition YdJZ(f:funname):list funname:=match FLOOKUP Yh f with Some(_,(b,_))=>source_callees b|None=>[]end.
Fixpoint grow_sp(n:nat)(acc:list funname):list funname:=match n with O=>acc|S n=>grow_sp n(acc++List.filter(fun it=>negb(existsb(fun g=>bool_decide(g=it))acc)&&existsb(fun g=>existsb(fun h=>bool_decide(h=g))acc)(YdJZ it))(List.map fst(functions guestAst)))end.
Local Opaque Yh evaluate.
Lemma YdJa {F}(s t:state 64 F)x ex r:evaluate(Raise x ex,s)=(r,t) ->r<>None.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];repeat match goal with|- context[match ?x with _=>_ end]=>destruct x end;intro E;injection E as<- _;discriminate. Qed.
Lemma YdJb {F}(s t:state 64 F)g x ex:evaluate(If g(Raise x ex)panLang.Skip,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _).
- destruct(evaluate(Raise x ex,s))as[rr u]eqn:Rz in E;pose proof(YdJa _ _ _ _ _ Rz)as Nz;injection E as ->_;contradiction.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;reflexivity.
Qed.
End QaeH.
Module Qtg.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import Qbw QjO Qax Qmt Qbj Qtw Qadw QXY QOI Qrt.
Import alist.
Import QqR Qnr Qq3 QoZ QlP QJ QbX QZ QoI QsB.
 
Definition sfits(k:word 64)(n:N):bool:=(w2n k+8*n<=?8)||((16<=?w2n k)&&(w2n k+8*n<=?232))||((240<=?w2n k)&&(w2n k+8*n<=?280)).
Definition smark(p:prog 64):bool:=match p with|panLang.Store dst v=>match Yju dst with Some k=>negb(if YdHW v then sfits k 1 else
match YdBC v with Some n=>sfits k n|None=>false end) |None=>false end|StoreByte dst _=>match Yju dst with Some k=>negb(sfits k 1) |None=>false end|_=>false end.
Local Opaque Yh.
End Qtg.
Module QaeI.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import Qbw QjO Qax Qmt Qbj Qtw Qadw QXY QOI Qrt.
Import alist.
Import QqR Qnr Qq3 QoZ QlP QJ QbX QZ QoI QsB QAL Qdu QEa Qag Qbt Qady QA5 QEm QkY.
 
Definition YdJc(f:funname):list funname:=match FLOOKUP Yh f with Some(_,(b,_))=>source_callees b|None=>[]end.
Fixpoint grow_em(n:nat)(acc:list funname):list funname:=match n with O=>acc|S n=>grow_em n(acc++List.filter(fun it=>negb(existsb(fun g=>bool_decide(g=it))acc)&&existsb(fun g=>existsb(fun h=>bool_decide(h=g))acc)(YdJc it))(List.map fst(functions guestAst)))end.
Definition YdJd:=Eval vm_compute in grow_em 30[strlit "extend_memory";strlit "extend_memory_cost2"].
Definition nr(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))YdJd).
End QaeI.
Module QaeJ.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import Qbw QjO Qax Qmt Qbj Qtw Qadw QXY QOI Qrt.
Import alist.
Import QqR Qnr Qq3 QoZ QlP QJ QbX QZ QoI QsB QAL Qdu QEa Qag Qbt Qady QA5 QEm QkY Qtg QaeI QaO.
 
Definition YdJe(f:funname):list funname:=match FLOOKUP Yh f with Some(_,(b,_))=>source_callees b|None=>[]end.
Fixpoint grow_st(n:nat)(acc:list funname):list funname:=match n with O=>acc|S n=>grow_st n(acc++List.filter(fun it=>negb(existsb(fun g=>bool_decide(g=it))acc)&&existsb(fun g=>existsb(fun h=>bool_decide(h=g))acc)(YdJe it))(List.map fst(functions guestAst)))end.
Definition YdJf:=Eval vm_compute in grow_st 30[strlit "stack_push";strlit "set_retdata"].
Definition ns(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))YdJf).
Definition n_key:=strlit "n".
Fixpoint keeps_n(p:prog 64):bool:=match p with|Seq a b=>framed n_key a&&keeps_n a&&keeps_n b|If _ a b=>keeps_n a&&keeps_n b|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(k=n_key)) &&keeps_n b|While _ b=>framed n_key b&&keeps_n b|panLang.Call(Some(_,Some(_,(k,h))))_ _=>negb(bool_decide(k=n_key)) &&keeps_n h|_=>true end.
End QaeJ.
Module QaeK.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import Qbw QjO Qax Qmt Qbj Qtw Qadw QXY QOI Qrt.
Import alist.
Import QqR Qnr QoZ QlP QJ QbX QZ QoI QsB QAL Qdu QEa Qag Qbt Qady QA5 QEm QkY Q35 QaeH Q5A Qq3 QtB QaF QaeJ Qtg.
 
Section AvMark.
Context(mark:prog 64->bool)(W:funname->bool).
Hypothesis Tab:forallb(fun it=>W(fst it)||excludes_site mark(fun _=>true)(fst(snd(snd it))))(functions guestAst)=true.
Local Opaque Yh.
End AvMark.
 
End QaeK.
Module Quq.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import Qbw QjO Qax Qmt Qbj Qtw Qadw QXY QOI Qrt.
Import alist.
Import QqR Qnr Qq3 QoZ QlP QJ QbX QZ QoI QsB QAL QEa Qbt QA5 QEm QkY.
Import RunInv Qux Qe7 Qae9 Qady QaeK Qc7 Q35 QaeH Qs2 Qh7 QaF Qag Qdu QdZ.
 
Definition Y0r {F}(ev rec:word 64)(s:state 64 F):=
(exists mem len cap fp:word 64,Yj s ev 24=panSem.Word mem/\Yj s ev 32=panSem.Word len/\Yj s ev 40=panSem.Word cap/\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\w2n mem+w2n cap<=w2n fp/\w2n len<=w2n cap/\w2n len mod 32=0) /\
YdIr s ev rec/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec).
Definition hw(f:funname):bool:=bool_decide(f=strlit "extend_memory")||bool_decide(f=strlit "stack_push").
 
Section HandlerStep.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis Code:code start=Yh.
Hypothesis LeafC:forall q u r t,reached_av hw root start q u ->is_leaf q=true ->Y0r ev rec u ->evaluate(q,u)=(r,t) ->Y0r ev rec t.
Hypothesis GlobalC:forall o f args s name h,reached_av hw root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->forall(u t:state 64 F)val,memory t=memory u ->globals t=globals u|+ (name,val) ->Y0r ev rec u ->Y0r ev rec t.
Hypothesis EmC:forall p s args b ls rt o z,reached_av hw root start p s ->YN p(strlit "extend_memory")args ->entry_call s(strlit "extend_memory")args b ls rt ->Y0r ev rec s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->Y0r ev rec z.
Hypothesis SpC:forall p s args b ls rt o z,reached_av hw root start p s ->YN p(strlit "stack_push")args ->entry_call s(strlit "stack_push")args b ls rt ->Y0r ev rec s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->Y0r ev rec z.
End HandlerStep.
 
End Quq.
Module QrG.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import Qbw QjO Qax Qmt Qbj Qtw Qadw QXY QOI Qrt.
Import alist.
Import QqR Qnr Qq3 QoZ QlP QJ QbX QZ QoI QsB Qdu QEa Qag Qady QA5 QEm QkY.
Import RunInv Quq Qhv QAL Qbt.
 
Definition YdJg(ev a:word 64):Prop:=a=(ev+n2w 8)%w \/a=(ev+n2w 24)%w \/a=(ev+n2w 32)%w \/a=(ev+n2w 40)%w \/a=(ev+n2w 232)%w.
End QrG.
Module QsH.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import Qbw QjO Qax Qmt Qbj Qtw Qadw QXY QOI Qrt.
Import alist.
Import QqR Qnr Qq3 QoZ QlP QJ QbX QZ QoI QsB QAL QEa Qbt Qady QA5 QEm QkY Quq QaeH Qae9 QpL Qqe Qad6 QIT QdZ Q5A QaY QaB QcJ Qhv Qsr QcY Qbl QaF Qag Qdu Qc7 QcA Qay QPz.
 
Lemma store_keeps {F}(s t:state 64 F)a e r c:evaluate(panLang.Store a e,s)=(r,t) ->
(forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words c dst(flatten v)) ->memory t c=memory s c/\globals t=globals s.
Proof.
intros Run Miss;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s a)as[[[addr]| | ]|]eqn:A;try(injection Run as _<-;split;reflexivity).
destruct(eval s e)as[v|]eqn:E;[|injection Run as _<-;split;reflexivity].
destruct(mem_stores _ _ _ _)as[mem|]eqn:Put;injection Run as _<-;[|split;reflexivity].
split;[exact(YCn c addr _ _ _ _(Miss addr v eq_refl eq_refl)Put)|reflexivity].
Qed.
Example push_tail_shape:YbU9=Seq YdJY(Seq(panLang.Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 16)])
(Op asm.Add[Var Local(strlit "sp");panLang.Const(n2w 1)]))(panLang.Return(panLang.Const(n2w 0)))) /\
falls_through YdJY=true/\falls_through(panLang.Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 16)])
(Op asm.Add[Var Local(strlit "sp");panLang.Const(n2w 1)]))=true/\no_return YbUU=true/\YbUV=sp_r1.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yh evaluate.
Lemma off_le(ev:word 64):YH ev ->forall o,o<280 ->w2n ev<=w2n(ev+n2w o)%w.
Proof. intros Fr o Ho;destruct(Yts ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. Qed.
Lemma off_ne(ev:word 64):YH ev ->forall o o',o<280 ->o'<280 ->o<>o' ->(ev+n2w o)%w<>(ev+n2w o')%w.
Proof.
intros Fr o o' H1 H2 Ne Eq;destruct(Yts ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QsH.
Module QsE.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qbt.
Open Scope N_scope.
Import QN QJ Qaf Qbt.
Open Scope N_scope.
Import QcA Qdu QoZ.
Open Scope N_scope.
 
Import Qfb.
 
Definition YdJh:mlstring:=strlit "TrapErr".
Fixpoint evm_only(allow:funname->bool)(p:prog 64):bool:=match p with|Raise e _=>bool_decide(e=evm_tag)||bool_decide(e=YdJh)
|Dec _ _ _ b|While _ b=>evm_only allow b|DecCall _ _ f _ b=>allow f&&evm_only allow b|Seq a b|If _ a b=>evm_only allow a&&evm_only allow b|Call c f _=>allow f&&match c with Some(_,Some(_,(_,b)))=>evm_only allow b|_=>true end|_=>true end.
Fixpoint raises_other(p:prog 64):bool:=match p with|Raise e _=>negb(bool_decide(e=evm_tag)||bool_decide(e=YdJh))
|Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>raises_other b|Seq a b|If _ a b=>raises_other a||raises_other b|Call(Some(_,Some(_,(_,b))))_ _=>raises_other b|_=>false end.
Definition YdJi:list funname:=map strlit["rlp_fail"; "rlp_read_length"; "rlp_item"; "rlp_decode_fully"; "rlp_item_header"; "_rlp_validate_items_body";
"rlp_validate_items"; "rlp_item_total"; "rlp_list_count"; "rlp_item_total_unchecked"; "rlp_list_to_slices";
"rlp_bytes_to_word"; "rlp_check_uint_bytes"; "ssz_fail"; "precheck_host_ssz_header"; "decode_host_input";
"ssz_check_offsets"; "ssz_split_var_list"; "ssz_fixed_list_count"; "decode_payload"; "decode_requests";
"decode_bytes_list"; "decode_stateless_input"; "hdr_uint_field"; "hdr_word_field"; "hdr_u256_field";
"hdr_bytes_field"; "hdr_raw_field"; "decode_header"; "validate_headers"; "calculate_base_fee_per_gas";
"validate_header"; "mpt_fail"; "compact_to_nibbles"; "_resolve_step"; "_decode_step";
"_decode_witness_node_body"; "_decode_witness_node_mpt"; "_decode_witness_node"; "decode_witness_to_mpt";
"trie_walk"; "trie_lookup"; "mpt_from_witness"; "mpt_get"; "_split_extension"; "_mpt_insert_node";
"_collapse_branch"; "_delete_ext_finish"; "_mpt_delete_node_body"; "_mpt_delete_node"; "mpt_set";
"_node_rlp_finish"; "_node_rlp_fill"; "node_rlp"; "node_ref_len"; "node_hash_cached"; "node_write_ref";
"node_hash"; "mpt_root"; "build_mpt_indexed"; "decode_account_from_leaf"; "tx_scalar_item"; "tx_scalar_u256";
"tx_scalar_word"; "tx_bytes_item"; "tx_fixed_bytes"; "tx_to_item"; "tx_list_item"; "decode_access_list";
"decode_blob_hashes"; "decode_authorizations"; "decode_transaction_rlp"; "decode_transaction"; "tx_chain_id";
"signature_recovery_parameters"; "recover_transaction_public_key"; "recover_sender";
"recover_sender_with_chain_id"; "validate_transaction"; "state_init"; "ws_account_leaf";
"ws_get_account_optional"; "ws_storage_root_of"; "ws_storage_trie"; "ws_get_storage"; "ws_get_code";
"ws_account_has_storage"; "get_pre_state_account_optional"; "get_pre_state_account"; "get_account_optional";
"get_account"; "get_code"; "get_storage"; "get_storage_original"; "account_exists"; "account_has_storage";
"account_deployable"; "account_exists_and_is_empty"; "is_account_alive"; "set_storage";
"clear_account_preserving_balance"; "move_ether"; "create_ether"; "set_account_balance"; "increment_nonce";
"set_code"; "get_pre_tx_account"; "get_pre_tx_storage"; "idx_start_account"; "idx_start_storage";
"update_builder_from_tx"; "incorporate_tx_into_block"; "validate_block_access_list_gas_limit"; "op_sload";
"op_sstore"; "op_balance"; "ext_code_of"; "op_extcodesize"; "op_extcodecopy"; "op_extcodehash";
"op_selfbalance"; "op_blockhash"; "op_selfdestruct"; "calculate_delegation_cost";
"validate_authorization_checks"; "set_delegation"; "prepare_dispatch"; "op_dispatch"; "frame_prologue";
"frame_start"; "finish_child"; "run_frames"; "start_child"; "depth0_prepare"; "process_message";
"create_finish"; "process_create_message"; "generic_create"; "op_create"; "op_create2"; "generic_call";
"op_call"; "op_callcode"; "op_delegatecall"; "op_staticcall"; "process_message_call"; "run_precompile";
"extract_deposit_data"; "cache_get_root"; "compute_state_root"; "payload_header"; "is_valid_versioned_hashes";
"process_unchecked_system_transaction"; "process_checked_system_transaction"; "check_transaction";
"process_transaction"; "process_withdrawals"; "process_general_purpose_requests"; "execute_block";
"run_attempt"; "attempt_l1"; "attempt_l2"; "attempt_l3"; "attempt_l4"; "attempt_l5"; "attempt_l6";
"attempt_l7"; "verify_stateless_new_payload"; "main"].
Definition YdJj(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))YdJi).
Local Opaque evaluate Yh.
 
End QsE.
Module RunInvCont.
Import Base Classical.
Import words alignment.
Import string.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qrx Qbt Qbj.
Import QsE Qq3 Qao RunInv Qfb.
Open Scope N_scope.
 
 
Definition cont_r {a}(r:option(result a)):=r=None \/r=Some Break \/r=Some Continue \/(exists v,r=Some(panSem.Return v)) \/(exists tag v,r=Some(Exception tag v) /\tag<>YdJh).
Definition fam_ok {a}(r:option(result a)):=(exists v,r=Some(panSem.Return v)) \/(exists tag v,r=Some(Exception tag v) /\tag<>YdJh).
Ltac ncont C:=let H:=fresh in let v:=fresh in destruct C as[H|[H|[H|[(v&H)|(tg&v&H&_)]]]];discriminate H.
Section RunInvCont.
Context {F:Type}(W:funname->bool)(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=Yh.
Hypothesis Pmg:forall s t,memory t=memory s ->globals t=globals s ->P s ->P t.
Hypothesis Leaf:forall q u r t,reached_av W root start q u ->is_leaf q=true ->P u ->evaluate(q,u)=(r,t) ->cont_r r ->P t.
Hypothesis HTag:forall o f args s dst label key h,reached_av W root start(panLang.Call o f args)s ->o=Some(dst,Some(label,(key,h))) ->label<>YdJh.
Hypothesis GlobalRet:forall o f args s name h,reached_av W root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->forall(u t:state 64 F)val,memory t=memory u ->globals t=globals u|+ (name,val) ->P u ->P t.
Hypothesis Fam:forall p s f args b ls rt o z,reached_av W root start p s ->W f=true ->YN p f args ->entry_call s f args b ls rt ->P s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->fam_ok o ->P z.
End RunInvCont.
End RunInvCont.
Module Qot.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdf QcL QQ Qfi QoA QyX QdP QnG.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import Qh0 QYL QaC Qg5 Qo8.
Import string.
Import mlstring.
Import QN QT Qgu.
Import Ast.
Import Qyo QaZ Qyv QkK QlQ Q26 QcL QaO QBw Qec QBV Qa0 QaC Q2d QaY Qa1T.
Import backend_common.
Import Qadv QdU Qaw Qbc QrX Qmt Qrt QaB QaG QaL Qadw Qae1 QY Qae2 Qsr Qhv Qbe Qah Qnr QbX Qak.
Local Opaque evaluate Yh.
 
Lemma YdJk {F}(s t:state 64 F)ae ve a:evaluate(panLang.Store ae ve,s)=(None,t) ->eval s ae=Some(ValWord a) ->
(forall v,eval s ve=Some v ->exists w,v=ValWord w) ->globals t=globals s/\locals t=locals s/\code t=code s/\exists w,eval s ve=Some(ValWord w) /\memory t a=Word w/\forall b,b<>a ->memory t b=memory s b.
Proof.
intros E A V;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E.
destruct(eval s ve)as[v|]eqn:Ve in E;[|discriminate E];destruct(V v Ve)as(w& ->);cbn[ValWord]in E.
destruct(mem_stores _ _ _ _)as[mm|]eqn:Sm in E;[|discriminate E];injection E as<-.
cbn[globals locals code memory set_memory];split;[reflexivity|split;[reflexivity|split;[reflexivity|exists w;split;[exact Ve|split]]]].
- exact(YdJH _ _ _ _ _ Sm).
- intros b N;refine(YCn _ _ _ _ _ _ _ Sm);cbn[flatten ValWord misses_words];split;[exact N|exact Logic.I].
Qed.
Lemma YdJl {F}(s t:state 64 F)g e1 e2 rv:evaluate(Seq(If g(panLang.Return e1)panLang.Skip)(panLang.Return e2),s)=(Some(panSem.Return rv),t) ->memory t=memory s/\globals t=globals s.
Proof. intro R;destruct(Y5B s t g(panLang.Return e1)(panLang.Return e2)rv eq_refl R)as(w&_&B);destruct(bool_decide _)in B;exact(YdJK _ _ _ _ B). Qed.
Theorem YQC {F}(e t:state 64 F)ev len rv:code e=Yh ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->Yj e ev 32=panSem.Word len ->evaluate(Yi guestFn_extend_memory_cost2,e)=(Some(panSem.Return rv),t) ->memory t=memory e/\globals t=globals e.
Proof.
intros C Ev Cell Run.
assert(Rd:@read_env F(arithmetic_reader 8))by exact(YbV 8).
assert(R1:arithmetic_reader 8(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail& ->).
rewrite C in Look.
pose proof(Rd _ R1 vs pc ls rt Look _ _ _(C:code(set_locals ls(dec_clock e))=Yh)Body)as MG1;unfold Yy in MG1;injection MG1 as M1 G1.
enough(K:memory u=memory e/\globals u=globals e)by(unfold YcQ;cbn[memory globals set_locals];exact K).
lazymatch type of Tail with evaluate(_,?st)=_=>set(m1:=st)in Tail end.
assert(Mm1:memory m1=memory e)by(unfold m1;cbn[memory globals set_var set_locals];rewrite M1;reflexivity).
assert(Gm1:globals m1=globals e)by(unfold m1;cbn[memory globals set_var set_locals];rewrite G1;reflexivity).
assert(Cm1:code m1=Yh)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Body);exact C).
clearbody m1.
lazymatch type of Tail with evaluate(Seq(If ?g ?ea panLang.Skip)?lb,?st)=(_,?tt)=>destruct(Y5B st tt g ea lb rv eq_refl Tail)as(w&_&B)end.
destruct(bool_decide _)in B;[|destruct(YdJK _ _ _ _ B)as(Mu&Gu);rewrite Mu,Gu;exact(conj Mm1 Gm1)].
destruct(returned_decl _ _ _ _ _ _ _ B)as(sv&u2&Read&B2& ->).
cbn[memory globals set_locals].
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite Gm1;exact Ev).
pose proof(ev_load m1 ev 32 sv len Ev1 Read ltac:(unfold Yj;rewrite Mm1;exact Cell))as ->.
lazymatch type of B2 with evaluate(_,?st)=_=>set(en:=st)in B2 end.
assert(Ven:FLOOKUP(locals en)(strlit "saved")=Some(ValWord len))by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Gen:globals en=globals e)by(unfold en;cbn[globals set_var set_locals];exact Gm1).
assert(Men:memory en=memory e)by(unfold en;cbn[memory set_var set_locals];exact Mm1).
assert(Cen:code en=Yh)by(unfold en;cbn[code set_var set_locals];exact Cm1).
clearbody en.
lazymatch type of B2 with evaluate(Seq ?st _,_)=_=>destruct(YaD st _ _ _ _ eq_refl B2)as(v1&First&After)end.
destruct(YdJk _ _ _ _ _ First(YdC en(strlit "ev")ev 32 ltac:(rewrite Gen;exact Ev))
(fun v H=>YdAl en(Op asm.Add[Var Local(strlit "saved");RField 1(Var Local(strlit "a"))])v eq_refl H))as(Gv1&Lv1&Cv1&w1&_&_&Mv1).
destruct(Ybb _ _ _ _ _ _ _ _ After)as(vs2&pc2&ls2&rt2&val2&z2&u3&Args2&Look2&Body2&Tail2& ->).
rewrite Cv1,Cen in Look2.
assert(Cv1':code v1=Yh)by(rewrite Cv1;exact Cen).
pose proof(Rd _ R1 vs2 pc2 ls2 rt2 Look2 _ _ _(Cv1':code(set_locals ls2(dec_clock v1))=Yh)Body2)as MG2;unfold Yy in MG2;injection MG2 as M2 G2.
cbn[memory globals set_locals].
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(m2:=st)in Tail2 end.
assert(Mm2:memory m2=memory v1)by(unfold m2;cbn[memory set_var set_locals];rewrite M2;reflexivity).
assert(Gm2:globals m2=globals e)by(unfold m2;cbn[globals set_var set_locals];rewrite G2;cbn[globals set_locals dec_clock set_clock];rewrite Gv1;exact Gen).
assert(Vm2:eval m2(Var Local(strlit "saved"))=Some(ValWord len)).
{ unfold m2;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|rewrite Lv1;exact Ven]. }
clearbody m2.
lazymatch type of Tail2 with evaluate(Seq ?st _,_)=_=>destruct(YaD st _ _ _ _ eq_refl Tail2)as(v2&Second&Last)end.
destruct(YdJk _ _ _ _ _ Second(YdC m2(strlit "ev")ev 32 ltac:(rewrite Gm2;exact Ev))
(fun v H=>ltac:(rewrite Vm2 in H;injection H as<-;exists len;reflexivity)))as(Gv2&_&_&w2&Vw2&At2&Mv2).
rewrite Vm2 in Vw2;injection Vw2 as<-.
destruct(YdJl _ _ _ _ _ _ Last)as(Mu3&Gu3).
unfold YcQ;cbn[memory globals set_locals];rewrite Mu3,Gu3,Gv2,Gm2;split;[|reflexivity].
apply functional_extensionality;intro b.
destruct(decide(b=(ev+n2w 32)%w))as[->|N].
- rewrite At2;unfold Yj in Cell;rewrite Cell;reflexivity.
- rewrite(Mv2 b N),Mm2,(Mv1 b N),Men;reflexivity.
Qed.
Import QJ Quq RunInvCont QsE Qfb.
Example cost2_tags:YeH(strlit "extend_memory_cost2")=true/\YdJj(strlit "extend_memory_cost2")=true.
Proof. split;vm_compute;reflexivity. Qed.
 
End Qot.
Module HandlerCont.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import Qbw QjO Qax Qmt Qbj Qtw Qadw QXY QOI Qrt.
Import alist.
Import QqR Qnr Qq3 QoZ QlP QJ QbX QZ QoI QsB QAL Qdu QEa Qag Qbt Qady QA5 QEm QkY.
Import Qax RunInv RunInvCont QsE Qfb Quq QsH Qgk QdZ Qei Qc7.
 
Definition YdJm(p:prog 64):bool:=match p with panLang.Call(Some(_,Some(label,_)))_ _=>bool_decide(label=YdJh) |_=>false end.
 
Section HandlerCont.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis Code:code start=Yh.
Hypothesis HX:excludes_site YdJm(fun _=>true)root=true.
Hypothesis LeafC:forall q u r t,reached_av hw root start q u ->is_leaf q=true ->Y0r ev rec u ->evaluate(q,u)=(r,t) ->cont_r r ->Y0r ev rec t.
Hypothesis GlobalC:forall o f args s name h,reached_av hw root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->forall(u t:state 64 F)val,memory t=memory u ->globals t=globals u|+ (name,val) ->Y0r ev rec u ->Y0r ev rec t.
Hypothesis EmC:forall p s args b ls rt o z,reached_av hw root start p s ->YN p(strlit "extend_memory")args ->entry_call s(strlit "extend_memory")args b ls rt ->Y0r ev rec s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->fam_ok o ->Y0r ev rec z.
Hypothesis SpC:forall p s args b ls rt o z,reached_av hw root start p s ->YN p(strlit "stack_push")args ->entry_call s(strlit "stack_push")args b ls rt ->Y0r ev rec s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->fam_ok o ->Y0r ev rec z.
End HandlerCont.
End HandlerCont.
Module HandlerFam3.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import Qbw QjO Qax Qmt Qbj Qtw Qadw QXY QOI Qrt.
Import alist.
Import QqR Qnr Qq3 QoZ QlP QJ QbX QZ QoI QsB QAL Qdu QEa Qag Qbt Qady QA5 QEm QkY.
Import Qax RunInv RunInvCont QsE Quq HandlerCont Qot QdZ Qc7 Qux.
 
Definition hw3(f:funname):bool:=hw f||bool_decide(f=strlit "extend_memory_cost2").
Section HandlerFam3.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis Code:code start=Yh.
Hypothesis HX:excludes_site YdJm(fun _=>true)root=true.
Hypothesis Fr:YH ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis LeafC:forall q u r t,reached_av hw3 root start q u ->is_leaf q=true ->Y0r ev rec u ->evaluate(q,u)=(r,t) ->cont_r r ->Y0r ev rec t.
Hypothesis GlobalC:forall o f args s name h,reached_av hw3 root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->forall(u t:state 64 F)val,memory t=memory u ->globals t=globals u|+ (name,val) ->Y0r ev rec u ->Y0r ev rec t.
Hypothesis SiteEm:forall p s args b ls rt,reached_av hw3 root start p s ->YN p(strlit "extend_memory")args ->entry_call s(strlit "extend_memory")args b ls rt ->Y0r ev rec s ->YdIB(set_locals ls(dec_clock s)) /\Yd8(w2n rec)(globals s).
Hypothesis SiteSp:forall p s args b ls rt,reached_av hw3 root start p s ->YN p(strlit "stack_push")args ->entry_call s(strlit "stack_push")args b ls rt ->Y0r ev rec s ->mapped s/\Ygu s ev/\Yd8(w2n rec)(globals s).
End HandlerFam3.
End HandlerFam3.
Module Qm8.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import Qbw QjO Qax Qmt Qbj Qtw Qadw QXY QOI Qrt.
Import alist.
Import QqR Qnr Qq3 QoZ QlP QJ QbX QZ QoI QsB QAL Qdu QEa Qag Qbt Qady QA5 QEm QkY.
Import QaeI Qtg QaeJ QaeK RunInv RunInvCont Quq HandlerFam3 QrG.
 
Definition pkey(k:mlstring):bool:=bool_decide(k=strlit "ev")||bool_decide(k=strlit "cur_cont")||bool_decide(k=strlit "frame_mem_ptr").
Definition YdJn(p:prog 64):bool:=keeps_key(strlit "ev")(fun _=>false)p&&keeps_key(strlit "cur_cont")(fun _=>false)p&&keeps_key(strlit "frame_mem_ptr")(fun _=>false)p.
Definition gmark(p:prog 64):bool:=(is_leaf p&&negb(YdJn p&&Ypt p))||match p with panLang.Call(Some(Some(Global,k),_))_ _=>pkey k|_=>false end.
Definition lmark(p:prog 64):bool:=field_mark p||smark p||gmark p.
Definition w4(f:funname):bool:=hw3 f||bool_decide(f=strlit "set_retdata").
Fixpoint callees_l(p:prog 64):list funname:=match p with panLang.Call o f _=>f::(match o with Some(_,Some(_,(_,h)))=>callees_l h|_=>[]end)
|panLang.DecCall _ _ f _ b=>f::callees_l b|panLang.Seq a b|panLang.If _ a b=>callees_l a++callees_l b|panLang.While _ a|panLang.Dec _ _ _ a=>callees_l a|_=>[]end.
Definition memb(f:funname)(l:list funname):=existsb(fun g=>bool_decide(g=f))l.
Definition bad0:=Eval vm_compute in map fst(filter(fun it=>negb(w4(fst it)||excludes_site lmark(fun _=>true)(fst(snd(snd it)))))(functions guestAst)).
Definition up(d:list funname):list funname:=map fst(filter(fun it=>memb(fst it)d||(negb(w4(fst it))&&existsb(fun g=>memb g d)(callees_l(fst(snd(snd it))))))(functions guestAst)).
Definition dset:=Eval vm_compute in Nat.iter 40 up bad0.
Definition lallow(f:funname):bool:=negb(memb f dset).
 
Section AvMarkA.
Context(mark:prog 64->bool)(allow W:funname->bool).
Hypothesis Tab:forallb(fun it=>W(fst it)||negb(allow(fst it))||excludes_site mark allow(fst(snd(snd it))))(functions guestAst)=true.
Lemma YdJo(fs:list(funname*(list(varname*shape)*(prog 64*shape))))f ps body sh:forallb(fun it=>W(fst it)||negb(allow(fst it))||excludes_site mark allow(fst(snd(snd it))))fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(body,sh)) ->W f=false ->allow f=true ->excludes_site mark allow body=true.
Proof.
intros T G E A;rewrite FLOOKUP_FUPDATE_LIST in G;destruct(ALOOKUP _ _)as[v|]eqn:H;[|discriminate G];injection G as ->.
apply ALOOKUP_In in H;apply List.in_rev in H;rewrite forallb_forall in T;specialize(T _ H).
cbn[fst snd]in T;rewrite E,A in T;exact T.
Qed.
Lemma YdJp f ps body sh:FLOOKUP Yh f=Some(ps,(body,sh)) ->W f=false ->allow f=true ->excludes_site mark allow body=true.
Proof. exact(YdJo(functions guestAst)f ps body sh Tab). Qed.
Local Opaque Yh.
Lemma YdJq {F}(s:state 64 F)f args b ls rt:code s=Yh ->entry_call s f args b ls rt ->W f=false ->allow f=true ->excludes_site mark allow b=true.
Proof.
intros C(vs&_&L&_)E A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yh f)as[[ps[body sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YdJp f ps body sh D E A).
Qed.
Lemma YdJr {F} p(s:state 64 F)q u:code s=Yh ->child_run p s q u ->~YdC0 W p s q u ->excludes_site mark allow p=true ->excludes_site mark allow q=true.
Proof.
intros C Step NE;destruct Step;cbn[excludes_site];intros Q;repeat rewrite andb_true_iff in Q;try solve[tauto|destruct(negb _);tauto].
- destruct(W f)eqn:Ef.
+destruct kind as[[dst[[tag[k h]]|]]|];try(exfalso;apply NE;exists f,args,ls,rt;split;[exact Ef|split;[split;reflexivity|split;[exact H|split;[reflexivity|exact Logic.I]]]]).
destruct(classic(body=h))as[->|Ne];[repeat rewrite andb_true_iff in Q;tauto|].
exfalso;apply NE;exists f,args,ls,rt;split;[exact Ef|split;[split;reflexivity|split;[exact H|split;[reflexivity|exact Ne]]]].
+assert(Af:allow f=true)by(destruct kind as[[dst[[tag[k h]]|]]|];repeat rewrite andb_true_iff in Q;tauto).
exact(YdJq s f args body ls rt C H Ef Af).
- destruct(W f)eqn:Ef.
+destruct(classic(body=q))as[->|Ne];[tauto|].
exfalso;apply NE;exists f,args,ls,rt;split;[exact Ef|split;[split;reflexivity|split;[exact H|split;[reflexivity|exact Ne]]]].
+exact(YdJq s f args body ls rt C H Ef ltac:(tauto)).
Qed.
Theorem YdJs {F} root(start:state 64 F)q u:code start=Yh ->excludes_site mark allow root=true ->reached_av W root start q u ->mark q=false.
Proof.
intros C Root R;assert(Q:excludes_site mark allow q=true).
{ induction R;[exact Root|eapply YdJr;[exact(YP _ _ C _ _(Y4V _ _ _ _ _ R))|exact H|exact H0|exact IHR]]. }
destruct q;cbn[excludes_site]in Q;apply andb_true_iff in Q as[Q _];apply Bool.negb_true_iff;exact Q.
Qed.
End AvMarkA.
 
Section LeafSitesSec.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis Code:code start=Yh.
Hypothesis Root:excludes_site lmark lallow root=true.
Hypothesis Dr:decls_good Yn4 root=true.
Hypothesis Dd:decls_good YdHX root=true.
Hypothesis Gs:Ysd Yn4 start.
Hypothesis Gd:Ysd YdHX start.
Hypothesis Es:YKN start.
Hypothesis Fr:YH ev.
Hypothesis ResRaw:forall de dv u dst v,reached_av hw3 root start(panLang.Store de dv)u ->Yju de=None ->Y0r ev rec u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->forall a,YdJg ev a ->misses_words a dst(flatten v).
Hypothesis ResByte:forall de dv u dst,reached_av hw3 root start(StoreByte de dv)u ->Y0r ev rec u ->eval u de=Some(ValWord dst) ->forall a,YdJg ev a ->a<>byte_align dst.
 
End LeafSitesSec.
End Qm8.
Module QEW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH QyC Qaa Qbt Qap Qut QlP Qdu QoZ QoI QqR QyG QEa Qmz Qc7 Qno QbD Qkp Qsc Qco Qss QkV Qax QAY QEV QEb QE8 Qgp QEm Qfb QIJ QIO.
Import Parameters.
Import alignment.
 
Definition YdJt:exp 64:=panLang.Cmp Lower(panLang.Const(n2w 1024))(panLang.Load One(increment(strlit "cm")(n2w 128))).
Definition YdJu:prog 64:=panLang.Call(Some(None,None))(strlit "frame_open")[Var Local(strlit "cm");Var Local(strlit "kind")].
Example start_child_exn_shape:Yi guestFn_start_child=Dec(strlit "csnap")One(panLang.Const(n2w 0))(Seq Ygi(Seq(If YdJt(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq YdJu YmI)))).
Proof. vm_compute;reflexivity. Qed.
Lemma YJS {F} a b(s t:state 64 F)r:evaluate(Seq a b,s)=(r,t) ->
(exists r',r=Some r' /\evaluate(a,s)=(Some r',t)) \/exists u,evaluate(a,s)=(None,u) /\evaluate(b,u)=(r,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(a,s))as[[r'|]u]eqn:A;intros E.
- injection E as<- <-;left;exists r';auto.
- right;exists u;auto.
Qed.
Lemma YdJv {F} g eid x(u t:state 64 F)r:evaluate(If g(Raise eid x)panLang.Skip,u)=(r,t) ->memory t=memory u/\globals t=globals u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];repeat match goal with|-context[match ?y with _=>_ end]=>destruct y end;try(rewrite evaluate_eqn;cbn[evaluate_body]);repeat match goal with|-context[match ?y with _=>_ end]=>destruct y end;intros E;injection E as _<-;split;reflexivity.
Qed.
Import Qmv Qmz Qkp QkV.
Theorem marked_start_child_evm_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:YdBc Rr fs_ok)root(start s t:state 64 F)x base oev ocont rec0 ev0:code start=Yh ->Ypt root=true ->decls_good Yn4 root=true ->Ysd Yn4 start ->YKN start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yi guestFn_start_child)s ->mapped s ->Ywi s base oev ocont rec0 ev0 ->Yd8(w2n rec0)(globals s) ->
(forall p w rec,Rr p w ->YXQ p=true ->excludes_site YDc neutral p=true ->check_live false p=true ->Yqq p ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->Yd8(w2n rec)(globals w) ->Y6l p w) ->evaluate(Yi guestFn_start_child,s)=(Some(Exception evm_tag x),t) ->Ywi t base oev ocont rec0 ev0/\Yd8(w2n rec0)(globals t).
Proof.
intros C0 Qr Dr Gs Es Sub R0 Map Placed Order ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct start_child_fragments as(Fp&Dp&Xp&Lp&_).
destruct frame_start_fragment as(_&_&_&Xmp).
assert(GlR:forall p w,reached root start p w ->Ysd Yn4 w)by(intros p w P;exact(proj1(YcM6 Yn4 guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YKN w).
{ intros p w P;destruct Es as(y&Gy&Sy);destruct(YdB9 root start p w _ _ P Gy)as(z&Gz&Sz);exists z;split;[exact Gz|congruence]. }
rewrite start_child_exn_shape in E,R,R0.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ s))as[o u]eqn:B;injection E as -> <-.
set(s0:=set_locals(locals s|+ (strlit "csnap",ValWord(n2w 0)))s)in B.
assert(Rs0:reached root start(Seq Ygi(Seq(If YdJt(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq YdJu YmI))))s0)by(eapply reached_child;[exact R|exact(dec_run(strlit "csnap")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
assert(Rp:reached root start Ygi s0)by(eapply reached_child;[exact Rs0|apply seq_left_run]).
assert(RrS0:Rr(Seq Ygi(Seq(If YdJt(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq YdJu YmI))))s0)by(eapply Cl;[exact R0|exact(dec_run(strlit "csnap")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)|intros;discriminate|intros;discriminate]).
assert(RrP:Rr Ygi s0)by(eapply Cl;[exact RrS0|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(P0:Ywi s0 base oev ocont rec0 ev0)by exact(YJK s s0 _ _ _ _ _ eq_refl eq_refl Placed).
assert(C1:code s0=Yh)by exact C.
assert(Inv:forall u r,evaluate(Ygi,s0)=(r,u) ->Y7z r ->Ywi u base oev ocont rec0 ev0/\Yd8(w2n rec0)(globals u)).
{ intros u1 r A Hr;split;[exact(proj1(YdBZ Ygi s0 s0 u1 Ygi r base oev ocont rec0 ev0 C1(Y19 root start _ _ C0 Qr Rp)(reached_root _ _)Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0(ResF Ygi s0 rec0 RrP Fp Xp Lp YdBh(proj1(proj2 P0))Order)A))|].
exact(YY7 Ygi s0 u1(w2n rec0)r C1 Xp Lp YdBh Order A Hr). }
assert(Fin:Ywi u base oev ocont rec0 ev0/\Yd8(w2n rec0)(globals u)).
{ destruct(YJS _ _ _ _ _ B)as[(r' &Er&A)|(u1&A&B2)].
- injection Er as<-;exact(Inv u _ A I).
- destruct(Inv u1 None A I)as(P1&O1).
destruct(YJS _ _ _ _ _ B2)as[(r' &_&G)|(u2&G&B3)].
+destruct(YdJv _ _ _ _ _ _ G)as(Mg&Gg).
split;[exact(YJK u1 u _ _ _ _ _ Mg Gg P1)|unfold Yd8 in*;rewrite Gg;exact O1].
+exfalso;destruct(YdJv _ _ _ _ _ _ G)as(Mg&Gg).
assert(Cu2:code u2=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ G),(evaluate_code_invariant _ _ _ _ A);exact C1).
destruct(YJS _ _ _ _ _ B3)as[(r' &_&Sk)|(u3&Sk&B4)].
*rewrite evaluate_eqn in Sk;discriminate Sk.
*rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(YJS _ _ _ _ _ B4)as[(r' &Eq&Op)|(u4&Op&Af)].
-- injection Eq as<-.
exact(YjE(YdJu,u2)Cu2 ltac:(vm_compute;reflexivity)_ _ Op x eq_refl).
-- assert(Cu4:code u4=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Op);exact Cu2).
exact(YdBt u4 u x Cu4 Af). }
destruct Fin as(Pu&Ou);split;[refine(YJK u _ _ _ _ _ _ _ _ Pu);reflexivity|exact Ou].
Qed.
End QEW.
Module QsF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH QyC Qaa Qbt Qap Qut QlP Qdu QoZ QoI QqR QyG QEa Qmz Qc7 Qno QbD Qkp Qsc Qco Qss QkV Qax QAY QEV QEb QE8 Qgp QEm Qfb QIJ QIO QEW Qao.
Import Parameters.
Import alignment.
Import LowCells QbX Qacp QaCv Qax.
Import list.
Import alist.
Open Scope N_scope.
 
Import Qq3 Qmz Qkp Qix Qc7 QkV Qax Qdu Qaa QEV QAY QlP QEa Qag.
Open Scope N_scope.
 
Theorem YdJw {F} root(en s:state 64 F)cap(obs:prog 64->bool)p:forallb(YaG obs Yl4)(functions guestAst)=true ->code en=Yh ->excludes_site YDc neutral root=true ->check_live false root=true ->Yqq root ->Yd8 cap(globals en) ->reached root en p s ->obs p=true ->Yd8 cap(globals s).
Proof.
intros Tab C Ex Lv Sf Init Path Mark.
assert(Prior:YdBK root en cap 0).
{ intros st sh tail Visit _;exact(YdBR root en st cap _ C Ex Lv Sf Init Visit ltac:(cbn[YdBG];apply bool_decide_spec;reflexivity)). }
assert(Track:(Yqq p/\Yd8 cap(globals s)) \/excludes_site obs Yl4 p=true).
{ clear Mark;induction Path.
- left;split;[exact Sf|exact Init].
- pose proof(YP _ _ C _ _ Path)as Cs.
destruct IHPath as[(Safe&Range)|Closed].
+destruct(YbLP _ _ _ _ H Cs Safe)as[Child|Writer].
*left;split;[exact Child|exact(YdBO root en C Ex Lv cap 0 Prior _ _ _ _ Path Safe Range H(N.le_0_l _))].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(Yer obs Yl4 Tab _ _ _ _ _ _ Cs Enter(YbLR f In)).
+right;exact(YDu obs Yl4 Tab _ _ _ _ Cs H Closed). }
destruct Track as[(_&V)|X];[exact V|].
pose proof(YaU _ _ Tab p s p s(YP _ _ C _ _ Path)X(reached_root _ _));congruence.
Qed.
 
Theorem YdJx {F} W(p:prog 64)(st:state 64 F)f args pc ls rt rec:code st=Yh ->(forall g,W g=true ->neutral g=true) ->forallb(YaG(w_call W)Yl4)(functions guestAst)=true ->neutral f=true ->YN p f args ->entry_call st f args pc ls rt ->excludes_site YDc neutral p=true ->check_live false p=true ->Yqq p ->FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->Yd8(w2n rec)(globals st) ->YdC8 W pc(set_locals ls(dec_clock st)) ->
(forall p' s' g args' q ls' rt',reached_av W pc(set_locals ls(dec_clock st))p' s' ->W g=true ->YN p' g args' ->entry_call s' g args' q ls' rt' ->forall ev c,FLOOKUP(globals s')(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s')(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->Yd8(w2n rec)(globals s') ->YKl rec ev c ->Ye0 q(set_locals ls'(dec_clock s'))c) ->Y6l pc(set_locals ls(dec_clock st)).
Proof.
intros C Wn Tab N Here Entry Xc Lc Sf Cc O ResAv Sum.
assert(Ce:code(set_locals ls(dec_clock st))=Yh)by exact C.
assert(Edge:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
apply(YdC9 W pc _ Ce Wn ResAv).
intros p' s' g args' q ls' rt' Ap Wg Here' Entry' rec' ev c Ev Cc' Fr B Mc.
pose proof(Y4V W _ _ _ _ Ap)as R'.
destruct(YcLv st f args pc ls rt _ s' C N Entry R')as(_&Gc).
rewrite Gc,Cc in Cc';injection Cc' as<-.
assert(Path:reached p st p' s')by exact(Yn _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)R').
assert(Mark:w_call W p'=true).
{ destruct p';cbn[YN]in Here';try contradiction;destruct Here' as[->_];exact Wg. }
pose proof(YdJw p st s'(w2n rec)(w_call W)p' Tab C Xc Lc Sf O Path Mark)as O'.
exact(Sum p' s' g args' q ls' rt' Ap Wg Here' Entry' ev c Ev(eq_trans Gc Cc)Fr B O' Mc).
Qed.
 
Definition YdJy {F} W root(start:state 64 F):=forall p s g args q ls rt,reached_av W root start p s ->W g=true ->YN p g args ->entry_call s g args q ls rt ->forall rec ev c,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->Yd8(w2n rec)(globals s) ->YKl rec ev c ->Ye0 q(set_locals ls(dec_clock s))c.
Section Points.
Context {F:Type}(W:funname->bool)(root:prog 64)(start:state 64 F).
Hypothesis C0:code start=Yh.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Tab:forallb(YaG(w_call W)Yl4)(functions guestAst)=true.
Hypothesis ResA:YdC8 W root start.
Hypothesis Sum:YdJy W root start.
 
Theorem YdJz p s rec:reached_av W root start p s ->YXQ p=true ->excludes_site YDc neutral p=true ->check_live false p=true ->Yqq p ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yd8(w2n rec)(globals s) ->Y6l p s.
Proof.
intros Ap Fn Xs Lv Sf Cc O.
pose proof(YP _ _ C0 _ _(Y4V _ _ _ _ _ Ap))as Cs.
destruct neutral_frame_globals as(_&Gcc);unfold YXQ in Fn;apply Bool.andb_true_iff in Fn as(_&Kcc).
apply(YdC9 W p s Cs Wn(YdCB W root start p s ResA Ap)).
intros p' s' g args' q ls' rt' Ap' Wg Here' Entry' rec' ev c Ev Cc' Fr B Mc.
pose proof(Y4V _ _ _ _ _ Ap')as R'.
assert(Cs':FLOOKUP(globals s')(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(proj2(Yal(strlit "cur_cont")neutral Gcc p s p' s' Cs Kcc R'));exact Cc. }
rewrite Cs' in Cc';injection Cc' as<-.
assert(Mark:w_call W p'=true)by(destruct p';cbn[YN]in Here';try contradiction;destruct Here' as[->_];exact Wg).
exact(Sum p' s' g args' q ls' rt'(YdCA W root start p s p' s' Ap Ap')Wg Here' Entry' rec ev c Ev Cs' Fr B(YdJw p s s'(w2n rec)(w_call W)p' Tab Cs Xs Lv Sf O R' Mark)Mc).
Qed.
 
 
Theorem YdK0 p st f args pc ls rt rec:reached_av W root start p st ->W f=true ->YN p f args ->entry_call st f args pc ls rt ->FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->Yd8(w2n rec)(globals st) ->Y6l pc(set_locals ls(dec_clock st)).
Proof.
intros Ap Wf Here Entry Cc O.
pose proof(YP _ _ C0 _ _(Y4V _ _ _ _ _ Ap))as Cs.
pose proof(Wn f Wf)as N.
assert(S:forall rec' ev c,FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec') ->FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec'+104<=w2n ev ->YKl rec' ev c ->Ye0 pc(set_locals ls(dec_clock st))c).
{ intros rec' ev c Cc' Ev Fr B Mc;rewrite Cc in Cc';injection Cc' as<-.
exact(Sum p st f args pc ls rt Ap Wf Here Entry rec ev c Ev Cc Fr B O Mc). }
split.
- intros dst_e val_e u dst v rec' ev R _ _ Ev Cc' Fr B D V a Ma.
destruct(YcLv st f args pc ls rt _ u Cs N Entry R)as(Ge&Gc);rewrite Gc in Cc';rewrite Ge in Ev.
exact(proj1(S rec' ev a Cc' Ev Fr B Ma)_ _ _ _ _ R D V).
- intros dst_e val_e u dst rec' ev R Ev Cc' Fr B D a Ma.
destruct(YcLv st f args pc ls rt _ u Cs N Entry R)as(Ge&Gc);rewrite Gc in Cc';rewrite Ge in Ev.
exact(proj2(S rec' ev a Cc' Ev Fr B Ma)_ _ _ _ R D).
Qed.
End Points.
End QsF.
Module SiteEm.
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
Import Qat QaE QT QN QpL Qgk Qak QaZ.
Open Scope N_scope.
Import QU QQ QY QhO QcY Qap Qa8 Qxd QBX Qmt QiO QaL QaG Qa5 Qa0 QaO Qom QqV Ql8 QaY Qay QJ QeY Qyj Qks QnT Qrl QaN Qbp Qcf Qah QcD QB6 Qk5 Qbl Qa4 Qbf Qaw QeD QcH Qe8 QkU Qam Qth.
Import alignment.
Import QuB QC3 QDj Qaf Qab Qaa Qau Qby Qcx QgQ Qaj QZ Qgp QiW QbD QnT QG QbG QJ.
Import SourceSemantics Parameters.
Import QCz Qqi QtM QEK QDQ QCL Qae QbY.
Import Qa2 QcZ Qo1 Qkl Qce Qbh Qbg QwR QCT QDI QdE QhF Qb5 QiZ QDE Qag ProtectedGlobal Qas Qa3 Qfh Qcp.
Import QF3 QdV QBt QGY Qgw QHk Qeg QmH QHc Qk3 Qxy Qac Qah QHd QjI Qf1 QBP Qpa Qk7 QaN Qbp QkI QE0 QbU Qpg QEk Qao Qbu QAs QE1 QK6 QHu QM1 Qh7 Q3H.
Import Qbw QjO Qax Qmt Qbj Qtw Qadw QXY QOI Qrt.
Import alist.
Import QqR Qnr Qq3 QoZ QlP QJ QbX QZ QoI QsB QAL QEa Qag Qbt Qady QA5 QEm QkY Qtd Qux Qm8 QsF Qc7 Qix Qkp QkV Qmz Qdu.
 
Definition YdK1(f:funname):bool:=negb(bool_decide(f=strlit "extend_memory")).
Definition cm_w2(f:funname):bool:=memb f YdHu.
Example em_mark_table:forallb(fun it=>cm_w2(fst it)||negb(YdK1(fst it))||excludes_site YPG YdK1(fst(snd(snd it))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yru f l:memb f l=true ->In f l.
Proof. induction l as[|g l IH];cbn;[discriminate|intros H;apply orb_true_iff in H as[H|H];[apply bool_decide_spec in H;left;exact H|right;exact(IH H)]]. Qed.
Theorem YdK2 {F} root(start e:state 64 F):code start=Yh ->excludes_site YPG YdK1 root=true ->reached root start Yda e ->YdIB e.
Proof.
intros C X R;destruct(YdC5 cm_w2 root start _ _ R)as[A|(body&e0&Fc&In)].
- exfalso;pose proof(YdJs YPG YdK1 cm_w2 em_mark_table root start _ _ C X A)as M.
assert(Mk:YPG Yda=true)by reflexivity;congruence.
- destruct Fc as(p&s&f&args&ls&rt&Ap&Wf&Here&Entry& ->).
pose proof(YP _ _ C _ _(Y4V _ _ _ _ _ Ap))as Cs.
pose proof Entry as(vs&_&L&_);unfold lookup_code in L;rewrite Cs in L.
destruct(FLOOKUP Yh f)as[[ps[b sh]]|]eqn:Fn;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YdIH f ps b sh _ e(Yru f YdHu Wf)Fn(Cs:code(set_locals ls(dec_clock s))=Yh)In).
Qed.
End SiteEm.
Module Qum.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QdZ.
Import Qbe Qmo Qq3 PlacedSites Quq QrG QsH Qgk QeU QjV QkX QkP QbU Qbt Qa2 QiX Qki Qqe Qc7 Qa5 QcY Qbl RunInvCont QsE Qfb Qot SiteEm Qs2 Qs7 Qtd Qux Qh7 Qhv Qsr Qax Qtw.
Local Opaque Yh guestAst evaluate dispatcher.
 
Definition pcomp {F}(ev rec:word 64)(x:state 64 F):=placed_at ev x/\Y0r ev rec x/\Yd8(w2n rec)(globals x).
Definition bnd2(f:funname):bool:=YcH f||bool_decide(f=strlit "extend_memory")||bool_decide(f=strlit "extend_memory_cost2").
Lemma YdK3 {F} site f args(x:state 64 F)p ls rt:YN site f args ->entry_call x f args p ls rt ->child_run site x p(set_locals ls(dec_clock x)).
Proof.
intros Here Enter;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
Qed.
Section CompWriters.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site YPG YdK1 root=true.
End CompWriters.
 
End Qum.
Module Qr0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QdZ.
Import Qbe Qmo Qq3 PlacedSites Quq QrG QsH Qgk QeU QjV QkX QkP QbU Qbt Qa2 QiX Qki Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE Qfb Qot Qs2 Qs7 Qtd Qux Qh7 Qhv Qsr Qax Qtw.
Import Qm8 SiteEm.
Local Opaque Yh guestAst evaluate dispatcher.
 
Definition YdK4:=map strlit["alloc";"memcpy";"u256_to_be32";"heap_release";"to_address_masked";"warm_after_charge";"keccak256";"buffer_read";
"stack_swap_positions";"warm_storage_key";"is_warm_storage_key";"charge_state_gas";"htab_set";"st_be64";"st_be32";"u256_div";"u256_sdiv";
"u256_mod";"u256_smod";"u256_addmod";"u256_mulmod";"log_append";"get_transient_storage";"set_transient_storage";"track_ancestor_access";
"calculate_blob_gas_price";"warm_address";"emit_transfer_log";"get_code";"acct_empty";"set_retdata";"credit_state_gas_refund";"acct_copy";
"modify_state_commit";"rlp_encode_bytes";"rlp_encode_word";"rlp_encode_list_header";"compute_contract_address";"compute_create2_contract_address"].
Definition hk(f:funname):bool:=memb f YdK4.
Definition hcell(ev a:word 64):Prop:=YdJg ev a \/a=(ev+n2w 16)%w.
Section HeapWriters.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site YPG YdK1 root=true.
Hypothesis HeapRes:forall site f args(x:state 64 F)p ls rt,hk f=true ->YN site f args ->reached root start site x ->pcomp ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->Ye0 p(set_locals ls(dec_clock x))a.
End HeapWriters.
End Qr0.
Module Qtj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QdZ.
Import Qbe Qmo Qq3 PlacedSites Quq QrG QsH Qgk QeU QjV QkX QkP QbU Qbt Qa2 QiX Qki Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE Qfb Qot Qs2 Qs7 Qtd Qux Qh7 Qhv Qsr Qax Qtw.
Import Qm8 SiteEm Qr0.
Local Opaque Yh guestAst evaluate dispatcher.
 
Definition YdK5 {F}(x:state 64 F)(ev:word 64):=exists base sp cap fp,Yj x ev 8=panSem.Word base/\Yj x ev 16=panSem.Word sp/\Yj x ev 232=panSem.Word cap/\
w2n sp<=w2n cap/\0<w2n cap<=1024/\scratchStart<=w2n base/\w2n base+32*w2n cap<=w2n ev/\
FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp.
Definition pcore {F}(ev rec:word 64)(x:state 64 F):=YF x ev/\Y0r ev rec x/\YdK5 x ev.
Definition YdK6:=map strlit["get_account";"get_storage";"ext_code_of";"is_account_alive";"account_deployable";"increment_nonce";
"calculate_delegation_cost";"get_account_optional";"get_storage_original";"set_storage";"move_ether";"account_has_storage"].
Definition hk4(f:funname):bool:=hk f||memb f YdK6.
Definition bnd4(f:funname):bool:=bnd2 f||hk4 f.
Section CoreWriters.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site YPG YdK1 root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->YN site f args ->reached root start site x ->Yd8(w2n rec)(globals x).
Hypothesis HeapRes4:forall site f args(x:state 64 F)p ls rt,hk4 f=true ->YN site f args ->reached root start site x ->pcore ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->Ye0 p(set_locals ls(dec_clock x))a.
End CoreWriters.
End Qtj.
Module Qtk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak QeU QjV Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qki Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QkX QdZ QiX Qbe Qmo Qq3.
Import PlacedSites HandlerFam3 Qm8 SiteEm QkP QbU Qax.
Local Opaque Yh guestAst evaluate dispatcher.
 
Definition ROj(j:nat)(p:prog 64):bool:=arithmetic_read_only(arithmetic_reader j)p.
Lemma reader_entry {F}(i:nat)f(s:state 64 F)args body ls rt:code s=Yh ->entry_call s f args body ls rt ->arithmetic_reader(S i)f=true ->ROj i body=true.
Proof.
intros C(vs&_&L&_)Q;cbn[arithmetic_reader]in Q.
destruct(FLOOKUP Yh f)as[[args0[b rt0]]|]eqn:D in Q;[|discriminate Q].
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact Q.
Qed.
 
End Qtk.
Module Qs3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkP QaA Qc0 Qbo QQ Qag ProtectedGlobal QbX Qae Qad Qaa.
Import Qah QcD Qbu QDU Qbn QaU Qbg Qa6 Qao Qab Qaf Qacl Qam Qbk QeF Qe0 QdN Qds QfN Qbe Qq3 Qmo.
 
Definition checked2(SLp:prog 64->bool)(allow:funname->bool):=YeN(fun q=>RO q||SLp q)(YEP allow).
Fixpoint effect_function2(SLp:prog 64->bool)(boundary:funname->bool)(fuel:nat)(f:funname):bool:=if boundary f then true else match fuel with O=>false|S n=>match FLOOKUP Yh f with Some(_,(body,_))=>checked2 SLp(effect_function2 SLp boundary n)body|None=>false end end.
Local Opaque arithmetic_reader Yh guestAst evaluate.
Section YdK7.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->YN site f args ->YcF root start P site f args.
Hypothesis M:mapped start.
Variable SLp:prog 64->bool.
Hypothesis SLP:forall p,SLp p=true ->Yd0 root start P p.
Hypothesis SLnc:forall p(s:state 64 F)q u,SLp p=true ->~child_run p s q u.
Lemma YdK8 p:RO p||SLp p=true ->Yd0 root start(Lift start P)p.
Proof using Type*.
intros Lf x r t At L E Flow;apply orb_true_iff in Lf as[Ro|Sl].
- apply(YZO start P x t);[exact(Ydq _(YbV 5)p Ro x t r(YP _ _(proj1 M)_ _ At)E)|exact L].
- pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Px:P x)by(apply(YdCE start P transfer);[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(SLP p Sl x r t At Px E Flow)as Pt.
exists t;split;[exact Pt|];pose proof(YQ _ _ _ _ E Mx)as Mt.
split;[rewrite(proj2 Mt),(proj2 M);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]].
Qed.
Lemma inv2 n:forall site f args,YEP(effect_function2 SLp boundary n)f=true ->YN site f args ->YcF root start(Lift start P)site f args.
Proof using Type*.
induction n as[|m IH];intros site f args Allowed Here x b ls rt r t At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx;apply orb_true_iff in Allowed as[Read|Write].
1,3:destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look;apply(YZO start P x t);[exact(YbV 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
all:destruct(boundary f)eqn:Bf.
1,3:assert(Px:P x)by(apply(YdCE start P transfer);[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]);pose proof(writers site f args Bf Here x b ls rt r t At Px Enter E Flow)as Pt;exists t;split;[exact Pt|];pose proof(YQ _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt;split;[rewrite(proj2 Mt),(proj2 M);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]].
- cbn[effect_function2]in Write;rewrite Bf in Write;discriminate Write.
- cbn[effect_function2]in Write;rewrite Bf in Write.
destruct(FLOOKUP Yh f)as[[params[body sh]]|]eqn:Fn in Write;[|discriminate Write].
pose proof Enter as(vs&_&Lk&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lk)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
refine(Yyp root start(Lift start P)(YZO start P)_ _ YdK8 IH body Write _ r t Inside(YZO start P x _ eq_refl L)E _).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
Lemma YdK9 n p:checked2 SLp(effect_function2 SLp boundary n)p=true ->Yd0 root start(Lift start P)p.
Proof using Type*. intro Check;exact(Yyp root start(Lift start P)(YZO start P)_ _ YdK8(inv2 n)p Check). Qed.
Definition ck2(n:nat)(q:prog 64):=checked2 SLp(effect_function2 SLp boundary n)q=true \/RO q=true.
Lemma YdKA n p(s:state 64 F)q u:checked2 SLp(effect_function2 SLp boundary n)p=true ->RO p=false ->SLp p=false ->child_run p s q u ->
~YdC0(eff_B boundary)p s q u ->reached root start p s ->Lift start P s ->(exists m,ck2 m q) /\Lift start P u.
Proof using Type*.
intros Ck Ro Sl Edge NE At L;pose proof Ck as Ck0.
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold checked2 in Ck;destruct Edge;cbn[YeN]in Ck;rewrite Ro,Sl in Ck;cbn[orb]in Ck;repeat rewrite andb_true_iff in Ck.
- split;[exists n;left;exact Ck|exact(YZO start P _ _ eq_refl L)].
- split;[exists n;left;tauto|exact L].
- split;[exists n;left;tauto|].
lazymatch type of H with evaluate(?a,_)=_=>exact(YdK9 n a(proj1 Ck)s None u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))L H Logic.I)end.
- split;[exists n;left;destruct(negb _);tauto|exact L].
- destruct kind as[[dst[h|]]|];cbv beta iota in Ck;(lazymatch type of Ck with false=true=>discriminate Ck|_=>idtac end);apply andb_true_iff in Ck as(_&Wo).
unfold YEP in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(YdCI boundary(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact Logic.I]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(YdCI boundary(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact Logic.I]. }
destruct n as[|m];cbn[effect_function2]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP Yh f)as[[ps[bd sh]]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs&_&Lk&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(YZO start P _ _ eq_refl L)].
- destruct(classic(body=q))as[->|N];[split;[exists n;left;tauto|exact(YZO start P _ _ eq_refl L)]|].
destruct Ck as(Wo&_);unfold YEP in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(YdCJ boundary key sh f args q s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact N]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(YdCJ boundary key sh f args q s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact N]. }
destruct n as[|m];cbn[effect_function2]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP Yh f)as[[ps[bd sh']]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs&_&Lk&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(YZO start P _ _ eq_refl L)].
- split;[exists n;left;tauto|exact(YZO start P _ _ eq_refl L)].
- split;[exists n;left;exact Ck0|].
pose proof(YfT p(proj1 Ck)_ _ _ H2)as Ord.
destruct H3 as[-> | ->];[|contradiction Ord].
exact(YdK9 n p(proj2 Ck)(dec_clock s)None u(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ H H0 H1))(YZO start P _ _ eq_refl L)H2 Logic.I).
- discriminate Ck.
- split;[exists n;left;tauto|].
exact(YZO start P u _ eq_refl(inv2 n(DecCall key sh f args q)f args(proj1 Ck)(conj eq_refl eq_refl)s body ls rt _ u At L H H0 Logic.I)).
Qed.
Theorem YdK7 q(x:state 64 F):(exists n,ck2 n root) ->P start ->reached_av(eff_B boundary)root start q x ->Lift start P x/\exists n,ck2 n q.
Proof using Type*.
intros Ck0 Ps R;induction R as[|p s q u R IH Edge NE].
- split;[exact(YdCF start P Ps)|exact Ck0].
- destruct IH as(L&n&Ck).
pose proof(Y4V _ _ _ _ _ R)as At;pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(RO p)eqn:Ro.
+destruct(YdCK root start P transfer boundary writers M p s q u Ro Edge NE C L)as(Rq&Lu);split;[exact Lu|exists n;right;exact Rq].
+destruct Ck as[Ck|Ck];[|congruence].
destruct(SLp p)eqn:Sl;[exfalso;exact(SLnc p s q u Sl Edge)|].
destruct(YdKA n p s q u Ck Ro Sl Edge NE At L)as(Cq&Lu);split;[exact Lu|exact Cq].
Qed.
Corollary effect_sites2_P q(x:state 64 F):(exists n,ck2 n root) ->P start ->reached_av(eff_B boundary)root start q x ->P x.
Proof using Type*.
intros Ck0 Ps R;pose proof(Y4V _ _ _ _ _ R)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(YdCE start P transfer);[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact(proj1(YdK7 q x Ck0 Ps R))].
Qed.
End YdK7.
End Qs3.
Module CoreSites2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QdZ.
Import Qbe Quq QsH Qgk QeU QjV QkX QkP QbU Qbt Qa2 QiX Qki Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE Qfb Qot Qs2 Qs7 Qtd Qux Qh7 Qsr Qtw.
Import Qm8 SiteEm Qr0 Qtj QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qhv Qag QrG.
Import alignment.
Local Opaque Yh guestAst evaluate dispatcher.
 
Definition SL(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>true|Assign Global k _=>negb(pkey k) |_=>false end.
Section CoreSites2.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis StoreRes:forall de dv(s:state 64 F)dst v,reached root start(panLang.Store de dv)s ->pcore ev rec s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,hcell ev a ->misses_words a dst(flatten v).
Hypothesis ByteRes:forall de dv(s:state 64 F)dst,reached root start(StoreByte de dv)s ->pcore ev rec s ->eval s de=Some(ValWord dst) ->forall a,hcell ev a ->a<>byte_align dst.
Hypothesis Fr:YH ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site YPG YdK1 root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->YN site f args ->reached root start site x ->Yd8(w2n rec)(globals x).
Hypothesis HeapRes4:forall site f args(x:state 64 F)p ls rt,hk4 f=true ->YN site f args ->reached root start site x ->pcore ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->Ye0 p(set_locals ls(dec_clock x))a.
End CoreSites2.
End CoreSites2.
Module CoreSites3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 QaU Qab QhI Qe3 Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QdZ.
Import Qbe Quq QsH Qgk QeU QjV QkX QkP QbU Qbt Qa2 QiX Qki Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont QsE Qfb Qot Qs2 Qs7 Qtd Qux Qh7 Qsr Qtw.
Import Qm8 SiteEm Qr0 Qtj QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qhv Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QlP.
Import alignment.
Import lemmas.
Local Opaque Yh guestAst evaluate dispatcher.
 
Lemma YdKB(ev a:word 64):hcell ev a ->exists j,a=(ev+n2w j)%w/\(j=8 \/j=16 \/j=24 \/j=32 \/j=40 \/j=232).
Proof.
intros[[->|[->|[->|[-> | ->]]]]| ->];[exists 8|exists 24|exists 32|exists 40|exists 232|exists 16];split;try reflexivity;tauto.
Qed.
Lemma YdKC(ev:word 64)j k ws:YH ev ->(j=8 \/j=16 \/j=24 \/j=32 \/j=40 \/j=232) ->
(k+8*N.of_nat(length ws)<=8 \/(48<=k/\k+8*N.of_nat(length ws)<=232) \/(240<=k/\k+8*N.of_nat(length ws)<=280)) ->misses_words(ev+n2w j)%w(ev+n2w k)%w ws.
Proof.
intros R J;destruct(Yts ev R)as(Hi&Lo);change scratchEnd with 2965299200 in Hi.
revert k;induction ws as[|w ws IH];intros k Fit;[exact I|].
cbn[misses_words length]in*;split.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Step:(ev+n2w k+byte.bytes_in_word)%w=(ev+n2w(k+8))%w).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
rewrite Step;apply IH;lia.
Qed.
Section CoreSites3.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Dr:decls_good Yn4 root=true.
Hypothesis Dd:decls_good YdHX root=true.
Hypothesis Gs:Ysd Yn4 start.
Hypothesis Gd:Ysd YdHX start.
Hypothesis Es:YKN start.
Hypothesis Fr:YH ev.
Hypothesis RawRes:forall de dv(s:state 64 F)dst v,reached root start(panLang.Store de dv)s ->Yju de=None ->pcore ev rec s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,hcell ev a ->misses_words a dst(flatten v).
Hypothesis ByteRes:forall de dv(s:state 64 F)dst,reached root start(StoreByte de dv)s ->pcore ev rec s ->eval s de=Some(ValWord dst) ->forall a,hcell ev a ->a<>byte_align dst.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site YPG YdK1 root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->YN site f args ->reached root start site x ->Yd8(w2n rec)(globals x).
Hypothesis HeapRes4:forall site f args(x:state 64 F)p ls rt,hk4 f=true ->YN site f args ->reached root start site x ->pcore ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->Ye0 p(set_locals ls(dec_clock x))a.
End CoreSites3.
End CoreSites3.
Module Qgo.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qa7 QbN QaT.
Import words.
Import Qc1 Qeu QcG Qbr QbT Qbi QaT.
Definition Y1N(p:prog 64):=match p with|Seq Skip(DecCall k _ f[Const n]_) =>bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(n=n2w 96)
|_=>false end.
Definition Yvc:=outside_names(map strlit["process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example block_output_dominates_messages:forallb(cut_entry Yh2 Y1N Yvc)(functions guestAst)=true/\
Yfc Yh2 Y1N Yvc QG.entry_call=true/\
Yfc Yh2 Y1N Yvc Ybf=false/\
YeY Yh2 QG.entry_call=[Yas] /\
forallb(YaG Y1N QcG.writer_family)(functions guestAst)=true/\
YC0 Ysj=true/\Y1N Ybf=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Parameters.
Import Qcw Qai Qkr QjL QaXH Qau Qad QQ Qag Qdx Qc4 Qa4 Qax Qao QaV Qab Qbw QaM Qbj.
Open Scope N_scope.
Definition Yny:=outside_names(map strlit["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"verify_stateless_new_payload";"run_attempt";"execute_block"]).
Example block_output_name_checked:forallb(Qag.entry_ok(strlit "bo")Yny)(functions guestAst)=true/\
keeps_key(strlit "bo")Yny Ysj=true/\
excludes_site Y1N QcG.writer_family YtE=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YOx f:=bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "trap_with").
Example clear_excludes_message:forallb(YaG Y1N YOx)(functions guestAst)=true/\
excludes_site Y1N YOx Yp7=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdKD {F} mark site(start en:state 64 F)lower:
(forallb(cut_entry Yh2 mark Yvc)(functions guestAst)=true/\
Yfc Yh2 mark Yvc QG.entry_call=true/\
Yfc Yh2 mark Yvc site=false/\
forallb(YaG mark QcG.writer_family)(functions guestAst)=true/\
excludes_site mark QcG.writer_family YtE=true/\
forallb(YaG mark YOx)(functions guestAst)=true/\excludes_site mark YOx Yp7=true/\
mark Yas=false/\mark(Seq Yp7 Ysj)=false/\mark site=true) ->mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start site en ->lower<=clock en ->exists bo hp,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\
FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n bo+88<=w2n hp<=w2n Yz.
Proof.
intros(Closed&Root&Bad&Writers&Xa&T&Ex&NoInit&NoClear&Mark)M Base Prior Saved Visit Time.
destruct block_output_dominates_messages as(_&_&_&Only&_&Checked&_).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Root Bad Visit)as(q&s&K&At&Path).
pose proof(Yc4 _ _ _ _ _(proj1 M)At K)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
assert(Ms:mapped s)by(exact(path_mapped _ _ _ _ M At)).
assert(A:Y8 s).
{ eapply(YkO Yh2 start s Yas lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(YaE _ _ _ _ Path);lia]. }
destruct A as(bo&fp&sp&Ps&Os).
destruct block_output_name_checked as(Gtable&Gtail&_).
change(reached(Seq YtE(Seq Yp7 Ysj))s site en)in Path.
change(mark(Seq YtE(Seq Yp7 Ysj))=false)in NoInit.
destruct(Ya2 _ _ _ _ Path)as[(E&_)|(p&a&Edge&R)];[subst site;congruence|];inversion Edge;subst.
{ pose proof(YaU _ _ Writers _ _ _ _(proj1 Ms)Xa R)as X;congruence. }
destruct(Ya2 _ _ _ _ R)as[(E&_)|(p&t&Edge2&Tail)];[subst site;congruence|];inversion Edge2;subst.
{ pose proof(YaU _ _ T _ _ _ _(Yfi _ _ _ _(proj1 Ms)Edge)Ex Tail)as X;congruence. }
match goal with Run:evaluate(YtE,_)=(None,_) |- _=>destruct(allocated_block_frontier _ _ _ _ _ Ms Ps Os Run)as(B&Pa&Oa&Space)end.
match goal with Run:evaluate(Yp7,_)=(None,_) |- _=>pose proof(Ycqv _ _ bo(Yfi _ _ _ _(proj1 Ms)Edge)B(proj1(proj2(proj2(proj2(proj2(proj2 Os))))))ltac:(pose proof(w2n_lt(Yab bo(n2w 88)));lia)Run)as G end.
pose proof(Yfi _ _ _ _(Yfi _ _ _ _(proj1 Ms)Edge)Edge2)as Ct.
assert(Floor:YjJ(Yky(w2n bo+88))t).
{ exists(Yab bo(n2w 88));split;[rewrite G;exact(proj1 Pa)|exact(conj Space(proj1(proj2 Oa)))]. }
destruct(Yph _ _ _ _ _ _ Writers Ct Checked Floor Tail Mark)as(hp&Heap&Lo).
exists bo,hp;split;[|exact(conj Heap Lo)].
rewrite(proj2(Yal _ _ Gtable _ _ _ _ Ct Gtail Tail)),G;exact B.
Qed.
Theorem YdKE {F} (start en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start Ybf en ->lower<=clock en ->exists bo hp,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\
FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n bo+88<=w2n hp<=w2n Yz.
Proof.
apply(YdKD Y1N Ybf start en lower).
destruct block_output_dominates_messages as(A&B&D&_&F0&_&Hit).
destruct clear_excludes_message as(G&H);destruct block_output_name_checked as(_&_&X).
repeat split;assumption||reflexivity.
Qed.
End Qgo.
Module QEf.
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
Import QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz Qae QG QZ Qaa QQ QdJ Qbr QU Qbb QaP QgO.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation deploy:=(Yi guestFn_account_deployable).
Import Qad QDq QbG QDw Qya Qai QbE QyF Qvu QfZ Qvr.
Definition YdKF(p:prog 64):=match p with|Dec _ _ _(Dec _ _ _(Seq(Call(Some(_,Some(_,(_,Call _ f[Const n]))))g _)_))=>bool_decide(f=strlit "mpt_fail") &&bool_decide(n=n2w 20) &&bool_decide(g=strlit "rlp_decode_fully")
|_=>false end.
Definition YdKG f:=bool_decide(f=strlit "decode_account_from_leaf").
Example checked_decoder_header:forallb(YqQ YdKF YdKG)(functions guestAst)=true/\
forallb(YaG(YhY YdKF(fun _=>false))(fun _=>true))(functions guestAst)=true/\YdKF decoder_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QEf.
Module QEo.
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
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QbH Qau QvU Qbj QG QaZ QkK Qam QdD Qcz Qdq Qbr Qc1 Qdx Qc4 Qaf Qii Qan QfE Qqs Qaa.
Theorem YdKH {F}(start wrapper:state 64 F)base:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybf wrapper ->Yo wrapper base ->w2n YG<=w2n base/\forall p st,reached Ybf wrapper p st ->Yb5 st Yc9 Yc8 YG.
Proof.
intros M Base Path Hp.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry Ybf wrapper)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YcaZ Yf3 _ entry wrapper(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(YcaZ Ymr _ a wrapper(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YcaZ YmX _ b wrapper(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
assert(Floor:YaJ(w2n YG)(globals wrapper)).
{ refine(Ynf YEk c(w2n YG)(proj1 Mc)_ YbiM(proj2(proj2(proj2(proj2 nibble_key_checked))))Marks Pure(Ybwo entry a b c M0 Base Mem Sha Sponge)Ybf wrapper T3 eq_refl).
intros q y args Visit Here;pose proof(YaU _ _ Closed _ _ _ _(proj1 Mc)Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex. }
destruct Floor as(q&Q&Low&High);unfold Yo in Hp;rewrite Hp in Q;injection Q as<-.
split;[exact Low|intros p st Visit].
exact(Y7u entry a b c M0 Base Mem Sha Sponge p st(Yn _ _ _ _ _ _ T3 Visit)).
Qed.
End QEo.
Module QDr.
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
Import QT QN QJ Qaf Qao Qax Qcl QzG QvC Qad Qvr QEo QC9 QaZ Qzk QeA QfH Qcd Qan Qae QG QZ QgP Qaa QQ Qbr QU QaP QgO QaT QbC.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation deploy:=(Yi guestFn_account_deployable).
Definition YdKI(p:prog 64):=match p with|Dec k One(Var Global g) (Seq _ _) =>bool_decide(k=strlit "stp") &&bool_decide(g=strlit "keccak_st")
|_=>false end.
Definition YdKJ f:=bool_decide(f=strlit "keccak256").
Example sponge_entry_checks:forallb(YqQ YdKI YdKJ)(functions guestAst)=true/\
forallb(YaG(YhY YdKI(fun _=>false))(fun _=>true))(functions guestAst)=true/\YdKI Yuz=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque hash_tail.
End QDr.
Module QDJ.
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
Import QT QN QJ Qaf Qao QgP Qa7 Qsa Qax Qcl Quf QvC Qii Qcz Qae QG QZ Qaa QQ QdJ Qbr QU Qbb QaP QgO.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Abbreviation deploy:=(Yi guestFn_account_deployable).
Local Abbreviation nib:=(Yi guestFn_key_to_nibbles).
Definition YdKK(p:prog 64):=match p with|Dec i One _(Seq(While _(Dec k One _ _)) (Seq(While _ _)_)) =>bool_decide(i=strlit "i") &&bool_decide(k=strlit "b0")
|_=>false end.
Definition YdKL f:=bool_decide(f=strlit "key_to_nibbles").
Example deploy_nibble_origin:forallb(YqQ YdKK YdKL)(functions guestAst)=true/\
forallb(YaG(YhY YdKK(fun _=>false))(fun _=>true))(functions guestAst)=true/\YdKK nib=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QDJ.
Module Qsv.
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
Import Qqs Qan Qkc QcU QGs Qam Qcd Qmd QfE QeB QDz QbT Qgo Qbi QaT Qc1 Qeu QcG QaS Qcw Qai Qkr QjL QaXH Qau Qad QQ Qag Qdx Qc4 Qa4 Qax Qao QaV Qab Qbw QaM Qbj.
Local Opaque guestAst Yh Ybf.
 
Example output_record_floor_checks:forallb(YaG Yh2 YJx)(functions guestAst)=true/\
forallb(YaG Yh2 QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YdKM {F} a b(s dest:state 64 F)p:code s=Yh ->Yh2(Seq a b)=false ->excludes_site Yh2 YJx a=true ->Yh2 p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya2 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 output_record_floor_checks)_ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem YdKN {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->Yh2 p=true ->reached QG.entry_call s p u ->YaJ(w2n YG)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya2 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yi guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yh)by exact(proj1 M).
destruct(YdKM Yf3 _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YdKM Ymr _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YdKM YmX _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybwo entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
refine(Ynf YEk c(w2n YG)Cc _ Yh2(proj2 output_record_floor_checks)Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaU _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
Theorem YdKO {F} mark site(start en:state 64 F)lower:
(forallb(cut_entry Yh2 mark Yvc)(functions guestAst)=true/\
Yfc Yh2 mark Yvc QG.entry_call=true/\
Yfc Yh2 mark Yvc site=false/\
forallb(YaG mark QcG.writer_family)(functions guestAst)=true/\
excludes_site mark QcG.writer_family YtE=true/\
forallb(YaG mark YOx)(functions guestAst)=true/\excludes_site mark YOx Yp7=true/\
mark Yas=false/\mark(Seq Yp7 Ysj)=false/\mark site=true) ->mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->reached QG.entry_call start site en ->lower<=clock en ->exists bo hp,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\
FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n YG<=w2n bo/\w2n bo+88<=w2n hp<=w2n Yz.
Proof.
intros(Closed&Root&Bad&Writers&Xa&T&Ex&NoInit&NoClear&Mark)M Base Prior Saved Visit Time.
destruct block_output_dominates_messages as(_&_&_&Only&_&Checked&_).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Root Bad Visit)as(q&s&K&At&Path).
pose proof(Yc4 _ _ _ _ _(proj1 M)At K)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
assert(Ms:mapped s)by(exact(path_mapped _ _ _ _ M At)).
assert(A:Y8 s).
{ eapply(YkO Yh2 start s Yas lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(YaE _ _ _ _ Path);lia]. }
destruct A as(bo&fp&sp&Ps&Os).
assert(Low:w2n YG<=w2n bo).
{ destruct(YdKN start s Yas M Base eq_refl At)as(h&H&L&_).
rewrite(proj1 Ps)in H;injection H as<-;exact L. }
destruct block_output_name_checked as(Gtable&Gtail&_).
change(reached(Seq YtE(Seq Yp7 Ysj))s site en)in Path.
change(mark(Seq YtE(Seq Yp7 Ysj))=false)in NoInit.
destruct(Ya2 _ _ _ _ Path)as[(E&_)|(p&a&Edge&R)];[subst site;congruence|];inversion Edge;subst.
{ pose proof(YaU _ _ Writers _ _ _ _(proj1 Ms)Xa R)as X;congruence. }
destruct(Ya2 _ _ _ _ R)as[(E&_)|(p&t&Edge2&Tail)];[subst site;congruence|];inversion Edge2;subst.
{ pose proof(YaU _ _ T _ _ _ _(Yfi _ _ _ _(proj1 Ms)Edge)Ex Tail)as X;congruence. }
match goal with Run:evaluate(YtE,_)=(None,_) |- _=>destruct(allocated_block_frontier _ _ _ _ _ Ms Ps Os Run)as(B&Pa&Oa&Space)end.
match goal with Run:evaluate(Yp7,_)=(None,_) |- _=>pose proof(Ycqv _ _ bo(Yfi _ _ _ _(proj1 Ms)Edge)B(proj1(proj2(proj2(proj2(proj2(proj2 Os))))))ltac:(pose proof(w2n_lt(Yab bo(n2w 88)));lia)Run)as G end.
pose proof(Yfi _ _ _ _(Yfi _ _ _ _(proj1 Ms)Edge)Edge2)as Ct.
assert(Floor:YjJ(Yky(w2n bo+88))t).
{ exists(Yab bo(n2w 88));split;[rewrite G;exact(proj1 Pa)|exact(conj Space(proj1(proj2 Oa)))]. }
destruct(Yph _ _ _ _ _ _ Writers Ct Checked Floor Tail Mark)as(hp&Heap&Lo).
exists bo,hp;split;[|split;[exact Heap|split;[exact Low|exact Lo]]].
rewrite(proj2(Yal _ _ Gtable _ _ _ _ Ct Gtail Tail)),G;exact B.
Qed.
End Qsv.
Module QEH.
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
Import QT QN Qae Qad Qcd QaB QQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaKT Qa2 QaZ.
Import list.
Import QaKU QJ Qag Qkc Qax Qmd QcG Qco Qqp Qcs QaS QbL QdA Qao Qam ProtectedGlobal QbX QaN Qay.
Import extra.
Import Parameters.
Import Qjg Qj1 QmV QvU QG QaZ QkK Qam QdD Qcz Qdq Qbr Qaf Qii QeL Qa7 Qbi QaT Qsv Qc1 Qbv Qgo Qdx Qc4 Qcw Qai Qkr QjL Qeu Qan Qau QbT QaXH Qad QQ Qa4 QaV Qab Qbw QaM Qbj QbH Qaa.
Local Opaque guestAst.
 
Example output_workspace_checks:List.forallb(YaG Yh2 YGR)(functions guestAst)=true/\
keeps_key YaH Ys1 Yas=true/\keeps_key sk_key Ydm Yas=true/\
forallb(cut_entry Yd4 Yh2 YM8)(functions guestAst)=true/\
Yfc Yd4 Yh2 YM8 QG.entry_call=true/\
Yfc Yd4 Yh2 YM8 Yas=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdKP {F} a b(s u:state 64 F):code s=Yh ->Yh2(Seq a b)=false ->excludes_site Yh2 YGR a=true ->reached(Seq a b)s Yas u ->exists t,evaluate(a,s)=(None,t) /\reached b t Yas u.
Proof.
intros C Off Clean Path;assert(Mark:Yh2 Yas=true)by reflexivity.
destruct(Ya2 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 output_workspace_checks)_ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem YdKQ {F}(start u:state 64 F)base:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yas u ->Yo u base ->exists buf,w2n buf+64<=w2n base/\forall p st,reached Yas u p st ->FLOOKUP(globals st)YaH=Some(ValWord buf).
Proof.
intros M Base Path Hp.
destruct(Ya2 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq Yf3(Seq Ymr(Seq YmX(Seq mpt_ssz_start(Seq YCX YEQ)))))entry Yas u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YdKP Yf3 _ entry u(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YQ _ _ _ _ Mem M0)as Ma;pose proof(Yx1 entry a M0 Base Mem)as Aa.
destruct(YdKP Ymr _ a u(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YQ _ _ _ _ Sha Ma)as Mb.
destruct(YdKP YmX _ b u(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YQ _ _ _ _ Sponge Mb)as Mc.
destruct(YdKP mpt_ssz_start _ c u(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YQ _ _ _ _ SSZ Mc)as Md.
destruct(YdKP YCX _ d u(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check Yy6 ph=true ->mapped x ->Y8 x ->evaluate(ph,x)=(None,y) ->Y8 y).
{ intros ph x y Q Map A Run;exact(Yv9 _ YIE ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ymr a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YmX b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)YaH=Some(ValWord buf) /\YaJ(w2n buf+64)(globals e)).
{ destruct(YbE _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yh(strlit "mpt_init")=Some([],(Yi guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcT3(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval). }
destruct Init as(buf&Word&Floor).
destruct nibble_key_checked as(Closed&After&_&_&_).
destruct mpt_scratch_checks as(_&_&Ex&Pure&Marks&Writes).
assert(End:YjJ(Yky(w2n buf+64))u).
{ refine(Ynf YEQ e(w2n buf+64)Ce _ Yh2(proj2 output_record_floor_checks)Marks Writes Floor Yas u T5 eq_refl).
intros q y args Visit Here;pose proof(YaU _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
destruct End as(q&Q&Fit);unfold Yo in Hp;rewrite Hp in Q;injection Q as<-.
exists buf;split;[lia|intros p st Visit].
rewrite(proj2(Yal _ _ Closed _ _ _ _(YP _ _(proj1 M)_ _ Path) (proj1(proj2 output_workspace_checks))Visit)).
rewrite(proj2(Yal _ _ Closed _ _ _ _ Ce After T5));exact Word.
Qed.
Theorem YdKR {F}(start u:state 64 F)base:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yas u ->Yo u base ->exists key,w2n key+64<=w2n base/\forall p st,reached Yas u p st ->FLOOKUP(globals st)sk_key=Some(ValWord key).
Proof.
intros M Base Path Hp;destruct output_workspace_checks as(_&_&Keep&Closed&Init&Bad).
destruct(Yfo _ _ _ Closed _ _ _ _(proj1 M)Init Bad Path)as(q&st&K&Reach&Sub).
pose proof(Yc4 Yd4 _ _ _ _(proj1 M)Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcT0 start st M Base Reach)as(key&Buf&Floor).
destruct initialized_tail_checked as(_&Checked&_&_&Stable&Table&_).
pose proof(YP _ _(proj1 M)_ _ Reach)as C.
destruct(Yph Yh2 _ st u Yas(w2n key+64) (proj2 output_record_floor_checks)C Checked Floor Sub eq_refl)as(hp&Heap&Lo&_).
unfold Yo in Hp;rewrite Hp in Heap;injection Heap as<-.
exists key;split;[exact Lo|intros p s Visit].
rewrite(proj2(Yal _ _ Table _ _ _ _(YP _ _(proj1 M)_ _ Path)Keep Visit)).
rewrite(proj2(Yal _ _ Table _ _ _ _ C Stable Sub));exact Buf.
Qed.
End QEH.
Module QHe.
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
Import Qac QJ QT QN Qaf Qfw Qew Qdd QU QQ Qab QZ QaO Qao.
Open Scope N_scope.
 
Section OutFrame.
Context {F:Type}(root:prog 64)(start:state 64 F)(a o:word 64)(w:word_lab 64).
Hypothesis M:mapped start.
Hypothesis Below:w2n a+8<=w2n o.
Hypothesis Fit:w2n o+96<=dimword 64.
Variable allow:funname->list(exp 64)->bool.
Hypothesis Calls:forall p st f args pc ls sh v u,reached root start p st ->YN p f args ->allow f args=true ->Ya st(strlit "out")o ->QJ.entry_call st f args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory st a=w ->memory u a=w.
Definition YdKS:=strlit "out".
Fixpoint out_checked(p:prog 64):bool:=match p with|Skip|panLang.Return _=>true|Assign Local k _=>negb(bool_decide(k=YdKS))
|Seq p q|If _ p q=>out_checked p&&out_checked q|Dec k _ _ b=>negb(bool_decide(k=YdKS)) &&out_checked b|DecCall k _ f args b=>negb(bool_decide(k=YdKS)) &&allow f args&&out_checked b|Call None f args|Call(Some(None,None))f args=>allow f args|Call(Some(Some(Local,k),None))f args=>negb(bool_decide(k=YdKS)) &&allow f args|panLang.Store(Op asm.Add[Var Local k;Const c])_=>bool_decide(k=YdKS) && (w2n c<=?88)
|_=>false end.
Lemma YdKT(k:mlstring):negb(bool_decide(k=YdKS))=true ->k<>YdKS.
Proof. intros K E;apply negb_true_iff in K;rewrite(proj2(bool_decide_spec(k=YdKS))E)in K;discriminate K. Qed.
Definition YdKU(s:state 64 F):=Ya s YdKS o/\memory s a=w.
Ltac triv:=match goal with H:(_,_)=(_,_)|-_=>injection H as<- <- end;split;[cbn[memory empty_locals set_locals set_clock];assumption|intros Hn;first[assumption|discriminate Hn]].
End OutFrame.
End QHe.
Module QaeL.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaP Qfw Qew Qbe QcD Qac QlJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Definition YdKV(p:prog 64):=match p with Assign Global _ _=>true|_=>false end.
Lemma YdKW {F} root(start:state 64 F)frame p:YdKV p=true ->YFD root start(fun s=>holds frame(memory s))p.
Proof.
destruct p;try discriminate 1;destruct v;try discriminate 1;intros _ s t r At E Good Live.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];injection E as<- <-;exact Live.
Qed.
Section Effects.
Variable writer:funname->bool.
Fixpoint frame_call(fuel:nat)(f:funname):bool:=writer f||bool_decide(f=strlit "trap_with") ||arithmetic_reader 8 f||match fuel with O=>false|S d=>match FLOOKUP Yh f with|Some(_, (b,_))=>checked_frame_control YdKV(frame_call d)b|None=>false end end.
Lemma YdKX {F} root(start:state 64 F)frame:code start=Yh ->let P:=fun u:state 64 F=>holds frame(memory u)in
Yxj root start P writer ->forall depth,Yxj root start P(frame_call depth).
Proof.
intros C P Writers depth;induction depth as[|d IH];intros f vs b ls rt Q L s t v At Run Before.
all:cbn[frame_call]in Q;repeat rewrite Bool.orb_true_iff in Q;destruct Q as[[[W|Trap]|Pure]|Sub].
all:try solve[apply bool_decide_spec in Trap;subst f;unfold lookup_code in L;rewrite YNe in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exfalso;exact(YPg s t v Run)].
all:try exact(Writers f vs b ls rt W L s t v At Run Before).
all:try solve[pose proof(YbV 8 f Pure vs b ls rt L s t _(YP _ _ C _ _ At)Run)as Eq;injection Eq as Mem _;change(holds frame(memory t));rewrite Mem;exact Before].
- discriminate Sub.
- destruct(FLOOKUP Yh f)as[[args[body sh]]|]eqn:Look in Sub;[|discriminate Sub].
unfold lookup_code in L;rewrite Look in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YLL root start P C YdKV(frame_call d)IH(YdKW root start frame)body Sub s t _ At Run Logic.I Before).
Qed.
End Effects.
Lemma YdKY {F} root(start:state 64 F)frame writer depth body:code start=Yh ->Yxj root start(fun s=>holds frame(memory s))writer ->checked_frame_control YdKV(frame_call writer depth)body=true ->forall s t rv,reached root start body s ->evaluate(body,s)=(Some(panSem.Return rv),t) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Leaves Q s t rv At Run Live.
exact(YLL root start(fun s=>holds frame(memory s))C YdKV
_(YdKX writer root start frame C Leaves depth) (YdKW root start frame)body Q s t _ At Run Logic.I Live).
Qed.
End QaeL.
Module QaeM.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY.
Definition YdKZ:=strlit "tx_frame_mark".
Definition output_scratch:=panLang.Load One(Op Add[Var Local(strlit "out");panLang.Const(n2w 80)]):exp 64.
Definition YdKa k sh e:=match sh with One=>bool_decide(k=YdKZ) &&Yb5Q e output_scratch|_=>false end.
Definition tx_guard(e:exp 64):=match e with Cmp NotEqual(Var Local k)(panLang.Const w)=>bool_decide(k=YdKZ) &&bool_decide(w=n2w 0)|_=>false end.
Lemma YdKb e:tx_guard e=true ->e=Ya6i YdKZ.
Proof.
unfold tx_guard;repeat match goal with|- context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as(A&B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Inductive tx_phase:=unseen|captured|guarded.
Definition capture_phase k sh e:=if YdKa k sh e then captured else unseen.
Definition guard_phase phase e:=match phase with captured=>if tx_guard e then guarded else unseen|_=>unseen end.
Definition YdKc phase f(args:list(exp 64)):=match args with[Var Local k]=>if bool_decide(f=strlit "scratch_release" /\k=YdKZ)then match phase with guarded=>true|_=>false end else true|_=>true end.
Fixpoint tx_checked phase(p:prog 64):=match p with|Dec k sh e q=>tx_checked(capture_phase k sh e)q|If g a b=>tx_checked(guard_phase phase g)a&&tx_checked unseen b|Seq a b=>tx_checked phase a&&tx_checked unseen b|While _ q=>tx_checked unseen q|DecCall _ _ f args q=>YdKc phase f args&&tx_checked unseen q|panLang.Call(Some(_,Some(_,(_,q))))f args=>YdKc phase f args&&tx_checked unseen q|panLang.Call _ f args=>YdKc phase f args|_=>true end.
Definition YdKd(d:funname*(list(varname*shape)*(prog 64*shape))):=tx_checked unseen(fst(snd(snd d))).
Example all_tx_releases_guarded:forallb YdKd(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma YdKe {F} (s:state 64 F)f args b ls sh:code s=Yh ->QJ.entry_call s f args b ls sh ->tx_checked unseen b=true.
Proof.
intros C(vs&A&L&T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yh f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof all_tx_releases_guarded as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Check;[exact Check|exact Found].
Qed.
Local Opaque Yh evaluate.
Definition YdKf {F} phase(s:state 64 F):=match phase with unseen=>True|_=>exists out w,Ya s(strlit "out")out/\Ya s YdKZ w/\Yj s out 80=panSem.Word w/\(phase=guarded ->w<>n2w 0)end.
Lemma YdKg {F} k sh e(s:state 64 F)v:eval s e=Some v ->sh=shape_of v ->YdKf(capture_phase k sh e)(set_var k v s).
Proof.
intros V Sh;unfold capture_phase;destruct(YdKa k sh e)eqn:Q;[|exact I].
destruct sh;try discriminate Q;apply andb_true_iff in Q as(Key&ReadExpr);apply bool_decide_spec in Key;apply Yb5R in ReadExpr;subst k e.
destruct(Yfh v(eq_sym Sh))as(w& ->);destruct(YIK _ _ _ _ V)as(out&O&Cell).
exists out,w;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;discriminate.
Qed.
Lemma YdKh {F} phase g(s:state 64 F)w:eval s g=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=true ->YdKf phase s ->YdKf(guard_phase phase g)s.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros G On(out&mark&O&M&Cell&_).
unfold guard_phase;destruct(tx_guard g)eqn:Q;[|exact I]. apply YdKb in Q;subst g.
exists out,mark;split;[exact O|split;[exact M|split;[exact Cell|intros _ Z;subst mark]]].
cbn[Ya6i eval]in G;rewrite M in G;injection G as<-;discriminate On.
Qed.
Theorem YdKi {F} (start s:state 64 F)p:code start=Yh ->reached QG.entry_call start p s ->exists phase,tx_checked phase p=true/\YdKf phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as(phase&Check&Ob);pose proof(YP _ _ C _ _ Site)as Code;destruct H;cbn[tx_checked]in Check.
+exists(capture_phase x sh e);split;[exact Check|eapply YdKg;eassumption].
+exists phase;apply andb_true_iff in Check;tauto.
+exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
+apply andb_true_iff in Check as(A&B);destruct(negb _)eqn:On.
*exists(guard_phase phase g);split;[exact A|exact(YdKh _ _ _ _ H On Ob)].
*exists unseen;exact(conj B I).
+exists unseen;split;[exact(YdKe s _ _ _ _ _ Code H)|exact I].
+exists unseen;split;[exact(YdKe s _ _ _ _ _ Code H)|exact I].
+exists unseen;split;[exact Check|exact I].
+exists unseen;split;[exact Check|exact I].
+exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
+exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
Qed.
Theorem YdKj {F} (start s:state 64 F)scratch frame:code start=Yh ->reached QG.entry_call start(Y2f(strlit "scratch_release")(Yb5O Yb5N))s ->pair_words Yb5N s scratch frame ->scratch<>n2w 0/\exists out,Ya s(strlit "out")out/\Yj s out 80=panSem.Word scratch/\Yj s out 88=panSem.Word frame.
Proof.
intros C Site(M&out&O&Fm);destruct(YdKi start s _ C Site)as(phase&Q&Ob).
destruct phase;try discriminate Q;destruct Ob as(p&mark&P&K&Cell&NZ).
unfold Ya in M,O,P,K;change(FLOOKUP(locals s)YdKZ=Some(ValWord scratch))in M;rewrite M in K;injection K as<-.
rewrite O in P;injection P as<-;split;[exact(NZ eq_refl)|exists out;auto].
Qed.
End QaeM.
Module Q1V.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QbN QbC Qcl QaT QaeM QbE.
Definition YdKk(p:prog 64):=match p with panLang.Call _ f[Var Local k]=>bool_decide(f=strlit "scratch_release" /\k=YdKZ)|_=>false end.
Definition YdKl mark:=List.hd panLang.Skip(YeY(Yi4 mark)QG.entry_call).
Definition YdKm:=YdKl YdKk.
Definition YdKn:=YdKl(Yi4 YdKk).
Definition YdKo:=YdKl(Yi4(Yi4 YdKk)).
Definition YdKp:=YdKl(Yi4(Yi4(Yi4 YdKk))).
Definition YdKq:=YdKl(Yi4(Yi4(Yi4(Yi4 YdKk)))).
Import Qbr QgP Qam QaNc.
Example transaction_restore_ancestry:YpW YdKk YdKm/\YpW(Yi4 YdKk)YdKn/\
YpW(Yi4(Yi4 YdKk))YdKo/\
YpW(Yi4(Yi4(Yi4 YdKk)))YdKp/\
YpW(Yi4(Yi4(Yi4(Yi4 YdKk))))YdKq.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example transaction_restore_shapes:YdKm=Seq(Ybex Yb5N)(Ybey Yb5N) /\
YdKn=If(Ya6i YdKZ)YdKm panLang.Skip/\
YdKo=Seq YdKn(panLang.Return(panLang.Const(n2w 0))) /\
YdKp=Dec YdKZ One QaeM.output_scratch YdKo/\
YdKq=Seq Ybm YdKp.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yh YdKm YdKn YdKo YdKp YdKq.
Theorem YdKr {F}(start s:state 64 F):code start=Yh ->reached QG.entry_call start(Ybex Yb5N)s ->exists before capture mark,reached QG.entry_call start YdKq before/\
evaluate(Ybm,before)=(None,capture) /\
eval capture QaeM.output_scratch=Some mark/\s=set_var YdKZ mark capture.
Proof.
intros C At;destruct transaction_restore_ancestry as(A&B&D&E&G).
destruct(Yko _ _ _ _ _ A C At eq_refl)as(a&Ra&Ea).
destruct(Yko _ _ _ _ _ B C Ra eq_refl)as(b&Rb&Eb).
destruct(Yko _ _ _ _ _ D C Rb eq_refl)as(c&Rc&Ec).
destruct(Yko _ _ _ _ _ E C Rc eq_refl)as(d&Rd&Ed).
destruct(Yko _ _ _ _ _ G C Rd eq_refl)as(g&Rg&Eg).
destruct transaction_restore_shapes as(Pair&Guard&Tail&Capture&Merge).
rewrite Pair in Ea;destruct(seq_child_cases _ _ _ _ _ Ea)as[(_& ->)|(Bad&_)];[|discriminate Bad].
rewrite Guard in Eb;pose proof(YcSl _ _ _ _ _ _ Eb)as Same;subst a.
rewrite Tail in Ec;destruct(seq_child_cases _ _ _ _ _ Ec)as[(_& ->)|(Bad&_)];[|rewrite Guard in Bad;discriminate Bad].
rewrite Capture in Ed;destruct(YcSk _ _ _ _ _ _ Ed)as(v&Read& ->).
rewrite Merge in Eg;destruct(seq_child_cases _ _ _ _ _ Eg)as[(Bad&_)|(_&Call)];[rewrite Capture in Bad;discriminate Bad|].
exists g,d,v;auto.
Qed.
End Q1V.
Module QAm.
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
Import Qvt QaO QbL.
Import asm.
Import Qpj QdA QLf Qcs QLb QG QpR Qxw QLS Qmn Qao Qpw Qkr QbB QLJ QaC QY QbN QbC Qcl QaT QaeM QbE Qbr Qe6 Q1V Qdm Qa4 Qax QcP Qeu Qfk Qbf.
Definition YxP(f:mlstring):=negb(existsb(fun k=>bool_decide(f=k))(map strlit["process_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"])).
Definition YJd(p:prog 64):=match p with Seq(panLang.Call _ f[])(Dec key _ _ _)=>bool_decide(f=strlit "incorporate_tx_into_block" /\key=YdKZ)|_=>false end.
Example system_out_excludes_transaction:forallb(YaG YJd YxP)(functions guestAst)=true/\
excludes_site YJd YxP YbfH=true/\
YJd YdKq=true/\Yhl=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]YbfH.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque YeY guestAst Yh Yhl Yeu YdKq YbfH.
Definition YdKs(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma YdKt:YdKs Yhl=YbfH.
Proof. exact(f_equal YdKs(proj2(proj2(proj2 system_out_excludes_transaction)))). Qed.
End QAm.
Module Qkj.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX.
Definition Yb4:=before_mark YJd Yeu.
Example receipt_spine_checked:checked_spine YJd YxP Yeu=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdKu:=map strlit["min";"max";"fee_mul";"u256_sub";"htab_item"].
Definition YYy f:=existsb(fun k=>bool_decide(f=k))YdKu.
Example receipt_readers_checked:forallb(arithmetic_reader 6)YdKu=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdKv {F}:@read_env F YYy.
Proof.
intros f R;apply(YbV 6);unfold YYy in R;apply existsb_exists in R as(k&In&E).
apply bool_decide_spec in E;subst k;pose proof receipt_readers_checked as C;apply forallb_forall with(x:=f)in C;assumption.
Qed.
Definition YSL f:=bool_decide(f=strlit "udiv_small5").
Definition YXK f:=existsb(fun k=>bool_decide(f=k))(map strlit["udiv_small5";"udiv";"udivmod";"trap_with"]).
Definition YdKw(p:prog 64):=match p with Store _ _|StoreByte _ _=>true|_=>false end.
Example division_has_no_guest_stores:forallb(YaG YdKw YXK)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdKx(p:prog 64):=match p with Store _ _=>true|_=>false end.
Definition YKs(p:prog 64):=YdKx p||arithmetic_read_only YYy p.
Definition receipt_writers:=map strlit["create_ether";"lst_new";"encode_receipt";"lst_push";"clear_account_preserving_balance"].
Definition YdKy f:=existsb(fun k=>bool_decide(f=k))receipt_writers.
Definition receipt_callee f:=YYy f||(YSL f||YdKy f).
Example receipt_writes_checked:YeN YKs receipt_callee Yb4=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdKz {F}(s t:state 64 F)frame:code s=Yh ->
(forall p,List.In p(invariant_sites YKs Yb4) ->YdKx p=true ->Yd0 Yb4 s(fun st=>holds frame(memory st))p) ->
(forall p f args,List.In p(invariant_sites YKs Yb4) ->YdKy f=true ->YN p f args ->YcF Yb4 s(fun st=>holds frame(memory st))p f args) ->evaluate(Yb4,s)=(None,t) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Stores Calls Run Initial;set(P:=fun st:state 64 F=>holds frame(memory st)).
assert(Safe:Yd0 Yb4 s P Yb4).
{ refine(YbPr Yb4 s P _ YKs receipt_callee Yb4 receipt_writes_checked _ _).
- intros x y Eq;unfold P;rewrite(f_equal fst Eq:memory y=memory x);auto.
- intros p In Leaf u r v At Live E Flow.
unfold YKs in Leaf;destruct(YdKx p)eqn:Store in Leaf.
+exact(Stores p In Store u r v At Live E Flow).
+change(arithmetic_read_only YYy p=true)in Leaf.
pose proof(Ydq _ YdKv p Leaf u v r(YP _ _ C _ _ At)E)as Data.
unfold P;rewrite(f_equal fst Data:memory v=memory u);exact Live.
- intros p f args In Allow Here;unfold receipt_callee in Allow;destruct(YYy f)eqn:R in Allow.
+intros u b ls rt r v At Live(vs&A&L&Tick)E Good.
pose proof(YP _ _ C _ _ At)as Cu;rewrite Cu in L.
pose proof(YdKv f R vs b ls rt L(set_locals ls(dec_clock u))v r Cu E)as Data.
unfold P;rewrite(f_equal fst Data:memory v=memory u);exact Live.
+destruct(YSL f)eqn:Div in Allow;[|exact(Calls p f args In Allow Here)].
unfold YSL in Div;apply bool_decide_spec in Div;subst f.
intros u b ls rt r v At Live Enter E Good;pose proof(YP _ _ C _ _ At)as Cu.
pose proof(Yer YdKw YXK division_has_no_guest_stores u _ _ _ _ _ Cu Enter eq_refl)as Ex.
set(entry:=set_locals ls(dec_clock u))in*;apply(holds_local frame(memory entry)(memory v));[|exact Live].
intros addr Owned;refine(Yg3 b entry addr Cu _(b,entry)(reached_root _ _)(checked_callee u _ _ _ _ _ Cu Enter)r v E).
split;intros;exfalso;match goal with H:reached b entry ?q ?st|- _=>pose proof(YaU _ _ division_has_no_guest_stores b entry q st Cu Ex H)as Bad;discriminate Bad end. }
exact(Safe s None t(reached_root _ _)Initial Run Logic.I).
Qed.
End Qkj.
Module Qwa.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QgM QaDh.
Definition YdL0:=DecCall(strlit "p")One(strlit "alloc")[Ybie]Ybid.
Lemma YdL1 {F}:@Ybj6(strlit "l")24 F YdL0.
Proof.
unfold YdL0,Ybid,Yi;cbn[guestFn_lst_new body].
apply Ybj9;[discriminate|].
repeat first[apply Ybj7|lazymatch goal with|- Ybj6 _ _(Seq(Store(Op asm.Add[_;Const(n2w ?off)]) ?e) ?q) =>apply(YbjA(strlit "l")24 e off q);[vm_compute;reflexivity|]end].
Qed.
Theorem YdL2 {F} (s t:state 64 F)hp r a:mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n a+8<=w2n hp ->evaluate(Yi guestFn_lst_new,s) = (r,t) ->memory t a=memory s a.
Proof.
intros Map Heap Limit Below Run.
change(evaluate(DecCall(strlit "l")One(strlit "alloc")
[Const(n2w 24)]YdL0,s) = (r,t))in Run.
destruct(Ybj5 _ _ _ _ s t r(proj1 Map)Run)as[Keep|(size&ls&val&mid&last&Args&Param&Alloc&Tail&Memory&Keep)].
- exact(Keep a).
- change(Some[ValWord(n2w 24:word 64)] =Some[ValWord size])in Args.
injection Args as<-.
destruct(YdU(set_locals ls(dec_clock s))mid(n2w 24)val(proj1 Map)Param Alloc)as(base&Base&Size&_& -> &_&_).
change(Yo s base)in Base. unfold Yo in Heap,Base.
rewrite Heap in Base. injection Base as<-.
specialize(Size Limit).
change(w2n(n2w 24:word 64))with 24 in Size.
assert(Fit:w2n hp+24<=dimword 64)by(pose proof(w2n_lt(Yab hp(n2w 24)));lia).
rewrite Memory.
set(entry:=set_var(strlit "l") (ValWord hp) (set_locals(locals s)mid))in*.
rewrite(YdL1 entry last hp r(YQ _(set_locals ls(dec_clock s))_ _ Alloc Map)
(YaS _ _ _)Fit Tail a Below).
exact(Keep a).
Qed.
End Qwa.
Module QaeN.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qab Qam Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM.
Example receipt_heap_track:YC0 Yb4=true.
Proof. vm_compute;reflexivity. Qed.
End QaeN.
Module Qzm.
Import Base Classical.
Import extra.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import asm.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qaw QaC QbI Qad QaP.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaDh Qwa QQp QOV QnO Qa5 QaL QY Qae.
Theorem YdL3 {F}(s t:state 64 F)hp rv:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->let data:=Yab hp(n2w 24)in
exists esz cap,Ya s(strlit "esz")esz/\ Ya s(strlit "cap")cap/\
Yo t(Yab data(esz*cap)%w) /\ w2n data+w2n(esz*cap)%w<=w2n(Yab data(esz*cap)%w)<=w2n Yz/\ rv=ValWord hp/\ w2n hp+24<=w2n data<=w2n Yz/\
Yj t hp 0=panSem.Word data/\Yj t hp 8=panSem.Word(n2w 0) /\Yj t hp 16=panSem.Word cap.
Proof.
intros C Heap Limit Run;cbn zeta.
rewrite fresh_list_syntax in Run.
destruct(Ybic _ _ _ _ _ _ _ C Run)as(header&bytes&mid&last&Base&Room&High&Mem&Code&G&Arg&Tail& ->).
unfold Yo in Heap;rewrite Heap in Base;injection Base as<-.
change(Some[ValWord(n2w 24:word 64)]=Some[ValWord bytes])in Arg;injection Arg as<-.
specialize(Room Limit);change(w2n(n2w 24:word 64))with 24 in Room.
set(one:=set_var(strlit "l")(ValWord hp)(set_locals(locals s)mid))in*.
destruct(Ybic _ _ _ _ one last rv Code Tail)as(data&size&filled&done_&Pointer&Space&Top&_&_&G2&Sizes&Stores& ->).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord data))in Pointer.
rewrite G,FLOOKUP_UPDATE in Pointer;injection Pointer as<-.
set(data:=Yab hp(n2w 24))in*.
set(two:=set_var(strlit "p")(ValWord data)(set_locals(locals one)filled))in*.
assert(Capacity:exists esz cap,Ya s(strlit "esz")esz/\Ya s(strlit "cap")cap/\size=(esz*cap)%w).
{ cbn[Ybie extra.OPT_MMAP eval]in Sizes.
unfold one in Sizes;cbn[set_var set_locals locals]in Sizes;rewrite !FLOOKUP_UPDATE in Sizes.
destruct(FLOOKUP(locals s)(strlit "esz"))as[[[w]| |]|]eqn:E;destruct(FLOOKUP(locals s)(strlit "cap"))as[[[v]| |]|]eqn:K;try discriminate Sizes;exists w,v;split;[exact E|split;[exact K|injection Sizes as<-;reflexivity]]. }
destruct Capacity as(esz&cap&Esz&Cap& ->).
assert(V:Ya two(strlit "l")hp/\Ya two(strlit "p")data/\Ya two(strlit "cap")cap).
{ unfold two,one,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as(L&P&K).
change(evaluate(YcN2,two)=(Some(panSem.Return rv),done_))in Stores.
destruct(YaAT two two done_ _ _ _ _ rv eq_refl(YcN3 two hp data cap L P K)Stores)as(-> &Globals&W).
exists esz,cap;split;[exact Esz|split;[exact Cap|split]].
- change(FLOOKUP(globals done_)(strlit "heap_ptr")=Some(ValWord(Yab data(esz*cap)%w))).
rewrite Globals;change(FLOOKUP(globals filled)(strlit "heap_ptr")=Some(ValWord(Yab data(esz*cap)%w))).
rewrite G2,FLOOKUP_UPDATE;reflexivity.
- split;[exact(conj(Space High)Top)|split;[reflexivity|split;[auto|]]].
change(Yj done_ hp 0=panSem.Word data/\Yj done_ hp 8=panSem.Word(n2w 0) /\Yj done_ hp 16=panSem.Word cap).
unfold Yj;repeat split;rewrite W,YUa;[reflexivity|vm_compute;reflexivity|repeat constructor|reflexivity|vm_compute;reflexivity|repeat constructor|reflexivity|vm_compute;reflexivity|repeat constructor].
Qed.
Theorem YdL4 {F}(s t:state 64 F)hp rv:code s=Yh ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yi guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->let data:=Yab hp(n2w 24)in
exists cap,Ya s(strlit "cap")cap/\ rv=ValWord hp/\ w2n hp+24<=w2n data<=w2n Yz/\
Yj t hp 0=panSem.Word data/\Yj t hp 8=panSem.Word(n2w 0) /\Yj t hp 16=panSem.Word cap.
Proof.
intros C Hp Limit Run.
destruct(YdL3 s t hp rv C Hp Limit Run)as(esz&cap&_&Cap&_&_&R&Size&Fields).
exists cap;exact(conj Cap(conj R(conj Size Fields))).
Qed.
End Qzm.
Module QQ8.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qab Qam Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN.
Definition YdL5:prog 64:=Store(increment(strlit "stable_logs") (n2w 8)) (Var Local(strlit "nl")).
Definition YdL6(p:prog 64) :=match p with Store(Op Add[Var Local k;Const off]) (Var Local n) =>bool_decide(k=strlit "stable_logs") &&bool_decide(n=strlit "nl") &&bool_decide(off=n2w 8)
|_=>false end.
Definition YdL7(p:prog 64) :=match p with Seq a b=>YdL6 a&&negb(YdL6 b) |_=>false end.
Definition YdL8(p:prog 64) :=match p with DecCall k _ f _ q=>bool_decide(k=strlit "stable_logs") &&bool_decide(f=strlit "lst_new") &&YdL7 q|_=>false end.
Definition YdL9 mark parent:=YzL mark parent YlH/\
excludes_site(YhY mark parent) (fun _=>true)Yb4=true/\
mark Yb4=false.
Example stable_store_origins:YdL9 YdL6 YdL7/\ YdL9 YdL7 YdL8.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdLA {F} mark parent(s u:state 64 F)q:YdL9 mark parent ->code s=Yh ->reached Yb4 s q u ->mark q=true ->exists p v,reached Yb4 s p v/\ child_run p v q u/\ parent p=true.
Proof.
intros((D&P) &Root&Off)C At Mark.
destruct(Yf2 mark parent YlH D P Yb4 s u q C Root Off At Mark)as(p&v&Seen&Edge& [Ok|(f&args&ls&rt&Bad&_)]);[eauto|discriminate Bad].
Qed.
Import Qzm.
Lemma YdLB {F} (s u:state 64 F) (out:word 64) :mapped s ->YjJ(Yky(w2n out+96))s ->reached Yb4 s YdL5 u ->exists hp data,Ya u(strlit "stable_logs")hp/\ w2n out+96<=w2n hp/\ w2n hp+24<=w2n data<=w2n Yz/\ Yj u hp 0=panSem.Word data.
Proof.
intros M Floor At;destruct stable_store_origins as(First&Second).
destruct(YdLA _ _ _ _ _ First(proj1 M)At eq_refl)as(q&v&Seen&Edge&Q).
destruct q;try discriminate Q.
cbn[YdL7]in Q;apply andb_true_iff in Q as(L&R).
apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Eq ->]|[Eq _]];subst;try discriminate R.
destruct(YdLA _ _ _ _ _ Second(proj1 M)Seen ltac:(cbn[YdL7];rewrite R;reflexivity))as(p&x&Prev&Link&B).
destruct p;try discriminate B;cbn[YdL8]in B.
apply andb_true_iff in B as(Names&_);apply andb_true_iff in Names as(K&N).
apply bool_decide_spec in K,N;subst.
assert(Fn:FLOOKUP Yh(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yi guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(YP _ _(proj1 M)_ _ Prev)as C.
inversion Link;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&Lookup&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Lookup)as Bad;discriminate Bad end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof H as(vs&_&Lookup&_);pose proof(Yaj _ _ _ _ _ _ _ _ _ C Fn Lookup)as BodyEq;subst;assert(Inside:reached Yb4 s(Yi guestFn_lst_new)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Prev|eapply bound_run;exact H])end.
destruct(Yph _ _ _ _ _ _ factory_excludes_heap_primitives(proj1 M)receipt_heap_track Floor Inside eq_refl)as(hp&Heap&Old&Limit).
destruct(YdL4(set_locals ls(dec_clock x))u hp val C Heap Limit ltac:(assumption))as(cap&_& -> &Room&Ptr&_).
exists hp,(Yab hp(n2w 24));split;[apply YaS|auto].
Qed.
Lemma YdLC {F} (s u:state 64 F) (out:word 64) :mapped s ->YjJ(Yky(w2n out+96))s ->reached Yb4 s YdL5 u ->exists hp,Ya u(strlit "stable_logs")hp/\ w2n out+96<=w2n hp/\ w2n hp<=w2n Yz.
Proof.
intros M Floor At;destruct(YdLB s u out M Floor At)as(hp&data&Ptr&Old&Room&_).
exists hp;split;[exact Ptr|lia].
Qed.
End QQ8.
Module QVg.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qab Qam Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN QQ8 Qlk.
Definition YdLD(p:prog 64):=match p with|Dec k _ _ _=>bool_decide(k=strlit "stable_lp")|_=>false end.
Definition YdLE(p:prog 64):=match p with|Seq a b=>YdL6 a&&YdLD b|_=>false end.
Example stable_data_origins:YdL9 YdLD YdLE.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdLF p:YdL6 p=true ->p=YdL5.
Proof.
destruct p;try discriminate;unfold YdL6;repeat match goal with| |- context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;repeat rewrite andb_true_iff in B;destruct B as((K&N) &O).
apply bool_decide_spec in K,N,O;subst;reflexivity.
Qed.
Definition YdLG:=panLang.Load One(increment(strlit "stable_logs")(n2w 0)).
Theorem YdLH {F}(s u:state 64 F)(out:word 64)q v:mapped s ->YjJ(Yky(w2n out+96))s ->reached Yb4 s(Dec(strlit "stable_lp")One YdLG q)u ->eval u YdLG=Some v ->exists data,v=ValWord data/\w2n out+96<=w2n data<=w2n Yz.
Proof.
intros M Floor At V.
destruct(YdLA _ _ _ _ _ stable_data_origins(proj1 M)At eq_refl)as(p&x&Seen&Edge&Q).
destruct p;try discriminate Q;cbn[YdLE]in Q;apply andb_true_iff in Q as(A&B).
apply YdLF in A;subst p1.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[Eq Write]];[discriminate Bad|subst p2].
assert(Site:reached Yb4 s YdL5 x)by(eapply reached_child;[exact Seen|apply seq_left_run]).
destruct(YdLB s x out M Floor Site)as(hp&data&H&Old&Room&Ptr).
assert(Pos:Ya u(strlit "stable_logs")hp).
{ unfold Ya;rewrite(proj1(Ybl _ _ _ _ Write));exact H. }
pose proof(Ybe _ _ _(n2w 8)H)as Addr.
assert(Cell:Yj u hp 0=panSem.Word data).
{ unfold Yj in*;rewrite(Yr6 x u _(Var Local(strlit "nl"))_(w2n hp+8)
(path_mapped _ _ _ _ M Site)Addr ltac:(rewrite Yq by(pose proof(w2n_lt data);lia);lia)Write).
- exact Ptr.
- rewrite Yq by(pose proof(w2n_lt data);lia);lia.
}
exists data;split;[exact(Ytb u _ _ _ _ _ Pos Cell V)|lia].
Qed.
End QVg.
Module QSm.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qab Qam Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN QQ8 Qlk QVg Qak QcX Qa0 QbJ Qir Qjy Qh0.
Definition YdLI name:exp 64:=Op asm.Add[Var Local name;Panop Mul[Var Local(strlit "i");Const(n2w 8)]].
Definition YdLJ:=Store(YdLI(strlit "stable_lp"))(panLang.Load One(YdLI(strlit "lp"))).
Definition YdLK:prog 64:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Definition YdLL:=Seq YdLJ YdLK.
Definition YdLM:=While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "nl")))YdLL.
Definition YdLN {F}(s:state 64 F)data:=exists i,Ya s(strlit "stable_lp")data/\
Ya s(strlit "i")(n2w i) /\ w2n data+i*8<dimword 64.
Lemma YdLO {F} (s:state 64 F)name data i:Ya s name data ->Ya s(strlit "i")(n2w i) ->eval s(YdLI name)=Some(ValWord(data+n2w(i*8))%w).
Proof.
intros D I;unfold YdLI;cbn[eval extra.OPT_MMAP];rewrite D,I.
change(Some(ValWord(data+((n2w i*n2w 8)+n2w 0))%w)=Some(ValWord(data+n2w(i*8))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
Qed.
Lemma YdLP {F}(s t:state 64 F)data:YdLN s data ->evaluate(YdLJ,s)=(None,t) ->YdLN t data.
Proof.
intros(i&D&I&Fit)W;exists i;unfold Ya;rewrite(proj1(Ybl _ _ _ _ W));auto.
Qed.
Lemma YdLQ {F}(s t:state 64 F)data:mapped s ->YdLN s data ->evaluate(YdLL,s)=(None,t) ->YdLN t data.
Proof.
intros M(i&D&I&Fit)Run.
destruct(Ya3 _ _ _ _ Run)as(u&Put&Step).
destruct(YtR _ _ _ _ Put)as(v&V);destruct(Yg4 _ _ _ V)as[w ->].
destruct(YbK _ _ _ _ _ _(YdLO s _ data i D I)V Put)as(Domain&_).
rewrite(proj2 M)in Domain;apply YCp in Domain as(_&Limit);rewrite Yq in Limit by lia.
destruct(YcY _ _ _ _ Step)as(v&A& ->).
pose proof(proj1(Ybl _ _ _ _ Put))as Loc.
assert(Iu:Ya u(strlit "i")(n2w i))by(unfold Ya;rewrite Loc;exact I).
rewrite(Ybe _ _ _ _ Iu)in A;injection A as<-.
exists(i+1);split;[apply Yat;[discriminate|unfold Ya;rewrite Loc;exact D]|].
rewrite<-word_add_n2w;split;[apply YaS|].
change(heapEnd)with 33806089704 in Limit;change(dimword 64)with 18446744073709551616;lia.
Qed.
Definition YdLR(p:prog 64):=p=YdLM \/p=YdLL \/p=YdLJ \/p=YdLK.
Theorem YdLS {F}(s u:state 64 F)data p:mapped s ->YdLN s data ->reached YdLM s p u ->YdLN u data.
Proof.
intros M Init At.
assert(All:YdLR p/\ YdLN u data).
{ induction At as[|q v p u Prev IH Edge];[split;[left;reflexivity|exact Init]|].
destruct IH as([->|[->|[->| ->]]] &Cursor).
- unfold YdLM in Edge;inversion Edge;subst.
+split;[right;left;reflexivity|exact Cursor].
+split;[left;reflexivity|].
match goal with H:?r=None \/?r=Some panSem.Continue|- _=>destruct H as[->| ->]end.
*eapply(YdLQ(dec_clock v));[exact(path_mapped _ _ _ _ M Prev)|exact Cursor|eassumption].
*exfalso;match goal with H:evaluate(YdLL,_)=(Some panSem.Continue,_) |- _=>exact(Yun YdLL eq_refl _ _ _ H)end.
- unfold YdLL in Edge;inversion Edge;subst.
+split;[right;right;left;reflexivity|exact Cursor].
+split;[right;right;right;reflexivity|eapply YdLP;eassumption].
- inversion Edge.
- inversion Edge. }
exact(proj2 All).
Qed.
End QSm.
Module QL6.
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
Import QN QT QU QaC Qaw QQ Qah QcD QaO QaP Qad QbI QaG QZ Qg1 Qfs QdR Qdd Qbc QaL Qae.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ Qaf Qbf Qc1 Qlj QbN QgO Qai QbE QG Q1V QgM QfZ Qck Qfk QY QL5 Qc8 QaeM QaO Qmn Qkr QjL.
Import alignment.
Import Qax QAm Qa4 QfY QaN Qcf Qbp Qbe Qah Qbu QA0 QdN Qao Qbn Qbt QbX Qab Qkj Qwa Qc1 Qeu Qdx Qfl Qmd Qc4 QaS QgM Qcl QcP QaeN QQ8 QiT Qbr Qam Qgo Qak Qgy Qag QdJ Qdq QcV.
Definition YdLT:= [(0,strlit "tx_regular_gas");(8,strlit "tx_state_gas_nat");
(48,strlit "tx_blob_gas_used");(16,strlit "tx_gas_used")].
Definition YdLU(p:prog 64):=match p with|Store(Op asm.Add[Var Global k;Const _])_=>bool_decide(k=strlit "bo") |_=>false end.
Example receipt_counter_sites_checked:filter YdLU(invariant_sites YKs Yb4) =map(fun entry=>accumulate(fst entry)(snd entry))YdLT.
Proof. vm_compute;reflexivity. Qed.
Theorem YdLV {F}(start en ret:state 64 F)lower out:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Ybf en ->lower<=clock ret ->evaluate(Ybf,en)=(Some(panSem.Return(ValWord out)),ret) ->exists bo,FLOOKUP(globals ret)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=w2n out/\w2n out+96<=dimword 64.
Proof.
intros M B Prior Saved Visit Time Run.
pose proof(YbiO _ _ _ Run)as Earlier.
destruct(YdKE start en(lower+1)M B Prior Saved Visit ltac:(lia))as(bo&hp&Name&Heap&Old&Lim).
pose proof(YP _ _(proj1 M)_ _ Visit)as C.
destruct(YAW en ret _ C Run)as(buf&Ret&Ptr&Bound).
unfold ValWord in Ret;injection Ret as<-;rewrite Heap in Ptr;injection Ptr as<-.
exists bo;split.
- rewrite(Yar _ _(proj1 block_output_name_checked) (Ybf,en)C eq_refl _ _ Run);exact Name.
- split;[exact Old|specialize(Bound Lim);change(w2n hp+96<=2952790016)in Bound;change(dimword 64)with 18446744073709551616;lia].
Qed.
Import QSm.
Definition YdLW {F}(s:state 64 F)frame:=
(forall p,List.In p(invariant_sites YKs Yb4) ->YdKx p=true ->p<>YdL5 ->p<>YdLJ ->YdLU p=false ->Yd0 Yb4 s(fun st=>holds frame(memory st))p) /\
(forall p f args,List.In p(invariant_sites YKs Yb4) ->YdKy f=true ->f<>strlit "lst_new" ->YN p f args ->YcF Yb4 s(fun st=>holds frame(memory st))p f args).
End QL6.
Module QER.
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
Import Qac QJ QT QN Qaf Qfw Qew Qdd QU QQ Qab QZ QaO Qao QHe QdJ Qdq Qad Qaw QaC Qacp QbX QAL Qbt QaeL QaP Qaa Qam Qdr Qbr Qgo QL6 QG Qai Qkr QjL.
Open Scope N_scope.
Local Opaque Yh evaluate Ybf.
 
Definition wrapper_call(f:funname)(args:list(exp 64)):bool:=
(bool_decide(f=strlit "memzero") &&match args with[Var Local k;Const n]=>bool_decide(k=strlit "out") &&(w2n n=?96)|_=>false end) ||existsb(fun g=>bool_decide(f=strlit g))["account_deployable";"process_create_message";"process_message";"frame_state_gas_used"].
Example wrapper_body_checked:out_checked wrapper_call Y2N=true/\
Ypt(Yi guestFn_memzero)=true/\
checked_frame_control YdKV(frame_call(fun _=>false)0)(Yi guestFn_frame_state_gas_used)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YdLX(f:funname):=List.In f(map strlit["account_deployable";"process_create_message";"process_message"]).
 
 
End QER.
Module QFn.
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
Import Qac QJ QT QN Qaf Qfw Qew Qdd QU QQ Qab QZ QaO Qao.
Open Scope N_scope.
Import QHe.
 
Inductive top_reached {F}(root:prog 64)(start:state 64 F):prog 64->state 64 F->Prop:=
|top_root:top_reached root start root start|top_seq_left p q s:top_reached root start(Seq p q)s ->top_reached root start p s|top_seq_right p q s u:top_reached root start(Seq p q)s ->evaluate(p,s)=(None,u) ->top_reached root start q u|top_branch g p q s w:top_reached root start(If g p q)s ->eval s g=Some(ValWord w) ->top_reached root start(if negb(bool_decide(w=n2w 0))then p else q)s|YdLY x sh e p s val:top_reached root start(Dec x sh e p)s ->eval s e=Some val ->sh=shape_of val ->top_reached root start p(set_var x val s)
|top_cont key sh f args q s body ls rt val u:top_reached root start(DecCall key sh f args q)s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->shape_of val=sh ->shape_of val=rt ->top_reached root start q(set_var key val(set_locals(locals s)u)).
Arguments top_root {F root start}.
Arguments top_seq_left {F root start}.
Arguments top_seq_right {F root start}.
Arguments top_branch {F root start}.
Arguments YdLY {F root start}.
Arguments top_cont {F root start}.
Lemma YdLZ {F}{root}{start:state 64 F}{p s}:top_reached root start p s ->reached root start p s.
Proof.
induction 1;[apply reached_root|..];(eapply reached_child;[exact IHtop_reached|]);first[apply seq_left_run|apply seq_right_run;eassumption|apply branch_run;eassumption|apply dec_run;eassumption|eapply continuation_run;eassumption].
Qed.
Lemma YdLa {F} root(start:state 64 F)p s q u:top_reached root start p s ->top_reached p s q u ->top_reached root start q u.
Proof.
intros Head Tail;induction Tail;[exact Head|eapply top_seq_left;exact IHTail|eapply top_seq_right;[exact IHTail|eassumption]
|eapply top_branch;[exact IHTail|eassumption]|eapply YdLY;[exact IHTail|eassumption|eassumption]|eapply top_cont;[exact IHTail|eassumption..]].
Qed.
Section TopFrame.
Context {F:Type}(root:prog 64)(start:state 64 F)(a o:word 64)(w:word_lab 64).
Hypothesis M:mapped start.
Hypothesis Below:w2n a+8<=w2n o.
Hypothesis Fit:w2n o+96<=dimword 64.
Variable allow:funname->list(exp 64)->bool.
Hypothesis Calls:forall p st f args pc ls sh v u,top_reached root start p st ->YN p f args ->allow f args=true ->Ya st(strlit "out")o ->QJ.entry_call st f args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory st a=w ->memory u a=w.
Ltac triv:=match goal with H:(_,_)=(_,_)|-_=>injection H as<- <- end;split;[cbn[memory empty_locals set_locals set_clock];assumption|intros Hn;first[assumption|discriminate Hn]].
Lemma YdLb p:out_checked allow p=true ->forall s t r,top_reached root start p s ->evaluate(p,s)=(r,t) ->YYf r ->YdKU a o w s ->memory t a=w/\(r=None ->Ya t YdKS o).
Proof.
induction p;cbn[out_checked];intros Q st t r R E Good(Out&Live);try discriminate Q;pose proof E as E0;pose proof(YP _ _(proj1 M)_ _(YdLZ R))as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- triv.
- apply andb_true_iff in Q as[K B];apply YdKT in K.
destruct(eval st e)as[val|]eqn:V;[|triv];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|triv].
destruct(evaluate(p,_))as[o' u]eqn:Body;injection E as<- <-.
assert(In:YdKU a o w(set_var m val st)).
{ split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Out]|exact Live]. }
destruct(IHp B _ _ _(YdLY _ _ _ _ _ _ R V S)Body Good In)as(L&H).
split;[exact L|intros ->;specialize(H eq_refl);unfold Ya in*;cbn[set_locals locals]].
destruct(FLOOKUP(locals st)m);rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
- destruct v;[|discriminate Q];apply YdKT in Q.
destruct(eval st e)as[val|];[|triv];destruct(is_valid_value _ _ _ _);[|triv];injection E as<- <-.
split;[exact Live|intros _;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
- repeat match type of Q with context[match ?x with _=>_ end]=>destruct x;try discriminate Q end.
apply andb_true_iff in Q as[K Cb];apply bool_decide_spec in K;match type of K with ?k=_=>subst k end;apply N.leb_le in Cb.
destruct(eval st(Op asm.Add[Var Local YdKS;Const w0]))as[[[dst]| |]|]eqn:A;try solve[triv].
destruct(eval st e0)as[val|];[|triv].
destruct(mem_stores _ _ _ _)as[mem|];injection E as<- <-;[|split;[exact Live|intros _;exact Out]].
pose proof A as A1;cbn[eval extra.OPT_MMAP]in A1;unfold Ya in Out;rewrite Out in A1;cbn in A1.
injection A1 as Dst;rewrite(proj1 WORD_ADD_0)in Dst.
assert(Low:w2n o<=w2n dst).
{ rewrite<-Dst,<-(n2w_w2n w0),Yq by lia;lia. }
split;[|intros _;exact Out].
rewrite(Yr6 st _ _ e0 dst(w2n o) (path_mapped _ _ _ _ M(YdLZ R))A Low E0 a ltac:(lia));exact Live.
- apply andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[o1 u]eqn:L.
destruct o1 as[x|].
+injection E as<- <-;exact(IHp1 A _ _ _(top_seq_left _ _ _ R)L Good(conj Out Live)).
+destruct(IHp1 A _ _ _(top_seq_left _ _ _ R)L Logic.I(conj Out Live))as[L1 H1].
exact(IHp2 B _ _ _(top_seq_right _ _ _ _ R L)E Good(conj(H1 eq_refl)L1)).
- apply andb_true_iff in Q as[A B];destruct(eval st e)as[[[ww]| | ]|]eqn:G;try solve[triv].
pose proof(top_branch _ p1 p2 _ _ R G)as BR.
destruct(negb _);[exact(IHp1 A _ _ _ BR E Good(conj Out Live))|exact(IHp2 B _ _ _ BR E Good(conj Out Live))].
- lazymatch type of R with top_reached _ _(Call ?x _ _)_=>destruct x as[[[[kind key]|] [handler|]]|]end;try destruct kind;try discriminate Q.
all:try(apply andb_true_iff in Q as[K Q];apply YdKT in K).
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|triv].
all:destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|triv].
all:destruct(clock st=?0)eqn:Cl;[triv|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert(Entry:entry_call st m l pc ls sh)by(exists vs;auto).
all:rewrite C in L;destruct(evaluate(pc,_))as[res u]eqn:B.
all:destruct res as[[| | | |v| |]|];try solve[injection E as<- <-;contradiction].
all:pose proof(Calls _ _ _ _ _ _ _ _ _ R(conj eq_refl eq_refl)Q Out Entry B Live)as D.
all:repeat match type of E with context[if ?b then _ else _]=>destruct b end;injection E as<- <-.
all:split;[exact D|intros Hn;try discriminate Hn;unfold Ya in*;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;try destruct(decide _);congruence].
- apply andb_true_iff in Q as[Q B];apply andb_true_iff in Q as[K Af];apply YdKT in K.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V;[|triv].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|triv].
destruct(clock st=?0)eqn:Cl;[triv|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls sh)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[res u]eqn:Run.
destruct res as[[| | | |v| |]|];try solve[injection E as<- <-;contradiction].
pose proof(Calls _ _ _ _ _ _ _ _ _ R(conj eq_refl eq_refl)Af Out Entry Run Live)as D.
destruct(_&&_)%bool eqn:Sh;[|triv];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[res z]eqn:Body;injection E as<- <-.
lazymatch type of Body with evaluate(_,?x)=_=>assert(In:YdKU a o w x)end.
{ split;[unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact D]. }
destruct(IHp B _ _ _(top_cont _ _ _ _ _ _ _ _ _ _ _ R Entry Run S T)Body Good In)as(L1&H1).
split;[exact L1|intros ->;specialize(H1 eq_refl);unfold Ya in*;cbn[set_locals locals]].
destruct(FLOOKUP(locals st)m);rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
- destruct(eval st e);[destruct(_<=?_)|];triv.
Qed.
Theorem YdLc p s t v:out_checked allow p=true ->top_reached root start p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Ya s YdKS o ->memory s a=w ->memory t a=w.
Proof. intros Q R E Out Live;exact(proj1(YdLb p Q s t _ R E Logic.I(conj Out Live))). Qed.
End TopFrame.
End QFn.
Module QHz.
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
Import Qac QJ QT QN Qaf Qfw Qew Qdd QU QQ Qab QZ QaO Qao QHe QdJ Qdq Qad Qaw QaC Qacp QbX QAL Qbt QaeL QaP Qaa Qam Qdr Qbr Qgo QL6 QG Qai Qkr QjL.
Open Scope N_scope.
Local Opaque Yh evaluate Ybf.
Import QER QFn.
 
Lemma YdLd {F}(en x:state 64 F)(a o:word 64):w2n a+8<=w2n o ->w2n o+96<=dimword 64 ->code x=Yh ->top_reached Ybf en Y2N x ->
(forall p st f args pc ls sh v u,YdLX f ->top_reached Ybf en p st ->YN p f args ->QJ.entry_call st f args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) ->forall p st f args pc ls sh v u,top_reached Y2N x p st ->YN p f args ->wrapper_call f args=true ->Ya st(strlit "out")o ->QJ.entry_call st f args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory st a=memory x a ->memory u a=memory x a.
Proof.
intros Below Fit Cx Body Driver p st f args pc ls sh v u R Here Allow Out Entry Run Live.
pose proof(YP _ _ Cx _ _(YdLZ R))as Cs.
unfold wrapper_call in Allow;apply orb_true_iff in Allow as[Zero|Helper].
- apply andb_true_iff in Zero as[Z Shape];apply bool_decide_spec in Z;subst f.
repeat match type of Shape with context[match ?x with _=>_ end]=>destruct x;try discriminate Shape end.
apply andb_true_iff in Shape as[K N];apply bool_decide_spec in K;apply N.eqb_eq in N;match type of K with ?k=_=>subst k end.
destruct Entry as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Out;rewrite Out in A;cbn in A;injection A as<-.
unfold lookup_code in L;rewrite Cs,YWO in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
match type of N with w2n ?c=_=>rewrite<-(n2w_w2n c),N in Run end.
lazymatch type of Run with evaluate(_,?st0)=_=>set(entry:=st0)in Run end.
assert(D:Ya entry(strlit "dst")o)by reflexivity.
assert(Nw:Ya entry(strlit "n")(n2w 96))by reflexivity.
destruct(YdBy entry o 96 a D Nw ltac:(change(128<18446744073709551616);lia)ltac:(lia) (or_introl Below))as[W B].
assert(Ce:code entry=Yh)by exact Cs.
assert(Layout:YcLW(Yi guestFn_memzero)entry a 0).
{ split;[intros e value s0 dst val Rch _;exact(W e value s0 dst val Rch)|intros e value s0 dst Rch _;exact(B e value s0 dst Rch)]. }
rewrite(YcLY _ _ _ _ Ce Layout(Yi guestFn_memzero,entry)(reached_root _ _) (proj1(proj2 wrapper_body_checked))_ _ Run(N.le_0_l _)).
exact Live.
- apply existsb_exists in Helper as(g&In&Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]].
1-3:lazymatch type of Here with YN _ ?f _=>rewrite(Driver p st f args pc ls sh v u ltac:(cbn[YdLX map List.In];tauto) (YdLa _ _ _ _ _ _ Body R)Here Entry Run);exact Live end.
pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yh(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yi guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yaj _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
exact(YdKY(Yi guestFn_frame_state_gas_used)(set_locals ls(dec_clock st))
(YiE a(memory x a))(fun _=>false)0 _ Cs ltac:(intros f0 vs0 p0 ls0 rt0 Bad;discriminate Bad)
(proj2(proj2 wrapper_body_checked))_ _ v(reached_root _ _)Run Live).
Qed.
 
Theorem YdLe {F}(en ret:state 64 F)(out a:word 64):mapped en ->evaluate(Ybf,en)=(Some(panSem.Return(ValWord out)),ret) ->w2n a+8<=w2n out ->w2n out+96<=dimword 64 ->
(forall p st f args pc ls sh v u,YdLX f ->top_reached Ybf en p st ->YN p f args ->QJ.entry_call st f args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) ->memory ret a=memory en a.
Proof.
intros M Run Below Fit Driver.
pose proof(YbiO _ _ _ Run)as Spent.
destruct(YAW en ret _(proj1 M)Run)as(o&V&Hp&_);unfold ValWord in V;injection V as<-.
pose proof Run as Run0.
rewrite(proj1 wrapper_allocation)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
destruct(Ybb _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&value&mid&u&Args&Look&Call&Tail&Ret).
change(Some[ValWord(n2w 96:word 64)]=Some vs)in Args;injection Args as<-.
assert(D:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
pose proof Look as Look0.
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YdU entry mid(n2w 96)value(proj1 M)eq_refl Call)as(p&Heap&_&_& -> &Mem&_).
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord p))in Heap;rewrite Hp in Heap;injection Heap as<-.
set(x:=set_var(strlit "out")(ValWord out)(set_locals(locals en)mid))in Tail.
assert(Body:top_reached Ybf en Y2N x).
{ assert(Root:top_reached Ybf en(DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)]Y2N)en).
{ pose proof(@top_root F Ybf en)as R0;rewrite(proj1 wrapper_allocation)in R0 at 2.
refine(top_seq_right _ _ _ _ R0 _);rewrite evaluate_eqn;reflexivity. }
eapply top_cont;[exact Root|exists[ValWord(n2w 96)];split;[reflexivity|split;[exact Look0|lia]]|exact Call|reflexivity|reflexivity]. }
assert(Outx:Ya x(strlit "out")out)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M(YdLZ Body)).
pose proof(YdLd en x a out Below Fit(proj1 Mx)Body Driver)as Calls.
pose proof(YdLc Y2N x a out(memory x a)Mx Below Fit wrapper_call Calls Y2N x u _(proj1 wrapper_body_checked)top_root Tail Outx eq_refl)as Kept.
subst ret;unfold YcQ;cbn[memory set_locals];rewrite Kept;unfold x;cbn[memory set_var set_locals];rewrite Mem;reflexivity.
Qed.
End QHz.
Module QHD.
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
Import Qac QJ QT QN Qaf Qfw Qew Qdd QU QQ Qab QZ QaO Qao QHe QdJ Qdq Qad Qaw QaC Qacp QbX QAL Qbt QaeL QaP Qaa Qam Qdr Qbr Qgo QL6 QG Qai Qkr QjL.
Open Scope N_scope.
Local Opaque Yh evaluate Ybf.
Import QFn QER QHe Qi6 Qnh Qae.
Import alignment.
Local Opaque Y2N.
 
Definition zero_call:=match Y2N with Seq z _=>z|_=>Skip end.
Definition YdLf:=match Y2N with Seq _ d=>d|_=>Skip end.
Definition YdLg:=match YdLf with Dec _ _ _ b=>b|_=>Skip end.
Definition YdLh:=match YdLg with Seq i _=>i|_=>Skip end.
Definition YdLi:=match YdLg with Seq _ r=>r|_=>Skip end.
Definition branch_guard:=match YdLh with If g _ _=>g|_=>Const(n2w 0)end.
Definition YdLj:=match YdLh with If _ d _=>d|_=>Skip end.
Definition YdLk:=match YdLh with If _ _ e=>e|_=>Skip end.
Definition YdLl:=match YdLj with DecCall _ _ _ a _=>a|_=>[]end.
Definition YdLm:=match YdLj with DecCall _ _ _ _ t=>t|_=>Skip end.
Definition YdLn:=match zero_call with Call k _ _=>k|_=>None end.
Fixpoint dep_ahead(p:prog 64):bool:=match p with|DecCall _ _ f _ b=>bool_decide(f=strlit "account_deployable")||dep_ahead b|Call _ f _=>bool_decide(f=strlit "account_deployable")
|Seq a b|If _ a b=>dep_ahead a||dep_ahead b|Dec _ _ _ b=>dep_ahead b|_=>false end.
Local Transparent Y2N.
Example wrapper_spine:Y2N=Seq zero_call YdLf/\YdLf=Dec(strlit "frame")One(Const(n2w 0))YdLg/\
YdLg=Seq YdLh YdLi/\YdLh=If branch_guard YdLj YdLk/\
YdLj=DecCall(strlit "dep")One(strlit "account_deployable")YdLl YdLm/\
zero_call=Call YdLn(strlit "memzero")[Var Local(strlit "out");Const(n2w 96)] /\YdLn=Some(None,None) /\
dep_ahead zero_call=false/\dep_ahead YdLi=false/\dep_ahead YdLk=false/\dep_ahead YdLm=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Y2N zero_call YdLf YdLg YdLh YdLi branch_guard YdLj YdLk YdLl YdLm YdLn.
Definition YdLo {F}(en s:state 64 F)(out:word 64):=Ya s(strlit "out")out/\(exists hs,Yo s hs/\aligned 3 hs/\w2n out<=w2n hs<=w2n Yz) /\
FLOOKUP(globals s)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\FLOOKUP(globals s)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
memaddrs s=memaddrs en/\be s=be en/\(forall a,w2n a+8<=w2n out ->memory s a=memory en a).
Lemma Yb2w {F}(en u:state 64 F)out body ls rt val:code en=Yh ->Yo en out ->w2n out<=w2n Yz ->QJ.entry_call en(strlit "alloc")[Const(n2w 96)]body ls rt ->evaluate(body,set_locals ls(dec_clock en))=(Some(panSem.Return val),u) ->YdLo en(set_var(strlit "out")val(set_locals(locals en)u))out.
Proof.
intros C Hp Lim(vs&A&L&Tick)Run.
change(Some[ValWord(n2w 96:word 64)]=Some vs)in A;injection A as<-.
assert(D:FLOOKUP Yh(strlit "alloc")=Some([(strlit "n",One)],(Yi guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Be.
lazymatch type of Run with evaluate(_,?st)=_=>destruct(YdU st u(n2w 96)val C eq_refl Run)as(p&Heap&Room&Hi& -> &Mem&G)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord p))in Heap;unfold Yo in Hp;rewrite Hp in Heap;injection Heap as<-.
unfold YdLo,Ya,Yo;cbn[set_var set_locals locals globals memory memaddrs be].
rewrite G;cbn[set_locals dec_clock set_clock globals]in*.
split;[rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]|].
split;[exists(Yab out(n2w 96));rewrite FLOOKUP_UPDATE;destruct(decide _);[|congruence];split;[reflexivity|split;[apply aligned_align|]]|].
{ pose proof(Room ltac:(lia))as R;rewrite w2n_n2w,N.mod_small in R by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !FLOOKUP_UPDATE;destruct(decide _);[discriminate|];destruct(decide _);[discriminate|].
split;[reflexivity|split;[reflexivity|split;[exact Dom|split;[exact Be|intros a _;rewrite Mem;reflexivity]]]].
Qed.
Ltac spine_rw H:=destruct wrapper_spine as(S1&S2&S3&S4&S5&S6&_);first[rewrite S1 in H|rewrite S2 in H|rewrite S3 in H|rewrite S4 in H|rewrite S5 in H|idtac].
End QHD.
Module QGv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH QyC.
Import Qaa Qbt Qap Qut QlP Qdu QoZ QoI QqR QyG QEa Qmz Qc7 Qno QbD Qkp Qsc Qco Qss QkV Qax QAY QEV QEb QE8 Qgp QEm Qcx Qv9 Qdr QcA ProtectedGlobal QA2 Qay QA5 Qfb QEW.
Import Parameters.
Import alignment.
Local Opaque YtV YwV YHu YdHp strip_decs ld Y3d YWx.
Lemma YdLp {F} name sh e p(s t:state 64 F)x:evaluate(Dec name sh e p,s)=(Some(Exception evm_tag x),t) ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(Some(Exception evm_tag x),u) /\
t=set_locals(res_var(locals u)(name,FLOOKUP(locals s)name))u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(p,_))as[r u]eqn:B;intros[= -> <-];exists v,u;auto.
Qed.
Example finish_tail_quiet:evm_free YeH(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YHu))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma scratch_order_up cap cap' g:cap<=cap' ->Yd8 cap g ->Yd8 cap' g.
Proof. intros L(fp&sp&F1&S1&O);exists fp,sp;repeat split;try assumption;lia. Qed.
 
Import Qmv Qmz Qkp QkV.
Local Lemma direct_decl_frame {F} name sh e p(s t:state 64 F)value:evaluate(Dec name sh e p,s)=(Some(Exception evm_tag value),t) ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(Some(Exception evm_tag value),u) /\
memory t=memory u/\ globals t=globals u.
Proof.
intros E;destruct(YdLp _ _ _ _ _ _ _ E)as(v&u&V&S&Run& ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.
Theorem marked_finish_child_evm_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:YdBc Rr fs_ok)root(start s t:state 64 F)base oev ocont rec ev x:code start=Yh ->Ypt root=true ->decls_good Yn4 root=true ->Ysd Yn4 start ->YKN start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yi guestFn_finish_child)s ->mapped s ->Ywi s base oev ocont rec ev ->Yd8(w2n rec)(globals s) ->rec<>base ->
(forall p w rec,Rr p w ->YXQ p=true ->excludes_site YDc neutral p=true ->check_live false p=true ->Yqq p ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->Yd8(w2n rec)(globals w) ->Y6l p w) ->evaluate(Yi guestFn_finish_child,s)=(Some(Exception evm_tag x),t) ->exists rec' ev',Ywi t base oev ocont rec' ev' /\Yd8(w2n rec')(globals t).
Proof.
intros C0 Qr Dr Gs Es Sub R0 Map Placed Order NotBase ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp&SLp&SXq&SLq&SXt&SLt).
destruct finish_fragments as(Fp&Dp&Xp&Np&Kr&Kp&Km&Kmm&Fq&Dq&Xq&Nq&Km' &Kmm' &Ft&Dt&Xt&Tail).
assert(GlR:forall p w,reached root start p w ->Ysd Yn4 w)by(intros p w P;exact(proj1(YcM6 Yn4 guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YKN w).
{ intros p w P;destruct Es as(y&Gy&Sy);pose proof(YdB9 root start p w _ _ P Gy)as Hg;destruct Hg as(z&Gz&Sz);exists z;split;[exact Gz|congruence]. }
pose proof Placed as(Ev&Cc&Chain&O0&O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as H1;destruct H1 as(v1&u1&V1&S1&E1&Dm1&Dg1);clear E.
cbn[eval]in V1;rewrite Cc in V1;injection V1 as<-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as H2;destruct H2 as(v2&u2&V2&S2&E2&Dm2&Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as H3;destruct H3 as(v3&u3&V3&S3&E3&Dm3&Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(YdHq st rec0 0 v3 parent ltac:(hw)V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as H4;destruct H4 as(v4&u4&V4&S4&E4&Dm4&Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(YdHq st rec0 16 v4 kind ltac:(hw)V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as H5;destruct H5 as(v5&u5&V5&S5&E5&Dm5&Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as H6;destruct H6 as(v6&u6&V6&S6&E6&Dm6&Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as H7;destruct H7 as(v7&u7&V7&S7&E7&Dm7&Dg7);clear E6.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as H8;destruct H8 as(v8&u8&V8&S8&E8&Dm8&Dg8);clear E7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as H9;destruct H9 as(v9&u9&V9&S9&E9&Dm9&Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as H10;destruct H10 as(v10&u10&V10&S10&E10&Dm10&Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as H11;destruct H11 as(v11&u11&V11&S11&E11&Dm11&Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1(eq_trans Dm2(eq_trans Dm3(eq_trans Dm4(eq_trans Dm5(eq_trans Dm6(eq_trans Dm7(eq_trans Dm8(eq_trans Dm9(eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1(eq_trans Dg2(eq_trans Dg3(eq_trans Dg4(eq_trans Dg5(eq_trans Dg6(eq_trans Dg7(eq_trans Dg8(eq_trans Dg9(eq_trans Dg10 Dg11))))))))))).
enough(Final:exists pr pa,Ywi u11 base oev ocont pr pa/\Yd8(w2n pr)(globals u11)).
{ destruct Final as(pr&pa&Pl&Rest);exists pr,pa;rewrite Gend.
split;[exact(YJK _ _ _ _ _ _ _ Mend Gend Pl)|].
exact Rest. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq YtV(Seq Y3d(Seq YWx(Seq YwV(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YHu))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq YtV(Seq Y3d(Seq YWx(Seq YwV(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YHu))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(Cw:code w=Yh)by exact C.
assert(Pw:Ywi w base oev ocont rec0 ev0)by exact(YJK s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Ow:Yd8(w2n rec0)(globals w))by exact Order.
assert(Wrec:Ya w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:Ya w(strlit "parent")parent)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 ->YKl rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold YKl,YcLg;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(Rpre:reached root start YtV w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr YtV w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(Fin:exists rec' ev',Ywi u11 base oev ocont rec' ev' /\Yd8(w2n rec')(globals u11)).
{ pose proof(YJS _ _ _ _ _ E11)as Sc1;destruct Sc1 as[(r' &Er&A1)|(y1&A1&E12)].
- injection Er as<-.
pose proof(YdBZ YtV w w u11 YtV _ base oev ocont rec0 ev0 Cw(Y19 root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF YtV w rec0 RrPre Fp SXp SLp YdHr(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1&_).
exists rec0,ev0;split;[exact P1|exact(YY7 YtV w u11(w2n rec0)_ Cw ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(intros k In;cbn[YIz List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)].
- pose proof(YdBZ YtV w w y1 YtV None base oev ocont rec0 ev0 Cw(Y19 root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF YtV w rec0 RrPre Fp SXp SLp YdHr(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1&Keep1).
pose proof(YY7 YtV w y1(w2n rec0)_ Cw ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(intros k In;cbn[YIz List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)as O1.
assert(Lk:forall key,keeps_local key YtV=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)by(intros key K;exact(YeJ key(YtV,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:Ya y1(strlit "rec")rec0)by(unfold Ya;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:Ya y1(strlit "parent")parent)by(unfold Ya;rewrite(Lk _ Kp);exact Wpar).
assert(G0:Yj y1 rec0 0=panSem.Word parent)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:Yj y1 rec0 16=panSem.Word kind)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
pose proof(YJS _ _ _ _ _ E12)as Sc2;destruct Sc2 as[(r' &Er&A2)|(y2&A2&E13)].
{ exfalso;injection Er as<-.
assert(Cy1:code y1=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(YjE(Y3d,y1)Cy1 ltac:(vm_compute;reflexivity)_ _ A2 x eq_refl). }
pose proof(YJS _ _ _ _ _ E13)as Sc3;destruct Sc3 as[(r' &Er&A3)|(y3&A3&E14)].
{ exfalso;injection Er as<-.
assert(Cy2:code y2=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ A2),(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(YjE(YWx,y2)Cy2 ltac:(vm_compute;reflexivity)_ _ A3 x eq_refl). }
pose proof(YdBa y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)as Hpop.
destruct Hpop as(prev' &m48' &m56' &P3&Gap' &_&_&_&_&_&_).
pose proof(YcLb _ _ _ _ A2)as Hy2;destruct Hy2 as(e2&_&Y2).
pose proof(YcLb _ _ _ _ A3)as Hy3;destruct Hy3 as(e3&_&Y3).
assert(O3:Yd8(w2n prev')(globals y3)).
{ apply(scratch_order_up(w2n rec0));[destruct(Yts ev0 Rd);lia|].
destruct O1 as(fp&sp&Fo1&So1&Oo);exists fp,sp;rewrite Y3,Y2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);exact(conj Fo1(conj So1 Oo)). }
assert(Ry3:reached root start(Seq YwV(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YHu)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
assert(Rpost:reached root start YwV y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr YwV y3).
{ eapply Cl;[|apply seq_left_run|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
assert(Cy3:code y3=Yh)by exact(YP _ _ C0 _ _ Ry3).
pose proof(YJS _ _ _ _ _ E14)as Sc4;destruct Sc4 as[(r' &Er&A4)|(y4&A4&E15)].
+injection Er as<-.
pose proof(YdBZ YwV y3 y3 u11 YwV _ base oev ocont prev' parent Cy3(Y19 root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3(ResF YwV y3 prev' RrPost Fq SXq SLq YdHs(proj1(proj2 P3))O3)A4)as Hq;destruct Hq as(P4&_).
exists prev',parent;split;[exact P4|exact(YY7 YwV y3 u11(w2n prev')_ Cy3 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(intros k In;cbn[YIz List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)O3 A4 I)].
+exfalso.
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YHu))y4)by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
exact(YjE(_,y4)(YP _ _ C0 _ _ Ry4)finish_tail_quiet _ _ E15 x eq_refl). }
destruct Fin as(rec' &ev' &Pf&Of).
exists rec',ev';split;[refine(YJK u11 _ _ _ _ _ _ _ _ Pf);reflexivity|exact Of].
Qed.
End QGv.
Module QIV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Import list.
Import finite_map alist.
Import Qgw QbB QU QJ.
Open Scope N_scope.
 
Definition YdLq:=List.map strlit["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"].
Lemma YdLr:FLOOKUP Yh(strlit "start_child")=Some(List.map(fun k=>(k,One))YdLq,(Yi guestFn_start_child,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YdLs {A B}(R:A->B->Prop)x xs vs:LIST_REL R(x::xs)vs ->exists y ys,vs=y::ys/\R x y/\LIST_REL R xs ys.
Proof. inversion 1;subst;eauto. Qed.
Lemma YdLt {A B}(R:A->B->Prop)vs:LIST_REL R[]vs ->vs=[].
Proof. inversion 1;reflexivity. Qed.
Theorem YdLu {F}(s:state 64 F)(vs:list(v 64))pc ls rt:code s=Yh ->lookup_code(code s)(strlit "start_child")vs=Some(pc,(ls,rt)) ->pc=Yi guestFn_start_child/\exists a b c d e f g h,vs=[ValWord a;ValWord b;ValWord c;ValWord d;ValWord e;ValWord f;ValWord g;ValWord h] /\
ls=FEMPTY|++ZIP(YdLq,vs).
Proof.
intros C L;unfold lookup_code in L;rewrite C,YdLr in L.
destruct(_&&_)%bool eqn:B in L;[|discriminate L];injection L as<- <- _;split;[reflexivity|].
apply Bool.andb_true_iff in B as(_&B);apply bool_decide_spec in B;cbn[List.map YdLq]in B.
do 8(let y:=fresh "y" in let S:=fresh "S" in let W:=fresh "W" in
let B2:=fresh "Bn" in destruct(YdLs _ _ _ _ B)as(y& ? & -> &S&B2);clear B;rename B2 into B;cbn[snd]in S;destruct(Yfh y(eq_sym S))as(W& ->)).
rewrite(YdLt _ _ B).
do 8 eexists;split;reflexivity.
Qed.
Theorem YdLv {F}(s:state 64 F)args pc ls rt:code s=Yh ->entry_call s(strlit "start_child")args pc ls rt ->let e:=set_locals ls(dec_clock s)in
pc=Yi guestFn_start_child/\exists a b c d x f g h,extra.OPT_MMAP(eval s)args=Some[ValWord a;ValWord b;ValWord c;ValWord d;ValWord x;ValWord f;ValWord g;ValWord h] /\
Ya e(strlit "cm")a/\Ya e(strlit "kind")b/\Ya e(strlit "child_mark")c/\Ya e(strlit "child_mem_mark")d/\
YiZ e YfI.
Proof.
intros C(vs&A&L&_)e.
destruct(YdLu s vs pc ls rt C L)as(Pc&a&b&c&d&x&f&g&h& -> & ->).
split;[exact Pc|exists a,b,c,d,x,f,g,h;split;[exact A|]].
unfold e,Ya,YiZ;cbn[set_locals locals YdLq List.map ZIP].
split;[|split;[|split;[|split]]];
[rewrite FLOOKUP_FUPDATE_LIST;cbn;reflexivity..|].
intros k In;cbn[YfI List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];eexists;unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;cbn;reflexivity.
Qed.
End QIV.
Module QH3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH QyC Qaa Qbt Qap Qut QlP Qdu QoZ QoI QqR QyG QEa Qmz Qc7 Qno QbD Qkp Qsc Qco Qss QkV Qax QAY QEV QEb QE8 Qgp QEm Qfb QIJ QIO QEW Qao.
Import Parameters.
Import alignment.
Import LowCells QbX Qacp QaCv Qax.
Import list.
Import alist.
Import Qq3 Qax.
Open Scope N_scope.
 
Definition cm_w(f:funname):bool:=bool_decide(f=strlit "child_message").
Definition YdLw:list funname:=map strlit["op_dispatch"; "run_frames"; "process_message"; "process_create_message"; "child_message"; "generic_create";
"op_create"; "op_create2"; "generic_call"; "op_call"; "op_callcode"; "op_delegatecall"; "op_staticcall";
"process_message_call"; "process_unchecked_system_transaction"; "process_checked_system_transaction";
"process_transaction"; "process_general_purpose_requests"; "execute_block"; "run_attempt"; "attempt_l1";
"attempt_l2"; "attempt_l3"; "attempt_l4"; "attempt_l5"; "attempt_l6"; "attempt_l7";
"verify_stateless_new_payload"; "main"].
Definition YdLx(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))YdLw).
Example cm_table:forallb(YaG(w_call cm_w)YdLx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Callee.
Context {F:Type}.
 
End Callee.
Ltac cmstep:=let g:=fresh in let a:=fresh in let H:=fresh in let E:=fresh in intros g a H;cbn[YN]in H;first[(destruct H as[E _];subst;vm_compute;reflexivity)|destruct H].
End QH3.
Module QaeO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH QyC Qaa Qbt Qap Qut QlP Qdu QoZ QoI QqR QyG QEa Qmz Qc7 Qno QbD Qkp Qsc Qco Qss QkV Qax QAY QEV QEb QE8 Qgp QEm Qfb QIJ QIO QEW Qao.
Import Parameters.
Import alignment.
Import LowCells QbX Qacp QaCv.
Import list.
Import alist.
Import Qq3 QIV.
Open Scope N_scope.
 
Definition YdLy(f:funname):bool:=bool_decide(f=strlit "memzero").
Lemma YdLz:FLOOKUP Yh(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yi guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YdM0 {F}(s:state 64 F)(args:list(exp 64))(a:word 64):=forall d n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord n] ->w2n n+32<dimword 64/\w2n d+w2n n<=dimword 64/\(w2n a+8<=w2n d \/w2n d+w2n n<=w2n a).
Lemma YdM1 {F}(s:state 64 F)f args q ls rt a:code s=Yh ->YdLy f=true ->entry_call s f args q ls rt ->YdM0 s args a ->Ye0 q(set_locals ls(dec_clock s))a.
Proof.
intros C Wf(vs&A&L&_)Ok;unfold YdLy in Wf;apply bool_decide_spec in Wf;subst f.
unfold lookup_code in L;rewrite C,YdLz in L.
destruct(_&&_)%bool eqn:B in L;[|discriminate L];injection L as<- <- _.
apply Bool.andb_true_iff in B as(_&B);apply bool_decide_spec in B;cbn[List.map]in B.
destruct(YdLs _ _ _ _ B)as(y0&r0& -> &S0&B0);destruct(YdLs _ _ _ _ B0)as(y1&r1& -> &S1&B1);rewrite(YdLt _ _ B1)in A.
cbn[snd]in S0,S1;destruct(Yfh y0(eq_sym S0))as(d& ->);destruct(Yfh y1(eq_sym S1))as(n& ->).
destruct(Ok d n A)as(Fit&Room&Sep).
apply(YdBy _ d(w2n n)a);[| |exact Fit|exact Room|exact Sep];unfold Ya;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;[reflexivity|rewrite n2w_w2n;reflexivity].
Qed.
End QaeO.
Module QIP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH QyC Qaa Qbt Qap Qut QlP Qdu QoZ QoI QqR QyG QEa Qmz Qc7 Qno QbD Qkp Qsc Qco Qss QkV Qax QAY QEV QEb QE8 Qgp QEm Qfb QIJ QIO QEW Qao.
Import Parameters.
Import alignment.
Import LowCells QbX Qacp QaCv.
Import list.
Import alist.
Import Qq3 QIV QaeO Qax Qbj Qiy.
Open Scope N_scope.
 
Definition is_store(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>true|_=>false end.
Definition YdM2 f:=bool_decide(f=strlit "scratch_alloc")||bool_decide(f=strlit "trap_with").
Example alloc_no_stores:forallb(YaG is_store YdM2)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdM3:prog 64:=DecCall(strlit "m")One(strlit "scratch_alloc")[panLang.Const(n2w 176)]
(Seq(panLang.Call(Some(None,None))(strlit "memzero")[Var Local(strlit "m");panLang.Const(n2w 176)])(panLang.Return(Var Local(strlit "m")))).
Lemma YdM4:FLOOKUP Yh(strlit "msg_new_scratch")=Some([],(YdM3,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YdM5:FLOOKUP Yh(strlit "scratch_alloc")=Some([(strlit "n",One)],(Yi guestFn_scratch_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YdM6 {F}(e:state 64 F)fp sp a:code e=Yh ->FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->(w2n a+8<=w2n fp \/w2n sp<=w2n a) ->Ye0 YdM3 e a.
Proof.
intros C Sp Fp Ord Out.
assert(Gen:forall q u,reached YdM3 e q u ->is_store q=true ->Ye0 q u a ->True)by auto.
clear Gen.
assert(Main:forall q u,reached YdM3 e q u ->is_store q=true ->exists body en,reached body en q u/\Ye0 body en a).
{ intros q u R Sq.
destruct(Ya2 _ _ _ _ R)as[(<- & <-)|(q1&u1&E1&R1)];[discriminate Sq|].
unfold YdM3 in E1;inversion E1;subst.
-  
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>rename En into Ent end.
assert(Al:YdM2(strlit "scratch_alloc")=true)by(vm_compute;reflexivity).
pose proof(Yer is_store YdM2 alloc_no_stores _ _ _ _ _ _ C Ent Al)as X.
pose proof(YaU is_store YdM2 alloc_no_stores q1(set_locals ls(dec_clock e))q u C X R1)as Off.
rewrite Sq in Off;discriminate Off.
-  
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>rename En into Ent end.
match goal with Bv:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename Bv into Bv0 end.
pose proof Ent as(vs&A&L&_);cbn[extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite C,YdM5 in L.
destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- _.
assert(Cn:code(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "n",One)],[ValWord(n2w 176)]))(dec_clock e))=Yh)by exact C.
destruct(YyZ(n2w 176)_ _ _ Cn ltac:(unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Bv0)as(p&low&Pp&Lp&Lq&Room& -> &_&_).
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord p))in Pp;change(FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord low))in Lp.
rewrite Sp in Pp;injection Pp as<-;rewrite Fp in Lp;injection Lp as<-.
specialize(Room Ord).
destruct(Ya2 _ _ _ _ R1)as[(<- & <-)|(q2&u2&E2&R2)];[discriminate Sq|].
inversion E2;subst.
+destruct(Ya2 _ _ _ _ R2)as[(<- & <-)|(q3&u3&E3&R3)];[discriminate Sq|].
inversion E3;subst.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>rename En into Em end.
assert(Mw:YdLy(strlit "memzero")=true)by(vm_compute;reflexivity).
eexists _,_;split;[exact R3|refine(YdM1 _(strlit "memzero")_ _ _ _ a _ Mw Em _)].
*cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Bv0);exact C.
*intros d n Ae;cbn[extra.OPT_MMAP eval]in Ae;unfold set_var in Ae;cbn[set_locals locals]in Ae;rewrite FLOOKUP_UPDATE in Ae.
destruct(decide _)as[_|Ne];[|contradiction].
injection Ae as<- <-.
change(w2n(n2w 176:word 64))with 176 in*;pose proof(w2n_lt sp).
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|lia]].
+destruct(Ya2 _ _ _ _ R2)as[(<- & <-)|(q3&u3&E3&R3)];[discriminate Sq|inversion E3]. }
split.
- intros dst_e val_e u dst v R D V.
destruct(Main _ _ R eq_refl)as(body&en&R' &Ws);exact(proj1 Ws _ _ _ _ _ R' D V).
- intros dst_e val_e u dst R D.
destruct(Main _ _ R eq_refl)as(body&en&R' &Ws);exact(proj2 Ws _ _ _ _ R' D).
Qed.
Import Qau QAY QlP.
Import Parameters.
Definition YdM7(f:funname):bool:=bool_decide(f=strlit "msg_new_scratch").
Definition YdM8 {F}(s:state 64 F)(a:word 64):=exists fp sp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
w2n fp<=w2n sp/\(w2n a+8<=w2n fp \/w2n sp<=w2n a).
 
End QIP.
Module QJn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH QyC Qaa Qbt Qap Qut QlP Qdu QoZ QoI QqR QyG QEa Qmz Qc7 Qno QbD Qkp Qsc Qco Qss QkV Qax QAY QEV QEb QE8 Qgp QEm Qfb QIJ QIO QEW Qao.
Import Parameters.
Import alignment.
Import LowCells QbX Qacp QaCv.
Import list.
Import alist.
Import Qq3 QaeO QIP Qbj QoM QaO Qpx Qnr QkU QZ.
Open Scope N_scope.
 
Definition YdM9(sh:shape):bool:=match sh with One=>true|_=>false end.
Definition YdMA(sh:shape):option N:=match sh with One=>Some 1|Comb l=>if forallb YdM9 l then Some(N.of_nat(length l))else None|_=>None end.
Fixpoint tab_find(tab:list(varname*shape))(x:varname):option shape:=match tab with|[]=>None|(y,sh)::r=>if bool_decide(y=x)then Some sh else tab_find r x end.
Definition YdMB(tab:list(varname*shape))(N off:N)(v:exp 64):bool:=
(YdAk v&&(off+8<=?N)) ||match v with Var Local x=>match tab_find tab x with|Some sh=>match YdMA sh with Some n=>(off+8*n<=?N) &&(off+8<=?N)|None=>false end|None=>false end|_=>false end.
Fixpoint slot_only(key:varname)(tab:list(varname*shape))(N:N)(p:prog 64):bool:=match p with|panLang.Store a v=>match Yyo key a with Some off=>YdMB tab N off v|None=>false end|Seq a b|If _ a b=>slot_only key tab N a&&slot_only key tab N b|Dec k sh _ b=>negb(bool_decide(k=key)) &&match tab_find tab k with None=>true|Some sh'=>YdM9 sh' &&YdM9 sh end&&slot_only key tab N b|Assign Local k _=>negb(bool_decide(key=k))
|panLang.Skip|panLang.Return _|Raise _ _=>true|_=>false end.
Lemma YdMC key tab N p:slot_only key tab N p=true ->framed key p=true/\shape_checked p=true.
Proof.
induction p;cbn[slot_only framed shape_checked];intro H;try discriminate H;try(split;reflexivity).
- apply Bool.andb_true_iff in H as(_&B);exact(IHp B).
- destruct v;[|discriminate H];split;[exact H|reflexivity].
- apply Bool.andb_true_iff in H as(A&B);destruct(IHp1 A),(IHp2 B);rewrite H,H0,H1,H2;split;reflexivity.
- apply Bool.andb_true_iff in H as(A&B);destruct(IHp1 A),(IHp2 B);rewrite H,H0,H1,H2;split;reflexivity.
Qed.
Lemma one_val(v:panSem.v 64):shape_of v=One ->N.of_nat(length(flatten v))=1.
Proof. destruct v;cbn;intro H;try discriminate H;reflexivity. Qed.
Lemma YdMD(v:panSem.v 64)sh n:shape_of v=sh ->YdMA sh=Some n ->N.of_nat(length(flatten v))=n.
Proof.
intros<-;destruct v as[w|vs|nm fl];cbn[shape_of YdMA];intro H;[injection H as<-;reflexivity| |discriminate H].
destruct(forallb _ _)eqn:All;[injection H as<-|discriminate H].
rewrite map_length in*;clear -All;induction vs as[|x vs IH];[reflexivity|].
cbn[map forallb]in All;apply Bool.andb_true_iff in All as(X&R).
change(flatten(panSem.RStruct(x::vs)))with(flatten x++flatten(panSem.RStruct vs)).
rewrite app_length,Nat2N.inj_add,(one_val x)by(destruct(shape_of x);try discriminate X;reflexivity).
cbn[length];rewrite Nat2N.inj_succ,<-IH by exact R;lia.
Qed.
Lemma YdME(a dst:word 64)ws:w2n dst+8*N.of_nat(length ws)<=dimword 64 ->
(w2n a+8<=w2n dst \/w2n dst+8*N.of_nat(length ws)<=w2n a) ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Fit Out;[exact Logic.I|].
cbn[misses_words length]in*;rewrite Nat2N.inj_succ in Fit,Out;split.
- intro Eq;subst a;lia.
- destruct ws as[|w' ws'];[exact Logic.I|].
cbn[length]in Fit,Out,IH;rewrite Nat2N.inj_succ in Fit,Out.
assert(Step:w2n(dst+byte.bytes_in_word)%w=w2n dst+8).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);apply Yq;change(dimword 64)with 18446744073709551616 in*;lia. }
apply IH;cbn[length];rewrite ?Nat2N.inj_succ;rewrite Step;lia.
Qed.
Definition YdMF {F}(tab:list(varname*shape))(s:state 64 F):=forall x sh v,tab_find tab x=Some sh ->FLOOKUP(locals s)x=Some v ->shape_of v=sh.
Theorem YdMG {F} key tab N p:slot_only key tab N p=true ->forall(s:state 64 F)base a,Ya s key base ->YdMF tab s ->w2n base+N<=dimword 64 ->(w2n a+8<=w2n base \/w2n base+N<=w2n a) ->Ye0 p s a.
Proof.
intros Sl s base a K Ts Fit Out.
assert(Inv:forall q u,reached p s q u ->slot_only key tab N q=true/\Ya u key base/\YdMF tab u).
{ induction 1 as[|p' s' q u R IH Edge];[auto|].
destruct IH as(Sq&Ku&Tu);destruct Edge;cbn[slot_only]in Sq;try discriminate Sq.
- apply Bool.andb_true_iff in Sq as(Nk&Sb);apply Bool.andb_true_iff in Nk as(Nk&Tk);apply Bool.negb_true_iff in Nk.
split;[exact Sb|split].
+unfold Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[E|_];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Nk;discriminate Nk|exact Ku].
+intros y sh' v' Ty Fy;unfold set_var in Fy;cbn[set_locals locals]in Fy;rewrite FLOOKUP_UPDATE in Fy.
destruct(decide _)as[<-|_];[injection Fy as<-|exact(Tu y sh' v' Ty Fy)].
rewrite Ty in Tk;apply Bool.andb_true_iff in Tk as(A&B);destruct sh';try discriminate A;destruct sh;try discriminate B;congruence.
- apply Bool.andb_true_iff in Sq as(A&_);auto.
- apply Bool.andb_true_iff in Sq as(A&B);split;[exact B|].
destruct(YdMC _ _ _ _ A)as(Fk&Sc).
split;[unfold Ya;rewrite(Ybi key _ Fk _ _ None H Logic.I);exact Ku|].
intros y sh' v' Ty Fy.
pose proof(YbFR y _ Sc _ _ None H Logic.I)as Ss;unfold YI7 in Ss;rewrite Fy in Ss.
destruct(FLOOKUP(locals s0)y)as[v0|]eqn:F0;[|discriminate Ss];injection Ss as Ss;rewrite Ss;exact(Tu y sh' v0 Ty F0).
- apply Bool.andb_true_iff in Sq as(A&B);destruct(negb _);auto. }
split.
- intros e v u dst val R D V.
destruct(Inv _ _ R)as(Sq&Ku&Tu);cbn[slot_only]in Sq.
destruct(Yyo key e)as[off|]eqn:Fo;[|discriminate Sq].
rewrite(Yae5 key e off u base Fo Ku)in D;injection D as<-.
unfold YdMB in Sq;apply Bool.orb_true_iff in Sq as[S|S].
+apply Bool.andb_true_iff in S as(Sv&Le);apply N.leb_le in Le.
assert(Fo':w2n(base+n2w off)%w=w2n base+off)by(apply Yq;change(dimword 64)with 18446744073709551616 in*;lia).
destruct(YdAl u v val Sv V)as(w& ->);apply YdME;rewrite Fo';unfold ValWord;cbn[flatten length];change(N.of_nat 1)with 1;lia.
+destruct v;try discriminate S;destruct v;try discriminate S.
destruct(tab_find tab m)as[sh|]eqn:Tm;[|discriminate S].
destruct(YdMA sh)as[n|]eqn:Fw;[|discriminate S].
apply Bool.andb_true_iff in S as(L1&L2);apply N.leb_le in L1,L2.
assert(Fo':w2n(base+n2w off)%w=w2n base+off)by(apply Yq;change(dimword 64)with 18446744073709551616 in*;lia).
cbn[eval]in V;pose proof(YdMD val sh n(Tu m sh val Tm V)Fw)as Ln.
apply YdME;rewrite Fo',Ln;lia.
- intros e v u dst R D;destruct(Inv _ _ R)as(Sq&_);discriminate Sq.
Qed.
 
Lemma YdMH(ps:list(varname*shape))(vs:list(panSem.v 64))x v:LIST_REL(fun p a=>snd p=shape_of a)ps vs ->List.In(x,v)(ZIP(List.map fst ps,vs)) ->exists sh,List.In(x,sh)ps/\shape_of v=sh.
Proof.
induction 1 as[|p a ps vs Hp R IH];cbn[ZIP List.map List.In];[intros[]|].
intros[E|In];[injection E as<- <-;exists(snd p);destruct p;cbn in*;split;[left;reflexivity|congruence]|].
destruct(IH In)as(sh&I&S);exists sh;split;[right;exact I|exact S].
Qed.
Lemma YdMI {F}(s:state 64 F)f(vs:list(panSem.v 64))b(ls:fmap varname(panSem.v 64))rt ps b0 rt0:code s=Yh ->FLOOKUP Yh f=Some(ps,(b0,rt0)) ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->forall x(v:panSem.v 64),FLOOKUP ls x=Some v ->exists sh,List.In(x,sh)ps/\shape_of v=sh.
Proof.
intros C T L x v Fx;unfold lookup_code in L;rewrite C,T in L.
destruct(_&&_)%bool eqn:B in L;[|discriminate L];injection L as _<- _.
apply Bool.andb_true_iff in B as(_&B);apply bool_decide_spec in B.
rewrite FLOOKUP_FUPDATE_LIST in Fx;destruct(ALOOKUP _ x)as[w|]eqn:Al in Fx;[injection Fx as<-|discriminate Fx].
apply ALOOKUP_In in Al;apply in_rev in Al;exact(YdMH _ _ _ _ B Al).
Qed.
 
Definition YdMJ:=match FLOOKUP Yh(strlit "child_message")with Some e=>e|None=>([],(panLang.Skip,One))end.
Definition YdMK:=Eval vm_compute in fst YdMJ.
Definition cm_tab:=YdMK++[(strlit "stat",One)].
Definition cm_pm:exp 64:=match Yi guestFn_child_message with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition YdML:prog 64:=match Yi guestFn_child_message with Dec _ _ _(DecCall _ _ _ _ r)=>r|_=>panLang.Skip end.
Example cm_shape:FLOOKUP Yh(strlit "child_message")=Some(YdMK,(Yi guestFn_child_message,One)) /\
Yi guestFn_child_message=Dec(strlit "pm")One cm_pm(DecCall(strlit "m")One(strlit "msg_new_scratch")[]YdML) /\
slot_only(strlit "m")cm_tab 176 YdML=true/\tab_find cm_tab(strlit "m")=None/\tab_find cm_tab(strlit "pm")=None.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdMM x sh sh':tab_find cm_tab x=Some sh ->List.In(x,sh')YdMK ->sh'=sh.
Proof.
intros T I;unfold YdMK in I;cbn[List.In]in I.
repeat(destruct I as[E|I];[injection E as<- <-;vm_compute in T;injection T as<-;reflexivity|]);destruct I.
Qed.
Theorem YdMN {F}(s:state 64 F)args q ls rt a:code s=Yh ->entry_call s(strlit "child_message")args q ls rt ->YdM8 s a ->Ye0 q(set_locals ls(dec_clock s))a.
Proof.
intros C Entry(fp&sp&Fp&Sp&Ord&Out).
destruct cm_shape as(T&Sh&Sl&Nm&Np).
pose proof Entry as(vs&_&L&_).
pose proof(YdMI s _ vs q ls rt _ _ _ C T L)as Shp.
unfold lookup_code in L;rewrite C,T in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as Hq _ _;subst q.
set(e:=set_locals ls(dec_clock s)).
assert(Ce:code e=Yh)by exact C.
change(Ye0(Dec(strlit "pm")One cm_pm(DecCall(strlit "m")One(strlit "msg_new_scratch")[]YdML))e a).
assert(Main:forall q u,reached(Dec(strlit "pm")One cm_pm(DecCall(strlit "m")One(strlit "msg_new_scratch")[]YdML))e q u ->is_store q=true ->exists body en,reached body en q u/\Ye0 body en a).
{ intros q u R Sq.
destruct(Ya2 _ _ _ _ R)as[(<- & <-)|(q1&u1&E1&R1)];[discriminate Sq|].
inversion E1;subst.
destruct(Ya2 _ _ _ _ R1)as[(<- & <-)|(q2&u2&E2&R2)];[discriminate Sq|].
inversion E2;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>rename En into Ent end.
pose proof Ent as(vs' &_&L' &_);unfold lookup_code in L';rewrite(C:code(set_var(strlit "pm")val e)=Yh),YdM4 in L'.
destruct(_&&_)%bool in L';[|discriminate L'];injection L' as<- _ _.
eexists _,_;split;[exact R2|].
apply(YdM6 _ fp sp a);[exact C|exact Sp|exact Fp|exact Ord|exact Out].
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>rename En into Ent end.
match goal with Bv:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename Bv into Bv0 end.
pose proof Ent as(vs' &_&L' &_);unfold lookup_code in L';rewrite(C:code(set_var(strlit "pm")val e)=Yh),YdM4 in L'.
destruct(_&&_)%bool in L';[|discriminate L'];injection L' as<- <- _.
match type of Bv0 with evaluate(_,?st)=_=>destruct(Yd56 st _ fp sp _ C Sp Fp Ord Bv0)as(m& -> &Lm&Hm&_)end.
eexists _,_;split;[exact R2|].
apply(YdMG(strlit "m")cm_tab 176 YdML Sl _ m a).
+unfold Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction].
+intros x sh v Tx Fx;unfold set_var in Fx;cbn[set_locals locals]in Fx;rewrite !FLOOKUP_UPDATE in Fx.
destruct(decide _)as[<-|_];[rewrite Nm in Tx;discriminate Tx|].
destruct(decide _)as[<-|_];[rewrite Np in Tx;discriminate Tx|].
destruct(Shp x v Fx)as(sh' &I&S);rewrite S;exact(YdMM x sh sh' Tx I).
+pose proof(w2n_lt sp);change(dimword 64)with 18446744073709551616 in*;lia.
+lia. }
split.
- intros dst_e val_e u dst v R D V.
destruct(Main _ _ R eq_refl)as(body&en&R' &Ws);exact(proj1 Ws _ _ _ _ _ R' D V).
- intros dst_e val_e u dst R D.
destruct(Main _ _ R eq_refl)as(body&en&R' &Ws);exact(proj2 Ws _ _ _ _ R' D).
Qed.
End QJn.
Module Qkw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH QyC Qaa Qbt Qap Qut QlP Qdu QoZ QoI QqR QyG QEa Qmz Qc7 Qno QbD Qkp Qsc Qco Qss QkV Qax QAY QEV QEb QE8 Qgp QEm Qfb QIJ QIO QEW Qao.
Import Parameters.
Import alignment.
Import list.
Import alist.
Import Qx5 QIV QcA QkU Qq3 QH3 QIP QJn QsF Qmv QEb Qix.
 
Lemma YdMO {F} W(r0:prog 64)(s0:state 64 F)root start ok:(forall f,ok f=true ->W f=false) ->YdBc(fun p w=>reached r0 s0 p w/\reached_av W root start p w)ok.
Proof.
intros Ok p s q u(R&A)E Dc Cc;split;[exact(reached_child _ _ _ _ _ _ R E)|].
destruct p;try(apply(YdC2 W root start _ _ _ _ A E);intros f a H;cbn[YN]in H;destruct H;fail).
- eapply(YdC3 W);[exact A|exact E|split;reflexivity|apply Ok;eapply Cc;reflexivity].
- destruct(Dc _ _ _ _ _ eq_refl)as[->|Okf];[exact(YdC4 W root start _ _ _ _ _ _ _ A E)|].
eapply(YdC3 W);[exact A|exact E|split;reflexivity|exact(Ok _ Okf)].
Qed.
 
Theorem YdMP {F} W root(start:state 64 F)p tr st f args pc ls rt rec:code start=Yh ->
(forall g,W g=true ->neutral g=true) ->forallb(YaG(w_call W)Yl4)(functions guestAst)=true ->YdC8 W root start ->YdJy W root start ->reached_av W root start p st ->W f=false ->neutral f=true ->YN p f args ->YN tr f args ->entry_call st f args pc ls rt ->excludes_site YDc neutral tr=true ->check_live false tr=true ->Yqq tr ->FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->Yd8(w2n rec)(globals st) ->Y6l pc(set_locals ls(dec_clock st)).
Proof.
intros C0 Wn Tab ResA Sum Ap Wf N Here Htr Entry Xs Lv Sf Cc O.
pose proof(YP _ _ C0 _ _(Y4V _ _ _ _ _ Ap))as Cs.
assert(Edge:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
pose proof(YdC3 W root start _ _ _ _ _ _ Ap Edge Here Wf)as Ae.
apply(YdJx W tr st f args pc ls rt rec Cs Wn Tab N Htr Entry Xs Lv Sf Cc O(YdCB W root start _ _ ResA Ae)).
intros p' s' g args' q ls' rt' Ap' Wg Here' Entry' ev c Ev Cc' Fr B O' Mc.
exact(Sum p' s' g args' q ls' rt'(YdCA W root start _ _ p' s' Ae Ap')Wg Here' Entry' rec ev c Ev Cc' Fr B O' Mc).
Qed.
 
Definition YdMQ:list funname:=List.map strlit["child_message";"memzero";"msg_new_scratch";"memcpy";"htab_new";"node_new_hashed";
"node_new_leaf";"node_new_ext";"mpt_new";"acct_new";"lst_new";"node_new_branch";"msg_new";"acct_copy";"htab_new_scratch";"lst_new_scratch"].
Definition in_wn(g:funname):bool:=existsb(fun h=>bool_decide(h=g))YdMQ.
Ltac wstep Wl:=let g:=fresh "g" in let a:=fresh "a" in let Wg:=fresh "Wg" in let H:=fresh "H" in let Ne:=fresh "Ne" in
intros(g&a& ? & ? &Wg&H&_&_&Ne);cbn[YN]in H;first[contradiction|exact(Ne eq_refl)|(destruct H as[?E _];subst;let Hl:=fresh in pose proof(Wl _ Wg)as Hl;vm_compute in Hl;discriminate Hl)].
 
Definition YdMR:list funname:=map strlit["op_dispatch";"op_call";"op_callcode";"op_delegatecall";"op_staticcall";
"op_create";"op_create2";"generic_call";"generic_create"].
Definition Y7k(f:funname):bool:=existsb(fun g=>bool_decide(g=f))YdMR.
Definition plain_call f args:prog 64:=panLang.Call(Some(None,None))f args.
Definition YRb f args:bool:=excludes_site YDc neutral(plain_call f args) &&check_live false(plain_call f args).
Definition YdMS(d:option(varkind*varname)):bool:=match d with None=>true|Some(Local,_)=>true|_=>false end.
 
Inductive phase:=Off|P1|P2|P3.
Definition cmk:=strlit "child_mark".
Definition cmmk:=strlit "child_mem_mark".
Definition cmv:=strlit "cm".
Definition YdMT(args:list(exp 64)):bool:=match args with[]=>true|_=>false end.
Definition launch_args(args:list(exp 64)):bool:=match args with|[Var Local a;panLang.Const k;Var Local x;Var Local y;_;_;_;_]=>bool_decide(a=cmv) &&negb(bool_decide(k=n2w 0)) &&bool_decide(x=cmk) &&bool_decide(y=cmmk)|_=>false end.
Fixpoint disp_ok(ph:phase)(p:prog 64):bool:=match ph with|P1=>match p with DecCall k One f args q=>bool_decide(k=cmmk) &&bool_decide(f=strlit "frame_mem_mark") &&YdMT args&&YRb f args&&disp_ok P2 q|_=>false end|P2=>match p with DecCall k One f args q=>bool_decide(k=cmv) &&bool_decide(f=strlit "child_message") &&YRb f args&&disp_ok P3 q|_=>false end|P3=>match p with Seq(panLang.Call(Some(None,None))f args)(panLang.Return _)=>bool_decide(f=strlit "start_child") &&launch_args args|_=>false end|Off=>match p with|panLang.Skip|Assign Local _ _|Raise _ _|panLang.Return _=>true|panLang.Store _ _=>negb(mark_store p)
|Dec _ _ _ b=>disp_ok Off b|Seq a b|If _ a b=>disp_ok Off a&&disp_ok Off b|panLang.Call(Some(d,h))f args=>YdMS d&&negb(bool_decide(f=strlit "start_child")) &&negb(cm_w f) &&(Y7k f||YRb f args) &&match h with None=>true|Some(tag,(_,hb))=>bool_decide(tag=evm_tag) &&disp_ok Off hb end|DecCall k sh f args b=>if bool_decide(k=cmk)then(match sh with One=>true|_=>false end) &&bool_decide(f=strlit "scratch_mark") &&YdMT args&&YRb f args&&disp_ok P1 b
else(Y7k f||YRb f args) &&negb(cm_w f) &&disp_ok Off b|_=>false end end.
Example disp_table:forallb(fun d=>negb(Y7k(fst d)) ||disp_ok Off(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example launch_keys:cmmk<>cmk/\cmv<>cmk/\cmv<>cmmk.
Proof. repeat split;intro H;inversion H. Qed.
Lemma YdMU {F}(s:state 64 F)args b ls rt:code s=Yh ->entry_call s(strlit "child_message")args b ls rt ->b=Yi guestFn_child_message.
Proof.
intros C(vs&_&L&_);unfold lookup_code in L;rewrite C in L.
assert(T:exists ps,FLOOKUP Yh(strlit "child_message")=Some(ps,(Yi guestFn_child_message,One)))by(eexists;vm_compute;reflexivity).
destruct T as(ps&T);rewrite T in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L].
Qed.
Lemma YdMV {F}(s:state 64 F)f args b ls rt:code s=Yh ->entry_call s f args b ls rt ->Y7k f=true ->disp_ok Off b=true.
Proof.
intros C(vs&_&L&_)A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yh f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
pose proof disp_table as All;rewrite forallb_forall in All.
pose proof(All _(QoZ.guest_table_in f _ T))as Ok;cbn[fst snd]in Ok;rewrite A in Ok;exact Ok.
Qed.
Lemma YdMW f args:Yqq(plain_call f args).
Proof. intros k In;reflexivity. Qed.
Section Disp.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=Yh.
Hypothesis Qr:Ypt root=true.
Hypothesis Dr:decls_good Yn4 root=true.
Hypothesis Gs:Ysd Yn4 start.
Hypothesis Es:YKN start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y7k g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Tab:forallb(YaG(w_call W)Yl4)(functions guestAst)=true.
Hypothesis ResA:YdC8 W root start.
Hypothesis MSum:YdJy W root start.
Definition YHx(s:state 64 F):=exists rec ev,Ywi s base oev ocont rec ev/\Yd8(w2n rec)(globals s).
 
Definition YdMX(s:state 64 F)(rec c v m:word 64):=Ya s cmk c/\Ya s cmmk v/\Ya s cmv m/\
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord v) /\w2n v<=w2n m/\w2n m+176<=w2n c/\w2n c<=w2n rec.
Definition YdMY(e:state 64 F)(m v:word 64):=mapped e/\Ybh e/\scratchStart<=w2n v.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc ls sh ->Ywi s base oev ocont rec ev ->Yd8(w2n rec)(globals s) ->forall c v m,YdMX s rec c v m ->YdMY(set_locals ls(dec_clock s))m v.
Lemma Y7w(s t:state 64 F):memory t=memory s ->globals t=globals s ->YHx s ->YHx t.
Proof.
intros M G(rec&ev&P&O);exists rec,ev;split;[exact(YJK s t _ _ _ _ _ M G P)|unfold Yd8 in*;rewrite G;exact O].
Qed.
Lemma GlR p w:reached root start p w ->Ysd Yn4 w.
Proof. intros P;exact(proj1(YcM6 Yn4 guest_sizes_good root start p w C0 Dr Gs P)). Qed.
Lemma EsR p w:reached root start p w ->YKN w.
Proof. intros P;destruct Es as(y&Gy&Sy);destruct(YdB9 root start p w _ _ P Gy)as(z&Gz&Sz);exists z;split;[exact Gz|congruence]. Qed.
Lemma YdMZ p(s:state 64 F)f args pc ls rt o u:reached root start p s ->YN p f args ->YRb f args=true ->entry_call s f args pc ls rt ->YHx s ->Y6l pc(set_locals ls(dec_clock s)) ->evaluate(pc,set_locals ls(dec_clock s))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->YHx u.
Proof.
intros At Here Ok Entry(rec&ev&P&O)ResC Run Out.
pose proof(YP _ _ C0 _ _ At)as Cs.
unfold YRb in Ok;apply Bool.andb_true_iff in Ok as(Xc&Lc).
assert(N:neutral f=true)by(cbn[excludes_site plain_call]in Xc;apply Bool.andb_true_iff in Xc as(_&Xc);exact Xc).
destruct neutral_frame_globals as(Gev&Gcc).
pose proof(YRW root start s p f args pc ls rt At Here Entry)as Lift.
assert(Rb:reached root start pc(set_locals ls(dec_clock s)))by exact(Lift _ _(reached_root _ _)).
assert(Fn:YXQ pc=true).
{ unfold YXQ;rewrite(YAn(strlit "ev")neutral Gev s f args pc ls rt Cs Entry N);exact(YAn(strlit "cur_cont")neutral Gcc s f args pc ls rt Cs Entry N). }
pose proof Entry as(vs&_&L&_).
pose proof(proj2(YcM3 Yn4 guest_sizes_good s f vs pc ls rt Cs L))as Dg.
pose proof(Yer mark_store neutral neutral_no_mark_store s f args pc ls rt Cs Entry N)as Xm.
destruct(YdBZ pc(set_locals ls(dec_clock s))_ u pc o base oev ocont rec ev Cs(checked_callee _ _ _ _ _ _ Cs Entry)(reached_root _ _)Fn Dg Xm(GlR _ _ Rb)(EsR _ _ Rb)
(YJK s(set_locals ls(dec_clock s))_ _ _ _ _ eq_refl eq_refl P)ResC Run)as(Pu&_).
exists rec,ev;split;[exact Pu|].
assert(Synth:exists r' u',evaluate(plain_call f args,s)=(r',u') /\Y7z r' /\globals u'=globals u).
{ destruct Entry as(vs' &A&L' &T);unfold plain_call;rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L'.
apply N.eqb_neq in T;rewrite T,fix_clock_evaluate,Run.
destruct Out as[(v& -> &Sh)|(v& ->)].
- rewrite Sh,(proj2(bool_decide_spec(rt=rt))eq_refl);cbn;eexists _,_;split;[reflexivity|split;[exact I|reflexivity]].
- cbn;eexists _,_;split;[reflexivity|split;[exact I|reflexivity]]. }
destruct Synth as(r' &u' &Run' &Hr&Gu).
pose proof(YY7(plain_call f args)s u'(w2n rec)r' Cs Xc Lc(YdMW f args)O Run' Hr)as Ou.
unfold Yd8 in*;rewrite<-Gu;exact Ou.
Qed.
Example neutral_cm:forallb(fun g=>cm_w g||YdLx g)YcLu=true/\YdLx(strlit "start_child")=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YdMa f:neutral f=true ->cm_w f=false ->YdLx f=true.
Proof.
intros N Wc;unfold neutral in N;apply existsb_exists in N as(g&In&E);apply bool_decide_spec in E;subst g.
pose proof(proj1 neutral_cm)as T;rewrite forallb_forall in T;pose proof(T f In)as H;rewrite Wc in H;exact H.
Qed.
 
Lemma YdMb(st:state 64 F)args q ls rt c fv rec:code st=Yh ->entry_call st(strlit "child_message")args q ls rt ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord c) ->FLOOKUP(globals st)(strlit "frame_mem_ptr")=Some(ValWord fv) ->w2n fv<=w2n c ->FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->w2n c<=w2n rec ->Y6l q(set_locals ls(dec_clock st)).
Proof.
intros C Entry Sp Fp Ord Cc Le.
assert(N:neutral(strlit "child_message")=true)by(vm_compute;reflexivity).
assert(Sum:forall a rec' ev',FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec') ->w2n rec'+104<=w2n ev' ->YKl rec' ev' a ->Ye0 q(set_locals ls(dec_clock st))a).
{ intros a rec' ev' Cc' B Ma;rewrite Cc in Cc';injection Cc' as<-.
apply(YdMN st args q ls rt a C Entry);exists fv,c;split;[exact Fp|split;[exact Sp|split;[exact Ord|right]]].
unfold YKl,YcLg in Ma;lia. }
split.
- intros dst_e val_e u dst v rec' ev' R _ _ Ev Cc' Fr B D V a Ma.
destruct(YcLv st _ args q ls rt _ u C N Entry R)as(_&Gc);rewrite Gc in Cc'.
exact(proj1(Sum a rec' ev' Cc' B Ma)_ _ _ _ _ R D V).
- intros dst_e val_e u dst rec' ev' R Ev Cc' Fr B D a Ma.
destruct(YcLv st _ args q ls rt _ u C N Entry R)as(_&Gc);rewrite Gc in Cc'.
exact(proj2(Sum a rec' ev' Cc' B Ma)_ _ _ _ R D).
Qed.
Definition continues {a}(r:option(result a)):=r=None \/(exists v,r=Some(panSem.Return v)) \/(exists v,r=Some(Exception evm_tag v)).
Ltac fis H:=refine(Y7w _ _ _ _ H);reflexivity.
Ltac noc Cn:=let D:=fresh in let v:=fresh in destruct Cn as[D|[(v&D)|(v&D)]];discriminate D.
Ltac noc2 Out:=let D:=fresh in destruct Out as[D|D];[discriminate D|noc D].
Definition phase_ok(ph:phase)(s:state 64 F):Prop:=match ph with|Off=>True|P1=>exists rec c,Ya s cmk c/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord c) /\w2n c<=w2n rec|P2=>exists rec c v,Ya s cmk c/\Ya s cmmk v/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord c) /\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord v) /\w2n c<=w2n rec|P3=>exists rec c v m,YdMX s rec c v m end.
Lemma upd_ne(l:fmap varname(v 64))x y val:x<>y ->FLOOKUP(l|+ (x,val))y=FLOOKUP l y.
Proof. intro N;rewrite FLOOKUP_UPDATE;destruct(decide _);[contradiction|reflexivity]. Qed.
Lemma upd_eq(l:fmap varname(v 64))x val:FLOOKUP(l|+ (x,val))x=Some val.
Proof. rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. Qed.
Lemma YdMc args:launch_args args=true ->exists k a4 a5 a6 a7,k<>n2w 0/\
args=[Var Local cmv;panLang.Const k;Var Local cmk;Var Local cmmk;a4;a5;a6;a7].
Proof.
intro T;destruct args as[|a0[|a1[|a2[|a3[|a4[|a5[|a6[|a7[|a8 r]]]]]]]]];repeat(cbn[launch_args]in T;match type of T with context[match ?x with _=>_ end]=>is_var x;destruct x end);try discriminate T.
apply Bool.andb_true_iff in T as(T&Y);apply Bool.andb_true_iff in T as(T&X);apply Bool.andb_true_iff in T as(A&K).
apply bool_decide_spec in A,X,Y;apply Bool.negb_true_iff in K.
subst;exists w,a4,a5,a6,a7;split;[intro E;subst;rewrite(proj2(bool_decide_spec _)eq_refl)in K;discriminate K|reflexivity].
Qed.
Lemma YdMd {A B}(f:A->option B)x0 x1 x2 x3 xs y0 y1 y2 y3 ys:extra.OPT_MMAP f(x0::x1::x2::x3::xs)=Some(y0::y1::y2::y3::ys) ->f x0=Some y0/\f x1=Some y1/\f x2=Some y2/\f x3=Some y3.
Proof. cbn[extra.OPT_MMAP];destruct(f x0),(f x1),(f x2),(f x3),(extra.OPT_MMAP f xs);intro H;try discriminate H;injection H as -> -> -> -> ->;auto. Qed.
 
Lemma YdMe(st:state 64 F)args o u:reached root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->reached_av W root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->launch_args args=true ->YHx st ->phase_ok P3 st ->evaluate(panLang.Call(Some(None,None))(strlit "start_child")args,st)=(o,u) ->
(o=None \/continues o) ->YHx u.
Proof.
intros At Aa La I(rec0&c&v&m&Lf)E Out.
pose proof(YP _ _ C0 _ _ At)as Cs.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;noc2 Out].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as<- _;noc2 Out].
destruct(clock st=?0)eqn:Ck;[injection E as<- _;noc2 Out|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st(strlit "start_child")args b ls rt)by(exists vs;auto).
destruct(YdLv st args b ls rt Cs Entry)as(-> &a&k' &c' &d&x&f&g&h&A' &Cm&Kd&M48&M56&Sc).
destruct(YdMc args La)as(k&a4&a5&a6&a7&Nz& ->).
destruct(YdMd _ _ _ _ _ _ _ _ _ _ _ A')as(E0&E1&E2&E3);cbn[eval]in E0,E1,E2,E3.
destruct Lf as(Hc&Hv&Hm&Cc0&Sp&Fp&L1&L1' &L2).
unfold Ya in Hc,Hv,Hm;rewrite Hm in E0;rewrite Hc in E2;rewrite Hv in E3;injection E0 as<-;injection E1 as<-;injection E2 as<-;injection E3 as<-.
destruct I as(rec&ev&P&O);pose proof P as(Ev&Cc&_);rewrite Cc0 in Cc;injection Cc as<-.
destruct(Sites _ st _ _ ls rt rec0 ev At(conj eq_refl eq_refl)Entry P O c v m(conj Hc(conj Hv(conj Hm(conj Cc0(conj Sp(conj Fp(conj L1(conj L1' L2)))))))))as(Me&Ew&L3).
assert(L4:w2n v<=w2n c)by lia.
pose proof(YRW root start st _ _ _ _ ls rt At(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
destruct(YcM3 Yn4 guest_sizes_good st _ vs _ ls rt Cs L)as(Gse&Ds).
pose proof(checked_callee _ _ _ _ _ _ Cs Entry)as Qs.
pose proof(EsR _ _ Rb)as Ese.
pose(RrS:=fun q w=>reached(Yi guestFn_start_child)(set_locals ls(dec_clock st))q w/\reached_av W root start q w).
assert(ClS:YdBc RrS fs_ok)by(apply YdMO;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0S:RrS(Yi guestFn_start_child)(set_locals ls(dec_clock st))).
{ split;[apply reached_root|eapply(YdC3 W);[exact Aa|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wsc]]. }
assert(SubS:forall q w,RrS q w ->reached(Yi guestFn_start_child)(set_locals ls(dec_clock st))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFS:forall q w rc,RrS q w ->YXQ q=true ->excludes_site YDc neutral q=true ->check_live false q=true ->Yqq q ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->Yd8(w2n rc)(globals w) ->Y6l q w)by(intros zq zw zr ZH;exact(YdJz W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
destruct(evaluate(Yi guestFn_start_child,_))as[o1 v1]eqn:Run.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc2 Out).
- destruct(negb _)eqn:Sh in E;[injection E as<- _;noc2 Out|];injection E as<- <-.
destruct(marked_start_child_R RrS ClS(Yi guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 m k val base oev ocont rec0 ev c v Cs Qs Ds Gse Ese SubS R0S Me Cm Kd Nz Ew Sc M48 M56 L4 L2 L3(YJK st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Fp Sp L1 L1' Run)as(child&recn&_&Pn&On).
fis(ex_intro(fun r=>exists e,Ywi v1 base oev ocont r e/\Yd8(w2n r)(globals v1))recn(ex_intro _ child(conj Pn On))).
- injection E as<- <-;destruct Out as[D|[D|[(w&D)|(w&D)]]];try discriminate D.
injection D as -> ->.
destruct(marked_start_child_evm_R RrS ClS(Yi guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 w base oev ocont rec0 ev Cs Qs Ds Gse Ese SubS R0S Me(YJK st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Run)as(Pn&On).
fis(ex_intro(fun r=>exists e,Ywi v1 base oev ocont r e/\Yd8(w2n r)(globals v1))rec0(ex_intro _ ev(conj Pn On))).
Qed.
Lemma YdMf p(s:state 64 F)q u:(forall g a,~YN p g a) ->~YdC0 W p s q u.
Proof. intros N(g&a&ls&rt&_&H&_);exact(N g a H). Qed.
Lemma YdMg p(s:state 64 F)q u f l:YN p f l ->W f=false ->~YdC0 W p s q u.
Proof.
intros Here Ncm(g&a&ls&rt&Wg&H&_);destruct p;cbn[YN]in Here,H;try contradiction;destruct Here as[->_];destruct H as[<- _];rewrite Ncm in Wg;discriminate Wg.
Qed.
Lemma YdMh k sh f a tl(s:state 64 F)u:~YdC0 W(DecCall k sh f a tl)s tl u.
Proof. intros(g&b&ls&rt&_&_&_&_&Ne);exact(Ne eq_refl). Qed.
Lemma YdMi d tag key h f a(s:state 64 F)u:~YdC0 W(panLang.Call(Some(d,Some(tag,(key,h))))f a)s h u.
Proof. intros(g&b&ls&rt&_&_&_&_&Ne);exact(Ne eq_refl). Qed.
Ltac dcall_pre E Cn A L Ck Entry:=rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[?vs|]eqn:A;[|injection E as<- _;noc Cn];destruct(lookup_code _ _ _)as[[?b[?ls ?rt]]|]eqn:L;[|injection E as<- _;noc Cn];destruct(clock _=?0)eqn:Ck;[injection E as<- _;noc Cn|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
Theorem YdMj(x:prog 64*state 64 F):forall ph,reached root start(fst x)(snd x) ->reached_av W root start(fst x)(snd x) ->disp_ok ph(fst x)=true ->YHx(snd x) ->phase_ok ph(snd x) ->forall r t,evaluate x=(r,t) ->continues r ->YHx t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros ph At Aa K I Ph r t E Cn.
pose proof(YP _ _ C0 _ _ At)as Cs.
assert(Desc:forall ph' q u,child_run p st q u ->~YdC0 W p st q u ->disp_ok ph' q=true ->YHx u ->phase_ok ph' u ->forall rr v,evaluate(q,u)=(rr,v) ->continues rr ->YHx v).
{ intros ph' q u Step NE Kq Iu Pu rr v Ev Cv;exact(IH(q,u)(YMs _ _ _ _ Step)ph'(reached_child _ _ _ _ _ _ At Step)(av_child _ _ _ _ _ _ _ Aa Step NE)Kq Iu Pu rr v Ev Cv). }
 
assert(Callee:forall f l pc ls rt o u,YN p f l ->entry_call st f l pc ls rt ->
(Y7k f=true \/YRb f l=true) ->cm_w f=false ->evaluate(pc,set_locals ls(dec_clock st))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->YHx u).
{ intros f l pc ls rt o u Here Entry Which Ncm Run Out.
assert(Ie:YHx(set_locals ls(dec_clock st)))by fis I.
destruct Which as[Dp|Nc].
- pose proof(YdMV st f l pc ls rt Cs Entry Dp)as Kb.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
apply(Desc Off _ _ Step(YdMg _ _ _ _ _ _ Here(Wd f Dp))Kb Ie Logic.I o u Run);destruct Out as[(v& -> &_)|(v& ->)];[right;left;exists v;reflexivity|right;right;exists v;reflexivity].
- assert(N:neutral f=true)by(unfold YRb in Nc;apply Bool.andb_true_iff in Nc as(Xc&_);cbn[excludes_site plain_call]in Xc;apply Bool.andb_true_iff in Xc as(_&Xc);exact Xc).
assert(ResC:Y6l pc(set_locals ls(dec_clock st))).
{ destruct I as(rec&ev&P&O);pose proof P as(_&Cc&_).
destruct(W f)eqn:Wf.
- exact(YdK0 W root start C0 Wn MSum p st f l pc ls rt rec Aa Wf Here Entry Cc O).
- unfold YRb in Nc;apply Bool.andb_true_iff in Nc as(Xc&Lc).
exact(YdMP W root start p(plain_call f l)st f l pc ls rt rec C0 Wn Tab ResA MSum Aa Wf N Here(conj eq_refl eq_refl)Entry Xc Lc(YdMW f l)Cc O). }
exact(YdMZ p st f l pc ls rt o u At Here Nc Entry I ResC Run Out). }
destruct ph.
-  
destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];cbn[disp_ok]in K;try discriminate K.
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as _<-;exact I.
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[val|]eqn:V;[|injection E as<- _;noc Cn].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- _;noc Cn].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
pose proof(Desc Off _ _(dec_run _ _ _ _ _ _ V S)ltac:(apply YdMf;intros ? ? H;exact H)K ltac:(fis I)Logic.I _ _ B Cn)as Iu.
fis Iu.
+destruct vk;[|discriminate K].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e);[|injection E as<- _;noc Cn];destruct(is_valid_value _ _ _ _);injection E as<- <-;[|noc Cn].
fis I.
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st ea)as[[[dst]| |]|]eqn:D;try(injection E as<- _;noc Cn);destruct(eval st eb)as[val|]eqn:Vv;try(injection E as<- _;noc Cn).
destruct(mem_stores _ _ _ _)as[m|]eqn:Sm;[injection E as _<-|injection E as<- _;noc Cn].
destruct I as(rec&ev&P&O);pose proof P as(Ev&Cc&Chain&_).
destruct(YcLh st base rec ev(YdBT st base rec ev Chain))as(B&R).
exists rec,ev;split;[|exact O].
apply(YdBW st _ base oev ocont rec ev P);[|reflexivity|reflexivity].
intros a Cell;cbn[memory set_memory];refine(YCn a _ _ _ _ _ _ Sm).
destruct(YdBD ea eb)eqn:G.
*exact(YdBY st ea eb rec ev dst val a(GlR _ _ At)(EsR _ _ At)G Ev R B D Vv(YdBX rec ev a B Cell)).
*apply Bool.negb_true_iff in K.
exact(proj1 ResA ea eb st dst val rec ev Aa G K Ev Cc R B D Vv a Cell).
+apply Bool.andb_true_iff in K as(K1&K2).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
*injection E as<- <-;exact(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply YdMf;intros ? ? H;exact H)K1 I Logic.I _ _ L Cn).
*exact(Desc Off _ _(seq_right_run _ _ _ _ L)ltac:(apply YdMf;intros ? ? H;exact H)K2(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply YdMf;intros ? ? H;exact H)K1 I Logic.I _ _ L(or_introl eq_refl))Logic.I _ _ E Cn).
+apply Bool.andb_true_iff in K as(K1&K2).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try(injection E as<- _;noc Cn).
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc Off _ _ Step ltac:(apply YdMf;intros ? ? H;exact H)K1 I Logic.I _ _ E Cn)|exact(Desc Off _ _ Step ltac:(apply YdMf;intros ? ? H;exact H)K2 I Logic.I _ _ E Cn)].
+destruct o as[[d h]|];try discriminate K.
apply Bool.andb_true_iff in K as(K&Kh);apply Bool.andb_true_iff in K as(K&Which);apply Bool.andb_true_iff in K as(K&Ncm);apply Bool.andb_true_iff in K as(Dl&_);apply Bool.negb_true_iff in Ncm.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
assert(Wh:Y7k f=true \/YRb f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o1 u]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc Cn).
*destruct(negb _)eqn:Sh in E;[injection E as<- _;noc Cn|].
apply Bool.negb_false_iff in Sh;apply bool_decide_spec in Sh.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl Sh))))as Iu.
destruct d as[[[]xx]|];cbn[YdMS]in Dl;try discriminate Dl.
-- destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[fis Iu|noc Cn].
-- injection E as<- <-;fis Iu.
*destruct h as[[label[binding hb]]|].
-- destruct(bool_decide(tag=label))eqn:Tag.
++apply bool_decide_spec in Tag;subst label.
cbn in Kh;apply Bool.andb_true_iff in Kh as(Te&Khb);apply bool_decide_spec in Te;subst tag.
destruct(FLOOKUP(eshapes st)evm_tag)as[shape|]eqn:Sh;[|injection E as<- _;noc Cn].
destruct(_&&_)%bool eqn:Ok in E;[|injection E as<- _;noc Cn].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ exn eq_refl)))as Iu.
exact(Desc Off _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Sh T V)ltac:(apply YdMi)Khb ltac:(fis Iu)Logic.I _ _ E Cn).
++injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->;cbn in Kh;apply Bool.andb_true_iff in Kh as(Te&_);apply bool_decide_spec in Te;subst label.
rewrite(proj2(bool_decide_spec(evm_tag=evm_tag))eq_refl)in Tag;discriminate Tag.
-- injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->.
refine(Y7w u _ _ _(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
+dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
destruct(bool_decide(x=cmk))eqn:Xc.
*apply bool_decide_spec in Xc;subst x.
apply Bool.andb_true_iff in K as(K&Kq);apply Bool.andb_true_iff in K as(K&Nc);apply Bool.andb_true_iff in K as(K&Na);apply Bool.andb_true_iff in K as(Sh1&Fs);apply bool_decide_spec in Fs;subst f;destruct l;[|discriminate Na];destruct sh;try discriminate Sh1.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc Cn).
-- destruct(_&&_)%bool eqn:Shp;[|injection E as<- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(Yb6K st u _ _ b ls rt val Cs scratch_decl Entry Bb)as(Gu&Sp).
destruct I as(rec&ev&P&O);pose proof P as(_&Cc&_).
destruct O as(fp&sp&Fg&Sg&_&Le);rewrite Sp in Sg;injection Sg as ->.
assert(Ph1:phase_ok P1(set_var cmk(ValWord sp)(set_locals(locals st)u))).
{ exists rec,sp;unfold Ya;cbn[set_var set_locals locals globals];rewrite Gu,upd_eq;auto. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
pose proof(Desc P1 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YdMh)Kq ltac:(fis Iu)Ph1 _ _ Tail Cn)as Iz.
fis Iz.
-- injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->.
refine(Y7w u _ _ _(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
*apply Bool.andb_true_iff in K as(K&Kq);apply Bool.andb_true_iff in K as(Which&Ncm);apply Bool.negb_true_iff in Ncm.
assert(Wh:Y7k f=true \/YRb f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc Cn).
-- destruct(_&&_)%bool eqn:Shp;[|injection E as<- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
pose proof(Desc Off _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YdMh)Kq ltac:(fis Iu)Logic.I _ _ Tail Cn)as Iz.
fis Iz.
-- injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->.
refine(Y7w u _ _ _(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval st e);try(injection E as<- _;noc Cn);destruct(_&&_)%bool;injection E as _<-;fis I.
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e);[|injection E as<- _;noc Cn];destruct(_<=?_);injection E as _<-;fis I.
-  
destruct p;cbn[disp_ok]in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K&Kq);apply Bool.andb_true_iff in K as(K&Nc);apply Bool.andb_true_iff in K as(K&Na);apply Bool.andb_true_iff in K as(Km&Fs);apply bool_decide_spec in Km,Fs;subst m m0;destruct l;[|discriminate Na].
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "frame_mem_mark")[]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc Cn).
+destruct(_&&_)%bool eqn:Shp;[|injection E as<- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(Yb6K st u _ _ b ls rt val Cs frame_decl Entry Bb)as(Gu&Fp).
destruct Ph as(rec&c&Hc&Cc&Sp&Le).
destruct I as(rec' &ev&P&O);destruct O as(fp&sp&Fg&_);rewrite Fp in Fg;injection Fg as ->.
destruct launch_keys as(K1&_).
assert(Ph2:phase_ok P2(set_var cmmk(ValWord fp)(set_locals(locals st)u))).
{ exists rec,c,fp;unfold Ya in*;cbn[set_var set_locals locals globals];rewrite Gu,upd_eq,(upd_ne _ _ _ _ K1);auto 7. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
pose proof(Desc P2 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YdMh)Kq ltac:(fis Iu)Ph2 _ _ Tail Cn)as Iz.
fis Iz.
+injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->.
refine(Y7w u _ _ _(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
-  
destruct p;cbn[disp_ok]in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K&Kq);apply Bool.andb_true_iff in K as(K&Nc);apply Bool.andb_true_iff in K as(Km&Fs);apply bool_decide_spec in Km,Fs;subst m m0.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "child_message")l b ls rt)by(exists vs;auto).
pose proof(YdMU st l b ls rt Cs Entry)as Hb.
assert(ResCM:Y6l b(set_locals ls(dec_clock st))).
{ destruct Ph as(rec&c&fv&Hc&Hv&Cc&Sp&Fp&Le).
pose proof I as(rec'' &ev'' &P'' &fp'' &sp'' &Fg&Sg&Ord&_);rewrite Fp in Fg;injection Fg as<-;rewrite Sp in Sg;injection Sg as<-.
exact(YdMb st l b ls rt c fv rec Cs Entry Sp Fp Ord Cc Le). }
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc Cn).
+destruct(_&&_)%bool eqn:Shp;[|injection E as<- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(YdMZ _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I ResCM Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct Ph as(rec&c&fv&Hc&Hv&Cc&Sp&Fp&Le).
destruct I as(rec' &ev&P&O);destruct O as(fp&sp&Fg&Sg&Ord&_);rewrite Fp in Fg;injection Fg as<-;rewrite Sp in Sg;injection Sg as<-.
subst b.
destruct(YQy(set_locals ls(dec_clock st))u fv c val Cs Sp Fp Ord Bb)as(m& -> &Lv&Lm&Gu).
destruct launch_keys as(K1&K2&K3).
assert(Ph3:phase_ok P3(set_var cmv(ValWord m)(set_locals(locals st)u))).
{ assert(N1:strlit "scratch_ptr"<>strlit "cur_cont")by(intro H;inversion H).
assert(N2:strlit "scratch_ptr"<>strlit "frame_mem_ptr")by(intro H;inversion H).
exists rec,c,fv,m;unfold YdMX,Ya in*;cbn[set_var set_locals locals globals];rewrite Gu;cbn[set_locals dec_clock set_clock globals].
split;[rewrite(upd_ne _ _ _ _ K2);exact Hc|split;[rewrite(upd_ne _ _ _ _ K3);exact Hv|split;[apply upd_eq|split;[rewrite(upd_ne _ _ _ _ N1);exact Cc|split;[apply upd_eq|split;[rewrite(upd_ne _ _ _ _ N2);exact Fp|split;[exact Lv|split;[exact Lm|exact Le]]]]]]]]. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
pose proof(Desc P3 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YdMh)Kq ltac:(fis Iu)Ph3 _ _ Tail Cn)as Iz.
fis Iz.
+injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->.
refine(Y7w u _ _ _(YdMZ _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I ResCM Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
-  
destruct p;cbn[disp_ok]in K;try discriminate K.
destruct p1;try discriminate K;destruct o as[[d h]|];try discriminate K;destruct d;try discriminate K;destruct h;try discriminate K;destruct p2;try discriminate K.
apply Bool.andb_true_iff in K as(Fs&La);apply bool_decide_spec in Fs;subst m.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ st))as Ac.
pose proof(av_child _ _ _ _ _ _ _ Aa(seq_left_run _ _ st)ltac:(apply YdMf;intros ? ? H;exact H))as Aac.
destruct(evaluate(panLang.Call _ _ l,st))as[o1 u1]eqn:Lc;destruct o1 as[res|].
+injection E as<- <-;exact(YdMe st l _ u1 Ac Aac La I Ph Lc(or_intror Cn)).
+pose proof(YdMe st l _ u1 Ac Aac La I Ph Lc(or_introl eq_refl))as Iu.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u1 e);[|injection E as<- _;noc Cn];destruct(_<=?_);injection E as<- <-;[fis Iu|noc Cn].
Qed.
End Disp.
End Qkw.
Module QGQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH QyC.
Import Qaa Qbt Qap Qdu QoZ QoI QqR QyG QEa Qno QbD Qax QAY QEV QEb QE8 Qgp QEm Qcx Qv9 Qdr QcA ProtectedGlobal QA2 Qay QA5 Qfb QEW QGv Qkw Qao Qsc Qkp Qss Qco QkV Qmz Qc7 QlP Qut Qab.
Import Parameters.
Import alignment.
 
Definition YdMk:=match Yi guestFn_run_frames with Dec _ _ _(Seq(While _ b)_)=>b|_=>panLang.Skip end.
Definition YdMl:exp 64:=panLang.Cmp NotEqual(Var Local(strlit "go"))(panLang.Const(n2w 0)).
Definition YdMm:=match YdMk with Dec _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition rf_fin:=match YdMk with Dec _ _ _(Seq _ b)=>b|_=>panLang.Skip end.
Definition YdMn:exp 64:=panLang.Cmp Equal(panLang.Load One(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 16)]))(panLang.Const(n2w 0)).
Definition YdMo:prog 64:=panLang.Call(Some(None,None))(strlit "frame_epilogue")[].
Definition YdMp(v:string):prog 64:=panLang.Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit v)].
Definition rf_pop:prog 64:=Dec(strlit "err2")One(panLang.Const(n2w 0))
(panLang.Call(Some(None,Some(evm_tag,(strlit "err2",YdMp "err2"))))(strlit "finish_child")[]).
Definition YdMq:prog 64:=Seq exit_ev(Seq YcLm(Assign Local(strlit "go")(panLang.Const(n2w 0)))).
Example run_frames_shape:Yi guestFn_run_frames=Dec(strlit "go")One(panLang.Const(n2w 1))(Seq(While YdMl YdMk)(panLang.Return(panLang.Const(n2w 0)))) /\
YdMk=Dec(strlit "done")One(panLang.Const(n2w 0))(Seq YdMm rf_fin) /\
rf_fin=If(panLang.Cmp NotEqual(Var Local(strlit "done"))(panLang.Const(n2w 0)))(Seq panLang.Skip(Seq YdMo(If YdMn YdMq rf_pop)))panLang.Skip.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example rf_checks:disp_ok Off YdMm=true/\YRb(strlit "frame_epilogue")[]=true/\
YRb(strlit "frame_exception")[Var Local(strlit "err2")]=true/\keeps_local(strlit "go")YdMm=true/\
YXQ(YdMp "err2")=true/\decls_good Yn4(YdMp "err2")=true/\excludes_site mark_store neutral(YdMp "err2")=true/\
YXQ YdMo=true/\decls_good Yn4 YdMo=true/\excludes_site mark_store neutral YdMo=true/\
excludes_site YDc neutral YdMo=true/\check_live false YdMo=true/\
excludes_site YDc neutral(YdMp "err2")=true/\check_live false(YdMp "err2")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Fixpoint no_bc(p:prog 64):bool:=match p with|panLang.Break|panLang.Continue=>false|Dec _ _ _ b|DecCall _ _ _ _ b=>no_bc b|Seq a b|If _ a b=>no_bc a&&no_bc b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>no_bc b|_=>true end.
Theorem YdMr {F}(x:prog 64*state 64 F):no_bc(fst x)=true ->forall r t,evaluate x=(r,t) ->r<>Some panSem.Break/\r<>Some panSem.Continue.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros K r t E.
assert(Desc:forall q u,child_run p st q u ->no_bc q=true ->forall rr v,evaluate(q,u)=(rr,v) ->rr<>Some panSem.Break/\rr<>Some panSem.Continue).
{ intros q u Step Kq rr v Ev;exact(IH(q,u)(YMs _ _ _ _ Step)Kq rr v Ev). }
clear IH;destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;cbn[no_bc]in K;try discriminate K.
all:try solve[repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;try(unfold sh_mem_load in E);try(unfold sh_mem_store in E);repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- _;split;discriminate].
- destruct(eval st e)as[val|]eqn:V;[|injection E as<- _;split;discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- _;split;discriminate].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- _;exact(Desc _ _(dec_run _ _ _ _ _ _ V S)K _ _ B).
- apply Bool.andb_true_iff in K as(K1&K2).
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
+injection E as<- _;exact(Desc _ _(seq_left_run p1 p2 st)K1 _ _ L).
+exact(Desc _ _(seq_right_run _ _ _ _ L)K2 _ _ E).
- apply Bool.andb_true_iff in K as(K1&K2).
destruct(eval st e)as[[[w]| | ]|]eqn:G;try(injection E as<- _;split;discriminate).
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc _ _ Step K1 _ _ E)|exact(Desc _ _ Step K2 _ _ E)].
- destruct(eval st e)as[[[w]| | ]|]eqn:G;try(injection E as<- _;split;discriminate).
destruct(negb _)eqn:Z;[|injection E as<- _;split;discriminate].
apply Bool.negb_true_iff in Z;assert(Nz:w<>n2w 0)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
destruct(clock st=?0)eqn:C;[injection E as<- _;split;discriminate|apply N.eqb_neq in C].
destruct(evaluate(p,dec_clock st))as[o u]eqn:B.
destruct o as[[]|];try(injection E as<- _;split;discriminate);try exact(Desc _ _(while_next_run _ _ _ _ _ _ G Nz C B ltac:(auto))K _ _ E).
all:exfalso;exact(proj1(Desc _ _(while_body_run _ _ _ _ G Nz C)ltac:(destruct p;reflexivity||exact K)_ _ B)eq_refl).
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;split;discriminate].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- _;split;discriminate].
destruct(clock st=?0)eqn:C;[injection E as<- _;split;discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls sh)by(exists vs;auto).
destruct(evaluate(b,_))as[o1 u]eqn:B.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as<- _;split;discriminate).
+repeat match type of E with context[match ?y with _=>_ end]=>destruct y in E end;injection E as<- _;split;discriminate.
+destruct o as[[dst[[label[binding body]]|]]|];try(injection E as<- _;split;discriminate).
destruct(bool_decide(tag=label))eqn:Tag;[apply bool_decide_spec in Tag;subst label|injection E as<- _;split;discriminate].
destruct(FLOOKUP(eshapes st)tag)as[shape|]eqn:Sh;[|injection E as<- _;split;discriminate].
destruct(_&&_)%bool eqn:Ok in E;[|injection E as<- _;split;discriminate].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
exact(Desc _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry B Sh T V)K _ _ E).
- destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;split;discriminate].
destruct(lookup_code _ _ _)as[[b[ls rsh]]|]eqn:L;[|injection E as<- _;split;discriminate].
destruct(clock st=?0)eqn:C;[injection E as<- _;split;discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st f l b ls rsh)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:B.
destruct o as[[| | | |val| |]|];try(injection E as<- _;split;discriminate).
destruct(_&&_)%bool eqn:Shp;[|injection E as<- _;split;discriminate];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- _.
exact(Desc _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry B S T)K _ _ Tail).
Qed.
Example rf_loop_no_bc:no_bc YdMk=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YdMk YdMm rf_fin.
Lemma cmp_eval {F}(s:state 64 F)c a b v:eval s(panLang.Cmp c a b)=Some v ->exists x y,eval s a=Some(ValWord x) /\eval s b=Some(ValWord y) /\v=ValWord(if word_cmp c x y then n2w 1 else n2w 0).
Proof.
cbn[eval];destruct(eval s a)as[[[x]| |]|],(eval s b)as[[[y]| |]|];try discriminate.
intros E;injection E as<-;exists x,y;auto.
Qed.
Lemma YdMs {F}(s:state 64 F)base rec ev:framed_chain s base rec ev ->Yj s base 16=panSem.Word(n2w 0).
Proof. intros Chain;induction Chain as[ev B R K|rec ev parent prev kind B R P V K Nz Gap Tail IH];[exact K|exact IH]. Qed.
Import Qq3 QH3 QsF Qmv Qix QA5 QGv.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=Yh.
Hypothesis Ms:mapped start.
Hypothesis Qr:Ypt root=true.
Hypothesis Dr:decls_good Yn4 root=true.
Hypothesis Gs:Ysd Yn4 start.
Hypothesis Es:YKN start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y7k g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaG(w_call W)Yl4)(functions guestAst)=true.
Hypothesis ResA:YdC8 W root start.
Hypothesis MSum:YdJy W root start.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc ls sh ->Ywi s base oev ocont rec ev ->Yd8(w2n rec)(globals s) ->forall c v m,YdMX s rec c v m ->YdMY(set_locals ls(dec_clock s))m v.
Definition go_key:=strlit "go".
Lemma YdMt(p:prog 64)(s t:state 64 F)r:reached root start p s ->reached_av W root start p s ->excludes_site(w_call cm_w)YdLx p=true ->YXQ p=true ->decls_good Yn4 p=true ->excludes_site mark_store neutral p=true ->excludes_site YDc neutral p=true ->check_live false p=true ->Yqq p ->YHx base oev ocont s ->evaluate(p,s)=(r,t) ->Y7z r ->YHx base oev ocont t.
Proof.
intros At Aa Xc Fn Dg Xm Xs Lv Ds(rec&ev&P&O)Run Hr.
pose proof(GlR root start C0 Dr Gs _ _ At)as Gl;pose proof(EsR root start Es _ _ At)as Em.
pose proof(YP _ _ C0 _ _ At)as Cs.
pose proof(YdJz W root start C0 Wn Tab ResA MSum p s rec Aa Fn Xs Lv Ds(proj1(proj2 P))O)as ResP.
pose proof(YdBZ p s s t p r base oev ocont rec ev Cs(Y19 root start p s C0 Qr At)(reached_root _ _)Fn Dg Xm Gl Em P ResP Run)as Hp;destruct Hp as(Pt&_).
exists rec,ev;split;[exact Pt|exact(YY7 p s t(w2n rec)r(YP _ _ C0 _ _ At)Xs Lv Ds O Run Hr)].
Qed.
Lemma YdMu f args d h:YdMS d=true ->(forall k,List.In k YIz ->match h with Some(_,(_,b))=>keeps_key k(fun _=>true)b|None=>true end=true) ->Yqq(panLang.Call(Some(d,h))f args).
Proof.
intros Dl Hb k In;cbn[keeps_key];destruct d as[[[]x]|];cbn in Dl;try discriminate Dl;cbn;destruct h as[[e[x' b]]|];[rewrite(Hb k In);reflexivity|reflexivity|rewrite(Hb k In);reflexivity|reflexivity].
Qed.
Lemma YdMv(y u:state 64 F)rec ev:Ywi y base oev ocont rec ev ->Yj y rec 16=panSem.Word(n2w 0) ->evaluate(YdMq,y)=(None,u) ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ocont) /\
FLOOKUP(locals u)go_key=Some(ValWord(n2w 0)).
Proof.
intros P K E;unfold YdMq in E.
pose proof(YJS _ _ _ _ _ E)as H;destruct H as[(r' &Er&_)|(z1&A1&E2)];[discriminate Er|].
pose proof(YJS _ _ _ _ _ E2)as H;destruct H as[(r' &Er&_)|(z2&A2&E3)];[discriminate Er|].
pose proof(YcLp y z1 z2 base oev ocont rec ev(YdBU y base oev ocont rec ev P)K A1 A2)as Hx;destruct Hx as(_&Ev&Cc&_).
rewrite evaluate_eqn in E3;cbn[evaluate_body eval]in E3;destruct(is_valid_value _ _ _ _);[injection E3 as<-|discriminate E3].
cbn[set_kvar set_var set_locals globals locals];split;[exact Ev|split;[exact Cc|]].
unfold go_key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity].
Qed.
Lemma YdMw:FLOOKUP Yh(strlit "finish_child")=Some([],(Yi guestFn_finish_child,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YdMx(y u:state 64 F)rec ev:reached root start rf_pop y ->reached_av W root start rf_pop y ->Ywi y base oev ocont rec ev ->Yd8(w2n rec)(globals y) ->rec<>base ->evaluate(rf_pop,y)=(None,u) ->YHx base oev ocont u.
Proof.
intros R Ra P O NotBase E;destruct rf_checks as(_&_&_&_&Fh&Dh&Xh&_&_&_&_&_&Sh0&Lh).
unfold rf_pop in E,R,Ra.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ y))as[o z]eqn:B;injection E as -> <-.
set(y0:=set_locals(locals y|+ (strlit "err2",ValWord(n2w 0)))y)in B.
assert(R0:reached root start(panLang.Call(Some(None,Some(evm_tag,(strlit "err2",YdMp "err2"))))(strlit "finish_child")[])y0)by(eapply reached_child;[exact R|exact(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S)]).
pose proof(YP _ _ C0 _ _ R0)as Cy0.
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S))as R0a;specialize(R0a ltac:(wstep Wl)).
rewrite evaluate_eqn in B;cbn[evaluate_body extra.OPT_MMAP]in B.
destruct(lookup_code(code y0)(strlit "finish_child")[])as[[b[ls rt]]|]eqn:L;[|discriminate B].
destruct(clock y0=?0)eqn:Ck;[discriminate B|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in B.
assert(Entry:entry_call y0(strlit "finish_child")[]b ls rt)by(exists[];auto).
assert(Eb:b=Yi guestFn_finish_child).
{ unfold lookup_code in L;rewrite Cy0,YdMw in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
subst b.
pose proof(YRW root start y0 _ _[]_ ls rt R0(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
pose proof(path_mapped _ _ _ _ Ms Rb)as Me.
destruct(YcM3 Yn4 guest_sizes_good y0 _[]_ ls rt Cy0 L)as(Gf&Df).
pose proof(checked_callee _ _ _ _ _ _ Cy0 Entry)as Qf.
pose proof(EsR root start Es _ _ Rb)as Ef.
assert(Wfc:W(strlit "finish_child")=false)by(destruct(W(strlit "finish_child"))eqn:Wf;[pose proof(Wl _ Wf)as Hl;vm_compute in Hl;discriminate Hl|reflexivity]).
pose(RrF:=fun q w=>reached(Yi guestFn_finish_child)(set_locals ls(dec_clock y0))q w/\reached_av W root start q w).
assert(ClF:YdBc RrF fs_ok)by(apply YdMO;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0F:RrF(Yi guestFn_finish_child)(set_locals ls(dec_clock y0))).
{ split;[apply reached_root|eapply(YdC3 W);[exact R0a|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wfc]]. }
assert(SubF:forall q w,RrF q w ->reached(Yi guestFn_finish_child)(set_locals ls(dec_clock y0))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFF:forall q w rc,RrF q w ->YXQ q=true ->excludes_site YDc neutral q=true ->check_live false q=true ->Yqq q ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->Yd8(w2n rc)(globals w) ->Y6l q w)by(intros zq zw zr ZH;exact(YdJz W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
assert(Pe:Ywi(set_locals ls(dec_clock y0))base oev ocont rec ev)by(refine(YJK y _ _ _ _ _ _ _ _ P);reflexivity).
assert(Oe:Yd8(w2n rec)(globals(set_locals ls(dec_clock y0))))by exact O.
destruct(evaluate(Yi guestFn_finish_child,_))as[o1 z1]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try discriminate B.
- destruct(negb _)in B;[discriminate B|];injection B as<-.
pose proof(marked_finish_child_R RrF ClF _(set_locals ls(dec_clock y0))_ z1 base oev ocont rec ev val Cy0 Qf Df Gf Ef SubF R0F Me Pe NotBase Oe ResFF Bb)as Hf.
destruct Hf as(prev&parent&Pz&Oz&_).
exists prev,parent;split;[refine(YJK z1 _ _ _ _ _ _ _ _ Pz);reflexivity|exact Oz].
- destruct(bool_decide(tag=evm_tag))eqn:Tag;[apply bool_decide_spec in Tag;subst tag|discriminate B].
destruct(FLOOKUP(eshapes y0)evm_tag)as[shape|]eqn:Shp;[|discriminate B].
destruct(_&&_)%bool eqn:Ok in B;[|discriminate B].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
pose proof(marked_finish_child_evm_R RrF ClF _(set_locals ls(dec_clock y0))_ z1 base oev ocont rec ev exn Cy0 Qf Df Gf Ef SubF R0F Me Pe Oe NotBase ResFF Bb)as Hf.
destruct Hf as(rec' &ev' &Pz&Oz).
assert(Rh:reached root start(YdMp "err2")(set_var(strlit "err2")exn(set_locals(locals y0)z1)))by(eapply reached_child;[exact R0|exact(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V)]).
pose proof(av_child W _ _ _ _ _ _ R0a(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V))as Rha;specialize(Rha ltac:(wstep Wl)).
assert(Ih:YHx base oev ocont(set_var(strlit "err2")exn(set_locals(locals y0)z1))).
{ exists rec',ev';split;[refine(YJK z1 _ _ _ _ _ _ _ _ Pz);reflexivity|exact Oz]. }
pose proof(YdMt _ _ _ None Rh Rha ltac:(vm_compute;reflexivity)Fh Dh Xh Sh0 Lh(YdMu _ _ None None eq_refl(fun _ _=>eq_refl))Ih B I)as Iz.
destruct Iz as(r1&e1&Pz1&Oz1);exists r1,e1;split;[refine(YJK z _ _ _ _ _ _ _ _ Pz1);reflexivity|exact Oz1].
Qed.
Lemma YdMy(s u:state 64 F):reached root start YdMk s ->reached_av W root start YdMk s ->YHx base oev ocont s ->evaluate(YdMk,s)=(None,u) ->
(YHx base oev ocont u/\FLOOKUP(locals u)go_key=FLOOKUP(locals s)go_key) \/
(FLOOKUP(globals u)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ocont) /\
FLOOKUP(locals u)go_key=Some(ValWord(n2w 0))).
Proof.
intros R Ra I E;destruct run_frames_shape as(_&Hl&Hf).
destruct rf_checks as(Kd&Ne&Nh&Kgo&Fh&Dh&Xh&Fe&De&Xe&Se&Le&Sh0&Lh).
rewrite Hl in E,R,Ra.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(Seq YdMm rf_fin,_))as[o u1]eqn:B;injection E as -> <-.
set(s1:=set_locals(locals s|+ (strlit "done",ValWord(n2w 0)))s)in B.
assert(R1:reached root start(Seq YdMm rf_fin)s1)by(eapply reached_child;[exact R|exact(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S))as R1a;specialize(R1a ltac:(wstep Wl)).
assert(I1:YHx base oev ocont s1)by(refine(Y7w base oev ocont s _ _ _ I);reflexivity).
assert(Go1:FLOOKUP(locals s1)go_key=FLOOKUP(locals s)go_key)by exact(YgA s(strlit "done")(ValWord(n2w 0))go_key ltac:(unfold go_key;discriminate)).
pose proof(YJS _ _ _ _ _ B)as H;destruct H as[(r' &Er&_)|(y1&A1&B2)];[discriminate Er|].
assert(Rd:reached root start YdMm s1)by(eapply reached_child;[exact R1|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_left_run _ _ _))as Rda;specialize(Rda ltac:(wstep Wl)).
pose proof(YdMj root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(YdMm,s1)Off Rd Rda Kd I1 Logic.I None y1 A1(or_introl eq_refl))as Iy1.
pose proof(YeJ go_key(YdMm,s1)Kgo None y1 A1(or_introl eq_refl))as Gy1.
assert(Rf:reached root start rf_fin y1)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ A1)]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_right_run _ _ _ _ A1))as Rfa;specialize(Rfa ltac:(wstep Wl)).
assert(Fin:(YHx base oev ocont u1/\FLOOKUP(locals u1)go_key=FLOOKUP(locals y1)go_key) \/
(FLOOKUP(globals u1)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u1)(strlit "cur_cont")=Some(ValWord ocont) /\
FLOOKUP(locals u1)go_key=Some(ValWord(n2w 0)))).
{ rewrite Hf in B2,Rf,Rfa.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2.
destruct(eval y1 _)as[[[w]| | ]|]eqn:G;try discriminate B2.
lazymatch type of Rf with reached _ _(If ?g ?a ?b)_=>pose proof(branch_run g a b _ _ G)as Step end.
destruct(negb _)eqn:Z.
-  
pose proof(reached_child _ _ _ _ _ _ Rf Step)as Rb.
pose proof(av_child W _ _ _ _ _ _ Rfa Step)as Rba;specialize(Rba ltac:(wstep Wl)).
pose proof(YJS _ _ _ _ _ B2)as H;destruct H as[(r' &Er&Sk)|(y1' &Sk&B3)].
{ rewrite evaluate_eqn in Sk;discriminate Sk. }
rewrite evaluate_eqn in Sk;cbn[evaluate_body]in Sk;injection Sk as<-.
assert(Rb2:reached root start(Seq YdMo(If YdMn YdMq rf_pop))y1)by(eapply reached_child;[exact Rb|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]).
assert(Rb2a:reached_av W root start(Seq YdMo(If YdMn YdMq rf_pop))y1)by(apply(av_child W _ _ _ _ _ _ Rba);[apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
pose proof(YJS _ _ _ _ _ B3)as H;destruct H as[(r' &Er&_)|(y2&A2&B4)];[discriminate Er|].
assert(Re:reached root start YdMo y1)by(eapply reached_child;[exact Rb2|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_left_run _ _ _))as Rea;specialize(Rea ltac:(wstep Wl)).
pose proof(YdMt _ _ _ None Re Rea ltac:(vm_compute;reflexivity)Fe De Xe Se Le(YdMu _ _ None None eq_refl(fun _ _=>eq_refl))Iy1 A2 Logic.I)as Iy2.
pose proof(YeJ go_key(YdMo,y1)eq_refl None y2 A2(or_introl eq_refl))as Gy2.
assert(Rx:reached root start(If YdMn YdMq rf_pop)y2)by(eapply reached_child;[exact Rb2|exact(seq_right_run _ _ _ _ A2)]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_right_run _ _ _ _ A2))as Rxa;specialize(Rxa ltac:(wstep Wl)).
destruct Iy2 as(rec&ev&P2&O2).
pose proof P2 as(Ev2&Cc2&Ch2&B0&_).
rewrite evaluate_eqn in B4;cbn[evaluate_body]in B4.
destruct(eval y2 YdMn)as[[[w2]| | ]|]eqn:G2;try discriminate B4.
pose proof(branch_run _ YdMq rf_pop _ _ G2)as Step2.
unfold YdMn in G2;destruct(cmp_eval _ _ _ _ _ G2)as(k&z0&Lk&Z0&Wv).
cbn[eval]in Z0;injection Z0 as<-.
destruct(YX9 _ _ _ _(YcLo y2 _ _(n2w 16)Cc2)Lk)as(k' &Ek&Kc);injection Ek as<-.
injection Wv as Wv.
destruct(negb(bool_decide(w2=n2w 0)))eqn:Z2.
+right.
assert(K0:Yj y2 rec 16=panSem.Word(n2w 0)).
{ cbn[word_cmp]in Wv;destruct(bool_decide(k=n2w 0))eqn:Cmp.
- apply bool_decide_spec in Cmp;subst k;unfold Yj;rewrite Kc;reflexivity.
- subst w2.
assert(Bt:bool_decide(@eq(word 64)(n2w 0)(n2w 0))=true)by(apply bool_decide_spec;reflexivity).
rewrite Bt in Z2;discriminate Z2. }
exact(YdMv y2 u1 rec ev P2 K0 B4).
+left.
pose proof(reached_child _ _ _ _ _ _ Rx Step2)as Rp.
pose proof(av_child W _ _ _ _ _ _ Rxa Step2)as Rpa;specialize(Rpa ltac:(wstep Wl)).
assert(NB:rec<>base).
{ intros ->;pose proof(YdMs y2 base base ev(YdBT y2 base base ev Ch2))as K16.
unfold Yj in K16;rewrite Kc in K16;injection K16 as ->.
cbn[word_cmp]in Wv.
assert(Bt:bool_decide(@eq(word 64)(n2w 0)(n2w 0))=true)by(apply bool_decide_spec;reflexivity).
rewrite Bt in Wv;subst w2.
assert(Bt1:bool_decide(@eq(word 64)(n2w 1)(n2w 0))=false)by(apply Bool.not_true_iff_false;intro H;apply bool_decide_spec in H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H).
rewrite Bt1 in Z2;discriminate Z2. }
split;[exact(YdMx y2 u1 rec ev Rp Rpa P2 O2 NB B4)|].
rewrite(YeJ go_key(rf_pop,y2)ltac:(vm_compute;reflexivity)None u1 B4(or_introl eq_refl));exact Gy2.
- left;rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;injection B2 as<-;split;[exact Iy1|reflexivity]. }
destruct Fin as[(Iu&Gu)|(Ev&Cc&Gu)].
- left;split;[refine(Y7w base oev ocont u1 _ _ _ Iu);reflexivity|].
cbn[set_locals locals];destruct(FLOOKUP(locals s)(strlit "done"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide _)as[Eq|_];[discriminate Eq|]);rewrite Gu,Gy1;exact Go1.
- right;cbn[set_locals globals locals];split;[exact Ev|split;[exact Cc|]].
destruct(FLOOKUP(locals s)(strlit "done"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide _)as[Eq|_];[discriminate Eq|exact Gu]).
Qed.
 
End Loop.
End QGQ.
Module QGU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH QyC.
Import Qaa Qbt Qap Qut QlP Qdu QoZ QoI QqR QyG QEa Qmz Qc7 Qno QbD Qkp Qsc Qco Qss QkV Qax QAY QEV QEb QE8 Qgp QEm Qcx Qv9 Qdr QcA ProtectedGlobal QA2 Qay QA5 LowCells.
Import Parameters.
Import alignment.
Local Opaque YtV YwV YHu YdHp strip_decs ld Y3d YWx.
Import Qmv Qmz Qkp QkV QA5.
Local Lemma direct_decl_frame {F} name sh e p(s t:state 64 F)value:evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\
memory t=memory u/\ globals t=globals u.
Proof.
intros E;destruct(YdHk _ _ _ _ _ _ _ E)as(v&u&V&S&Run& ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.
Theorem marked_finish_child_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:YdBc Rr fs_ok)(low:word 64->Prop)root(start s t:state 64 F)base oev ocont rec ev ret:
(forall a,low a ->w2n a<scratchStart) ->YdBu low root start ->code start=Yh ->Ypt root=true ->decls_good Yn4 root=true ->Ysd Yn4 start ->YKN start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yi guestFn_finish_child)s ->mapped s ->Ywi s base oev ocont rec ev ->rec<>base ->Yd8(w2n rec)(globals s) ->
(forall p w rec,Rr p w ->YXQ p=true ->excludes_site YDc neutral p=true ->check_live false p=true ->Yqq p ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->Yd8(w2n rec)(globals w) ->Y6l p w) ->evaluate(Yi guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->exists prev parent,Ywi t base oev ocont prev parent/\Yd8(w2n prev)(globals t) /\w2n ev+280<=w2n prev/\low_kept low t s.
Proof.
intros LowH ResL C0 Qr Dr Gs Es Sub R0 Map Placed NotBase Order ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp&SLp&SXq&SLq&SXt&SLt).
destruct finish_fragments as(Fp&Dp&Xp&Np&Kr&Kp&Km&Kmm&Fq&Dq&Xq&Nq&Km' &Kmm' &Ft&Dt&Xt&Tail).
assert(GlR:forall p w,reached root start p w ->Ysd Yn4 w)by(intros p w P;exact(proj1(YcM6 Yn4 guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YKN w).
{ intros p w P;destruct Es as(x&Gx&Sx);pose proof(YdB9 root start p w _ _ P Gx)as Hd1;destruct Hd1 as(y&Gy&Sy);exists y;split;[exact Gy|congruence]. }
pose proof Placed as(Ev&Cc&Chain&O0&O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as Hd2;destruct Hd2 as(v1&u1&V1&S1&E1&Dm1&Dg1);clear E.
cbn[eval]in V1;rewrite Cc in V1;injection V1 as<-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as Hd3;destruct Hd3 as(v2&u2&V2&S2&E2&Dm2&Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as Hd4;destruct Hd4 as(v3&u3&V3&S3&E3&Dm3&Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(YdHq st rec0 0 v3 parent ltac:(hw)V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as Hd5;destruct Hd5 as(v4&u4&V4&S4&E4&Dm4&Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(YdHq st rec0 16 v4 kind ltac:(hw)V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as Hd6;destruct Hd6 as(v5&u5&V5&S5&E5&Dm5&Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as Hd7;destruct Hd7 as(v6&u6&V6&S6&E6&Dm6&Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as Hd8;destruct Hd8 as(v7&u7&V7&S7&E7&Dm7&Dg7);clear E6.
lazymatch type of V7 with eval ?st _=_=>pose proof(YdHq st rec0 48 v7 m48 ltac:(hw)V7 M48)as Eq7 end;subst v7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as Hd9;destruct Hd9 as(v8&u8&V8&S8&E8&Dm8&Dg8);clear E7.
lazymatch type of V8 with eval ?st _=_=>pose proof(YdHq st rec0 56 v8 m56 ltac:(hw)V8 M56)as Eq8 end;subst v8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as Hd10;destruct Hd10 as(v9&u9&V9&S9&E9&Dm9&Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as Hd11;destruct Hd11 as(v10&u10&V10&S10&E10&Dm10&Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as Hd12;destruct Hd12 as(v11&u11&V11&S11&E11&Dm11&Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1(eq_trans Dm2(eq_trans Dm3(eq_trans Dm4(eq_trans Dm5(eq_trans Dm6(eq_trans Dm7(eq_trans Dm8(eq_trans Dm9(eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1(eq_trans Dg2(eq_trans Dg3(eq_trans Dg4(eq_trans Dg5(eq_trans Dg6(eq_trans Dg7(eq_trans Dg8(eq_trans Dg9(eq_trans Dg10 Dg11))))))))))).
enough(Final:exists prev parent,Ywi u11 base oev ocont prev parent/\Yd8(w2n prev)(globals u11) /\w2n ev0+280<=w2n prev/\low_kept low u11 s).
{ destruct Final as(pr&pa&Pl&Ord&Rest);exists pr,pa;rewrite Gend.
split;[exact(YJK _ _ _ _ _ _ _ Mend Gend Pl)|split;[exact Ord|]].
split;[exact(proj1 Rest)|intros a La;rewrite Mend;exact(proj2 Rest a La)]. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq YtV(Seq Y3d(Seq YWx(Seq YwV(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YHu))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq YtV(Seq Y3d(Seq YWx(Seq YwV(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YHu))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(ZOw:Yd8(w2n rec0)(globals w))by exact Order.
assert(Cw:code w=Yh)by exact C.
assert(Pw:Ywi w base oev ocont rec0 ev0)by exact(YJK s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Wrec:Ya w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:Ya w(strlit "parent")parent)by(unfold w;hw).
assert(Wcm:Ya w(strlit "child_mark")m48)by(unfold w;hw).
assert(Wcmm:Ya w(strlit "child_mem_mark")m56)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 \/(48<=k/\k<=56) ->YKl rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold YKl,YcLg;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(NRpre:forall(a b:state 64 F)x,evaluate(YtV,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YtV,a)Np _ _ Bad x eq_refl)).
assert(NRev:forall(a b:state 64 F)x,evaluate(Y3d,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(Y3d,a)eq_refl _ _ Bad x eq_refl)).
assert(NRcont:forall(a b:state 64 F)x,evaluate(YWx,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YWx,a)eq_refl _ _ Bad x eq_refl)).
assert(NRpost:forall(a b:state 64 F)x,evaluate(YwV,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YwV,a)Nq _ _ Bad x eq_refl)).
 
pose proof(Ydv YtV _ w _ _ NRpre E11)as Hd13;destruct Hd13 as(y1&A1&E12).
assert(Rpre:reached root start YtV w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr YtV w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
pose proof(YdBZ YtV w w y1 YtV None base oev ocont rec0 ev0 Cw(Y19 root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF YtV w rec0 RrPre Fp SXp SLp YdHr(proj1(proj2 Pw))ZOw)A1)as Hd14;destruct Hd14 as(P1&Keep1).
pose proof(YdBv low LowH root start w y1 YtV None base oev ocont rec0 ev0 C0 Qr Rpre Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw ResL A1)as Lw1.
assert(Lk:forall key,keeps_local key YtV=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)by(intros key K;exact(YeJ key(YtV,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:Ya y1(strlit "rec")rec0)by(unfold Ya;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:Ya y1(strlit "parent")parent)by(unfold Ya;rewrite(Lk _ Kp);exact Wpar).
assert(Hcm:Ya y1(strlit "child_mark")m48)by(unfold Ya;rewrite(Lk _ Km);exact Wcm).
assert(Hcmm:Ya y1(strlit "child_mem_mark")m56)by(unfold Ya;rewrite(Lk _ Kmm);exact Wcmm).
assert(G0:Yj y1 rec0 0=panSem.Word parent)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:Yj y1 rec0 16=panSem.Word kind)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
assert(G48:Yj y1 rec0 48=panSem.Word m48)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact M48).
assert(G56:Yj y1 rec0 56=panSem.Word m56)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact M56).
 
pose proof(Ydv Y3d _ y1 _ _ NRev E12)as Hd15;destruct Hd15 as(y2&A2&E13).
pose proof(Ydv YWx _ y2 _ _ NRcont E13)as Hd16;destruct Hd16 as(y3&A3&E14).
destruct(YdBa y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)as(prev' &m48' &m56' &P3&Gap' &G48' &G56' &L1' &L2' &L3' &Mem3).
rewrite G48 in G48';injection G48' as<-;rewrite G56 in G56';injection G56' as<-.
assert(Ry3:reached root start(Seq YwV(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YHu)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
pose proof(YcLb _ _ _ _ A2)as Hd17;destruct Hd17 as(e2&_&Y2);pose proof(YcLb _ _ _ _ A3)as Hd18;destruct Hd18 as(e3&_&Y3).
assert(Ly3:locals y3=locals y1)by(rewrite Y3,Y2;reflexivity).
assert(ZO3:Yd8(w2n prev')(globals y3)).
{ destruct(YY7 YtV w y1(w2n rec0)None Cw SXp SLp YdHr ZOw A1 I)as(zfp&zsp&ZF1&ZS1&ZLo).
exists zfp,zsp;rewrite Y3,Y2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);split;[exact ZF1|split;[exact ZS1|lia]]. }
assert(RrY3:Rr(Seq YwV(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YHu)))y3).
{ eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
 
pose proof(Ydv YwV _ y3 _ _ NRpost E14)as Hd19;destruct Hd19 as(y4&A4&E15).
assert(Rpost:reached root start YwV y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr YwV y3)by(eapply Cl;[exact RrY3|apply seq_left_run|intros;discriminate|intros;discriminate]).
pose proof(YdBZ YwV y3 y3 y4 YwV None base oev ocont prev' parent(YP _ _ C0 _ _ Rpost)(Y19 root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3(ResF YwV y3 prev' RrPost Fq SXq SLq YdHs(proj1(proj2 P3))ZO3)A4)as Hd20;destruct Hd20 as(P4&_).
pose proof(YdBv low LowH root start y3 y4 YwV None base oev ocont prev' parent C0 Qr Rpost Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3 ResL A4)as Lw4.
assert(Hcm4:Ya y4(strlit "child_mark")m48).
{ unfold Ya;rewrite(YeJ _(YwV,y3)Km' None y4 A4(or_introl eq_refl));cbn[snd];rewrite Ly3;exact Hcm. }
assert(Hcmm4:Ya y4(strlit "child_mem_mark")m56).
{ unfold Ya;rewrite(YeJ _(YwV,y3)Kmm' None y4 A4(or_introl eq_refl));cbn[snd];rewrite Ly3;exact Hcmm. }
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YHu))y4)by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
pose proof(YP _ _ C0 _ _ Ry4)as Cy4.
 
pose proof E15 as E15'.
pose proof(Yqx _ _ _ _ _ _ E15)as Hd21;destruct Hd21 as(vs1&pc1&ls1&sh1&val1&z1&Ar1&Lr1&Cr1&E16).
pose proof(YdAj _ _ _ _ _ _ _ _ _ _ _ _ E15' Ar1 Lr1 Cr1)as N1.
cbn[extra.OPT_MMAP eval]in Ar1;unfold Ya in Hcm4;rewrite Hcm4 in Ar1;injection Ar1 as<-.
rewrite Cy4 in Lr1;pose proof(YaCt pc1 ls1 sh1 y4 z1 m48 val1 Lr1 Cr1)as Hd22;destruct Hd22 as(Gz1&Mz1).
remember(set_locals(locals y4)z1)as y5 eqn:Y5.
assert(Ry5:reached root start(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YHu)y5)by(eapply reached_child;[exact Ry4|exact(seq_right_run _ _ _ _ N1)]).
pose proof(YP _ _ C0 _ _ Ry5)as Cy5.
 
pose proof E16 as E16'.
pose proof(Yqx _ _ _ _ _ _ E16)as Hd23;destruct Hd23 as(vs2&pc2&ls2&sh2&val2&z2&Ar2&Lr2&Cr2&E17).
pose proof(YdAj _ _ _ _ _ _ _ _ _ _ _ _ E16' Ar2 Lr2 Cr2)as N2.
cbn[extra.OPT_MMAP eval]in Ar2;rewrite Y5 in Ar2;cbn[set_locals locals]in Ar2;unfold Ya in Hcmm4;rewrite Hcmm4 in Ar2;injection Ar2 as<-.
rewrite Cy5 in Lr2;pose proof(YdHo pc2 ls2 sh2 y5 z2 m56 val2 Lr2 Cr2)as Hd24;destruct Hd24 as(Gz2&Mz2).
remember(set_locals(locals y5)z2)as y6 eqn:Y6.
assert(Ry6:reached root start YHu y6)by(eapply reached_child;[exact Ry5|exact(seq_right_run _ _ _ _ N2)]).
assert(RrY6:Rr YHu y6).
{ eapply Cl;[|exact(seq_right_run _ _ _ _ N2)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ N1)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrY3|exact(seq_right_run _ _ _ _ A4)|intros;discriminate|intros;discriminate]. }
assert(ZO6:Yd8(w2n prev')(globals y6)).
{ exists m56,m48;rewrite Y6;cbn[set_locals globals dec_clock set_clock];rewrite Gz2,Y5;cbn[set_locals globals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[|contradiction D;reflexivity];destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[|contradiction D;reflexivity].
split;[reflexivity|split;[reflexivity|lia]]. }
assert(P6:Ywi y6 base oev ocont prev' parent).
{ apply(YdBW y4 y6 base oev ocont prev' parent P4).
- intros a _;rewrite Y6;cbn[set_locals memory];rewrite Mz2,Y5;cbn[set_locals memory];rewrite Mz1;reflexivity.
- rewrite Y6;cbn[set_locals globals];rewrite Gz2,Y5;cbn[set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|];rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|reflexivity].
- rewrite Y6;cbn[set_locals globals];rewrite Gz2,Y5;cbn[set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|];rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|reflexivity]. }
 
pose proof(YdBZ YHu y6 y6 _ YHu _ base oev ocont prev' parent(YP _ _ C0 _ _ Ry6)(Y19 root start _ _ C0 Qr Ry6)(reached_root _ _)Ft Dt Xt(GlR _ _ Ry6)(EsR _ _ Ry6)P6(ResF YHu y6 prev' RrY6 Ft SXt SLt YdHt(proj1(proj2 P6))ZO6)E17)as Hd25;destruct Hd25 as(Pend&_).
pose proof(YdBv low LowH root start y6 _ YHu _ base oev ocont prev' parent C0 Qr Ry6 Ft Dt Xt(GlR _ _ Ry6)(EsR _ _ Ry6)P6 ResL E17)as Lw6.
rewrite Tail in E17.
pose proof(Yqx _ _ _ _ _ _ E17)as Hd26;destruct Hd26 as(vs3&pc3&ls3&sh3&val3&z3&Ar3&Lr3&Cr3&E18).
pose proof(YP _ _ C0 _ _ Ry6)as Cy6;rewrite Cy6 in Lr3;cbn[extra.OPT_MMAP eval]in Ar3;injection Ar3 as<-.
assert(Keeps:forall key,key=strlit "scratch_ptr" \/key=strlit "frame_mem_ptr" ->FLOOKUP(globals z3)key=FLOOKUP(globals y6)key).
{ intros key[->| ->];refine(Yv5 _ 6 _ _ _ _ ls3 sh3 Lr3(set_locals ls3(dec_clock y6))z3 _ Cy6 Cr3);vm_compute;reflexivity. }
rewrite evaluate_eqn in E18;cbn[evaluate_body eval]in E18;destruct(_<=?_)in E18;[injection E18 as _<-|discriminate E18].
exists prev',parent;split;[|split;[|split;[exact Gap'|]]].
- refine(YJK _ _ _ _ _ _ _ _ _ Pend);reflexivity.
- exists m56,m48;cbn[globals set_locals empty_locals].
rewrite !Keeps by auto;rewrite Y6;cbn[set_locals globals dec_clock set_clock];rewrite Gz2,Y5;cbn[set_locals globals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[|contradiction D;reflexivity];destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[|contradiction D;reflexivity].
split;[reflexivity|split;[reflexivity|lia]].
- intros a La;etransitivity;[exact(Lw6 a La)|].
rewrite Y6;cbn[set_locals memory];rewrite Mz2,Y5;cbn[set_locals memory];rewrite Mz1,(Lw4 a La),Mem3,(Lw1 a La),Mw;reflexivity.
Qed.
End QGU.
Module QGV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH QyC.
Import Qaa Qbt Qap Qut QlP Qdu QoZ QoI QqR QyG QEa Qmz Qc7 Qno QbD Qkp Qsc Qco Qss QkV Qax QAY QEV QEb QE8 Qgp QEm Qcx Qv9 Qdr QcA ProtectedGlobal QA2 Qay QA5 Qfb QEW QGv LowCells.
Import Parameters.
Import alignment.
Local Opaque YtV YwV YHu YdHp strip_decs ld Y3d YWx.
Import Qmv Qmz Qkp QkV QA5.
Local Lemma direct_decl_frame {F} name sh e p(s t:state 64 F)value:evaluate(Dec name sh e p,s)=(Some(Exception evm_tag value),t) ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(Some(Exception evm_tag value),u) /\
memory t=memory u/\ globals t=globals u.
Proof.
intros E;destruct(YdLp _ _ _ _ _ _ _ E)as(v&u&V&S&Run& ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.
Theorem marked_finish_child_evm_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:YdBc Rr fs_ok)(low:word 64->Prop)root(start s t:state 64 F)base oev ocont rec ev x:
(forall a,low a ->w2n a<scratchStart) ->YdBu low root start ->code start=Yh ->Ypt root=true ->decls_good Yn4 root=true ->Ysd Yn4 start ->YKN start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yi guestFn_finish_child)s ->mapped s ->Ywi s base oev ocont rec ev ->Yd8(w2n rec)(globals s) ->rec<>base ->
(forall p w rec,Rr p w ->YXQ p=true ->excludes_site YDc neutral p=true ->check_live false p=true ->Yqq p ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->Yd8(w2n rec)(globals w) ->Y6l p w) ->evaluate(Yi guestFn_finish_child,s)=(Some(Exception evm_tag x),t) ->exists rec' ev',Ywi t base oev ocont rec' ev' /\Yd8(w2n rec')(globals t) /\low_kept low t s.
Proof.
intros LowH ResL C0 Qr Dr Gs Es Sub R0 Map Placed Order NotBase ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp&SLp&SXq&SLq&SXt&SLt).
destruct finish_fragments as(Fp&Dp&Xp&Np&Kr&Kp&Km&Kmm&Fq&Dq&Xq&Nq&Km' &Kmm' &Ft&Dt&Xt&Tail).
assert(GlR:forall p w,reached root start p w ->Ysd Yn4 w)by(intros p w P;exact(proj1(YcM6 Yn4 guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YKN w).
{ intros p w P;destruct Es as(y&Gy&Sy);pose proof(YdB9 root start p w _ _ P Gy)as Hg;destruct Hg as(z&Gz&Sz);exists z;split;[exact Gz|congruence]. }
pose proof Placed as(Ev&Cc&Chain&O0&O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as H1;destruct H1 as(v1&u1&V1&S1&E1&Dm1&Dg1);clear E.
cbn[eval]in V1;rewrite Cc in V1;injection V1 as<-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as H2;destruct H2 as(v2&u2&V2&S2&E2&Dm2&Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as H3;destruct H3 as(v3&u3&V3&S3&E3&Dm3&Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(YdHq st rec0 0 v3 parent ltac:(hw)V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as H4;destruct H4 as(v4&u4&V4&S4&E4&Dm4&Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(YdHq st rec0 16 v4 kind ltac:(hw)V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as H5;destruct H5 as(v5&u5&V5&S5&E5&Dm5&Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as H6;destruct H6 as(v6&u6&V6&S6&E6&Dm6&Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as H7;destruct H7 as(v7&u7&V7&S7&E7&Dm7&Dg7);clear E6.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as H8;destruct H8 as(v8&u8&V8&S8&E8&Dm8&Dg8);clear E7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as H9;destruct H9 as(v9&u9&V9&S9&E9&Dm9&Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as H10;destruct H10 as(v10&u10&V10&S10&E10&Dm10&Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as H11;destruct H11 as(v11&u11&V11&S11&E11&Dm11&Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1(eq_trans Dm2(eq_trans Dm3(eq_trans Dm4(eq_trans Dm5(eq_trans Dm6(eq_trans Dm7(eq_trans Dm8(eq_trans Dm9(eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1(eq_trans Dg2(eq_trans Dg3(eq_trans Dg4(eq_trans Dg5(eq_trans Dg6(eq_trans Dg7(eq_trans Dg8(eq_trans Dg9(eq_trans Dg10 Dg11))))))))))).
enough(Final:exists pr pa,Ywi u11 base oev ocont pr pa/\Yd8(w2n pr)(globals u11) /\low_kept low u11 s).
{ destruct Final as(pr&pa&Pl&Rest);exists pr,pa;rewrite Gend.
split;[exact(YJK _ _ _ _ _ _ _ Mend Gend Pl)|].
split;[exact(proj1 Rest)|intros a La;rewrite Mend;exact(proj2 Rest a La)]. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq YtV(Seq Y3d(Seq YWx(Seq YwV(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YHu))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq YtV(Seq Y3d(Seq YWx(Seq YwV(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YHu))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(Cw:code w=Yh)by exact C.
assert(Pw:Ywi w base oev ocont rec0 ev0)by exact(YJK s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Ow:Yd8(w2n rec0)(globals w))by exact Order.
assert(Wrec:Ya w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:Ya w(strlit "parent")parent)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 ->YKl rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold YKl,YcLg;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(Rpre:reached root start YtV w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr YtV w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(Fin:exists rec' ev',Ywi u11 base oev ocont rec' ev' /\Yd8(w2n rec')(globals u11) /\low_kept low u11 w).
{ pose proof(YJS _ _ _ _ _ E11)as Sc1;destruct Sc1 as[(r' &Er&A1)|(y1&A1&E12)].
- injection Er as<-.
pose proof(YdBZ YtV w w u11 YtV _ base oev ocont rec0 ev0 Cw(Y19 root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF YtV w rec0 RrPre Fp SXp SLp YdHr(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1&_).
pose proof(YdBv low LowH root start w u11 YtV _ base oev ocont rec0 ev0 C0 Qr Rpre Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw ResL A1)as Lw.
exists rec0,ev0;split;[exact P1|split;[exact(YY7 YtV w u11(w2n rec0)_ Cw ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(intros k In;cbn[YIz List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)|exact Lw]].
- pose proof(YdBZ YtV w w y1 YtV None base oev ocont rec0 ev0 Cw(Y19 root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF YtV w rec0 RrPre Fp SXp SLp YdHr(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1&Keep1).
pose proof(YdBv low LowH root start w y1 YtV None base oev ocont rec0 ev0 C0 Qr Rpre Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw ResL A1)as Lw1.
pose proof(YY7 YtV w y1(w2n rec0)_ Cw ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(intros k In;cbn[YIz List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)as O1.
assert(Lk:forall key,keeps_local key YtV=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)by(intros key K;exact(YeJ key(YtV,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:Ya y1(strlit "rec")rec0)by(unfold Ya;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:Ya y1(strlit "parent")parent)by(unfold Ya;rewrite(Lk _ Kp);exact Wpar).
assert(G0:Yj y1 rec0 0=panSem.Word parent)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:Yj y1 rec0 16=panSem.Word kind)by(unfold Yj;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
pose proof(YJS _ _ _ _ _ E12)as Sc2;destruct Sc2 as[(r' &Er&A2)|(y2&A2&E13)].
{ exfalso;injection Er as<-.
assert(Cy1:code y1=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(YjE(Y3d,y1)Cy1 ltac:(vm_compute;reflexivity)_ _ A2 x eq_refl). }
pose proof(YJS _ _ _ _ _ E13)as Sc3;destruct Sc3 as[(r' &Er&A3)|(y3&A3&E14)].
{ exfalso;injection Er as<-.
assert(Cy2:code y2=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ A2),(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(YjE(YWx,y2)Cy2 ltac:(vm_compute;reflexivity)_ _ A3 x eq_refl). }
pose proof(YdBa y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)as Hpop.
destruct Hpop as(prev' &m48' &m56' &P3&Gap' &_&_&_&_&_&_).
pose proof(YcLb _ _ _ _ A2)as Hy2;destruct Hy2 as(e2&_&Y2).
pose proof(YcLb _ _ _ _ A3)as Hy3;destruct Hy3 as(e3&_&Y3).
assert(O3:Yd8(w2n prev')(globals y3)).
{ apply(scratch_order_up(w2n rec0));[destruct(Yts ev0 Rd);lia|].
destruct O1 as(fp&sp&Fo1&So1&Oo);exists fp,sp;rewrite Y3,Y2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);exact(conj Fo1(conj So1 Oo)). }
assert(Ry3:reached root start(Seq YwV(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YHu)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
assert(Rpost:reached root start YwV y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr YwV y3).
{ eapply Cl;[|apply seq_left_run|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
assert(Cy3:code y3=Yh)by exact(YP _ _ C0 _ _ Ry3).
pose proof(YJS _ _ _ _ _ E14)as Sc4;destruct Sc4 as[(r' &Er&A4)|(y4&A4&E15)].
+injection Er as<-.
pose proof(YdBZ YwV y3 y3 u11 YwV _ base oev ocont prev' parent Cy3(Y19 root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3(ResF YwV y3 prev' RrPost Fq SXq SLq YdHs(proj1(proj2 P3))O3)A4)as Hq;destruct Hq as(P4&_).
pose proof(YdBv low LowH root start y3 u11 YwV _ base oev ocont prev' parent C0 Qr Rpost Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3 ResL A4)as Lw4.
exists prev',parent;split;[exact P4|split;[exact(YY7 YwV y3 u11(w2n prev')_ Cy3 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(intros k In;cbn[YIz List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)O3 A4 I)|]].
intros a La;rewrite(Lw4 a La),Y3,Y2;exact(Lw1 a La).
+exfalso.
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")])
(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YHu))y4)by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
exact(YjE(_,y4)(YP _ _ C0 _ _ Ry4)finish_tail_quiet _ _ E15 x eq_refl). }
destruct Fin as(rec' &ev' &Pf&Of&Lf).
exists rec',ev';split;[refine(YJK u11 _ _ _ _ _ _ _ _ Pf);reflexivity|split;[exact Of|]].
intros a La;exact(eq_trans(Lf a La)(f_equal(fun m=>m a)Mw)).
Qed.
End QGV.
Module QaeP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH QyC.
Import Qaa Qbt Qap Qut QlP Qdu QoZ QoI QqR QyG QEa Qmz Qc7 QbD Qkp Qsc Qco Qss QkV Qax QAY QEV QEb QE8 Qgp QEm LowCells QiZ Qau Qno Qby Qkl QbH.
Import Parameters.
Import alignment.
Import QiW Qmv QEb QEm.
Theorem marked_start_child_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:YdBc Rr fs_ok)(low:word 64->Prop)root(start s t:state 64 F)msg kind ret base oev ocont rec0 ev0 m48 m56:
(forall a,low a ->w2n a<scratchStart) ->YdBu low root start ->
(forall q u,reached root start(Seq q YmI)u ->exists hp fp sp,YaK u hp fp sp/\Ybz hp fp sp) ->code start=Yh ->Ypt root=true ->decls_good Yn4 root=true ->Ysd Yn4 start ->YKN start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yi guestFn_start_child)s ->mapped s ->Ya s(strlit "cm")msg ->Ya s(strlit "kind")kind ->kind<>n2w 0 ->Ybh s ->YiZ s YfI ->Ya s(strlit "child_mark")m48 ->Ya s(strlit "child_mem_mark")m56 ->w2n m56<=w2n m48 ->w2n m48<=w2n rec0 ->scratchStart<=w2n m56 ->Ywi s base oev ocont rec0 ev0 ->Yd8(w2n rec0)(globals s) ->
(forall p w rec,Rr p w ->YXQ p=true ->excludes_site YDc neutral p=true ->check_live false p=true ->Yqq p ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->Yd8(w2n rec)(globals w) ->Y6l p w) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord m56) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord msg) ->w2n m56<=w2n msg ->w2n msg+176<=w2n m48 ->evaluate(Yi guestFn_start_child,s)=(Some(panSem.Return ret),t) ->exists(child rec:word 64),w2n child+280<=w2n rec0/\Ywi t base oev ocont rec child/\Yd8(w2n rec)(globals t) /\low_kept low t s.
Proof.
intros LowH ResL Arena C0 Qr Dr Gs Es Sub R0 Map Cm Kind Nz Ew Sc M48 M56 L1 L2 L3 Placed Order ResF FpS SpS Lmv Lmc E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct start_child_fragments as(Fp&Dp&Xp&Lp&Fa&Da&Xa&La).
destruct frame_start_fragment as(Fs&Ds&Xs&Xmp).
assert(GlR:forall p w,reached root start p w ->Ysd Yn4 w)by(intros p w P;exact(proj1(YcM6 Yn4 guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YKN w).
{ intros p w P;destruct Es as(x&Gx&Sx);destruct(YdB9 root start p w _ _ P Gx)as(y&Gy&Sy);exists y;split;[exact Gy|congruence]. }
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&endst& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(s0:=st)in Body end.
destruct(Ydv Ygi _ s0 endst ret(fun a b x Bad=>Yiq Ygi eq_refl a b _ Bad)Body)as(u&Prefix&Guard).
assert(Keep_u:forall key,List.In key(strlit "cm"::strlit "kind"::YfI) ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key In;cbn[YfI List.map List.In]in In.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];match goal with|-context[FLOOKUP(locals u)?key]=>rewrite(Ybi key Ygi eq_refl _ _ _ Prefix Logic.I)end;unfold s0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(U:Ya u(strlit "cm")msg/\Ya u(strlit "kind")kind).
{ split;unfold Ya;rewrite Keep_u by(cbn;auto);assumption. }
destruct(YMm _ _ _ _ _ _ _ Guard)as(G&Skip).
assert(Rs0:reached root start(Seq Ygi(match Yi guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)by(eapply reached_child;[exact R|apply dec_run;reflexivity]).
assert(Rs0L:reached(Yi guestFn_start_child)s(Seq Ygi(match Yi guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)by(eapply reached_child;[apply reached_root|apply dec_run;reflexivity]).
assert(Rp:reached root start Ygi s0)by(eapply reached_child;[exact Rs0|apply seq_left_run]).
assert(RrS0:Rr(Seq Ygi(match Yi guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)by(eapply Cl;[exact R0|apply dec_run;reflexivity|intros;discriminate|intros;discriminate]).
assert(RrP:Rr Ygi s0)by(eapply Cl;[exact RrS0|apply seq_left_run|intros;discriminate|intros;discriminate]).
rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Skip.
destruct(Yqx _ _ _ _ _ _ Skip)as(args&pc&ls&sh&value&opened&A&L&Call&Rest).
pose proof(YdAj _ _ _ _ _ _ _ _ _ _ _ _ Skip A L Call)as Normal.
assert(Ru:exists q,reached root start(Seq q YmI)u/\reached(Yi guestFn_start_child)s(Seq q YmI)u/\Rr(Seq q YmI)u/\evaluate(q,u)=(None,set_locals(locals u)opened)).
{ refine(ex_intro _ _(conj _(conj _(conj _ Normal)))).
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>exact(seq_right_run g q _ _(YcQu g q _ _ _ eq_refl Guard))end].
eapply reached_child;[exact Rs0|exact(seq_right_run _ _ _ _ Prefix)].
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>exact(seq_right_run g q _ _(YcQu g q _ _ _ eq_refl Guard))end].
eapply reached_child;[exact Rs0L|exact(seq_right_run _ _ _ _ Prefix)].
- eapply Cl;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
eapply Cl;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>exact(seq_right_run g q _ _(YcQu g q _ _ _ eq_refl Guard))end|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrS0|exact(seq_right_run _ _ _ _ Prefix)|intros;discriminate|intros;discriminate]. }
destruct Ru as(qo&Ru&RuL&RuR&Nq).
assert(Rentry:reached root start YmI(set_locals(locals u)opened))by(eapply reached_child;[exact Ru|exact(seq_right_run _ _ _ _ Nq)]).
assert(RrE:Rr YmI(set_locals(locals u)opened))by(eapply Cl;[exact RuR|exact(seq_right_run _ _ _ _ Nq)|intros;discriminate|intros;discriminate]).
cbn[eval extra.OPT_MMAP]in A;rewrite(proj1 U),(proj2 U)in A;injection A as<-.
assert(Mu:mapped u)by exact(YQ _ _ _ _ Prefix Map).
unfold lookup_code in L;rewrite(proj1 Mu),Yadf in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(frame:=st)in Call end.
 
assert(P0:Ywi s0 base oev ocont rec0 ev0)by exact(YJK s s0 _ _ _ _ _ eq_refl eq_refl Placed).
assert(O0:Yd8(w2n rec0)(globals s0))by(unfold s0;cbn[set_locals globals];exact Order).
assert(C1:code s0=Yh)by(unfold s0;cbn[set_locals code];exact C).
destruct(YdBZ Ygi s0 s0 u Ygi None base oev ocont rec0 ev0 C1(Y19 root start _ _ C0 Qr Rp)(reached_root _ _)Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0(ResF Ygi s0 rec0 RrP Fp Xp Lp YdBh(proj1(proj2 P0))O0)Prefix)as(Pu&_).
pose proof(YY7 Ygi s0 u(w2n rec0)None C1 Xp Lp YdBh O0 Prefix I)as Su.
pose proof(YdBv low LowH root start s0 u Ygi None base oev ocont rec0 ev0 C0 Qr Rp Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0 ResL Prefix)as Lpre.
 
assert(Om0:Yd8(w2n msg)(globals s0))by(exists m56,msg;unfold s0;cbn[set_var set_locals globals];split;[exact FpS|split;[exact SpS|lia]]).
destruct(YY7 Ygi s0 u(w2n msg)None C1 Xp Lp YdBh Om0 Prefix I)as(fp&sp&Fpu&Spu&Om).
assert(Efp:fp=m56).
{ assert(Fk:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals s0)(strlit "frame_mem_ptr"))by exact(Yar(strlit "frame_mem_ptr")YdHi fp_closed(Ygi,s0)C1 prelude_keeps_fp _ _ Prefix).
rewrite Fpu in Fk;unfold s0 in Fk;cbn[set_var set_locals globals]in Fk;rewrite FpS in Fk;injection Fk as ->;reflexivity. }
assert(Low:scratchStart<=w2n fp)by(rewrite Efp;exact L3).
assert(Place:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by(right;lia).
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt m48);lia).
destruct(Yj u msg 120)as[len]eqn:Len;destruct(Yj u msg 40)as[gas]eqn:Gas;destruct(Yj u msg 48)as[bank]eqn:Bank.
destruct Su as(fp' &sp' &Fg&Sg&O');rewrite Fpu in Fg;injection Fg as<-;rewrite Spu in Sg;injection Sg as<-.
assert(K:Ya frame(strlit "kind")kind/\Ya frame(strlit "msg")msg)by(split;unfold Ya;change(FLOOKUP((FEMPTY|+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord kind)) (strlit "kind")=Some(ValWord kind)) ||change(FLOOKUP((FEMPTY|+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord kind)) (strlit "msg")=Some(ValWord msg));rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof Pu as(EvU&_).
pose proof(YGE frame opened ev0 msg fp sp len value(conj(proj1 Mu)(proj2 Mu))EvU(proj2 K)Fpu Spu ltac:(lia)Place Room Len Call)as Fit.
assert(Ewu:Ybh frame).
{ destruct Ew as(w&Gw);exists w.
change(FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord w)).
rewrite(Yar(strlit "evm_empty")YdBj empty_closed(Ygi,s0)C1 prelude_keeps_empty _ _ Prefix);exact Gw. }
destruct(YdHf frame opened base oev ocont rec0 ev0 kind msg fp sp len gas bank value(conj(proj1 Mu)(proj2 Mu))
(YJK u frame _ _ _ _ _ eq_refl eq_refl Pu)(proj1 K)(proj2 K)Fpu Spu Low(proj1 O')(proj2 O')Place Room Len Fit Gas Bank Ewu Call)as(child&rec& -> &Gap&Below&Record&Evt&Rt&N0&N8&N16&Tail&B0&B8).
destruct(Arena _ _ Ru)as(hp&fpa&spa&Ap&Oa).
assert(Ap':YaK frame hp fpa spa)by exact Ap.
pose proof(YVm frame opened ev0 kind msg hp fpa spa _(conj(proj1 Mu)(proj2 Mu))Ewu Ap' Oa
ltac:(destruct Ap as(_&Fa9&Sa9);rewrite Fpu in Fa9;injection Fa9 as<-;rewrite Spu in Sa9;injection Sa9 as<-;exact Place)Room
ltac:(unfold Yaa;change(memory frame(msg+n2w 120)%w)with(Yj u msg 120);rewrite Len;exact Fit)
(proj1 Pu)(ex_intro _ rec0(proj1(proj2 Pu)))(proj1 K)(proj2 K)Call)as Hopen.
destruct Hopen as(_&Lopen&_).
destruct(Ybpf frame opened _(proj1 Mu)Call)as(_& (rec' &Rc&So)).
rewrite Rt in Rc;injection Rc as<-.
 
set(entry:=set_locals(locals u)opened).
assert(Ce:code entry=Yh).
{ change(code opened=Yh);rewrite(evaluate_code_invariant _ _ _ _ Call);exact(proj1 Mu). }
assert(Me:mapped entry)by exact(YQ _ _ _ _ Call(conj(proj1 Mu)(proj2 Mu))).
assert(Scal:YiZ entry(strlit "csnap"::YfI)).
{ intros k[<-|In].
- pose proof(YbFR(strlit "csnap")Ygi eq_refl s0 u None Prefix Logic.I)as Shape.
unfold YI7,s0 in Shape;cbn[set_var set_locals locals]in Shape;rewrite FLOOKUP_UPDATE in Shape.
change(option_map(@shape_of 64)(FLOOKUP(locals u)(strlit "csnap"))=Some One)in Shape.
destruct(FLOOKUP(locals u)(strlit "csnap"))as[[[w]|fs|ty fs]|]eqn:W;try discriminate Shape;exists w;exact W.
- destruct(Sc k In)as(w&W);exists w;unfold Ya;change(FLOOKUP(locals u)k=Some(ValWord w));rewrite Keep_u by(right;right;exact In);exact W. }
destruct(resume_record_marks_R Rr Cl entry endst rec ret RrE Me Rt Scal Rest)as(entry2&final&out&At2r&Me2&Ge2&F48&F56&F0&Upper&Body2&End2).
pose proof(Sub _ _ At2r)as At2.
assert(Far:forall a,YKl rec0 ev0 a \/w2n rec0<=w2n a ->~Qmv.YI1 rec a).
{ intros a Where(off&Off& ->).
unfold YKl,YcLg in Where;rewrite(cell_offset rec child off Record Below ltac:(lia))in Where.
destruct(YcLh opened base rec0 ev0(YdBT opened base rec0 ev0 Tail))as(Bt&_).
lia. }
assert(Tail2:marked_chain entry2 base rec0 ev0).
{ apply(YdBV opened entry2 base rec0 ev0 Tail);intros a Cell;exact(Upper a(Far a(or_introl Cell))). }
assert(BaseFar:forall k,k<=16 ->w2n rec0<=w2n(base+n2w k)%w).
{ intros k Kk;pose proof(YdBT opened base rec0 ev0 Tail)as Fc.
rewrite(YcLk opened base rec0 ev0 k Fc ltac:(lia));destruct(YcLi opened base rec0 ev0 Fc)as[<-|Fr];[lia|].
destruct(YcLh opened base rec0 ev0 Fc);lia. }
assert(P2:Ywi entry2 base oev ocont rec child).
{ split;[rewrite Ge2;exact Evt|split;[rewrite Ge2;exact Rt|split]].
- apply(marked_link entry2 base rec child ev0 rec0 kind m48 m56 Below Record).
+rewrite F0 by auto;exact N0.
+rewrite F0 by auto;exact N8.
+rewrite F0 by auto;exact N16.
+exact Nz.
+apply F48;unfold Ya;change(FLOOKUP(locals u)(strlit "child_mark")=Some(ValWord m48));rewrite Keep_u by(cbn;tauto);exact M48.
+apply F56;unfold Ya;change(FLOOKUP(locals u)(strlit "child_mem_mark")=Some(ValWord m56));rewrite Keep_u by(cbn;tauto);exact M56.
+exact L1.
+exact L2.
+exact L3.
+lia.
+exact Tail2.
- split;unfold Yj;rewrite Upper by(apply Far;right;apply BaseFar;lia);[exact B0|exact B8]. }
destruct frame_start_sp as(XsF&LvF).
destruct(YdBZ(Yi guestFn_frame_start)entry2 entry2 final(Yi guestFn_frame_start)_ base oev ocont rec child(proj1 Me2)
(Y19 root start _ _ C0 Qr At2)(reached_root _ _)Fs Ds Xs(GlR _ _ At2)(EsR _ _ At2)P2(ResF _ entry2 rec At2r Fs XsF LvF YdHj ltac:(rewrite Ge2;exact Rt)ltac:(rewrite Ge2;exact So))Body2)as(Pf&_).
pose proof(YdBv low LowH root start entry2 final(Yi guestFn_frame_start)_ base oev ocont rec child C0 Qr At2 Fs Ds Xs(GlR _ _ At2)(EsR _ _ At2)P2 ResL Body2)as Lstart.
assert(RecLow:scratchStart<=w2n rec).
{ pose proof(YG7 frame opened _(conj(proj1 Mu)(proj2 Mu))(ex_intro _ hp(ex_intro _ fpa(ex_intro _ spa(conj Ap' Oa))))Call I)as Ga.
destruct Ga as(h2&f2&s2& (H2&F2&S2) &O2).
destruct So as(f3&s3&F3&S3&O3);rewrite F2 in F3;injection F3 as<-.
unfold Ybz in O2;lia. }
pose proof(YY7 YmI entry endst(w2n rec)_ Ce Xa La YdBi So Rest I)as Send.
injection End2 as Mend Gend.
assert(Lall:low_kept low endst s).
{ intros a Lw;pose proof(LowH a Lw)as Ha.
rewrite Mend,(Lstart a Lw),Upper.
- change(memory opened a=memory s a);rewrite(Lopen a Ha);exact(Lpre a Lw).
- intros(off&Off&Ea);subst a;rewrite(cell_offset rec child off Record Below ltac:(lia))in Ha;lia. }
exists child,rec;split;[lia|split;[|split;[exact Send|exact Lall]]].
exact(YJK endst(set_locals(res_var(locals endst)(strlit "csnap",FLOOKUP(locals s)(strlit "csnap")))endst)_ _ _ _ _ eq_refl eq_refl(YJK final endst _ _ _ _ _ Mend Gend Pf)).
Qed.
End QaeP.
Module QaeQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH QyC.
Import Qaa Qbt Qap Qut QlP Qdu QoZ QoI QqR QyG QEa Qmz Qc7 Qno QbD Qkp Qsc Qco Qss QkV Qax QAY QEV QEb QE8 Qgp QEm Qfb QIJ QIO QEW LowCells.
Import Parameters.
Import alignment.
Import Qmv Qmz Qkp QkV.
Theorem marked_start_child_evm_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:YdBc Rr fs_ok)(low:word 64->Prop)root(start s t:state 64 F)x base oev ocont rec0 ev0:
(forall a,low a ->w2n a<scratchStart) ->YdBu low root start ->code start=Yh ->Ypt root=true ->decls_good Yn4 root=true ->Ysd Yn4 start ->YKN start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yi guestFn_start_child)s ->mapped s ->Ywi s base oev ocont rec0 ev0 ->Yd8(w2n rec0)(globals s) ->
(forall p w rec,Rr p w ->YXQ p=true ->excludes_site YDc neutral p=true ->check_live false p=true ->Yqq p ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->Yd8(w2n rec)(globals w) ->Y6l p w) ->evaluate(Yi guestFn_start_child,s)=(Some(Exception evm_tag x),t) ->Ywi t base oev ocont rec0 ev0/\Yd8(w2n rec0)(globals t) /\low_kept low t s.
Proof.
intros LowH ResL C0 Qr Dr Gs Es Sub R0 Map Placed Order ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct start_child_fragments as(Fp&Dp&Xp&Lp&_).
destruct frame_start_fragment as(_&_&_&Xmp).
assert(GlR:forall p w,reached root start p w ->Ysd Yn4 w)by(intros p w P;exact(proj1(YcM6 Yn4 guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YKN w).
{ intros p w P;destruct Es as(y&Gy&Sy);destruct(YdB9 root start p w _ _ P Gy)as(z&Gz&Sz);exists z;split;[exact Gz|congruence]. }
rewrite start_child_exn_shape in E,R,R0.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ s))as[o u]eqn:B;injection E as -> <-.
set(s0:=set_locals(locals s|+ (strlit "csnap",ValWord(n2w 0)))s)in B.
assert(Rs0:reached root start(Seq Ygi(Seq(If YdJt(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq YdJu YmI))))s0)by(eapply reached_child;[exact R|exact(dec_run(strlit "csnap")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
assert(Rp:reached root start Ygi s0)by(eapply reached_child;[exact Rs0|apply seq_left_run]).
assert(RrS0:Rr(Seq Ygi(Seq(If YdJt(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)
(Seq panLang.Skip(Seq YdJu YmI))))s0)by(eapply Cl;[exact R0|exact(dec_run(strlit "csnap")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)|intros;discriminate|intros;discriminate]).
assert(RrP:Rr Ygi s0)by(eapply Cl;[exact RrS0|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(P0:Ywi s0 base oev ocont rec0 ev0)by exact(YJK s s0 _ _ _ _ _ eq_refl eq_refl Placed).
assert(C1:code s0=Yh)by exact C.
assert(Inv:forall u r,evaluate(Ygi,s0)=(r,u) ->Y7z r ->Ywi u base oev ocont rec0 ev0/\Yd8(w2n rec0)(globals u) /\low_kept low u s).
{ intros u1 r A Hr;split;[exact(proj1(YdBZ Ygi s0 s0 u1 Ygi r base oev ocont rec0 ev0 C1(Y19 root start _ _ C0 Qr Rp)(reached_root _ _)Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0(ResF Ygi s0 rec0 RrP Fp Xp Lp YdBh(proj1(proj2 P0))Order)A))|].
split;[exact(YY7 Ygi s0 u1(w2n rec0)r C1 Xp Lp YdBh Order A Hr)|].
exact(YdBv low LowH root start s0 u1 Ygi r base oev ocont rec0 ev0 C0 Qr Rp Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0 ResL A). }
assert(Fin:Ywi u base oev ocont rec0 ev0/\Yd8(w2n rec0)(globals u) /\low_kept low u s).
{ destruct(YJS _ _ _ _ _ B)as[(r' &Er&A)|(u1&A&B2)].
- injection Er as<-;exact(Inv u _ A I).
- destruct(Inv u1 None A I)as(P1&O1&Lw1).
destruct(YJS _ _ _ _ _ B2)as[(r' &_&G)|(u2&G&B3)].
+destruct(YdJv _ _ _ _ _ _ G)as(Mg&Gg).
split;[exact(YJK u1 u _ _ _ _ _ Mg Gg P1)|split;[unfold Yd8 in*;rewrite Gg;exact O1|intros a La';rewrite Mg;exact(Lw1 a La')]].
+exfalso;destruct(YdJv _ _ _ _ _ _ G)as(Mg&Gg).
assert(Cu2:code u2=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ G),(evaluate_code_invariant _ _ _ _ A);exact C1).
destruct(YJS _ _ _ _ _ B3)as[(r' &_&Sk)|(u3&Sk&B4)].
*rewrite evaluate_eqn in Sk;discriminate Sk.
*rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(YJS _ _ _ _ _ B4)as[(r' &Eq&Op)|(u4&Op&Af)].
-- injection Eq as<-.
exact(YjE(YdJu,u2)Cu2 ltac:(vm_compute;reflexivity)_ _ Op x eq_refl).
-- assert(Cu4:code u4=Yh)by(rewrite(evaluate_code_invariant _ _ _ _ Op);exact Cu2).
exact(YdBt u4 u x Cu4 Af). }
destruct Fin as(Pu&Ou&Lu);split;[refine(YJK u _ _ _ _ _ _ _ _ Pu);reflexivity|split;[exact Ou|exact Lu]].
Qed.
End QaeQ.
Module QGw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QAL QwH QyC.
Import Qaa Qbt Qap Qut QlP Qdu QoZ QoI QqR QyG QEa Qmz Qc7 Qno QbD Qkp Qsc Qco Qss QkV Qax QAY QEV QEb QE8 Qgp QEm Qfb QIJ QIO QEW Qao Qkw LowCells QaeP QaeQ Qau QbX QIV Qx5 QkU QcA Qq3 QH3 QIP QJn.
Import list.
Import alist.
Import Parameters.
Import alignment.
 
Import QsF Qmv Qix Qq3 QH3 Qax.
Section DispLow.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=Yh.
Hypothesis Qr:Ypt root=true.
Hypothesis Dr:decls_good Yn4 root=true.
Hypothesis Gs:Ysd Yn4 start.
Hypothesis Es:YKN start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y7k g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Tab:forallb(YaG(w_call W)Yl4)(functions guestAst)=true.
Hypothesis ResA:YdC8 W root start.
Hypothesis MSum:YdJy W root start.
Hypothesis ResLA:YdC6 W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->YN p g args ->entry_call s g args q ls rt ->forall a,low a ->Ye0 q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->YN p(strlit "child_message")args ->exists hp fp sp,YaK s hp fp sp/\Ybz hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q YmI)u ->exists hp fp sp,YaK u hp fp sp/\Ybz hp fp sp.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc ls sh ->Ywi s base oev ocont rec ev ->Yd8(w2n rec)(globals s) ->forall c v m,YdMX s rec c v m ->YdMY(set_locals ls(dec_clock s))m v.
Definition dinv:=YHx(F:=F)base oev ocont.
Lemma YdMz p(s:state 64 F)f args pc ls rt o u:reached root start p s ->YN p f args ->YRb f args=true ->entry_call s f args pc ls rt ->dinv s ->YdBu low pc(set_locals ls(dec_clock s)) ->evaluate(pc,set_locals ls(dec_clock s))=(o,u) ->low_kept low u s.
Proof.
intros At Here Ok Entry(rec&ev&P&O)ResLC Run.
pose proof(YP _ _ C0 _ _ At)as Cs.
unfold YRb in Ok;apply Bool.andb_true_iff in Ok as(Xc&Lc).
assert(N:neutral f=true)by(cbn[excludes_site plain_call]in Xc;apply Bool.andb_true_iff in Xc as(_&Xc);exact Xc).
destruct neutral_frame_globals as(Gev&Gcc).
pose proof(YRW root start s p f args pc ls rt At Here Entry)as Lift.
assert(Rb:reached root start pc(set_locals ls(dec_clock s)))by exact(Lift _ _(reached_root _ _)).
assert(Fn:YXQ pc=true).
{ unfold YXQ;rewrite(YAn(strlit "ev")neutral Gev s f args pc ls rt Cs Entry N);exact(YAn(strlit "cur_cont")neutral Gcc s f args pc ls rt Cs Entry N). }
pose proof Entry as(vs&_&L&_).
pose proof(proj2(YcM3 Yn4 guest_sizes_good s f vs pc ls rt Cs L))as Dg.
pose proof(Yer mark_store neutral neutral_no_mark_store s f args pc ls rt Cs Entry N)as Xm.
exact(YdBv low LowH pc(set_locals ls(dec_clock s))_ u pc o base oev ocont rec ev Cs(checked_callee _ _ _ _ _ _ Cs Entry)(reached_root _ _)Fn Dg Xm(GlR root start C0 Dr Gs _ _ Rb)(EsR root start Es _ _ Rb)
(YJK s(set_locals ls(dec_clock s))_ _ _ _ _ eq_refl eq_refl P)ResLC Run).
Qed.
Lemma YdN0 p(s:state 64 F):reached_av W root start p s ->code s=Yh ->excludes_site(w_call cm_w)YdLx p=true ->YdBu low p s.
Proof.
intros Ap C Xb.
apply(YdC7 W low p s(YdCC W low root start _ _ ResLA Ap)).
intros body e'(p' &s' &g&args' &ls' &rt' &Ap' &Wg&Here' &Entry' & ->)a La.
assert(Ncm:cm_w g=false).
{ pose proof(YaU _ _ cm_table _ _ p' s' C Xb(Y4V _ _ _ _ _ Ap'))as Off.
destruct p';cbn[YN]in Here';try contradiction;destruct Here' as[->_];cbn[w_call]in Off;exact Off. }
exact(LSum p' s' g args' body ls' rt'(YdCA W root start _ _ p' s' Ap Ap')Wg Ncm Here' Entry' a La).
Qed.
Lemma YdN1 p(s:state 64 F)f args pc ls rt:reached_av W root start p s ->code s=Yh ->YN p f args ->entry_call s f args pc ls rt ->YdLx f=true ->W f=false ->YdBu low pc(set_locals ls(dec_clock s)).
Proof.
intros Aa C Here Entry Al Wf.
assert(Edge:child_run p s pc(set_locals ls(dec_clock s))).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
exact(YdN0 _ _(YdC3 W root start _ _ _ _ _ _ Aa Edge Here Wf)C(Yer _ _ cm_table _ _ _ _ _ _ C Entry Al)).
Qed.
Lemma YdN2 p(s:state 64 F)f args pc ls rt:reached_av W root start p s ->W f=true ->cm_w f=false ->YN p f args ->entry_call s f args pc ls rt ->YdBu low pc(set_locals ls(dec_clock s)).
Proof.
intros Aa Wf Ncm Here Entry.
assert(S:forall a,low a ->Ye0 pc(set_locals ls(dec_clock s))a)by(intros a La;exact(LSum p s f args pc ls rt Aa Wf Ncm Here Entry a La)).
split.
- intros dst_e val_e u dst v R _ _ D V a La;exact(proj1(S a La)_ _ _ _ _ R D V).
- intros dst_e val_e u dst R D a La;exact(proj2(S a La)_ _ _ _ R D).
Qed.
Lemma YdN3 p(s:state 64 F)f args pc ls rt:reached_av W root start p s ->code s=Yh ->YN p f args ->entry_call s f args pc ls rt ->neutral f=true ->cm_w f=false ->YdBu low pc(set_locals ls(dec_clock s)).
Proof.
intros Aa C Here Entry N Ncm;destruct(W f)eqn:Wf;[exact(YdN2 p s f args pc ls rt Aa Wf Ncm Here Entry)|].
exact(YdN1 p s f args pc ls rt Aa C Here Entry(YdMa f N Ncm)Wf).
Qed.
Lemma YdN4(st:state 64 F)args q ls rt c fv:code st=Yh ->entry_call st(strlit "child_message")args q ls rt ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord c) ->FLOOKUP(globals st)(strlit "frame_mem_ptr")=Some(ValWord fv) ->w2n fv<=w2n c ->scratchStart<=w2n fv ->YdBu low q(set_locals ls(dec_clock st)).
Proof.
intros C Entry Sp Fp Ord Lo.
assert(Sum:forall a,low a ->Ye0 q(set_locals ls(dec_clock st))a).
{ intros a La;apply(YdMN st args q ls rt a C Entry);exists fv,c;split;[exact Fp|split;[exact Sp|split;[exact Ord|left]]].
pose proof(LowH8 a La);lia. }
split.
- intros dst_e val_e u dst v R _ _ D V a La;exact(proj1(Sum a La)_ _ _ _ _ R D V).
- intros dst_e val_e u dst R D a La;exact(proj2(Sum a La)_ _ _ _ R D).
Qed.
Lemma YdN5 p(st:state 64 F)f l pc ls rt o u:reached root start p st ->reached_av W root start p st ->YN p f l ->entry_call st f l pc ls rt ->
(Y7k f=true \/YRb f l=true) ->cm_w f=false ->dinv st ->evaluate(pc,set_locals ls(dec_clock st))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->dinv u.
Proof.
intros At Aa Here Entry Which Ncm I Run Out;pose proof(YP _ _ C0 _ _ At)as Cs.
assert(Ie:dinv(set_locals ls(dec_clock st)))by(refine(Y7w base oev ocont st _ _ _ I);reflexivity).
destruct Which as[Dp|Nc].
- pose proof(YdMV st f l pc ls rt Cs Entry Dp)as Kb.
pose proof(YRW root start st p f l pc ls rt At Here Entry)as Lift.
assert(Aav:reached_av W root start pc(set_locals ls(dec_clock st))).
{ apply(av_child _ _ _ _ _ _ _ Aa);[destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]|exact(YdMg W _ _ _ _ _ _ Here(Wd f Dp))]. }
refine(YdMj root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(pc,_)Off(Lift _ _(reached_root _ _))Aav Kb Ie Logic.I o u Run _).
destruct Out as[(v& -> &_)|(v& ->)];[right;left;exists v;reflexivity|right;right;exists v;reflexivity].
- assert(N:neutral f=true)by(unfold YRb in Nc;apply Bool.andb_true_iff in Nc as(Xc&_);cbn[excludes_site plain_call]in Xc;apply Bool.andb_true_iff in Xc as(_&Xc);exact Xc).
assert(ResC:Y6l pc(set_locals ls(dec_clock st))).
{ destruct I as(rec&ev&P&O);pose proof P as(_&Cc&_).
destruct(W f)eqn:Wf.
- exact(YdK0 W root start C0 Wn MSum p st f l pc ls rt rec Aa Wf Here Entry Cc O).
- unfold YRb in Nc;apply Bool.andb_true_iff in Nc as(Xc&Lc).
exact(YdMP W root start p(plain_call f l)st f l pc ls rt rec C0 Wn Tab ResA MSum Aa Wf N Here(conj eq_refl eq_refl)Entry Xc Lc(YdMW f l)Cc O). }
exact(YdMZ root start base oev ocont C0 Dr Gs Es p st f l pc ls rt o u At Here Nc Entry I ResC Run Out).
Qed.
Lemma YdN6(s u t:state 64 F):low_kept low t u ->low_kept low u s ->low_kept low t s.
Proof. intros A B a La;rewrite(A a La);exact(B a La). Qed.
Ltac lsame:=intros ? ?;reflexivity.
Ltac noc Cn:=let D:=fresh in let v:=fresh in destruct Cn as[D|[(v&D)|(v&D)]];discriminate D.
Ltac noc2 Out:=let D:=fresh in destruct Out as[D|D];[discriminate D|noc D].
Ltac dcall_pre E Cn A L Ck Entry:=rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[?vs|]eqn:A;[|injection E as<- _;noc Cn];destruct(lookup_code _ _ _)as[[?b[?ls ?rt]]|]eqn:L;[|injection E as<- _;noc Cn];destruct(clock _=?0)eqn:Ck;[injection E as<- _;noc Cn|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
 
Lemma YdN7(st:state 64 F)args o u:reached root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->reached_av W root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->launch_args args=true ->dinv st ->phase_ok P3 st ->evaluate(panLang.Call(Some(None,None))(strlit "start_child")args,st)=(o,u) ->
(o=None \/continues o) ->low_kept low u st.
Proof.
intros At Aa La I(rec0&c&v&m&Lf)E Out.
pose proof(YP _ _ C0 _ _ At)as Cs.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;noc2 Out].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as<- _;noc2 Out].
destruct(clock st=?0)eqn:Ck;[injection E as<- _;noc2 Out|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st(strlit "start_child")args b ls rt)by(exists vs;auto).
destruct(YdLv st args b ls rt Cs Entry)as(-> &a&k' &c' &d&x&f&g&h&A' &Cm&Kd&M48&M56&Sc).
destruct(YdMc args La)as(k&a4&a5&a6&a7&Nz& ->).
destruct(YdMd _ _ _ _ _ _ _ _ _ _ _ A')as(E0&E1&E2&E3);cbn[eval]in E0,E1,E2,E3.
destruct Lf as(Hc&Hv&Hm&Cc0&Sp&Fp&L1&L1' &L2).
unfold Ya in Hc,Hv,Hm;rewrite Hm in E0;rewrite Hc in E2;rewrite Hv in E3;injection E0 as<-;injection E1 as<-;injection E2 as<-;injection E3 as<-.
destruct I as(rec&ev&P&O);pose proof P as(Ev&Cc&_);rewrite Cc0 in Cc;injection Cc as<-.
destruct(Sites _ st _ _ ls rt rec0 ev At(conj eq_refl eq_refl)Entry P O c v m(conj Hc(conj Hv(conj Hm(conj Cc0(conj Sp(conj Fp(conj L1(conj L1' L2)))))))))as(Me&Ew&L3).
assert(L4:w2n v<=w2n c)by lia.
pose proof(YRW root start st _ _ _ _ ls rt At(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
destruct(YcM3 Yn4 guest_sizes_good st _ vs _ ls rt Cs L)as(Gse&Ds).
pose proof(checked_callee _ _ _ _ _ _ Cs Entry)as Qs.
pose proof(EsR root start Es _ _ Rb)as Ese.
pose(RrS:=fun q w=>reached(Yi guestFn_start_child)(set_locals ls(dec_clock st))q w/\reached_av W root start q w).
assert(ClS:YdBc RrS fs_ok)by(apply YdMO;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0S:RrS(Yi guestFn_start_child)(set_locals ls(dec_clock st))).
{ split;[apply reached_root|eapply(YdC3 W);[exact Aa|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wsc]]. }
assert(SubS:forall q w,RrS q w ->reached(Yi guestFn_start_child)(set_locals ls(dec_clock st))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFS:forall q w rc,RrS q w ->YXQ q=true ->excludes_site YDc neutral q=true ->check_live false q=true ->Yqq q ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->Yd8(w2n rc)(globals w) ->Y6l q w)by(intros zq zw zr ZH;exact(YdJz W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
pose proof(YdN1 _ st _ _ _ ls rt Aa Cs(conj eq_refl eq_refl)Entry(proj2 neutral_cm)Wsc)as ResLC.
assert(ArenaC:forall q w,reached(Yi guestFn_start_child)(set_locals ls(dec_clock st))(Seq q YmI)w ->exists hp fp sp,YaK w hp fp sp/\Ybz hp fp sp)by(intros q w Rw;exact(Arena q w(Yn _ _ _ _ _ _ Rb Rw))).
destruct(evaluate(Yi guestFn_start_child,_))as[o1 v1]eqn:Run.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc2 Out).
- destruct(negb _)eqn:Sh in E;[injection E as<- _;noc2 Out|];injection E as<- <-.
destruct(marked_start_child_low_R RrS ClS low(Yi guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 m k val base oev ocont rec0 ev c v LowH ResLC ArenaC Cs Qs Ds Gse Ese SubS R0S Me Cm Kd Nz Ew Sc M48 M56 L4 L2 L3(YJK st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Fp Sp L1 L1' Run)as(child&recn&_&_&_&Lw).
exact Lw.
- injection E as<- <-;destruct Out as[D|[D|[(w&D)|(w&D)]]];try discriminate D.
injection D as -> ->.
destruct(marked_start_child_evm_low_R RrS ClS low(Yi guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 w base oev ocont rec0 ev LowH ResLC Cs Qs Ds Gse Ese SubS R0S Me(YJK st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Run)as(_&_&Lw).
exact Lw.
Qed.
Theorem YdN8(x:prog 64*state 64 F):forall ph,reached root start(fst x)(snd x) ->reached_av W root start(fst x)(snd x) ->disp_ok ph(fst x)=true ->dinv(snd x) ->phase_ok ph(snd x) ->forall r t,evaluate x=(r,t) ->continues r ->low_kept low t(snd x).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros ph At Aa K I Ph r t E Cn.
pose proof(YP _ _ C0 _ _ At)as Cs.
assert(DR:forall ph' q u,reached root start q u ->reached_av W root start q u ->disp_ok ph' q=true ->dinv u ->phase_ok ph' u ->forall rr v,evaluate(q,u)=(rr,v) ->continues rr ->dinv v)by(intros ph' q u Rq Raq Kq Iu Pu rr v Ev Cv;exact(YdMj root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(q,u)ph' Rq Raq Kq Iu Pu rr v Ev Cv)).
assert(Desc:forall ph' q u,child_run p st q u ->~YdC0 W p st q u ->disp_ok ph' q=true ->dinv u ->phase_ok ph' u ->forall rr v,evaluate(q,u)=(rr,v) ->continues rr ->low_kept low v u).
{ intros ph' q u Step NE Kq Iu Pu rr v Ev Cv;exact(IH(q,u)(YMs _ _ _ _ Step)ph'(reached_child _ _ _ _ _ _ At Step)(av_child _ _ _ _ _ _ _ Aa Step NE)Kq Iu Pu rr v Ev Cv). }
assert(Callee:forall f l pc ls rt o u,YN p f l ->entry_call st f l pc ls rt ->
(Y7k f=true \/YRb f l=true) ->cm_w f=false ->evaluate(pc,set_locals ls(dec_clock st))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->low_kept low u st).
{ intros f l pc ls rt o u Here Entry Which Ncm Run Out.
assert(Ie:dinv(set_locals ls(dec_clock st)))by(refine(Y7w base oev ocont st _ _ _ I);reflexivity).
destruct Which as[Dp|Nc].
- pose proof(YdMV st f l pc ls rt Cs Entry Dp)as Kb.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
apply(Desc Off _ _ Step(YdMg W _ _ _ _ _ _ Here(Wd f Dp))Kb Ie Logic.I o u Run);destruct Out as[(v& -> &_)|(v& ->)];[right;left;exists v;reflexivity|right;right;exists v;reflexivity].
- assert(N:neutral f=true)by(unfold YRb in Nc;apply Bool.andb_true_iff in Nc as(Xc&_);cbn[excludes_site plain_call]in Xc;apply Bool.andb_true_iff in Xc as(_&Xc);exact Xc).
exact(YdMz p st f l pc ls rt o u At Here Nc Entry I(YdN3 p st f l pc ls rt Aa Cs Here Entry N Ncm)Run). }
destruct ph.
- destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];cbn[disp_ok]in K;try discriminate K.
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as _<-;lsame.
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[val|]eqn:V;[|injection E as<- _;noc Cn].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- _;noc Cn].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
exact(Desc Off _ _(dec_run _ _ _ _ _ _ V S)ltac:(apply YdMf;intros ? ? H;exact H)K ltac:(refine(Y7w base oev ocont st _ _ _ I);reflexivity)Logic.I _ _ B Cn).
+destruct vk;[|discriminate K].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e);[|injection E as<- _;noc Cn];destruct(is_valid_value _ _ _ _);injection E as<- <-;[lsame|noc Cn].
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st ea)as[[[dst]| |]|]eqn:D;try(injection E as<- _;noc Cn);destruct(eval st eb)as[val|]eqn:Vv;try(injection E as<- _;noc Cn).
destruct(mem_stores _ _ _ _)as[m|]eqn:Sm;[injection E as _<-|injection E as<- _;noc Cn].
destruct I as(rec&ev&P&O);pose proof P as(Ev&Cc&Chain&_).
destruct(YcLh st base rec ev(YdBT st base rec ev Chain))as(B&R).
destruct(Yts ev R)as(_&Lo).
intros a La;cbn[memory set_memory];refine(YCn a _ _ _ _ _ _ Sm).
destruct(YdBD ea eb)eqn:G.
*assert(Bl:w2n a<w2n ev)by(pose proof(LowH a La);unfold scratchStart in*;lia).
exact(YdBY st ea eb rec ev dst val a(GlR root start C0 Dr Gs _ _ At)(EsR root start Es _ _ At)G Ev R B D Vv(or_introl Bl)).
*apply Bool.negb_true_iff in K.
exact(proj1 ResLA ea eb st dst val Aa G K D Vv a La).
+apply Bool.andb_true_iff in K as(K1&K2).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
*injection E as<- <-;exact(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply YdMf;intros ? ? H;exact H)K1 I Logic.I _ _ L Cn).
*pose proof(DR Off _ _(reached_child _ _ _ _ _ _ At(seq_left_run p1 p2 st))(av_child _ _ _ _ _ _ _ Aa(seq_left_run p1 p2 st)ltac:(apply YdMf;intros ? ? H;exact H))K1 I Logic.I _ _ L(or_introl eq_refl))as Iu.
exact(YdN6 _ _ _(Desc Off _ _(seq_right_run _ _ _ _ L)ltac:(apply YdMf;intros ? ? H;exact H)K2 Iu Logic.I _ _ E Cn)(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply YdMf;intros ? ? H;exact H)K1 I Logic.I _ _ L(or_introl eq_refl))).
+apply Bool.andb_true_iff in K as(K1&K2).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try(injection E as<- _;noc Cn).
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc Off _ _ Step ltac:(apply YdMf;intros ? ? H;exact H)K1 I Logic.I _ _ E Cn)|exact(Desc Off _ _ Step ltac:(apply YdMf;intros ? ? H;exact H)K2 I Logic.I _ _ E Cn)].
+destruct o as[[d h]|];try discriminate K.
apply Bool.andb_true_iff in K as(K&Kh);apply Bool.andb_true_iff in K as(K&Which);apply Bool.andb_true_iff in K as(K&Ncm);apply Bool.andb_true_iff in K as(Dl&_);apply Bool.negb_true_iff in Ncm.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
assert(Wh:Y7k f=true \/YRb f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o1 u]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc Cn).
*destruct(negb _)eqn:Sh in E;[injection E as<- _;noc Cn|].
apply Bool.negb_false_iff in Sh;apply bool_decide_spec in Sh.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl Sh))))as Lu.
destruct d as[[[]xx]|];cbn[YdMS]in Dl;try discriminate Dl.
-- destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[exact Lu|noc Cn].
-- injection E as<- <-;exact Lu.
*destruct h as[[label[binding hb]]|].
-- destruct(bool_decide(tag=label))eqn:Tag.
++apply bool_decide_spec in Tag;subst label.
cbn in Kh;apply Bool.andb_true_iff in Kh as(Te&Khb);apply bool_decide_spec in Te;subst tag.
destruct(FLOOKUP(eshapes st)evm_tag)as[shape|]eqn:Sh;[|injection E as<- _;noc Cn].
destruct(_&&_)%bool eqn:Ok in E;[|injection E as<- _;noc Cn].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ exn eq_refl)))as Lu.
pose proof(YdN5 _ st f l b ls rt _ u At Aa(conj eq_refl eq_refl)Entry Wh Ncm I Bb(or_intror(ex_intro _ exn eq_refl)))as Iu.
exact(YdN6 _ _ _(Desc Off _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Sh T V)ltac:(apply YdMi)Khb ltac:(refine(Y7w base oev ocont u _ _ _ Iu);reflexivity)Logic.I _ _ E Cn)Lu).
++injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->;cbn in Kh;apply Bool.andb_true_iff in Kh as(Te&_);apply bool_decide_spec in Te;subst label.
rewrite(proj2(bool_decide_spec(evm_tag=evm_tag))eq_refl)in Tag;discriminate Tag.
-- injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->;exact(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ v eq_refl))).
+dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
destruct(bool_decide(x=cmk))eqn:Xc.
*apply bool_decide_spec in Xc;subst x.
apply Bool.andb_true_iff in K as(K&Kq);apply Bool.andb_true_iff in K as(K&Nc);apply Bool.andb_true_iff in K as(K&Na);apply Bool.andb_true_iff in K as(Sh1&Fs);apply bool_decide_spec in Fs;subst f;destruct l;[|discriminate Na];destruct sh;try discriminate Sh1.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc Cn).
-- destruct(_&&_)%bool eqn:Shp;[|injection E as<- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Lu.
pose proof(YdN5 _ st _[]b ls rt _ u At Aa(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(Yb6K st u _ _ b ls rt val Cs scratch_decl Entry Bb)as(Gu&Sp).
destruct I as(rec&ev&P&O);pose proof P as(_&Cc&_).
destruct O as(fp&sp&Fg&Sg&_&Le);rewrite Sp in Sg;injection Sg as ->.
assert(Ph1:phase_ok P1(set_var cmk(ValWord sp)(set_locals(locals st)u))).
{ exists rec,sp;unfold Ya;cbn[set_var set_locals locals globals];rewrite Gu,upd_eq;auto. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
exact(YdN6 _ _ _(Desc P1 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YdMh)Kq ltac:(refine(Y7w base oev ocont u _ _ _ Iu);reflexivity)Ph1 _ _ Tail Cn)Lu).
-- injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->;exact(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_intror(ex_intro _ v eq_refl))).
*apply Bool.andb_true_iff in K as(K&Kq);apply Bool.andb_true_iff in K as(Which&Ncm);apply Bool.negb_true_iff in Ncm.
assert(Wh:Y7k f=true \/YRb f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc Cn).
-- destruct(_&&_)%bool eqn:Shp;[|injection E as<- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Lu.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
pose proof(YdN5 _ st f l b ls rt _ u At Aa(conj eq_refl eq_refl)Entry Wh Ncm I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
exact(YdN6 _ _ _(Desc Off _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YdMh)Kq ltac:(refine(Y7w base oev ocont u _ _ _ Iu);reflexivity)Logic.I _ _ Tail Cn)Lu).
-- injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->;exact(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ v eq_refl))).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval st e);try(injection E as<- _;noc Cn);destruct(_&&_)%bool;injection E as _<-;lsame.
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e);[|injection E as<- _;noc Cn];destruct(_<=?_);injection E as _<-;lsame.
- destruct p;cbn[disp_ok]in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K&Kq);apply Bool.andb_true_iff in K as(K&Nc);apply Bool.andb_true_iff in K as(K&Na);apply Bool.andb_true_iff in K as(Km&Fs);apply bool_decide_spec in Km,Fs;subst m m0;destruct l;[|discriminate Na].
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "frame_mem_mark")[]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc Cn).
+destruct(_&&_)%bool eqn:Shp;[|injection E as<- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Lu.
pose proof(YdN5 _ st _[]b ls rt _ u At Aa(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(Yb6K st u _ _ b ls rt val Cs frame_decl Entry Bb)as(Gu&Fp).
destruct Ph as(rec&c&Hc&Cc&Sp&Le).
destruct I as(rec' &ev&P&O);destruct O as(fp&sp&Fg&_);rewrite Fp in Fg;injection Fg as ->.
destruct launch_keys as(K1&_).
assert(Ph2:phase_ok P2(set_var cmmk(ValWord fp)(set_locals(locals st)u))).
{ exists rec,c,fp;unfold Ya in*;cbn[set_var set_locals locals globals];rewrite Gu,upd_eq,(upd_ne _ _ _ _ K1);auto 7. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
exact(YdN6 _ _ _(Desc P2 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YdMh)Kq ltac:(refine(Y7w base oev ocont u _ _ _ Iu);reflexivity)Ph2 _ _ Tail Cn)Lu).
+injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->;exact(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_intror(ex_intro _ v eq_refl))).
- destruct p;cbn[disp_ok]in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K&Kq);apply Bool.andb_true_iff in K as(K&Nc);apply Bool.andb_true_iff in K as(Km&Fs);apply bool_decide_spec in Km,Fs;subst m m0.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "child_message")l b ls rt)by(exists vs;auto).
pose proof(YdMU st l b ls rt Cs Entry)as Hb.
assert(RCM:Y6l b(set_locals ls(dec_clock st)) /\YdBu low b(set_locals ls(dec_clock st))).
{ destruct Ph as(rec&c&fv&Hc&Hv&Cc&Sp&Fp&Le).
pose proof I as(rec'' &ev'' &P'' &fp'' &sp'' &Fg&Sg&Ord&_);rewrite Fp in Fg;injection Fg as<-;rewrite Sp in Sg;injection Sg as<-.
destruct(ArenaCM _ st l Aa(conj eq_refl eq_refl))as(hp&fp&sp& (_&Fa&_) &Oa).
rewrite Fp in Fa;injection Fa as<-;unfold Ybz in Oa.
split;[exact(YdMb st l b ls rt c fv rec Cs Entry Sp Fp Ord Cc Le)|exact(YdN4 st l b ls rt c fv Cs Entry Sp Fp Ord ltac:(lia))]. }
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc Cn).
+destruct(_&&_)%bool eqn:Shp;[|injection E as<- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(YdMz _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I(proj2 RCM)Bb)as Lu.
pose proof(YdMZ root start base oev ocont C0 Dr Gs Es _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I(proj1 RCM)Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct Ph as(rec&c&fv&Hc&Hv&Cc&Sp&Fp&Le).
destruct I as(rec' &ev&P&O);destruct O as(fp&sp&Fg&Sg&Ord&_);rewrite Fp in Fg;injection Fg as<-;rewrite Sp in Sg;injection Sg as<-.
subst b.
destruct(YQy(set_locals ls(dec_clock st))u fv c val Cs Sp Fp Ord Bb)as(m& -> &Lv&Lm&Gu).
destruct launch_keys as(K1&K2&K3).
assert(Ph3:phase_ok P3(set_var cmv(ValWord m)(set_locals(locals st)u))).
{ assert(N1:strlit "scratch_ptr"<>strlit "cur_cont")by(intro H;inversion H).
assert(N2:strlit "scratch_ptr"<>strlit "frame_mem_ptr")by(intro H;inversion H).
exists rec,c,fv,m;unfold YdMX,Ya in*;cbn[set_var set_locals locals globals];rewrite Gu;cbn[set_locals dec_clock set_clock globals].
split;[rewrite(upd_ne _ _ _ _ K2);exact Hc|split;[rewrite(upd_ne _ _ _ _ K3);exact Hv|split;[apply upd_eq|split;[rewrite(upd_ne _ _ _ _ N1);exact Cc|split;[apply upd_eq|split;[rewrite(upd_ne _ _ _ _ N2);exact Fp|split;[exact Lv|split;[exact Lm|exact Le]]]]]]]]. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
exact(YdN6 _ _ _(Desc P3 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YdMh)Kq ltac:(refine(Y7w base oev ocont u _ _ _ Iu);reflexivity)Ph3 _ _ Tail Cn)Lu).
+injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->;exact(YdMz _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I(proj2 RCM)Bb).
- destruct p;cbn[disp_ok]in K;try discriminate K.
destruct p1;try discriminate K;destruct o as[[d h]|];try discriminate K;destruct d;try discriminate K;destruct h;try discriminate K;destruct p2;try discriminate K.
apply Bool.andb_true_iff in K as(Fs&La);apply bool_decide_spec in Fs;subst m.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ st))as Ac.
pose proof(av_child _ _ _ _ _ _ _ Aa(seq_left_run _ _ st)ltac:(apply YdMf;intros ? ? H;exact H))as Aac.
destruct(evaluate(panLang.Call _ _ l,st))as[o1 u1]eqn:Lc;destruct o1 as[res|].
+injection E as<- <-;exact(YdN7 st l _ u1 Ac Aac La I Ph Lc(or_intror Cn)).
+pose proof(YdN7 st l _ u1 Ac Aac La I Ph Lc(or_introl eq_refl))as Lu.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u1 e);[|injection E as<- _;noc Cn];destruct(_<=?_);injection E as<- <-;[exact Lu|noc Cn].
Qed.
End DispLow.
End QGw.
Module QGB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH QyC.
Import Qaa Qbt Qap Qdu QoZ QoI QqR QyG QEa Qno QbD Qax QAY QEV QEb QE8 Qgp QEm Qcx Qv9 Qdr QcA ProtectedGlobal QA2 Qay QA5 Qfb QEW QGv Qkw Qao Qsc Qkp Qss Qco QkV Qmz Qc7 QlP Qut Qab QGQ LowCells QGU QGV QGw Qau.
Import Parameters.
Import alignment.
Import Qq3 QH3 QsF Qmv Qix QGU QGV Qax.
Section LoopLow.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=Yh.
Hypothesis Ms:mapped start.
Hypothesis Qr:Ypt root=true.
Hypothesis Dr:decls_good Yn4 root=true.
Hypothesis Gs:Ysd Yn4 start.
Hypothesis Es:YKN start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y7k g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaG(w_call W)Yl4)(functions guestAst)=true.
Hypothesis ResA:YdC8 W root start.
Hypothesis MSum:YdJy W root start.
Hypothesis ResLA:YdC6 W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->YN p g args ->entry_call s g args q ls rt ->forall a,low a ->Ye0 q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->YN p(strlit "child_message")args ->exists hp fp sp,YaK s hp fp sp/\Ybz hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q YmI)u ->exists hp fp sp,YaK u hp fp sp/\Ybz hp fp sp.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc ls sh ->Ywi s base oev ocont rec ev ->Yd8(w2n rec)(globals s) ->forall c v m,YdMX s rec c v m ->YdMY(set_locals ls(dec_clock s))m v.
Local Opaque YdMk YdMm rf_fin.
Lemma YdN9(y u:state 64 F)rec ev:reached root start rf_pop y ->reached_av W root start rf_pop y ->Ywi y base oev ocont rec ev ->Yd8(w2n rec)(globals y) ->rec<>base ->evaluate(rf_pop,y)=(None,u) ->low_kept low u y.
Proof.
intros R Ra P O NotBase E;destruct rf_checks as(_&_&_&_&Fh&Dh&Xh&_&_&_&_&_&Sh0&Lh).
unfold rf_pop in E,R,Ra.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ y))as[o z]eqn:B;injection E as -> <-.
set(y0:=set_locals(locals y|+ (strlit "err2",ValWord(n2w 0)))y)in B.
assert(R0:reached root start(panLang.Call(Some(None,Some(evm_tag,(strlit "err2",YdMp "err2"))))(strlit "finish_child")[])y0)by(eapply reached_child;[exact R|exact(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S)]).
pose proof(YP _ _ C0 _ _ R0)as Cy0.
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S))as R0a;specialize(R0a ltac:(wstep Wl)).
rewrite evaluate_eqn in B;cbn[evaluate_body extra.OPT_MMAP]in B.
destruct(lookup_code(code y0)(strlit "finish_child")[])as[[b[ls rt]]|]eqn:L;[|discriminate B].
destruct(clock y0=?0)eqn:Ck;[discriminate B|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in B.
assert(Entry:entry_call y0(strlit "finish_child")[]b ls rt)by(exists[];auto).
assert(Eb:b=Yi guestFn_finish_child).
{ unfold lookup_code in L;rewrite Cy0,YdMw in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
subst b.
pose proof(YRW root start y0 _ _[]_ ls rt R0(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
pose proof(path_mapped _ _ _ _ Ms Rb)as Me.
destruct(YcM3 Yn4 guest_sizes_good y0 _[]_ ls rt Cy0 L)as(Gf&Df).
pose proof(checked_callee _ _ _ _ _ _ Cy0 Entry)as Qf.
pose proof(EsR root start Es _ _ Rb)as Ef.
assert(Wfc:W(strlit "finish_child")=false)by(destruct(W(strlit "finish_child"))eqn:Wf;[pose proof(Wl _ Wf)as Hl;vm_compute in Hl;discriminate Hl|reflexivity]).
pose(RrF:=fun q w=>reached(Yi guestFn_finish_child)(set_locals ls(dec_clock y0))q w/\reached_av W root start q w).
assert(ClF:YdBc RrF fs_ok)by(apply YdMO;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0F:RrF(Yi guestFn_finish_child)(set_locals ls(dec_clock y0))).
{ split;[apply reached_root|eapply(YdC3 W);[exact R0a|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wfc]]. }
assert(SubF:forall q w,RrF q w ->reached(Yi guestFn_finish_child)(set_locals ls(dec_clock y0))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFF:forall q w rc,RrF q w ->YXQ q=true ->excludes_site YDc neutral q=true ->check_live false q=true ->Yqq q ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->Yd8(w2n rc)(globals w) ->Y6l q w)by(intros zq zw zr ZH;exact(YdJz W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
pose proof(YdN1 root start low W ResLA LSum _ y0 _[]_ ls rt R0a Cy0(conj eq_refl eq_refl)Entry ltac:(vm_compute;reflexivity)Wfc)as ResLF.
assert(Pe:Ywi(set_locals ls(dec_clock y0))base oev ocont rec ev)by(refine(YJK y _ _ _ _ _ _ _ _ P);reflexivity).
assert(Oe:Yd8(w2n rec)(globals(set_locals ls(dec_clock y0))))by exact O.
destruct(evaluate(Yi guestFn_finish_child,_))as[o1 z1]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try discriminate B.
- destruct(negb _)in B;[discriminate B|];injection B as<-.
pose proof(marked_finish_child_low_R RrF ClF low _(set_locals ls(dec_clock y0))_ z1 base oev ocont rec ev val LowH ResLF Cy0 Qf Df Gf Ef SubF R0F Me Pe NotBase Oe ResFF Bb)as Hf.
destruct Hf as(prev&parent&Pz&Oz&_&Lz).
intros a La;exact(Lz a La).
- destruct(bool_decide(tag=evm_tag))eqn:Tag;[apply bool_decide_spec in Tag;subst tag|discriminate B].
destruct(FLOOKUP(eshapes y0)evm_tag)as[shape|]eqn:Shp;[|discriminate B].
destruct(_&&_)%bool eqn:Ok in B;[|discriminate B].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
pose proof(marked_finish_child_evm_low_R RrF ClF low _(set_locals ls(dec_clock y0))_ z1 base oev ocont rec ev exn LowH ResLF Cy0 Qf Df Gf Ef SubF R0F Me Pe Oe NotBase ResFF Bb)as Hf.
destruct Hf as(rec' &ev' &Pz&Oz&Lz).
assert(Rh:reached root start(YdMp "err2")(set_var(strlit "err2")exn(set_locals(locals y0)z1)))by(eapply reached_child;[exact R0|exact(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V)]).
pose proof(av_child W _ _ _ _ _ _ R0a(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V))as Rha;specialize(Rha ltac:(wstep Wl)).
pose proof(YP _ _ C0 _ _ Rh)as Ch.
assert(Xch:excludes_site(w_call cm_w)YdLx(YdMp "err2")=true)by(vm_compute;reflexivity).
pose proof(YdN0 root start low W ResLA LSum _ _ Rha Ch Xch)as ResLH.
assert(Ih:YHx base oev ocont(set_var(strlit "err2")exn(set_locals(locals y0)z1))).
{ exists rec',ev';split;[refine(YJK z1 _ _ _ _ _ _ _ _ Pz);reflexivity|exact Oz]. }
pose proof(YdBv low LowH(YdMp "err2")_ _ z(YdMp "err2")None base oev ocont rec' ev' Ch(Y19 root start _ _ C0 Qr Rh)(reached_root _ _)Fh Dh Xh(GlR root start C0 Dr Gs _ _ Rh)(EsR root start Es _ _ Rh)(YJK z1(set_var(strlit "err2")exn(set_locals(locals y0)z1))_ _ _ _ _ eq_refl eq_refl Pz)ResLH B)as Lh2.
intros a La;exact(eq_trans(Lh2 a La)(Lz a La)).
Qed.
Lemma YdNA(s u:state 64 F):reached root start YdMk s ->reached_av W root start YdMk s ->YHx base oev ocont s ->evaluate(YdMk,s)=(None,u) ->low_kept low u s.
Proof.
intros R Ra I E;destruct run_frames_shape as(_&Hl&Hf).
destruct rf_checks as(Kd&Ne&Nh&Kgo&Fh&Dh&Xh&Fe&De&Xe&Se&Le&Sh0&Lh).
rewrite Hl in E,R,Ra.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(Seq YdMm rf_fin,_))as[o u1]eqn:B;injection E as -> <-.
set(s1:=set_locals(locals s|+ (strlit "done",ValWord(n2w 0)))s)in B.
assert(R1:reached root start(Seq YdMm rf_fin)s1)by(eapply reached_child;[exact R|exact(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S))as R1a;specialize(R1a ltac:(wstep Wl)).
assert(I1:YHx base oev ocont s1)by(refine(Y7w base oev ocont s _ _ _ I);reflexivity).
pose proof(YJS _ _ _ _ _ B)as H;destruct H as[(r' &Er&_)|(y1&A1&B2)];[discriminate Er|].
assert(Rd:reached root start YdMm s1)by(eapply reached_child;[exact R1|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_left_run _ _ _))as Rda;specialize(Rda ltac:(wstep Wl)).
pose proof(YdMj root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(YdMm,s1)Off Rd Rda Kd I1 Logic.I None y1 A1(or_introl eq_refl))as Iy1.
pose proof(YdN8 root start base oev ocont low LowH C0 Dr Gs Es LowH8 W Wn Wd Wfs Wsc Tab ResA MSum ResLA LSum ArenaCM Arena Sites(YdMm,s1)Off Rd Rda Kd I1 Logic.I None y1 A1(or_introl eq_refl))as Ly1.
assert(Rf:reached root start rf_fin y1)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ A1)]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_right_run _ _ _ _ A1))as Rfa;specialize(Rfa ltac:(wstep Wl)).
assert(Fin:low_kept low u1 y1).
{ rewrite Hf in B2,Rf,Rfa.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2.
destruct(eval y1 _)as[[[w]| | ]|]eqn:G;try discriminate B2.
lazymatch type of Rf with reached _ _(If ?g ?a ?b)_=>pose proof(branch_run g a b _ _ G)as Step end.
destruct(negb _)eqn:Z.
- pose proof(reached_child _ _ _ _ _ _ Rf Step)as Rb.
pose proof(av_child W _ _ _ _ _ _ Rfa Step)as Rba;specialize(Rba ltac:(wstep Wl)).
pose proof(YJS _ _ _ _ _ B2)as H;destruct H as[(r' &Er&Sk)|(y1' &Sk&B3)].
{ rewrite evaluate_eqn in Sk;discriminate Sk. }
rewrite evaluate_eqn in Sk;cbn[evaluate_body]in Sk;injection Sk as<-.
assert(Rb2:reached root start(Seq YdMo(If YdMn YdMq rf_pop))y1)by(eapply reached_child;[exact Rb|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]).
assert(Rb2a:reached_av W root start(Seq YdMo(If YdMn YdMq rf_pop))y1)by(apply(av_child W _ _ _ _ _ _ Rba);[apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
pose proof(YJS _ _ _ _ _ B3)as H;destruct H as[(r' &Er&_)|(y2&A2&B4)];[discriminate Er|].
assert(Re:reached root start YdMo y1)by(eapply reached_child;[exact Rb2|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_left_run _ _ _))as Rea;specialize(Rea ltac:(wstep Wl)).
pose proof(YP _ _ C0 _ _ Re)as Ce.
assert(Xce:excludes_site(w_call cm_w)YdLx YdMo=true)by(vm_compute;reflexivity).
pose proof(YdN0 root start low W ResLA LSum _ _ Rea Ce Xce)as ResLE.
destruct Iy1 as(rec1&ev1&P1&O1).
pose proof(YdBv low LowH YdMo y1 y1 y2 YdMo None base oev ocont rec1 ev1 Ce(Y19 root start _ _ C0 Qr Re)(reached_root _ _)Fe De Xe(GlR root start C0 Dr Gs _ _ Re)(EsR root start Es _ _ Re)P1 ResLE A2)as Ly2.
pose proof(YdMt root start base oev ocont C0 Qr Dr Gs Es W Wn Tab ResA MSum _ _ _ None Re Rea Xce Fe De Xe Se Le(YdMu _ _ None None eq_refl(fun _ _=>eq_refl))(ex_intro _ rec1(ex_intro _ ev1(conj P1 O1)))A2 Logic.I)as Iy2.
assert(Rx:reached root start(If YdMn YdMq rf_pop)y2)by(eapply reached_child;[exact Rb2|exact(seq_right_run _ _ _ _ A2)]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_right_run _ _ _ _ A2))as Rxa;specialize(Rxa ltac:(wstep Wl)).
destruct Iy2 as(rec&ev&P2&O2).
pose proof P2 as(Ev2&Cc2&Ch2&B0&_).
rewrite evaluate_eqn in B4;cbn[evaluate_body]in B4.
destruct(eval y2 YdMn)as[[[w2]| | ]|]eqn:G2;try discriminate B4.
pose proof(branch_run _ YdMq rf_pop _ _ G2)as Step2.
unfold YdMn in G2;destruct(cmp_eval _ _ _ _ _ G2)as(k&z0&Lk&Z0&Wv).
cbn[eval]in Z0;injection Z0 as<-.
destruct(YX9 _ _ _ _(YcLo y2 _ _(n2w 16)Cc2)Lk)as(k' &Ek&Kc);injection Ek as<-.
injection Wv as Wv.
destruct(negb(bool_decide(w2=n2w 0)))eqn:Z2.
+unfold YdMq in B4.
pose proof(YJS _ _ _ _ _ B4)as H;destruct H as[(r' &Er&_)|(z1&X1&B5)];[discriminate Er|].
pose proof(YJS _ _ _ _ _ B5)as H;destruct H as[(r' &Er&_)|(z2&X2&X3)];[discriminate Er|].
destruct(YcLb _ _ _ _ X1)as(v1&_& ->);destruct(YcLb _ _ _ _ X2)as(v2&_& ->).
rewrite evaluate_eqn in X3;cbn[evaluate_body eval]in X3;destruct(is_valid_value _ _ _ _);[injection X3 as<-|discriminate X3].
intros a La;exact(Ly2 a La).
+pose proof(reached_child _ _ _ _ _ _ Rx Step2)as Rp.
pose proof(av_child W _ _ _ _ _ _ Rxa Step2)as Rpa;specialize(Rpa ltac:(wstep Wl)).
assert(NB:rec<>base).
{ intros ->;pose proof(YdMs y2 base base ev(YdBT y2 base base ev Ch2))as K16.
unfold Yj in K16;rewrite Kc in K16;injection K16 as ->.
cbn[word_cmp]in Wv.
assert(Bt:bool_decide(@eq(word 64)(n2w 0)(n2w 0))=true)by(apply bool_decide_spec;reflexivity).
rewrite Bt in Wv;subst w2.
assert(Bt1:bool_decide(@eq(word 64)(n2w 1)(n2w 0))=false)by(apply Bool.not_true_iff_false;intro H;apply bool_decide_spec in H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H).
rewrite Bt1 in Z2;discriminate Z2. }
intros a La;rewrite(YdN9 y2 u1 rec ev Rp Rpa P2 O2 NB B4 a La);exact(Ly2 a La).
- rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;injection B2 as<-;intros a La;reflexivity. }
intros a La;change(memory u1 a=memory s a);rewrite(Fin a La);exact(Ly1 a La).
Qed.
Theorem YdNB(x:prog 64*state 64 F):fst x=While YdMl YdMk ->reached root start(fst x)(snd x) ->reached_av W root start(fst x)(snd x) ->YHx base oev ocont(snd x) ->(exists w,FLOOKUP(locals(snd x))go_key=Some(ValWord w) /\ w<>n2w 0) ->forall t,evaluate x=(None,t) ->low_kept low t(snd x).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros ->R Ra I(w&Gw&Nz)t E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
unfold YdMl at 1 in E;cbn[eval]in E;unfold go_key in Gw;rewrite Gw in E;cbn in E.
assert(Bw:bool_decide(w=n2w 0)=false)by(apply Bool.not_true_iff_false;intro H;apply bool_decide_spec in H;contradiction).
rewrite Bw in E;cbn[negb]in E.
assert(G:eval st YdMl=Some(ValWord(n2w 1))).
{ unfold YdMl;cbn[eval];rewrite Gw;cbn;rewrite Bw;reflexivity. }
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
destruct(evaluate(YdMk,dec_clock st))as[o u]eqn:B.
assert(N1:n2w 1<>(n2w 0:word 64))by(intro H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H).
assert(Rb:reached root start YdMk(dec_clock st))by(eapply reached_child;[exact R|exact(while_body_run _ _ _ _ G N1 C)]).
pose proof(av_child W _ _ _ _ _ _ Ra(while_body_run _ _ _ _ G N1 C))as Rba;specialize(Rba ltac:(wstep Wl)).
pose proof(YdMr(YdMk,dec_clock st)rf_loop_no_bc o u B)as(NB&NC).
destruct o as[res|].
- destruct res;try contradiction;discriminate E.
- assert(Iu0:YHx base oev ocont(dec_clock st))by(refine(Y7w base oev ocont st _ _ _ I);reflexivity).
pose proof(YdNA _ u Rb Rba Iu0 B)as Lu.
destruct(YdMy root start base oev ocont C0 Ms Qr Dr Gs Es W Wn Wd Wfs Wsc Wl Tab ResA MSum Sites _ u Rb Rba Iu0 B)as[(Iu&Gu)|(Ev&Cc&Gu)].
+assert(Gu':FLOOKUP(locals u)go_key=Some(ValWord w))by(rewrite Gu;exact Gw).
pose proof(av_child W _ _ _ _ _ _ Ra(while_next_run _ _ _ _ _ _ G N1 C B(or_introl eq_refl)))as Rna;specialize(Rna ltac:(wstep Wl)).
pose proof(IH(While YdMl YdMk,u)(YMs _ _ _ _(while_next_run _ _ _ _ _ _ G N1 C B(or_introl eq_refl)))eq_refl(reached_child _ _ _ _ _ _ R(while_next_run _ _ _ _ _ _ G N1 C B(or_introl eq_refl)))Rna Iu(ex_intro _ w(conj Gu' Nz))t E)as Lt.
intros a La;rewrite(Lt a La);exact(Lu a La).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
unfold YdMl at 1 in E;cbn[eval]in E;unfold go_key in Gu;rewrite Gu in E;cbn in E.
injection E as<-;exact Lu.
Qed.
End LoopLow.
End QGB.
Module QFU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO Qpx Qa2 Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH.
Import Qaa Qbt Qap Qdu QoZ QoI QqR QyG QEa QbD Qax QAY QEV QEb QE8 Qgp QEm Qcx Qv9 Qdr QcA ProtectedGlobal QA2 Qay QA5 Qfb QEW QGv Qkw Qao Qsc Qkp Qss Qco QkV Qmz Qc7 QlP Qut Qab QGQ LowCells QGU QGV QGw Qau QGB QyC QiZ Qby Qno QkY.
Import Parameters.
 
Definition YdNC:=match Yi guestFn_process_message with
Seq _(Seq _(Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ c))))=>c|_=>panLang.Skip end.
Definition YdND:=match Yi guestFn_process_message with Seq g _=>g|_=>panLang.Skip end.
Definition YdNE:=match YdNC with Seq _(Seq d _)=>d|_=>panLang.Skip end.
Definition YdNF:=match YdNC with Seq _(Seq _(Seq _ r))=>r|_=>panLang.Skip end.
Definition pm_try:=match YdNE with If _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _ t)))_=>t|_=>panLang.Skip end.
Definition YdNG:=match pm_try with panLang.Call(Some(_,Some(_,(_,h))))_ _=>h|_=>panLang.Skip end.
Definition YdNH:=match YdNG with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition YdNI:=match YdNG with Seq _ b=>b|_=>panLang.Skip end.
Definition ldl(k:string)(o:N):exp 64:=panLang.Load One(increment(strlit k)(n2w o)).
Definition pcall(f:string)(args:list(exp 64)):prog 64:=panLang.Call(Some(None,None))(strlit f)args.
Example pm_shape:Yi guestFn_process_message=Seq YdND(Seq panLang.Skip(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YdNC)))) /\
YdNC=Seq panLang.Skip(Seq YdNE(Seq panLang.Skip YdNF)) /\
YdNE=If(panLang.Cmp Equal(ldl "msg" 128)(panLang.Const(n2w 0)))(DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[]
(Dec(strlit "prep_reservoir")One(ldl "msg" 48)(Dec(strlit "perr")One(panLang.Const(n2w 0))pm_try)))panLang.Skip/\
pm_try=panLang.Call(Some(None,Some(evm_tag,(strlit "perr",YdNG))))(strlit "depth0_prepare")[] /\
YdNG=Seq(If(panLang.Cmp Equal(Var Local(strlit "perr"))(panLang.Const(n2w 1)))YdNH panLang.Skip)YdNI/\
YdNI=Seq(pcall "state_restore"[Var Local(strlit "prep_snapshot")])(Seq(panLang.Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir")))
(Seq(panLang.Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 200)])(panLang.Const(n2w 0)))(Seq(pcall "refill_frame_state_gas" [])
(Seq(pcall "frame_halt"[Var Local(strlit "perr")])(Seq(Assign Global(strlit "ev")(Var Local(strlit "parent")))
(Seq(Assign Global(strlit "cur_cont")(Var Local(strlit "parent_cont")))(panLang.Return(Var Local(strlit "child"))))))))) /\
YdNF=DecCall(strlit "snapshot")One(strlit "state_snapshot")[](Seq(panLang.Store(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 24)])(Var Local(strlit "snapshot")))
(Seq(pcall "frame_start" [])(Seq(pcall "run_frames" [])(panLang.Return(Var Local(strlit "child")))))).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example pm_checks:YRb(strlit "state_snapshot")[]=true/\YRb(strlit "depth0_prepare")[]=true/\
YRb(strlit "state_restore")[Var Local(strlit "prep_snapshot")]=true/\YRb(strlit "refill_frame_state_gas")[]=true/\
YRb(strlit "frame_halt")[Var Local(strlit "perr")]=true/\YRb(strlit "frame_start")[]=true/\
no_return YdND=true/\no_return YdNH=true/\no_return(While YdMl YdMk)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example pm_guard_shape:YdND=If(panLang.Cmp Lower(panLang.Const(n2w 1024))(ldl "msg" 128))(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip.
Proof. vm_compute;reflexivity. Qed.
Lemma YdNJ {F}(s:state 64 F)b r ev:framed_chain s b r ev ->r=b ->marked_chain s b r ev.
Proof.
intros Ch;pose proof(YdMs s b r ev Ch)as K0.
destruct Ch as[ev' B R K|r e pa pr kd B R P V K Nz Gap Tl];intros Eq;[exact(marked_base s b ev' B R K)|].
exfalso;subst r;rewrite K0 in K;injection K as<-;apply Nz;reflexivity.
Qed.
Lemma YdNK {F}(s:state 64 F)b ev:framed_chain s b b ev ->marked_chain s b b ev.
Proof. intros Ch;exact(YdNJ s b b ev Ch eq_refl). Qed.
Fixpoint ends_out(p:prog 64):bool:=match p with Seq _ b=>ends_out b|panLang.Return _|Raise _ _=>true|_=>false end.
Lemma YdNL {F} p(s t:state 64 F):ends_out p=true ->evaluate(p,s)<>(None,t).
Proof.
revert s t;induction p;intros s0 t0 K E;cbn[ends_out]in K;try discriminate K.
- destruct(YJS _ _ _ _ _ E)as[(r' &D&_)|(u&_&E2)];[discriminate D|exact(IHp2 _ _ K E2)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Example pm_ends:ends_out YdNH=true/\ends_out YdNI=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Qq3 QH3 QsF Qmv Qix QGw QGB Qax.
Section PM.
Context {F:Type}(root:prog 64)(start:state 64 F)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=Yh.
Hypothesis Ms:mapped start.
Hypothesis Qr:Ypt root=true.
Hypothesis Dr:decls_good Yn4 root=true.
Hypothesis Gs:Ysd Yn4 start.
Hypothesis Es:YKN start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y7k g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaG(w_call W)Yl4)(functions guestAst)=true.
Hypothesis ResA:YdC8 W root start.
Hypothesis MSum:YdJy W root start.
Hypothesis ResLA:YdC6 W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->YN p g args ->entry_call s g args q ls rt ->forall a,low a ->Ye0 q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->YN p(strlit "child_message")args ->exists hp fp sp,YaK s hp fp sp/\Ybz hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q YmI)u ->exists hp fp sp,YaK u hp fp sp/\Ybz hp fp sp.
Hypothesis SitesAll:forall base oev ocont p s args pc ls sh rec ev,reached root start p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc ls sh ->Ywi s base oev ocont rec ev ->Yd8(w2n rec)(globals s) ->forall c v m,YdMX s rec c v m ->YdMY(set_locals ls(dec_clock s))m v.
Lemma YdNM base oev ocont p(y:state 64 F)f args pc ls rt o u:reached_av W root start p y ->YN p f args ->YRb f args=true ->cm_w f=false ->entry_call y f args pc ls rt ->YHx base oev ocont y ->evaluate(pc,set_locals ls(dec_clock y))=(o,u) ->
(exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->YHx base oev ocont u/\low_kept low u y.
Proof.
intros Ra Here Ok Ncm Entry I Run Out.
pose proof(Y4V _ _ _ _ _ Ra)as R;pose proof(YP _ _ C0 _ _ R)as C.
assert(N:neutral f=true)by(unfold YRb in Ok;apply Bool.andb_true_iff in Ok as(Xc&_);cbn[excludes_site plain_call]in Xc;apply Bool.andb_true_iff in Xc as(_&Xc);exact Xc).
assert(ResC:Y6l pc(set_locals ls(dec_clock y))).
{ pose proof I as(rec&ev&P&O);pose proof P as(_&Cc&_).
destruct(W f)eqn:Wf.
- exact(YdK0 W root start C0 Wn MSum p y f args pc ls rt rec Ra Wf Here Entry Cc O).
- pose proof Ok as Ok';unfold YRb in Ok';apply Bool.andb_true_iff in Ok' as(Xc&Lc).
exact(YdMP W root start p(plain_call f args)y f args pc ls rt rec C0 Wn Tab ResA MSum Ra Wf N Here(conj eq_refl eq_refl)Entry Xc Lc(YdMW f args)Cc O). }
split.
- exact(YdMZ root start base oev ocont C0 Dr Gs Es p y f args pc ls rt o u R Here Ok Entry I ResC Run Out).
- exact(YdMz root start base oev ocont low LowH C0 Dr Gs Es p y f args pc ls rt o u R Here Ok Entry I(YdN3 root start low W ResLA LSum p y f args pc ls rt Ra C Here Entry N Ncm)Run).
Qed.
Lemma YdNN(y z:state 64 F)f args vs pc ls sh v:extra.OPT_MMAP(eval y)args=Some vs ->lookup_code(code y)f vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->evaluate(panLang.Call(Some(None,None))f args,y)=(None,set_locals(locals y)z) ->clock y<>0/\shape_of v=sh.
Proof.
intros A L B N;rewrite evaluate_eqn in N;cbn[evaluate_body]in N;rewrite A,L in N.
destruct(clock y=?0)eqn:Ck;[discriminate N|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate,B in N.
destruct(negb _)eqn:Sh in N;[discriminate N|];apply Bool.negb_false_iff,bool_decide_spec in Sh;exact(conj Ck Sh).
Qed.
Lemma step_call base oev ocont(y t:state 64 F)f args rest v:reached_av W root start(Seq(panLang.Call(Some(None,None))f args)rest)y ->YRb f args=true ->cm_w f=false ->YHx base oev ocont y ->evaluate(Seq(panLang.Call(Some(None,None))f args)rest,y)=(Some(panSem.Return v),t) ->exists y',YHx base oev ocont y' /\low_kept low y' y/\reached_av W root start rest y' /\evaluate(rest,y')=(Some(panSem.Return v),t).
Proof.
intros R Ok Ncm I E.
pose proof E as E'.
destruct(Yqx _ _ _ _ _ _ E)as(vs&pc&ls&sh&value&u&A&L&Cb&Rest).
pose proof(YdAj _ _ _ _ _ _ _ _ _ _ _ _ E' A L Cb)as N.
destruct(YdNN y u f args vs pc ls sh value A L Cb N)as(Ck&Sh).
assert(Entry:entry_call y f args pc ls sh)by(exists vs;repeat split;assumption).
assert(Rc:reached_av W root start(panLang.Call(Some(None,None))f args)y)by(eapply(av_child W);[exact R|apply seq_left_run|wstep Wl]).
destruct(YdNM base oev ocont _ y f args pc ls sh _ u Rc(conj eq_refl eq_refl)Ok Ncm Entry I Cb(or_introl(ex_intro _ value(conj eq_refl Sh))))as(Iu&Lu).
exists(set_locals(locals y)u);split;[refine(Y7w base oev ocont u _ _ _ Iu);reflexivity|].
split;[intros a La;exact(Lu a La)|split;[eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ N)|wstep Wl]|exact Rest]].
Qed.
Lemma YdNO base oev ocont(y t:state 64 F)e val rest v:reached_av W root start(Seq(panLang.Store e val)rest)y ->mark_store(panLang.Store e val)=false ->YHx base oev ocont y ->evaluate(Seq(panLang.Store e val)rest,y)=(Some(panSem.Return v),t) ->exists y',YHx base oev ocont y' /\low_kept low y' y/\reached_av W root start rest y' /\evaluate(rest,y')=(Some(panSem.Return v),t).
Proof.
intros R K I E.
destruct(YJS _ _ _ _ _ E)as[(r' &Er&S)|(y' &S&Rest)].
{ exfalso;injection Er as<-;rewrite evaluate_eqn in S;cbn[evaluate_body]in S.
repeat match type of S with context[match ?x with _=>_ end]=>destruct x in S end;discriminate S. }
assert(Rs:reached_av W root start(panLang.Store e val)y)by(eapply(av_child W);[exact R|apply seq_left_run|wstep Wl]).
destruct(YcLq _ _ _ _ S)as(dst&w&m&D&Vv&Sm& ->).
destruct I as(rec&ev&P&O);pose proof P as(Ev&Cc&Chain&_).
destruct(YcLh y _ rec ev(YdBT y _ rec ev Chain))as(B&Rr).
destruct(Yts ev Rr)as(_&Lo).
assert(Miss:forall a,(YKl rec ev a \/low a) ->misses_words a dst(flatten w)).
{ intros a Where;destruct(YdBD e val)eqn:G.
- destruct Where as[Cell|La].
+exact(YdBY y e val rec ev dst w a(GlR root start C0 Dr Gs _ _(Y4V _ _ _ _ _ Rs))(EsR root start Es _ _(Y4V _ _ _ _ _ Rs))G Ev Rr B D Vv(YdBX rec ev a B Cell)).
+assert(Bl:w2n a<w2n ev)by(pose proof(LowH a La);unfold scratchStart in*;lia).
exact(YdBY y e val rec ev dst w a(GlR root start C0 Dr Gs _ _(Y4V _ _ _ _ _ Rs))(EsR root start Es _ _(Y4V _ _ _ _ _ Rs))G Ev Rr B D Vv(or_introl Bl)).
- destruct Where as[Cell|La].
+exact(proj1 ResA e val y dst w rec ev Rs G K Ev Cc Rr B D Vv a Cell).
+exact(proj1 ResLA e val y dst w Rs G K D Vv a La). }
exists(set_memory m y);split;[exists rec,ev;split;[|exact O]|split;[|split;[eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ S)|wstep Wl]|exact Rest]]].
- apply(YdBW y _ _ oev ocont rec ev P);[|reflexivity|reflexivity].
intros a Cell;cbn[memory set_memory];exact(YCn a _ _ _ _ _(Miss a(or_introl Cell))Sm).
- intros a La;cbn[memory set_memory];exact(YCn a _ _ _ _ _(Miss a(or_intror La))Sm).
Qed.
Lemma YdNP(y t:state 64 F)k1 e1 k2 e2 e3 r:evaluate(Seq(Assign Global k1 e1)(Seq(Assign Global k2 e2)(panLang.Return e3)),y)=(r,t) ->memory t=memory y.
Proof.
intros E;destruct(YJS _ _ _ _ _ E)as[(r' & -> &A)|(y1&A&E2)].
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;repeat match type of A with context[match ?x with _=>_ end]=>destruct x in A end;injection A as _<-;reflexivity.
- destruct(YcLb _ _ _ _ A)as(v1&_& ->).
destruct(YJS _ _ _ _ _ E2)as[(r' & -> &A2)|(y2&A2&E3)].
+rewrite evaluate_eqn in A2;cbn[evaluate_body]in A2;repeat match type of A2 with context[match ?x with _=>_ end]=>destruct x in A2 end;injection A2 as _<-;reflexivity.
+destruct(YcLb _ _ _ _ A2)as(v2&_& ->).
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;repeat match type of E3 with context[match ?x with _=>_ end]=>destruct x in E3 end;injection E3 as _<-;reflexivity.
Qed.
Lemma YdNQ base oev ocont(y t:state 64 F)x f args q r:reached_av W root start(DecCall x One f args q)y ->YRb f args=true ->cm_w f=false ->YHx base oev ocont y ->evaluate(DecCall x One f args q,y)=(r,t) ->
(r=None \/exists v,r=Some(panSem.Return v)) ->exists y' z,YHx base oev ocont y' /\low_kept low y' y/\reached_av W root start q y' /\evaluate(q,y')=(r,z) /\memory t=memory z/\globals t=globals z.
Proof.
intros R Ok Ncm I E Rr.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;destruct Rr as[D|(w0&D)];discriminate D].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as<- _;destruct Rr as[D|(w0&D)];discriminate D].
destruct(clock y=?0)eqn:Ck;[injection E as<- _;destruct Rr as[D|(w0&D)];discriminate D|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call y f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val| |]|];try(injection E as<- _;destruct Rr as[D|(w0&D)];discriminate D).
destruct(_&&_)%bool eqn:Shp;[|injection E as<- _;destruct Rr as[D|(w0&D)];discriminate D];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[o z]eqn:Tail;injection E as<- <-.
destruct(YdNM base oev ocont _ y f args b ls rt _ u R(conj eq_refl eq_refl)Ok Ncm Entry I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as(Iu&Lu).
exists(set_var x val(set_locals(locals y)u)),z;split;[refine(Y7w base oev ocont u _ _ _ Iu);reflexivity|].
split;[intros a La;exact(Lu a La)|split;[eapply(av_child W);[exact R|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)|apply YdMh]|]].
split;[exact Tail|split;reflexivity].
Qed.
Lemma YdNR:FLOOKUP Yh(strlit "run_frames")=Some([],(Yi guestFn_run_frames,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma rest_low base oev ocont(y t:state 64 F)v:reached_av W root start YdNF y ->YHx base oev ocont y ->evaluate(YdNF,y)=(Some(panSem.Return v),t) ->low_kept low t y.
Proof.
intros R I E;destruct pm_shape as(_&_&_&_&_&_&Hr);destruct pm_checks as(Ns&_&_&_&_&Nfs&_&_&Nw).
rewrite Hr in E,R.
destruct(YdNQ base oev ocont y t _ _ _ _ _ R Ns ltac:(vm_compute;reflexivity)I E(or_intror(ex_intro _ v eq_refl)))as(y1&z&I1&L1&R1&E1&Mt&_).
destruct(YdNO base oev ocont y1 z _ _ _ v R1 eq_refl I1 E1)as(y2&I2&L2&R2&E2).
destruct(step_call base oev ocont y2 z _ _ _ v R2 Nfs ltac:(vm_compute;reflexivity)I2 E2)as(y3&I3&L3&R3&E3).
pose proof E3 as E3'.
destruct(Yqx _ _ _ _ _ _ E3)as(vs&pc&ls&sh&value&u&A&L&Cb&Rest).
pose proof(YdAj _ _ _ _ _ _ _ _ _ _ _ _ E3' A L Cb)as N.
destruct(YdNN y3 u _ _ vs pc ls sh value A L Cb N)as(Ck&_).
cbn[extra.OPT_MMAP]in A;injection A as<-.
assert(Entry:entry_call y3(strlit "run_frames")[]pc ls sh)by(exists[];repeat split;assumption).
assert(Rc:reached_av W root start(pcall "run_frames"[])y3)by(eapply(av_child W);[exact R3|apply seq_left_run|wstep Wl]).
pose proof(YP _ _ C0 _ _(Y4V _ _ _ _ _ R3))as Cy3.
assert(Pc:pc=Yi guestFn_run_frames).
{ unfold lookup_code in L;rewrite Cy3,YdNR in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
subst pc.
pose proof(YRW root start y3 _ _[]_ ls sh(Y4V _ _ _ _ _ Rc)(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
pose proof(av_child W _ _ _ _ _ _ Rc(called_run _ _ _ _ _ _ _ Entry))as Rba;specialize(Rba ltac:(wstep Wl)).
destruct run_frames_shape as(Hb&_&_).
rewrite Hb in Cb,Rb,Rba.
destruct(YdHk _ _ _ _ _ _ _ Cb)as(g&e1&G&Sg&B1& ->).
cbn[eval]in G;injection G as<-.
assert(Re1:reached_av W root start(Seq(While YdMl YdMk)(panLang.Return(panLang.Const(n2w 0))))(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))by(eapply(av_child W);[exact Rba|exact(dec_run(strlit "go")One(panLang.Const(n2w 1))_(set_locals ls(dec_clock y3))(ValWord(n2w 1))eq_refl Sg)|wstep Wl]).
destruct(YJS _ _ _ _ _ B1)as[(r' &Er&Wr)|(wend&Wr&Ret)].
{ exfalso;injection Er as<-;exact(no_return_sound(While YdMl YdMk,_)Nw _ _ Wr value eq_refl). }
assert(Rw:reached_av W root start(While YdMl YdMk)(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))by(eapply(av_child W);[exact Re1|apply seq_left_run|wstep Wl]).
destruct I3 as(rec&ev&P3&O3).
assert(Ie:YHx base oev ocont(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))by(exists rec,ev;split;[refine(YJK y3 _ _ _ _ _ _ _ _ P3);reflexivity|exact O3]).
assert(Go:exists w,FLOOKUP(locals(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))go_key=Some(ValWord w) /\w<>n2w 0).
{ exists(n2w 1);split;[unfold go_key;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity]|].
intro H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H. }
pose proof(YdNB root start base oev ocont low LowH C0 Ms Qr Dr Gs Es LowH8 W Wn Wd Wfs Wsc Wl Tab ResA MSum ResLA LSum ArenaCM Arena(SitesAll base oev ocont)
(While YdMl YdMk,_)eq_refl(Y4V _ _ _ _ _ Rw)Rw Ie Go wend Wr)as Lw.
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;[injection Ret as _<-|discriminate Ret].
rewrite evaluate_eqn in Rest;cbn[evaluate_body eval]in Rest;destruct(FLOOKUP _ _)in Rest;[|discriminate Rest];destruct(_<=?_)in Rest;[injection Rest as _<-|discriminate Rest].
intros a La;rewrite Mt;cbn[memory empty_locals set_locals].
rewrite(Lw a La);cbn[memory set_var set_locals dec_clock set_clock].
transitivity(memory y3 a);[reflexivity|];rewrite(L3 a La),(L2 a La);exact(L1 a La).
Qed.
Lemma if_skip_none(g:exp 64)p(y u:state 64 F):ends_out p=true ->evaluate(If g p panLang.Skip,y)=(None,u) ->u=y.
Proof.
intros K E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval y g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exfalso;exact(YdNL p y u K E)|rewrite evaluate_eqn in E;injection E as<-;reflexivity].
Qed.
Lemma YdNS(g:exp 64)p(y u:state 64 F)v:no_return p=true ->evaluate(If g p panLang.Skip,y)<>(Some(panSem.Return v),u).
Proof.
intros K E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval y g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exact(no_return_sound(p,y)K _ _ E v eq_refl)|rewrite evaluate_eqn in E;discriminate E].
Qed.
Lemma YdNT base oev ocont(y t:state 64 F)v:reached_av W root start YdNG y ->YHx base oev ocont y ->evaluate(YdNG,y)=(Some(panSem.Return v),t) ->low_kept low t y.
Proof.
intros R I E;destruct pm_shape as(_&_&_&_&Hh&Ht&_);destruct pm_checks as(_&_&Nr&Nrf&Nfh&_&_&Np&_).
destruct pm_ends as(Ep&_).
rewrite Hh in E,R.
destruct(YJS _ _ _ _ _ E)as[(r' &Er&A)|(y0&A&E2)].
{ exfalso;injection Er as<-;exact(YdNS _ _ _ _ _ Np A). }
pose proof(if_skip_none _ _ _ _ Ep A)as ->.
assert(Rt:reached_av W root start YdNI y)by(eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ A)|wstep Wl]).
rewrite Ht in E2,Rt.
destruct(step_call base oev ocont y t _ _ _ v Rt Nr ltac:(vm_compute;reflexivity)I E2)as(y1&I1&L1&R1&E3).
destruct(YdNO base oev ocont y1 t _ _ _ v R1 eq_refl I1 E3)as(y2&I2&L2&R2&E4).
destruct(YdNO base oev ocont y2 t _ _ _ v R2 eq_refl I2 E4)as(y3&I3&L3&R3&E5).
destruct(step_call base oev ocont y3 t _ _ _ v R3 Nrf ltac:(vm_compute;reflexivity)I3 E5)as(y4&I4&L4&R4&E6).
destruct(step_call base oev ocont y4 t _ _ _ v R4 Nfh ltac:(vm_compute;reflexivity)I4 E6)as(y5&I5&L5&R5&E7).
pose proof(YdNP _ _ _ _ _ _ _ _ E7)as Mt.
intros a La;rewrite Mt,(L5 a La),(L4 a La),(L3 a La),(L2 a La);exact(L1 a La).
Qed.
Lemma YdNU(x:varname)sh e p(s t:state 64 F)r:evaluate(Dec x sh e p,s)=(r,t) ->r<>Some Error ->exists val u,eval s e=Some val/\sh=shape_of val/\evaluate(p,set_var x val s)=(r,u) /\t=set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[val|];[|intros E;injection E as<- _;intros D;contradiction].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|intros E;injection E as<- _;intros D;contradiction].
destruct(evaluate(p,_))as[o u]eqn:B;intros[= <- <-]_;exists val,u;auto.
Qed.
Definition dlow base oev ocont(r:option(result 64))(u y:state 64 F):=
(r=None ->YHx base oev ocont u/\low_kept low u y) /\(forall v,r=Some(panSem.Return v) ->low_kept low u y).
Lemma YdNV base oev ocont r(u y:state 64 F):r<>None ->(forall v,r<>Some(panSem.Return v)) ->dlow base oev ocont r u y.
Proof. intros A B;split;[intros D;contradiction|intros v D;exfalso;exact(B v D)]. Qed.
Lemma YdNW base oev ocont(y u:state 64 F)r:reached_av W root start pm_try y ->YHx base oev ocont y ->evaluate(pm_try,y)=(r,u) ->dlow base oev ocont r u y.
Proof.
intros R I E;destruct pm_shape as(_&_&_&Htry&Hh&_);destruct pm_checks as(_&Nd&_);destruct pm_ends as(_&Eh).
assert(Ehand:ends_out YdNG=true)by(rewrite Hh;exact Eh).
rewrite Htry in R,E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as<- _;apply YdNV;[discriminate|intros v D;discriminate D]].
destruct(clock y=?0)eqn:Ck;[injection E as<- _;apply YdNV;[discriminate|intros v D;discriminate D]|apply N.eqb_neq in Ck].
rewrite fix_clock_evaluate in E.
assert(Entry:entry_call y(strlit "depth0_prepare")[]b ls rt)by(exists[];repeat split;assumption).
destruct(evaluate(b,_))as[o1 z1]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as<- _;apply YdNV;[discriminate|intros v D;discriminate D]).
- destruct(negb _)eqn:Sh in E;[injection E as<- _;apply YdNV;[discriminate|intros v D;discriminate D]|].
apply Bool.negb_false_iff,bool_decide_spec in Sh;injection E as<- <-.
destruct(YdNM base oev ocont _ y _[]b ls rt _ z1 R(conj eq_refl eq_refl)Nd ltac:(vm_compute;reflexivity)Entry I Bb(or_introl(ex_intro _ val(conj eq_refl Sh))))as(Iz&Lz).
split;[intros _;split;[refine(Y7w base oev ocont z1 _ _ _ Iz);reflexivity|intros a La;exact(Lz a La)]|intros v D;discriminate D].
- destruct(bool_decide(tag=evm_tag))eqn:Tag;[apply bool_decide_spec in Tag;subst tag|injection E as<- _;apply YdNV;[discriminate|intros v D;discriminate D]].
destruct(FLOOKUP(eshapes y)evm_tag)as[shape|]eqn:Sh;[|injection E as<- _;apply YdNV;[discriminate|intros v D;discriminate D]].
destruct(_&&_)%bool eqn:Ok in E;[|injection E as<- _;apply YdNV;[discriminate|intros v D;discriminate D]].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
destruct(YdNM base oev ocont _ y _[]b ls rt _ z1 R(conj eq_refl eq_refl)Nd ltac:(vm_compute;reflexivity)Entry I Bb(or_intror(ex_intro _ exn eq_refl)))as(Iz&Lz).
assert(Rh:reached_av W root start YdNG(set_var(strlit "perr")exn(set_locals(locals y)z1)))by(eapply(av_child W);[exact R|exact(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Sh T V)|wstep Wl]).
assert(Ih:YHx base oev ocont(set_var(strlit "perr")exn(set_locals(locals y)z1)))by(refine(Y7w base oev ocont z1 _ _ _ Iz);reflexivity).
split;[intros ->;exfalso;exact(YdNL _ _ _ Ehand E)|].
intros v ->;intros a La;rewrite(YdNT base oev ocont _ _ v Rh Ih E a La);exact(Lz a La).
Qed.
Lemma YdNX base oev ocont(y u:state 64 F)r:reached_av W root start(DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[](Dec(strlit "prep_reservoir")One(ldl "msg" 48)(Dec(strlit "perr")One(panLang.Const(n2w 0))pm_try)))y ->YHx base oev ocont y ->evaluate(DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[](Dec(strlit "prep_reservoir")One(ldl "msg" 48)(Dec(strlit "perr")One(panLang.Const(n2w 0))pm_try)),y)=(r,u) ->dlow base oev ocont r u y.
Proof.
intros R I E;destruct pm_checks as(Ns&_).
assert(Rok:r=None \/(exists v,r=Some(panSem.Return v)) \/((r<>None) /\forall v,r<>Some(panSem.Return v))).
{ destruct r as[[| | | |v| |]|];try(right;right;split;[discriminate 1|intros v' D;discriminate D]);[right;left;exists v;reflexivity|left;reflexivity]. }
destruct Rok as[Rn|[Rr|(Nn&Nr)]];[| |exact(YdNV _ _ _ r u y Nn Nr)].
all:assert(Rc:r=None \/exists v,r=Some(panSem.Return v))by(first[left;exact Rn|right;exact Rr]).
all:destruct(YdNQ base oev ocont y u _ _ _ _ _ R Ns ltac:(vm_compute;reflexivity)I E Rc)as(y1&z&I1&L1&Rq&Eq&Mu&Gu).
all:assert(NE:r<>Some Error)by(destruct Rc as[->|(v& ->)];discriminate).
all:destruct(YdNU _ _ _ _ _ _ _ Eq NE)as(v1&z1&V1&S1&Eq1&Ez).
all:destruct(YdNU _ _ _ _ _ _ _ Eq1 NE)as(v2&z2&V2&S2&Eq2&Ez1).
all:assert(R2:reached_av W root start pm_try(set_var(strlit "perr")v2(set_var(strlit "prep_reservoir")v1 y1)))by(eapply(av_child W);[eapply(av_child W);[exact Rq|exact(dec_run _ _ _ _ _ _ V1 S1)|wstep Wl]|exact(dec_run _ _ _ _ _ _ V2 S2)|wstep Wl]).
all:assert(I2:YHx base oev ocont(set_var(strlit "perr")v2(set_var(strlit "prep_reservoir")v1 y1)))by(refine(Y7w base oev ocont y1 _ _ _ I1);reflexivity).
all:destruct(YdNW base oev ocont _ _ r R2 I2 Eq2)as(Fn&Fr).
all:split;[intros Dn;destruct(Fn Dn)as(Iz&Lz);split;[refine(Y7w base oev ocont z2 _ _ _ Iz);[rewrite Mu,Ez,Ez1;reflexivity|rewrite Gu,Ez,Ez1;reflexivity]|]
|intros v' Dv;pose proof(Fr v' Dv)as Lz].
all:intros a La;rewrite Mu,Ez,Ez1;cbn[memory set_locals];rewrite(Lz a La);exact(L1 a La).
Qed.
Lemma YdNY base oev ocont(y u:state 64 F)r:reached_av W root start YdNE y ->YHx base oev ocont y ->evaluate(YdNE,y)=(r,u) ->dlow base oev ocont r u y.
Proof.
intros R I E;destruct pm_shape as(_&_&Hd&_).
rewrite Hd in E,R;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval y _)as[[[w]| | ]|]eqn:G;try(injection E as<- _;apply YdNV;[discriminate|intros v D;discriminate D]).
lazymatch type of R with reached_av _ _ _(If ?g ?a ?b)_=>pose proof(branch_run g a b _ _ G)as Step end.
destruct(negb _)eqn:Z.
- pose proof(av_child W _ _ _ _ _ _ R Step)as RS;specialize(RS ltac:(wstep Wl));exact(YdNX base oev ocont y u r RS I E).
- rewrite evaluate_eqn in E;injection E as<- <-;split;[intros _;split;[exact I|intros a _;reflexivity]|intros v D;discriminate D].
Qed.
Import QiW.
Definition YdNZ(s:state 64 F):=mapped s/\exists msg hp fp sp len gas bank oev ocont,Ya s(strlit "msg")msg/\YaK s hp fp sp/\Ybz hp fp sp/\
FLOOKUP(globals s)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord ocont) /\
(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) /\w2n msg+176<=dimword 64/\
Yj s msg 120=panSem.Word len/\Yj s msg 40=panSem.Word gas/\Yj s msg 48=panSem.Word bank/\Ybh s.
Theorem pm_low(s t:state 64 F)v:reached_av W root start(Yi guestFn_process_message)s ->YdNZ s ->evaluate(Yi guestFn_process_message,s)=(Some(panSem.Return v),t) ->low_kept low t s.
Proof.
intros R(Map&msg&hp&fp&sp&len&gas&bank&oev&ocont&Hm&Ap&Oa&Ev&Cc&Place&Room&Len&Gas&Bank&Ew)E.
destruct pm_shape as(Hb&Ha&_);destruct pm_checks as(_&_&_&_&_&_&Ng&_).
rewrite Hb in E,R.
destruct(YJS _ _ _ _ _ E)as[(r' &Er&G)|(g1&G&E1)].
{ exfalso;injection Er as<-;exact(no_return_sound(YdND,s)Ng _ _ G v eq_refl). }
assert(Gg:=G);rewrite pm_guard_shape in G;pose proof(if_skip_none _(Raise evm_tag(panLang.Const(n2w 7)))_ _ eq_refl G)as ->.
assert(R1:reached_av W root start(Seq panLang.Skip(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YdNC))))s)by(eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ Gg)|wstep Wl]).
destruct(YJS _ _ _ _ _ E1)as[(r' &Er&Sk)|(g2&Sk&E2)];[rewrite evaluate_eqn in Sk;discriminate Sk|].
rewrite evaluate_eqn in Sk;injection Sk as<-.
assert(R2:reached_av W root start(Dec(strlit "parent")One(Var Global(strlit "ev"))
(Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YdNC)))s)by(eapply(av_child W);[exact R1|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
destruct(YdNU _ _ _ _ _ _ _ E2 ltac:(discriminate))as(v1&u1&V1&S1&E3& ->).
destruct(YdNU _ _ _ _ _ _ _ E3 ltac:(discriminate))as(v2&u2&V2&S2&E4& ->).
set(s3:=set_var(strlit "parent_cont")v2(set_var(strlit "parent")v1 s))in E4.
assert(R3:reached_av W root start(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YdNC)s3)by(eapply(av_child W);[eapply(av_child W);[exact R2|exact(dec_run _ _ _ _ _ _ V1 S1)|wstep Wl]|exact(dec_run _ _ _ _ _ _ V2 S2)|wstep Wl]).
assert(Hm3:Ya s3(strlit "msg")msg)by(unfold s3;apply YdHl;[apply YdHl;[exact Hm|discriminate]|discriminate]).
assert(Aa:extra.OPT_MMAP(eval s3)[Var Local(strlit "msg");panLang.Const(n2w 0)]=Some[ValWord msg;ValWord(n2w 0)])by(cbn[extra.OPT_MMAP eval];unfold Ya in Hm3;rewrite Hm3;reflexivity).
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;rewrite Aa in E4.
pose proof(YP _ _ C0 _ _(Y4V _ _ _ _ _ R3))as C3.
destruct(lookup_code(code s3)(strlit "frame_open")[ValWord msg;ValWord(n2w 0)])as[[b[ls rt]]|]eqn:L;[|discriminate E4].
destruct(clock s3=?0)eqn:Ck;[discriminate E4|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E4.
assert(Entry:entry_call s3(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]b ls rt)by(exists[ValWord msg;ValWord(n2w 0)];split;[exact Aa|split;assumption]).
unfold lookup_code in L;rewrite C3,Yadf in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
match type of E4 with context[evaluate(?pb,?st)]=>set(fe:=st)in E4;set(fb:=pb)in E4 end.
destruct(evaluate(fb,fe))as[o1 z1]eqn:Bo.
change(evaluate(Yi guestFn_frame_open,fe)=(o1,z1))in Bo.
destruct o1 as[[| | | |cv| |]|];try discriminate E4.
destruct(_&&_)%bool eqn:Shp in E4;[|discriminate E4];apply Bool.andb_true_iff in Shp as[Sa Sb];apply bool_decide_spec in Sa,Sb.
destruct(evaluate(YdNC,_))as[o z]eqn:Ea;injection E4 as -> <-.
assert(Kf:Ya fe(strlit "kind")(n2w 0) /\Ya fe(strlit "msg")msg).
{ split;unfold Ya,fe;cbn[set_locals locals].
- change(FLOOKUP((FEMPTY|+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord(n2w 0)))(strlit "kind")=Some(ValWord(n2w 0)));rewrite !FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP((FEMPTY|+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord(n2w 0)))(strlit "msg")=Some(ValWord msg));rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mf:mapped fe)by exact(path_mapped _ _ _ _ Ms(YRW root start s3 _ _ _ _ _ _(Y4V _ _ _ _ _ R3)(conj eq_refl eq_refl)Entry _ _(reached_root _ _))).
destruct Ap as(Hh&Hf&Hs).
pose proof(YGE fe z1 oev msg fp sp len _ Mf Ev(proj2 Kf)Hf Hs ltac:(unfold Ybz in Oa;lia)Place Room Len Bo)as Fit.
destruct(YcLl fe z1 oev ocont msg fp sp len gas bank _ Mf Ev Cc(proj1 Kf)(proj2 Kf)Hf Hs
ltac:(unfold Ybz in Oa;lia)ltac:(unfold Ybz in Oa;lia)ltac:(unfold Ybz in Oa;lia)Place Room Len Fit Gas Bank Ew Bo)as(child&rec&Ecv&_&Pz).
pose proof(YVm fe z1 oev(n2w 0)msg hp fp sp _ Mf Ew(conj Hh(conj Hf Hs))Oa Place Room
ltac:(unfold Yaa;change(memory fe(msg+n2w 120)%w)with(Yj s msg 120);rewrite Len;exact Fit)Ev(ex_intro _ ocont Cc)(proj1 Kf)(proj2 Kf)Bo)as Hop.
destruct Hop as(_&Lop&_).
destruct(Ybpf fe z1 _(proj1 Mf)Bo)as(_& (rec' &Rc&So)).
pose proof Pz as(Evz&Ccz&Chz&O0z&O8z).
rewrite Ccz in Rc;injection Rc as<-.
set(c0:=set_var(strlit "child")cv(set_locals(locals s3)z1))in Ea.
assert(I0:YHx rec oev ocont c0).
{ exists rec,child;split;[|exact So].
exact(YJK z1 c0 _ _ _ _ _ eq_refl eq_refl(conj Evz(conj Ccz(conj(YdNK z1 rec child Chz)(conj O0z O8z))))). }
assert(L0:low_kept low c0 s).
{ intros a La;change(memory z1 a=memory s a);exact(Lop a(LowH a La)). }
assert(Rc0:reached_av W root start YdNC c0)by(eapply(av_child W);[exact R3|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bo Sa Sb)|wstep Wl]).
rewrite Ha in Ea,Rc0.
destruct(YJS _ _ _ _ _ Ea)as[(r' &Er&Sk)|(c1&Sk&Ea1)];[rewrite evaluate_eqn in Sk;discriminate Sk|].
rewrite evaluate_eqn in Sk;injection Sk as<-.
assert(Rd:reached_av W root start YdNE c0)by(eapply(av_child W);[eapply(av_child W);[exact Rc0|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]|apply seq_left_run|wstep Wl]).
assert(Lz:low_kept low z c0).
{ destruct(YJS _ _ _ _ _ Ea1)as[(r' &Er&D)|(d&D&Ea2)].
- injection Er as<-;exact(proj2(YdNY rec oev ocont c0 z _ Rd I0 D)v eq_refl).
- destruct(proj1(YdNY rec oev ocont c0 d None Rd I0 D)eq_refl)as(Id&Ld).
destruct(YJS _ _ _ _ _ Ea2)as[(r' &Er&Sk)|(d1&Sk&Ea3)];[rewrite evaluate_eqn in Sk;discriminate Sk|].
rewrite evaluate_eqn in Sk;injection Sk as<-.
assert(Rr:reached_av W root start YdNF d)by(eapply(av_child W);[eapply(av_child W);[eapply(av_child W);[exact Rc0|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]|exact(seq_right_run _ _ _ _ D)|wstep Wl]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
intros a La;rewrite(rest_low rec oev ocont d z v Rr Id Ea3 a La);exact(Ld a La). }
intros a La;cbn[memory set_locals];rewrite(Lz a La);exact(L0 a La).
Qed.
End PM.
End QFU.
Module QG4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import Qs0 Qpb QaO Qpx Qa2 Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH.
Import Qaa Qbt Qap Qdu QoZ QoI QqR QyG QEa QbD Qax QAY QEV QEb QE8 Qgp QEm Qcx Qv9 Qdr QcA ProtectedGlobal QA2 Qay QA5 Qfb QEW QGv Qkw Qao Qsc Qkp Qss Qco QkV Qmz Qc7 QlP Qut Qab QGQ LowCells QGU QGV QGw Qau QGB QyC QiZ Qby Qno QkY QFU QFn Qbr.
Import Parameters.
Import Qq3 QH3 QsF Qmv Qix Qkw Qax.
 
Lemma YdNa g:in_wn g=true ->neutral g=true.
Proof.
unfold in_wn;intro H;apply existsb_exists in H as(h&I&E);apply bool_decide_spec in E;subst h.
unfold YdMQ in I;cbn[List.map List.In]in I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I.
Qed.
Lemma YdNb g:Y7k g=true ->in_wn g=false.
Proof.
unfold Y7k;intro H;apply existsb_exists in H as(h&I&E);apply bool_decide_spec in E;subst h.
unfold YdMR in I;cbn[List.map List.In]in I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I.
Qed.
Example in_wn_facts:in_wn(strlit "frame_start")=false/\in_wn(strlit "start_child")=false/\
forallb(YaG(w_call in_wn)Yl4)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
 
Definition YdNc {F}(pc:prog 64)(e:state 64 F):=YdC8 in_wn pc e/\YdJy in_wn pc e.
Definition low_w {F}(pc:prog 64)(e:state 64 F)(a:word 64):=YdC6 in_wn(fun x=>x=a)pc e/\
(forall p s g args q ls rt,reached_av in_wn pc e p s ->in_wn g=true ->cm_w g=false ->YN p g args ->entry_call s g args q ls rt ->Ye0 q(set_locals ls(dec_clock s))a).
 
Definition YdNd {F}(pc:prog 64)(e:state 64 F)(a:word 64):=mapped e/\YKN e/\w2n a+8<=scratchStart/\
YdNc pc e/\low_w pc e a/\
(forall q u,reached pc e(Seq q YmI)u ->exists hp fp sp,YaK u hp fp sp/\Ybz hp fp sp) /\
(forall p s args,reached_av in_wn pc e p s ->YN p(strlit "child_message")args ->exists hp fp sp,YaK s hp fp sp/\Ybz hp fp sp) /\
(forall base oev ocont p s args pc' ls sh rec ev,reached pc e p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc' ls sh ->Ywi s base oev ocont rec ev ->Yd8(w2n rec)(globals s) ->forall c v m,YdMX s rec c v m ->YdMY(set_locals ls(dec_clock s))m v) /\
YdNZ e.
Lemma YdNe:FLOOKUP Yh(strlit "process_message")=Some([(strlit "msg",One)],(Yi guestFn_process_message,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YdNf {F}(st u:state 64 F)args pc ls sh v(a:word 64):code st=Yh ->entry_call st(strlit "process_message")args pc ls sh ->YdNd pc(set_locals ls(dec_clock st))a ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a.
Proof.
intros C Entry(Me&Ee&Low& (Res&MS) & (ResL&LS) &Arena&ArenaCM&Sites&Ready)Run.
destruct in_wn_facts as(Wfs&Wsc&Tab).
pose proof Entry as(vs&_&L&_).
pose proof(YcM3 Yn4 guest_sizes_good st _ vs pc ls sh C L)as(Gl&Dg).
pose proof(checked_callee st _ args pc ls sh C Entry)as Qc.
assert(Pc:pc=Yi guestFn_process_message).
{ unfold lookup_code in L;rewrite C,YdNe in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
subst pc.
assert(LowH:forall x,x=a ->w2n x<scratchStart)by(intros x ->;lia).
assert(LowH8:forall x,x=a ->w2n x+8<=scratchStart)by(intros x ->;exact Low).
exact(pm_low _(set_locals ls(dec_clock st))(fun x=>x=a)LowH C Me Qc Dg Gl Ee LowH8 in_wn YdNa YdNb Wfs Wsc(fun g H=>H)Tab Res MS ResL
ltac:(intros ? ? ? ? ? ? ? A Wg Nc H En x ->;exact(LS _ _ _ _ _ _ _ A Wg Nc H En))ArenaCM Arena Sites _ u v(av_root _ _ _)Ready Run a eq_refl).
Qed.
 
End QG4.
Module QFL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaL QaC QbJ QaY QfN QcX Qgy Qa5 QY.
Import Qaw Qay Qa4 Qc5 QmJ QjL Qhm QZB Qtl QaO QZP Qam Qah QcD Qbr QyE Qe8 Qaa QaN QQ QaK QJ Qfv QzF QbD QcJ QEx Qa0 Qpc QPV QaF1 QaF0 Qad QaF2 QaP QgO QG QMQ QbG Qaj QgM QfZ.
Import SourceSemantics Parameters.
Import alignment.
Import QcH Qac Qaf Qae QsC Qav QaP.
Import ffi.
Import Qfn QaX Qdm QiT QuT QiV QmT Qdg QC0 Qkr QFn Qao.
Open Scope N_scope.
 
Fixpoint lex(ds:list lexical_edge)(p:prog 64):option(prog 64):=match ds with|[]=>Some p|d::r=>match descend d p with Some q=>lex r q|None=>None end end.
Fixpoint mark_paths(mark:prog 64->bool)(p:prog 64):list(list lexical_edge):=
(if mark p then[[]]else[])++match p with|Seq a b=>map(cons seq_first)(mark_paths mark a)++map(cons seq_second)(mark_paths mark b)
|If _ a b=>map(cons conditional_yes)(mark_paths mark a)++map(cons conditional_no)(mark_paths mark b)
|Dec _ _ _ a=>map(cons declaration_tail)(mark_paths mark a)
|DecCall _ _ _ _ a=>map(cons binding_tail)(mark_paths mark a)
|_=>[]end.
Lemma YdNg mark ds:forall p q,lex ds p=Some q ->mark q=true ->List.In ds(mark_paths mark p).
Proof.
induction ds as[|d r IH];intros p q L M.
- injection L as E;subst q;destruct p;cbn[mark_paths];rewrite M;left;reflexivity.
- cbn[lex]in L;destruct(descend d p)as[b|]eqn:D;[|discriminate L].
destruct d,p;cbn[descend]in D;try discriminate D;injection D as<-;cbn[mark_paths];apply in_or_app;right;first[apply in_map;exact(IH _ _ L M)
|apply in_or_app;left;apply in_map;exact(IH _ _ L M)
|apply in_or_app;right;apply in_map;exact(IH _ _ L M)].
Qed.
Section Follow.
Context {F:Type}.
Lemma YdNh ds:forall p(s:state 64 F)q t,follows_route ds p s q t ->lex ds p=Some q.
Proof.
induction ds as[|d r IH];intros p s q t Fo;[destruct Fo as[->_];reflexivity|].
destruct Fo as(b&u&D&_&Rest);cbn[lex];rewrite D;exact(IH _ _ _ _ Rest).
Qed.
Lemma YdNi ds:forall p(s:state 64 F)q t d b u,follows_route ds p s q t ->descend d q=Some b ->child_run q t b u ->follows_route(ds++[d])p s b u.
Proof.
induction ds as[|e r IH];intros p s q t d b u Fo D C.
- destruct Fo as[-> ->];exists b,u;split;[exact D|split;[exact C|split;reflexivity]].
- destruct Fo as(c&v&E&Cv&Rest);exists c,v;split;[exact E|split;[exact Cv|exact(IH _ _ _ _ _ _ _ Rest D C)]].
Qed.
Lemma YdNj root(s:state 64 F)p st:top_reached root s p st ->exists ds,follows_route ds root s p st.
Proof.
induction 1 as[|p q s0 _ IH|p q s0 u _ IH E|g p q s0 w _ IH E|x sh e p s0 val _ IH E Sh|key sh f args q s0 body ls rt val u _ IH En Run S1 S2].
- exists[];split;reflexivity.
- destruct IH as(ds&Fo);exists(ds++[seq_first]);exact(YdNi _ _ _ _ _ seq_first _ _ Fo eq_refl(seq_left_run _ _ _)).
- destruct IH as(ds&Fo);exists(ds++[seq_second]);exact(YdNi _ _ _ _ _ seq_second _ _ Fo eq_refl(seq_right_run _ _ _ _ E)).
- destruct IH as(ds&Fo);pose proof(branch_run g p q s0 w E)as Br.
destruct(negb(bool_decide(w=n2w 0)));[exists(ds++[conditional_yes]);exact(YdNi _ _ _ _ _ conditional_yes _ _ Fo eq_refl Br)|exists(ds++[conditional_no]);exact(YdNi _ _ _ _ _ conditional_no _ _ Fo eq_refl Br)].
- destruct IH as(ds&Fo);exists(ds++[declaration_tail]);exact(YdNi _ _ _ _ _ declaration_tail _ _ Fo eq_refl(dec_run _ _ _ _ _ _ E Sh)).
- destruct IH as(ds&Fo);exists(ds++[binding_tail]);exact(YdNi _ _ _ _ _ binding_tail _ _ Fo eq_refl(continuation_run _ _ _ _ _ _ _ _ _ _ _ En Run S1 S2)).
Qed.
Lemma seq_child(a b c:prog 64)(s u:state 64 F):child_run(Seq a b)s c u ->(c=a/\u=s) \/(c=b/\evaluate(a,s)=(None,u)).
Proof. inversion 1;subst;auto. Qed.
Lemma YdNk g(a b c:prog 64)(s u:state 64 F):child_run(If g a b)s c u ->exists w,eval s g=Some(ValWord w) /\c=(if negb(bool_decide(w=n2w 0))then a else b) /\u=s.
Proof. inversion 1;subst;eauto. Qed.
End Follow.
Definition YdNl(p:prog 64):bool:=match p with|panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "process_create_message")|_=>false end.
Example create_paths:mark_paths YdNl Ybf=[YbRv].
Proof. vm_compute;reflexivity. Qed.
Example route_parts:create_branch<>YJM/\If YLm create_branch YJM<>YkN.
Proof. split;vm_compute;discriminate. Qed.
Theorem YdNm {F}(en st:state 64 F)msg ptr p args:code en=Yh ->Ya en(strlit "msg")msg ->YpF en msg ->Yj en msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->top_reached Ybf en p st ->YN p(strlit "process_create_message")args ->False.
Proof.
intros C Msg Region Cell Low R Here.
destruct(YdNj _ _ _ _ R)as(ds&Fo).
assert(Mk:YdNl p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[YdNl];apply bool_decide_spec;reflexivity. }
pose proof(YdNg _ _ _ _(YdNh _ _ _ _ _ Fo)Mk)as In.
rewrite create_paths in In;destruct In as[<-|[]].
change(follows_route(YoK++[seq_first;conditional_yes;binding_tail;seq_second])Yho en p st)in Fo.
destruct(YGZ _ _ _ _ _ _ Fo)as(b&u&Pre&Rest).
destruct(YPY en u b msg ptr C Msg Region Cell Pre)as(-> &Mu&Cu&_).
destruct Rest as(b1&u1&D1&C1&b2&u2&D2&C2&_).
rewrite(proj2 Yq1)in D1,C1;cbn[descend]in D1;injection D1 as<-.
destruct(seq_child _ _ _ _ _ C1)as[[_ ->]|[E _]];[|exact(proj2 route_parts E)].
cbn[descend]in D2;injection D2 as<-.
destruct(YdNk _ _ _ _ _ _ C2)as(w&G&Br&_).
enough(w=n2w 0)by(subst w;exact(proj1 route_parts Br)).
change(eval u(Cmp Equal YZT(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval u YZT)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YIK u _ 24 v V)as(m&Ptr&Read);unfold Ya in Ptr,Mu;rewrite Mu in Ptr;injection Ptr as<-;rewrite Cu in Read;injection Read as<-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
End QFL.
Module QA9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qcl Qb4 QaK QdM QG Qam Qah.
Import asm.
Import panLang.
Import QcP QgE Qaf QU QgP QaT Qfe Qc5 QaN QcH QlW QcV Qa4 Qdm QaX QaO QY Qa8 Qaw Qa5 Qfn Qau Qad Qhi Qah Qnh QoL Qak QZ Qbb QQ QoV Qbr QbB.
Import Parameters.
Import lemmas.
Import QmT QiV Qdg Qhm Qe8 QuT QrL Qdu Qag QFL QFn Qao.
Open Scope N_scope.
 
Definition YdNn:=call_closure 5000[] [strlit "alloc"].
Definition YdNo f:=existsb(fun g=>bool_decide(g=f))YdNn.
Definition YdNp key:=List.forallb(Qag.entry_ok key YdNo)(functions guestAst)=true.
Example alloc_keys:YdNp(strlit "evm_empty") /\YdNp(strlit "ev") /\YdNp(strlit "cur_cont") /\YdNo(strlit "alloc")=true.
Proof. unfold YdNp;vm_compute;repeat split;reflexivity. Qed.
Lemma Yz9 {F} key(Ok:YdNp key)(s t:state 64 F)q hp fp sp:code s=Yh ->YaK s hp fp sp ->Ybz hp fp sp ->follows_route YoK Yho s q t ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C P O H;rewrite YbS7 in H.
destruct H as(p&a& [= <-] &Skip&b&v& [= <-] &Alloc&c&z& [= <-] &Clear&f&last& [= <-] &Decl&Q&T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbS6 in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);injection Args as<-;unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(?pb,?sb)=(Some(panSem.Return _),_) |- _=>pose proof(Yar key YdNo Ok(pb,sb)C(YAn key YdNo Ok _ _ _ _ _ _ C Enter(proj2(proj2(proj2 alloc_keys))))_ _ Body)as KA;destruct Enter as(vs&A&L&_);injection A as<-;rewrite C in L;destruct(YzZ _ _ _ _(dec_clock s)_ hp fp sp _ C P O L Body)as(-> &Room&New&Order&Mem)end.
change(w2n hp+96<=w2n(Yab hp(n2w 96)))in Room.
unfold YbS5 in Clear;inversion Clear;subst.
assert(Cu:code u=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7)C).
lazymatch goal with E:evaluate(YbS3,?st)=(None,?u) |- _=>assert(AtOut:eval st(loc "out")=Some(ValWord hp))by(unfold loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);pose proof(YPC st u(loc "out")(Const(n2w 96))hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)ltac:(pose proof(w2n_lt(Yab hp(n2w 96)));lia)E)as(Loc&Glob&Clean)end.
unfold YbS4 in Decl;inversion Decl;subst;cbn[set_var set_locals globals];rewrite Glob;exact KA.
Qed.
Definition YdNq(p:prog 64):bool:=match p with panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "process_message")|_=>false end.
Example ordinary_paths:mark_paths YdNq Ybf=[YYV].
Proof. vm_compute;reflexivity. Qed.
Lemma YdNr:FLOOKUP Yh(strlit "process_message")=Some([(strlit "msg",One)],(Yi guestFn_process_message,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YdNs {F}(en st:state 64 F)m ptr hp fp sp p args pc ls sh:code en=Yh ->Ya en(strlit "msg")m ->YaK en hp fp sp ->Ybz hp fp sp ->w2n m+176<=w2n hp ->Yj en m 24=panSem.Word ptr ->top_reached Ybf en p st ->YN p(strlit "process_message")args ->QJ.entry_call st(strlit "process_message")args pc ls sh ->let e:=set_locals ls(dec_clock st)in
pc=Yi guestFn_process_message/\Ya e(strlit "msg")m/\
YaK e(Yab hp(n2w 96))fp sp/\Ybz(Yab hp(n2w 96))fp sp/\
(forall a,w2n a+8<=w2n hp ->memory e a=memory en a) /\
(forall key,YdNp key ->FLOOKUP(globals e)key=FLOOKUP(globals en)key).
Proof.
intros C Msg P O Fit Cell R Here Entry e.
pose proof(YP _ _ C _ _(YdLZ R))as Cs.
destruct(YdNj _ _ _ _ R)as(ds&Fo).
assert(Mk:YdNq p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[YdNq];apply bool_decide_spec;reflexivity. }
pose proof(YdNg _ _ _ _(YdNh _ _ _ _ _ Fo)Mk)as In.
rewrite ordinary_paths in In;destruct In as[<-|[]].
change(follows_route(YoK++[seq_first;conditional_no])Yho en p st)in Fo.
destruct(YGZ _ _ _ _ _ _ Fo)as(b&u&Pre&Rest).
assert(Region:YpF en m)by(exists hp,fp,sp;auto).
destruct(YPY en u b m ptr C Msg Region Cell Pre)as(-> &Mu&Cu&_).
destruct(YK8 en u YdG hp fp sp C P O Pre)as(Pu&Ou&_&Keep).
pose proof(fun key Ok=>Yz9 key Ok en u YdG hp fp sp C P O Pre)as Gk.
destruct Rest as(b1&u1&D1&C1&b2&u2&D2&C2& <- & <-).
rewrite(proj2 Yq1)in D1,C1;cbn[descend]in D1;injection D1 as<-.
destruct(seq_child _ _ _ _ _ C1)as[[_ ->]|[E _]];[|exfalso;exact(proj2 route_parts E)].
cbn[descend]in D2;injection D2 as<-.
destruct(YdNk _ _ _ _ _ _ C2)as(w&_&_& ->).
cbn[YJM YN]in Here;destruct Here as[_<-].
pose proof Entry as(vs&Args&L&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Mu;rewrite Mu in Args;injection Args as<-.
unfold lookup_code in L;rewrite Cs,YdNr in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as Pc Ls _;subst pc ls.
split;[reflexivity|split].
- unfold e,Ya;cbn[locals set_locals].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- split;[exact Pu|split;[exact Ou|split]];[intros a Lo;exact(Keep a Lo)|intros key Ok;exact(Gk key Ok)].
Qed.
Import QFU QqR QbD QY Qab.
Import Parameters.
 
Definition YdNt {F}(en:state 64 F)(m:word 64):=exists len gas bank oev ocont,FLOOKUP(globals en)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ocont) /\Ybh en/\
Yj en m 120=panSem.Word len/\Yj en m 40=panSem.Word gas/\Yj en m 48=panSem.Word bank.
Theorem YdNu {F}(en st:state 64 F)m ptr p args pc ls sh:mapped en ->Ya en(strlit "msg")m ->YpF en m ->Yj en m 24=panSem.Word ptr ->YdNt en m ->top_reached Ybf en p st ->YN p(strlit "process_message")args ->QJ.entry_call st(strlit "process_message")args pc ls sh ->pc=Yi guestFn_process_message/\YdNZ(set_locals ls(dec_clock st)) /\YKN(set_locals ls(dec_clock st)).
Proof.
intros M Msg(hp&fp&sp&P&O&Fit)Cell(len&gas&bank&oev&ocont&Ev&Cc& (w&Em) &Len&Gas&Bank)R Here Entry.
destruct(YdNs en st m ptr hp fp sp p args pc ls sh(proj1 M)Msg P O Fit Cell R Here Entry)as(Pc&Me&Pe&Oe&Keep&Gk).
destruct alloc_keys as(Ke&Kv&Kc&_).
pose proof(w2n_lt hp)as Hl.
assert(Field:forall k,k<=168 ->Yj(set_locals ls(dec_clock st))m k=Yj en m k).
{ intros k Kb;unfold Yj;apply Keep;rewrite Yq by lia;lia. }
pose proof(path_mapped _ _ _ _ M(YdLZ R))as Ms.
split;[exact Pc|split].
- split;[exact Ms|].
exists m,(Yab hp(n2w 96)),fp,sp,len,gas,bank,oev,ocont.
split;[exact Me|split;[exact Pe|split;[|split;[rewrite(Gk _ Kv);exact Ev|split;[rewrite(Gk _ Kc);exact Cc|]]]]].
+exact Oe.
+pose proof Oe as(_&_&Sf&_);destruct O as(_&Hs&_);split;[left;lia|split;[lia|]].
rewrite !Field by lia;split;[exact Len|split;[exact Gas|split;[exact Bank|]]].
exists w;rewrite(Gk _ Ke);exact Em.
- exists(ValWord w);split;[rewrite(Gk _ Ke);exact Em|reflexivity].
Qed.
End QA9.
Module QG2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD.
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
Import Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR.
Import Qaf FrameIterationWork Qba.
Import QyB Qai QxU Qcw Qgw Qax QbE Qxw QiT QFn Qao Qbr QQ Qab Qau.
Import Parameters.
Open Scope N_scope.
 
Definition YdNv(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "frame_open")|_=>false end.
Definition YdNw(p:prog 64):bool:=match p with|Seq q(Seq panLang.Skip(Seq panLang.Skip(DecCall k _ f[]_)))=>bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&negb(YdNv(Seq q panLang.Skip))|_=>false end.
Example open_tables:forallb(YaG YdNv Yl4)(functions guestAst)=true/\
forallb(YaG YdNv Yjn)(functions guestAst)=true/\excludes_site YdNv Yjn Yf3=true/\
forallb(YaG YdNw(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdNx q:YdNw(Seq q YmI)=negb(YdNv(Seq q YmI)).
Proof.
unfold YdNw,YmI,Yawv.
replace(bool_decide(strlit "snapshot"=strlit "snapshot"))with true by(symmetry;apply bool_decide_spec;reflexivity).
replace(bool_decide(strlit "state_snapshot"=strlit "state_snapshot"))with true by(symmetry;apply bool_decide_spec;reflexivity).
destruct q;reflexivity.
Qed.
Theorem YdNy {F}(start e:state 64 F)pc L:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start L ->YC QG.entry_call start L ->reached QG.entry_call start pc e ->excludes_site YdNw(fun _=>true)pc=true ->forall q u,reached pc e(Seq q YmI)u ->L<=clock u ->exists hp fp sp,YaK u hp fp sp/\Ybz hp fp sp.
Proof.
intros M B U P Root X q u Path Low.
destruct open_tables as(T1&T2&T3&T4).
pose proof(YP _ _(proj1 M)_ _ Root)as Ce.
pose proof(YaU YdNw(fun _=>true)T4 pc e _ _ Ce X Path)as Off.
rewrite YdNx in Off;apply Bool.negb_false_iff in Off.
exact(YkO YdNv start u(Seq q YmI)L T1 T2 eq_refl eq_refl T3
ltac:(intro tag;destruct tag;reflexivity)ltac:(intros tag tail;destruct tag;vm_compute;reflexivity)M B U P Off(Yn _ _ _ _ _ _ Root Path)Low).
Qed.
Example process_open_excluded:excludes_site YdNw(fun _=>true)(Yi guestFn_process_message)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdNz {F}(e u:state 64 F)pc q:code e=Yh ->excludes_site YdNw(fun _=>true)pc=true ->reached pc e(Seq q YmI)u ->exists kind args,q=panLang.Call kind(strlit "frame_open")args.
Proof.
intros Ce X Path;destruct open_tables as(_&_&_&T4).
pose proof(YaU YdNw(fun _=>true)T4 pc e _ _ Ce X Path)as Off.
rewrite YdNx in Off;apply Bool.negb_false_iff in Off.
destruct q;try discriminate Off;cbn[YdNv]in Off;apply bool_decide_spec in Off;subst;eauto.
Qed.
End QG2.
Module QAB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD.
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
Import Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR.
Import Qaf FrameIterationWork Qba.
Import QyB Qai QxU Qcw Qgw Qax QbE Qxw QiT QFn Qao Qbr QQ Qab Qau.
Import Parameters.
Open Scope N_scope.
 
Definition YdO0(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example cm_call_tables:forallb(YaG YdO0 Yl4)(functions guestAst)=true/\
forallb(YaG YdO0 Yjn)(functions guestAst)=true/\excludes_site YdO0 Yjn Yf3=true/\
YdO0 QG.entry_call=false/\YdO0(Seq Yf3 YnL)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdO1 {F}(start e:state 64 F)pc L p s args:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start L ->YC QG.entry_call start L ->reached QG.entry_call start pc e ->reached pc e p s ->YN p(strlit "child_message")args ->L<=clock s ->exists hp fp sp,YaK s hp fp sp/\Ybz hp fp sp.
Proof.
intros M B U P Root Path Here Low.
destruct cm_call_tables as(T1&T2&T3&T4&T5).
assert(Obs:YdO0 p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[YdO0];apply bool_decide_spec;reflexivity. }
exact(YkO YdO0 start s p L T1 T2 T4 T5 T3
ltac:(intro tag;destruct tag;vm_compute;reflexivity)ltac:(intros tag tail;destruct tag;reflexivity)M B U P Obs(Yn _ _ _ _ _ _ Root Path)Low).
Qed.
End QAB.
Module QG5.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QJ QfZ.
Open Scope N_scope.
Local Opaque evaluate.
 
Local Ltac resume_entry H:=destruct H as(vs&Args&Lookup&Nonzero);rewrite Args,Lookup, (proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
Lemma YdO2 {F} x p(s:state 64 F)q u:x=TimeOut \/x=Error ->child_run p s q u ->fst(evaluate(q,u))=Some x ->fst(evaluate(p,s))=Some x.
Proof.
intros X Edge T;destruct X as[->| ->];(destruct Edge;rewrite(evaluate_eqn _);cbn[evaluate_body];try rewrite fix_clock_evaluate;
[rewrite H,(proj2(bool_decide_spec _)H0);change(set_var x val s)with(set_locals(locals s|+ (x,val))s)in T;destruct(evaluate(p,set_locals(locals s|+ (x,val))s));exact T|destruct(evaluate(p,s))as[[res|]next];cbn[fst]in T|-*;[exact T|discriminate T]
|rewrite H;exact T|rewrite H;cbn[ValWord];destruct(negb _);exact T|resume_entry H;destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];cbn[fst]in T;[|discriminate T];injection T as ->;destruct kind as[[[[k name]|]handler]|];reflexivity|resume_entry H;destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];cbn[fst]in T;[|discriminate T];injection T as ->;reflexivity|rewrite H;cbn[ValWord];assert(Nonzero:bool_decide(w=n2w 0)=false);
[destruct(bool_decide _)eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]|];rewrite Nonzero,(proj2(N.eqb_neq _ _)H1);cbn[negb];destruct(evaluate(p,dec_clock s))as[[res|]next];cbn[fst]in T;[|discriminate T];injection T as ->;reflexivity|rewrite H;cbn[ValWord];assert(Nonzero:bool_decide(w=n2w 0)=false);
[destruct(bool_decide _)eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]|];rewrite Nonzero,(proj2(N.eqb_neq _ _)H1);cbn[negb];rewrite H2;destruct H3 as[->| ->];exact T|resume_entry H;rewrite H0;rewrite(proj2(bool_decide_spec _)eq_refl),H1;rewrite(proj2(bool_decide_spec _)H2),H3;exact T|resume_entry H;rewrite H0;rewrite(proj2(bool_decide_spec _)H1),(proj2(bool_decide_spec _)H2);destruct(evaluate(q,_))eqn:E;cbn[fst]in T|-*;exact T]).
Qed.
Theorem YdO3 {F} x root(start:state 64 F)p s:x=TimeOut \/x=Error ->reached root start p s ->fst(evaluate(p,s))=Some x ->fst(evaluate(root,start))=Some x.
Proof. intros X;induction 1;intro T;[exact T|exact(IHreached(YdO2 _ _ _ _ _ X H0 T))]. Qed.
 
Theorem YdO4 {F} root(start t:state 64 F)v p s kind f args:evaluate(root,start)=(Some(Return v),t) ->reached root start(Seq(panLang.Call kind f args)p)s ->clock t<clock s.
Proof.
intros Run R.
assert(Abort:forall x,x=TimeOut \/x=Error ->fst(evaluate(Seq(panLang.Call kind f args)p,s))<>Some x).
{ intros x X Tc;pose proof(YdO3 _ _ _ _ _ X R Tc)as Root;rewrite Run in Root;cbn[fst]in Root;destruct X as[->| ->];discriminate Root. }
assert(Unf:forall w,evaluate(panLang.Call kind f args,s)=w ->fst(evaluate(Seq(panLang.Call kind f args)p,s))=match w with(None,s1)=>fst(evaluate(p,s1))|(r,_)=>r end).
{ intros w Ew;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate,Ew;destruct w as[[r|]x];reflexivity. }
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite(Unf(Some Error,s));[reflexivity|].
rewrite(evaluate_eqn(panLang.Call _ _ _));cbn[evaluate_body];rewrite Args;reflexivity. }
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:Look.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite(Unf(Some Error,s));[reflexivity|].
rewrite(evaluate_eqn(panLang.Call _ _ _));cbn[evaluate_body];rewrite Args,Look;reflexivity. }
destruct(N.eq_dec(clock s)0)as[Z|Nz].
- exfalso;refine(Abort TimeOut(or_introl eq_refl)_);rewrite(Unf(Some TimeOut,empty_locals s));[reflexivity|].
rewrite(evaluate_eqn(panLang.Call _ _ _));cbn[evaluate_body];rewrite Args,Look,Z;reflexivity.
- assert(E:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(Ywm _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ E)))as Le.
rewrite Run in Le;change(clock t<=clock s-1)in Le;lia.
Qed.
Import Qao.
 
Theorem YdO5 {F} root(start t:state 64 F)v p s f args:evaluate(root,start)=(Some(Return v),t) ->reached root start p s ->YN p f args ->clock t<clock s.
Proof.
intros Run R Here.
assert(Abort:forall x,x=TimeOut \/x=Error ->fst(evaluate(p,s))<>Some x).
{ intros x X Tc;pose proof(YdO3 _ _ _ _ _ X R Tc)as Root;rewrite Run in Root;cbn[fst]in Root;destruct X as[->| ->];discriminate Root. }
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args;reflexivity. }
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:Look.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look;reflexivity. }
destruct(N.eq_dec(clock s)0)as[Z|Nz].
+exfalso;refine(Abort TimeOut(or_introl eq_refl)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look,Z;reflexivity.
+assert(E:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(Ywm _ _ _ _(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ E)))as Le.
rewrite Run in Le;change(clock t<=clock s-1)in Le;lia.
- destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args;reflexivity. }
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:Look.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look;reflexivity. }
destruct(N.eq_dec(clock s)0)as[Z|Nz].
+exfalso;refine(Abort TimeOut(or_introl eq_refl)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look,Z;reflexivity.
+assert(E:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(Ywm _ _ _ _(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ E)))as Le.
rewrite Run in Le;change(clock t<=clock s-1)in Le;lia.
Qed.
End QG5.
Module QHv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw Qmd Qag QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qax Qan QZ Qbt QaT Qaj Qco Qc4 Qdx QcG QaM QaP Qcl Qa7 Qvu Qbj Qsa Quf QbG QaZ QeA QfH Qcd QQ Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz Qbb QDw Qbr Qeu Qfl QEH Qab Qai Qrh QjO Qaf QfZ Qao Qdq QJ QfC QEu Qac Qah Qmn QbE QDW Qfw Qfu QbC QgP Qaa QaI QgO QxK QG QwY QDB Qc1 QbN QlI Qae QHz QFn QHD Qam Qrx QbX Qtq Qad Qzk QDq Qii QEo QER QHe.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk. Import Qq3 QH3 QAB QG5.
Open Scope N_scope. Local Opaque evaluate Yh. Import Qs0. Import Qpb QaO. Import Qpx Qa2 Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah. Import QJ Qaf QbX QAL QwH. Import Qaa Qbt Qap Qdu QoZ QoI QqR QyG QEa QbD Qax QAY QEV QEb QE8 Qgp QEm Qcx Qv9 Qdr QcA ProtectedGlobal QA2 Qay QA5 Qfb QEW QGv Qkw Qao Qsc Qkp Qss Qco QkV Qmz Qc7 QlP Qut Qab QGQ LowCells QGU QGV QGw Qau QGB QyC QiZ Qby Qno QkY QFU QFn Qbr.
Import QG4.
Import Parameters.
Import QFL QiV QA9 QG2 QiT.
Open Scope N_scope.
 
Definition YdO6 {F}(pc:prog 64)(e:state 64 F)(a:word 64):=YdNc pc e/\low_w pc e a/\
(forall base oev ocont p s args pc' ls sh rec ev,reached pc e p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc' ls sh ->Ywi s base oev ocont rec ev ->Yd8(w2n rec)(globals s) ->forall c v m,YdMX s rec c v m ->YdMY(set_locals ls(dec_clock s))m v).
Lemma YdO7 {F}(en st:state 64 F)p f args pc ls sh:top_reached Ybf en p st ->YN p f args ->QJ.entry_call st f args pc ls sh ->reached Ybf en pc(set_locals ls(dec_clock st)).
Proof.
intros R Here Entry;eapply reached_child;[exact(YdLZ R)|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)].
Qed.
 
End QHv.
Module QJY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qad Qaw QN QU.
Import panLang.
Import QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD.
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
Import Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QnL QoC Qp9 Qo2 QaN Ql4 QoK Qrm Qpl Qrp QrP QrQ QrZ QqC Qoi Qbj Qan Qkc Qcd Qj1 QmV QG QcU Qaj Qav QbL Qld Qll Qi3 Qcs Qco Qaa QfX Qsc Qkp Qix QpR Qy4 Qpw QjL QbI Qss Qag Qsa Qxe Qx6 QkV QaM QfR.
Import Qaf FrameIterationWork Qba.
Import QyB Qai QxU Qcw Qgw Qax QbE Qxw QiT QFn Qao Qbr QQ Qab Qau.
Import Parameters.
Open Scope N_scope.
 
Definition start_call(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "start_child")|_=>false end.
Example start_call_tables:forallb(YaG start_call Yl4)(functions guestAst)=true/\
forallb(YaG start_call Yjn)(functions guestAst)=true/\excludes_site start_call Yjn Yf3=true/\
start_call QG.entry_call=false/\start_call(Seq Yf3 YnL)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdO8 {F}(start e:state 64 F)pc L p s args:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start L ->YC QG.entry_call start L ->reached QG.entry_call start pc e ->reached pc e p s ->YN p(strlit "start_child")args ->L<=clock s ->exists hp fp sp,YaK s hp fp sp/\Ybz hp fp sp.
Proof.
intros M B U P Root Path Here Low.
destruct start_call_tables as(T1&T2&T3&T4&T5).
assert(Obs:start_call p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[start_call];apply bool_decide_spec;reflexivity. }
exact(YkO start_call start s p L T1 T2 T4 T5 T3
ltac:(intro tag;destruct tag;vm_compute;reflexivity)ltac:(intros tag tail;destruct tag;reflexivity)M B U P Obs(Yn _ _ _ _ _ _ Root Path)Low).
Qed.
End QJY.
Module QHR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw Qmd Qag QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qax Qan QZ Qbt QaT Qaj Qco Qc4 Qdx QcG QaM QaP Qcl Qa7 Qvu Qbj Qsa Quf QbG QaZ QeA QfH Qcd QQ Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz Qbb QDw Qbr Qeu Qfl QEH Qab Qai Qrh QjO Qaf QfZ Qao Qdq QJ QfC QEu Qac Qah Qmn QbE QDW Qfw Qfu QbC QgP Qaa QaI QgO QxK QG QwY QDB Qc1 QbN QlI Qae QHz QFn QHD Qam Qrx QbX Qtq Qad Qzk QDq Qii QEo QER QHe.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk. Import Qq3 QH3.
Open Scope N_scope. Local Opaque evaluate Yh. Import Qs0. Import Qpb QaO. Import Qpx Qa2 Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah. Import QJ Qaf QbX QAL QwH. Import Qaa Qbt Qap Qdu QoZ QoI QqR QyG QEa QbD Qax QAY QEV QEb QE8 Qgp QEm Qcx Qv9 Qdr QcA ProtectedGlobal QA2 Qay QA5 Qfb QEW QGv Qkw Qao Qsc Qkp Qss Qco QkV Qmz Qc7 QlP Qut Qab QGQ LowCells QGU QGV QGw Qau QGB QyC QiZ Qby Qno QkY QFU QFn Qbr.
Import QG4.
Import Parameters.
Import QFL QiV.
Import QHv QA9 QG2 QG5 QJY Qag QiT.
Open Scope N_scope.
 
Definition YdO9(f:funname):bool:=negb(bool_decide(f=strlit "evm_init")) &&negb(bool_decide(f=strlit "main")).
Example empty_kept:List.forallb(Qag.entry_ok(strlit "evm_empty")YdO9)(functions guestAst)=true/\
Qag.keeps_key(strlit "evm_empty")YdO9(Yi guestFn_process_message)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YdOA {F}(pc:prog 64)(e:state 64 F)(a:word 64):=YdNc pc e/\low_w pc e a.
Lemma YdOB {F}(start en ret:state 64 F)out lower mw ptr p st args pc ls sh cell:mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->reached QG.entry_call start Ybf en ->lower<=clock ret ->evaluate(Ybf,en)=(Some(panSem.Return(ValWord out)),ret) ->Ya en(strlit "msg")mw ->YpF en mw ->Yj en mw 24=panSem.Word ptr ->YdNt en mw ->top_reached Ybf en p st ->YN p(strlit "process_message")args ->QJ.entry_call st(strlit "process_message")args pc ls sh ->YdOA pc(set_locals ls(dec_clock st))cell ->YdO6 pc(set_locals ls(dec_clock st))cell.
Proof.
intros M B Prior Saved Enter Time Run Msg Region Cell Fields R Here Entry(Rm&Rl).
pose proof(path_mapped _ _ _ _ M Enter)as Me.
split;[exact Rm|split;[exact Rl|]].
intros base oev ocont p' s args' pc' ls' sh' rec ev Path Here' Entry' Placed Order c v m La.
destruct(YdNu en st mw ptr p args pc ls sh Me Msg Region Cell Fields R Here Entry)as(Pc&Ready&_).
destruct Ready as(Map&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Ew).
assert(Ce:code(set_locals ls(dec_clock st))=Yh)by exact(proj1 Map).
pose proof(Yn _ _ _ _ _ _(YdO7 en st p _ args pc ls sh R Here Entry)Path)as Rw.
split;[exact(path_mapped _ _ _ _ Map Path)|split].
- destruct Ew as(w&Gw);exists w.
destruct empty_kept as(Ek&Kp).
rewrite<-Pc in Kp.
pose proof(proj2(Yal(strlit "evm_empty")YdO9 Ek pc _ p' s Ce Kp Path))as G.
change(FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord w));rewrite G;exact Gw.
- pose proof(YdO5 _ _ _ _ _ _ _ _ Run Rw Here')as Strict.
destruct(YdO8 start(set_locals ls(dec_clock st))pc(lower+1)p' s args' M B Prior Saved(Yn _ _ _ _ _ _ Enter(YdO7 en st p _ args pc ls sh R Here Entry))Path Here' ltac:(lia))as(hp&fp&sp& (_&Fp&_) &Ord).
destruct La as(_&_&_&_&_&Fv&_);rewrite Fp in Fv;injection Fv as ->.
unfold Ybz in Ord;lia.
Qed.
End QHR.
Module QaeR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk.
Open Scope N_scope.
Import Qs0 Qpb QaO Qpx Qa2 QkY Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah QJ Qaf QbX QAL QwH QyC Qaa Qbt Qap Qut QlP Qdu QoZ QoI QqR QyG QEa Qmz Qc7 Qno QbD Qkp Qsc Qco Qss QkV Qax QAY QEV QEb QE8 Qgp QEm Qfb QIJ QIO QEW Qao.
Import Parameters.
Import alignment.
Import LowCells QbX Qacp QaCv Qax.
Import list.
Import alist.
Import Qq3.
Open Scope N_scope.
 
Section Layer.
Context {F:Type}(W0 W:funname->bool).
End Layer.
End QaeR.
Module QaeS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw Qmd Qag QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qax Qan QZ Qbt QaT Qaj Qco Qc4 Qdx QcG QaM QaP Qcl Qa7 Qvu Qbj Qsa Quf QbG QaZ QeA QfH Qcd QQ Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz Qbb QDw Qbr Qeu Qfl QEH Qab Qai Qrh QjO Qaf QfZ Qao Qdq QJ QfC QEu Qac Qah Qmn QbE QDW Qfw Qfu QbC QgP Qaa QaI QgO QxK QG QwY QDB Qc1 QbN QlI Qae QHz QFn QHD Qam Qrx QbX Qtq Qad Qzk QDq Qii QEo QER QHe.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk. Open Scope N_scope. Local Opaque evaluate Yh. Import Qs0. Import Qpb QaO. Import Qpx Qa2 Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah. Import QJ Qaf QbX QAL QwH. Import Qaa Qbt Qap Qdu QoZ QoI QqR QyG QEa QbD Qax QAY QEV QEb QE8 Qgp QEm Qcx Qv9 Qdr QcA ProtectedGlobal QA2 Qay QA5 Qfb QEW QGv Qkw Qao Qsc Qkp Qss Qco QkV Qmz Qc7 QlP Qut Qab QGQ LowCells QGU QGV QGw Qau QGB QyC QiZ Qby Qno QkY QFU QFn Qbr.
Import QG4.
Import Parameters.
Import QFL QiV.
Import QHv QA9 QG2 QG5 QJY Qag QiT QHR Qq3 QaeO QIP QaeR QH3.
Open Scope N_scope.
 
Definition w2(f:funname):bool:=YdLy f||YdM7 f.
 
End QaeS.
Module Q5B.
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
Import QT QU QaL QaY QN QbJ Qbb Quc QqD Qdf Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import alignment.
Import QbX Qbt Qpm QJ Qbj.
Import QaCv QwQ.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Theorem YdOC {F} d p:copy_block d p ->forall(s:state 64 F)dst x size addr,Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w x) ->x+d<=size ->w2n dst+size<=dimword 64 -> (w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->YLD addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply Y0s;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(YaXN s dst x k D X)as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size)by(rewrite Yq by lia;lia).
apply Y6p.
+apply Y0s;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn[copy_store YbeD].
*intros v V;rewrite A in V;injection V as<-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8)in Eq;lia.
*intros v val V Read;rewrite A in V;injection V as<-.
cbn[eval]in Read;destruct(eval s src)as[[[from]|fs|ty fs]|];try discriminate Read.
unfold mem_load in Read;cbn[mem_load_f]in Read;destruct(classical_dec _)in Read;try discriminate Read.
destruct(is_wf_shape(structs s)One)in Read;try discriminate Read;injection Read as<-.
split;[intro Eq;apply(f_equal w2n)in Eq;lia|exact Logic.I].
+intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(YEV _ _ _ _ _ _ _ A Inside Put))|exact(proj1(Ybl _ _ _ _ Put))]. }
apply(IHcopy_block u dst x size addr);try assumption;unfold Ya;rewrite L;assumption.
Qed.
Definition YdOD {F} dst size addr p:= @copy_prefix F dst size p/\
forall s:state 64 F,Y5b s dst size ->YLD addr p s.
Lemma YdOE {F} dst size addr full d p:copy_block d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->
@YdOD F dst size addr(While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ split;[apply YaXS,Ordinary|exact(YaXQ dst size full d p Shape Ordinary Step Out Len Pos Unit Fits Room)]. }
intros s(x&Bound&Cur&D);remember(size-x)as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0);intros x ->s Bound Cur D q t At.
destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&More)];[exact Logic.I|].
pose proof(YY9 s _ _ d full x size Cur Bound Fits Unit)as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as<-;contradiction]. }
inversion Edge;subst.
- eapply(YdOC d _ Shape(dec_clock s)dst x size addr D(proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue|- _=>assert(Done:evaluate(p,dec_clock s)=(None,mid))by(destruct A as[->| ->];[exact B|pose proof(Ya3b p(dec_clock s)Ordinary)as Bad;rewrite B in Bad;contradiction])end.
assert(Next:x+d<=size)by(eapply Go;eassumption).
destruct Cur as(I&Narg).
pose proof(Yo2 _ _ _ Step(dec_clock s)_ I)as NI;rewrite Done in NI;cbn[YuN]in NI;rewrite word_add_n2w in NI.
pose proof(Yo2 _ _ _ Out(dec_clock s)_ D)as ND;rewrite Done in ND;cbn[YuN]in ND;rewrite(proj1 WORD_ADD_0)in ND.
pose proof(Yo2 _ _ _ Len(dec_clock s)_ Narg)as NN;rewrite Done in NN;cbn[YuN]in NN;rewrite(proj1 WORD_ADD_0)in NN.
exact(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u Next(conj NI NN)ND _ _ More).
Qed.
Lemma YdOF {F} dst size addr p q:@YdOD F dst size addr p -> @YdOD F dst size addr q ->
@YdOD F dst size addr(Seq p q).
Proof.
intros(P&L)(Q&R);split;[exact(YaXT _ _ _ _ P Q)|].
intros s Cur;apply Y6p;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))].
Qed.
Lemma YdOG {F} dst size addr g p:@YdOD F dst size addr p -> @YdOD F dst size addr(If g p Skip).
Proof.
intros(P&S);split;[exact(YaXU _ _ _ _ P)|].
intros s Cur;apply YbeF;[exact(S s Cur)|apply Y0s;[exact Logic.I|intros q t E;inversion E]].
Qed.
Lemma YdOH {F} dst size addr p q:@YdOD F dst size addr p ->
(forall s:state 64 F,Y5b s dst size ->YLD addr q s) ->forall s:state 64 F,Y5b s dst size ->YLD addr(Seq p q)s.
Proof. intros(P&L)R s Cur;apply Y6p;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))]. Qed.
Theorem YdOI {F}(s:state 64 F)dst size addr:Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w size) ->size+32<dimword 64 ->w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->Ye0(Yi guestFn_memcpy)s addr.
Proof.
intros D Nw Fits Room Beyond.
apply YbeE;intros q t At;destruct(Ya2 _ _ _ _ At)as[(<- & <-)|(p&u&Edge&More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with(Y4j(strlit "i")(strlit "n")YBm)in Edge end.
unfold Y4j in Edge;inversion Edge;subst.
match goal with H:eval s(Const _)=Some _|- _=>injection H as<- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
assert(C:Y5b en dst size)by(exists 0;split;[lia|];unfold cursor,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,Y5b st dst size ->YLD addr cmd st)by exact(Safe en C q t More)end.
apply(YdOH dst size addr).
2:{ apply YdOH;[|apply YdOH;[|intros st _;apply Y0s;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first[apply(YdOE dst size addr true 8)|apply(YdOE dst size addr false 1)];
[cbv beta iota zeta delta[byte_block word_block wide_block last_byte YBm Y3Z guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate||reflexivity|lia|exact Room|exact Beyond]. }
apply YdOG,YdOF.
all:first[apply(YdOE dst size addr true 32)|apply(YdOE dst size addr true 8)];
[cbv beta iota zeta delta[byte_block word_block wide_block last_byte YBm Y3Z guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End Q5B.
Module QqX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import Qzv Qya QzG Qgg Qc6 QBA QfI Qgo QbT Qjw Qmd Qag QEf QC9 QDr QDJ QyF Qvr Qbc Qvg QvC Qe6 Qax Qan QZ Qbt QaT Qaj Qco Qc4 Qdx QcG QaM QaP Qcl Qa7 Qvu Qbj Qsa Quf QbG QaZ QeA QfH Qcd QQ Qdn Qiw QdR QqF QdJ QsC Qfk QAd QmJ Qcz Qbb QDw Qbr Qeu Qfl QEH Qab Qai Qrh QjO Qaf QfZ Qao Qdq QJ QfC QEu Qac Qah Qmn QbE QDW Qfw Qfu QbC QgP Qaa QaI QgO QxK QG QwY QDB Qc1 QbN QlI Qae QHz QFn QHD Qam Qrx QbX Qtq Qad Qzk QDq Qii QEo QER QHe.
Import QT QN QU QaY Qak Qaw Qio Qay QbB QdU Qdr Qgd QcJ QY Qbk. Open Scope N_scope. Local Opaque evaluate Yh. Import Qs0. Import Qpb QaO. Import Qpx Qa2 Qgw QQ QbY Qmy QcZ Qd5 Qag Qcc Qah. Import QJ Qaf QbX QAL QwH. Import Qaa Qbt Qap Qdu QoZ QoI QqR QyG QEa QbD Qax QAY QEV QEb QE8 Qgp QEm Qcx Qv9 Qdr QcA ProtectedGlobal QA2 Qay QA5 Qfb QEW QGv Qkw Qao Qsc Qkp Qss Qco QkV Qmz Qc7 QlP Qut Qab QGQ LowCells QGU QGV QGw Qau QGB QyC QiZ Qby Qno QkY QFU QFn Qbr.
Import QG4.
Import Parameters.
Import QFL QiV.
Import QHv QA9 QG2 QG5 QJY Qag QiT QHR Qq3 QaeO QIP QaeR QH3 QaeS Q5B QIV QbB.
Import list.
Import alist.
Open Scope N_scope.
 
Definition YdOJ(f:funname):bool:=bool_decide(f=strlit "memcpy").
Lemma YdOK:FLOOKUP Yh(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yi guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YdOL {F}(s:state 64 F)(args:list(exp 64))(a:word 64):=forall d src n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord src;ValWord n] ->w2n n+32<dimword 64/\w2n d+w2n n<=dimword 64/\(w2n a+8<=w2n d \/w2n d+w2n n<=w2n a).
Lemma YdOM {F}(s:state 64 F)args q ls rt a:code s=Yh ->entry_call s(strlit "memcpy")args q ls rt ->YdOL s args a ->Ye0 q(set_locals ls(dec_clock s))a.
Proof.
intros C(vs&A&L&_)Ok.
unfold lookup_code in L;rewrite C,YdOK in L.
destruct(_&&_)%bool eqn:B in L;[|discriminate L];injection L as<- <- _.
apply Bool.andb_true_iff in B as(_&B);apply bool_decide_spec in B;cbn[List.map]in B.
destruct(YdLs _ _ _ _ B)as(y0&r0& -> &S0&B0);destruct(YdLs _ _ _ _ B0)as(y1&r1& -> &S1&B1).
destruct(YdLs _ _ _ _ B1)as(y2&r2& -> &S2&B2);rewrite(YdLt _ _ B2)in A.
cbn[snd]in S0,S1,S2;destruct(Yfh y0(eq_sym S0))as(d& ->);destruct(Yfh y1(eq_sym S1))as(sr& ->);destruct(Yfh y2(eq_sym S2))as(n& ->).
destruct(Ok d sr n A)as(Fit&Room&Sep).
apply(YdOI _ d(w2n n)a);[| |exact Fit|exact Room|exact Sep];unfold Ya;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;[reflexivity|rewrite n2w_w2n;reflexivity].
Qed.
Definition w3(f:funname):bool:=w2 f||YdOJ f.
 
End QqX.
Module Qtr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qak Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QdZ.
Import Qbe Quq Qgk QeU QjV QkX QkP QbU Qbt Qa2 QiX Qki Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont Qot Qs2 Qs7 Qtd Qux Qh7 Qsr Qtw.
Import Qm8 SiteEm Qr0 Qtj QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qhv Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3 QqX QhK Qbb QhN QsH QsE Qfb QaU.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yh guestAst evaluate dispatcher.
 
Lemma YdON(ev rec a:word 64):YH ev ->w2n rec+104<=w2n ev ->hcell ev a ->w2n rec+8<=w2n a.
Proof.
intros Fr B Ha;destruct(YdKB ev a Ha)as(j& -> &J);pose proof(off_le ev Fr j ltac:(lia))as L.
destruct(Yts ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma two_word_entry {F}(x:state 64 F)f args p ls rt b(pv v:panSem.v 64):code x=Yh ->FLOOKUP Yh f=Some([(strlit "p",One);(strlit "v",One)],(b,One)) ->entry_call x f args p ls rt ->extra.OPT_MMAP(eval x)args=Some[pv;v] ->p=b/\FLOOKUP ls(strlit "p")=Some pv.
Proof.
intros C D(vs&A' &L&_)A;rewrite A in A';injection A' as<-.
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
split;[reflexivity|cbn[ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
 
Section CoreSites5.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Dr:decls_good Yn4 root=true.
Hypothesis Dd:decls_good YdHX root=true.
Hypothesis Gs:Ysd Yn4 start.
Hypothesis Gd:Ysd YdHX start.
Hypothesis Es:YKN start.
Hypothesis Fr:YH ev.
Hypothesis RawRes:forall de dv(s:state 64 F)dst v,reached root start(panLang.Store de dv)s ->Yju de=None ->pcore ev rec s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,hcell ev a ->misses_words a dst(flatten v).
Hypothesis ByteRes:forall de dv(s:state 64 F)dst,reached root start(StoreByte de dv)s ->pcore ev rec s ->eval s de=Some(ValWord dst) ->forall a,hcell ev a ->a<>byte_align dst.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site YPG YdK1 root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->YN site f args ->reached root start site x ->Yd8(w2n rec)(globals x).
Hypothesis HeapKeep:forall site f args(x:state 64 F)p ls rt o z,hk4 f=true ->YN site f args ->reached root start site x ->pcore ev rec x ->entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,z) ->Yaf o ->forall a,hcell ev a ->memory z a=memory x a.
End CoreSites5.
End Qtr.
Module QsN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal QbX Qae Qaa.
Import Qdv Qf5 Qak Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QdZ.
Import Qbe Quq Qgk QeU QjV QkX QkP QbU Qbt Qa2 QiX Qki Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont Qot Qs2 Qs7 Qtd Qux Qh7 Qsr Qtw.
Import Qm8 SiteEm Qr0 Qtj QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qhv Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3 QqX QhK Qbb QhN QsH QsE Qfb QaU Qtr Qad Qau Qaw QbI.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yh guestAst evaluate dispatcher.
 
Theorem YdOO {F}(x z:state 64 F)args b ls rt(nv:word 64)v:code x=Yh ->entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] ->
(exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p/\w2n p+w2n nv<=scratchStart.
Proof.
intros C(vs&A' &L&_)A(hp&Hp&Hle)E;rewrite A in A';injection A' as<-.
rewrite C in L;destruct(Yd2 _ _ _ _ _ _ _ _ Yew L)as(m&Eq&Arg& ->).
injection Eq as<-.
assert(Ce:code(set_locals ls(dec_clock x))=Yh)by exact C.
destruct(YdU(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p&Hp' &Room&Upper& -> &_&_).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as<-.
exists hp;split;[reflexivity|].
change(w2n Yz)with 2952790016 in*;change scratchStart with 2952790016 in*;specialize(Room Hle);lia.
Qed.
 
End QsN.
Module SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal QbX Qae Qaa.
Import Qdv Qf5 Qak Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QdZ.
Import Qbe Quq Qgk QeU QjV QkX QkP QbU Qbt Qa2 QiX Qki Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont Qot Qs2 Qs7 Qtd Qux Qh7 Qsr Qtw.
Import Qm8 SiteEm Qr0 Qtj QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qhv Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3 QhK Qbb QhN QsH QsE Qfb QaU Qtr Qad Qau Qaw QbI QsN QcA Qbw QqX.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yh guestAst evaluate dispatcher.
 
Inductive lchild {F}:prog 64 ->state 64 F ->prog 64 ->state 64 F ->Prop:=
|l_dec x sh e p s val:eval s e=Some val ->sh=shape_of val ->lchild(Dec x sh e p)s p(set_var x val s)
|l_seql p q s:lchild(Seq p q)s p s|l_seqr p q s u:evaluate(p,s)=(None,u) ->lchild(Seq p q)s q u|l_branch g p q s w:eval s g=Some(ValWord w) ->lchild(If g p q)s(if negb(bool_decide(w=n2w 0))then p else q)s|l_wbody g p s w:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->lchild(While g p)s p(dec_clock s)
|l_wnext g p s w r u:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(p,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->lchild(While g p)s(While g p)u|l_handler dst tag key h f args s body ls rt exn u sh:entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(Exception tag exn),u) ->FLOOKUP(eshapes s)tag=Some sh ->shape_of exn=sh ->is_valid_value s Local key exn=true ->lchild(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s h(set_var key exn(set_locals(locals s)u))
|l_cont key sh f args q s body ls rt val u:entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->shape_of val=sh ->shape_of val=rt ->lchild(DecCall key sh f args q)s q(set_var key val(set_locals(locals s)u)).
Lemma Yvh {F} p(s:state 64 F)q u:lchild p s q u ->child_run p s q u.
Proof. destruct 1;econstructor;eassumption. Qed.
Lemma YdOP {F} p(s:state 64 F)q u:child_run p s q u ->lchild p s q u \/exists f args ls rt,YN p f args/\entry_call s f args q ls rt/\u=set_locals ls(dec_clock s).
Proof.
destruct 1;try(left;econstructor;eassumption).
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
Qed.
Inductive lreach {F}(root:prog 64)(start:state 64 F):prog 64 ->state 64 F ->Prop:=
|lr0:lreach root start root start|lrs p s q u:lreach root start p s ->lchild p s q u ->lreach root start q u.
Lemma Yac {F} root(start:state 64 F)q u:lreach root start q u ->reached root start q u.
Proof. induction 1 as[|p s q u R IH L];[apply reached_root|exact(reached_child _ _ _ _ _ _ IH(Yvh _ _ _ _ L))]. Qed.
 
Theorem YNo {F} root(start:state 64 F)q u:reached root start q u ->lreach root start q u \/exists p s f args b ls rt,reached root start p s/\YN p f args/\entry_call s f args b ls rt/\
lreach b(set_locals ls(dec_clock s))q u.
Proof.
induction 1 as[|p s q u R IH Edge].
- left;apply lr0.
- destruct(YdOP p s q u Edge)as[L|(f&args&ls&rt&Here&En& ->)].
+destruct IH as[A|(p0&s0&f&args&b&ls&rt&R0&H0&E0&A)];[left;exact(lrs _ _ _ _ _ _ A L)|].
right;exists p0,s0,f,args,b,ls,rt;repeat split;try assumption;exact(lrs _ _ _ _ _ _ A L).
+right;exists p,s,f,args,q,ls,rt;repeat split;try assumption;apply lr0.
Qed.
Lemma Yc2 {F} root(start:state 64 F)q u:code start=Yh ->lreach root start q u ->code u=Yh.
Proof. intros C R;exact(YP _ _ C _ _(Yac _ _ _ _ R)). Qed.
 
Definition kl(pr:varname->bool)(env:list(varname*varname)):=filter(fun e=>pr(fst e)&&pr(snd e))env.
Definition neqv(y:varname)(k:varname):bool:=negb(bool_decide(k=y)).
Definition pmem(x n:varname)(env:list(varname*varname)):bool:=existsb(fun e=>bool_decide(fst e=x)&&bool_decide(snd e=n))env.
Definition YdOQ(env:list(varname*varname))(f:funname)(args:list(exp 64)):bool:=if bool_decide(f=strlit "memcpy")then match args with[Var Local x;_;Var Local n]=>pmem x n env|_=>true end else true.
Definition envdc(y:varname)(f:funname)(args:list(exp 64))(env:list(varname*varname)):=let e':=kl(neqv y)env in if bool_decide(f=strlit "alloc")then match args with[Var Local n]=>if bool_decide(n=y)then e' else(y,n)::e' |_=>e' end else e'.
Fixpoint ab(env:list(varname*varname))(p:prog 64):bool:=match p with|Seq a b=>ab env a&&ab(kl(fun k=>keeps_local k a)env)b|If _ a b=>ab env a&&ab env b|While _ b=>ab(kl(fun k=>keeps_local k b)env)b|Dec y _ _ b=>ab(kl(neqv y)env)b|DecCall y _ f args b=>YdOQ env f args&&ab(envdc y f args env)b|panLang.Call o f args=>YdOQ env f args&&match o with Some(_,Some(_,(key,h)))=>ab(kl(neqv key)env)h|_=>true end|_=>true end.
Section Tracker.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yh.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma Yr2 y k:neqv y k=true ->y<>k.
Proof. unfold neqv;intros H E;subst;rewrite(proj2(bool_decide_spec _)eq_refl)in H;discriminate H. Qed.
End Tracker.
End SiteTracker.
Module Qeq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal QbX Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qbt Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import Qm8 SiteEm Qr0 Qtj QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI CoreSites3 QhK Qbb QhN QsH QsE Qfb QaU Qtr Qad Qau Qaw QbI QsN QcA Qbw QqX SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yh guestAst evaluate dispatcher.
 
Lemma lreach_first {F} p(s:state 64 F)q u:lreach p s q u ->(q=p/\u=s) \/exists r w,lchild p s r w/\lreach r w q u.
Proof.
induction 1 as[|p0 s0 q u R IH L];[left;auto|].
destruct IH as[(-> & ->)|(r&w&L0&R0)];right;[exists q,u;split;[exact L|apply lr0]|exists r,w;split;[exact L0|exact(lrs _ _ _ _ _ _ R0 L)]].
Qed.
Lemma Yl0 {F} k sh f args tl(s:state 64 F)q u:lreach(DecCall k sh f args tl)s q u ->
(q=DecCall k sh f args tl/\u=s) \/exists body ls rt val z,entry_call s f args body ls rt/\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\shape_of val=sh/\lreach tl(set_var k val(set_locals(locals s)z))q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
inversion L;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|eassumption]]].
Qed.
Lemma lreach_seq {F} a b(s:state 64 F)q u:lreach(Seq a b)s q u ->
(q=Seq a b/\u=s) \/lreach a s q u \/exists w,evaluate(a,s)=(None,w) /\lreach b w q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
inversion L;subst;[left;exact R'|right;exists w;split;assumption].
Qed.
Lemma YdOR {F} g a b(s:state 64 F)q u:lreach(If g a b)s q u ->
(q=If g a b/\u=s) \/exists w,eval s g=Some(ValWord w) /\lreach(if negb(bool_decide(w=n2w 0))then a else b)s q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
inversion L;subst;exists w0;split;assumption.
Qed.
Lemma lreach_plain {F} o f args(s:state 64 F)q u:lreach(panLang.Call(Some(o,None))f args)s q u ->q=panLang.Call(Some(o,None))f args.
Proof. intro R;destruct(lreach_first _ _ _ _ R)as[(E&_)|(r&w&L&_)];[exact E|inversion L]. Qed.
Lemma YFC {F} o f args(s:state 64 F)q u:lreach(panLang.Call(Some(o,None))f args)s q u ->q=panLang.Call(Some(o,None))f args/\u=s.
Proof. intro R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&_)];[exact E|inversion L]. Qed.
Lemma YK1 {F} p(s:state 64 F)q u:(forall r w,~lchild p s r w) ->lreach p s q u ->q=p.
Proof. intros N R;destruct(lreach_first _ _ _ _ R)as[(E&_)|(r&w&L&_)];[exact E|destruct(N r w L)]. Qed.
 
Lemma YAc {F}(s z:state 64 F)f args body ls rt r:arithmetic_reader 5 f=true ->code s=Yh ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->memory z=memory s/\globals z=globals s.
Proof.
intros Rd C(vs&_&L&_)E;rewrite C in L.
pose proof(YbV 5 f Rd vs body ls rt L(set_locals ls(dec_clock s))z r C E)as MG.
exact(conj(f_equal fst MG)(f_equal snd MG)).
Qed.
Lemma YdOS {F}(s z:state 64 F)(ev sp:word 64)body ls rt v:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 16=panSem.Word sp ->entry_call s(strlit "stack_pop")[]body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->globals z=globals s/\(forall a,a<>(ev+n2w 16)%w ->memory z a=memory s a) /\Yj z ev 16=panSem.Word(sp-n2w 1)%w.
Proof.
intros M Fr Ev S En E.
assert(D:FLOOKUP Yh(strlit "stack_pop")=Some([],(Yi guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(_vs&_&Look&_);pose proof(Yaj _ _ _ _ _ _ _ _ _(proj1 M)D Look)as ->.
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
assert(Read:eval(set_locals ls(dec_clock s))(Ya9(strlit "ev")16)=Some(ValWord sp)).
{ apply(YeI _ ev 16 sp Ev);[apply(Ycg _ ev 16 Me Fr);[lia|reflexivity]|exact S]. }
destruct(YEH(set_locals ls(dec_clock s))z ev sp v Ev Read E)as(G&S16&Rest);exact(conj G(conj Rest S16)).
Qed.
Lemma YkR {F}(s z:state 64 F)k v x:x<>k ->FLOOKUP(locals(set_var k v(set_locals(locals s)z)))x=FLOOKUP(locals s)x.
Proof. intro N;rewrite YgA by(intro E;exact(N(eq_sym E)));reflexivity. Qed.
Lemma Yrs {F}(s z:state 64 F)k v:FLOOKUP(locals(set_var k v(set_locals(locals s)z)))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]. Qed.
Lemma Yo3 {F}(s:state 64 F)f args body ls rt params b0 r0 vs:code s=Yh ->FLOOKUP Yh f=Some(params,(b0,r0)) ->entry_call s f args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->body=b0/\ls=FEMPTY|++ZIP(List.map fst params,vs).
Proof.
intros C D(vs' &A&L&_)A';rewrite A' in A;injection A as<-.
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L;intros;subst;auto|discriminate L].
Qed.
Lemma YdOT {F} g x e(s t:state 64 F):evaluate(If g(Raise x e)panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|];try(intro E;injection E as E _;discriminate E).
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];[|intro E;injection E;intros;subst;reflexivity].
destruct(FLOOKUP _ _),(eval s e);try(intro E;injection E as E _;discriminate E);destruct(_&&_)%bool;intro E;injection E as E _;discriminate E.
Qed.
Ltac notsite Here:=cbn[YN]in Here;first[(let Hf:=fresh in destruct Here as[Hf _];discriminate Hf)|exact(False_ind _ Here)].
Section RdcWalk.
Context {F:Type}(e:state 64 F)(ev mem cur cap:word 64).
Definition Wst(g:fmap mlstring(panSem.v 64))(s:state 64 F):=code s=Yh/\mapped s/\globals s=g/\
Yj s ev 24=panSem.Word mem/\Yj s ev 32=panSem.Word cur/\Yj s ev 40=panSem.Word cap.
Lemma W_reader g(s:state 64 F)f args b ls rt k v z:Wst g s ->arithmetic_reader 5 f=true ->entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Wst g(set_var k v(set_locals(locals s)z)) /\memory z=memory s.
Proof.
intros(C&M&G&C24&C32&C40)Rd En E;destruct(YAc s z f args b ls rt _ Rd C En E)as(Mz&Gz).
split;[|exact Mz].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E);exact C|].
split;[exact(YQ _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
split;[cbn[globals set_var set_locals];rewrite Gz;exact G|].
unfold Yj;cbn[memory set_var set_locals];rewrite Mz;repeat split;assumption.
Qed.
Lemma W_pop g(s:state 64 F)b ls rt k v z sp0:Wst g s ->YH ev ->FLOOKUP g(strlit "ev")=Some(ValWord ev) ->Yj s ev 16=panSem.Word sp0 ->entry_call s(strlit "stack_pop")[]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Wst g(set_var k v(set_locals(locals s)z)) /\Yj(set_var k v(set_locals(locals s)z))ev 16=panSem.Word(sp0-n2w 1)%w/\
memory z(ev+n2w 64)%w=memory s(ev+n2w 64)%w.
Proof.
intros(C&M&G&C24&C32&C40)Fr Ev S16 En E.
destruct(YdOS s z ev sp0 b ls rt v M Fr ltac:(rewrite G;exact Ev)S16 En E)as(Gz&Rest&N16).
pose proof(off_ne ev Fr)as NO.
split;[|split;[exact N16|apply Rest;apply NO;lia]].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E);exact C|].
split;[exact(YQ _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
split;[cbn[globals set_var set_locals];rewrite Gz;exact G|].
unfold Yj in*;cbn[memory set_var set_locals];rewrite !Rest by(apply NO;lia);repeat split;assumption.
Qed.
End RdcWalk.
Lemma mmap3 {A B}(f:A->option B)x0 x1 x2 y0 y1 y2:extra.OPT_MMAP f[x0;x1;x2]=Some[y0;y1;y2] ->f x0=Some y0/\f x1=Some y1/\f x2=Some y2.
Proof. cbn[extra.OPT_MMAP];destruct(f x0),(f x1),(f x2);intro H;try discriminate H;injection H as -> -> ->;auto. Qed.
Lemma YdOU {F} p(s:state 64 F):match p with Raise _ _|panLang.Skip|panLang.Return _=>True|_=>False end ->forall r w,~lchild p s r w.
Proof. intros H r w L;destruct L;contradiction. Qed.
 
End Qeq.
Module QaeT.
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
Import QnN Qmb Qah Qqg Qa7o Qn8 Qa82 QcX Qa7y Qaf QaJx QaJw Qa81 QaN QaJy QpO Qp0 Qok.
Import Parameters.
Import QfI Qcf Qbp Qzp Qab Qa7z QZ Qaa.
Import Qcs QaDX Qoi QpO QU Qeq Qa8v Qa8u Qau QJ Qcl QaT Qax Qa8Z QG Qao.
 
 
Definition YdOV(f:funname):bool:=bool_decide(f=strlit "_node_rlp_finish").
Definition YdOW(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>YdOV f|_=>false end.
 
 
End QaeT.
Module QaeU.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaO Qah QfI QBA QQ QJD.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ3 QAA.
Lemma YdOX {F} key limit test body:framed key body=true -> @Ycss F key limit body ->
@Ycss F key limit(While test body).
Proof.
intros Fr Run s;remember(clock s)as fuel;revert s Heqfuel.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t base r M K Room E a Low.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s test)as[[[w]| | ]|];try solve[injection E as<- <-;reflexivity].
destruct(negb _);[|injection E as<- <-;reflexivity].
destruct(clock s=?0)eqn:C;[injection E as<- <-;reflexivity|apply N.eqb_neq in C].
destruct(evaluate(body,dec_clock s))as[o u]eqn:H.
pose proof(Run(dec_clock s)u base o M K Room H a Low)as Mem.
pose proof(evaluate_clock _ _ _ _ H)as Spent;cbn[clock set_clock dec_clock]in Spent.
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;exact Mem].
all:assert(Ku:Ya u key base)by(unfold Ya;rewrite(Ybi _ _ Fr _ _ _ H Logic.I);exact K);rewrite(IH(clock u)ltac:(lia)u eq_refl t base r(YQ _ _ _ _ H M)Ku Room E a Low);exact Mem.
Qed.
Definition YdOY:=strlit "out".
Definition YdOZ(p:prog 64):=match p with|Call(Some(None,None))f(Var Local k::_)=>bool_decide(k=YdOY) &&
(bool_decide(f=strlit "ec_double") ||bool_decide(f=strlit "ec_add_affine"))
|_=>false end.
Lemma YdOa {F}:@Yct1 F(strlit "ec_add_affine").
Proof.
intros base vs body ls sh L;set(wide:=Comb[One;One;One;One]).
assert(D:FLOOKUP Yh(strlit "ec_add_affine")=Some([(pt,One);(strlit "ax",wide);(strlit "ay",wide)],(Yi guestFn_ec_add_affine,One)))by(vm_compute;reflexivity).
destruct(Yct3 _ _ _ _ D _ _ _ _ L)as(-> & ->);split;[|apply YctA].
destruct vs as[|v[|w rest]];cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YdOb {F} p:YdOZ p=true ->@Ycss F YdOY 95 p.
Proof.
destruct p;cbn[YdOZ];try discriminate.
destruct o as[[[dest|][handler|]]|];try discriminate.
destruct l as[|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as(K&Ok);apply bool_decide_spec in K;subst;apply Yct2.
apply Bool.orb_true_iff in Ok as[D|A];[apply bool_decide_spec in D;subst;apply Yct5;reflexivity|apply bool_decide_spec in A;subst;apply YdOa].
Qed.
Definition YdOc p:=YdOZ p||arithmetic_body(arithmetic_function 4)p.
Lemma YdOd {F} p:YdOc p=true ->@Ycss F YdOY 95 p.
Proof.
intro H;apply Bool.orb_true_iff in H as[A|B];[apply YdOb,A|].
intros s t base r M K Room E a Low;exact(f_equal(fun x=>fst x a)
(YTh _(@Ytn F 4)_ B _ _ _(proj1 M)E)).
Qed.
Fixpoint first_while(p:prog 64):option(prog 64):=match p with|While _ _=>Some p|Seq h t|If _ h t=>match first_while h with Some loop=>Some loop|None=>first_while t end|Dec _ _ _ t|DecCall _ _ _ _ t=>first_while t|_=>None end.
Definition YdOe:=match first_while(Yi guestFn_ec_mul2)with Some p=>p|None=>Skip end.
Theorem YdOf {F}:@Ycss F YdOY 95 YdOe.
Proof.
apply YdOX;[vm_compute;reflexivity|].
apply(Ycst YdOY 95 YdOc(arithmetic_function 4) (@YdOd F) (@Ytn F 4)).
vm_compute;reflexivity.
Qed.
End QaeU.
Module QaeV.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaO Qah QfI QBA QQ QJD.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ3 QAA QaeU.
Definition YdOg f:=Yct4 f|| (bool_decide(f=strlit "ec_add_affine") ||
(bool_decide(f=strlit "ec_to_affine") ||bool_decide(f=strlit "ec_set_infinity"))).
Theorem YdOh {F} f:YdOg f=true ->@Yct1 F f.
Proof.
intro H;apply Bool.orb_true_iff in H as[S|H];[apply Yct5,S|].
apply Bool.orb_true_iff in H as[A|H];[apply bool_decide_spec in A;subst;apply YdOa|].
apply Bool.orb_true_iff in H as[A|I].
- apply bool_decide_spec in A;subst;intros base vs b ls sh L.
assert(D:FLOOKUP Yh(strlit "ec_to_affine")=Some([(pt,One)],(Yi guestFn_ec_to_affine,One)))by(vm_compute;reflexivity).
destruct(Yct3 _ _ _ _ D _ _ _ _ L)as(-> & ->);split;[|apply YctB].
destruct vs;cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- apply bool_decide_spec in I;subst;intros base vs b ls sh L.
assert(D:FLOOKUP Yh(strlit "ec_set_infinity")=Some([(pt,One)],(Yi guestFn_ec_set_infinity,One)))by(vm_compute;reflexivity).
destruct(Yct3 _ _ _ _ D _ _ _ _ L)as(-> & ->);split.
+destruct vs;cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
+intros s t ptr r M K Room E a Low;eapply(Yc1C _ _ _ _ _(or_introl eq_refl));eassumption||lia.
Qed.
Definition YdOi key(p:prog 64):=match p with|Call(Some(None,None))f(Var Local k::_)=>bool_decide(k=key) &&YdOg f|_=>false end.
Lemma YdOj {F} key p:YdOi key p=true ->@Ycss F key 95 p.
Proof.
destruct p;cbn[YdOi];try discriminate.
destruct o as[[[dest|][handler|]]|];try discriminate.
destruct l as[|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as(K&Ok);apply bool_decide_spec in K;subst;apply Yct2,YdOh,Ok.
Qed.
Definition YdOk key depth p:=YdOi key p||arithmetic_body(arithmetic_function depth)p.
Lemma YdOl {F} key depth p:YdOk key depth p=true ->@Ycss F key 95 p.
Proof.
intro H;apply Bool.orb_true_iff in H as[A|B];[apply YdOj,A|].
intros s t base r M K Room E a Low;exact(f_equal(fun x=>fst x a)
(YTh _(@Ytn F depth)_ B _ _ _(proj1 M)E)).
Qed.
Theorem YdOm {F}:@Ycss F(strlit "out")95(Yi guestFn_secp256k1_decompress_r).
Proof.
apply(Ycst _ 95(YdOk(strlit "out")7) (arithmetic_function 7)
(@YdOl F _ 7) (@Ytn F 7)).
vm_compute;reflexivity.
Qed.
End QaeV.
Module Qvh.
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
Import QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy.
Local Opaque evaluate Yh.
Import QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qde Qml QqZ QfI Qmw.
Fixpoint arithmetic_prefix(mark:prog 64->bool) (p:prog 64):bool:=if mark p then true else match p with|Seq a b=>arithmetic_body(arithmetic_function 4)a&&arithmetic_prefix mark b|Dec _ _ _ b=>arithmetic_prefix mark b|DecCall _ _ f _ b=>arithmetic_function 4 f&&arithmetic_prefix mark b|_=>false end.
Lemma Y6V {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->arithmetic_prefix mark p=true ->code s=Yh ->Yy u=Yy s.
Proof.
induction 1;intros Check C;[reflexivity| | |].
- cbn[arithmetic_prefix]in Check;rewrite H in Check;exact(IHcaller_path Check C).
- cbn[arithmetic_prefix]in Check;rewrite H in Check;apply andb_true_iff in Check as(A&B).
exact(eq_trans(IHcaller_path B(eq_trans(evaluate_code_invariant _ _ _ _ H0)C))
(YTh _(@Ytn F 4)_ A _ _ _ C H0)).
- cbn[arithmetic_prefix]in Check;rewrite H in Check;apply andb_true_iff in Check as(A&B).
destruct H0 as(vs&Args&L&Clock);rewrite C in L.
exact(eq_trans(IHcaller_path B(eq_trans(evaluate_code_invariant _ _ _ _ H1)C))
(Ytn 4 _ A _ _ _ _ L(set_locals ls(dec_clock s))mid _ C H1)).
Qed.
Definition sender_body:=match Ytr with Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ q)))=>q|_=>Skip end.
Definition YC8:=DecCall(strlit "sender")One(strlit "alloc") [Const(n2w 24)]sender_body.
Example sender_path:prefix_target(Yfd "sender")[tx_key]Ytr=Some YC8.
Proof. reflexivity. Qed.
Example chain_id_prefix_read_only:arithmetic_prefix(Yfd "sender")Ytr=true.
Proof. vm_compute;reflexivity. Qed.
End Qvh.
Module QaeW.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaO Qah QfI QBA QQ QJD.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ3 QAA QaeU QaeV QaN QJ Qe8 Qvh.
Fixpoint lower_prefix(mark:prog 64->bool)key depth(p:prog 64):=if mark p then true else
match p with|Dec k _ _ t=>negb(bool_decide(key=k)) &&lower_prefix mark key depth t|Seq h t=>framed key h&&lower_check key(YdOk key depth) (arithmetic_function depth)h&&lower_prefix mark key depth t|DecCall k _ f _ t=>negb(bool_decide(key=k)) &&arithmetic_function depth f&&lower_prefix mark key depth t|_=>false end.
Theorem YdOn {F} mark key depth q(u:state 64 F)p s:caller_path mark q u p s ->lower_prefix mark key depth p=true ->forall base,mapped s ->Ya s key base ->w2n base+95<dimword 64 ->forall cell,w2n cell<w2n base ->memory u cell=memory s cell.
Proof.
induction 1;intros Check base M K Room cell Low;[reflexivity| | |];cbn[lower_prefix]in Check;rewrite H in Check;apply andb_true_iff in Check as(Front&Rest).
- assert(Ne:key<>k)by(intro Eq;assert(Q:bool_decide(key=k)=true)by(apply bool_decide_spec;exact Eq);rewrite Q in Front;discriminate).
assert(Ku:Ya(set_var k v s)key base)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact K).
exact(IHcaller_path Rest base M Ku Room cell Low).
- apply andb_true_iff in Front as(Fr&Run).
pose proof(Ycst key 95 _ _(@YdOl F key depth) (@Ytn F depth)_ Run s mid base None M K Room H0 cell Low)as Mem.
assert(Ku:Ya mid key base)by(unfold Ya;rewrite(Ybi _ _ Fr _ _ _ H0 Logic.I);exact K).
rewrite(IHcaller_path Rest base(YQ _ _ _ _ H0 M)Ku Room cell Low);exact Mem.
- apply andb_true_iff in Front as(Fresh&Pure).
assert(Ne:key<>k)by(intro Eq;assert(Q:bool_decide(key=k)=true)by(apply bool_decide_spec;exact Eq);rewrite Q in Fresh;discriminate).
destruct H0 as(vs&Args&L&_);rewrite(proj1 M)in L.
pose proof(Ytn depth _ Pure _ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 M)H1)as Data.
assert(Ku:Ya(set_var k v(set_locals(locals s)mid))key base)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact K).
rewrite(IHcaller_path Rest base(YQ _ _ _ _ H1 M)Ku Room cell Low);exact(f_equal(fun x=>fst x cell)Data).
Qed.
End QaeW.
Module QaeX.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QbX Qaf Qbt ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qag Qcd Qj1 QmV QbH Qau Qad QQ QT QaN QaB Qam QaZ Qay QU Qkc Qaw Qua Qfu QpB QaP Qbb QeA.
Local Opaque evaluate Yh.
Import QCl QdA QFM Qir QcJ Qhi Qaa.
Lemma YdOo {F} (s t:state 64 F)key size tail hp ret:code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->key<>strlit "mark" ->size<dimword 64 ->evaluate(YbIi key size tail,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F),evaluate(tail,u)=(Some(panSem.Return ret),last) /\
code u=Yh/\Ya u(strlit "mark")hp/\Ya u key hp/\
memory u=memory s/\globals u=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w size))) /\
w2n hp+size<=w2n(Yab hp(n2w size)) /\w2n(Yab hp(n2w size))<=w2n Yz/\
(forall k,k<>key ->k<>strlit "mark" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
globals t=globals last/\memory t=memory last/\memaddrs u=memaddrs s.
Proof.
intros C Hp Hi Ne Fit E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(v0&p0&ls0&sh0&mark&z0&t0&_&L0&Mark&E0& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C YOL L0)as ->.
destruct(Yl7(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in*end.
destruct(Ybb _ _ _ _ _ _ _ _ E0)as(vs&p1&ls1&sh1&tmp&z1&t1& [= <-] &L1&Allocate&E1& ->).
unfold lookup_code in L1;rewrite(C:code m=Yh),Yew in L1;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?a)=_=>set(alloc:=a)in*end.
assert(Bytes:Ya alloc(strlit "n")(n2w size))by(unfold alloc,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdU alloc z1 _ tmp C Bytes Allocate)as(base&At&Room&Lim& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as<-.
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
lazymatch type of E1 with evaluate(_,?st)=_=>exists st,t1 end;split;[exact E1|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C)|]].
unfold Ya,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence.
assert(Domain:memaddrs z1=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Allocate)).
do 8(split;[first[reflexivity|assumption|intros k N1 N2;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence]|]);split;[reflexivity|exact Domain].
Qed.
Lemma YdOp {F} (s t:state 64 F)key size tail hp ret:code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->key<>strlit "mark" ->size<dimword 64 ->evaluate(YbIi key size tail,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F),evaluate(tail,u)=(Some(panSem.Return ret),last) /\
code u=Yh/\Ya u(strlit "mark")hp/\Ya u key hp/\
memory u=memory s/\globals u=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w size))) /\
w2n hp+size<=w2n(Yab hp(n2w size)) /\w2n(Yab hp(n2w size))<=w2n Yz/\
(forall k,k<>key ->k<>strlit "mark" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\
globals t=globals last/\memory t=memory last.
Proof.
intros C Hp Hi Ne Fit Run.
destruct(YdOo s t key size tail hp ret C Hp Hi Ne Fit Run)as(u&last&E&Cu&Mark&Buffer&Mem&G&Room&Top&Local&Gt&Mt&_).
exists u,last;repeat first[assumption|split].
Qed.
Lemma YdOq {F} (s t:state 64 F)hp:code s=Yh ->Ya s(strlit "mark")hp ->evaluate(YbIs,s)=(None,t) ->FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\memory t=memory s.
Proof.
intros C Mark E;destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&B&_& ->).
cbn[extra.OPT_MMAP eval local_arg]in Args;rewrite Mark in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,YafJ in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a)in*end.
assert(A:Ya entry(strlit "m")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEN entry z hp rv A B)as(G&W);split;[change(globals(set_locals(locals s)z))with(globals z);rewrite G,FLOOKUP_UPDATE;reflexivity|exact W].
Qed.
Definition YdOr:=match YbIm with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ after))=>after|_=>Skip end.
Theorem YdOs {F} (s t:state 64 F)hp ret:code s=Yh ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->evaluate(Y8k,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp).
Proof.
intros C Hp Hi E;destruct(YdOp s t(strlit "h")32 YbIm hp ret C Hp Hi ltac:(discriminate)eq_refl E)as(u&last&Tail&Cu&Mark&_&_&_&_&_&_&G&_).
destruct(Ybb _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&recid&mid&finish&Args&Look&Sign&T1& ->).
lazymatch type of T1 with evaluate(_,?a)=_=>set(u1:=a)in*end.
destruct(Ybb _ _ _ _ _ _ _ _ T1)as(vs2&pc2&ls2&sh2&ok&mid2&fin2&Args2&Look2&Secp&T2& ->).
lazymatch type of T2 with evaluate(_,?a)=_=>set(u2:=a)in*end.
destruct(YaD YbIs YdOr u2 fin2 ret eq_refl T2)as(v&Release&End).
assert(C1:code u1=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Sign)Cu).
assert(C2:code u2=Yh)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Secp)C1).
assert(M2:Ya u2(strlit "mark")hp)by(unfold u2,u1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Mark).
destruct(YdOq u2 v hp C2 M2 Release)as(Restored&_).
pose proof(Qa2.YbI(strlit "heap_ptr")_(@Qa2.Ybx F _ 1)YdOr eq_refl v fin2 _(eq_trans(evaluate_code_invariant _ _ _ _ Release)C2)End)as Effect.
rewrite G;exact(eq_trans Effect Restored).
Qed.
End QaeX.
Module Qmg.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import option.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaO Qah QfI QBA QQ QJD.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QJ3 QAA QaeU QaeV QaN QJ Qe8 Qvh QaeW QCl QaeX QpB QaB QFM Qay Qhm Qa4 Qfu Qbf Qaa QcJ Qad QhK QoM Qdd QZ Qbb.
Definition YOX:=strlit "out".
Definition YdOt(p:prog 64):=match p with|Store addr _=>match Yyo YOX addr with Some d=>d<=?31|None=>false end|_=>false end.
Lemma YdOu {F} p:YdOt p=true ->@Ycss F YOX 31 p.
Proof.
destruct p;try discriminate;cbn[YdOt].
destruct(Yyo YOX e)as[off|]eqn:A;[|discriminate].
intros Le s t base r M Ptr Fit E cell Low;apply N.leb_le in Le.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yae5 _ _ _ _ _ A Ptr)in E.
destruct(eval s e0);[|injection E as<- <-;reflexivity].
cbn[ValWord]in E;rewrite(proj2 M)in E;destruct(mem_stores _ _ _ _)as[m|]eqn:W;[|injection E as<- <-;reflexivity].
injection E as<- <-;assert(B:w2n base<=w2n(base+n2w off)%w)by(rewrite Yq by lia;lia).
exact(stores_above _ _ _ _ _ B W cell Low).
Qed.
Definition YdOv p:=YdOt p||arithmetic_body(arithmetic_function 2)p.
Lemma YdOw {F} p:YdOv p=true ->@Ycss F YOX 31 p.
Proof.
intro H;apply Bool.orb_true_iff in H as[A|B];[apply YdOu,A|].
intros s t base r M K Room E a Low;exact(f_equal(fun x=>fst x a)
(YTh _(@Ytn F 2)_ B _ _ _(proj1 M)E)).
Qed.
Definition YdOx:=Yi guestFn_u256_to_be32.
Definition YdOy:=match YdOx with Seq p _=>p|_=>Skip end.
Definition YdOz:=match YdOx with Seq _ p=>p|_=>Skip end.
Lemma YdP0 {F}:@Ycss F YOX 31 YdOy.
Proof.
apply(Ycst _ 31 YdOv(arithmetic_function 2) (@YdOw F) (@Ytn F 2)).
vm_compute;reflexivity.
Qed.
Lemma YdP1 {F} (s t:state 64 F)base off value tail ret:off<=24 ->code s=Yh ->Ya s YOX base ->w2n base+32<=dimword 64 ->evaluate(Seq(Call(Some(None,None))(strlit "st_be64")[YaeP YOX off;value])tail,s)=(Some(panSem.Return ret),t) ->exists u,code u=Yh/\Ya u YOX base/\ YOm s u(w2n base)32/\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Bound C P Fit E.
assert(D:FLOOKUP Yh(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yi guestFn_st_be64,One)))by(vm_compute;reflexivity).
pose proof(YaeQ s YOX off base P)as Ptr.
assert(Loc:w2n(base+n2w off)%w=w2n base+off)by(apply Yq;lia).
destruct(YaeV _ _ _ _ _ _ _ _ _ _ _ D C Ptr ltac:(intros st z rv Cst Arg H;apply(st_be64_writes st z(base+n2w off)%w rv(w2n base)32);assumption|| (rewrite Loc;lia))E)as(u&L&Cu&W&Run).
exists u;split;[exact Cu|split;[unfold Ya;rewrite L;exact P|auto]].
Qed.
Lemma YdP2 {F} (s t:state 64 F)base ret:code s=Yh ->Ya s YOX base ->w2n base+32<=dimword 64 ->evaluate(YdOz,s)=(Some(panSem.Return ret),t) ->YOm s t(w2n base)32.
Proof.
intros C P Fit E.
Ltac limb off:=match goal with H:evaluate(_,?st)=_,Code:code ?st=Yh,K:Ya ?st YOX ?base|- _=>let u:=fresh "u" in let Cu:=fresh "Code" in let Pu:=fresh "Ptr" in let W:=fresh "Write" in let T:=fresh "Tail" in
destruct(YdP1 st _ base off _ _ _ ltac:(lia)Code K ltac:(assumption)H)as(u&Cu&Pu&W&T);clear H;eapply YaeW;[exact W|]end.
limb 0;limb 8;limb 16;limb 24;eapply YaeS;eassumption.
Qed.
Theorem YdP3 {F} (s t:state 64 F)base ret:mapped s ->Ya s YOX base ->w2n base+32<=dimword 64 ->evaluate(YdOx,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n base ->memory t cell=memory s cell.
Proof.
intros M Ptr Fit E cell Low;change(evaluate(Seq YdOy YdOz,s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YdOy,s))as[o u]eqn:H.
pose proof(YdP0 s u base o M Ptr ltac:(lia)H cell ltac:(lia))as Fast.
destruct o;[injection E as _<-;exact Fast|].
assert(Pu:Ya u YOX base)by(unfold Ya;rewrite(Ybi YOX YdOy eq_refl _ _ _ H Logic.I);exact Ptr).
destruct(YdP2 _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ H)(proj1 M))Pu Fit E)as(_&Rest).
rewrite(Rest cell(or_introl Low));exact Fast.
Qed.
End Qmg.
Module QnV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal QbX Qae Qad Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qam Qbu Qao Qbg Qa6 Qab QhI Qe3 Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qah Qka QdZ.
Import Qbe Quq Qgk QeU QjV QkX QkP QbU Qbt Qa2 QiX Qki Qqe Qc7 Qa5 QcY Qbl Qum RunInvCont Qot Qs2 Qs7 Qtd Qux Qh7 Qsr Qtw.
Import Qm8 SiteEm Qr0 Qtj QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qhv Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QlP CoreSites3 QqX QhK Qbb QhN QsH QsE Qfb QaU Qtr Qmg Qfv Qak QaG QaL Qbc Qou Qac QJD Qaw QaC QcA Ql8.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yh guestAst evaluate dispatcher.
 
Lemma YdP4 {F} k args q(s t:state 64 F)v:code s=Yh ->evaluate(Seq(panLang.Call(Some(Some(Local,k),None))(strlit "bswap64")args)q,s)=(Some(panSem.Return v),t) ->exists u x,memory u=memory s/\globals u=globals s/\code u=Yh/\FLOOKUP(locals u)k=Some(ValWord x) /\
(forall j,j<>k ->FLOOKUP(locals u)j=FLOOKUP(locals s)j) /\evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call(Some(Some(Local,k),None))(strlit "bswap64")args,s))as[[r|]u]eqn:Cl in E.
- exfalso;injection E as -> ->.
rewrite evaluate_eqn in Cl;cbn[evaluate_body]in Cl.
destruct(extra.OPT_MMAP _ _);[|discriminate Cl];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate Cl].
destruct(clock s=?0);[discriminate Cl|];rewrite fix_clock_evaluate in Cl.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try discriminate Cl.
destruct(negb _);[discriminate Cl|];destruct(is_valid_value _ _ _ _);discriminate Cl.
- destruct(Yrh _ _ _ _ _ Cl)as(vs&pc&ls&sh&val&z&A&L&Run& ->).
assert(Fn:FLOOKUP Yh(strlit "bswap64")=Some([(strlit "x",One)],(Yi guestFn_bswap64,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(YaeU _ _ _ Run)as(x& ->).
pose proof(YaeT(set_locals ls(dec_clock s))_ _ C Run)as Frame.
exists(set_var k(ValWord x)(set_locals(locals s)z)),x.
split;[cbn[memory set_var set_locals];exact(f_equal(@memory 64 F)Frame)|].
split;[cbn[globals set_var set_locals];exact(f_equal(@globals 64 F)Frame)|].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Run);exact C|].
split;[apply YaS|].
split;[intros j N;rewrite YgA by(intro E0;exact(N(eq_sym E0)));reflexivity|exact E].
Qed.
Lemma YdP5 {F}(s t:state 64 F)w q base off x ret:off<=24 ->w2n base+32<=dimword 64 ->Ya s YOX base ->Ya s w x ->evaluate(Seq(panLang.Store(YaeP YOX off)(Var Local w))q,s)=(Some(panSem.Return ret),t) ->exists u,YOm s u(w2n base)32/\locals u=locals s/\code u=code s/\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
intros Bd Fit P W E.
destruct(YcO _ _ _ _ _ _ E)as(u&Write&Tail).
pose proof(YaeQ s YOX off base P)as Ptr.
assert(Loc:w2n(base+n2w off)%w=w2n base+off)by(apply Yq;lia).
destruct(YbK s u _ _ _ x Ptr(W:eval s(Var Local w)=Some(ValWord x))Write)as(_&_&Other).
destruct(Ybl _ _ _ _ Write)as(Lu&Gu).
exists u;split;[|split;[exact Lu|split;[exact(evaluate_code_invariant _ _ _ _ Write)|exact Tail]]].
split;[exact Gu|intros a A;apply Other;intro Eq;subst a;rewrite Loc in A;lia].
Qed.
Lemma YdP6 {F} k sh f args tl(s t:state 64 F):Ql8.ends_in_return tl=true ->evaluate(DecCall k sh f args tl,s)<>(None,t).
Proof.
intros Q E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E].
destruct(evaluate(tl,_))as[[o|]z']eqn:T;[discriminate E|exact(Yaox tl Q _ _ T)].
Qed.
Definition YdP7:prog 64:=match YdOy with If _ p _=>p|_=>panLang.Skip end.
Lemma YdP8 {F}(s u:state 64 F)b n:memory u=memory s ->globals u=globals s ->YOm s u b n.
Proof. intros M G;split;[exact G|intros a _;rewrite M;reflexivity]. Qed.
Lemma YdP9 {F}(s t:state 64 F)base ret:code s=Yh ->Ya s YOX base ->w2n base+32<=dimword 64 ->evaluate(YdP7,s)=(Some(panSem.Return ret),t) ->YOm s t(w2n base)32.
Proof.
intros C P Fit E;cbv[YdP7 YdOy YdOx Yi guestFn_u256_to_be32 body]in E.
destruct(Ybb _ _ _ _ _ _ _ _ E)as(vs&b&ls&sh&rv&z&u0&_&L&Call&Run& ->).
assert(Fn:FLOOKUP Yh(strlit "bswap64")=Some([(strlit "x",One)],(Yi guestFn_bswap64,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(YaeU _ _ _ Call)as(x& ->).
pose proof(YaeT(set_locals ls(dec_clock s))_ _ C Call)as Frame.
lazymatch type of Run with evaluate(_,?st)=_=>set(st0:=st)in Run end.
assert(P0:Ya st0 YOX base)by(unfold st0;apply Yat;[discriminate|exact P]).
assert(W0:Ya st0(strlit "w")x)by apply YaS.
assert(C0:code st0=Yh)by(unfold st0;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Call);exact C).
assert(Ws:YOm s st0(w2n base)32)by(apply YdP8;[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@globals 64 F)Frame)]).
clearbody st0.
destruct(YdP5 st0 _ _ _ base 0 x ret ltac:(lia)Fit P0 W0 Run)as(u1&W1&L1&C1&R1).
rewrite C0 in C1.
destruct(YdP4 _ _ _ u1 _ _ C1 R1)as(u2&x2&M2&G2&C2&H2&K2&R2).
assert(P2:Ya u2 YOX base)by(unfold Ya;rewrite K2 by discriminate;unfold Ya in P0;rewrite L1;exact P0).
destruct(YdP5 u2 _ _ _ base 8 x2 ret ltac:(lia)Fit P2 H2 R2)as(u3&W3&L3&C3&R3).
rewrite C2 in C3.
destruct(YdP4 _ _ _ u3 _ _ C3 R3)as(u4&x4&M4&G4&C4&H4&K4&R4).
assert(P4:Ya u4 YOX base)by(unfold Ya;rewrite K4 by discriminate;rewrite L3;exact P2).
destruct(YdP5 u4 _ _ _ base 16 x4 ret ltac:(lia)Fit P4 H4 R4)as(u5&W5&L5&C5&R5).
rewrite C4 in C5.
destruct(YdP4 _ _ _ u5 _ _ C5 R5)as(u6&x6&M6&G6&C6&H6&K6&R6).
assert(P6:Ya u6 YOX base)by(unfold Ya;rewrite K6 by discriminate;rewrite L5;exact P4).
destruct(YdP5 u6 _ _ _ base 24 x6 ret ltac:(lia)Fit P6 H6 R6)as(u7&W7&L7&C7&R7).
pose proof(YaeS _ _ _ _(w2n base)32 R7)as W8.
assert(Wt:YOm s u0(w2n base)32).
{ eapply YaeW;[exact Ws|eapply YaeW;[exact W1|eapply YaeW;[exact(YdP8 _ _ _ _ M2 G2)|eapply YaeW;[exact W3|eapply YaeW;[exact(YdP8 _ _ _ _ M4 G4)|eapply YaeW;[exact W5|eapply YaeW;[exact(YdP8 _ _ _ _ M6 G6)|eapply YaeW;[exact W7|exact W8]]]]]]]]. }
destruct Wt as(Gt&Mt);split;[unfold YcQ;cbn[globals set_locals];exact Gt|intros a A;unfold YcQ;cbn[memory set_locals];exact(Mt a A)].
Qed.
Theorem YdPA {F}(s t:state 64 F)base ret:code s=Yh ->Ya s YOX base ->w2n base+32<=dimword 64 ->evaluate(YdOx,s)=(Some(panSem.Return ret),t) ->YOm s t(w2n base)32.
Proof.
intros C P Fit E;change(evaluate(Seq YdOy YdOz,s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YdOy,s))as[o u]eqn:H.
pose proof H as H0;cbv[YdOy YdOx Yi guestFn_u256_to_be32 body]in H0.
rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0.
lazymatch type of H0 with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]in H0 end;try(injection H0 as<- <-;discriminate E).
destruct(negb _)in H0.
- change(evaluate(YdP7,s)=(o,u))in H0.
destruct o as[r|];[injection E as -> ->;exact(YdP9 s t base ret C P Fit H0)|].
exfalso;cbv[YdP7 YdOy YdOx Yi guestFn_u256_to_be32 body]in H0;refine(YdP6 _ _ _ _ _ _ _ _ H0);reflexivity.
- rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0;injection H0 as<- <-.
exact(YdP2 s t base ret C P Fit E).
Qed.
 
 
End QnV.
Module Qor.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal QbX Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qbt Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI QcA Qbw QqX SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yh guestAst evaluate dispatcher.
 
Fixpoint nocall(f:mlstring)(p:prog 64):bool:=match p with|Dec _ _ _ b|While _ b=>nocall f b|Seq a b|If _ a b=>nocall f a&&nocall f b|DecCall _ _ g _ b=>negb(bool_decide(g=f)) &&nocall f b|panLang.Call k g _=>negb(bool_decide(g=f)) &&match k with Some(_,Some(_,(_,h)))=>nocall f h|_=>true end|_=>true end.
Lemma nocall_child {F} f p(s:state 64 F)q u:lchild p s q u ->nocall f p=true ->nocall f q=true.
Proof.
destruct 1;cbn[nocall];intro N;try(apply andb_true_iff in N as[N1 N2]);try assumption.
destruct(negb _);assumption.
Qed.
Lemma nocall_reach {F} f p(s:state 64 F)q u:lreach p s q u ->nocall f p=true ->nocall f q=true.
Proof. induction 1 as[|p0 s0 q0 u0 R IH L];intro N;[exact N|exact(nocall_child f _ _ _ _ L(IH N))]. Qed.
Lemma nocall_site f q args:nocall f q=true ->~YN q f args.
Proof.
destruct q;cbn[nocall YN];intros N H;try exact H;destruct H as[->_];apply andb_true_iff in N as[N _];rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N.
Qed.
Lemma lreach_dec {F} x sh e p(s:state 64 F)q u:lreach(Dec x sh e p)s q u ->
(q=Dec x sh e p/\u=s) \/exists v,eval s e=Some v/\lreach p(set_var x v s)q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
inversion L;subst;exists val;split;assumption.
Qed.
 
Lemma dc_gkeep {F} key d f args body ls rt r(z s:state 64 F)k v:code s=Yh ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->preserves_key key d f=true ->FLOOKUP(globals(set_var k v(set_locals(locals s)z)))key=FLOOKUP(globals s)key/\code(set_var k v(set_locals(locals s)z))=Yh.
Proof.
intros C(vs&_&L&_)E P;rewrite C in L;cbn[globals code set_var set_locals].
split;[exact(Ybx key d f P vs body ls rt L(set_locals ls(dec_clock s))z r C E)|rewrite(evaluate_code_invariant _ _ _ _ E);exact C].
Qed.
Lemma YdPB {F} key d c(s w:state 64 F)r:code s=Yh ->evaluate(c,s)=(r,w) ->call_global_check key(preserves_key key d)c=true ->FLOOKUP(globals w)key=FLOOKUP(globals s)key/\code w=Yh.
Proof.
intros C E P;split;[exact(YbI key _(Ybx key d)c P s w r C E)|rewrite(evaluate_code_invariant _ _ _ _ E);exact C].
Qed.
Lemma YdPC {F}(w:state 64 F)v va o kv:FLOOKUP(globals w)(strlit "evm_key_buf")=Some v ->extra.OPT_MMAP(eval(set_var(strlit "key")v w))[Var Local kv;Var Local(strlit "key")]=Some[va;ValWord o] ->FLOOKUP(globals w)(strlit "evm_key_buf")=Some(ValWord o).
Proof.
intros G A;cbn[extra.OPT_MMAP]in A.
destruct(eval _(Var Local kv));[|discriminate A].
assert(Lk:eval(set_var(strlit "key")v w)(Var Local(strlit "key"))=Some v).
{ cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]. }
rewrite Lk in A;injection A as _ ->;exact G.
Qed.
Ltac kb_tail R Here:=apply(nocall_reach(strlit "u256_to_be32"))in R;[exact(False_ind _(nocall_site _ _ _ R Here))|vm_compute;reflexivity].
Ltac kb_dc R Here G C:=let b:=fresh "b" in let ls:=fresh "ls" in let rt:=fresh "rt" in let v:=fresh "v" in let z:=fresh "z" in
let En:=fresh "En" in let E:=fresh "E" in let R':=fresh "R" in
destruct(Yl0 _ _ _ _ _ _ _ _ R)as[(-> &_)|(b&ls&rt&v&z&En&E&_&R')];[notsite Here|];let P:=fresh "P" in lazymatch type of R' with lreach _(set_var ?k _ _)_ _=>pose proof(dc_gkeep(strlit "evm_key_buf")8 _ _ _ _ _ _ _ _ k v C En E)as P end;specialize(P ltac:(vm_compute;reflexivity));destruct P as[G' C'];rewrite G in G';clear G C;rename G' into G,C' into C;clear R;rename R' into R.
Ltac kb_call R Here G C:=let w:=fresh "w" in let E:=fresh "E" in let Rl:=fresh "Rl" in let R':=fresh "R" in
destruct(lreach_seq _ _ _ _ _ R)as[(-> &_)|[Rl|(w&E&R')]];[notsite Here|apply lreach_plain in Rl;rewrite Rl in Here;notsite Here|];let P:=fresh "P" in pose proof(YdPB(strlit "evm_key_buf")8 _ _ _ _ C E)as P;specialize(P ltac:(vm_compute;reflexivity));destruct P as[G' C'];rewrite G in G';clear G C;rename G' into G,C' into C;clear R;rename R' into R.
Ltac kb_finish R Here G:=let v:=fresh "v" in let Ev:=fresh "Ev" in let R2:=fresh "R" in let Rl:=fresh "Rl" in let w:=fresh "w" in
destruct(lreach_dec _ _ _ _ _ _ _ R)as[(-> &_)|(v&Ev&R2)];[notsite Here|];destruct(lreach_seq _ _ _ _ _ R2)as[(-> &_)|[Rl|(w&_&R3)]];[notsite Here| |kb_tail R3 Here];apply YFC in Rl;destruct Rl as(-> & ->);cbn[YN]in Here;destruct Here as[_<-];cbn[eval]in Ev;intros va o A;pose proof(YdPC _ _ va o _ Ev A)as K;rewrite G in K;injection K as ->;reflexivity.
 
Definition YFz:=[guestFn_op_sload;guestFn_op_sstore;guestFn_op_tload;guestFn_op_tstore].
Theorem YdPD {F} fn(e u:state 64 F)q args kb:List.In fn YFz ->code e=Yh ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->lreach(Yi fn)e q u ->YN q(strlit "u256_to_be32")args ->forall va o,extra.OPT_MMAP(eval u)args=Some[va;ValWord o] ->o=kb.
Proof.
intros In C G R Here;unfold YFz in In;cbn[List.In]in In;unfold Yi in R.
destruct In as[<-|[<-|[<-|[<-|[]]]]];cbn[guestFn_op_sload guestFn_op_sstore guestFn_op_tload guestFn_op_tstore body]in R.
- kb_dc R Here G C;kb_finish R Here G.
- kb_call R Here G C;kb_dc R Here G C;kb_dc R Here G C;kb_finish R Here G.
- kb_dc R Here G C;kb_call R Here G C;kb_finish R Here G.
- kb_call R Here G C;kb_dc R Here G C;kb_dc R Here G C;kb_call R Here G C;kb_finish R Here G.
Qed.
 
End Qor.
Module Qkb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal QbX Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qbt Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI QcA Qbw QqX SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yh guestAst evaluate dispatcher.
 
Definition cb_ok {F}(env:list(varname*N))(s:state 64 F):=forall x c,In(x,c)env ->exists p,FLOOKUP(locals s)x=Some(ValWord p) /\w2n p+c<=scratchStart.
Definition ck(pr:varname->bool)(env:list(varname*N)):=filter(fun e=>pr(fst e))env.
Definition cmem(x:varname)(m:N)(env:list(varname*N)):bool:=existsb(fun e=>bool_decide(fst e=x)&&N.leb m(snd e))env.
Definition YdPE(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=if bool_decide(f=strlit "u256_to_be32")then match args with[_;Var Local x]=>cmem x 32 env|_=>false end else true.
Definition cbdc(y:varname)(f:funname)(args:list(exp 64))(env:list(varname*N)):=let e':=ck(neqv y)env in if bool_decide(f=strlit "alloc")then match args with[Const w]=>(y,w2n w)::e' |_=>e' end else e'.
Fixpoint cb(env:list(varname*N))(p:prog 64):bool:=match p with|Seq a b=>cb env a&&cb(ck(fun k=>keeps_local k a)env)b|If _ a b=>cb env a&&cb env b|While _ b=>cb(ck(fun k=>keeps_local k b)env)b|Dec y _ _ b=>cb(ck(neqv y)env)b|DecCall y _ f args b=>YdPE env f args&&cb(cbdc y f args env)b|panLang.Call o f args=>YdPE env f args&&match o with Some(_,Some(_,(key,h)))=>cb(ck(neqv key)env)h|_=>true end|_=>true end.
Lemma ck_sub pr env x c:In(x,c)(ck pr env) ->In(x,c)env/\pr x=true.
Proof. unfold ck;intro H;apply filter_In in H as(I&P);cbn in P;tauto. Qed.
Lemma YdPF pr env:ck pr(ck pr env)=ck pr env.
Proof. unfold ck;induction env as[|e0 env IH];cbn;[reflexivity|];destruct(pr(fst e0))eqn:H;cbn;[rewrite H,IH|];reflexivity||exact IH. Qed.
Lemma YdPG {F}(s u:state 64 F)env pr:cb_ok env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->cb_ok(ck pr env)u.
Proof. intros O K x c I;destruct(ck_sub pr env x c I)as(I' &Px);rewrite(K x Px);exact(O x c I'). Qed.
Section CTracker.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yh.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
 
End CTracker.
 
End Qkb.
Module QaeY.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QJ QT QN Qad Qaw QbI.
Open Scope N_scope.
Local Opaque evaluate Yh.
Theorem YdPH {F}(x z:state 64 F)args b ls rt(nv:word 64)v(floor:N):code x=Yh ->entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] ->
(exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\floor<=w2n hp<=scratchStart) ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p/\floor<=w2n p/\w2n p+w2n nv<=scratchStart.
Proof.
intros C(vs&A' &L&_)A(hp&Hp&Low&Hle)E;rewrite A in A';injection A' as<-.
rewrite C in L;destruct(Yd2 _ _ _ _ _ _ _ _ Yew L)as(m&Eq&Arg& ->).
injection Eq as<-.
assert(Ce:code(set_locals ls(dec_clock x))=Yh)by exact C.
destruct(YdU(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p&Hp' &Room&Upper& -> &_&_).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as<-.
exists hp;split;[reflexivity|split;[exact Low|]].
change(w2n Yz)with 2952790016 in*;change scratchStart with 2952790016 in*;specialize(Room Hle);lia.
Qed.
End QaeY.
Module QtO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal QbX Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qbt Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI QcA Qbw QqX SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yh guestAst evaluate dispatcher.
Lemma YdPI {F} g args(s w:state 64 F):evaluate(panLang.Call(Some(None,None))g args,s)<>(Some Continue,w).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try discriminate E;destruct(negb _);discriminate E.
Qed.
Lemma YdPJ {F} t sh f g args(s u:state 64 F)r iv:t<>strlit "i" ->keeps_local(strlit "i")(panLang.Call(Some(None,None))g args)=true ->FLOOKUP(locals s)(strlit "i")=Some(ValWord iv) ->evaluate(DecCall t sh f[] (Seq(panLang.Call(Some(None,None))g args)(Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)]))),s)=(r,u) ->
(r=None \/r=Some Continue) ->FLOOKUP(locals u)(strlit "i")=Some(ValWord(iv+n2w 1)%w).
Proof.
intros Nt Kc Li E R.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|injection E as<- _;destruct R as[R|R];discriminate R].
destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as<- _;destruct R as[R|R];discriminate R].
destruct(clock s=?0);[injection E as<- _;destruct R as[R|R];discriminate R|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try(injection E as<- _;destruct R as[R|R];discriminate R).
all:try(destruct(negb _);injection E as<- _;destruct R as[R|R];discriminate R).
destruct(_&&_)%bool;[|injection E as<- _;destruct R as[R|R];discriminate R].
lazymatch type of E with context[evaluate(?p,?x)]=>destruct(evaluate(p,x))as[o z']eqn:T end;injection E as<- <-.
rewrite evaluate_eqn in T;cbn[evaluate_body]in T;rewrite ?fix_clock_evaluate in T.
lazymatch type of T with context[evaluate(?p,?x)]=>destruct(evaluate(p,x))as[[res2|]w]eqn:Tc end.
{ injection T as<- _;destruct R as[R|R];[discriminate R|injection R as ->;exfalso;exact(YdPI _ _ _ _ Tc)]. }
pose proof(YeJ(strlit "i")(_,_)Kc None w Tc(or_introl eq_refl))as Lw;cbn[snd]in Lw.
rewrite YgA in Lw by(intro Q;exact(Nt Q));cbn[locals set_locals]in Lw;rewrite Li in Lw.
rewrite evaluate_eqn in T;cbn[evaluate_body eval extra.OPT_MMAP]in T;rewrite Lw in T.
cbn in T;destruct(is_valid_value _ _ _ _)in T;[injection T as<- Hz|injection T as<- _;destruct R as[R|R];discriminate R].
assert(Lz:FLOOKUP(locals z')(strlit "i")=Some(ValWord(iv+n2w 1)%w)).
{ rewrite<-Hz;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[|contradiction N0;reflexivity].
rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(FLOOKUP(locals s)t);cbn[set_locals locals];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];
(destruct(decide _)as[Q|_];[exfalso;exact(Nt Q)|exact Lz]).
Qed.
 
Lemma YdPK {F} root(e:state 64 F)p s q u:lreach root e p s ->lreach p s q u ->
(q=p/\u=s) \/exists r w,lchild p s r w/\lreach root e r w/\lreach r w q u.
Proof.
intros Rt R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
exists r,w;split;[exact L|split;[exact(lrs _ _ _ _ _ _ Rt L)|exact R']].
Qed.
Lemma YdPL {F} root(e:state 64 F)k sh f args tl s q u:lreach root e(DecCall k sh f args tl)s ->lreach(DecCall k sh f args tl)s q u ->
(q=DecCall k sh f args tl/\u=s) \/exists body ls rt val z,entry_call s f args body ls rt/\
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
lreach root e tl(set_var k val(set_locals(locals s)z)) /\lreach tl(set_var k val(set_locals(locals s)z))q u.
Proof.
intros Rt R;destruct(YdPK _ _ _ _ _ _ Rt R)as[E|(r&w&L&Rt' &R')];[left;exact E|right].
inversion L;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.
Lemma rl_seq {F} root(e:state 64 F)a b s q u:lreach root e(Seq a b)s ->lreach(Seq a b)s q u ->
(q=Seq a b/\u=s) \/lreach a s q u \/exists w,evaluate(a,s)=(None,w) /\lreach root e b w/\lreach b w q u.
Proof.
intros Rt R;destruct(YdPK _ _ _ _ _ _ Rt R)as[E|(r&w&L&Rt' &R')];[left;exact E|right].
inversion L;subst;[left;exact R'|right;exists w;split;[assumption|split;assumption]].
Qed.
Lemma rl_dec {F} root(e:state 64 F)x sh ex p s q u:lreach root e(Dec x sh ex p)s ->lreach(Dec x sh ex p)s q u ->
(q=Dec x sh ex p/\u=s) \/exists v,eval s ex=Some v/\lreach root e p(set_var x v s) /\lreach p(set_var x v s)q u.
Proof.
intros Rt R;destruct(YdPK _ _ _ _ _ _ Rt R)as[E|(r&w&L&Rt' &R')];[left;exact E|right].
inversion L;subst;exists val;split;[assumption|split;assumption].
Qed.
 
Lemma YdPM {F} g p(s:state 64 F)(Inv:state 64 F->Prop)q u:Inv s ->
(forall x y r w,Inv x ->eval x g=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(p,dec_clock x)=(r,y) ->(r=None \/r=Some Continue) ->Inv y) ->lreach(While g p)s q u ->(q=While g p/\Inv u) \/exists x w,Inv x/\eval x g=Some(ValWord w) /\w<>n2w 0/\lreach p(dec_clock x)q u.
Proof.
intros I0 Step R;induction R as[|p0 s0 q u R IH L];[left;split;[reflexivity|exact I0]|].
destruct IH as[(-> &I1)|(x&w&Ix&G&Nz&Rp)].
- inversion L;subst;[right;exists s0,w;split;[exact I1|split;[assumption|split;[assumption|apply lr0]]]|left;split;[reflexivity|eapply Step;eassumption]].
- right;exists x,w;split;[exact Ix|split;[exact G|split;[exact Nz|exact(lrs _ _ _ _ _ _ Rp L)]]].
Qed.
Lemma wmul32(a:word 64):w2n a<=4 ->w2n(a*n2w 32)%w=w2n a*32.
Proof. intro H;unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 32:word 64))with 32;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. Qed.
Lemma YaJN {F}(s:state 64 F)k(iv:word 64):FLOOKUP(locals s)k=Some(ValWord iv) ->eval s(Panop Mul[Var Local k;Const(n2w 32)])=Some(ValWord(iv*n2w 32)%w).
Proof.
intro L;cbn[eval extra.OPT_MMAP];rewrite L.
reflexivity.
Qed.
Lemma YdPN {F}(s:state 64 F)(nt:word 64):FLOOKUP(locals s)(strlit "ntopics")=Some(ValWord nt) ->extra.OPT_MMAP(eval s)[Op asm.Add[Panop Mul[Var Local(strlit "ntopics");Const(n2w 32)];Const(n2w 8)]]=Some[ValWord(nt*n2w 32+n2w 8)%w].
Proof.
intro L;cbn[extra.OPT_MMAP eval];rewrite L;cbn.
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma less_self {F}(s:state 64 F)a b(w x:word 64):FLOOKUP(locals s)a=Some(ValWord w) ->FLOOKUP(locals s)b=Some(ValWord x) ->eval s(Cmp asm.Less(Var Local a)(Var Local b))=Some(ValWord(if asm.word_cmp asm.Less w x then n2w 1 else n2w 0)).
Proof. intros La Lb;cbn[eval];rewrite La,Lb;reflexivity. Qed.
Lemma YdPO {F}(x:state 64 F)(iv nt w:word 64):FLOOKUP(locals x)(strlit "i")=Some(ValWord iv) ->FLOOKUP(locals x)(strlit "ntopics")=Some(ValWord nt) ->eval x(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "ntopics")))=Some(ValWord w) ->w<>n2w 0 ->w2n iv<=w2n nt ->w2n iv<w2n nt.
Proof.
intros Li Ln G Nz Le;rewrite(less_self x _ _ iv nt Li Ln)in G;injection G as G.
assert(Ne:w2n iv<>w2n nt).
{ intro Q;apply w2n_11 in Q;subst iv;cbn[asm.word_cmp]in G.
destruct(word_lt nt nt)eqn:Q;[exact(WORD_LESS_REFL nt Q)|exact(Nz(eq_sym G))]. }
lia.
Qed.
Ltac lg_dc R Rt Here Ln:=let b:=fresh "b" in let ls:=fresh "ls" in let rt:=fresh "rt" in let v:=fresh "v" in let z:=fresh "z" in
let En:=fresh "En" in let E:=fresh "E" in let R':=fresh "R" in let Rt':=fresh "Rt" in let Ln':=fresh "Ln" in
destruct(YdPL _ _ _ _ _ _ _ _ _ _ Rt R)as[(-> &_)|(b&ls&rt&v&z&En&E&Rt' &R')];[notsite Here|];lazymatch type of R' with lreach _ ?s1 _ _=>assert(Ln':FLOOKUP(locals s1)(strlit "ntopics")=FLOOKUP(locals s1)(strlit "ntopics"))by reflexivity end;rewrite YkR in Ln' at 2 by discriminate;rewrite Ln in Ln';clear R Rt Ln En E;rename R' into R,Rt' into Rt,Ln' into Ln.
Ltac lg_seq R Rt Here Ln:=let w:=fresh "w" in let E:=fresh "E" in let Rl:=fresh "Rl" in let R':=fresh "R" in let Rt':=fresh "Rt" in let Ln':=fresh "Ln" in
destruct(rl_seq _ _ _ _ _ _ _ Rt R)as[(-> &_)|[Rl|(w&E&Rt' &R')]];[notsite Here|kb_tail Rl Here|];lazymatch type of E with evaluate(?a,?s0)=_=>pose proof(YeJ(strlit "ntopics")(a,s0)ltac:(vm_compute;reflexivity)None w E(or_introl eq_refl))as Ln' end;cbn[snd]in Ln';rewrite Ln in Ln';clear R Rt Ln E;rename R' into R,Rt' into Rt,Ln' into Ln.
 
Import QaeY.
Theorem YdPP {F}(e u:state 64 F)q args nt(floor:N):code e=Yh ->FLOOKUP(locals e)(strlit "ntopics")=Some(ValWord nt) ->w2n nt<=4 ->
(forall y sh args tl(s:state 64 F),lreach(Yi guestFn_op_log)e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\floor<=w2n hp<=scratchStart) ->lreach(Yi guestFn_op_log)e q u ->YN q(strlit "u256_to_be32")args ->forall va o,extra.OPT_MMAP(eval u)args=Some[va;ValWord o] ->floor<=w2n o/\w2n o+32<=scratchStart.
Proof.
intros C Ln Nt HA R Here.
pose proof(lr0(Yi guestFn_op_log)e)as Rt.
unfold Yi in R,Rt,HA;cbn[guestFn_op_log body]in R,Rt,HA.
lg_dc R Rt Here Ln;lg_dc R Rt Here Ln;lg_seq R Rt Here Ln.
lg_dc R Rt Here Ln;lg_dc R Rt Here Ln;lg_dc R Rt Here Ln;lg_dc R Rt Here Ln.
lg_seq R Rt Here Ln;lg_seq R Rt Here Ln.
 
pose proof(Yc2 _ _ _ _ C Rt)as Cs;pose proof(HA _ _ _ _ _ Rt)as Heap.
destruct(YdPL _ _ _ _ _ _ _ _ _ _ Rt R)as[(-> &_)|(ba&lsa&rta&va0&za&Ena&Ea&Rt2&R2)];[notsite Here|].
destruct(YdPH _ za _ ba lsa rta(nt*n2w 32+n2w 8)%w va0 floor Cs Ena(YdPN _ nt Ln)Heap Ea)as(tp& -> &Low&Bd).
rewrite wadd in Bd by(rewrite wmul32 by exact Nt;change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;lia).
rewrite wmul32 in Bd by exact Nt;change(w2n(n2w 8:word 64))with 8 in Bd.
set(s2:=set_var(strlit "topics")_ _)in Rt2,R2.
assert(Lt2:FLOOKUP(locals s2)(strlit "topics")=Some(ValWord tp))by exact(Yrs _ _ _ _).
assert(Ln2:FLOOKUP(locals s2)(strlit "ntopics")=Some(ValWord nt))by(unfold s2;rewrite YkR by discriminate;exact Ln).
clearbody s2;clear R Rt Heap Ena Ea.
 
destruct(rl_dec _ _ _ _ _ _ _ _ _ Rt2 R2)as[(-> &_)|(vz&Ev0&Rt3&R3)];[notsite Here|].
cbn[eval]in Ev0;injection Ev0 as<-.
destruct(rl_seq _ _ _ _ _ _ _ Rt3 R3)as[(-> &_)|[Rw|(w4&_&_&R4)]];[notsite Here| |kb_tail R4 Here].
clear Rt2 R2 Rt3 R3.
set(Inv:=fun x:state 64 F=>FLOOKUP(locals x)(strlit "topics")=Some(ValWord tp) /\FLOOKUP(locals x)(strlit "ntopics")=Some(ValWord nt) /\
exists iv,FLOOKUP(locals x)(strlit "i")=Some(ValWord iv) /\w2n iv<=w2n nt).
assert(I0:Inv(set_var(strlit "i")(ValWord(n2w 0))s2)).
{ split;[rewrite YgA by discriminate;exact Lt2|split;[rewrite YgA by discriminate;exact Ln2|]].
exists(n2w 0);split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|].
change(w2n(n2w 0:word 64))with 0;lia. }
assert(Step:forall x y r w,Inv x ->eval x(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "ntopics")))=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(DecCall(strlit "t")(Comb[One;One;One;One])(strlit "stack_pop")[]
(Seq(panLang.Call(Some(None,None))(strlit "u256_to_be32")[Var Local(strlit "t");Op asm.Add[Var Local(strlit "topics");Panop Mul[Var Local(strlit "i");Const(n2w 32)]]])
(Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)]))),dec_clock x)=(r,y) ->(r=None \/r=Some Continue) ->Inv y).
{ intros xq yq rq wq(Lt&Ln' &iv&Li&Le)G Nz _ Ev Rr.
pose proof(YdPO xq iv nt wq Li Ln' G Nz Le)as Lt'.
assert(NE:Y71 rq)by(destruct Rr as[-> | ->];[left|right;right];reflexivity).
lazymatch type of Ev with evaluate(?pb,_)=_=>split;[rewrite(YeJ(strlit "topics")(pb,dec_clock xq)ltac:(vm_compute;reflexivity)rq yq Ev NE);exact Lt|];split;[rewrite(YeJ(strlit "ntopics")(pb,dec_clock xq)ltac:(vm_compute;reflexivity)rq yq Ev NE);exact Ln'|]end.
exists(iv+n2w 1)%w;split.
- refine(YdPJ _ _ _ _ _(dec_clock xq)yq rq iv _ _ Li Ev Rr);[discriminate|vm_compute;reflexivity].
- rewrite wadd by(change(w2n(n2w 1:word 64))with 1;change(dimword 64)with 18446744073709551616;lia).
change(w2n(n2w 1:word 64))with 1;lia. }
destruct(YdPM _ _ _ Inv _ _ I0 Step Rw)as[(-> &_)|(xq&wq& (Lt&Ln' &iv&Li&Le) &G&Nz&Rp)];[notsite Here|].
pose proof(YdPO xq iv nt wq Li Ln' G Nz Le)as Lt'.
destruct(Yl0 _ _ _ _ _ _ _ _ Rp)as[(-> &_)|(bq&lsq&rtq&vq&zq&Enq&Eq&_&R1)];[notsite Here|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> &_)|[Rl|(wq2&_&Rq2)]];[notsite Here| |apply YK1 in Rq2;[rewrite Rq2 in Here;notsite Here|intros rl0 wl0 Ll0;inversion Ll0]].
apply YFC in Rl;destruct Rl as(-> & ->);cbn[YN]in Here;destruct Here as[_<-].
intros va o A.
set(s1:=set_var _ _ _)in A.
assert(Lt1:FLOOKUP(locals s1)(strlit "topics")=Some(ValWord tp))by(unfold s1;rewrite YkR by discriminate;exact Lt).
assert(Li1:FLOOKUP(locals s1)(strlit "i")=Some(ValWord iv))by(unfold s1;rewrite YkR by discriminate;exact Li).
cbn[extra.OPT_MMAP]in A;destruct(eval s1(Var Local(strlit "t")));[|discriminate A].
destruct(eval s1(Op asm.Add _))as[ov|]eqn:Ao;[|discriminate A];injection A as _ ->.
destruct(YIw _ _ _ _ Ao)as(a1&b1' &A1&B1&Ed);injection Ed as ->.
cbn[eval]in A1;rewrite Lt1 in A1;injection A1 as<-.
rewrite(YaJN s1 _ iv Li1)in B1;injection B1 as<-.
change scratchStart with 2952790016 in*.
rewrite wadd by(rewrite wmul32 by lia;change(dimword 64)with 18446744073709551616;lia).
rewrite wmul32 by lia;lia.
Qed.
 
End QtO.
Module QoW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal QbX Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qbt Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI QcA Qbw QqX SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yh guestAst evaluate dispatcher.
 
Lemma YdPQ {F} key d p(s:state 64 F)q u:code s=Yh ->call_global_check key(preserves_key key d)p=true ->lchild p s q u ->call_global_check key(preserves_key key d)q=true/\FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intros C A L;destruct L;cbn[call_global_check]in A;repeat rewrite andb_true_iff in A.
- split;[exact A|reflexivity].
- split;[tauto|reflexivity].
- split;[tauto|exact(YbI key _(Ybx key d)p(proj1 A)s u None C H)].
- split;[destruct(negb _);tauto|reflexivity].
- split;[exact A|reflexivity].
- split;[cbn[call_global_check];exact A|exact(YbI key _(Ybx key d)p A(dec_clock s)u r C H2)].
- destruct dst as[[[|]nm]|];cbn[call_global_check]in A;try discriminate A;apply andb_true_iff in A as[Pf Ah];
(split;[exact Ah|]);destruct H as(vs&_&Lk&_);rewrite C in Lk;cbn[globals set_var set_locals];exact(Ybx key d f Pf vs body ls rt Lk(set_locals ls(dec_clock s))u _ C H0).
- destruct A as[Pf Aq];split;[exact Aq|];destruct H as(vs&_&Lk&_);rewrite C in Lk;cbn[globals set_var set_locals].
exact(Ybx key d f Pf vs body ls rt Lk(set_locals ls(dec_clock s))u _ C H0).
Qed.
Lemma YdPR {F} key d root(e:state 64 F)q u:code e=Yh ->call_global_check key(preserves_key key d)root=true ->lreach root e q u ->FLOOKUP(globals u)key=FLOOKUP(globals e)key.
Proof.
intros C A R;enough(H:call_global_check key(preserves_key key d)q=true/\FLOOKUP(globals u)key=FLOOKUP(globals e)key)by exact(proj2 H).
induction R as[|p s q u R IH L];[split;[exact A|reflexivity]|].
destruct IH as[Ap Gs];destruct(YdPQ key d p s q u(Yc2 _ _ _ _ C R)Ap L)as[Aq Gu];split;[exact Aq|rewrite Gu;exact Gs].
Qed.
 
Section PTracker.
Variable tgt:funname.
Variable pos:nat.
Definition YdPS(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=if bool_decide(f=tgt)then match nth_error args pos with Some(Var Local x)=>cmem x 32 env|_=>false end else true.
Fixpoint pb(env:list(varname*N))(p:prog 64):bool:=match p with|Seq a b=>pb env a&&pb(ck(fun k=>keeps_local k a)env)b|If _ a b=>pb env a&&pb env b|While _ b=>pb(ck(fun k=>keeps_local k b)env)b|Dec y _ _ b=>pb(ck(neqv y)env)b|DecCall y _ f args b=>YdPS env f args&&pb(cbdc y f args env)b|panLang.Call o f args=>YdPS env f args&&match o with Some(_,Some(_,(key,h)))=>pb(ck(neqv key)env)h|_=>true end|_=>true end.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yh.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma YdPT env p(s:state 64 F)q u:lreach b e p s ->pb env p=true ->cb_ok env s ->lchild p s q u ->exists env',pb env' q=true/\cb_ok env' u.
Proof.
intros At A O L;pose proof(Yc2 b e p s C At)as Cs.
destruct L;cbn[pb]in A;repeat rewrite andb_true_iff in A.
- exists(ck(neqv x)env);split;[exact A|apply(YdPG s _ env _ O);intros k K;apply YgA;exact(Yr2 x k K)].
- exists env;split;[tauto|exact O].
- exists(ck(fun k=>keeps_local k p)env);split;[tauto|apply(YdPG s u env _ O)].
intros k K;exact(YeJ k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(ck(fun k=>keeps_local k p)env);split;[exact A|apply(YdPG s _ env _ O);intros k K;reflexivity].
- exists(ck(fun k=>keeps_local k p)env);split;[cbn[pb];rewrite YdPF;exact A|].
apply(YdPG s u env _ O);intros k K.
rewrite(YeJ k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- destruct A as(_&A);exists(ck(neqv key)env);split;[exact A|apply(YdPG s _ env _ O)].
intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity.
- destruct A as(_&A);exists(cbdc key f args env);split;[exact A|].
assert(Keep:cb_ok(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(YdPG s _ env _ O);intros k K;rewrite YgA by exact(Yr2 key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct a0;try exact Keep.
assert(Ar':extra.OPT_MMAP(eval s)[Const w]=Some[ValWord w])by reflexivity.
destruct(YdOO s u _ body ls rt w val Cs H Ar'(HA key sh _ q s At)H0)as(pp& -> &Bd).
intros x0 c0[Eq|I].
+injection Eq as<- <-;exists pp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Bd].
+exact(Keep x0 c0 I).
Qed.
Theorem YdPU env q(u:state 64 F):pb env b=true ->cb_ok env e ->lreach b e q u ->exists env',pb env' q=true/\cb_ok env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' &A' &O');exact(YdPT env' p s q u R A' O' L).
Qed.
Corollary YdPV q(u:state 64 F)args:pb[]b=true ->lreach b e q u ->YN q tgt args ->forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs pos=Some(ValWord o) ->w2n o+32<=scratchStart.
Proof.
intros A R Here vs o Ev Nv;destruct(YdPU[]q u A(fun x c I=>match I with end)R)as(env&Aq&O).
assert(S:YdPS env tgt args=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[pb]in Aq;apply andb_true_iff in Aq;tauto. }
unfold YdPS in S;rewrite(proj2(bool_decide_spec _)eq_refl)in S.
destruct(nth_error args pos)as[ex|]eqn:Na;[|discriminate S];destruct ex;try discriminate S;destruct v;try discriminate S.
unfold cmem in S;apply existsb_exists in S as([x' c'] &I&Q);apply andb_true_iff in Q as(Q1&Q2);apply bool_decide_spec in Q1;apply N.leb_le in Q2;cbn in Q1,Q2;subst x'.
destruct(O _ _ I)as(p&Lx&Bd).
assert(Ex:forall xs ys,extra.OPT_MMAP(eval u)xs=Some ys ->forall k ex y,nth_error xs k=Some ex ->nth_error ys k=Some y ->eval u ex=Some y).
{ induction xs as[|x0 xs IH];intros ys M k ex y N1 N2;[destruct k;discriminate N1|].
cbn[extra.OPT_MMAP]in M;destruct(eval u x0)as[y0|]eqn:E0;[|discriminate M].
destruct(extra.OPT_MMAP(eval u)xs)as[ys'|]eqn:M';[|discriminate M];cbn in M;injection M as<-.
destruct k as[|k];cbn in N1,N2;[injection N1 as<-;injection N2 as<-;exact E0|exact(IH ys' eq_refl k ex y N1 N2)]. }
pose proof(Ex args vs Ev pos _ _ Na Nv)as Eo;cbn[eval]in Eo;rewrite Lx in Eo;injection Eo as ->;lia.
Qed.
End PTracker.
 
 
End QoW.
Module Qd0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa2 Qbt Qbk QdL Qi7 QaP QoW Qap QZ QY QaF Qjx Qeh QaK QaJ FrameIterationWork QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA Qc0 Qbo QQ ProtectedGlobal QbX Qae Qaa.
Import Qdv Qf5 Qkz QkM QdH QY QZ Qhy QeF Qe0 Qbu Qao Qbg Qa6 Qab Qaf Qei Qe5 QbD QaJ Qlv QaE Qat Qbn Qka QdZ.
Import Quq Qgk QjV QkX QkP QbU Qa2 QiX Qki Qqe Qc7 Qum RunInvCont Qot Qux Qh7 Qtw.
Import SiteEm Qr0 QsF Qix Qkp QkV Qmz Qax Qdu Qtk PlacedSites Qmo QoZ HandlerFam3 Qq3 Qs3 Qag QrG CoreSites2 QsB Qtg Qnr QqR QoI QhN QsH QsE Qfb QaU Qad Qau Qaw QbI QcA Qbw SiteTracker Qti Qo5 QnY Qsp Qak Qih QeU QhI Qbe Qs7 Qs2 Qhv Qsr Qam Qah Qrt Qio Qe3 QrX Qtd QcY Qbl QlP Qa5 Qeq QnV Qor Qkb QtO QsK QfH QeA QaZ QaP QoW QtB Qmg QhK Qbb Qtr QsN Qtj Qm8 CoreSites3 QaY QaB QqX Qbt.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yh guestAst evaluate dispatcher.
 
Lemma seq_none {F} p q(s w:state 64 F):evaluate(Seq p q,s)=(None,w) ->exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(None,w).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]m]eqn:P;[injection E as E _;discriminate E|exists m;split;[reflexivity|exact E]].
Qed.
Lemma YHm {F} k ex(s w:state 64 F):evaluate(Assign Local k ex,s)=(None,w) ->exists v,eval s ex=Some v/\w=set_var k v s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[v|];[|discriminate E].
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as<-;exists v;split;reflexivity.
Qed.
Lemma YdPW {F} g p(s w:state 64 F):evaluate(If g p panLang.Skip,s)=(None,w) ->exists gv,eval s g=Some(ValWord gv) /\((gv<>n2w 0/\evaluate(p,s)=(None,w)) \/(gv=n2w 0/\w=s)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[gv]| |]|];try discriminate E;exists gv;split;[reflexivity|].
destruct(bool_decide(gv=n2w 0))eqn:Bd;cbn[negb]in E.
- right;apply bool_decide_spec in Bd;split;[exact Bd|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;reflexivity].
- left;split;[intro Z;rewrite(proj2(bool_decide_spec _)Z)in Bd;discriminate Bd|exact E].
Qed.
Lemma cmp_eval {F}(s:state 64 F)c x y(a b:word 64):FLOOKUP(locals s)x=Some(ValWord a) ->FLOOKUP(locals s)y=Some(ValWord b) ->eval s(Cmp c(Var Local x)(Var Local y))=Some(ValWord(if asm.word_cmp c a b then n2w 1 else n2w 0)).
Proof. intros La Lb;cbn[eval];rewrite La,Lb;reflexivity. Qed.
Lemma YdPX(c:asm.cmp)(a b g:word 64):(if asm.word_cmp c a b then n2w 1 else n2w 0)=g ->g<>n2w 0 ->asm.word_cmp c a b=true.
Proof. destruct(asm.word_cmp c a b);[reflexivity|intros<- N;contradiction N;reflexivity]. Qed.
Lemma YdPY(c:asm.cmp)(a b g:word 64):(if asm.word_cmp c a b then n2w 1 else n2w 0)=g ->g=n2w 0 ->asm.word_cmp c a b=false.
Proof. destruct(asm.word_cmp c a b);[intros<- Z;vm_compute in Z;discriminate Z|reflexivity]. Qed.
Lemma Yti {F}(s:state 64 F)k v x:k<>x ->FLOOKUP(locals(set_var k v s))x=FLOOKUP(locals s)x.
Proof. intro N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[contradiction|reflexivity]. Qed.
Lemma YnN {F}(s:state 64 F)k v:FLOOKUP(locals(set_var k v s))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]. Qed.
Lemma op_word {F}(s:state 64 F)op es v:eval s(Op op es)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(EVERY _ _);[|discriminate].
destruct(wordLang.word_op _ _)as[w|];[|discriminate];intro E;injection E as<-;exists w;reflexivity.
Qed.
Lemma YdPZ {F}(u z:state 64 F)args p ls rt o a:code u=Yh ->entry_call u(strlit "memcpy")args p ls rt ->YdOL u args a ->evaluate(p,set_locals ls(dec_clock u))=(o,z) ->memory z a=memory u a.
Proof.
intros Cu En Av Run.
exact(Yg3 p(set_locals ls(dec_clock u))a Cu(YdOM u args p ls rt a Cu En Av)(p,set_locals ls(dec_clock u))(reached_root _ _)(Qbt.checked_callee _ _ _ _ _ _ Cu En)o z Run).
Qed.
 
 
Fixpoint nobind(k:varname)(p:prog 64):bool:=match p with|Dec x _ _ b|DecCall x _ _ _ b=>negb(bool_decide(k=x)) &&nobind k b|While _ b=>nobind k b|Seq a b|If _ a b=>nobind k a&&nobind k b|panLang.Call(Some(_,Some(_,(_,h))))_ _=>nobind k h|_=>true end.
Lemma YdPa {F} k p(s:state 64 F)q u:keeps_local k p&&nobind k p=true ->lchild p s q u ->keeps_local k q&&nobind k q=true/\FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros A L;destruct L;cbn[keeps_local nobind]in A;repeat rewrite andb_true_iff in A.
- split;[apply andb_true_iff;tauto|apply YgA;intro Q;subst;destruct A as(_&N&_);rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N].
- split;[apply andb_true_iff;tauto|reflexivity].
- split;[apply andb_true_iff;tauto|exact(YeJ k(p,s)(proj1(proj1 A))None u H(or_introl eq_refl))].
- split;[destruct(negb _);apply andb_true_iff;tauto|reflexivity].
- split;[apply andb_true_iff;tauto|reflexivity].
- split;[cbn[keeps_local nobind];apply andb_true_iff;tauto|].
exact(YeJ k(p,dec_clock s)(proj1 A)r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity)).
- destruct dst as[[[|]nm]|];cbn[keeps_local nobind]in A;repeat rewrite andb_true_iff in A;
(split;[apply andb_true_iff;tauto|]);rewrite YgA;try reflexivity;intro Q;subst;decompose[and]A;match goal with H:negb(bool_decide(@eq _ ?x0 ?x0))=true|- _=>rewrite bool_decide_eq_true_2 in H by reflexivity;discriminate H end.
- split;[apply andb_true_iff;tauto|].
rewrite YgA;[reflexivity|intro Q;subst;destruct A as(_&N&_);rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N].
Qed.
Lemma YiR {F} k root(e:state 64 F)q u:keeps_local k root&&nobind k root=true ->lreach root e q u ->FLOOKUP(locals u)k=FLOOKUP(locals e)k.
Proof.
intros A R;enough(H:keeps_local k q&&nobind k q=true/\FLOOKUP(locals u)k=FLOOKUP(locals e)k)by exact(proj2 H).
induction R as[|p s q u R IH L];[split;[exact A|reflexivity]|].
destruct IH as[Ap Gs];destruct(YdPa k p s q u Ap L)as[Aq Gu];split;[exact Aq|rewrite Gu;exact Gs].
Qed.
 
Fixpoint allcalls(f:funname)(p:prog 64):list(list(exp 64)):=match p with|Dec _ _ _ b|While _ b=>allcalls f b|Seq a b|If _ a b=>allcalls f a++allcalls f b|DecCall _ _ g args b=>(if bool_decide(g=f)then[args]else[])++allcalls f b|panLang.Call k g args=>(if bool_decide(g=f)then[args]else[])++match k with Some(_,Some(_,(_,h)))=>allcalls f h|_=>[]end|_=>[]end.
Lemma YdPb {F} f p(s:state 64 F)q u:lchild p s q u ->forall x,In x(allcalls f q) ->In x(allcalls f p).
Proof.
destruct 1;intros y I;cbn[allcalls];rewrite ?in_app_iff;auto.
destruct(negb _);auto.
Qed.
Lemma YfF {F} f root(e:state 64 F)q u args:lreach root e q u ->YN q f args ->In args(allcalls f root).
Proof.
intros R Here;enough(H:forall x,In x(allcalls f q) ->In x(allcalls f root)).
{ apply H;destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[allcalls];rewrite bool_decide_eq_true_2 by reflexivity;apply in_or_app;left;left;reflexivity. }
clear Here;induction R as[|p s q u R IH L];[auto|intros x I;exact(IH x(YdPb f p s q u L x I))].
Qed.
Lemma mmap_nth {A B}(f:A->option B)xs ys k x:extra.OPT_MMAP f xs=Some ys ->nth_error xs k=Some x ->exists y,nth_error ys k=Some y/\f x=Some y.
Proof.
revert ys k;induction xs as[|x0 xs IH];intros ys k M N;[destruct k;discriminate N|].
cbn[extra.OPT_MMAP]in M;destruct(f x0)as[y0|]eqn:E0;[|discriminate M].
destruct(extra.OPT_MMAP f xs)as[ys'|]eqn:M';[|discriminate M];cbn in M;injection M as<-.
destruct k as[|k];cbn in N|-*;[injection N as<-;exists y0;auto|exact(IH ys' k eq_refl N)].
Qed.
 
Lemma YdPc {F} f root(e u:state 64 F)q args k ex vs y:lreach root e q u ->YN q f args ->map(fun a=>nth_error a k)(allcalls f root)=[Some ex] ->extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs k=Some y ->eval u ex=Some y.
Proof.
intros R Here M Av Nv;pose proof(YfF f root e q u args R Here)as I.
apply in_map with(f:=fun a=>nth_error a k)in I;rewrite M in I;destruct I as[Nk|[]].
destruct(mmap_nth _ _ _ k ex Av(eq_sym Nk))as(y' &Ny&Ey);rewrite Nv in Ny;injection Ny as<-;exact Ey.
Qed.
 
End Qd0.
Module QaeZ.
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
Import QnN Qmb Qah Qqg Qa7o Qn8 Qa82 QcX Qa7y Qaf QaJx QaJw Qa81 QaN QaJy QpO Qp0 Qok.
Import Parameters.
Import QfI Qcf Qbp Qzp Qab Qa7z QZ Qaa.
Import Qcs QaeT Qcl QaT Qax Qa8Z QG Qao Qa8d Qnf Qj9 QcA Qhv Qd0 QaDX Qmx Qfz QqC Qa9E QfT Qoi Qau.
 
Definition k_dec:=match YiB with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition YdPd:=match k_dec with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition YdPe:=match YdPd with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition YdPf:=match YdPe with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition scan_part:=match YdPf with Seq a _=>a|_=>panLang.Skip end.
Definition pop_tail:=match Y7s with Seq _ b=>b|_=>panLang.Skip end.
Lemma YdPg:YdPf=Seq scan_part Y6N. Proof. reflexivity. Qed.
Lemma YdPh:YdPe=Dec(strlit "found")One(panLang.Const(n2w 0))YdPf. Proof. reflexivity. Qed.
Lemma YdPi:YdPd=Dec(strlit "child")One(panLang.Const(n2w 0))YdPe. Proof. reflexivity. Qed.
Definition mP(p:prog 64):bool:=match p with Seq a _=>YdOW a|_=>false end.
Definition mW(p:prog 64):bool:=match p with If _ _ b=>mP b|_=>false end.
Definition mS(p:prog 64):bool:=match p with Seq _ b=>mW b|_=>false end.
Definition isDec(n:string)(m:prog 64->bool)(p:prog 64):bool:=match p with Dec k _ _ b=>bool_decide(k=strlit n) &&m b|_=>false end.
Definition mF:=isDec "found" mS.
Definition mCh:=isDec "child" mF.
Definition mK:=isDec "k" mCh.
Definition YCE(m pm:prog 64->bool):Prop:=forallb(YqQ m(fun _=>false))(functions guestAst)=true/\
forallb(YaG(YhY m pm)(fun _=>true))(functions guestAst)=true/\
excludes_site(YhY m pm)(fun _=>true)QG.entry_call=true/\m QG.entry_call=false.
Lemma YdPj {F} m pm(start s:state 64 F)q:YCE m pm ->code start=Yh ->reached QG.entry_call start q s ->m q=true ->exists p x,reached QG.entry_call start p x/\child_run p x q s/\pm p=true.
Proof.
intros(Dc&Pa&Ex&Rm)C At M.
destruct(Yf2 m pm(fun _=>false)Dc Pa QG.entry_call start s q C Ex Rm At M)as(p&x&Rp&Ed& [Ok|(f&args&ls&rt&Bad&_)]);[exists p,x;auto|discriminate Bad].
Qed.
Lemma pin {F} m(start x:state 64 F)p t:code start=Yh ->YeY m QG.entry_call=[t] ->reached QG.entry_call start p x ->m p=true ->p=t.
Proof. intros C G R M;pose proof(Yc4 m QG.entry_call start x p C R M)as I;rewrite G in I;destruct I as[<-|[]];reflexivity. Qed.
 
End QaeZ.
Module Qaea.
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
Import QT QU QaL QaY QN QbJ Qbb Quc QqD Qdf Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QgA Qaw Qhi Qau QcJ Qa7P Qi6 QdI QQ Qfz Qa7Q QfT QaG Qpc QiY Q6K Qad QJO.
Import Parameters.
Import alist.
Import Qk8 Qa7R Qa7S QZ Qpc Qaw QaC QGN QJ QU Qdf QaO QaL QbJ Qa0 QEZ Qng Qah QcD QY Qir Qa7U Qa7V Qfv QHW Qaf Qh1 Qlb Qd1 QbR QnG QnI Qlf Qa6D QQ Qat QcL QlV Qnw Qjb QcB QbM Qa6R Qx8 QbH QjZ QtN Qj9 QG QaF9 Qa7x Qa6Q QaFl QaG4 QaG5 Qa7o Qmx.
Definition YdPk:=Yb0R Yb0Q(Ybqg YiB YaE1 YbFh)guestFn__node_rlp_fill.
Definition YdPl:=Eval vm_compute in match YdPk with Some n=>n|None=>0 end.
Lemma YdPm:YdPk=Some YdPl.
Proof. vm_compute;reflexivity. Qed.
Lemma YdPn {F} root(start:state 64 F):YbFl root start ->Yb2 root start(Yi guestFn__node_rlp_fill)YdPl.
Proof.
intro Size;refine(YVu root start _ _(Yb0W root start)_ _ _ YdPm).
cbn[Yi guestFn__node_rlp_fill body reached_loops];repeat split;try exact I.
intros e P;injection P as<-;exact(YbFm root start Size).
Qed.
Definition YdPo:=fold_left YPk Yb0V(Yb0Q|+ (strlit "_mpt_insert_node",YbvH) |+ (strlit "_mpt_delete_node_body",Ybqh)
|+ (strlit "_node_rlp_fill",YdPl)).
Definition YdPp:=Eval vm_compute in match YaW YdPo(strlit "mpt_root")with Some n=>n|None=>0 end.
End Qaea.
Module Qaeb.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmX QG QT QQ Qau QJ Q0B QrO Qq4 Qnd Qyr.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx QaF7 QFN QaF8 Qtu QTO Qam QFA QiD QcB QlV Qa6R QqL QfK Qpn Qa4v.
Import HostMemory.
Import FrameIterationWork.
Import QaF9 QaFA QuD Qa7Q Qia Qyt QaFF QcU QFc QU QrV Qpu Qa5f QFb QFv QFW QAb Qju QBO QqB QaFR QaFS QFT QAO Qr5 QaG5 Qaea.
Definition YdPq:=Ybrp YbvI YdPp YasG.
Definition YdPr:=Eval vm_compute in match YdPq with Some n=>n|None=>0 end.
End Qaeb.
Module Qaec.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmX QG QT QQ Qau QJ Q0B QrO Qq4 Qnd Qyr.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx QaF7 QFN QaF8 Qtu QTO Qam QFA QiD QcB QlV Qa6R QqL QfK Qpn Qa4v.
Import HostMemory.
Import FrameIterationWork.
Import QaF9 QaFA QuD Qa7Q Qia Qyt QaFF QcU QFc QU QrV Qpu Qa5f QFb QFv QFW QAb Qju QBO QqB QaFR QaFS QFT QAO Qr5 Qa6Q QaFl QaG5 Qa7o Qmx Qaea Qaeb QF8.
Section MappedInverseCertificate.
Variable rollback:prog 64->state 64 HostMemory->Prop.
Hypothesis priced:forall root start,rollback root start ->Yb2 root start(Yi guestFn_htab_truncate)(8+Yaa7(2^64)).
Local Opaque YbqR Ybsd YdPr Ybse Ybrp Y6J YbqU Ybsb.
End MappedInverseCertificate.
End Qaec.
Module Qaed.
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
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy Qa8c Qa8Z Qa83 Qau Qa8d.
Lemma YdPs {F} (s t:state 64 F):child_run(While YiT YiB)s(While YiT YiB)t ->Yb0M YiT s/\clock s<>0/\evaluate(YiB,dec_clock s)=(None,t).
Proof.
intro Edge;inversion Edge;subst;try discriminate.
destruct H6 as[->| ->].
- split;[eexists;split;eassumption|auto].
- exfalso;eapply(Yb1F YiB eq_refl F);eassumption.
Qed.
End Qaed.
Module Qaee.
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
Import Qa7p Qa7x Qm7 QG Qa7o.
Import alist.
Import Qa7y Qaf.
Local Opaque Yh.
Import Qa7z QaN Qrm Qo2.
Fixpoint has_walk_tail(p:prog 64):bool:=YbGq p||match p with|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>has_walk_tail b|Seq a b|If _ a b=>has_walk_tail a||has_walk_tail b|_=>false end.
Fixpoint walk_spine(p:prog 64):bool:=match p with|Dec _ _ _ b=>walk_spine b|DecCall _ _ _ _ b=>(negb(YbGq p) ||negb(has_walk_tail b)) &&walk_spine b|Seq a b=>negb(has_walk_tail a) && ((negb(YbGq p) ||negb(has_walk_tail b)) &&walk_spine b)
|If _ a b=>negb(has_walk_tail a||has_walk_tail b)
|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>negb(has_walk_tail b)
|_=>true end.
Definition checked_spine_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=let p:=fst(snd(snd d))in(negb(has_walk_tail p) ||bool_decide(fst d=strlit "_node_rlp_fill")) &&walk_spine p.
Example guest_walk_spines:forallb checked_spine_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yh.
Lemma all_spines f ps b rt:FLOOKUP Yh f=Some(ps,(b,rt)) ->
(negb(has_walk_tail b)||bool_decide(f=strlit "_node_rlp_fill")) &&walk_spine b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(b,rt)) ->(negb(has_walk_tail b)||bool_decide(f=strlit "_node_rlp_fill")) &&walk_spine b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_walk_spines as T.
rewrite forallb_forall in T;exact(T _ L).
Qed.
Lemma YdPt {F} (u:state 64 F)p s:caller_path YbGq YGg u p s ->has_walk_tail p=true.
Proof.
induction 1;[reflexivity| | |];cbn[has_walk_tail];rewrite H;cbn;try assumption.
all:apply Bool.orb_true_iff;right;assumption.
Qed.
Definition YdPu {F} (post:state 64 F->Prop)p s:=forall u,caller_path YbGq YGg u p s ->post u.
Lemma clean_buffer_post {F} (post:state 64 F->Prop)p s:has_walk_tail p=false ->YdPu post p s.
Proof. intros Missing u P;pose proof(YdPt u p s P);congruence. Qed.
Lemma YdPv p:has_walk_tail p=false ->walk_spine p=true.
Proof.
induction p;cbn[has_walk_tail walk_spine];try reflexivity;repeat match goal with|-context[match ?o with _=>_ end]=>destruct o as[o|] ||destruct o end;intros H;repeat rewrite Bool.orb_false_iff in H;intuition;repeat match goal with H:?x=false|-context[?x]=>rewrite H end;cbn;auto.
Qed.
End Qaee.
Module Qaef.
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
Import Qa7p Qa7x Qm7 QG Qa7o.
Import alist.
Import Qa7y Qaf.
Local Opaque Yh.
Import Qa7z QaN Qrm Qo2 Qaee Qa6R Qmx Qau.
Local Opaque Yh.
Section Transfers.
Context {F:Type} (post:state 64 F->Prop) (start:state 64 F).
Hypothesis finish:forall st,reached QG.entry_call start(Yi guestFn__node_rlp_fill)st ->YdPu post(Yi guestFn__node_rlp_fill)st.
Definition spine_fact p s:=walk_spine p=true/\YdPu post p s.
Lemma off_spine p s:has_walk_tail p=false ->spine_fact p s.
Proof. intro H;exact(conj(YdPv p H)(clean_buffer_post post p s H)). Qed.
Lemma enter_spine s f args b ls rt:code s=Yh ->QJ.entry_call s f args b ls rt ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->spine_fact b(set_locals ls(dec_clock s)).
Proof.
intros C(vs&_&L&_)R;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yh f)as[[ps[p sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];destruct(proj1(andb_true_iff _ _)(all_spines _ _ _ _ D))as[Name Sp].
split;[exact Sp|destruct(has_walk_tail p)eqn:Has;[|exact(clean_buffer_post post _ _ Has)]].
cbn in Name;apply bool_decide_spec in Name;subst f;rewrite Yb1a in D;injection D as _<- _;apply finish,R.
Qed.
Theorem every_spine_post p s:code start=Yh ->reached QG.entry_call start p s ->spine_fact p s.
Proof.
intros C R;induction R.
- apply off_spine;reflexivity.
- destruct IHR as[Sp Post];pose proof(YP _ _ C _ _ R)as Code;destruct H;cbn[walk_spine]in Sp.
+split;[exact Sp|intros dest Path;apply(Post dest);eapply after_dec;[reflexivity|exact H|exact H0|exact Path]].
+apply andb_true_iff in Sp as[No _];apply off_spine,Bool.negb_true_iff,No.
+apply andb_true_iff in Sp as[_ Rest];apply andb_true_iff in Rest as[Safe S].
destruct(YbGq(Seq p q))eqn:Mark.
*cbn in Safe;apply off_spine,Bool.negb_true_iff,Safe.
*split;[exact S|intros dest Path;apply(Post dest);eapply after_seq;eassumption].
+apply Bool.negb_true_iff in Sp;apply Bool.orb_false_iff in Sp as[A B];destruct(negb _);apply off_spine;assumption.
+eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply called_run;eassumption]].
+eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply bound_run;eassumption]].
+apply off_spine,Bool.negb_true_iff,Sp.
+apply off_spine;cbn[has_walk_tail YbGq];apply Bool.negb_true_iff,Sp.
+apply off_spine,Bool.negb_true_iff,Sp.
+apply andb_true_iff in Sp as[Safe S];destruct(YbGq(DecCall key sh f args q))eqn:Marked.
*cbn in Safe;apply off_spine,Bool.negb_true_iff,Safe.
*split;[exact S|intros dest Path;apply(Post dest);eapply after_bind;eassumption].
Qed.
Theorem YdPw s:code start=Yh ->reached QG.entry_call start YGg s ->post s.
Proof. intros C Site;exact(proj2(every_spine_post _ _ C Site)s(at_mark YbGq YGg s eq_refl)). Qed.
End Transfers.
Import Qab.
Theorem YdPx {F} (start s:state 64 F):mapped start ->
(forall st,reached QG.entry_call start(Yi guestFn__node_rlp_fill)st ->Y8 st) ->reached QG.entry_call start YGg s ->Y8 s/\exists q,Ymk s q[q].
Proof.
intros M Sites Visit;eapply(YdPw(fun st=>Y8 st/\exists q,Ymk st q[q])start);[|exact(proj1 M)|exact Visit].
intros st R dest Path;destruct(YbGr st dest(path_mapped _ _ _ _ M R) (Sites _ R)Path)as(A&q&node&Stack&_);split;[exact A|exists q;exact Stack].
Qed.
End Qaef.
Module Qaeg.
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
Import Qa7p Qa7x Qm7 QG Qa7o.
Import alist.
Import Qa7y Qaf.
Local Opaque Yh.
Import Qa7z QaN Qrm Qo2 Qaed Qaef.
Definition YdPy(p:prog 64):=match p with|While _(Dec k _ _ _)=>bool_decide(k=strlit "nd")|_=>false end.
Definition YdPz p child(below:list(prog 64)):=if YdPy child then p::below else below.
Fixpoint walk_parents(p:prog 64):list(prog 64):=match p with|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>YdPz p b(walk_parents b)
|Seq a b|If _ a b=>YdPz p a(walk_parents a)++YdPz p b(walk_parents b)
|_=>[]end.
Definition YdQ0(d:funname*(list(varname*shape)*(prog 64*shape))):=walk_parents(fst(snd(snd d))).
Definition YdQ1(d:funname*(list(varname*shape)*(prog 64*shape))):=negb(YdPy(fst(snd(snd d)))).
Example guest_walk_parents:flat_map YdQ0(functions guestAst)=[YGg].
Proof. vm_compute;reflexivity. Qed.
Example walk_is_never_function_body:forallb YdQ1(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdQ2 p:=forall q,In q(walk_parents p) ->q=YGg.
Local Transparent Yh.
Lemma YdQ3 f ps b rt:FLOOKUP Yh f=Some(ps,(b,rt)) ->YdQ2 b/\YdPy b=false.
Proof.
change Yh with(FUPDATE_LIST FEMPTY(functions guestAst)).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;split.
- intros q InQ;assert(Found:In q(flat_map YdQ0(functions guestAst)))by(apply in_flat_map;exists(f,(ps,(b,rt)));split;assumption).
rewrite guest_walk_parents in Found;destruct Found as[Eq|[]];symmetry;exact Eq.
- pose proof walk_is_never_function_body as OK;rewrite forallb_forall in OK;apply Bool.negb_true_iff;exact(OK _ L).
Qed.
Local Opaque Yh.
Definition YdQ4(p:prog 64) (children:list(prog 64)):=forall q,In q children ->q=YGg.
Lemma YdQ5 p b:YdQ4 p(YdPz p b(walk_parents b)) ->YdQ2 b/\(YdPy b=true ->p=YGg).
Proof.
unfold YdQ4,YdPz;destruct(YdPy b);intros H;split;try discriminate;
[intros q K;apply H;right;exact K|intros;apply H;left;reflexivity|exact H].
Qed.
Lemma YdQ6 p a b:YdQ4 p(YdPz p a(walk_parents a)++YdPz p b(walk_parents b)) ->
(YdQ2 a/\(YdPy a=true ->p=YGg)) /\
(YdQ2 b/\(YdPy b=true ->p=YGg)).
Proof. intro H;split;apply YdQ5;intros q K;apply H;apply in_or_app;auto. Qed.
End Qaeg.
Module Qaeh.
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
Import Qa7p Qa7x Qm7 QG Qa7o.
Import alist.
Import Qa7y Qaf.
Local Opaque Yh.
Import Qa7z QaN Qrm.
Import Qaeg Qaef Qaed Qmx Qa8d Qo2 Qau.
Lemma YdQ7 {F} (s:state 64 F)name args b ls rt:code s=Yh ->QJ.entry_call s name args b ls rt ->YdQ2 b/\YdPy b=false.
Proof.
intros C(vs&Args&L&_);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yh name)as[[ps[p sh]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate];eapply YdQ3;exact D.
Qed.
Lemma YdQ8 {F} (s t:state 64 F)p q:code s=Yh ->YdQ2 p ->child_run p s q t ->YdQ2 q/\(YdPy q=true ->p=YGg \/p=q).
Proof.
intros C P Edge;destruct Edge.
- destruct(YdQ5 _ _ P);auto.
- destruct(YdQ6 _ _ _ P)as[[V Parent]_];auto.
- destruct(YdQ6 _ _ _ P)as[_[V Parent]];auto.
- destruct(YdQ6 _ _ _ P)as[[V1 Parent1] [V2 Parent2]];destruct(negb _);auto.
- destruct(YdQ7 _ _ _ _ _ _ C H)as[V N];split;[exact V|congruence].
- destruct(YdQ7 _ _ _ _ _ _ C H)as[V N];split;[exact V|congruence].
- destruct(YdQ5 _ _ P);auto.
- auto.
- destruct(YdQ5 _ _ P);auto.
- destruct(YdQ5 _ _ P);auto.
Qed.
Lemma YdQ9 {F} (start s:state 64 F)p:code start=Yh ->reached QG.entry_call start p s ->YdQ2 p.
Proof.
intros C Site;induction Site;[intros q[]|].
exact(proj1(YdQ8 _ _ _ _(YP _ _ C _ _ Site)IHSite H)).
Qed.
Import Qab QnL.
Definition YdQA {F} (s:state 64 F):=Y8 s/\exists sp frames,Ymk s sp frames.
Definition YdQB {F} (start:state 64 F):=forall st,reached QG.entry_call start(Yi guestFn__node_rlp_fill)st ->Y8 st.
Lemma YdQC {F} (start s u:state 64 F)p:mapped start ->YdQB start ->p<>While YiT YiB ->reached QG.entry_call start p s ->child_run p s(While YiT YiB)u ->YdQA u.
Proof.
intros Map Install Different Site Edge;pose proof(proj1 Map)as C.
destruct(YdQ8 _ _ _ _(YP _ _ C _ _ Site) (YdQ9 _ _ _ C Site)Edge)as[_ Parent];destruct(Parent eq_refl)as[->|Eq];[|contradiction].
assert(Eq:u=s)by(inversion Edge;reflexivity).
subst u;destruct(YdPx start s Map Install Site)as(A&q&Stack);split;[exact A|exists q,[q];exact Stack].
Qed.
Lemma YdQD {F} root(start s t:state 64 F)sp frames:reached root start(While YiT YiB)s ->mapped s ->Y8 s ->Ymk s sp frames ->Yb0M YiT s ->clock s<>0 ->YbI6 root start ->evaluate(YiB,dec_clock s)=(None,t) ->exists next after,Ymk t next after/\YbFj sp next frames after.
Proof.
intros Here Map Arena Stack(w&G&On)Clock Protect Run;destruct frames as[|q rest].
- destruct Stack as(_&_&Top&_).
change(FLOOKUP(locals s)(strlit "top")=Some(ValWord(n2w 0)))in Top.
cbn[YiT Yyf eval]in G;rewrite Top in G.
change(Some(ValWord(n2w 0))=Some(ValWord w))in G;injection G as<-;contradiction.
- assert(Body:reached root start YiB(dec_clock s))by(eapply reached_child;[exact Here|eapply while_body_run;eassumption]).
exact(YbI8 root start(dec_clock s)t sp q rest Body(proj1 Map)Arena Stack Protect Run).
Qed.
Theorem YdQE {F} (start s:state 64 F):mapped start ->YdQB start ->YbI6 QG.entry_call start ->reached QG.entry_call start(While YiT YiB)s ->YdQA s.
Proof.
intros M Init Protect Site;remember(While YiT YiB)as walk eqn:Target in Site.
induction Site as[|p s prog u Prev IH Edge];[discriminate|].
destruct(classical_dec(p=While YiT YiB))as[Same|Other];subst prog.
2:{ exact(YdQC start s u p M Init Other Prev Edge). }
subst p;destruct(YdPs s u Edge)as(On&Clock&Run).
destruct(IH eq_refl)as(A&sp&frames&Stack).
pose proof(path_mapped _ _ _ _ M Prev)as Map.
destruct(YdQD _ _ _ _ _ _ Prev Map A Stack On Clock Protect Run)as(next&after&New&_).
split;[exact(YbGl(dec_clock s)u None Map A Run Logic.I)|exists next,after;exact New].
Qed.
Theorem YdQF {F} (start:state 64 F):mapped start ->YdQB start ->YbI6 QG.entry_call start ->YbFl QG.entry_call start.
Proof.
intros M Init Protect;split.
- intros s Visit _;exact(proj2(YdQE start s M Init Protect Visit)).
- intros s t sp frames Visit Map Stack On Clock Run _.
exact(YdQD _ _ _ _ _ _ Visit Map(proj1(YdQE start s M Init Protect Visit))Stack On Clock Protect Run).
Qed.
End Qaeh.
Module Qaei.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmX QG QT QQ Qau QJ Q0B QrO Qq4 Qnd Qyr.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import QvD QlY QbW QKE Qzy Q3m QxI QN QwD Qis Qit QwE QlE Qnn Q4e QT4 QUy Qtc Qi9 Q5r Qnx QaF7 QFN QaF8 Qtu QTO Qam QFA QiD QcB QlV Qa6R QqL QfK Qpn Qa4v.
Import HostMemory.
Import FrameIterationWork.
Import QaF9 QaFA QuD Qa7Q Qia Qyt QaFF QcU QFc QU QrV Qpu Qa5f QFb QFv QFW QAb Qju QBO QqB QaFR QaFS QFT QAO Qr5 Qa6Q QaFl QaG5 Qa7o Qmx Qaea Qaeb QF8 Qaec Qaeh Qa8d Qaj Qa8a Qa9C Qa9F Qab Qa8Z QaC.
Definition YdQG {F} root(start:state 64 F):=forall u sp fr rest,reached root start Y6N u ->Ymk u sp(fr::rest) ->forall t,evaluate(YEZ,u)=(None,t) ->exists node,Ya u(strlit "nd")node/\
(YbI0 u fr node \/YbK2 u fr node \/YbK9 u fr node).
Theorem YdQH {F} root(start:state 64 F):mapped start ->YdQG root start ->YbI6 root start.
Proof.
intros M Sites u sp fr rest At P t Call.
destruct(Sites _ _ _ _ At P _ Call)as(node&Nd& [Leaf|[Ext|Branch]]);
[apply(YbI1 u t sp fr rest node)|apply(YbK3 u t sp fr rest node)|apply(YbKA u t sp fr rest node)];try assumption;exact(path_mapped _ _ _ _ M At).
Qed.
End Qaei.
Module Qaej.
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
Import QnN Qmb Qah Qqg Qa7o Qn8 Qa82 QcX Qa7y Qaf QaJx QaJw Qa81 QaN QaJy QpO Qp0 Qok.
Import Parameters.
Import QfI Qcf Qbp Qzp Qab Qa7z QZ Qaa.
Import Qcs.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS9 QaS8 QaSF QAg QAz Qan QY Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Import QaTN Qae QaSQ QaC Qpo Qa8c QaeZ QaTQ QaTP QaT5 QaSt QaT4 QaTO QaTJ QaT8 QPG QaSk Qcd Qh1 Qa83 Qaei Qpl Qmx Qau QfT Qfz Qa8Y QcX Qzl QcA QQ.
Import Qa2 ProtectedGlobal Qah QcL QnL Qaed QlV.
Import Qcl QaT Qax Qa8Z QG Qao Qa8d Qj9 QJ.
 
Definition loop_inv {F}(s:state 64 F)h live kinds:=mapped s/\Y8 s/\
Yb5 s Yc9 Yc8 YG/\
exists sp frames hp,Ymk s sp frames/\Yd3 s h hp live kinds/\YmJ s h live kinds/\
Ycf0 s frames hp live kinds.
Definition Y83:prog 64:=While YiT YiB.
Definition YdQI:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "top");panLang.Const(n2w 8)]).
Definition k_read:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "nd");panLang.Const(n2w 0)]).
Lemma YdQJ:YiB=Dec(strlit "nd")One YdQI k_dec. Proof. reflexivity. Qed.
Lemma k_eq2:k_dec=Dec(strlit "k")One k_read YdPd. Proof. reflexivity. Qed.
Lemma YdQK:scan_part=YwH. Proof. reflexivity. Qed.
Definition mR:=isDec "nd" mK.
Definition mL(p:prog 64):bool:=match p with While _ b=>mR b|_=>false end.
Local Example back_checks2:YCE mW mS/\YCE mS mF/\YCE mF mCh/\YCE mCh mK/\YCE mK mR/\YCE mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:YeY mS QG.entry_call=[YdPf] /\YeY mF QG.entry_call=[YdPe] /\
YeY mCh QG.entry_call=[YdPd] /\YeY mK QG.entry_call=[k_dec] /\
YeY mR QG.entry_call=[YiB] /\YeY mL QG.entry_call=[Y83].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F)vnd vk:=set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).
Theorem YdQL {F}(w u:state 64 F)h live kinds vnd vk:loop_inv w h live kinds ->eval(dec_clock w)YdQI=Some vnd ->eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk ->evaluate(YwH,pre_scan(dec_clock w)vnd vk)=(None,u) ->forall sp fr rest,Ymk u sp(fr::rest) ->exists node,Ya u(strlit "nd")node/\YPH u fr node.
Proof.
intros(M&Ar&Lay&sp0&frames0&hp&Pk&Pool&Typed&Frames)En Ek Scan sp fr rest Pu.
destruct frames0 as[|fr0 rest0].
{ exfalso;pose proof Pk as(_&_&Top&_);cbn[YEy]in Top.
pose proof Pu as(_&_&Tu&Lu);cbn[YEy]in Tu;destruct Lu as(_&Nz&_).
assert(Keep:FLOOKUP(locals u)YbL=FLOOKUP(locals(pre_scan(dec_clock w)vnd vk))YbL)by exact(YeJ YbL(YwH,_)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl)).
unfold Ya in Top,Tu;rewrite Tu in Keep;unfold pre_scan,YbL in Keep;cbn[set_var set_locals locals]in Keep.
rewrite !FLOOKUP_UPDATE in Keep;cbn in Keep;change(FLOOKUP(locals w)(strlit "top")=Some(ValWord(n2w 0)))in Top;rewrite Top in Keep.
injection Keep as Eq;exact(Nz Eq). }
destruct Frames as((LowFr&Room&n&i&Inn&Bi&Ncell&Cur&Data) &Wait).
pose proof Pool as(_&_&_&Hp&_&_&_&_&_&_&_&_&Graph&_).
pose proof Pk as(G&Low&Top&Links);cbn[YEy]in Top.
assert(Top0:Ya(dec_clock w)YbL fr0)by exact Top.
pose proof(YFo _ _ fr0 8 n vnd Top0 Ncell En)as ->.
pose proof(proj1(Graph n Inn))as Tg;destruct(memory w n)as[tag]eqn:N;change(tag=Yn5(kinds n))in Tg;subst tag.
assert(Ndw:Ya(set_var(strlit "nd")(ValWord n)(dec_clock w))(strlit "nd")n)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Kv:vk=ValWord(Yn5(kinds n)))by(apply(YFo _ _ n 0 _ _ Ndw);[rewrite(proj1 WORD_ADD_0);exact N|exact Ek]).
subst vk;set(en:=pre_scan(dec_clock w)(ValWord n)(ValWord(Yn5(kinds n))))in Scan.
assert(K:Ya en YbL fr0/\Ya en(strlit "nd")n/\Ya en(strlit "k")(Yn5(kinds n)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,pre_scan,YbL,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Me:mapped en)by exact M.
assert(Pack:Ymk en sp0(fr0::rest0))by(exact(conj G(conj Low(conj T Links)))).
destruct Ar as(hp' &fp&sp' & (H' &Fp&Sp') &Ord).
rewrite Hp in H';injection H' as<-;rewrite G in Sp';injection Sp' as<-.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(YcfS en u h hp sp0 live kinds fr0 rest0 n i Me Pack Pool Typed Al Cap Inn Nd Kind Zero Ncell Cur Bi Data Scan)as(Du&_).
destruct(YcfJ en u h hp sp0 live kinds fr0 rest0 Me Pack Pool Typed Al Cap Scan)as(Su&Pu' &Tu&_).
destruct(Ycf5 en u hp fp sp0 fr0 rest0 live kinds Me(conj Hp(conj Fp G))Ord Pack Lay Wait Scan)as(Au&Lu&_&_).
pose proof Pu as(_&_&Tf&_);pose proof Su as(_&_&Tf0&_);cbn[YEy]in Tf,Tf0.
assert(fr=fr0)as ->by(unfold Ya in Tf,Tf0;rewrite Tf in Tf0;injection Tf0 as ->;reflexivity).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Scan Me).
exists n;split.
- unfold Ya;rewrite(YeJ(strlit "nd")(YwH,en)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl));exact Nd.
- exact(Ycej u h hp fp sp0 fr0 n live kinds Mu Au Ord Pu' Tu Inn Lu Du).
Qed.
 
Local Example walk_sponge:call_global_check(strlit "keccak_st")(preserves_key(strlit "keccak_st")8)YiB=true/\
call_global_check(strlit "keccak_pad")(preserves_key(strlit "keccak_pad")8)YiB=true.
Proof. vm_compute;split;reflexivity. Qed.
 
Theorem YdQM {F}(w u:state 64 F)h live kinds:loop_inv w h live kinds ->child_run Y83 w Y83 u ->loop_inv u h live kinds.
Proof.
intros(M&Ar&Lay&sp&frames&hp&Pk&Pool&Typed&Frames)Edge.
destruct(YdPs w u Edge)as(_&_&Run).
assert(Md:mapped(dec_clock w))by exact M.
destruct frames as[|fr rest].
{ exfalso;destruct(YdPs w u Edge)as((g&Eg&Ng) &_&_);pose proof Pk as(_&_&Top&_);cbn[YEy]in Top.
unfold YiT,Yyf in Eg;cbn[eval]in Eg;unfold Ya,YbL in Top;rewrite Top in Eg.
vm_compute in Eg;injection Eg as<-;apply Ng;reflexivity. }
destruct(YcfU(dec_clock w)u h hp h sp fr rest live kinds Md Ar Pk Pool Typed Frames(N.le_refl _)Lay Run)as(frames' &ptr&next&Pk' &Pool' &Typed' &Frames' &_).
destruct walk_sponge as(Cs&Cp).
split;[exact(YQ _ _ _ _ Run Md)|split;[exact(YbGl(dec_clock w)u None Md Ar Run Logic.I)|]].
split;[unfold Yb5 in*;rewrite(YbI _ _(Ybx(strlit "keccak_st")8)YiB Cs(dec_clock w)u _(proj1 Md)Run),
(YbI _ _(Ybx(strlit "keccak_pad")8)YiB Cp(dec_clock w)u _(proj1 Md)Run);exact Lay|].
exists ptr,frames',next;exact(conj Pk'(conj Pool'(conj Typed' Frames'))).
Qed.
 
End Qaej.
Module Qaek.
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
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QoC.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QaSN Qyk Qo2 Qxw Qds QaB Qfu QnL Qv9 QaS QQ Qaa QaSO Qau QH2 QG Qpl Qrp QaSf QaSx QaSt Qae Qzl Qan.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ QaS9 QaS8 QaSF QAg QAz QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO QaSg QaSm QaSn QaSk QPG Qae Qcd Qau Qmx Qa8d QoC Qpl QJ Qbf QQw QCh Qa8Z QaSf Qan.
Import Parameters.
Import QaSy QaT5 QaSt Qzl Qaej QaeZ Qcl QaT Qo2 QoC QaSx QaSo QaSN QnL QaTR QaSn QaSm QaSk QjC QJ QG Qao Qeq QaTT QaSw Qbf Qaei.
 
Definition FB:=Yi guestFn__node_rlp_fill.
Definition fr_dec:=match FB with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition st0:=match YbGp with Seq a _=>a|_=>panLang.Skip end.
Definition rb1:=match YbGp with Seq _ b=>b|_=>panLang.Skip end.
Definition st8:=match rb1 with Seq a _=>a|_=>panLang.Skip end.
Definition rb2:=match rb1 with Seq _ b=>b|_=>panLang.Skip end.
Definition st16:=match rb2 with Seq a _=>a|_=>panLang.Skip end.
Definition rb3:=match rb2 with Seq _ b=>b|_=>panLang.Skip end.
Definition beg:=match rb3 with Seq a _=>a|_=>panLang.Skip end.
Definition YdLY:=match rb3 with Seq _ b=>b|_=>panLang.Skip end.
Definition tail2:=match YGg with Seq _ b=>b|_=>panLang.Skip end.
Lemma fb_eq:FB=DecCall(strlit "mark")One(strlit "scratch_mark")[]fr_dec. Proof. reflexivity. Qed.
Lemma YdQN:fr_dec=DecCall(strlit "fr")One(strlit "scratch_alloc")[panLang.Const(n2w 48)]YbGp. Proof. reflexivity. Qed.
Lemma rb_eq:YbGp=Seq st0 rb1. Proof. reflexivity. Qed.
Lemma rb1_eq:rb1=Seq st8 rb2. Proof. reflexivity. Qed.
Lemma rb2_eq:rb2=Seq st16 rb3. Proof. reflexivity. Qed.
Lemma rb3_eq:rb3=Seq beg YdLY. Proof. reflexivity. Qed.
Lemma top_eq:YdLY=Dec(strlit "top")One(Var Local(strlit "fr"))YGg. Proof. reflexivity. Qed.
Lemma YdQO:YbGg=Seq st0(Seq st8(Seq st16 beg)). Proof. reflexivity. Qed.
Lemma YdQP:fill_encoding_loop=Y83. Proof. reflexivity. Qed.
Definition gLT(p:prog 64):bool:=match p with Seq a _=>mL a|_=>false end.
Definition gTop:=isDec "top" gLT.
Definition gSR(m:prog 64->bool)(p:prog 64):bool:=match p with Seq _ b=>m b|_=>false end.
Definition gR3:=gSR gTop.
Definition gR2:=gSR gR3.
Definition gR1:=gSR gR2.
Definition gR0:=gSR gR1.
Definition gDC(n:string)(m:prog 64->bool)(p:prog 64):bool:=match p with DecCall k _ _ _ b=>bool_decide(k=strlit n) &&m b|_=>false end.
Definition gFr:=gDC "fr" gR0.
Definition gMk:=gDC "mark" gFr.
Definition sBad(p:prog 64):bool:=match p with|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>mL b|Seq _ b=>mL b|If _ a b=>mL a||mL b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>mL b|_=>false end.
Local Example first_checks:YCE gLT gTop/\YCE gTop gR3/\YCE gR3 gR2/\YCE gR2 gR1/\YCE gR1 gR0/\
YCE gR0 gFr/\YCE gFr gMk/\forallb(YqQ mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:YeY gLT QG.entry_call=[YGg] /\YeY gTop QG.entry_call=[YdLY] /\
YeY gR3 QG.entry_call=[rb3] /\YeY gR2 QG.entry_call=[rb2] /\YeY gR1 QG.entry_call=[rb1] /\
YeY gR0 QG.entry_call=[YbGp] /\YeY gFr QG.entry_call=[fr_dec] /\YeY gMk QG.entry_call=[FB] /\
YeY sBad QG.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdQQ {F}(s:state 64 F)f args ls rt:code s=Yh ->QJ.entry_call s f args Y83 ls rt ->False.
Proof.
intros C En;destruct first_checks as(_&_&_&_&_&_&_&DcL).
pose proof(Yb2W mL(fun _=>false)DcL s f args Y83 ls rt C En eq_refl)as Bad;discriminate Bad.
Qed.
 
Lemma YdQR {F}(start s u:state 64 F)p:code start=Yh ->p<>Y83 ->reached QG.entry_call start p s ->child_run p s Y83 u ->p=YGg/\u=s.
Proof.
intros C Other Rp Edge;destruct first_checks as(_&_&_&_&_&_&_&DcL);destruct first_sites as(S1&_&_&_&_&_&_&_&SB).
inversion Edge;subst.
all:try solve[exfalso;pose proof(Yc4 sBad _ _ _ _ C Rp ltac:(vm_compute;reflexivity))as I;rewrite SB in I;exact I].
all:try solve[exfalso;match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yb2W mL(fun _=>false)DcL _ _ _ _ _ _(YP _ _ C _ _ Rp)En ltac:(vm_compute;reflexivity))as Bad;discriminate Bad end].
all:try solve[exfalso;apply Other;assumption].
all:try solve[split;[exact(pin _ _ _ _ _ C S1 Rp ltac:(vm_compute;reflexivity))|reflexivity]].
all:try solve[exfalso;match goal with H:(if ?c then _ else _)=Y83|- _=>destruct c;subst end;pose proof(Yc4 sBad _ _ _ _ C Rp ltac:(cbn[sBad];apply Bool.orb_true_iff;first[left;vm_compute;reflexivity|right;vm_compute;reflexivity]))as I;rewrite SB in I;exact I].
all:try solve[exfalso;apply Other;reflexivity].
all:exfalso;match goal with Rx:reached _ _ _ ?x,En:QJ.entry_call ?x _ _ _ _ _|- _=>exact(YdQQ _ _ _ _ _(Qaf.YP _ _ C _ _ Rx)En)end.
Qed.
 
End Qaek.
Module Qael.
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
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QoC.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QaSN Qyk Qo2 Qxw Qds QaB Qfu QnL Qv9 QaS QQ Qaa QaSO Qau QH2 QG Qpl Qrp QaSf QaSx QaSt Qae Qzl Qan.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ QaS9 QaS8 QaSF QAg QAz QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO QaSg QaSm QaSn QaSk QPG Qae Qcd Qau Qmx Qa8d QoC Qpl QJ Qbf QQw QCh Qa8Z QaSf Qan.
Import Parameters.
Import QaSy QaT5 QaSt Qzl Qcl QaT Qo2 QoC QaSx QaSo QaSN QnL QaTR QaSn QaSm QaSk QjC QJ QG Qao Qeq QaTT QaSw Qbf Qaei Qa83 QaeZ Qaej Qaek.
Local Example first_checks:YCE gLT gTop/\YCE gTop gR3/\YCE gR3 gR2/\YCE gR2 gR1/\YCE gR1 gR0/\
YCE gR0 gFr/\YCE gFr gMk/\forallb(YqQ mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:YeY gLT QG.entry_call=[YGg] /\YeY gTop QG.entry_call=[YdLY] /\
YeY gR3 QG.entry_call=[rb3] /\YeY gR2 QG.entry_call=[rb2] /\YeY gR1 QG.entry_call=[rb1] /\
YeY gR0 QG.entry_call=[YbGp] /\YeY gFr QG.entry_call=[fr_dec] /\YeY gMk QG.entry_call=[FB] /\
YeY sBad QG.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:YCE mW mS/\YCE mS mF/\YCE mF mCh/\YCE mCh mK/\YCE mK mR/\YCE mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:YeY mS QG.entry_call=[YdPf] /\YeY mF QG.entry_call=[YdPe] /\
YeY mCh QG.entry_call=[YdPd] /\YeY mK QG.entry_call=[k_dec] /\
YeY mR QG.entry_call=[YiB] /\YeY mL QG.entry_call=[Y83].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F)vnd vk:=set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).
 
Definition YdQS {F}(e:state 64 F):=exists h node,mapped e/\Y8 e/\Ya e(strlit "node")node/\
Ycfa e h node/\Yb5 e Yc9 Yc8 YG.
Definition YdQT {F}(e:state 64 F):=forall u sp fr rest,reached FB e Y6N u ->Ymk u sp(fr::rest) ->forall t,evaluate(YEZ,u)=(None,t) ->exists node,Ya u(strlit "nd")node/\YPH u fr node.
 
Theorem YdQU {F}(start u:state 64 F):code start=Yh ->reached QG.entry_call start Y6N u ->exists w vnd vk,reached QG.entry_call start Y83 w/\eval(dec_clock w)YdQI=Some vnd/\
eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk/\evaluate(YwH,pre_scan(dec_clock w)vnd vk)=(None,u) /\
(forall r(st:state 64 F),reached r st Y83 w ->reached r st Y6N u).
Proof.
intros C R;destruct back_checks2 as(B3&B4&B5&B6&B7&B8);destruct site_checks2 as(S3&S4&S5&S6&S7&S8).
destruct(YdPj _ _ start _ _ B3 C R ltac:(vm_compute;reflexivity))as(p3&x3&R3&E3&M3).
pose proof(pin _ _ _ _ _ C S3 R3 M3)as ->;pose proof E3 as E3c;rewrite YdPg in E3;inversion E3 as[| |? ? ? ? Scan| | | | | | |];subst.
destruct(YdPj _ _ start _ _ B4 C R3 ltac:(vm_compute;reflexivity))as(p4&x4&R4&E4&M4).
pose proof(pin _ _ _ _ _ C S4 R4 M4)as ->;pose proof E4 as E4c;rewrite YdPh in E4;inversion E4 as[? ? ? ? ? v4 Ev4 _| | | | | | | | |];subst.
destruct(YdPj _ _ start _ _ B5 C R4 ltac:(vm_compute;reflexivity))as(p5&x5&R5&E5&M5).
pose proof(pin _ _ _ _ _ C S5 R5 M5)as ->;pose proof E5 as E5c;rewrite YdPi in E5;inversion E5 as[? ? ? ? ? v5 Ev5 _| | | | | | | | |];subst.
destruct(YdPj _ _ start _ _ B6 C R5 ltac:(vm_compute;reflexivity))as(p6&x6&R6&E6&M6).
pose proof(pin _ _ _ _ _ C S6 R6 M6)as ->;pose proof E6 as E6c;rewrite k_eq2 in E6;inversion E6 as[? ? ? ? ? vk Ek _| | | | | | | | |];subst.
destruct(YdPj _ _ start _ _ B7 C R6 ltac:(vm_compute;reflexivity))as(p7&x7&R7&E7&M7).
pose proof(pin _ _ _ _ _ C S7 R7 M7)as ->;pose proof E7 as E7c;rewrite YdQJ in E7;inversion E7 as[? ? ? ? ? vnd Enw _| | | | | | | | |];subst.
destruct(YdPj _ _ start _ _ B8 C R7 ltac:(vm_compute;reflexivity))as(p8&x8&R8&E8&M8).
pose proof(pin _ _ _ _ _ C S8 R8 M8)as ->;pose proof E8 as E8c;unfold Y83 in E8;inversion E8;subst.
cbn[eval]in Ev4,Ev5;injection Ev4 as<-;injection Ev5 as<-.
exists x8,vnd,vk;split;[exact R8|split;[exact Enw|split;[exact Ek|split;[rewrite<-YdQK;exact Scan|]]]].
intros r st Rw.
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[exact Rw|exact E8c].
Qed.
 
 
 
Definition YdQV {F}(start:state 64 F):=forall e,reached QG.entry_call start FB e ->mapped e/\Y8 e/\Yb5 e Yc9 Yc8 YG.
Definition YdQW {F}(e:state 64 F):=exists h node,Ya e(strlit "node")node/\Ycfa e h node.
End Qael.
Module Qaem.
Import Base Classical.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaf Qd0 QT QN QJ Qao SiteTracker QG.
Definition YdQX f(d:funname*(list(varname*shape)*(prog 64*shape))) :=match allcalls f(fst(snd(snd d)))with[]=>[]|_=>[fst d]end.
Definition guest_callers f:=flat_map(YdQX f)(functions guestAst).
Lemma YdQY fs g ps b rt f args:FLOOKUP(FUPDATE_LIST FEMPTY fs)g=Some(ps,(b,rt)) ->In args(allcalls f b) ->In g(flat_map(YdQX f)fs).
Proof.
intros D Site;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V.
apply in_flat_map;exists(g,(ps,(b,rt)));split;[exact V|].
unfold YdQX;cbn[fst snd];destruct(allcalls f b);[contradiction|now left].
Qed.
Local Opaque guestAst.
Theorem YdQZ {F} root(start caller:state 64 F)q f args g params body result:code start=Yh ->allcalls f root=[] ->guest_callers f=[g] ->FLOOKUP Yh g=Some(params,(body,result)) ->reached root start q caller ->YN q f args ->exists site before xs ls,reached root start site before/\YN site g xs/\
QJ.entry_call before g xs body ls result/\lreach body(set_locals ls(dec_clock before))q caller.
Proof.
intros C Init Only Decl At Here.
destruct(YNo _ _ _ _ At)as[Local|(p&s&name&xs&b&ls&rt&Path&Call&Enter&Local)].
{ pose proof(YfF _ _ _ _ _ _ Local Here)as I;now rewrite Init in I. }
pose proof Enter as(vs&_&L&_);unfold lookup_code in L;rewrite(YP _ _ C _ _ Path)in L.
destruct(FLOOKUP Yh name)as[[ps[pc sh]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate].
assert(DF:FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))name=Some(ps,(pc,sh)))by exact D.
pose proof(YdQY(functions guestAst)_ _ _ _ _ _ DF(YfF _ _ _ _ _ _ Local Here))as Member.
change(In name(guest_callers f))in Member;rewrite Only in Member;destruct Member as[Eq|[]];subst name;rewrite Decl in D;injection D as<- <- <-.
exists p,s,xs,ls;auto.
Qed.
Example reflected_fill_callers:guest_callers(strlit "_node_rlp_fill")=[strlit "node_rlp"] /\
guest_callers(strlit "node_rlp")=[strlit "node_hash"] /\
guest_callers(strlit "node_hash")=[strlit "mpt_root"].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Abbreviation rlp_name:=(strlit "node_rlp").
Local Abbreviation hash_name:=(strlit "node_hash").
Local Abbreviation YdQa:=(strlit "mpt_root").
Local Abbreviation YdQb:=(strlit "_node_rlp_fill").
Example wrapper_decls:FLOOKUP Yh rlp_name=Some([(strlit "node",One)],(Yi guestFn_node_rlp,Comb[One;One])) /\
FLOOKUP Yh hash_name=Some([(strlit "node",One)],(Yi guestFn_node_hash,One)) /\
FLOOKUP Yh YdQa=Some([(strlit "m",One);(strlit "out",One)],(Yi guestFn_mpt_root,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdQc {F}(start caller:state 64 F)q args:code start=Yh ->reached QG.entry_call start q caller ->YN q YdQb args ->exists root_entry hash_site hash_caller YdQd hash_locals
YdQe rlp_caller rlp_args rlp_locals,reached QG.entry_call start(Yi guestFn_mpt_root)root_entry/\
lreach(Yi guestFn_mpt_root)root_entry hash_site hash_caller/\
YN hash_site hash_name YdQd/\
QJ.entry_call hash_caller hash_name YdQd(Yi guestFn_node_hash)hash_locals One/\
lreach(Yi guestFn_node_hash)(set_locals hash_locals(dec_clock hash_caller))YdQe rlp_caller/\
YN YdQe rlp_name rlp_args/\
QJ.entry_call rlp_caller rlp_name rlp_args(Yi guestFn_node_rlp)rlp_locals(Comb[One;One]) /\
lreach(Yi guestFn_node_rlp)(set_locals rlp_locals(dec_clock rlp_caller))q caller.
Proof.
intros C At Here;destruct reflected_fill_callers as(R&H&T);destruct wrapper_decls as(DR&DH&DT).
destruct(YdQZ QG.entry_call start caller q YdQb args _ _ _ _ C eq_refl R DR At Here)as(r&v&ra&rl&AR&CR&ER&LR).
destruct(YdQZ QG.entry_call start v r rlp_name ra _ _ _ _ C eq_refl H DH AR CR)as(h&u&ha&hl&AH&CH&EH&LH).
destruct(YdQZ QG.entry_call start u h hash_name ha _ _ _ _ C eq_refl T DT AH CH)as(p&z&xs&ls&AP&CP&EP&LP).
exists(set_locals ls(dec_clock z)),h,u,ha,hl,r,v,ra,rl.
split;[|auto 8].
refine(reached_child _ _ _ _ _ _ AP _).
destruct p;cbn[YN]in CP;try contradiction;destruct CP as[-> ->];first[eapply called_run;exact EP|eapply bound_run;exact EP].
Qed.
End Qaem.
Module Qaen.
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
Import QaVz QaTG QN QT QU QpR QcX Qbm QbI.
Open Scope N_scope.
Local Opaque evaluate Yh.
Lemma YdQf {F}(s:state 64 F)e:eval s(Cmp Equal e(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->exists w,eval s e=Some(ValWord w) /\w<>n2w 0.
Proof.
cbn[eval];destruct(eval s e)as[[[w]| |]|];try discriminate;intros Test.
exists w;split;[reflexivity|intros ->;discriminate Test].
Qed.
Lemma YdQg {F}(s:state 64 F)e:eval s(Cmp NotEqual e(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->eval s e=Some(ValWord(n2w 0)).
Proof.
cbn[eval];destruct(eval s e)as[[[w]| |]|];try discriminate;cbn[ValWord word_cmp].
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;now subst|discriminate].
Qed.
Theorem YdQh {F}(s t:state 64 F)child ret:Ya s(strlit "child")child ->ret<>ValWord(n2w 0) ->evaluate(Yi guestFn__node_needs_rlp,s)=(Some(panSem.Return ret),t) ->child<>n2w 0/\memaddrs s child/\memory s child<>panSem.Word(n2w 0) /\
memaddrs s(child+n2w 8)%w/\memory s(child+n2w 8)%w=panSem.Word(n2w 0).
Proof.
intros Child Non Run.
destruct(Ycmj _ _ _ _ _ Non Run)as(G1&Rest).
destruct(Ycmj _ _ _ _ _ Non Rest)as(G2&Last).
destruct(Ycmj _ _ _ _ _ Non Last)as(G3&_).
destruct(YdQf _ _ G1)as(c&Read&C);change(Ya s(strlit "child")c)in Read.
unfold Ya in Read;rewrite Child in Read;injection Read as<-.
destruct(YdQf _ _ G2)as(tag&Read&NZ).
destruct(Yb5H _ _ _ Read)as(a&Addr&Dom&Value).
change(eval s(increment(strlit "child")(n2w 0))=Some(ValWord a))in Addr.
rewrite(Ybe s _ _(n2w 0)Child),(proj1 WORD_ADD_0)in Addr;injection Addr as<-.
destruct(Yb5H _ _ _(YdQg _ _ G3))as(b&B&Bd&Cell).
change(eval s(increment(strlit "child")(n2w 8))=Some(ValWord b))in B.
rewrite(Ybe s _ _(n2w 8)Child)in B;injection B as<-.
split;[exact C|split;[exact Dom|split;[rewrite Value;congruence|auto]]].
Qed.
Theorem YdQi {F}(s t:state 64 F)child found:code s=Yh ->Ya s(strlit "child")child ->evaluate(YcfD,s)=(None,t) ->Ya t(strlit "found")found ->found<>n2w 0 ->child<>n2w 0/\memaddrs s child/\memory s child<>panSem.Word(n2w 0) /\
memaddrs s(child+n2w 8)%w/\memory s(child+n2w 8)%w=panSem.Word(n2w 0).
Proof.
intros C Ch Run Fd Non.
destruct(Yc5 s t(Some(strlit "found"))_ _ Run)as(pc&ls&sh&ret&u& (vs&A&L&_) &Body&_&Loc).
cbn[extra.OPT_MMAP eval]in A;rewrite Ch in A;injection A as<-.
rewrite C in L;assert(D:FLOOKUP Yh(strlit "_node_needs_rlp")=Some([(strlit "child",One)],(Yi guestFn__node_needs_rlp,One)))by(vm_compute;reflexivity).
destruct(Yd2 _ _ _ _ _ _ _ _ D L)as(m& [= <-] &Arg& ->).
unfold Ya in Fd;rewrite Loc in Fd;cbn[YD7]in Fd;rewrite FLOOKUP_UPDATE in Fd;injection Fd as ->.
apply(YdQh(set_locals ls(dec_clock s))u child(ValWord found));[exact Arg|intro Eq;apply Non;now injection Eq|exact Body].
Qed.
End Qaen.
Module Qaeo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qd0 QT QN QJ Qao SiteTracker QG Qor Qeq Qmt Q5q Qac QU.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Lemma YdQj {F} g early tail(s u:state 64 F)q f args:lreach(Seq(If g early panLang.Skip)tail)s q u ->YN q f args ->ends_in_return early=true ->allcalls f(If g early panLang.Skip)=[] ->eval s g=Some(ValWord(n2w 0)) /\lreach tail s q u.
Proof.
intros At Here Stops Empty;destruct(lreach_seq _ _ _ _ _ At)as[(-> &_)|[Inside|(v&Guard&Rest)]].
- contradiction.
- pose proof(YfF _ _ _ _ _ _ Inside Here)as I;now rewrite Empty in I.
- rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Guard.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Guard.
+apply bool_decide_spec in Z;subst w;rewrite evaluate_eqn in Guard;injection Guard as<-;auto.
+exfalso;exact(YbIO early Stops s v Guard).
Qed.
Local Lemma YdQk {F} k sh name xs tail(s u:state 64 F)q args:lreach(DecCall k sh name xs tail)s q u ->YN q name args ->allcalls name tail=[] ->u=s/\args=xs.
Proof.
intros At Here Empty;destruct(Yl0 _ _ _ _ _ _ _ _ At)as[(-> & ->)|(b&ls&rt&val&z&_&_&_&Inside)].
- destruct Here as[_ ->];auto.
- pose proof(YfF _ _ _ _ _ _ Inside Here)as I;now rewrite Empty in I.
Qed.
Theorem YdQl {F}(en caller:state 64 F)q args:lreach(Yi guestFn_mpt_root)en q caller ->YN q(strlit "node_hash")args ->exists v,eval en(panLang.Load One(increment(strlit "m")(n2w 0)))=Some v/\
caller=set_var(strlit "root")v en/\args=[Var Local(strlit "root")] /\v<>ValWord(n2w 0).
Proof.
intros At Here;cbn[Yi guestFn_mpt_root body]in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(-> &_)|(v&R&Tail)];[contradiction|].
destruct(YdQj _ _ _ _ _ _ _ _ Tail Here eq_refl eq_refl)as(G&ToHash).
destruct(YdQk _ _ _ _ _ _ _ _ _ ToHash Here eq_refl)as(S&A).
exists v;split;[exact R|split;[exact S|split;[exact A|]]].
intro Eq;subst v;cbn[eval set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G;discriminate G.
Qed.
Import Qaen.
Theorem YdQm {F}(en caller:state 64 F)q args:lreach(Yi guestFn_node_hash)en q caller ->YN q(strlit "node_rlp")args ->eval en(panLang.Load One(increment(strlit "node")(n2w 24)))=Some(ValWord(n2w 0)) /\
caller=set_var(strlit "cached")(ValWord(n2w 0))en/\args=[Var Local(strlit "node")].
Proof.
intros At Here;cbn[Yi guestFn_node_hash body]in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(-> &_)|(v&R&Tail)];[contradiction|].
destruct(YdQj _ _ _ _ _ _ _ _ Tail Here eq_refl eq_refl)as(G&ToRlp).
pose proof(YdQg _ _ G)as Zero.
cbn[eval set_var set_locals locals]in Zero;rewrite FLOOKUP_UPDATE in Zero;injection Zero as ->.
destruct(YdQk _ _ _ _ _ _ _ _ _ ToRlp Here eq_refl)as(S&A).
auto.
Qed.
Import Qpc.
Local Lemma YdQn {F} g args(s t:state 64 F):code s=Yh ->evaluate(If g(Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;now subst.
- exfalso;exact(Y5W s t args None C E Logic.I).
Qed.
Theorem YdQo {F}(en caller:state 64 F)q args:code en=Yh ->lreach(Yi guestFn_node_rlp)en q caller ->YN q(strlit "_node_rlp_fill")args ->eval en(panLang.Load One(increment(strlit "node")(n2w 8)))=Some(ValWord(n2w 0)) /\
(exists tag,eval(set_var(strlit "cached")(ValWord(n2w 0))en)(panLang.Load One(increment(strlit "node")(n2w 0)))=Some(ValWord tag) /\ tag<>n2w 0) /\
caller=set_var(strlit "cached")(ValWord(n2w 0))en/\args=[Var Local(strlit "node")].
Proof.
intros C At Here;cbn[Yi guestFn_node_rlp body]in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(-> &_)|(v&R&Tail)];[contradiction|].
destruct(YdQj _ _ _ _ _ _ _ _ Tail Here eq_refl eq_refl)as(G&ToCheck).
pose proof(YdQg _ _ G)as Zero.
cbn[eval set_var set_locals locals]in Zero;rewrite FLOOKUP_UPDATE in Zero;injection Zero as ->.
destruct(lreach_seq _ _ _ _ _ ToCheck)as[(-> &_)|[Inside|(w&Guard&Rest)]];[contradiction| |].
{ pose proof(YfF _ _ _ _ _ _ Inside Here)as I;exact(False_rect _ I). }
pose proof(YdQf _ _(YdQn _ _(set_var(strlit "cached")(ValWord(n2w 0))en)w C Guard))as Tag.
pose proof(YMP _ _(set_var(strlit "cached")(ValWord(n2w 0))en)_ C Guard)as ->.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Inside|(w&_&End)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Inside)as[(-> & ->)|(b&u&Edge&_)];[|inversion Edge].
destruct Here as[_ ->];auto.
- pose proof(YfF _ _ _ _ _ _ End Here)as I;exact(False_rect _ I).
Qed.
End Qaeo.
Module Qaep.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaem Qaeo QJ Qao Qcl Qax QG QT QN Qaf SiteTracker QU Qeq QcX Qhv QpR Qac.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Definition YdQp(p:prog 64):bool:=match p with DecCall _ One f[] (DecCall _ One g _ _) =>bool_decide(f=strlit "scratch_mark") &&bool_decide(g=strlit "scratch_alloc")
|_=>false end.
Local Definition YdQb(f:funname):bool:=bool_decide(f=strlit "_node_rlp_fill").
Local Example origin_checks:forallb(YqQ YdQp YdQb)(functions guestAst)=true/\
forallb(YaG(YhY YdQp(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhY YdQp(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma YcQi {F}(s:state 64 F)f body ls sh key node:code s=Yh ->FLOOKUP Yh f=Some([(strlit "node",One)],(body,sh)) ->QJ.entry_call s f[Var Local key]body ls sh ->Ya s key node ->Ya(set_locals ls(dec_clock s))(strlit "node")node.
Proof.
intros C Decl En Key;destruct(Yo3 _ _ _ _ _ _ _ _ _[ValWord node]C Decl En
ltac:(cbn[extra.OPT_MMAP eval];now rewrite Key))as(_& ->);reflexivity.
Qed.
Theorem YdQq {F}(start en:state 64 F):code start=Yh ->reached QG.entry_call start(Yi guestFn__node_rlp_fill)en ->exists root h node,reached QG.entry_call start(Yi guestFn_mpt_root)root/\
Ya root(strlit "m")h/\memaddrs root h/\memory root h=panSem.Word node/\
node<>n2w 0/\Ya en(strlit "node")node/\Yl en=Yl root/\
memaddrs en node/\ memory en node<>panSem.Word(n2w 0) /\
memaddrs en(node+n2w 8)%w/\memory en(node+n2w 8)%w=panSem.Word(n2w 0) /\
memaddrs en(node+n2w 24)%w/\memory en(node+n2w 24)%w=panSem.Word(n2w 0).
Proof.
intros C At;destruct origin_checks as(D&P&X).
destruct(Yf2 YdQp(fun _=>false)YdQb D P _ start en _ C X eq_refl At eq_refl)as(q&caller&Path&_& [Bad|(f&args&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold YdQb in Name;apply bool_decide_spec in Name;subst f.
destruct(YdQc start caller q args C Path Here)as(root&hsite&hc&hargs&hls&rsite&rc&rargs&rls&Root&HPath&HSite&HEnter&RPath&RSite&REnter&FPath).
destruct(YdQl _ _ _ _ HPath HSite)as(rv&Read& -> & -> &Nonzero).
destruct(Yg4 _ _ _ Read)as(node& ->).
destruct(Yb5H _ _ _ Read)as(addr&E&Mem&Value).
destruct(YIw _ _ _ _ E)as(h&z&H&Z&A);cbn[eval]in Z;injection Z as<-.
injection A as ->;rewrite(proj1 WORD_ADD_0)in Mem,Value.
pose proof(YP _ _ C _ _ Root)as Code.
assert(Key:Ya(set_var(strlit "root")(ValWord node)root)(strlit "root")node)by reflexivity.
lazymatch type of HEnter with QJ.entry_call ?st _ _ _ _ _=>pose proof(YcQi st _ _ _ _ _ _ Code(proj1(proj2 wrapper_decls))HEnter Key)as HashNode end.
destruct(YdQm _ _ _ _ RPath RSite)as(Digest& -> & ->).
destruct(Yb5H _ _ _ Digest)as(address&A24&D24&V24).
lazymatch type of HashNode with Ya ?st _ _=>change(eval st(increment(strlit "node")(n2w 24))=Some(ValWord address))in A24;rewrite(Ybe st _ _(n2w 24)HashNode)in A24 end.
injection A24 as<-.
lazymatch type of FPath with lreach _ ?en0 _ _=>assert(RlpNode:Ya en0(strlit "node")node)end.
{ eapply YcQi;[exact Code|exact(proj1 wrapper_decls)|exact REnter|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact HashNode. }
lazymatch type of FPath with lreach _ ?st _ _=>destruct(YdQo st _ _ _ Code FPath Here)as(Miss& (tag&Tag&NZ) & -> & ->)end.
destruct(Yb5H _ _ _ Miss)as(a&Ea&Da&Va).
destruct(Yb5H _ _ _ Tag)as(b&Eb&Db&Vb).
lazymatch type of RlpNode with Ya ?st _ _=>change(eval st(increment(strlit "node")(n2w 8))=Some(ValWord a))in Ea;rewrite(Ybe st _ _(n2w 8)RlpNode)in Ea;assert(TNode:Ya(set_var(strlit "cached")(ValWord(n2w 0))st)(strlit "node")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact RlpNode)end.
lazymatch type of TNode with Ya ?st _ _=>change(eval st(increment(strlit "node")(n2w 0))=Some(ValWord b))in Eb;rewrite(Ybe st _ _(n2w 0)TNode),(proj1 WORD_ADD_0)in Eb end.
injection Ea as<-;injection Eb as<-.
assert(Fn:FLOOKUP Yh(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(Yi guestFn__node_rlp_fill,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Look&_);unfold lookup_code in Look.
lazymatch type of Look with context[code ?st]=>change(code st)with(code root)in Look end.
rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as _ Eq|discriminate].
subst sh.
exists root,h,node;refine(conj Root(conj H(conj Mem(conj Value(conj _(conj _(conj eq_refl(conj Db(conj _(conj Da(conj Va(conj D24 V24)))))))))))).
- intros ->;apply Nonzero;reflexivity.
- eapply YcQi;[exact Code|exact Fn|exact Enter|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact RlpNode.
- intros Z;apply NZ.
assert(Eq:panSem.Word tag=panSem.Word(n2w 0))by exact(eq_trans(eq_sym Vb)Z).
now injection Eq.
Qed.
Theorem YdQr {F}(start en:state 64 F):code start=Yh ->reached QG.entry_call start(Yi guestFn__node_rlp_fill)en ->exists root h node,reached QG.entry_call start(Yi guestFn_mpt_root)root/\
Ya root(strlit "m")h/\memaddrs root h/\memory root h=panSem.Word node/\
node<>n2w 0/\Ya en(strlit "node")node/\Yl en=Yl root/\
memaddrs en node/\ memory en node<>panSem.Word(n2w 0) /\
memaddrs en(node+n2w 8)%w/\memory en(node+n2w 8)%w=panSem.Word(n2w 0).
Proof.
intros C At;destruct(YdQq start en C At)as(root&h&n&R&H&D&Read&NZ&N&Frame&T&Non&DC&Miss&_).
exists root,h,n;exact(conj R(conj H(conj D(conj Read(conj NZ(conj N(conj Frame(conj T(conj Non(conj DC Miss)))))))))).
Qed.
Theorem YdQs {F}(start en:state 64 F):code start=Yh ->reached QG.entry_call start(Yi guestFn__node_rlp_fill)en ->exists root h node,reached QG.entry_call start(Yi guestFn_mpt_root)root/\
Ya root(strlit "m")h/\memaddrs root h/\memory root h=panSem.Word node/\
node<>n2w 0/\Ya en(strlit "node")node/\Yl en=Yl root.
Proof.
intros C At;destruct(YdQr start en C At)as(root&h&node&Visit&Handle&D&Read&NZ&Nd&Frame&_).
exists root,h,node;exact(conj Visit(conj Handle(conj D(conj Read(conj NZ(conj Nd Frame)))))).
Qed.
Import QaTV QaTT.
Corollary YdQt {F}(start en:state 64 F):code start=Yh ->reached QG.entry_call start(Yi guestFn__node_rlp_fill)en ->exists root h node,reached QG.entry_call start(Yi guestFn_mpt_root)root/\
Ya root(strlit "m")h/\memaddrs root h/\memory root h=panSem.Word node/\node<>n2w 0/\
Ya en(strlit "node")node/\Yl en=Yl root/\
(YFn root h ->Ycfa en h node).
Proof.
intros C At;destruct(YdQs start en C At)as(root&h&node&Visit&Handle&Domain&Cell&Live&Local&Frame).
exists root,h,node;split;[exact Visit|split;[exact Handle|split;[exact Domain|split;[exact Cell|split;[exact Live|split;[exact Local|split;[exact Frame|]]]]]]].
intros(hp&rootnode&nodes&kinds&Pool&Data&Read&Child).
rewrite Cell in Read;injection Read as<-;destruct Child as[Z|In];[contradiction|].
change(Ycfa(Yl en)h node);rewrite Frame.
exists hp,nodes,kinds;exact(conj Pool(conj Data In)).
Qed.
Example reflected_root_owners:guest_callers(strlit "mpt_root")=[strlit "build_mpt_indexed";strlit "compute_state_root"].
Proof. vm_compute;reflexivity. Qed.
Theorem YdQu {F}(start en:state 64 F):code start=Yh ->reached QG.entry_call start(Yi guestFn__node_rlp_fill)en ->exists rlp,reached QG.entry_call start(Yi guestFn_node_rlp)rlp/\Yl en=Yl rlp.
Proof.
intros C At;destruct origin_checks as(D&P&X).
destruct(Yf2 YdQp(fun _=>false)YdQb D P _ start en _ C X eq_refl At eq_refl)as(q&u&Path&_& [Bad|(f&args&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct(YdQZ QG.entry_call start u q(strlit "_node_rlp_fill")args _ _ _ _ C eq_refl(proj1 reflected_fill_callers)(proj1 wrapper_decls)Path Here)as(p&s&xs&bindings&Earlier&Call&Act&Local).
set(rlp:=set_locals bindings(dec_clock s))in*.
assert(Visit:reached QG.entry_call start(Yi guestFn_node_rlp)rlp).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
destruct(YdQo rlp _ _ _(YP _ _ C _ _ Visit)Local Here)as(_&_& -> &_).
exists rlp;exact(conj Visit eq_refl).
Qed.
End Qaep.
Module Qaeq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaem Qaep Qcl Qaf Qao QG SiteTracker QJ Qax QN QT Qd0.
Open Scope N_scope.
Local Definition root_shape(p:prog 64):bool:=match p with Dec k One _(Seq(If _ _ panLang.Skip) (DecCall _ One f _ _))=>bool_decide(k=strlit "root") &&bool_decide(f=strlit "node_hash")
|_=>false end.
Local Definition YdQa(f:funname):bool:=bool_decide(f=strlit "mpt_root").
Local Example origin_checks:forallb(YqQ root_shape YdQa)(functions guestAst)=true/\
forallb(YaG(YhY root_shape(fun _=>false))(fun _=>true))(functions guestAst)=true/\
excludes_site(YhY root_shape(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition arg k:=Var Local(strlit k):exp 64.
Local Example root_args:allcalls(strlit "mpt_root")(Yi guestFn_build_mpt_indexed)=[[arg "m";arg "out"]] /\
allcalls(strlit "mpt_root")(Yi guestFn_compute_state_root)=[[arg "mpt";arg "root"];[arg "state_mpt";arg "out"]].
Proof. vm_compute;auto. Qed.
Local Example declarations:FLOOKUP Yh(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yi guestFn_build_mpt_indexed,One)) /\
FLOOKUP Yh(strlit "compute_state_root")=Some([(strlit "out",One)],(Yi guestFn_compute_state_root,One)).
Proof. vm_compute;auto. Qed.
Local Transparent Yh.
Local Opaque guestAst.
Theorem YdQv {F}(start root:state 64 F):code start=Yh ->reached QG.entry_call start(Yi guestFn_mpt_root)root ->exists body en site caller args ls,reached QG.entry_call start body en/\lreach body en site caller/\YN site(strlit "mpt_root")args/\
QJ.entry_call caller(strlit "mpt_root")args(Yi guestFn_mpt_root)ls One/\root=set_locals ls(dec_clock caller) /\
((body=Yi guestFn_build_mpt_indexed/\args=[arg "m";arg "out"]) \/
(body=Yi guestFn_compute_state_root/\(args=[arg "mpt";arg "root"] \/args=[arg "state_mpt";arg "out"]))).
Proof.
intros C At;destruct origin_checks as(D&P&X).
destruct(Yf2 root_shape(fun _=>false)YdQa D P _ start root _ C X eq_refl At eq_refl)as(q&u&Path&_& [Bad|(f&args&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof Enter as(vs&_&L&_);unfold lookup_code in L;rewrite(YP _ _ C _ _ Path),(proj2(proj2 wrapper_decls))in L.
destruct(_&&_)%bool in L;[injection L as _<-|discriminate].
destruct(YNo _ _ _ _ Path)as[Local|(p&s&name&xs&body&bindings&rt&Earlier&Call&Act&Local)].
{ exact(False_rect _(YfF _ _ _ _ _ _ Local Here)). }
pose proof Act as(av&_&Look&_);unfold lookup_code in Look;rewrite(YP _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yh name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
assert(Visited:reached QG.entry_call start pc(set_locals bindings(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(YfF _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yh in DF.
pose proof(YdQY(functions guestAst)name params pc r(strlit "mpt_root")args DF A)as M.
change(In name(guest_callers(strlit "mpt_root")))in M;rewrite reflected_root_owners in M.
exists pc,(set_locals bindings(dec_clock s)),q,u,args,ls;refine(conj Visited(conj Local(conj Here(conj Enter(conj eq_refl _))))).
destruct declarations as(B&S);destruct root_args as(BA&SA).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=Yi guestFn_build_mpt_indexed)by congruence;subst pc;change(In args(allcalls(strlit "mpt_root")(Yi guestFn_build_mpt_indexed)))in A;rewrite BA in A;destruct A as[<-|[]];auto.
- rewrite S in Decl;assert(T:pc=Yi guestFn_compute_state_root)by congruence;subst pc;change(In args(allcalls(strlit "mpt_root")(Yi guestFn_compute_state_root)))in A;rewrite SA in A;destruct A as[<-|[<-|[]]];auto.
Qed.
End Qaeq.
Module Qaer.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaem Qaf Qao SiteTracker QJ QN QT Qd0 Qor Qeq QaKt QaKr QaKq.
Local Definition index_root_tail:=match YcHb with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Open Scope N_scope.
Local Opaque evaluate Yh.
Local Lemma YdQw {F} k sh name xs tail(s u:state 64 F)q args:lreach(DecCall k sh name xs tail)s q u ->YN q(strlit "mpt_root")args ->name<>strlit "mpt_root" ->exists v,lchild(DecCall k sh name xs tail)s tail v/\lreach tail v q u.
Proof.
intros R Here Diff;destruct(lreach_first _ _ _ _ R)as[(-> &_)|(t&v&E&Rest)].
- destruct Here as[X _];congruence.
- inversion E;subst;eexists;split;[exact E|exact Rest].
Qed.
Theorem YdQx {F}(en caller:state 64 F)q args:lreach(Yi guestFn_build_mpt_indexed)en q caller ->YN q(strlit "mpt_root")args ->exists marked init,lchild(Yi guestFn_build_mpt_indexed)en YcHa marked/\
lchild YcHa marked YcHb init/\
let head:=set_var(strlit "i")(ValWord(n2w 0))init in
reached(Yi guestFn_build_mpt_indexed)en Yu4 head/\
evaluate(Yu4,head)=(None,caller) /\
reached(Yi guestFn_build_mpt_indexed)en index_root_tail caller.
Proof.
intros R Here;destruct(YdQw _ _ _ _ _ _ _ _ _ R Here ltac:(discriminate))as(m&Mark&R1).
destruct(YdQw _ _ _ _ _ _ _ _ _ R1 Here ltac:(discriminate))as(init&New&R2).
destruct(lreach_dec _ _ _ _ _ _ _ R2)as[(-> &_)|(v&Read&R3)];[contradiction|].
injection Read as<-.
destruct(lreach_seq _ _ _ _ _ R3)as[(-> &_)|[InLoop|(post&Run&R4)]];[contradiction| |].
{ exact(False_rect _(YfF _ _ _ _ _ _ InLoop Here)). }
destruct(lreach_seq _ _ _ _ _ R4)as[(-> &_)|[InCall|(end_&_&Suffix)]];[contradiction| |].
2:{ exact(False_rect _(YfF _ _ _ _ _ _ Suffix Here)). }
destruct(lreach_first _ _ _ _ InCall)as[(_& ->)|(p&s&E&_)];[|inversion E].
exists m,init;split;[exact Mark|split;[exact New|]].
set(head:=set_var(strlit "i")(ValWord(n2w 0))init).
assert(I:reached(Yi guestFn_build_mpt_indexed)en YcHb init)by exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (Yvh _ _ _ _ Mark)) (Yvh _ _ _ _ New)).
assert(P:reached(Yi guestFn_build_mpt_indexed)en(Seq Yu4 index_root_tail)head).
{ eapply reached_child;[exact I|apply dec_run;reflexivity]. }
split;[exact(reached_child _ _ _ _ _ _ P(seq_left_run _ _ _))|].
split;[exact Run|exact(reached_child _ _ _ _ _ _ P(seq_right_run _ _ _ _ Run))].
Qed.
End Qaer.
Module Qaes.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaer QaRt QaUc QgL QgD Qae QaTW QaTV QaOm QRR QcE QaKr QaKq QdA Qrr Qfu Qam QG QJ Qeq Qaf Qaa Qao SiteTracker QU QT QN Qaj Qch Qav Qai Qan QQ QaO QaKt QBz Qad QM0 QaUb.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):lchild(DecCall k sh name xs tail)s tail t ->exists b ls rt val z,QJ.entry_call s name xs b ls rt/\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.
Theorem YdQy input ctxt s0 k entry site caller args hdr mark arr n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yi guestFn_build_mpt_indexed)entry ->lreach(Yi guestFn_build_mpt_indexed)entry site caller ->YN site(strlit "mpt_root")args ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->Y99 entry mark arr n ->(0<n ->YxL start hdr arr) ->w2n hdr<=w2n mark ->w2n mark<=w2n Yz ->YcA entry hdr ->lower<=clock caller ->Ya caller(strlit "m")mark/\YFn caller mark.
Proof.
intros D start At Lex Here Prior Saved Call Order Low Fit Tab Cut.
pose proof Call as(Hp&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(YdQx entry caller site args Lex Here)as(en&init&Mark&New&Head&Loop&Tail).
assert(Init:reached QG.entry_call start YcHb init).
{ exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(Yvh _ _ _ _ Mark)) (Yvh _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc&ls&rt&val&z& (vs&A&Look&Tick) &Run& ->).
pose proof(Yaj _ _ _ _ _ _ _ _ _ C YOL Look)as ->.
destruct(Yl7(set_locals ls(dec_clock entry))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b&ps&sh&v&fin&Enter&Build& ->).
assert(Fn:FLOOKUP Yh(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yi guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>destruct(Yo3 st name xs body ls rt _ _ _[ValWord(n2w 0);ValWord(n2w 0)]C Fn Enter eq_refl)as(-> & ->)end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFN inside fin mark _ _ v C Hp Fit R S Build)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in*end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
destruct(YcHd start u M(Yae _ _ _ D)Init)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Tu:YcA u hdr).
{ apply(Yqk entry u hdr hdr Tab(N.le_refl _)).
- change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Build)).
- intros a _ Small;apply Mem;left;lia. }
assert(Inv:YcWD head hdr mark).
{ split;[exact(YcJk u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
pose proof(Yn _ _ _ _ _ _ At Head)as Actual.
destruct(YccC input ctxt s0 k head caller hdr mark lower D Prior Saved Low Actual Inv Loop Cut)as(Graph&_&Handle).
split;[exact Handle|apply(Ycfk caller mark Graph)].
apply(Yci9 input ctxt s0 k hdr lower D Prior Saved entry mark arr n At Call Order
mark head caller Hp Low Owned Inv Head);try assumption.
- intros key[<-|[<-|[]]];unfold head,u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia.
Qed.
End Qaes.
Module Qaet.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaep Qaeq Qaes QaTV QaTT QgL QgD Qae Qad QcE QG SiteTracker QJ Qao Qaf QT QN QU Qav Qaj Qai Qac Qaem Qeq.
Open Scope N_scope.
Local Opaque evaluate Yh guestAst.
Local Lemma root_handle_argument {F}(s:state 64 F)key dst ls h:code s=Yh ->QJ.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](Yi guestFn_mpt_root)ls One ->Ya(set_locals ls(dec_clock s))(strlit "m")h ->Ya s key h.
Proof.
intros C Enter H;pose proof Enter as(vs&A&_).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as<-.
destruct(Yo3 s _ _ _ _ _ _ _ _[v;out]C(proj2(proj2 wrapper_decls))Enter
ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_& ->).
unfold Ya in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.
Definition YdQz {F}(start entry:state 64 F):=exists hdr mark arr n,Y99 entry mark arr n/\(0<n ->YxL start hdr arr) /\
w2n hdr<=w2n mark/\ w2n mark<=w2n Yz/\ YcA entry hdr.
End Qaet.
Module Qaeu.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Parameters.
Import Qaep QaOP QaS Qcw Qai Qan Qcd QQ QG QT QN QJ Qaf Qaa Qab Qac Qau.
Open Scope N_scope.
Theorem YdR0 {F}(start e:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->reached QG.entry_call start(Yi guestFn__node_rlp_fill)e ->mapped e/\Y8 e/\YaJ(w2n YG)(globals e) /\
Yb5 e Yc9 Yc8 YG.
Proof.
intros M B Prior Saved At;destruct(YdQu start e(proj1 M)At)as(rlp&Visit&Eq).
destruct(YcVi start rlp(Yi guestFn_node_rlp)M B eq_refl Visit)as(Alloc&Layout).
split;[exact(path_mapped _ _ _ _ M At)|split].
- exact(Ymp start e(Yi guestFn__node_rlp_fill)0 M B Prior Saved eq_refl At(N.le_0_l _)).
- change(YaJ(w2n YG)(globals(Yl e)) /\
Yb5(Yl e)Yc9 Yc8 YG).
rewrite Eq;exact(conj Alloc Layout).
Qed.
End Qaeu.
Module Qaev.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ.
Open Scope N_scope.
Local Opaque evaluate Yh.
Import QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO.
Import QaSr QaSk Qpl QaDX Qa8a QPG Qzl Qae Qau Qcd Qoi QqC Qa9E QCh.
Import alignment.
Import Parameters.
Import QaP Qzl QaSt QaWO QaWN QaSh.
 
Lemma YdR1 {F}(s:state 64 F)fr node hp live kinds:holds(YlK kinds live)(memory s) ->live node ->YPP s fr node hp live kinds ->memory s node<>panSem.Word(n2w 0).
Proof.
intros Graph In Saved Z;pose proof(proj1(Graph node In))as T;rewrite Z in T;unfold YPP in Saved.
destruct(kinds node);[contradiction| | |];apply(f_equal w2n)in T;vm_compute in T;discriminate T.
Qed.
End Qaev.
Module Qaew.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO QaTP QaT5 QaSt QaT4 QaSk QaTN Qj9 Qmx QPG Qzl Qcd Qau Qae QaSQ Qpl QaC Qpo Qa8Y Qfz QfT Qa8d Qa8c.
Import Parameters.
Import QaT8 QaTD QaTF QaTI QaT5 QaTO QaTJ QaTN QaT4 QaSt QPG QaSk Qmx Qfz Qau Qnf Qa83 Qzl Qcd QaSQ QaTL Qqr Qpo QaN QfT.
Import alignment.
Import QaTJ QaTN QaDY QaDX Qa8c QaSm Qp8 QaTB QaTC QaT7 QaT5 Qau QaTA Qiy QaSV QaSR QaS Qi3 QaTE QaT4 QaSQ QfT.
Import QaT0 QaT1 QaT2 QaSq QCh QaDb QnL Qa2 ProtectedGlobal.
Import QaSz QaDR QaSl QfD QaSh QaKz QC6 Q3M Q1H QS9 QRR QzY QWH QjY Qec Qnf QaTM QaTH Qpo Qmx Qfz QaTK Qdf Qir Qbm QaTL QaC QTA QaTG Qj9 Qa83 QaN Qoi Qw0 QpC QaP Qa8Y QjP QaSr QaSt QaSp QaT3 QaSk Qpl QPG Qzl Qae Qcd Qa8Z Qch.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbw QbC QJt QIs QC6 Qad Qa0 Qtl Qbc QiP QKM QEz QKL QLc QGr Qqo Qql Qds Qh1 QLM QaM Qao QHP Qri QGO Qjy QL4 QMd QMc Qcd QaP QfH QeA Qw0 QZ QFB QlF QlB QL3 QMb QpC QMx Qlt Qau QfT QaC QaO QLy QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Import Qa8q Qa8m Qoi QaSQ QlM Qmx Qa8d QaSV QaSU QaDW Qay QaSp QaSq QaDY QaDX QPG QS9 QaSz QaSh QfD QaSl Qzl QaP Qpl QaDR Qcd Qa8Z Qae.
Import panSem.
Import asm.
Import QaVz QaTG QN QT QU QpR QcX Qbm QbI QaSk Qpl QaDX Qa8a QPG Qzl Qae Qau Qcd Qoi QqC Qa9E QCh QaTQ QaTP QaTO QaTJ QaTC QaTD QaTE QaTF QaT3 QaT1 QaSm QaTN QaTL QaTK QaTM QaTH QaT4 QaSV QaSp QaSU QaSr QaT2 Qaen QaSt Qaev QaWO QaWN.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Definition YdR2 {F}(t:state 64 F)(live:word 64->Prop)(m:word 64->word_lab 64):=forall found,Ya t(strlit "found")found ->found<>n2w 0 ->exists c,Ya t(strlit "child")c/\live c/\m c<>panSem.Word(n2w 0).
Lemma YdR3 {F}(s t:state 64 F)n i:code s=Yh ->Ya s(strlit "nd")n ->Ya s(strlit "i")(n2w i) ->evaluate(child_step,s)=(None,t) ->forall found,Ya t(strlit "found")found ->found<>n2w 0 ->memory s(Ynn(memory s)n i)<>panSem.Word(n2w 0).
Proof.
intros C Nd Idx Run f Fd Non.
destruct(Ya3 _ _ _ _ Run)as(x&Select&Rest);destruct(Ya3 _ _ _ _ Rest)as(y&Inc&Call).
destruct(YcY _ _ _ _ Select)as(v&Read& ->);pose proof(YcfL s n i v Nd Idx Read)as ->.
destruct(YcY _ _ _ _ Inc)as(w&ReadI& ->).
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in Call end.
assert(Ch:Ya en(strlit "child")(Ynn(memory s)n i))by(unfold en,Ya;cbn[set_var locals];try rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YdQi en t _ f C Ch Call Fd Non)as(_&_&Tag&_);exact Tag.
Qed.
Theorem YdR4 {F}(s t:state 64 F)live kinds n i m:code s=Yh ->holds(YlK kinds live)(memory s) ->live n ->kinds n=branch_block ->Ya s(strlit "nd")n ->Ya s(strlit "i")(n2w i) ->i<=16 ->memory s=m ->YdR2 s live m ->evaluate(While YaDp child_step,s)=(None,t) ->
(exists j,i<=j<=16/\Ya t(strlit "i")(n2w j)) /\YdR2 t live m/\memory t=m.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t i Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel C Graph In K Nd Idx Bound Mm Sel E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YaDp)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active;[|injection E as<-;split;[exists i;split;[lia|exact Idx]|exact(conj Sel Mm)]].
assert(Nz:w<>n2w 0)by(intros ->;discriminate Active).
destruct(YaDq s w G Nz)as(j&J&Small);unfold Ya in J,Idx;rewrite Idx in J;injection J as<-.
assert(Lt:i<16).
{ change(Yfa(n2w i)<Yfa(n2w 16))in Small;unfold Yfa in Small.
change(INT_MIN 64)with 9223372036854775808 in Small;change(dimword 64)with 18446744073709551616 in Small.
rewrite !w2n_n2w in Small;change(dimword 64)with 18446744073709551616 in Small;rewrite !N.mod_small in Small by lia;lia. }
destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(child_step,dec_clock s))as[[r|]mid]eqn:Step.
{ pose proof(Yun child_step eq_refl _ _ _ Step)as Ordinary;destruct r;contradiction||discriminate E. }
destruct(YcfM(dec_clock s)mid live kinds n i C Graph In K Nd Idx Lt Step)as(Next&Ch&When).
pose proof(YdR3(dec_clock s)mid n i C Nd Idx Step)as TagW.
pose proof(YbGb child_step(dec_clock s)mid None eq_refl C Step)as Mem.
assert(Gm:holds(YlK kinds live)(memory mid))by(rewrite Mem;exact Graph).
assert(Nm:Ya mid(strlit "nd")n)by(unfold Ya;rewrite(Ybi(strlit "nd")child_step eq_refl _ _ _ Step Logic.I);exact Nd).
assert(Mmid:memory mid=m)by(rewrite Mem;exact Mm).
assert(Sm:YdR2 mid live m).
{ intros f Fd Non;eexists;split;[exact Ch|split;[exact(When f Fd Non)|rewrite<-Mm;exact(TagW f Fd Non)]]. }
pose proof(evaluate_clock _ _ _ _ Step)as B;cbn[clock dec_clock set_clock]in B.
destruct(IH(clock mid)ltac:(lia)mid t(i+1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Gm In K Nm Next ltac:(lia)Mmid Sm E)as((j&Bounds&Final) &Good&Mt);split;[exists j;split;[lia|exact Final]|exact(conj Good Mt)].
Qed.
Theorem YdR5 {F}(s t:state 64 F)n fr i live kinds:code s=Yh ->holds(YlK kinds live)(memory s) ->live n ->kinds n=branch_block ->Ya s(strlit "nd")n ->Ya s(strlit "top")fr ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->(forall c,live c ->c<>(fr+n2w 16)%w) ->evaluate(YcfP,s)=(None,t) ->
(exists j,i<=j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\YdR2 t live(memory t).
Proof.
intros C Graph In K Nd Top Zero Cur B Away Run.
destruct(YdV _ _ _ _ _ _ Run)as(v&u&Read&Body& ->);pose proof(YFo s _ fr 16 _ v Top Cur Read)as ->.
destruct(Ya3 _ _ _ _ Body)as(mid&Loop&Store).
lazymatch type of Loop with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Ne:Ya en(strlit "nd")n)by(unfold en,Ya;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Nd).
assert(Ie:Ya en(strlit "i")(n2w i))by(unfold en,Ya;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Init:YdR2 en live(memory s)).
{ intros f Fd Non;unfold en,Ya in Fd;cbn[set_var locals]in Fd;try rewrite FLOOKUP_UPDATE in Fd;rewrite Zero in Fd;injection Fd as E;congruence. }
destruct(YdR4 en mid live kinds n i(memory s)C Graph In K Ne Ie B eq_refl Init Loop)as((j&Bounds&Idx) &Sel&Mm).
assert(Tm:Ya mid(strlit "top")fr).
{ unfold Ya;rewrite(Ybi(strlit "top")(While YaDp child_step)eq_refl _ _ _ Loop Logic.I);unfold en;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Top. }
destruct(QjP.header_store mid u _ fr 16(Var Local(strlit "i"))(n2w j)Tm Idx Store)as(L&_&W).
split;[exists j;split;[exact Bounds|change(memory u(fr+n2w 16)%w=Word(n2w j));rewrite W;destruct(decide _);congruence]|].
intros f Fd Non;assert(Fm:Ya mid(strlit "found")f).
{ unfold Ya in Fd;rewrite Yb0c in Fd by discriminate;rewrite L in Fd;exact Fd. }
destruct(Sel f Fm Non)as(c&Ch&Good&Tag);exists c;split;[apply YcI;[discriminate|unfold Ya;rewrite L;exact Ch]|split;[exact Good|]].
change(memory u c<>Word(n2w 0));rewrite W;destruct(decide _)as[E|_];[exfalso;exact(Away c Good E)|rewrite Mm;exact Tag].
Qed.
Theorem YdR6 {F}(s t:state 64 F)n fr i live kinds:code s=Yh ->holds(YlK kinds live)(memory s) ->live n ->kinds n=extension_block ->Ya s(strlit "nd")n ->Ya s(strlit "top")fr ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->(n+n2w 48)%w<>(fr+n2w 16)%w ->evaluate(YcfG,s)=(None,t) ->
(exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\YdR2 t live(memory t).
Proof.
intros C Graph In K Nd Top Zero Cur B Away Run;destruct(Yqs _ _ _ _ Run)as[(w&Guard&NZ&Take)| ->].
2:{split;[exists i;auto|intros found Fd Non;unfold Ya in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(Ya3 _ _ _ _ Take)as(x&Store&Tail);destruct(Ya3 _ _ _ _ Tail)as(y&Assign&Call).
destruct(QjP.header_store s x(strlit "top")fr 16(panLang.Const(n2w 1))(n2w 1)Top eq_refl Store)as(Lx&_&Mx).
assert(Nx:Ya x(strlit "nd")n)by(unfold Ya;rewrite Lx;exact Nd).
destruct(memory s(n+n2w 48)%w)as[c]eqn:Cell.
assert(Cx:memory x(n+n2w 48)%w=Word c)by(rewrite Mx;destruct(decide _);congruence).
destruct(YcY _ _ _ _ Assign)as(v&Read& ->);pose proof(YFo x _ n 48 c v Nx Cx Read)as ->.
pose proof(proj2(Graph n In))as Edge;unfold YHS in Edge;rewrite K,Cell in Edge.
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
assert(Ch:Ya en(strlit "child")c)by(unfold en,Ya;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ce:code en=Yh)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Store)C)).
destruct(YcfF en t live c Ce Ch Edge Call)as(CT&Live).
pose proof(YbGb YcfD en t None eq_refl Ce Call)as Mt.
split;[exists 1;split;[lia|]|intros f Fd Non;exists c;split;[exact CT|split;[exact(Live f Fd Non)|]]].
- rewrite Mt;change(memory x(fr+n2w 16)%w=Word(n2w 1));rewrite Mx;destruct(decide _);congruence.
- rewrite Mt;destruct(YdQi en t c f Ce Ch Call Fd Non)as(_&_&Tag&_);exact Tag.
Qed.
Theorem YdR7 {F}(s t:state 64 F)hp live kinds n fr sp rest i:mapped s ->Yo s hp ->Yke(w2n hp)live kinds ->holds(YlK kinds live)(memory s) ->Ymk s sp(fr::rest) ->w2n hp<=w2n Yz ->live n ->Ya s(strlit "nd")n ->Ya s(strlit "k")(Yn5(kinds n)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->evaluate(YwH,s)=(None,t) ->
(exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\YdR2 t live(memory t).
Proof.
intros M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run.
pose proof Stack as(_&Low&Top&Base&_&_&Tail).
pose proof(YbFf _ _ _ Tail)as End;pose proof(w2n_lt hp).
assert(Fr16:w2n(fr+n2w 16)%w=w2n fr+16)by(apply Yq;unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia).
assert(Away:forall a,w2n a+8<=w2n hp ->a<>(fr+n2w 16)%w).
{ intros a Fit Eq;apply(f_equal w2n)in Eq;rewrite Fr16 in Eq;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
assert(Idle:t=s ->(exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\YdR2 t live(memory t)).
{ intros ->;split;[exists i;auto|intros f Fd Non;unfold Ya in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(kinds n)eqn:K;cbn[Yn5]in Tag.
all:change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))YcfG YbGf,s)=(None,t))in Run.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
3:{ change(evaluate(YcfG,s)=(None,t))in Run.
apply(YdR6 s t n fr i live kinds(proj1 M)Graph In K Nd Top Zero Cur B);[|exact Run].
pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[Ydr]in Fit.
apply Away;rewrite Yq by(change(dimword 64)with 18446744073709551616 in*;lia);lia. }
all:change(evaluate(YbGf,s)=(None,t))in Run;cbv[YbGf YwH YiB first_loop Yi guestFn__node_rlp_fill body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
1,2:change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;apply Idle;reflexivity.
destruct(YdR5 s t n fr i live kinds(proj1 M)Graph In K Nd Top Zero Cur B
ltac:(intros c Lc;apply Away;pose proof(proj1 Blocks c Lc);pose proof(YoY(kinds c));lia)Run)as((j&Bounds&Cell) &Sel).
split;[exists j;split;[lia|exact Cell]|exact Sel].
Qed.
End Qaew.
Module Qaex.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO QaTP QaT5 QaSt QaT4 QaSk QaTN Qj9 Qmx QPG Qzl Qcd Qau Qae QaSQ Qpl QaC Qpo Qa8Y Qfz QfT Qa8d Qa8c.
Import Parameters.
Import QaT8 QaTD QaTF QaTI QaT5 QaTO QaTJ QaTN QaT4 QaSt QPG QaSk Qmx Qfz Qau Qnf Qa83 Qzl Qcd QaSQ QaTL Qqr Qpo QaN QfT.
Import alignment.
Import QaTJ QaTN QaDY QaDX Qa8c QaSm Qp8 QaTB QaTC QaT7 QaT5 Qau QaTA Qiy QaSV QaSR QaS Qi3 QaTE QaT4 QaSQ QfT.
Import QaT0 QaT1 QaT2 QaSq QCh QaDb QnL Qa2 ProtectedGlobal.
Import QaSz QaDR QaSl QfD QaSh QaKz QC6 Q3M Q1H QS9 QRR QzY QWH QjY Qec Qnf QaTM QaTH Qpo Qmx Qfz QaTK Qdf Qir Qbm QaTL QaC QTA QaTG Qj9 Qa83 QaN Qoi Qw0 QpC QaP Qa8Y QjP QaSr QaSt QaSp QaT3 QaSk Qpl QPG Qzl Qae Qcd Qa8Z Qch.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbw QbC QJt QIs QC6 Qad Qa0 Qtl Qbc QiP QKM QEz QKL QLc QGr Qqo Qql Qds Qh1 QLM QaM Qao QHP Qri QGO Qjy QL4 QMd QMc Qcd QaP QfH QeA Qw0 QZ QFB QlF QlB QL3 QMb QpC QMx Qlt Qau QfT QaC QaO QLy QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Import Qa8q Qa8m Qoi QaSQ QlM Qmx Qa8d QaSV QaSU QaDW Qay QaSp QaSq QaDY QaDX QPG QS9 QaSz QaSh QfD QaSl Qzl QaP Qpl QaDR Qcd Qa8Z Qae.
Import panSem.
Import asm.
Import QaVz QaTG QpR Qbm QbI QaSk Qpl QaDX Qa8a QPG Qae Qau Qcd Qoi QqC Qa9E QCh QaTQ QaTP QaTO QaTJ QaTC QaTD QaTE QaTF QaT3 QaT1 QaSm QaTN QaTL QaTK QaTM QaTH QaT4 QaSV QaSp QaSU QaSr QaT2 Qaen QaSt Qaev QaWO QaWN Qbb QXq QXr Q20 Qfu QF1 QnO QaS9 QaS8 QaSF QAg QAz Qan QaZ QfD Qzl QaP Qw0 QT Qak QgQ Qeo Qbc QgZ Qos QaG QaL Qg1 Qad Qaw QN Qa5 Qef QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP QcV Qg2 Qa2 ProtectedGlobal.
Import Qa7a Qa7c Q1S Qa5 QaL Qa7d Qgy Qhi QwB Q4d QfN QVZ QRN Qay QJO Qa7e Q7M QrU QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR QF1 Qa7k Qbb QdS Qmb Qml Qa2t Qa28 Qpm QdI QPU Qa84 Qa89 Qa86 Qa87 Qa88 Q7q Qa8C Qa8B Qa8D Qa8E Qa8F Qa7o Qa8G Qa8H Qa8J Qa8I Qa8K QnN Qn8 Qa8A QpZ Qqc Qa8M Qa8N Qa8O Qp0 Qp1 Qp4 Qa8P Qa8Q Qa8R Qa8S Qa8V Qa8a Qa8Y Qjy Qa8b Qa8d Qa83 Qmx Qpo Qa8L QpO QoC Qa8T QqC Qa9E Qa9H Qa9F Qa9C Qa8v Qa93 Qa9B Qok QaDS QaDV Qa8h Qa8m Qa8n Qa8q QaDW QaDY QaDX Qf4 Qdk Qiy Qik QnL Qp8 Qa8c Qnf QnP Qj9 QbI Qaf QG QN QT QU QbB QJ Qbw QbC QJt QIs QC6 Qad Qa0 Qtl Qbc QiP QQ QKM QEz QKL Qak QLc QGr Qqo Qql Qds Qh1 QLM Qcl QaT QcP QaM QHP Qao QL4 QMd QMc Qan QfH Qw0 QZ QFB QlF QlB QL3 QMb QpC QMx Qlt Qau QfT QaC QaO QLy QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QaG QHW Qfv QNK QNp QNA Qt5 Qt8 Qt9 Qub QaX QzY Qjb QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QO3 QU1 Qoi QjP QaY Qfu QaB QaSl QaDR QaSh QfD Qzl QaP Qpl QaDc QaSU QaDa QeA Qcd Qa8Z Qae QS9.
Import Base.
Import QfD Qzl QaP QpR QcX QaT QaVJ QT QN QU QaSl Qae QaDb QaKz QaSz QaSq QaVK Qaew.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Definition YdR8 {F}(s:state 64 F)live kinds:=forall n,live n ->match kinds n with|hashed_block=>True|extension_block=>theWord(memory s(n+n2w 48)%w)<>n|branch_block=>forall i,i<16 ->Ynn(memory s)n i<>n|leaf_block=>True end.
Definition YdR9 {F}(s:state 64 F)(ws hp:word 64)lo hi live kinds:=Yo s hp/\w2n YG<=lo/\lo<=hi/\hi<=w2n ws/\aligned 3 ws/\w2n ws+40<=w2n hp/\
Yn7 s hp lo hi kinds live/\YNm 0(w2n ws+40)kinds live/\
holds(YceN live)(memory s) /\YdR8 s live kinds.
 
Theorem YdRA {F}(s t:state 64 F)ws hp next lo hi live kinds:YdR9 s ws hp lo hi live kinds ->w2n hp<=w2n next ->Yo t next ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YdR9 t ws next lo hi live kinds.
Proof.
intros(H&L1&L2&L3&Al&Room& (Blocks&Graph&Slices) &Sep&Cache&Edges)Grow Next Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=Ydr(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite Yq by lia;lia. }
assert(G:forall a,YcHy kinds live a ->memory t a=memory s a).
{ intros a(n&In&Edge);pose proof(proj1 Blocks n In);destruct(YcI0(kinds n)n a ltac:(lia)Edge);apply Old;lia. }
split;[exact Next|split;[exact L1|split;[exact L2|split;[exact L3|split;[exact Al|split;[lia|]]]]]].
split;[split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split]|split;[exact Sep|split]].
- exact(holds_local(YlK kinds live) (memory s) (memory t)G Graph).
- apply(holds_local(YLA lo hi kinds live)(memory s)(memory t));[|exact Slices];intros a Cell;destruct(YceU _ _ _ Cell)as(n&off&I& -> &Fit&_);exact(Field n off I Fit).
- apply(holds_local(YceN live)(memory s)(memory t));[|exact Cache];intros a(n&I& ->);apply Field;[assumption|pose proof(YoY(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
+intros i B;unfold Ynn;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
 
 
 
Lemma YdRB {F}(s:state 64 F)hp live kinds node a value:Yo s hp ->Yke(w2n hp)live kinds ->holds(YlK kinds live)(memory s) ->live node ->w2n hp<=w2n Yz ->Yb5 s Yc9 Yc8 YG ->w2n Yz<=w2n a ->Ybhi s node(YiE a value).
Proof.
intros Heap Blocks Graph In Fit(St&Pad&Al&Ap&Rs&Rp)Region.
assert(Above:w2n YG<=w2n a)by(change(2701132496<=w2n a);change(2952790016<=w2n a)in Region;lia).
assert(Away:forall n,live n ->forall off,off<=24 ->a<>(n+n2w off)%w).
{ intros n Member off Small Eq;destruct Blocks as(Bounds&_);specialize(Bounds n Member).
assert(Room:w2n n+32<=w2n hp)by(destruct(kinds n);cbn in Bounds;lia).
subst a;rewrite Yq in Region by(pose proof(w2n_lt hp);lia);lia. }
split;[|split;[intro Eq;apply(Away node In 8 ltac:(lia));symmetry;exact Eq|split;[intro Eq;apply(Away node In 16 ltac:(lia));symmetry;exact Eq|split]]].
- intros b P;unfold Yo in Heap;rewrite Heap in P;injection P as<-;intros x Eq;change(x=a)in Eq;subst x;right;exact Region.
- intros _ st pad S P;rewrite St in S;injection S as<-;rewrite Pad in P;injection P as<-.
split;intros x Eq Over;change(x=a)in Eq;subst x;unfold YnF in Over;lia.
- intros child C(Nz&_);intro Eq;apply(Away child(Yce6 s live kinds node child Graph In Nz C)24 ltac:(lia));symmetry;exact Eq.
Qed.
Theorem YdRC {F}(s t:state 64 F)hp live kinds node q:mapped s ->Ya s(strlit "top")q ->Ya s(strlit "nd")node ->Yo s hp ->Yke(w2n hp)live kinds ->holds(YlK kinds live)(memory s) ->live node ->w2n hp<=w2n Yz ->Yb5 s Yc9 Yc8 YG ->YPH s q node ->evaluate(YEZ,s)=(None,t) ->forall a,w2n Yz<=w2n a ->memory t a=memory s a.
Proof.
intros M Top Nd Heap Blocks Graph InN Fit Scratch Data E a Region.
destruct(YbE _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Top,Nd in A;injection A as<-.
assert(Fn:FLOOKUP Yh(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yi guestFn__node_rlp_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Fr:Ya en(strlit "fr")q)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya en(strlit "node")node)by reflexivity.
assert(P:Ybhi en node(YiE a(memory s a))).
{ exact(YdRB en hp live kinds node a(memory s a)Heap Blocks Graph InN Fit Scratch Region). }
exact(Ybhj en mid node q(YiE a(memory s a))rv M Fr N Data P eq_refl Run).
Qed.
Theorem YdRD {F}(s t:state 64 F)hp next live kinds node q fr:mapped s ->Ya s(strlit "top")q ->Ya s(strlit "nd")node ->Yo s hp ->Yke(w2n hp)live kinds ->holds(YlK kinds live)(memory s) ->live node ->w2n hp<=w2n Yz ->w2n hp<=w2n next ->w2n Yz<=w2n fr ->w2n fr+48<=dimword 64 ->Yb5 s Yc9 Yc8 YG ->YPH s q node ->Ycef s fr hp live kinds ->evaluate(YEZ,s)=(None,t) ->Ycef t fr next live kinds.
Proof.
intros M Top Nd Hp Blocks Graph In Cap Grow Low Room Lay Data Susp Run;pose proof Susp as(Saved&Safe).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(Yceg s t fr hp next live kinds Susp Grow Dom Be).
intros a[Fields|[Pos ->]].
- apply(YdRC s t hp live kinds node q M Top Nd Hp Blocks Graph In Cap Lay Data Run).
destruct Fields as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia.
- destruct(Safe Pos)as(Above&Disj);apply(Ycee s t hp live kinds q node _ M Hp Blocks Graph In Above);try assumption.
destruct Saved as(buf&len&f&Buf&Len&_&_&Size&_).
unfold Ybhs in Pos;unfold Ybhr;rewrite Buf;rewrite Len in Pos;exact(Size Pos).
Qed.
Theorem YdRE {F}(s t:state 64 F)(frames:list word64)hp next live kinds n q:mapped s ->Ya s(strlit "top")q ->Ya s(strlit "nd")n ->Yo s hp ->Yke(w2n hp)live kinds ->holds(YlK kinds live)(memory s) ->live n ->w2n hp<=w2n Yz ->w2n hp<=w2n next ->Yb5 s Yc9 Yc8 YG ->YPH s q n ->evaluate(YEZ,s)=(None,t) ->(forall fr,List.In fr frames ->Ycew s fr hp live kinds) ->forall fr,List.In fr frames ->Ycew t fr next live kinds.
Proof.
intros M Top Nd Hp Blocks Graph In Cap Grow Lay Data Run Old fr Member;specialize(Old fr Member).
pose proof Old as(Low&Room&_);apply(Ycex s t fr hp next live kinds Old).
- intros off O;apply(YdRC s t hp live kinds n q M Top Nd Hp Blocks Graph In Cap Lay Data Run).
rewrite Yq by lia;lia.
- intros Susp;exact(YdRD s t hp next live kinds n q fr M Top Nd Hp Blocks Graph In Cap Grow Low Room Lay Data Susp Run).
Qed.
 
Theorem YdRF {F}(s t:state 64 F)ws hp lo hi sp live kinds fr rest:mapped s ->Ymk s sp(fr::rest) ->YdR9 s ws hp lo hi live kinds ->w2n hp<=w2n Yz ->evaluate(YwH,s)=(None,t) ->Ymk t sp(fr::rest) /\YdR9 t ws hp lo hi live kinds/\forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Cap Run;pose proof Pool as(Hp&_).
pose proof Stack as(Sp&Low&Top&Base&NZ&Parent&Tail).
pose proof(YbFf _ _ _ Tail)as Room.
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(YbGd s t fr _(proj1 M)Top);assumption).
assert(Ht:Yo t hp)by(unfold Yo;rewrite(YbI(strlit "heap_ptr")_(Ybx _ 4)YwH(scan_preserves_pointer(strlit "heap_ptr")ltac:(cbn;auto))s t None(proj1 M)Run);exact Hp).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;rewrite Yq in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
exact(conj(YbI4 s t sp fr rest(proj1 M)Stack Run)(conj(YdRA s t ws hp hp lo hi live kinds Pool(N.le_refl _)Ht Old)W)).
Qed.
Theorem witness_scan_frame {F}(s t:state 64 F)ws hp lo hi sp live kinds fr rest node i:mapped s ->Ymk s sp(fr::rest) ->YdR9 s ws hp lo hi live kinds ->w2n hp<=w2n Yz ->live node ->Ya s(strlit "nd")node ->Ya s(strlit "k")(Yn5(kinds node)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->YPP s fr node hp live kinds ->evaluate(YwH,s)=(None,t) ->YPP t fr node hp live kinds/\(exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\
YdR2 t live(memory t) /\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Cap In Nd Tag Zero Ncell Cur B Saved Run.
pose proof Pool as(Hp&_&_&_&_&_& (Blocks&Graph&_) &_).
destruct(YdR7 s t hp live kinds node fr sp rest i M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run)as(J&Sel).
destruct(YdRF s t ws hp lo hi sp live kinds fr rest M Stack Pool Cap Run)as(_&_&W).
pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbFf _ _ _ Tail)as End.
assert(Room:w2n fr+48<=dimword 64)by(unfold scratchEnd in End;change(w2n fr+48<=18446744073709551616);lia).
assert(Field:forall off,off<=40 ->off<>16 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w).
{ intros off R Ne;apply W;intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
split;[|split;[exact J|split;[exact Sel|rewrite Field by lia;exact Ncell]]].
unfold YPP in*;destruct(kinds node)eqn:K;[contradiction| | |rewrite Field by lia;exact Saved].
- cbn[Yn5]in Tag;change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))YcfG YbGf,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(YbGf,s)=(None,t))in Run.
cbv[YbGf YwH YiB first_loop Yi guestFn__node_rlp_fill body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;exact Saved.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(Yceg s t fr hp hp live kinds Saved(N.le_refl _)Dom Be).
intros a[Fields|[Pos ->]];[destruct Fields as[<-|[<-|[<-|[]]]];apply Field;lia|].
destruct Saved as((buf&len&f&Buf&Len&_&_&Size&_) &_).
unfold Ybhr;unfold Ybhs in Pos;rewrite Buf;rewrite Len in Pos;specialize(Size Pos).
apply W;intro E;apply(f_equal w2n)in E;rewrite Yq in E by lia;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;cbn[theWord]in E,Size;lia.
Qed.
 
 
 
End Qaex.
Module Qaey.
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
Import Qpk ProtectedGlobal Qmx Qfz Qa2.
Import Qp8 Qpo Qjy QoC.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QaSN Qyk Qo2 Qxw Qds QaB Qfu QnL Qv9 QaS QQ Qaa QaSO Qau QH2 QG Qpl Qrp QaSf QaSx QaSt Qae Qzl Qan.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ QaS9 QaS8 QaSF QAg QAz QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO QaSg QaSm QaSn QaSk QPG Qae Qcd Qau Qmx Qa8d QoC Qpl QJ Qbf QQw QCh Qa8Z QaSf Qan.
Import Parameters.
Import QaSy QaT5 QaSt Qzl Qcl QaT Qo2 QoC QaSx QaSo QaSN QnL QaTR QaSn QaSm QaSk QjC QJ QG Qao Qeq QaTT QaSw Qbf Qaei Qa83 QaeZ Qaej Qaek Qael.
Local Example first_checks:YCE gLT gTop/\YCE gTop gR3/\YCE gR3 gR2/\YCE gR2 gR1/\YCE gR1 gR0/\
YCE gR0 gFr/\YCE gFr gMk/\forallb(YqQ mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:YeY gLT QG.entry_call=[YGg] /\YeY gTop QG.entry_call=[YdLY] /\
YeY gR3 QG.entry_call=[rb3] /\YeY gR2 QG.entry_call=[rb2] /\YeY gR1 QG.entry_call=[rb1] /\
YeY gR0 QG.entry_call=[YbGp] /\YeY gFr QG.entry_call=[fr_dec] /\YeY gMk QG.entry_call=[FB] /\
YeY sBad QG.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:YCE mW mS/\YCE mS mF/\YCE mF mCh/\YCE mCh mK/\YCE mK mR/\YCE mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:YeY mS QG.entry_call=[YdPf] /\YeY mF QG.entry_call=[YdPe] /\
YeY mCh QG.entry_call=[YdPd] /\YeY mK QG.entry_call=[k_dec] /\
YeY mR QG.entry_call=[YiB] /\YeY mL QG.entry_call=[Y83].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F)vnd vk:=set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO QaTP QaT5 QaSt QaT4 QaSk QaTN Qj9 Qmx QPG Qzl Qcd Qau Qae QaSQ Qpl QaC Qpo Qa8Y Qfz QfT Qa8d Qa8c.
Import Parameters.
Import QaT8 QaTD QaTF QaTI QaT5 QaTO QaTJ QaTN QaT4 QaSt QPG QaSk Qmx Qfz Qau Qnf Qa83 Qzl Qcd QaSQ QaTL Qqr Qpo QaN QfT.
Import alignment.
Import QaTJ QaTN QaDY QaDX Qa8c QaSm Qp8 QaTB QaTC QaT7 QaT5 Qau QaTA Qiy QaSV QaSR QaS Qi3 QaTE QaT4 QaSQ QfT.
Import QaT0 QaT1 QaT2 QaSq QCh QaDb QnL Qa2 ProtectedGlobal.
Import QaSz QaDR QaSl QfD QaSh QaKz QC6 Q3M Q1H QS9 QRR QzY QWH QjY Qec Qnf QaTM QaTH Qpo Qmx Qfz QaTK Qdf Qir Qbm QaTL QaC QTA QaTG Qj9 Qa83 QaN Qoi Qw0 QpC QaP Qa8Y QjP QaSr QaSt QaSp QaT3 QaSk Qpl QPG Qzl Qae Qcd Qa8Z Qch.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbw QbC QJt QIs QC6 Qad Qa0 Qtl Qbc QiP QKM QEz QKL QLc QGr Qqo Qql Qds Qh1 QLM QaM Qao QHP Qri QGO Qjy QL4 QMd QMc Qcd QaP QfH QeA Qw0 QZ QFB QlF QlB QL3 QMb QpC QMx Qlt Qau QfT QaC QaO QLy QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Import Qa8q Qa8m Qoi QaSQ QlM Qmx Qa8d QaSV QaSU QaDW Qay QaSp QaSq QaDY QaDX QPG QS9 QaSz QaSh QfD QaSl Qzl QaP Qpl QaDR Qcd Qa8Z Qae.
Import panSem.
Import asm.
Import QaVz QaTG QpR Qbm QbI QaSk Qpl QaDX Qa8a QPG Qae Qau Qcd Qoi QqC Qa9E QCh QaTQ QaTP QaTO QaTJ QaTC QaTD QaTE QaTF QaT3 QaT1 QaSm QaTN QaTL QaTK QaTM QaTH QaT4 QaSV QaSp QaSU QaSr QaT2 Qaen QaSt Qaev QaWO QaWN QfD Qzl QaP Qw0 QT Qak QgQ Qeo Qbc QgZ Qos QaG QaL Qg1 Qad Qaw QN Qa5 Qef QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP Qad Qaw QcV Qg2 Qa2 ProtectedGlobal QbH.
Import Qa7a Qa7c Q1S Qa5 QaL QaG Qa7d Qgy Qhi QwB Q4d QfN Qau QVZ QRN Qay QJO Qa7e Q7M QrU QbB QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR QF1 Qa7k Qbb QdS Qmb Qml Qa2t Qa28 Qpm QdI QPU Qa84 QaO Qa89 Qa86 Qa87 Qa88 Q7q Qa8C Qa8B Qa8D Qa8E Qa8F Qa7o Qa8G Qa8H Qa8J Qa8I Qa8K QnN Qn8 Qa8A QpZ Qqc Qa8M Qa8N Qa8O Qp0 Qp1 Qp4 Qa8P Qa8Q Qa8R Qa8S Qa8V Qa8a QfT Qa8Y Qjy Qa8b Qa8d Qa83 Qmx Qh1 Qfz Qpo Qa8L QpO QoC Qa8T QqC Qa9E Qa9H Qa9F Qa9C Qa8v Qa93 Qa9B Qok Qw0 QaDS QaDV Qa8h Qa8m Qa8n Qa8q QaDW QaDY QaDX QaS Qf4 Qdk Qiy Qik QnL Qp8 Qa8c Qnf QnP Qj9 QbI QO3 QU1 Qoi QjP QaY Qfu QaB QaSl QaDR QaSh QfD Qzl QaP Qpl QaDc QaSU QaDa QeA Qcd Qa8Z Qae QS9.
Import Base.
Import QfD Qzl QaP QpR QcX QaT QaVJ QaSl Qae QaDb QaKz QaSz QaSq QaVK Qaew Qad Qaw QN QU QeM QnP QaY Qiy QbI Qdk QbH QQ QT Qf4 QaC QlR QhW Qj9 Qnf QiP QJ Qnw Qh1 QnI QlV Qlb Qlf Qd1 Qat QbR Qir Qay QeD QdU Qhm Qm7 QaO.
Import panProps.
Import QbJ Qk8 QoE Qng QaL Qdf.
Import Qa7o Qa82 Qa7y Qaf QaJx QaJw Qa81 QaN QaJy.
Import Qcf Qbp Qzp Qab Qa7z.
Import Qcs QaTQ QaTP QaT4 QaTO QaTJ QaT8 Qh1 QfT Qa8Y QcA QcL Qaed QlV Qax QnN Qak QaG Qap Qbb QpO Qqg QfI Qa0 QaZ Qj9 QdP QcX Qmb Qah Qji Qa5 QZ Qfv Qpd Qo7 Qn8 Qok Qp0 QpZ QqH Qp1 Qqc Qpx Qp4 QjP Qqr.
Import Qpk ProtectedGlobal Qfz Qa2.
Import Qp8 Qpo Qjy.
Import Qyk Qxw Qds QaB Qfu Qv9 QaS QQ QaSO QH2 Qrp.
Import QaSg QPG Qae Qcd Qau Qmx Qa8d Qpl QQw QCh Qa8Z QaSf Qan QaSy QaT5 QaSt Qzl Qcl QaT Qo2 QoC QaSx QaSo QaSN QnL QaTR QaSn QaSm QaSk QjC QG Qao Qeq QaTT QaSw Qbf Qaei Qa83 QaeZ QJ Qaa Qaej Qaek Qael Qaew Qaex.
Local Opaque evaluate Yh.
Import Qac.
 
 
 
 
 
End Qaey.
Module QBS.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO QaTP QaT5 QaSt QaT4 QaSk QaTN Qj9 Qmx QPG Qzl Qcd Qau Qae QaSQ Qpl QaC Qpo Qa8Y Qfz QfT Qa8d Qa8c.
Import Parameters.
Import QaT8 QaTD QaTF QaTI QaT5 QaTO QaTJ QaTN QaT4 QaSt QPG QaSk Qmx Qfz Qau Qnf Qa83 Qzl Qcd QaSQ QaTL Qqr Qpo QaN QfT.
Import alignment.
Import QaTJ QaTN QaDY QaDX Qa8c QaSm Qp8 QaTB QaTC QaT7 QaT5 Qau QaTA Qiy QaSV QaSR QaS Qi3 QaTE QaT4 QaSQ QfT.
Import QaT0 QaT1 QaT2 QaSq QCh QaDb QnL Qa2 ProtectedGlobal.
Import QaSz QaDR QaSl QfD QaSh QaKz QC6 Q3M Q1H QS9 QRR QzY QWH QjY Qec Qnf QaTM QaTH Qpo Qmx Qfz QaTK Qdf Qir Qbm QaTL QaC QTA QaTG Qj9 Qa83 QaN Qoi Qw0 QpC QaP Qa8Y QjP QaSr QaSt QaSp QaT3 QaSk Qpl QPG Qzl Qae Qcd Qa8Z Qch.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbw QbC QJt QIs QC6 Qad Qa0 Qtl Qbc QiP QKM QEz QKL QLc QGr Qqo Qql Qds Qh1 QLM QaM Qao QHP Qri QGO Qjy QL4 QMd QMc Qcd QaP QfH QeA Qw0 QZ QFB QlF QlB QL3 QMb QpC QMx Qlt Qau QfT QaC QaO QLy QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Import Qa8q Qa8m Qoi QaSQ QlM Qmx Qa8d QaSV QaSU QaDW Qay QaSp QaSq QaDY QaDX QPG QS9 QaSz QaSh QfD QaSl Qzl QaP Qpl QaDR Qcd Qa8Z Qae.
Import panSem.
Import asm.
Import QaVz QaTG QpR Qbm QbI QaSk Qpl QaDX Qa8a QPG Qae Qau Qcd Qoi QqC Qa9E QCh QaTQ QaTP QaTO QaTJ QaTC QaTD QaTE QaTF QaT3 QaT1 QaSm QaTN QaTL QaTK QaTM QaTH QaT4 QaSV QaSp QaSU QaSr QaT2 Qaen QaSt Qaev QaWO QaWN Qbb QXq QXr Q20 Qfu QF1 QnO QaS9 QaS8 QaSF QAg QAz Qan QaZ QfD Qzl QaP Qw0 QT Qak QgQ Qeo Qbc QgZ Qos QaG QaL Qg1 Qad Qaw QN Qa5 Qef QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP QcV Qg2 Qa2 ProtectedGlobal.
Import Qa7a Qa7c Q1S Qa5 QaL Qa7d Qgy Qhi QwB Q4d QfN QVZ QRN Qay QJO Qa7e Q7M QrU QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR QF1 Qa7k Qbb QdS Qmb Qml Qa2t Qa28 Qpm QdI QPU Qa84 Qa89 Qa86 Qa87 Qa88 Q7q Qa8C Qa8B Qa8D Qa8E Qa8F Qa7o Qa8G Qa8H Qa8J Qa8I Qa8K QnN Qn8 Qa8A QpZ Qqc Qa8M Qa8N Qa8O Qp0 Qp1 Qp4 Qa8P Qa8Q Qa8R Qa8S Qa8V Qa8a Qa8Y Qjy Qa8b Qa8d Qa83 Qmx Qpo Qa8L QpO QoC Qa8T QqC Qa9E Qa9H Qa9F Qa9C Qa8v Qa93 Qa9B Qok QaDS QaDV Qa8h Qa8m Qa8n Qa8q QaDW QaDY QaDX Qf4 Qdk Qiy Qik QnL Qp8 Qa8c Qnf QnP Qj9 QbI Qaf QG QN QT QU QbB QJ Qbw QbC QJt QIs QC6 Qad Qa0 Qtl Qbc QiP QQ QKM QEz QKL Qak QLc QGr Qqo Qql Qds Qh1 QLM Qcl QaT QcP QaM QHP Qao QL4 QMd QMc Qan QfH Qw0 QZ QFB QlF QlB QL3 QMb QpC QMx Qlt Qau QfT QaC QaO QLy QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QaG QHW Qfv QNK QNp QNA Qt5 Qt8 Qt9 Qub QaX QzY Qjb QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QO3 QU1 Qoi QjP QaY Qfu QaB QaSl QaDR QaSh QfD Qzl QaP Qpl QaDc QaSU QaDa QeA Qcd Qa8Z Qae QS9.
Import Base.
Import QfD Qzl QaP QpR QcX QaT QaVJ QT QN QU QaSl Qae QaDb QaKz QaSz QaSq QaVK Qaew.
Import alignment.
Import Parameters SourceSemantics.
Import Qaew Qaex QaKH QaCu QaSh QaSi QaSj QfD Qa8E QCG Qoi QaVK.
Open Scope N_scope.
Local Opaque evaluate Yh.
 
Definition YdRG(ptr len:word64):N:=(w2n ptr+w2n len+7)/8*8.
Definition YdRH(hp:word64)kinds(live:word64->Prop)(ptr len:word64):Prop:=w2n len<=heapEnd/\
((n2w 0<+len)%w=true ->ordinaryDomain(byte_align ptr) /\w2n YG<=w2n(byte_align ptr) /\YdRG ptr len<=w2n hp/\
forall n,live n ->YdRG ptr len<=w2n n \/w2n n+Ydr(kinds n)<=w2n(byte_align ptr)).
Definition YdRI(hp:word64)(kinds:word64->trie_block_kind)(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=YcdV kinds live;holds:=fun m=>forall n off,live n ->YS6(kinds n)=Some off ->ordinaryDomain(n+n2w off)%w/\ordinaryDomain(n+n2w(off+8))%w/\YdRH hp kinds live(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' W H n off In Eq;destruct(H n off In Eq)as(A&B&V);split;[exact A|split;[exact B|]].
rewrite(W(n+n2w off)%w),(W(n+n2w(off+8))%w);[exact V|exists n,off;auto|exists n,off;auto].
Defined.
Lemma YdRJ(p:word64):w2n(byte_align p)=w2n p/8*8.
Proof. unfold byte_align;rewrite w2n_align;reflexivity. Qed.
Lemma YdRK(len:word64):(n2w 0<+len)%w=true ->1<=w2n len.
Proof.
intros Pos;destruct(N.eq_dec(w2n len)0)as[Z|NZ];[|lia].
assert(E:len=n2w 0)by(rewrite<-(n2w_w2n len)at 1;now rewrite Z);subst len;discriminate Pos.
Qed.
 
Lemma YdRL(ptr len:word64):(n2w 0<+len)%w=true ->w2n(byte_align ptr)+8<=YdRG ptr len.
Proof.
intros Pos;pose proof(YdRK len Pos)as L;rewrite YdRJ;unfold YdRG.
assert(D:(w2n ptr+8)/8=w2n ptr/8+1)by(rewrite<-(N.div_add(w2n ptr)1 8)by discriminate;reflexivity).
assert(M:(w2n ptr+8)/8<=(w2n ptr+w2n len+7)/8)by(apply N.div_le_mono;[discriminate|lia]).
nia.
Qed.
Lemma YdRM(ptr len:word64)(w:N):w2n ptr+w2n len<=w ->w mod 8=0 ->YdRG ptr len<=w.
Proof.
intros B Al;unfold YdRG.
assert(K:w=w/8*8)by(pose proof(N.div_mod w 8 ltac:(discriminate));lia).
assert(Le:(w2n ptr+w2n len+7)/8<=(w+7)/8)by(apply N.div_le_mono;[discriminate|lia]).
assert(E:(w+7)/8=w/8)by(rewrite K at 1;rewrite(N.div_add_l(w/8)8 7)by discriminate;change(7/8)with 0;lia).
lia.
Qed.
Lemma YdRN hp hp' kinds live m:w2n hp<=w2n hp' ->holds(YdRI hp kinds live)m ->holds(YdRI hp' kinds live)m.
Proof.
intros G H n off In Eq;destruct(H n off In Eq)as(A&B&L&V);split;[exact A|split;[exact B|split;[exact L|]]].
intros Pos;destruct(V Pos)as(D&Sp&E&Dj);split;[exact D|split;[exact Sp|split;[lia|exact Dj]]].
Qed.
 
Lemma YdRO {F}(s:state 64 F)hp live kinds n:mapped s ->Yke(w2n hp)live kinds ->holds(YlK kinds live)(memory s) ->holds(YdRI hp kinds live)(memory s) ->live n ->kinds n=leaf_block ->YbI9 s hp n.
Proof.
intros M(Room&_)Graph Values In K;specialize(Room n In);rewrite K in Room;cbn[Ydr]in Room.
destruct(Graph n In)as(Tag&_);rewrite K in Tag;specialize(Values n 48 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(n+n2w 48)%w/\ordinaryDomain(n+n2w 56)%w/\YdRH hp kinds live(theWord(memory s(n+n2w 48)%w))(theWord(memory s(n+n2w 56)%w)))in Values.
destruct(memory s(n+n2w 48)%w)as[ptr]eqn:P;destruct(memory s(n+n2w 56)%w)as[len]eqn:L.
destruct Values as(Pd&Ld&Bound&First);change(w2n len<=heapEnd)in Bound.
destruct(YbKC s ptr len)as(f&Byte);[intro Pos;rewrite(proj2 M);exact(proj1(First Pos))|].
exists ptr,len,f;split;[destruct(memory s n);change(theWord(Word w)=n2w 1)in Tag;cbn[theWord]in Tag;congruence|].
split;[exact Room|split;[exact P|split;[exact L|split;[rewrite(proj2 M);exact Pd|split;[rewrite(proj2 M);exact Ld|split;[exact Byte|split;[|exact Bound]]]]]]].
intro Pos;cbn[theWord]in First;destruct(First Pos)as(_&_&E&_);pose proof(YdRL ptr len Pos);lia.
Qed.
Theorem YdRP {F}(s:state 64 F)hp kinds live node:mapped s ->w2n hp<=w2n Yz ->(forall n,live n ->w2n YG+16<=w2n n) ->Yke(w2n hp)live kinds ->holds(YlK kinds live)(memory s) ->holds(YdRI hp kinds live)(memory s) ->holds(YceN live)(memory s) ->live node ->kinds node=branch_block ->(forall i,i<16 ->Ynn(memory s)node i<>node) ->Yb5 s Yc9 Yc8 YG ->YbKD s node hp Yc9 Yc8.
Proof.
intros M Cap High(Fit&Apart)Graph Values Cache In K NotSelf(_&_&As&Ap&S&P).
destruct(Graph node In)as(Tag&Edges);rewrite K in Tag,Edges;cbn[YHS]in Edges.
assert(TagW:memory s node=Word(n2w 3))by(destruct(memory s node)as[w];change(w=n2w 3)in Tag;rewrite Tag;reflexivity).
specialize(Values node 160 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(node+n2w 160)%w/\ordinaryDomain(node+n2w 168)%w/\YdRH hp kinds live(theWord(memory s(node+n2w 160)%w))(theWord(memory s(node+n2w 168)%w)))in Values.
destruct Values as(_&_&Length&Value).
assert(Geo:forall c,live c ->32<=Ydr(kinds c) /\w2n c+Ydr(kinds c)<=w2n hp/\w2n YG+16<=w2n c)by(intros c H;auto using YoY).
destruct(Geo node In)as(_&Size&Above);rewrite K in Size;cbn[Ydr]in Size.
pose proof(Cache node In)as(Al&_).
apply(YcDJ s(fun c=>live c/\c<>node)node hp _ _ M).
split;[change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Above;lia|split;[exact Al|split;[exact Size|split;[exact Cap|split;[exact As|split;[exact Ap|split;[unfold after_workspace;lia|split;[exact TagW|split;[exact Length|]]]]]]]]].
split.
- intros Pos;destruct(Value Pos)as(Dom&Spg&End&Disj);pose proof(YdRL(theWord(memory s(node+n2w 160)%w))_ Pos)as First.
split;[rewrite(proj2 M);exact Dom|split;[lia|split;[unfold after_workspace;lia|]]].
destruct(Disj node In)as[E|E];[left;lia|right;rewrite K in E;cbn[Ydr]in E;exact E].
- split;[intros i I Non;destruct(Edges i I)as[Zero|Member];[contradiction|split;[exact Member|apply NotSelf;exact I]]|].
split.
+intros c(Ic&Ne);destruct(Geo c Ic)as(Min&FitC&Hi);destruct(Cache c Ic)as(_&Dom&Len).
split;[lia|split;[unfold after_workspace;lia|split;[destruct(Apart c node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X]|split;[exact Dom|split;[exact Len|]]]]].
intros Pos;destruct(Value Pos)as(_&_&_&Disj);pose proof(YdRL(theWord(memory s(node+n2w 160)%w))_ Pos)as First.
destruct(Disj c Ic)as[E|E];[left;lia|right;lia].
+intros c d(Ic&_) (Id&_);destruct(decide(c=d))as[Eq|Ne];[left;exact Eq|right;destruct(Geo c Ic), (Geo d Id);destruct(Apart c d Ic Id Ne);unfold Ybe8;lia].
Qed.
 
Definition YKe {F}(s:state 64 F)(hp:word64)live kinds:=Yo s hp/\Yke(w2n hp)live kinds/\holds(YlK kinds live)(memory s) /\
(forall n,live n ->w2n YG+16<=w2n n) /\holds(YdRI hp kinds live)(memory s) /\
holds(YceN live)(memory s) /\YdR8 s live kinds.
Theorem YdRQ {F}(s:state 64 F)hp live kinds node:mapped s ->YKe s hp live kinds ->w2n hp<=w2n Yz ->live node ->memory s node<>panSem.Word(n2w 0) ->Yb5 s Yc9 Yc8 YG ->Y60 s node hp.
Proof.
intros M(H&Blocks&Graph&High&V&Cache&Edges)Cap In NonHash Layout.
pose proof(Edges node In)as Ed;destruct(kinds node)eqn:K.
- exfalso;apply NonHash;pose proof(proj1(Graph node In))as Tag;rewrite K in Tag.
destruct(memory s node)as[w];change(w=n2w 0)in Tag;now subst.
- left;exact(YdRO s hp live kinds node M Blocks Graph V In K).
- right;exists Yc9,Yc8;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|left]].
rename Ed into E;destruct(memory s(node+n2w 48)%w)as[c]eqn:Child;change(c<>node)in E.
destruct(decide(c=n2w 0))as[->|Non].
+pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[Ydr]in Size.
pose proof(High node In);pose proof(proj1(Cache node In))as Al;pose proof(proj1(Graph node In))as T;rewrite K in T.
apply(YceQ s node hp M ltac:(lia)Al Size Cap);[destruct(memory s node)as[w];change(w=n2w 2)in T;rewrite T;reflexivity|exact Child].
+exact(YceP s YG hp kinds live node c M(N.le_refl _)Cap High Blocks Graph Cache In K Child Non E Layout).
- right;exists Yc9,Yc8;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|right;split]].
+pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[Ydr]in Size;lia.
+exact(YdRP s hp kinds live node M Cap High Blocks Graph V Cache In K Ed Layout).
Qed.
Theorem YdRR {F}(s t:state 64 F)hp next live kinds:YKe s hp live kinds ->w2n hp<=w2n next ->Yo t next ->
(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YKe t next live kinds.
Proof.
intros(H&Blocks&Graph&High&Values&Cache&Edges)Grow Next Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=Ydr(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite Yq by lia;lia. }
assert(G:forall a,YcHy kinds live a ->memory t a=memory s a).
{ intros a(n&In&Edge);pose proof(proj1 Blocks n In);destruct(YcI0(kinds n)n a ltac:(lia)Edge);apply Old;lia. }
split;[exact Next|split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split;[|split;[exact High|split;[|split]]]]].
- exact(holds_local(YlK kinds live) (memory s) (memory t)G Graph).
- apply(YdRN hp next kinds live _ Grow);apply(holds_local(YdRI hp kinds live)(memory s)(memory t));[|exact Values].
intros a Cell;destruct(YceU _ _ _ Cell)as(n&off&I& -> &Fit&_);exact(Field n off I Fit).
- apply(holds_local(YceN live)(memory s)(memory t));[|exact Cache];intros a(n&I& ->);apply Field;[assumption|pose proof(YoY(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
+intros i B;unfold Ynn;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
 
Theorem YdRS {F}(s t:state 64 F)hp live kinds fr node:mapped s ->YKe s hp live kinds ->w2n hp<=w2n Yz ->live node ->Yb5 s Yc9 Yc8 YG ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YPH s fr node ->evaluate(YEZ,s)=(None,t) ->exists next,w2n hp<=w2n next<=w2n Yz/\YKe t next live kinds.
Proof.
intros M(H&Blocks&Graph&High&Values&Cache&Edges)Cap In Layout Top Nd Data Run.
assert(Nodes:forall n,live n ->w2n YG<=w2n n)by(intros n I;pose proof(High n I);lia).
destruct(Ybi0 YEZ s t hp None ltac:(vm_compute;reflexivity)M H Cap Run Logic.I)as(next&Next&Growth).
assert(Field:forall n off,live n ->off+8<=Ydr(kinds n) ->(node<>n \/(off<>8/\off<>16)) ->off<>24 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off Nn Fit O O24;exact(Ycer s t hp live kinds fr node n off M H Blocks Graph Nodes In Nn Fit O O24 Layout Top Nd Data Run). }
assert(Frame:forall a,YcHy kinds live a ->memory t a=memory s a).
{ intros a(n&Nn& [->|E]).
- pose proof(Field n 0 Nn ltac:(pose proof(YoY(kinds n));lia)ltac:(right;lia)ltac:(lia))as W;rewrite(proj1 WORD_ADD_0)in W;exact W.
- destruct(kinds n)eqn:K in E;try contradiction.
+subst a;exact(Field n 48 Nn ltac:(rewrite K;cbn[Ydr];lia)ltac:(right;lia)ltac:(lia)).
+destruct E as(i&I& ->);exact(Field n(32+i*8)Nn ltac:(rewrite K;cbn[Ydr];lia)ltac:(right;lia)ltac:(lia)). }
exists next;split;[exact Growth|].
split;[exact Next|split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split;[|split;[exact High|split;[|split]]]]].
- exact(holds_local(YlK kinds live) (memory s) (memory t)Frame Graph).
- apply(YdRN hp next kinds live _(proj1 Growth));apply(holds_local(YdRI hp kinds live)(memory s)(memory t));[|exact Values].
intros a Cell;destruct(YceU _ _ _ Cell)as(n&off&Nn& -> &Fit&K).
apply Field;[exact Nn|exact Fit| |];destruct K as[[_ L]|[_ L]];intuition lia.
- intros n Nn;destruct(Cache n Nn)as(Al&Dom&Old);split;[exact Al|split;[exact Dom|]].
destruct(decide(n=node))as[->|Ne].
+destruct(YbhZ s t fr node M Top Nd Data Run)as(buf&bytes&_&Room&_&Len&_).
rewrite Len;change(w2n(n2w bytes:word64)<=heapEnd);change(w2n Yz)with 2952790016 in Room;rewrite w2n_n2w,N.mod_small;[change heapEnd with 33806089704;lia|change(dimword 64)with 18446744073709551616;lia].
+pose proof(YoY(kinds n))as Size.
rewrite(Field n 16 Nn ltac:(lia) (or_introl(not_eq_sym Ne))ltac:(lia));exact Old.
- intros n Nn;pose proof(Edges n Nn)as E;destruct(kinds n)eqn:K;try exact E.
+rewrite Frame;[exact E|exists n;split;[exact Nn|right;rewrite K;reflexivity]].
+intros i I;unfold Ynn;rewrite Frame;[exact(E i I)|exists n;split;[exact Nn|right;rewrite K;exists i;auto]].
Qed.
 
Theorem YdRT {F}(s:state 64 F)(hp fp sp:word 64)fr node live kinds:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->YKe s hp live kinds ->live node ->Yb5 s Yc9 Yc8 YG ->YPP s fr node hp live kinds ->YPH s fr node.
Proof.
intros M Ap Ord Pool In Layout Saved.
pose proof Pool as(_&_&Graph&_).
pose proof(YdR1 s fr node hp live kinds Graph In Saved)as NonHash.
pose proof(YdRQ s hp live kinds node M Pool(proj1(proj2 Ord))In NonHash Layout)as Input.
pose proof(proj1(Graph node In))as Tag;unfold YPP in Saved.
destruct(kinds node)eqn:K;[contradiction|left;exact Saved| |].
all:apply Ybho;exists hp,fp,sp;split;[exact Ap|split;[exact Ord|right]];destruct Input as[(v&len&f&TL&_)|(st&pad&St&Pad& [Ext|(_&Br)])].
all:try solve[rewrite TL in Tag;discriminate].
all:exists st,pad;split;[exact St|split;[exact Pad|]].
- left;exact(conj Ext(proj1 Saved)).
- pose proof(proj1 Br)as TB;rewrite TB in Tag;discriminate.
- destruct Ext as(c&tag&len&TE&_);rewrite TE in Tag;discriminate.
- right;exact(conj Br Saved).
Qed.
End QBS.
Module Qaez.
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
Import Qak Qaa QN QT QU QaB QQ Qbb QXq QXr Q20 Qfu QF1 Qaw QnO QZ Qc5 QbJ QaS9 QaS8 QaSF QAg QAz Qan QY QcX Qg5 QaZ Qa0 Qad QaSG QaIm Qds QaO QaTP QaT5 QaSt QaT4 QaSk QaTN Qj9 Qmx QPG Qzl Qcd Qau Qae QaSQ Qpl QaC Qpo Qa8Y Qfz QfT Qa8d Qa8c.
Import Parameters.
Import QaT8 QaTD QaTF QaTI QaT5 QaTO QaTJ QaTN QaT4 QaSt QPG QaSk Qmx Qfz Qau Qnf Qa83 Qzl Qcd QaSQ QaTL Qqr Qpo QaN QfT.
Import alignment.
Import QaTJ QaTN QaDY QaDX Qa8c QaSm Qp8 QaTB QaTC QaT7 QaT5 Qau QaTA Qiy QaSV QaSR QaS Qi3 QaTE QaT4 QaSQ QfT.
Import QaT0 QaT1 QaT2 QaSq QCh QaDb QnL Qa2 ProtectedGlobal.
Import QaSz QaDR QaSl QfD QaSh QaKz QC6 Q3M Q1H QS9 QRR QzY QWH QjY Qec Qnf QaTM QaTH Qpo Qmx Qfz QaTK Qdf Qir Qbm QaTL QaC QTA QaTG Qj9 Qa83 QaN Qoi Qw0 QpC QaP Qa8Y QjP QaSr QaSt QaSp QaT3 QaSk Qpl QPG Qzl Qae Qcd Qa8Z Qch.
Import finite_map alist.
Import Qaf QG QN QT QU QJ Qbw QbC QJt QIs QC6 Qad Qa0 Qtl Qbc QiP QKM QEz QKL QLc QGr Qqo Qql Qds Qh1 QLM QaM Qao QHP Qri QGO Qjy QL4 QMd QMc Qcd QaP QfH QeA Qw0 QZ QFB QlF QlB QL3 QMb QpC QMx Qlt Qau QfT QaC QaO QLy QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QjP QaG QHW Qfv QNK QNp QNA Qt5 Qt8 Qub QaX QzY Qjb QNM QaL Qcl Qax QaT Qat QcP Qt9 QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QM0 QaKr QaKq QBz QF1 QaKt QO3 QaKp QaKs QaKk QcE QaO6 QFi Qan QcC QaH Qak QQ QbB QaZ Qav Qfu QY QaQ Qaj Qab QbQ.
Import SourceSemantics.
Import QeA QaNq QFB QaNy QdI Qfu QaNw QRm Qdk QbH QaB QaY Qi6.
Import Qa8q Qa8m Qoi QaSQ QlM Qmx Qa8d QaSV QaSU QaDW Qay QaSp QaSq QaDY QaDX QPG QS9 QaSz QaSh QfD QaSl Qzl QaP Qpl QaDR Qcd Qa8Z Qae.
Import panSem.
Import asm.
Import QaVz QaTG QpR Qbm QbI QaSk Qpl QaDX Qa8a QPG Qae Qau Qcd Qoi QqC Qa9E QCh QaTQ QaTP QaTO QaTJ QaTC QaTD QaTE QaTF QaT3 QaT1 QaSm QaTN QaTL QaTK QaTM QaTH QaT4 QaSV QaSp QaSU QaSr QaT2 Qaen QaSt Qaev QaWO QaWN Qbb QXq QXr Q20 Qfu QF1 QnO QaS9 QaS8 QaSF QAg QAz Qan QaZ QfD Qzl QaP Qw0 QT Qak QgQ Qeo Qbc QgZ Qos QaG QaL Qg1 Qad Qaw QN Qa5 Qef QdU QKE Qhm QaY QU QaN Qam Qa4 Qc5 QJ Qzy QaC QbJ Qa0 QaB Qa7X Qa7Y Qh0 Q9q QZ QQ Qe8 Qah QcD QeY Qql QbH Qbf QcX Qg5 QY QcJ.
Import Parameters SourceSemantics.
Import Qir Q5N QV0 QdP QcV Qg2 Qa2 ProtectedGlobal.
Import Qa7a Qa7c Q1S Qa5 QaL Qa7d Qgy Qhi QwB Q4d QfN QVZ QRN Qay QJO Qa7e Q7M QrU QmS Qa7f Qa7g Qa7i Q7X Qa7j Q6m Qa3K Qzp Qbp Qbr Qmw QbW QkR QF1 Qa7k Qbb QdS Qmb Qml Qa2t Qa28 Qpm QdI QPU Qa84 Qa89 Qa86 Qa87 Qa88 Q7q Qa8C Qa8B Qa8D Qa8E Qa8F Qa7o Qa8G Qa8H Qa8J Qa8I Qa8K QnN Qn8 Qa8A QpZ Qqc Qa8M Qa8N Qa8O Qp0 Qp1 Qp4 Qa8P Qa8Q Qa8R Qa8S Qa8V Qa8a Qa8Y Qjy Qa8b Qa8d Qa83 Qmx Qpo Qa8L QpO QoC Qa8T QqC Qa9E Qa9H Qa9F Qa9C Qa8v Qa93 Qa9B Qok QaDS QaDV Qa8h Qa8m Qa8n Qa8q QaDW QaDY QaDX Qf4 Qdk Qiy Qik QnL Qp8 Qa8c Qnf QnP Qj9 QbI Qaf QG QN QT QU QbB QJ Qbw QbC QJt QIs QC6 Qad Qa0 Qtl Qbc QiP QQ QKM QEz QKL Qak QLc QGr Qqo Qql Qds Qh1 QLM Qcl QaT QcP QaM QHP Qao QL4 QMd QMc Qan QfH Qw0 QZ QFB QlF QlB QL3 QMb QpC QMx Qlt Qau QfT QaC QaO QLy QbH QvU QMz QII Qfz QMw QMq QGN QDV QIr QaG QHW Qfv QNK QNp QNA Qt5 Qt8 Qt9 Qub QaX QzY Qjb QN0 QNQ QN1 QMW QGt QM9 QF2 QN2 Qaa QrF QqT QOC Quy Qaw Qrr QCh QeM QaS QdD QO3 QU1 Qoi QjP QaY Qfu QaB QaSl QaDR QaSh QfD Qzl QaP Qpl QaDc QaSU QaDa QeA Qcd Qa8Z Qae QS9.
Import Base.
Import QfD Qzl QaP QpR QcX QaT QaVJ QT QN QU QaSl Qae QaDb QaKz QaSz QaSq QaVK Qaew.
Import alignment.
Import Parameters SourceSemantics.
Import Qaew Qaex QaKH QaCu QaSh QaSi QaSj QfD Qa8E QCG Qoi QaVK.
Open Scope N_scope.
Import QBS.
Local Opaque evaluate Yh.
 
Theorem YdRU {F}(s t:state 64 F)hp sp live kinds fr rest:mapped s ->Ymk s sp(fr::rest) ->YKe s hp live kinds ->w2n hp<=w2n Yz ->evaluate(YwH,s)=(None,t) ->Ymk t sp(fr::rest) /\YKe t hp live kinds/\forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Cap Run;pose proof Pool as(Hp&_).
pose proof Stack as(Sp&Low&Top&Base&NZ&Parent&Tail).
pose proof(YbFf _ _ _ Tail)as Room.
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(YbGd s t fr _(proj1 M)Top);assumption).
assert(Ht:Yo t hp)by(unfold Yo;rewrite(YbI(strlit "heap_ptr")_(Ybx _ 4)YwH(scan_preserves_pointer(strlit "heap_ptr")ltac:(cbn;auto))s t None(proj1 M)Run);exact Hp).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;rewrite Yq in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
exact(conj(YbI4 s t sp fr rest(proj1 M)Stack Run)(conj(YdRR s t hp hp live kinds Pool(N.le_refl _)Ht Old)W)).
Qed.
Theorem YdRV {F}(s t:state 64 F)hp sp live kinds fr rest node i:mapped s ->Ymk s sp(fr::rest) ->YKe s hp live kinds ->w2n hp<=w2n Yz ->live node ->Ya s(strlit "nd")node ->Ya s(strlit "k")(Yn5(kinds node)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->YPP s fr node hp live kinds ->evaluate(YwH,s)=(None,t) ->YPP t fr node hp live kinds/\(exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\
YdR2 t live(memory t) /\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Cap In Nd Tag Zero Ncell Cur B Saved Run.
pose proof Pool as(Hp&Blocks&Graph&_).
destruct(YdR7 s t hp live kinds node fr sp rest i M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run)as(J&Sel).
destruct(YdRU s t hp sp live kinds fr rest M Stack Pool Cap Run)as(_&_&W).
pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbFf _ _ _ Tail)as End.
assert(Room:w2n fr+48<=dimword 64)by(unfold scratchEnd in End;change(w2n fr+48<=18446744073709551616);lia).
assert(Field:forall off,off<=40 ->off<>16 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w).
{ intros off R Ne;apply W;intro E;apply(f_equal w2n)in E;rewrite !Yq in E by lia;lia. }
split;[|split;[exact J|split;[exact Sel|rewrite Field by lia;exact Ncell]]].
unfold YPP in*;destruct(kinds node)eqn:K;[contradiction| | |rewrite Field by lia;exact Saved].
- cbn[Yn5]in Tag;change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))YcfG YbGf,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(YbGf,s)=(None,t))in Run.
cbv[YbGf YwH YiB first_loop Yi guestFn__node_rlp_fill body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;exact Saved.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(Yceg s t fr hp hp live kinds Saved(N.le_refl _)Dom Be).
intros a[Fields|[Pos ->]];[destruct Fields as[<-|[<-|[<-|[]]]];apply Field;lia|].
destruct Saved as((buf&len&f&Buf&Len&_&_&Size&_) &_).
unfold Ybhr;unfold Ybhs in Pos;rewrite Buf;rewrite Len in Pos;specialize(Size Pos).
apply W;intro E;apply(f_equal w2n)in E;rewrite Yq in E by lia;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;cbn[theWord]in E,Size;lia.
Qed.
 
Theorem YdRW {F}(s t:state 64 F)hp fp sp live kinds frames node:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ymk s sp frames ->YKe s hp live kinds ->live node ->memory s node<>panSem.Word(n2w 0) ->Yb5 s Yc9 Yc8 YG ->Ya s(strlit "child")node ->(forall fr,List.In fr frames ->Ycew s fr hp live kinds) ->evaluate(YXO,s)=(None,t) ->
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~Yv2 live kinds a ->memory t a=memory s a) /\
exists q next,Ymk t q(q::frames) /\w2n hp<=w2n next<=w2n Yz/\
YKe t next live kinds/\Ycf0 t(q::frames)next live kinds.
Proof.
intros M Ap Ord Stack Pool In NonHash Lay Ch Wait Run.
pose proof Pool as(Hp0&Blocks&Graph&Floor&_).
pose proof Ord as(_&Cap&Lo&Order&Upper&Alh&_);pose proof Ap as(Hp&Fp&Sp).
pose proof(YdRQ s hp live kinds node M Pool Cap In NonHash Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=Yn5(kinds node))in Tag;subst k.
destruct(Ycf8 s t hp fp sp frames node live kinds M Ap Ord Stack Ch Input Blocks In Mem ltac:(pose proof(Floor node In);pose proof(proj1 Blocks node In);lia)Run)as(heap&H&Data&Cur).
destruct(Ycf7 s t hp fp sp frames node M Ap Ord Stack Ch Input Run)as(Packed&Nd&_).
pose proof Stack as(_&_&Top&Links).
destruct(YbFo s t sp fp hp node frames(proj1 M)Sp Fp ltac:(unfold scratchStart in Lo;lia)Top Links Ch Hp Cap Lo Run)as(q&_&_&_&_&_&Old).
destruct(Ybi0 YXO s t hp None ltac:(vm_compute;reflexivity)M Hp Cap Run Logic.I)as(next&Next&Grow).
pose proof H as H';unfold Yo in H';rewrite H' in Next;injection Next as E;subst next.
pose proof(YdRR s t hp heap live kinds Pool(proj1 Grow)H(fun a B=>Old a(or_introl B)))as Pt.
split;[intros a _ B _;exact(Old a(or_introl B))|].
exists(Yqi(n2w 48)sp),heap;split;[exact Packed|split;[exact Grow|split;[exact Pt|]]].
pose proof Packed as(_&Lower&_&_&_&_&Tail);pose proof(YbFf _ _ _ Tail)as End.
split.
- split;[exact Lower|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]].
- intros p Member;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(Ycf4 s t p hp heap live kinds(Wait p Member)(proj1 Grow)Dom Be).
intros a[Older|Above];apply Old;[left;exact Older|right;pose proof(Yce8 _ _ _(proj2(proj2(proj2 Stack)))p Member);lia].
Qed.
 
Theorem YdRX {F}(s t:state 64 F)hp live kinds node sp fr rest:mapped s ->Ymk s sp(fr::rest) ->Ya s(strlit "nd")node ->YKe s hp live kinds ->w2n hp<=w2n Yz ->live node ->Yb5 s Yc9 Yc8 YG ->YPH s fr node ->(forall p,List.In p rest ->Ycew s p hp live kinds) ->evaluate(Y7s,s)=(None,t) ->
(forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~Yv2 live kinds a ->memory t a=memory s a) /\
exists next,w2n hp<=w2n next<=w2n Yz/\YKe t next live kinds/\Ymk t sp rest/\
forall p,List.In p rest ->Ycew t p next live kinds.
Proof.
intros M Packed Nd Pool Cap In Lay Data Rest Run.
pose proof Pool as(Hp&Blocks&Graph&_).
pose proof Packed as(_&Low&Top&Links);change(Ya s(strlit "top")fr)in Top.
assert(W:forall mid,evaluate(YEZ,s)=(None,mid) ->forall a,List.In a(fr::rest) ->memory mid a=memory s a).
{ intros mid E a I;apply(YdRC s mid hp live kinds node fr M Top Nd Hp Blocks Graph In Cap Lay Data E).
pose proof(Yce8 _ _ _ Links a I);change(2952790016<=w2n sp)in Low;change(2952790016<=w2n a);lia. }
destruct(YbHy s t sp fr rest(proj1 M)Packed W Run)as(Stack&_).
destruct(Ya3 _ _ _ _ Run)as(mid&Fin&Pop);change(evaluate(YEZ,s)=(None,mid))in Fin.
destruct(YdRS s mid hp live kinds fr node M Pool Cap In Lay Top Nd Data Fin)as(next&Grow&P).
destruct(YcY _ _ _ _ Pop)as(v&_& ->).
split;[intros a A B C;exact(Ycee s mid hp live kinds fr node a M Hp Blocks Graph In A B C Lay Top Nd Data Fin)|].
exists next;split;[exact Grow|split;[exact P|split;[exact Stack|]]].
exact(YdRE s mid rest hp next live kinds node fr M Top Nd Hp Blocks Graph In Cap(proj1 Grow)Lay Data Fin Rest).
Qed.
Theorem YdRY {F}(s u t:state 64 F)hp fp sp fr rest live kinds node i:mapped s ->YaK s hp fp sp ->Ybz hp fp sp ->Ymk s sp(fr::rest) ->YKe s hp live kinds ->live node ->Yb5 s Yc9 Yc8 YG ->Ya s(strlit "nd")node ->Ya s(strlit "k")(Yn5(kinds node)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->YPP s fr node hp live kinds ->(forall p,List.In p rest ->Ycew s p hp live kinds) ->evaluate(YwH,s)=(None,u) ->evaluate(If Yb6a YXO Y7s,u)=(None,t) ->exists frames ptr next,Ymk t ptr frames/\YKe t next live kinds/\Ycf0 t frames next live kinds/\ w2n hp<=w2n next/\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~Yv2 live kinds a ->memory t a=memory s a).
Proof.
intros M Ap Ord Stack Pool In Lay Nd Tag Zero Ncell Cur Bound Data Wait Scan Choice.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(Ycf5 s u hp fp sp fr rest live kinds M Ap Ord Stack Lay Wait Scan)as(Au&Lu&Wu&_).
destruct(YdRU s u hp sp live kinds fr rest M Stack Pool Cap Scan)as(Su&Pu&ScanWords).
assert(Old:forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
{ pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbFf _ _ _ Tail)as Room.
intros a B;apply ScanWords;intros ->;rewrite Yq in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
destruct(YdRV s u hp sp live kinds fr rest node i M Stack Pool Cap In Nd Tag Zero Ncell Cur Bound Data Scan)as(Du& (j&Bj&J) &Sel&Nu).
pose proof(YQ _ _ _ _ Scan M)as Mu.
assert(Ndu:Ya u(strlit "nd")node)by(unfold Ya;rewrite(Ybi(strlit "nd")YwH eq_refl _ _ _ Scan Logic.I);exact Nd).
destruct(YbFb s u YwH _ _ eq_refl Zero Scan)as(found&Fd).
change(evaluate(If(Cmp asm.NotEqual(Var Local(strlit "found"))(panLang.Const(n2w 0)))YXO Y7s,u)=(None,t))in Choice.
rewrite evaluate_eqn in Choice;cbn[evaluate_body eval]in Choice;rewrite Fd in Choice.
destruct(decide(found=n2w 0))as[->|NZ].
- change(evaluate(Y7s,u)=(None,t))in Choice.
pose proof(YdRT u hp fp sp fr node live kinds Mu Au Ord Pu In Lu Du)as Fin.
destruct(YdRX u t hp live kinds node sp fr rest Mu Su Ndu Pu Cap In Lu Fin Wu Choice)as(Saved&next&Grow&P&S&W).
exists rest,sp,next;split;[exact S|split;[exact P|split;[exact(Ycf2 t rest next live kinds W)|split;[exact(proj1 Grow)|intros a A B C;rewrite(Saved a A B C);exact(Old a B)]]]].
- assert(Test:bool_decide(found=n2w 0)=false)by(destruct(bool_decide(found=n2w 0))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
assert(Compare:asm.word_cmp asm.NotEqual found(n2w 0)=true)by(change(negb(bool_decide(found=n2w 0))=true);rewrite Test;reflexivity).
cbn[ValWord]in Choice;rewrite Compare in Choice;change(evaluate(YXO,u)=(None,t))in Choice.
destruct(Sel found Fd NZ)as(c&Ch&Live&TagC).
pose proof(YcfI s u(kinds node)found Tag Zero Scan Fd NZ)as Kind.
assert(Parent:Ycew u fr hp live kinds).
{ pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbFf _ _ _ Tail)as End.
split;[change(2952790016<=w2n fr);change(2952790016<=w2n sp)in Low;lia|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,j;repeat first[assumption|split]]]. }
destruct(YdRW u t hp fp sp live kinds(fr::rest)c Mu Au Ord Su Pu Live TagC Lu Ch
ltac:(intros p[<-|I];[exact Parent|exact(Wu p I)])Choice)as(Saved&q&next&S&Grow&P&Frames).
exists(q::fr::rest),q,next;split;[exact S|split;[exact P|split;[exact Frames|split;[exact(proj1 Grow)|intros a A B C;rewrite(Saved a A B C);exact(Old a B)]]]].
Qed.
 
Theorem YdRZ {F}(s t:state 64 F)hp sp fr rest live kinds:mapped s ->Y8 s ->Ymk s sp(fr::rest) ->YKe s hp live kinds ->Ycf0 s(fr::rest)hp live kinds ->Yb5 s Yc9 Yc8 YG ->evaluate(YiB,s)=(None,t) ->exists frames ptr next,Ymk t ptr frames/\YKe t next live kinds/\Ycf0 t frames next live kinds/\ w2n hp<=w2n next/\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~Yv2 live kinds a ->memory t a=memory s a).
Proof.
intros M(heap&fp&ptr& (H&Fp&Sp) &Ord)Stack Pool((LowFr&Room&node&i&In&Bound&Ncell&Cur&Data) &Wait)Lay Run.
pose proof Pool as(Hp&_&Graph&_);unfold Yo in Hp;rewrite Hp in H;injection H as<-.
pose proof Stack as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
destruct(YdV _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
pose proof(YFo s _ fr 8 node nd Top Ncell Read)as ->.
destruct(YdV _ _ _ _ _ _ A)as(k&b&ReadK&B& ->).
pose proof(proj1(Graph node In))as Tg;destruct(memory s node)as[tag]eqn:N;change(tag=Yn5(kinds node))in Tg;subst tag.
lazymatch type of ReadK with eval ?u _=_=>assert(Ndu:Ya u(strlit "nd")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);assert(Kv:k=ValWord(Yn5(kinds node)))by(apply(YFo u _ node 0 _ _ Ndu);[rewrite(proj1 WORD_ADD_0);exact N|exact ReadK])end.
subst k;destruct(YdV _ _ _ _ _ _ B)as(c&d& [= <-] &D& ->);destruct(YdV _ _ _ _ _ _ D)as(f&last& [= <-] &E& ->).
destruct(Ya3 _ _ _ _ E)as(mid&Scan&Choice);lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(K:Ya en YbL fr/\Ya en(strlit "nd")node/\Ya en(strlit "k")(Yn5(kinds node)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,YbL,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Pack:Ymk en sp(fr::rest))by(exact(conj G(conj Low(conj T Links)))).
destruct(YdRY en mid last hp fp sp fr rest live kinds node i M(conj Hp(conj Fp G))Ord Pack Pool In Lay Nd Kind Zero Ncell Cur Bound Data Wait Scan Choice)as(frames&nextptr&next&Final&P&Walk).
exists frames,nextptr,next;split;[repeat(apply YbI7;[discriminate|]);exact Final|].
exact(conj P Walk).
Qed.
Theorem YdRa {F}(s t:state 64 F)hp sp fr rest live kinds:mapped s ->Y8 s ->Ymk s sp(fr::rest) ->YKe s hp live kinds ->Ycf0 s(fr::rest)hp live kinds ->Yb5 s Yc9 Yc8 YG ->evaluate(YiB,s)=(None,t) ->exists frames ptr next,Ymk t ptr frames/\YKe t next live kinds/\Ycf0 t frames next live kinds.
Proof.
intros. pose proof(YdRZ s t hp sp fr rest live kinds)as Hfr.
repeat match type of Hfr with ?A ->_=>let HA:=fresh in assert(HA:A)by assumption;specialize(Hfr HA);clear HA end.
destruct Hfr as(frames&ptr&next&Stack&Pool&Walk&_);exists frames,ptr,next;auto.
Qed.
End Qaez.
