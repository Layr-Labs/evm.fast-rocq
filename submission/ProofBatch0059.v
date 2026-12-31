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
Module QvK.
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
Import QT QN QU Qa1 Qam Qj4 QbL QZ.
Open Scope N_scope.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import QG5.
Import Parameters.
Import list.
Import alist.
Import Qam QsC Qa1 QDK QDT QJ Qag QZ Qbw Qcs.
Open Scope N_scope.
Import combin.
Import Qi7 QcV.
Local Opaque evaluate Yi.
  Lemma YdHn(a:word 64)w dm m m':mem_stores a[w]dm m=Some m' ->m' a=w.
Proof.
cbn[mem_stores];unfold mem_store;destruct(classical_dec _);intro H;[|discriminate H].
injection H as<-;rewrite APPLY_UPDATE_THM;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity].
Qed.
Example mz_closed:forallb(Qag.entry_ok(strlit "frame_mem_ptr")(fun _=>false))(functions guestAst)=true/\ forallb(Qag.entry_ok(strlit "scratch_ptr")(fun _=>false))(functions guestAst)=true/\ keeps_key(strlit "frame_mem_ptr")(fun _=>false)(Yh guestFn_memzero)=true/\keeps_key(strlit "scratch_ptr")(fun _=>false)(Yh guestFn_memzero)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Theorem YdHo {F}(s4 s9:state 64 F)ev mem cap nl len x fp sp:code s4=Yi ->FLOOKUP(globals s4)(strlit "ev")=Some(ValWord ev) ->Yl s4 ev 24=panSem.Word mem ->Yl s4 ev 40=panSem.Word cap ->FLOOKUP(globals s4)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s4)(strlit "scratch_ptr")=Some(ValWord sp) ->Ya s4(strlit "cap")cap ->Ya s4(strlit "len")len ->Ya s4(strlit "nlen")nl ->Ya s4(strlit "expand_by")x ->w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n sp+64<=w2n ev ->w2n ev<1099511627776 ->w2n nl<1099511627776 ->w2n cap<1099511627776 ->evaluate(If(Cmp asm.Lower(lv "cap")(lv "nlen"))YdH0 panLang.Skip,s4)=(None,s9) ->exists cap9 fp9,FLOOKUP(globals s9)(strlit "ev")=Some(ValWord ev) /\Yl s9 ev 24=panSem.Word mem/\Yl s9 ev 40=panSem.Word cap9/\ FLOOKUP(globals s9)(strlit "frame_mem_ptr")=Some(ValWord fp9) /\FLOOKUP(globals s9)(strlit "scratch_ptr")=Some(ValWord sp) /\ Ya s9(strlit "len")len/\Ya s9(strlit "nlen")nl/\Ya s9(strlit "expand_by")x/\code s9=Yi/\ w2n mem+w2n cap9<=w2n fp9/\w2n fp9<=w2n sp/\w2n nl<=w2n cap9.
Proof.
intros C Ev M24 M40 Fp Sp Hcap0 Hlen0 Hnl0 Hx0 Lm Lf Hev Bev Bnl Bc E9.
rewrite evaluate_eqn in E9;cbn[evaluate_body]in E9.
destruct(eval s4 _)as[[[w]| |]|]eqn:G;try discriminate E9.
destruct(YdHC _ _ _ _ G)as(c1&nl1&Cv&Nv&Lt&Ge).
pose proof(lv_eq _ _ _ c1 Hcap0 Cv)as ->;pose proof(lv_eq _ _ _ nl1 Hnl0 Nv)as ->.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E9.
{ rewrite evaluate_eqn in E9;cbn[evaluate_body]in E9;injection E9 as<-.
apply bool_decide_spec in Z;specialize(Ge Z).
exists cap,fp;repeat split;assumption. }
assert(Wn0:w<>n2w 0)by(intro W0;subst w;rewrite(proj2(bool_decide_spec _)eq_refl)in Z;discriminate Z).
specialize(Lt Wn0).
assert(W2:w2n(cap*n2w 2)%w=w2n cap*2).
{ unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 2:word 64))with 2;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. }
unfold YdH0 in E9;rewrite evaluate_eqn in E9;cbn[evaluate_body]in E9.
destruct(eval s4(Panop Mul[lv "cap";panLang.Const(n2w 2)]))as[v5|]eqn:V5;[|discriminate E9].
destruct(mul_inputs _ _ _ _ V5)as(c2&Cv2& ->).
pose proof(lv_eq _ _ _ c2 Hcap0 Cv2)as ->.
destruct(bool_decide _)in E9;[|discriminate E9].
destruct(evaluate(Seq _ YdGz,_))as[o t]eqn:B in E9;injection E9 as Ho He9;subst o.
set(e5:=set_locals(locals s4|+ (strlit "ncap",ValWord(cap*n2w 2)%w))s4)in B.
assert(H5:Ya e5(strlit "ncap")(cap*n2w 2)%w)by(exact(YdH7 s4(strlit "ncap")(cap*n2w 2)%w)).
assert(Hc5:Ya e5(strlit "cap")cap)by(apply(YdH6 s4(strlit "ncap")(ValWord(cap*n2w 2)%w));[exact Hcap0|discriminate]).
assert(Hl5:Ya e5(strlit "len")len)by(apply(YdH6 s4(strlit "ncap")(ValWord(cap*n2w 2)%w));[exact Hlen0|discriminate]).
assert(Hn5:Ya e5(strlit "nlen")nl)by(apply(YdH6 s4(strlit "ncap")(ValWord(cap*n2w 2)%w));[exact Hnl0|discriminate]).
assert(Hx5:Ya e5(strlit "expand_by")x)by(apply(YdH6 s4(strlit "ncap")(ValWord(cap*n2w 2)%w));[exact Hx0|discriminate]).
rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e5))as[o1 e6]eqn:Q1 in B;destruct o1 as[r1|];[discriminate B|].
  assert(K6:exists nc,Ya e6(strlit "ncap")nc/\Ya e6(strlit "cap")cap/\Ya e6(strlit "len")len/\ Ya e6(strlit "nlen")nl/\Ya e6(strlit "expand_by")x/\globals e6=globals s4/\memory e6=memory s4/\code e6=Yi/\ w2n nl<=w2n nc/\w2n nc<4398046511104).
{ destruct(YdHB _ _ _ _ _ Q1)as(w' &G' & [(-> & ->)|(Hw&v&Ve& ->)]).
- destruct(YdHC _ _ _ _ G')as(c3&nl3&Cv3&Nv3&_&Ge').
pose proof(lv_eq _ _ _ c3 H5 Cv3)as ->;pose proof(lv_eq _ _ _ nl3 Hn5 Nv3)as ->.
specialize(Ge' eq_refl);rewrite W2 in Ge'.
exists(cap*n2w 2)%w;repeat split;try assumption;try reflexivity;rewrite W2;lia.
- destruct(YJH _ _ _ _ Ve)as(a4&b4&A4&B4& ->).
pose proof(lv_eq _ _ _ a4 Hn5 A4)as ->;cbn[eval]in B4;injection B4 as<-.
exists(nl+n2w 1024)%w;split;[exact(YdH7 _ _ _)|].
split;[apply YdH6;[exact Hc5|discriminate]|split;[apply YdH6;[exact Hl5|discriminate]|]].
split;[apply YdH6;[exact Hn5|discriminate]|split;[apply YdH6;[exact Hx5|discriminate]|]].
split;[reflexivity|split;[reflexivity|split;[exact C|]]].
rewrite wadd by(change(w2n(n2w 1024:word 64))with 1024;change(dimword 64)with 18446744073709551616;lia).
change(w2n(n2w 1024:word 64))with 1024;lia. }
destruct K6 as(nc&Hnc&Hcap&Hlen&Hnl&Hx6&G6&M6&C6&Le6&Bn6).
unfold YdGz in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e6))as[o2 e7]eqn:Q2 in B;destruct o2 as[r2|];[discriminate B|].
  destruct(call_none _ _ _ _ Q2)as(b&ls&rt&v&z&En&Run& ->).
assert(Dl:FLOOKUP Yi(strlit "frame_mem_alloc")=Some([(strlit "n",One)],(Yh guestFn_frame_mem_alloc,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Ar&Look&_);rewrite C6 in Look.
destruct(Yeb _ _ _ _ _ _ _ _ Dl Look)as(m& -> &Nm& ->).
cbn[extra.OPT_MMAP]in Ar;destruct(eval e6 _)as[vm|]eqn:Vm in Ar;[|discriminate Ar];injection Ar as ->.
destruct(Ya8Y _ _ _ _ Vm)as(a5&b5&A5&B5& ->).
pose proof(lv_eq _ _ _ a5 Hnc A5)as ->;pose proof(lv_eq _ _ _ b5 Hcap B5)as ->.
assert(Fp6:FLOOKUP(globals(set_locals ls(dec_clock e6)))(strlit "frame_mem_ptr")=Some(ValWord fp))by(cbn[globals set_locals dec_clock set_clock];rewrite G6;exact Fp).
assert(Sp6:FLOOKUP(globals(set_locals ls(dec_clock e6)))(strlit "scratch_ptr")=Some(ValWord sp))by(cbn[globals set_locals dec_clock set_clock];rewrite G6;exact Sp).
destruct(YdGy(set_locals ls(dec_clock e6))z fp sp(nc-cap)%w v C6 Fp6 Sp6 Nm Lf ltac:(lia)Run)as(q&Room&Qs&Gz&Mz).
assert(Wnc:w2n(nc-cap)%w=w2n nc-w2n cap)by(rewrite word_sub_w2n by(apply WORD_LS;lia);reflexivity).
rewrite Wnc in Room.
set(e7:=set_locals(locals e6)z)in B.
assert(G7:globals e7=globals s4|+ (strlit "frame_mem_ptr",ValWord q))by(unfold e7;cbn[globals set_locals];rewrite Gz;cbn[globals set_locals dec_clock set_clock];rewrite G6;reflexivity).
assert(M7:memory e7=memory s4)by(unfold e7;cbn[memory set_locals];rewrite Mz;exact M6).
assert(L7:locals e7=locals e6)by reflexivity.
assert(C7:code e7=Yi)by(unfold e7;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Run);exact C6).
clearbody e7.
  rewrite evaluate_eqn in B;cbn[evaluate_body]in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(_,e7))as[o3 e8]eqn:Q3 in B;destruct o3 as[r3|];[discriminate B|].
destruct(call_none _ _ _ _ Q3)as(bz&lz&rz&vz&z2&Ez&Rz& ->).
assert(Fz:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)))by(vm_compute;reflexivity).
pose proof Ez as(vs' &Az&Lz&_);unfold lookup_code in Lz;rewrite C7,Fz in Lz.
destruct(_&&_)%bool in Lz;[|discriminate Lz];injection Lz as<- <- _.
destruct(YdH9 _ _ _ _ Az)as(y0&y1& -> &D1&D2).
destruct(YJH _ _ _ _ D1)as(a6&b6&A6&B6& ->).
assert(Ev7:FLOOKUP(globals e7)(strlit "ev")=Some(ValWord ev))by(rewrite G7,YdHD;exact Ev).
assert(M7c:Yl e7 ev 24=panSem.Word mem)by(unfold Yl;rewrite M7;exact M24).
pose proof(ev_load _ ev 24 _ mem Ev7 A6 M7c)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 ltac:(unfold Ya;rewrite L7;exact Hcap)B6)as ->.
destruct(YdHA _ _ _ _ D2)as(a7&b7&A7&B7& ->).
pose proof(lv_eq _ _ _ a7 ltac:(unfold Ya;rewrite L7;exact Hnc)A7)as ->.
pose proof(lv_eq _ _ _ b7 ltac:(unfold Ya;rewrite L7;exact Hcap)B7)as ->.
assert(Wmc:w2n(mem+cap)%w=w2n mem+w2n cap)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
assert(Wo:forall o,o<64 ->w2n(ev+n2w o)%w=w2n ev+o).
{ intros o Ho;rewrite wadd;rewrite w2n_n2w,N.mod_small;try reflexivity;change(dimword 64)with 18446744073709551616;lia. }
assert(Hd:Ya(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "dst",One);(strlit "n",One)],[ValWord(mem+cap)%w;ValWord(nc-cap)%w]))(dec_clock e7))(strlit "dst")(mem+cap)%w)by(unfold Ya;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hn:Ya(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "dst",One);(strlit "n",One)],[ValWord(mem+cap)%w;ValWord(nc-cap)%w]))(dec_clock e7))(strlit "n")(n2w(w2n(nc-cap)%w)))by(unfold Ya;cbn[set_locals locals ZIP List.map];rewrite n2w_w2n,FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdHF e7 z2 _ _ _ _ vz(mem+cap)%w(w2n(nc-cap)%w)(ev+n2w 24)%w C7 Ez Rz Hd Hn ltac:(rewrite Wnc;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Wmc,Wnc,Wo by lia;lia))as(Mz24&Gzev).
destruct(YdHF e7 z2 _ _ _ _ vz(mem+cap)%w(w2n(nc-cap)%w)(ev+n2w 40)%w C7 Ez Rz Hd Hn ltac:(rewrite Wnc;change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite Wmc,Wnc,Wo by lia;lia))as(Mz40&_).
destruct mz_closed as(T1&T2&K1&K2).
assert(Cze:code(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "dst",One);(strlit "n",One)],[ValWord(mem+cap)%w;ValWord(nc-cap)%w]))(dec_clock e7))=Yi)by exact C7.
pose proof(Yap(strlit "frame_mem_ptr")(fun _=>false)T1(_,_)Cze K1 _ _ Rz)as Fz2.
pose proof(Yap(strlit "scratch_ptr")(fun _=>false)T2(_,_)Cze K2 _ _ Rz)as Sz2.
  rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval _(YfH(strlit "ev")40))as[[[dst]| |]|]eqn:Da in B;try discriminate B.
destruct(eval _(lv "ncap"))as[val|]eqn:Vv in B;[|discriminate B].
destruct(mem_stores _ _ _ _)as[mm|]eqn:Sm in B;[|discriminate B];injection B as<-.
assert(Ev8:FLOOKUP(globals(set_locals(locals e7)z2))(strlit "ev")=Some(ValWord ev))by(cbn[globals set_locals];rewrite Gzev;cbn[globals set_locals dec_clock set_clock];exact Ev7).
rewrite(YdJ _ _ ev 40 Ev8)in Da;injection Da as<-.
unfold lv in Vv;cbn[eval locals set_locals]in Vv;rewrite L7 in Vv;unfold Ya in Hnc;rewrite Hnc in Vv;injection Vv as<-.
assert(Keep:mm(ev+n2w 24)%w=memory(set_locals(locals e7)z2)(ev+n2w 24)%w).
{ refine(YDz _ _ _ _ _ _ _ Sm).
cbn[flatten ValWord misses_words];split;[|exact Logic.I].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Wo in Eq by lia;lia. }
pose proof(YdHn _ _ _ _ _ Sm)as New.
subst s9;exists nc,q;split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[|split;[|split]]]]]]]]]].
- cbn[globals set_locals set_memory];exact Ev8.
- unfold Yl;cbn[memory set_locals set_memory];rewrite Keep;cbn[memory set_locals];rewrite Mz24;unfold Yl in M7c;exact M7c.
- unfold Yl;cbn[memory set_locals set_memory];exact New.
- cbn[globals set_locals set_memory];rewrite Fz2;change(FLOOKUP(globals e7)(strlit "frame_mem_ptr")=Some(ValWord q));rewrite G7,FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity].
- cbn[globals set_locals set_memory];rewrite Sz2;change(FLOOKUP(globals e7)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G7,FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|exact Sp].
- unfold Ya;cbn[locals set_locals set_memory];destruct(FLOOKUP(locals s4)(strlit "ncap")); [rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hlen.
- unfold Ya;cbn[locals set_locals set_memory];destruct(FLOOKUP(locals s4)(strlit "ncap")); [rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hnl.
- unfold Ya;cbn[locals set_locals set_memory];destruct(FLOOKUP(locals s4)(strlit "ncap")); [rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM];destruct(decide _)as[E0|_];try discriminate E0;rewrite L7;exact Hx6.
- cbn[code set_locals set_memory];rewrite(evaluate_code_invariant _ _ _ _ Rz);exact C7.
- lia.
- exact Qs.
- lia.
Qed.
Lemma YdHp {F} a b(s t:state 64 F)r:evaluate(Seq a b,s)=(r,t) -> (exists r',r=Some r' /\evaluate(a,s)=(Some r',t)) \/exists u,evaluate(a,s)=(None,u) /\evaluate(b,u)=(r,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(a,s))as[[r'|]u]eqn:A;intros E.
- injection E as<- <-;left;exists r';auto.
- right;exists u;auto.
Qed.
Lemma YdHq {F} c(s t:state 64 F)r:evaluate(panLang.Return c,s)=(r,t) ->memory t=memory s/\globals t=globals s.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s c);[destruct(_<=?_)|];intro H;injection H as _<-;split;reflexivity. Qed.
Lemma YdHr {F} g c(s t:state 64 F)r:evaluate(If g(panLang.Return c)panLang.Skip,s)=(Some r,t) ->memory t=memory s/\globals t=globals s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval _ _)as[[[w]| |]|];try(intro H;injection H as _<-;split;reflexivity).
destruct(negb _);[exact(YdHq c s t(Some r))|rewrite evaluate_eqn;cbn[evaluate_body];discriminate].
Qed.
Example em_no_return:no_return(If(Cmp asm.Lower(lv "cap")(lv "nlen"))YdH0 panLang.Skip)=true/\ no_return(panLang.Call(Some(None,None))(strlit "memzero")[Op asm.Add[panLang.Load One(YfH(strlit "ev")24);lv "len"];lv "expand_by"])=true/\ no_return(panLang.Store(YfH(strlit "ev")32)(lv "nlen"))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  End QvK.
Module Qwa.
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
Import QT QN QU Qa1 Qam Qj4 QaA QbL QZ.
Open Scope N_scope.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import QG5.
Import Parameters.
Import list.
Import alist.
Import Qam QsC Qa1 QDK QDT QJ Qag QZ Qcs.
Open Scope N_scope.
Import combin.
Import Qi7 QaA QcV.
Local Opaque evaluate Yi.
Import QvK.
  Theorem YdHs {F}(e t:state 64 F)ev mem len cap x fp sp v:code e=Yi ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->Ya e(strlit "expand_by")x ->Yl e ev 24=panSem.Word mem ->Yl e ev 32=panSem.Word len ->Yl e ev 40=panSem.Word cap ->FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp+64<=w2n ev ->w2n ev<1099511627776 ->w2n len+w2n x<1099511627776 ->w2n cap<1099511627776 ->evaluate(YdH2,e)=(Some(panSem.Return v),t) ->exists len' cap' fp',Yl t ev 24=panSem.Word mem/\Yl t ev 32=panSem.Word len' /\Yl t ev 40=panSem.Word cap' /\ FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp') /\FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord ev) /\w2n mem+w2n cap'<=w2n fp' /\w2n fp'<=w2n sp/\w2n len'<=w2n cap' /\len'=(len+x)%w.
Proof.
intros C Ev X M24 M32 M40 Fp Sp Lm Lf Lc Hev Bev Bl Bc E.
destruct em_no_return as(NR1&NR2&NR3).
unfold YdH2 in E;destruct(YdHp _ _ _ _ _ E)as[(r' &Er&Eg)|(u0&Eg&E1)].
{ destruct(YdHr _ _ _ _ _ Eg)as(Mt&Gt);exists len,cap,fp;unfold Yl in*;rewrite Mt,Gt.
assert(X0:x=n2w 0).
{ rewrite evaluate_eqn in Eg;cbn[evaluate_body]in Eg;unfold lv in Eg;cbn[eval]in Eg;unfold Ya in X;rewrite X in Eg.
cbn in Eg;destruct(bool_decide(x=n2w 0))eqn:B;[apply bool_decide_spec in B;exact B|].
rewrite evaluate_eqn in Eg;cbn[evaluate_body]in Eg;discriminate Eg. }
subst x;repeat split;try assumption;rewrite(proj1 WORD_ADD_0);reflexivity. }
apply YdHE in Eg;subst u0.
destruct(returned_decl _ _ _ _ _ _ _ E1)as(v1&u1&V1&E2& ->).
pose proof(ev_load e ev 32 v1 len Ev V1 M32)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E2)as(v2&u2&V2&E3& ->).
pose proof(ev_load _ ev 40 v2 cap Ev V2 M40)as ->.
destruct(returned_decl _ _ _ _ _ _ _ E3)as(v3&u3&V3&E4& ->).
destruct(YJH _ _ _ _ V3)as(a1&b1&A1&B1& ->).
pose proof(fun H=>lv_eq _ _ len a1 H A1)as L1;specialize(L1 ltac:(hwt));subst a1.
pose proof(fun H=>lv_eq _ _ x b1 H B1)as L2;specialize(L2 ltac:(hwt));subst b1.
assert(Wnl:w2n(len+x)%w=w2n len+w2n x)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
set(e4:=set_var(strlit "nlen")(ValWord(len+x)%w)(set_var(strlit "cap")(ValWord cap)(set_var(strlit "len")(ValWord len)e)))in E4.
destruct(YdA _ _ _ _ _(fun a b w H=>no_return_sound(_,a)NR1 _ _ H w eq_refl)E4)as(s9&E9&E5).
assert(G4:globals e4=globals e)by reflexivity.
assert(Mm4:memory e4=memory e)by reflexivity.
assert(C4:code e4=Yi)by exact C.
destruct(YdHo e4 s9 ev mem cap(len+x)%w len x fp sp C4 ltac:(rewrite G4;exact Ev)ltac:(unfold Yl;rewrite Mm4;exact M24)ltac:(unfold Yl;rewrite Mm4;exact M40)ltac:(rewrite G4;exact Fp)ltac:(rewrite G4;exact Sp)ltac:(unfold e4;hwt)ltac:(unfold e4;hwt)ltac:(unfold e4;hwt)ltac:(unfold e4;hwt)Lm Lf Hev Bev ltac:(lia)Bc E9)as(cap9&fp9&Ev9&M924&M940&Fp9&Sp9&Hl9&Hn9&Hx9&C9&Lm9&Lf9&Lc9).
rewrite Wnl in Lc9.
unfold YdH1 in E5.
destruct(YdA _ _ _ _ _(fun a b w H=>no_return_sound(_,a)NR2 _ _ H w eq_refl)E5)as(s10&Q3&E6).
destruct(call_none _ _ _ _ Q3)as(bz&lz&rz&vz&z2&Ez&Rz& ->).
assert(Fz:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)))by(vm_compute;reflexivity).
pose proof Ez as(vs' &Az&Lz&_);unfold lookup_code in Lz;rewrite C9,Fz in Lz.
destruct(_&&_)%bool in Lz;[|discriminate Lz];injection Lz as<- <- _.
destruct(YdH9 _ _ _ _ Az)as(y0&y1& -> &D1&D2).
destruct(YJH _ _ _ _ D1)as(a6&b6&A6&B6& ->).
pose proof(ev_load _ ev 24 _ mem Ev9 A6 M924)as Ha;injection Ha as ->.
pose proof(lv_eq _ _ _ b6 Hl9 B6)as ->.
assert(y1=ValWord x)as ->by(unfold lv in D2;cbn[eval]in D2;unfold Ya in Hx9;rewrite Hx9 in D2;injection D2 as<-;reflexivity).
assert(Wml:w2n(mem+len)%w=w2n mem+w2n len)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
assert(Wo:forall o,o<64 ->w2n(ev+n2w o)%w=w2n ev+o).
{ intros o Ho;rewrite wadd;rewrite w2n_n2w,N.mod_small;try reflexivity;change(dimword 64)with 18446744073709551616;lia. }
assert(Hd:Ya(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "dst",One);(strlit "n",One)],[ValWord(mem+len)%w;ValWord x]))(dec_clock s9))(strlit "dst")(mem+len)%w)by(unfold Ya;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Hn:Ya(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "dst",One);(strlit "n",One)],[ValWord(mem+len)%w;ValWord x]))(dec_clock s9))(strlit "n")(n2w(w2n x)))by(unfold Ya;cbn[set_locals locals ZIP List.map];rewrite n2w_w2n,FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Bx:w2n x+32<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(YdHF s9 z2 _ _ _ _ vz(mem+len)%w(w2n x)(ev+n2w 24)%w C9 Ez Rz Hd Hn Bx ltac:(rewrite Wml,Wo by lia;lia))as(Mz24&Gzev).
destruct(YdHF s9 z2 _ _ _ _ vz(mem+len)%w(w2n x)(ev+n2w 40)%w C9 Ez Rz Hd Hn Bx ltac:(rewrite Wml,Wo by lia;lia))as(Mz40&_).
destruct mz_closed as(T1&T2&K1&K2).
assert(Cze:code(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "dst",One);(strlit "n",One)],[ValWord(mem+len)%w;ValWord x]))(dec_clock s9))=Yi)by exact C9.
pose proof(Yap(strlit "frame_mem_ptr")(fun _=>false)T1(_,_)Cze K1 _ _ Rz)as Fz2.
pose proof(Yap(strlit "scratch_ptr")(fun _=>false)T2(_,_)Cze K2 _ _ Rz)as Sz2.
set(s10:=set_locals(locals s9)z2)in E6.
assert(Ev10:FLOOKUP(globals s10)(strlit "ev")=Some(ValWord ev))by(unfold s10;cbn[globals set_locals];rewrite Gzev;exact Ev9).
destruct(YdA _ _ _ _ _(fun a b w H=>no_return_sound(_,a)NR3 _ _ H w eq_refl)E6)as(s11&B&E7).
rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct(eval _(YfH(strlit "ev")32))as[[[dst]| |]|]eqn:Da in B;try discriminate B.
destruct(eval _(lv "nlen"))as[val|]eqn:Vv in B;[|discriminate B].
destruct(mem_stores _ _ _ _)as[mm|]eqn:Sm in B;[|discriminate B];injection B as<-.
rewrite(YdJ _ _ ev 32 Ev10)in Da;injection Da as<-.
unfold lv in Vv;cbn[eval locals set_locals]in Vv;unfold s10 in Vv;cbn[locals set_locals]in Vv;unfold Ya in Hn9;rewrite Hn9 in Vv;injection Vv as<-.
assert(Keep24:mm(ev+n2w 24)%w=memory s10(ev+n2w 24)%w).
{ refine(YDz _ _ _ _ _ _ _ Sm).
cbn[flatten ValWord misses_words];split;[|exact Logic.I].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Wo in Eq by lia;lia. }
assert(Keep40:mm(ev+n2w 40)%w=memory s10(ev+n2w 40)%w).
{ refine(YDz _ _ _ _ _ _ _ Sm).
cbn[flatten ValWord misses_words];split;[|exact Logic.I].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Wo in Eq by lia;lia. }
pose proof(YdHn _ _ _ _ _ Sm)as New.
destruct(YdHq _ _ _ _ E7)as(Mt&Gt).
exists(len+x)%w,cap9,fp9;unfold Yl;cbn[memory globals set_locals];rewrite Mt,Gt;cbn[memory globals set_memory].
unfold Yl in M924,M940;unfold s10 in Keep24,Keep40,Ev10;cbn[memory globals set_locals]in Keep24,Keep40,Ev10.
rewrite Keep24,Keep40,Mz24,Mz40;unfold s10;cbn[globals set_locals];rewrite Fz2,Sz2,Gzev;cbn[globals set_locals dec_clock set_clock].
repeat split;try assumption;try lia;reflexivity.
Qed.
End Qwa.
Module Qv7.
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
Import QT QN Qj4 QbL.
Open Scope N_scope.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import QG5.
Import Parameters.
Import list.
Import alist.
Import QsC QDK QDT QJ Qi7 QiH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Example expand_is:QiH.Ydc=YdH2.
Proof. vm_compute;reflexivity. Qed.
  End Qv7.
Module Qwu.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe9.
Import Ast.
Import QdL Qa1T.
Import backend_common.
Import Qax Qvp Qoa QuY.
Local Opaque Yi evaluate.
Import Qaj QZ QaG Qao QaeN QrP Qq6 Qft.
Local Opaque YT4.
Import Qwj QaeD Qbc.
Example single_quote_read_only:arithmetic_read_only(arithmetic_reader 5)(Yh guestFn_extend_memory_cost1)=true.
Proof. vm_compute;reflexivity. Qed.
Import QaeS.
  Lemma YdHt {F}(s t:state 64 F)q rv a b c d h i j k:mapped s ->FLOOKUP(locals s)(strlit "start")=Some(Yjv a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yjv h i j k) ->evaluate(DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[Var Local(strlit "start");Var Local(strlit "size")]q,s)=(Some(panSem.Return rv),t) ->exists f dl(mid last:state 64 F),mapped mid/\Yx mid=Yx s/\ locals mid=locals s|+ (strlit "x",panSem.RStruct[ValWord f;ValWord dl]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\memory t=memory last/\globals t=globals last/\ w2n dl<137438953472/\w2n dl mod 32=0/\ forall ev cur,YH ev ->YF s ev ->Yl s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->f<>YjW ->Yhx h i j k=n2w 0 \/w2n(Yhx a b c d)+w2n(Yhx h i j k)<=w2n cur+w2n dl.
Proof.
intros M Sa Sz Run;destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail&Et).
cbn[extra.OPT_MMAP eval]in Args;rewrite Sa,Sz in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Yht);(strlit "size",Yht)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Well in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(YdFl entry z val(proj1 M)Body)as(f&dl& -> &Bound).
destruct(YdGc entry z _(proj1 M)Body)as(f' &d' &Eq&Al);injection Eq as<- <-.
pose proof(YdD _(Yb3 5)_ single_quote_read_only entry z _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,dl,mid,u end.
split;[exact(YI _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[rewrite Et;reflexivity|split;[rewrite Et;reflexivity|split;[exact Bound|split;[exact Al|]]]]]]]].
intros ev cur Fr Ev Cell A Fin.
eapply(YdHW entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Fin].
Qed.
Import Qi7 Qow.
Local Opaque Yi evaluate.
Example add_read_only:arithmetic_read_only(arithmetic_reader 5)(Yh guestFn_add_sat)=true.
Proof. vm_compute;reflexivity. Qed.
  End Qwu.
Module Q8a.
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
Import QT.
Open Scope N_scope.
Import Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import Qaa QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import Qoa Q0h QuY.
Import alist.
Import Quw Qr0 Qow QJ Qcs Qaa QDT QCC QHa.
Import alignment.
Import QDy.
  Definition protected_cell(rec ev a:word 64):=YLT rec ev a \/(w2n ev<=w2n a/\w2n a<w2n ev+280).
  Lemma YdHu(a dst:word 64)ws:w2n dst+8*N.of_nat(length ws)<dimword 64 -> (w2n a<w2n dst \/w2n dst+8*N.of_nat(length ws)<=w2n a) ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Fit Out;[exact I|].
cbn[misses_words length]in*;split.
- intro Eq;subst a;lia.
- assert(Step:w2n(dst+byte.bytes_in_word)%w=w2n dst+8).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);apply Yo;lia. }
apply IH;rewrite Step;lia.
Qed.
    End Q8a.
Module Q9i.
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
Import QT QN.
Open Scope N_scope.
Import Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import Qlo Qav Qoa Qbp Q0h QuY.
Import alist.
Import Quw Qr0 Qow QJ QDT QCC QHa Qbp Qbc Qav Qi7.
  Definition YdHv:=Yh guestFn_op_mstore8.
Definition ms_t1:=match YdHv with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition ms_t2:=match ms_t1 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition ms_t3:=match ms_t2 with Seq _ q=>q|_=>panLang.Skip end.
Definition ms_cwm:=match ms_t2 with Seq c _=>c|_=>panLang.Skip end.
Definition ms_t4:=match ms_t3 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YdHw:=match ms_t4 with Seq a _=>a|_=>panLang.Skip end.
Definition ms_t5:=match ms_t4 with Seq _ b=>b|_=>panLang.Skip end.
Definition quad:shape:=Comb[One;One;One;One].
Example ms_shape:YdHv=DecCall(strlit "start")quad(strlit "stack_pop")[]ms_t1/\ ms_t1=DecCall(strlit "value")quad(strlit "stack_pop")[]ms_t2/\ ms_t2=Seq ms_cwm ms_t3/\ ms_cwm=panLang.Call(Some(None,None))(strlit "charge_with_memory")[panLang.Const(n2w 3);Var Local(strlit "start");panLang.RStruct[panLang.Const(n2w 1);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]] /\ ms_t3=DecCall(strlit "s")One(strlit "sat_word")[Var Local(strlit "start")]ms_t4/\ ms_t4=Seq YdHw ms_t5/\ YdHw=StoreByte(Op asm.Add[panLang.Load One(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 24)]);Var Local(strlit "s")]) (Op asm.And[RField 0(Var Local(strlit "value"));panLang.Const(n2w 255)]) /\ ms_t5=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YdHx(p:prog 64):bool:=match p with|StoreByte(Op asm.Add[panLang.Load One(Op asm.Add[Var Global g;panLang.Const k]);Var Local _])_=>bool_decide(g=strlit "ev")&&(w2n k=?24) |_=>false end.
Definition YdHy(f:funname):list funname:=match FLOOKUP Yi f with Some(_,(b,_))=>source_callees b|None=>[]end.
Fixpoint grow_ms(n:nat)(acc:list funname):list funname:=match n with O=>acc|S n=>grow_ms n(acc++List.filter(fun it=>negb(existsb(fun g=>bool_decide(g=it))acc)&&existsb(fun g=>existsb(fun h=>bool_decide(h=g))acc)(YdHy it))(List.map fst(functions guestAst)))end.
Definition YdHz:=Eval vm_compute in grow_ms 30[strlit "op_mstore8"].
Definition mr(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))YdHz).
Example mr_table:forallb(YaF YdHx mr)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example mr_callees:mr(strlit "stack_pop")=true/\mr(strlit "charge_with_memory")=true/\mr(strlit "sat_word")=true/\mr(strlit "pc_add")=true/\ YdHx YdHw=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example sat_read_only:arithmetic_read_only(arithmetic_reader 5)(Yh guestFn_sat_word)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma YdI0 {F}(s:state 64 F)f args body ls rt q u:code s=Yi ->entry_call s f args body ls rt ->mr f=true ->YdHx q=true ->reached body(set_locals ls(dec_clock s))q u ->False.
Proof.
intros C E A Mq R;pose proof(YeP YdHx mr mr_table s f args body ls rt C E A)as X.
pose proof(YaU YdHx mr mr_table body(set_locals ls(dec_clock s))q u C X R)as B.
congruence.
Qed.
Lemma YdI1 {F}(s:state 64 F)k sh f args q tg u:code s=Yi ->mr f=true ->YdHx tg=true ->reached(DecCall k sh f args q)s tg u ->exists val z body ls rt,entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ shape_of val=sh/\reached q(set_var k val(set_locals(locals s)z))tg u.
Proof.
intros C A Mq R;destruct(Ya5 _ _ _ _ R)as[(Eq&_)|(p&st&Step&More)].
{ rewrite<-Eq in Mq;discriminate Mq. }
inversion Step;subst.
- exfalso;match goal with H:entry_call _ _ _ _ _ _|- _=>exact(YdI0 _ _ _ _ _ _ _ _ C H A Mq More)end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[first[eassumption|reflexivity]|exact More]]].
Qed.
Lemma YdI2 {F}(s:state 64 F)f args q tg u:code s=Yi ->mr f=true ->YdHx tg=true ->reached(Seq(panLang.Call(Some(None,None))f args)q)s tg u ->exists t',evaluate(panLang.Call(Some(None,None))f args,s)=(None,t') /\reached q t' tg u.
Proof.
intros C A Mq R;destruct(Ya5 _ _ _ _ R)as[(Eq&_)|(p&st&Step&More)].
{ rewrite<-Eq in Mq;discriminate Mq. }
inversion Step;subst.
- exfalso;destruct(Ya5 _ _ _ _ More)as[(Eq&_)|(p' &st' &Step' &More')].
{ rewrite<-Eq in Mq;discriminate Mq. }
inversion Step';subst;match goal with H:entry_call _ _ _ _ _ _|- _=>exact(YdI0 _ _ _ _ _ _ _ _ C H A Mq More')end.
- exists st;split;assumption.
Qed.
Import Qft.
Lemma entry_body {F}(s:state 64 F)f args b ls rt ps body sh:code s=Yi ->entry_call s f args b ls rt ->FLOOKUP Yi f=Some(ps,(body,sh)) ->b=body.
Proof.
intros C(vs&_&L&_)D;unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L].
Qed.
End Q9i.
Module QaeT.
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
Import QT QN.
Open Scope N_scope.
Import Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import Qlo Qoa Q0h QuY.
Import alist.
Import Quw Qr0 Qow QJ QDT QCC QHa Qi7.
  Definition YdI3:=Yh guestFn_stack_push.
Definition sp_t1:=match YdI3 with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition sp_t2:=match sp_t1 with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition sp_r1:=match sp_t2 with Seq _ r=>r|_=>panLang.Skip end.
Definition sp_r2:=match sp_r1 with Seq _ r=>r|_=>panLang.Skip end.
Definition YdI4:=match sp_r2 with Seq a _=>a|_=>panLang.Skip end.
Definition YdI5(f:funname):list funname:=match FLOOKUP Yi f with Some(_,(b,_))=>source_callees b|None=>[]end.
Fixpoint grow_sp(n:nat)(acc:list funname):list funname:=match n with O=>acc|S n=>grow_sp n(acc++List.filter(fun it=>negb(existsb(fun g=>bool_decide(g=it))acc)&&existsb(fun g=>existsb(fun h=>bool_decide(h=g))acc)(YdI5 it))(List.map fst(functions guestAst)))end.
Local Opaque Yi evaluate.
Lemma YdI6 {F}(s t:state 64 F)x ex r:evaluate(Raise x ex,s)=(r,t) ->r<>None.
Proof. rewrite evaluate_eqn;cbn[evaluate_body];repeat match goal with|- context[match ?x with _=>_ end]=>destruct x end;intro E;injection E as<- _;discriminate. Qed.
Lemma YdI7 {F}(s t:state 64 F)g x ex:evaluate(If g(Raise x ex)panLang.Skip,s)=(None,t) ->t=s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _).
- destruct(evaluate(Raise x ex,s))as[rr u]eqn:Rz in E;pose proof(YdI6 _ _ _ _ _ Rz)as Nz;injection E as ->_;contradiction.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;reflexivity.
Qed.
End QaeT.
Module Qwh.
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
Import QT QN.
Open Scope N_scope.
Import Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import Qoa Q0h QuY.
Import alist.
Import Qus Qp8 Quw Qr0 Qow QJ QvR.
  Definition sfits(k:word 64)(n:N):bool:=(w2n k+8*n<=?8)||((16<=?w2n k)&&(w2n k+8*n<=?232))||((240<=?w2n k)&&(w2n k+8*n<=?280)).
Definition smark(p:prog 64):bool:=match p with|panLang.Store dst v=>match Yj6 dst with Some k=>negb(if YdG2 v then sfits k 1 else match Yd9h v with Some n=>sfits k n|None=>false end) |None=>false end|StoreByte dst _=>match Yj6 dst with Some k=>negb(sfits k 1) |None=>false end|_=>false end.
Local Opaque Yi.
End Qwh.
Module QaeU.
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
Import QT QN.
Open Scope N_scope.
Import Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import Qlo Qoa Q0h QuY.
Import alist.
Import Quw Qr0 Qow QJ QDT QCC QHa.
  Definition YdI8(f:funname):list funname:=match FLOOKUP Yi f with Some(_,(b,_))=>source_callees b|None=>[]end.
Fixpoint grow_em(n:nat)(acc:list funname):list funname:=match n with O=>acc|S n=>grow_em n(acc++List.filter(fun it=>negb(existsb(fun g=>bool_decide(g=it))acc)&&existsb(fun g=>existsb(fun h=>bool_decide(h=g))acc)(YdI8 it))(List.map fst(functions guestAst)))end.
Definition YdI9:=Eval vm_compute in grow_em 30[strlit "extend_memory";strlit "extend_memory_cost2"].
Definition nr(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))YdI9).
End QaeU.
Module QaeV.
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
Import QT QN.
Open Scope N_scope.
Import Qao Qa3 Qoa Qa6 QaO QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import Qlo Qoa Q0h QuY.
Import alist.
Import Quw Qr0 Qow QJ QDT QCC QHa QaO.
  Definition YdIA(f:funname):list funname:=match FLOOKUP Yi f with Some(_,(b,_))=>source_callees b|None=>[]end.
Fixpoint grow_st(n:nat)(acc:list funname):list funname:=match n with O=>acc|S n=>grow_st n(acc++List.filter(fun it=>negb(existsb(fun g=>bool_decide(g=it))acc)&&existsb(fun g=>existsb(fun h=>bool_decide(h=g))acc)(YdIA it))(List.map fst(functions guestAst)))end.
Definition YdIB:=Eval vm_compute in grow_st 30[strlit "stack_push";strlit "set_retdata"].
Definition ns(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))YdIB).
Definition n_key:=strlit "n".
Fixpoint keeps_n(p:prog 64):bool:=match p with|Seq a b=>framed n_key a&&keeps_n a&&keeps_n b|If _ a b=>keeps_n a&&keeps_n b|Dec k _ _ b|DecCall k _ _ _ b=>negb(bool_decide(k=n_key)) &&keeps_n b|While _ b=>framed n_key b&&keeps_n b|panLang.Call(Some(_,Some(_,(k,h))))_ _=>negb(bool_decide(k=n_key)) &&keeps_n h|_=>true end.
End QaeV.
Module QaeW.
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
Import QT QN.
Open Scope N_scope.
Import Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import Qav Qoa Q0h QuY.
Import alist.
Import Qr0 Qow QJ QDT QCC QHa Quw.
  Section AvMark.
Context(mark:prog 64->bool)(W:funname->bool).
Hypothesis Tab:forallb(fun it=>W(fst it)||excludes_site mark(fun _=>true)(fst(snd(snd it))))(functions guestAst)=true.
Local Opaque Yi.
End AvMark.
  End QaeW.
Module Qxh.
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
Import QT QN.
Open Scope N_scope.
Import QZ Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL Qaq QCI.
Import Qoa Q0h QuY.
Import alist.
Import Quw Qr0 Qow QJ QDT QCC QHa.
Import RunInv Qem QaeL QaeW.
  Definition Y2A {F}(ev rec:word 64)(s:state 64 F):= (exists mem len cap fp:word 64,Yl s ev 24=panSem.Word mem/\Yl s ev 32=panSem.Word len/\Yl s ev 40=panSem.Word cap/\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\w2n mem+w2n cap<=w2n fp/\w2n len<=w2n cap/\w2n len mod 32=0) /\ YdHN s ev rec/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec).
Definition hw(f:funname):bool:=bool_decide(f=strlit "extend_memory")||bool_decide(f=strlit "stack_push").
  Section HandlerStep.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis Code:code start=Yi.
Hypothesis LeafC:forall q u r t,reached_av hw root start q u ->is_leaf q=true ->Y2A ev rec u ->evaluate(q,u)=(r,t) ->Y2A ev rec t.
Hypothesis GlobalC:forall o f args s name h,reached_av hw root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->forall(u t:state 64 F)val,memory t=memory u ->globals t=globals u|+ (name,val) ->Y2A ev rec u ->Y2A ev rec t.
Hypothesis EmC:forall p s args b ls rt o z,reached_av hw root start p s ->YN p(strlit "extend_memory")args ->entry_call s(strlit "extend_memory")args b ls rt ->Y2A ev rec s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->Y2A ev rec z.
Hypothesis SpC:forall p s args b ls rt o z,reached_av hw root start p s ->YN p(strlit "stack_push")args ->entry_call s(strlit "stack_push")args b ls rt ->Y2A ev rec s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->Y2A ev rec z.
End HandlerStep.
  End Qxh.
Module Qvg.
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
Import QT.
Open Scope N_scope.
Import Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import Qoa Q0h QuY.
Import alist.
Import Quw Qr0 Qow QJ QCC QHa.
Import RunInv Qi7 QDT.
  Definition YdIC(ev a:word 64):Prop:=a=(ev+n2w 8)%w \/a=(ev+n2w 24)%w \/a=(ev+n2w 32)%w \/a=(ev+n2w 40)%w \/a=(ev+n2w 232)%w.
End Qvg.
Module QvZ.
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
Import QT QN Qqt.
Open Scope N_scope.
Import Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import Qaa QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import Qoa Q0h QuY.
Import alist.
Import Quw Qr0 Qow QJ Qcs Qaa QDT QCC QHa QaeT Qqt QM0 QcG Qi7 QcV.
  Lemma store_keeps {F}(s t:state 64 F)a e r c:evaluate(panLang.Store a e,s)=(r,t) -> (forall dst v,eval s a=Some(ValWord dst) ->eval s e=Some v ->misses_words c dst(flatten v)) ->memory t c=memory s c/\globals t=globals s.
Proof.
intros Run Miss;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s a)as[[[addr]| | ]|]eqn:A;try(injection Run as _<-;split;reflexivity).
destruct(eval s e)as[v|]eqn:E;[|injection Run as _<-;split;reflexivity].
destruct(mem_stores _ _ _ _)as[mem|]eqn:Put;injection Run as _<-;[|split;reflexivity].
split;[exact(YDz c addr _ _ _ _(Miss addr v eq_refl eq_refl)Put)|reflexivity].
Qed.
Example push_tail_shape:YbUe=Seq YdI4(Seq(panLang.Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 16)]) (Op asm.Add[Var Local(strlit "sp");panLang.Const(n2w 1)]))(panLang.Return(panLang.Const(n2w 0)))) /\ falls_through YdI4=true/\falls_through(panLang.Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 16)]) (Op asm.Add[Var Local(strlit "sp");panLang.Const(n2w 1)]))=true/\no_return YbUz=true/\YbV0=sp_r1.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi evaluate.
Lemma off_le(ev:word 64):YH ev ->forall o,o<280 ->w2n ev<=w2n(ev+n2w o)%w.
Proof. intros Fr o Ho;destruct(YtQ ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. Qed.
Lemma off_ne(ev:word 64):YH ev ->forall o o',o<280 ->o'<280 ->o<>o' ->(ev+n2w o)%w<>(ev+n2w o')%w.
Proof.
intros Fr o o' H1 H2 Ne Eq;destruct(YtQ ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QvZ.
Module QvX.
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
Import QN QJ.
Open Scope N_scope.
Import QN QJ.
Open Scope N_scope.
Import Qr0.
Open Scope N_scope.
  Import QfO.
  Definition YdID:mlstring:=strlit "TrapErr".
Fixpoint evm_only(allow:funname->bool)(p:prog 64):bool:=match p with|Raise e _=>bool_decide(e=evm_tag)||bool_decide(e=YdID) |Dec _ _ _ b|While _ b=>evm_only allow b|DecCall _ _ f _ b=>allow f&&evm_only allow b|Seq a b|If _ a b=>evm_only allow a&&evm_only allow b|Call c f _=>allow f&&match c with Some(_,Some(_,(_,b)))=>evm_only allow b|_=>true end|_=>true end.
Fixpoint raises_other(p:prog 64):bool:=match p with|Raise e _=>negb(bool_decide(e=evm_tag)||bool_decide(e=YdID)) |Dec _ _ _ b|While _ b|DecCall _ _ _ _ b=>raises_other b|Seq a b|If _ a b=>raises_other a||raises_other b|Call(Some(_,Some(_,(_,b))))_ _=>raises_other b|_=>false end.
Definition YdIE:list funname:=map strlit["rlp_fail"; "rlp_read_length"; "rlp_item"; "rlp_decode_fully"; "rlp_item_header"; "_rlp_validate_items_body";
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
Definition YdIF(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))YdIE).
Local Opaque evaluate Yi.
  End QvX.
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
Import QN QJ Qcs Qaf Qvn QbA Qbp.
Import QvX Quw Qaq RunInv QfO.
Open Scope N_scope.
    Definition cont_r {a}(r:option(result a)):=r=None \/r=Some Break \/r=Some Continue \/(exists v,r=Some(panSem.Return v)) \/(exists tag v,r=Some(Exception tag v) /\tag<>YdID).
Definition fam_ok {a}(r:option(result a)):=(exists v,r=Some(panSem.Return v)) \/(exists tag v,r=Some(Exception tag v) /\tag<>YdID).
Ltac ncont C:=let H:=fresh in let v:=fresh in destruct C as[H|[H|[H|[(v&H)|(tg&v&H&_)]]]];discriminate H.
Section RunInvCont.
Context {F:Type}(W:funname->bool)(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Code:code start=Yi.
Hypothesis Pmg:forall s t,memory t=memory s ->globals t=globals s ->P s ->P t.
Hypothesis Leaf:forall q u r t,reached_av W root start q u ->is_leaf q=true ->P u ->evaluate(q,u)=(r,t) ->cont_r r ->P t.
Hypothesis HTag:forall o f args s dst label key h,reached_av W root start(panLang.Call o f args)s ->o=Some(dst,Some(label,(key,h))) ->label<>YdID.
Hypothesis GlobalRet:forall o f args s name h,reached_av W root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->forall(u t:state 64 F)val,memory t=memory u ->globals t=globals u|+ (name,val) ->P u ->P t.
Hypothesis Fam:forall p s f args b ls rt o z,reached_av W root start p s ->W f=true ->YN p f args ->entry_call s f args b ls rt ->P s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->fam_ok o ->P z.
End RunInvCont.
End RunInvCont.
Module QqB.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import QaB.
Import string.
Import mlstring.
Import QN QT Qe9.
Import Ast.
Import QdL QaB Qa1 Qa1T.
Import backend_common.
Import Qax Qoa QuY QaD QaeD QZ QvK Qi7 Qbc Qaj Qp8 Qcs Qam.
Local Opaque evaluate Yi.
  Lemma YdIG {F}(s t:state 64 F)ae ve a:evaluate(panLang.Store ae ve,s)=(None,t) ->eval s ae=Some(ValWord a) -> (forall v,eval s ve=Some v ->exists w,v=ValWord w) ->globals t=globals s/\locals t=locals s/\code t=code s/\exists w,eval s ve=Some(ValWord w) /\memory t a=Word w/\forall b,b<>a ->memory t b=memory s b.
Proof.
intros E A V;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E.
destruct(eval s ve)as[v|]eqn:Ve in E;[|discriminate E];destruct(V v Ve)as(w& ->);cbn[ValWord]in E.
destruct(mem_stores _ _ _ _)as[mm|]eqn:Sm in E;[|discriminate E];injection E as<-.
cbn[globals locals code memory set_memory];split;[reflexivity|split;[reflexivity|split;[reflexivity|exists w;split;[exact Ve|split]]]].
- exact(YdHn _ _ _ _ _ Sm).
- intros b N;refine(YDz _ _ _ _ _ _ _ Sm);cbn[flatten ValWord misses_words];split;[exact N|exact Logic.I].
Qed.
Lemma YdIH {F}(s t:state 64 F)g e1 e2 rv:evaluate(Seq(If g(panLang.Return e1)panLang.Skip)(panLang.Return e2),s)=(Some(panSem.Return rv),t) ->memory t=memory s/\globals t=globals s.
Proof. intro R;destruct(Y7W s t g(panLang.Return e1)(panLang.Return e2)rv eq_refl R)as(w&_&B);destruct(bool_decide _)in B;exact(YdHq _ _ _ _ B). Qed.
Theorem YSw {F}(e t:state 64 F)ev len rv:code e=Yi ->FLOOKUP(globals e)(strlit "ev")=Some(ValWord ev) ->Yl e ev 32=panSem.Word len ->evaluate(Yh guestFn_extend_memory_cost2,e)=(Some(panSem.Return rv),t) ->memory t=memory e/\globals t=globals e.
Proof.
intros C Ev Cell Run.
assert(Rd:@read_env F(arithmetic_reader 8))by exact(Yb3 8).
assert(R1:arithmetic_reader 8(strlit "extend_memory_cost1")=true)by(vm_compute;reflexivity).
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail& ->).
rewrite C in Look.
pose proof(Rd _ R1 vs pc ls rt Look _ _ _(C:code(set_locals ls(dec_clock e))=Yi)Body)as MG1;unfold Yx in MG1;injection MG1 as M1 G1.
enough(K:memory u=memory e/\globals u=globals e)by(unfold YcU;cbn[memory globals set_locals];exact K).
lazymatch type of Tail with evaluate(_,?st)=_=>set(m1:=st)in Tail end.
assert(Mm1:memory m1=memory e)by(unfold m1;cbn[memory globals set_var set_locals];rewrite M1;reflexivity).
assert(Gm1:globals m1=globals e)by(unfold m1;cbn[memory globals set_var set_locals];rewrite G1;reflexivity).
assert(Cm1:code m1=Yi)by(unfold m1;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Body);exact C).
clearbody m1.
lazymatch type of Tail with evaluate(Seq(If ?g ?ea panLang.Skip)?lb,?st)=(_,?tt)=>destruct(Y7W st tt g ea lb rv eq_refl Tail)as(w&_&B)end.
destruct(bool_decide _)in B;[|destruct(YdHq _ _ _ _ B)as(Mu&Gu);rewrite Mu,Gu;exact(conj Mm1 Gm1)].
destruct(returned_decl _ _ _ _ _ _ _ B)as(sv&u2&Read&B2& ->).
cbn[memory globals set_locals].
assert(Ev1:FLOOKUP(globals m1)(strlit "ev")=Some(ValWord ev))by(rewrite Gm1;exact Ev).
pose proof(ev_load m1 ev 32 sv len Ev1 Read ltac:(unfold Yl;rewrite Mm1;exact Cell))as ->.
lazymatch type of B2 with evaluate(_,?st)=_=>set(en:=st)in B2 end.
assert(Ven:FLOOKUP(locals en)(strlit "saved")=Some(ValWord len))by(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Gen:globals en=globals e)by(unfold en;cbn[globals set_var set_locals];exact Gm1).
assert(Men:memory en=memory e)by(unfold en;cbn[memory set_var set_locals];exact Mm1).
assert(Cen:code en=Yi)by(unfold en;cbn[code set_var set_locals];exact Cm1).
clearbody en.
lazymatch type of B2 with evaluate(Seq ?st _,_)=_=>destruct(YaE st _ _ _ _ eq_refl B2)as(v1&First&After)end.
destruct(YdIG _ _ _ _ _ First(YdJ en(strlit "ev")ev 32 ltac:(rewrite Gen;exact Ev)) (fun v H=>Yd9G en(Op asm.Add[Var Local(strlit "saved");RField 1(Var Local(strlit "a"))])v eq_refl H))as(Gv1&Lv1&Cv1&w1&_&_&Mv1).
destruct(Ybc _ _ _ _ _ _ _ _ After)as(vs2&pc2&ls2&rt2&val2&z2&u3&Args2&Look2&Body2&Tail2& ->).
rewrite Cv1,Cen in Look2.
assert(Cv1':code v1=Yi)by(rewrite Cv1;exact Cen).
pose proof(Rd _ R1 vs2 pc2 ls2 rt2 Look2 _ _ _(Cv1':code(set_locals ls2(dec_clock v1))=Yi)Body2)as MG2;unfold Yx in MG2;injection MG2 as M2 G2.
cbn[memory globals set_locals].
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(m2:=st)in Tail2 end.
assert(Mm2:memory m2=memory v1)by(unfold m2;cbn[memory set_var set_locals];rewrite M2;reflexivity).
assert(Gm2:globals m2=globals e)by(unfold m2;cbn[globals set_var set_locals];rewrite G2;cbn[globals set_locals dec_clock set_clock];rewrite Gv1;exact Gen).
assert(Vm2:eval m2(Var Local(strlit "saved"))=Some(ValWord len)).
{ unfold m2;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[E0|_];[discriminate E0|rewrite Lv1;exact Ven]. }
clearbody m2.
lazymatch type of Tail2 with evaluate(Seq ?st _,_)=_=>destruct(YaE st _ _ _ _ eq_refl Tail2)as(v2&Second&Last)end.
destruct(YdIG _ _ _ _ _ Second(YdJ m2(strlit "ev")ev 32 ltac:(rewrite Gm2;exact Ev)) (fun v H=>ltac:(rewrite Vm2 in H;injection H as<-;exists len;reflexivity)))as(Gv2&_&_&w2&Vw2&At2&Mv2).
rewrite Vm2 in Vw2;injection Vw2 as<-.
destruct(YdIH _ _ _ _ _ _ Last)as(Mu3&Gu3).
unfold YcU;cbn[memory globals set_locals];rewrite Mu3,Gu3,Gv2,Gm2;split;[|reflexivity].
apply functional_extensionality;intro b.
destruct(decide(b=(ev+n2w 32)%w))as[->|N].
- rewrite At2;unfold Yl in Cell;rewrite Cell;reflexivity.
- rewrite(Mv2 b N),Mm2,(Mv1 b N),Men;reflexivity.
Qed.
Import QJ RunInvCont QvX QfO.
Example cost2_tags:YeY(strlit "extend_memory_cost2")=true/\YdIF(strlit "extend_memory_cost2")=true.
Proof. split;vm_compute;reflexivity. Qed.
  End QqB.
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
Import Qap Qaz QT QN Qqt QgP Qam QaY.
Open Scope N_scope.
Import QU QQ QZ QiF Qc2 Qao Qa3 QAf QFp Qoa QkN QaN QaI Qa6 QaZ QaO Qpl Qsu QmO Qa1 QaA QJ QeR QCe Qk4 Qn2 QsO QaM Qbo Qcx Qaj QcZ QFz Ql3 Qbm Qa5 Qba Qax QeA QcU QfA Qk9 Qak QtG.
Import alignment.
Import Qu7 QGm QGJ Qaf Qac QY Qar Qbu Qcl Qil Qah Qaa QgM Qju QbK Qn2 QG QbJ QJ.
Import SourceSemantics Parameters.
Import QFS Qql Quc QIi QHf QF2 Qae Qca.
Import Qa2 Qc5 Qp2 Qk6 Qcn Qbi Qbj QAs QGd QG9 QdH Qjm Qb0 Qjv QG6 Qag ProtectedGlobal Qau Qa8 Qgm QcN.
Import QJ9 QdD QEV QK8 Qhh QLE Qd7 QnC QLt Qml QAl Qab Qaj QLu Qjy Qfo QFf Qqp Qly QaM Qbo QjS QIL Qb9 Qp6 QHF Qaq QbD QCI QF6 QLg QIc QQP QiH Q4X.
Import QbH Qlo Qav Qoa Qbp Qws Qae8 Q0h QSb QuY.
Import alist.
Import Qus Qp8 Quw Qr0 Qow QJ Qcs Qaa QrI QvR QDT Qd2 QGW Qag QbA QaeA QCC QHa QlV.
Import Qav RunInv RunInvCont QvX QfO Qxh QvZ QgP Qej QeU QcQ.
  Definition YdII(p:prog 64):bool:=match p with panLang.Call(Some(_,Some(label,_)))_ _=>bool_decide(label=YdID) |_=>false end.
  Section HandlerCont.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis Code:code start=Yi.
Hypothesis HX:excludes_site YdII(fun _=>true)root=true.
Hypothesis LeafC:forall q u r t,reached_av hw root start q u ->is_leaf q=true ->Y2A ev rec u ->evaluate(q,u)=(r,t) ->cont_r r ->Y2A ev rec t.
Hypothesis GlobalC:forall o f args s name h,reached_av hw root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->forall(u t:state 64 F)val,memory t=memory u ->globals t=globals u|+ (name,val) ->Y2A ev rec u ->Y2A ev rec t.
Hypothesis EmC:forall p s args b ls rt o z,reached_av hw root start p s ->YN p(strlit "extend_memory")args ->entry_call s(strlit "extend_memory")args b ls rt ->Y2A ev rec s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->fam_ok o ->Y2A ev rec z.
Hypothesis SpC:forall p s args b ls rt o z,reached_av hw root start p s ->YN p(strlit "stack_push")args ->entry_call s(strlit "stack_push")args b ls rt ->Y2A ev rec s ->evaluate(b,set_locals ls(dec_clock s))=(o,z) ->fam_ok o ->Y2A ev rec z.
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
Import Qap Qaz QT QN Qqt QgP Qam QaY.
Open Scope N_scope.
Import QU QQ QZ QiF Qc2 Qao Qa3 QAf QFp Qoa QkN QaN QaI Qa6 QaZ QaO Qpl Qsu QmO Qa1 QaA QJ QeR QCe Qk4 Qn2 QsO QaM Qbo Qcx Qaj QcZ QFz Ql3 Qbm Qa5 Qba Qax QeA QcU QfA Qk9 Qak QtG.
Import alignment.
Import Qu7 QGm QGJ Qaf Qac QY Qar Qbu Qcl Qil Qah Qaa QgM Qju QbK Qn2 QG QbJ QJ.
Import SourceSemantics Parameters.
Import QFS Qql Quc QIi QHf QF2 Qae Qca.
Import Qa2 Qc5 Qp2 Qk6 Qcn Qbi Qbj QAs QGd QG9 QdH Qjm Qb0 Qjv QG6 Qag ProtectedGlobal Qau Qa8 Qgm QcN.
Import QJ9 QdD QEV QK8 Qhh QLE Qd7 QnC QLt Qml QAl Qab Qaj QLu Qjy Qfo QFf Qqp Qly QaM Qbo QjS QIL Qb9 Qp6 QHF Qaq QbD QCI QF6 QLg QIc QQP QiH Q4X.
Import QbH Qlo Qav Qoa Qbp Qws Qae8 Q0h QSb QuY.
Import alist.
Import Qus Qp8 Quw Qr0 Qow QJ Qcs Qaa QrI QvR QDT Qd2 QGW Qag QbA QaeA QCC QHa QlV.
Import Qav RunInv RunInvCont QvX Qxh HandlerCont QqB Qej QcQ Qxl.
  Definition hw3(f:funname):bool:=hw f||bool_decide(f=strlit "extend_memory_cost2").
Section HandlerFam3.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis Code:code start=Yi.
Hypothesis HX:excludes_site YdII(fun _=>true)root=true.
Hypothesis Fr:YH ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis LeafC:forall q u r t,reached_av hw3 root start q u ->is_leaf q=true ->Y2A ev rec u ->evaluate(q,u)=(r,t) ->cont_r r ->Y2A ev rec t.
Hypothesis GlobalC:forall o f args s name h,reached_av hw3 root start(panLang.Call o f args)s ->o=Some(Some(Global,name),h) ->forall(u t:state 64 F)val,memory t=memory u ->globals t=globals u|+ (name,val) ->Y2A ev rec u ->Y2A ev rec t.
Hypothesis SiteEm:forall p s args b ls rt,reached_av hw3 root start p s ->YN p(strlit "extend_memory")args ->entry_call s(strlit "extend_memory")args b ls rt ->Y2A ev rec s ->YdGh(set_locals ls(dec_clock s)) /\Yeq(w2n rec)(globals s).
Hypothesis SiteSp:forall p s args b ls rt,reached_av hw3 root start p s ->YN p(strlit "stack_push")args ->entry_call s(strlit "stack_push")args b ls rt ->Y2A ev rec s ->mapped s/\Yg8 s ev/\Yeq(w2n rec)(globals s).
End HandlerFam3.
End HandlerFam3.
Module QpC.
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
Import QT QN.
Open Scope N_scope.
Import Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import Qaf QG QJ.
Import SourceSemantics Parameters.
Import Qag ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI.
Import Qav Qoa Q0h QuY.
Import alist.
Import Qus Qp8 Quw Qr0 Qow QJ Qcs QrI QvR QDT Qag QbA QCC QHa.
Import Qwh QaeW RunInv RunInvCont Qxh HandlerFam3 Qvg.
  Definition pkey(k:mlstring):bool:=bool_decide(k=strlit "ev")||bool_decide(k=strlit "cur_cont")||bool_decide(k=strlit "frame_mem_ptr").
Definition YdIJ(p:prog 64):bool:=keeps_key(strlit "ev")(fun _=>false)p&&keeps_key(strlit "cur_cont")(fun _=>false)p&&keeps_key(strlit "frame_mem_ptr")(fun _=>false)p.
Definition gmark(p:prog 64):bool:=(is_leaf p&&negb(YdIJ p&&Yqn p))||match p with panLang.Call(Some(Some(Global,k),_))_ _=>pkey k|_=>false end.
Definition lmark(p:prog 64):bool:=field_mark p||smark p||gmark p.
Definition w4(f:funname):bool:=hw3 f||bool_decide(f=strlit "set_retdata").
Fixpoint callees_l(p:prog 64):list funname:=match p with panLang.Call o f _=>f::(match o with Some(_,Some(_,(_,h)))=>callees_l h|_=>[]end) |panLang.DecCall _ _ f _ b=>f::callees_l b|panLang.Seq a b|panLang.If _ a b=>callees_l a++callees_l b|panLang.While _ a|panLang.Dec _ _ _ a=>callees_l a|_=>[]end.
Definition memb(f:funname)(l:list funname):=existsb(fun g=>bool_decide(g=f))l.
Definition bad0:=Eval vm_compute in map fst(filter(fun it=>negb(w4(fst it)||excludes_site lmark(fun _=>true)(fst(snd(snd it)))))(functions guestAst)).
Definition up(d:list funname):list funname:=map fst(filter(fun it=>memb(fst it)d||(negb(w4(fst it))&&existsb(fun g=>memb g d)(callees_l(fst(snd(snd it))))))(functions guestAst)).
Definition dset:=Eval vm_compute in Nat.iter 40 up bad0.
Definition lallow(f:funname):bool:=negb(memb f dset).
  Section AvMarkA.
Context(mark:prog 64->bool)(allow W:funname->bool).
Hypothesis Tab:forallb(fun it=>W(fst it)||negb(allow(fst it))||excludes_site mark allow(fst(snd(snd it))))(functions guestAst)=true.
Lemma YdIK(fs:list(funname*(list(varname*shape)*(prog 64*shape))))f ps body sh:forallb(fun it=>W(fst it)||negb(allow(fst it))||excludes_site mark allow(fst(snd(snd it))))fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(body,sh)) ->W f=false ->allow f=true ->excludes_site mark allow body=true.
Proof.
intros T G E A;rewrite FLOOKUP_FUPDATE_LIST in G;destruct(ALOOKUP _ _)as[v|]eqn:H;[|discriminate G];injection G as ->.
apply ALOOKUP_In in H;apply List.in_rev in H;rewrite forallb_forall in T;specialize(T _ H).
cbn[fst snd]in T;rewrite E,A in T;exact T.
Qed.
Lemma YdIL f ps body sh:FLOOKUP Yi f=Some(ps,(body,sh)) ->W f=false ->allow f=true ->excludes_site mark allow body=true.
Proof. exact(YdIK(functions guestAst)f ps body sh Tab). Qed.
Local Opaque Yi.
Lemma YdIM {F}(s:state 64 F)f args b ls rt:code s=Yi ->entry_call s f args b ls rt ->W f=false ->allow f=true ->excludes_site mark allow b=true.
Proof.
intros C(vs&_&L&_)E A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YdIL f ps body sh D E A).
Qed.
Lemma YdIN {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->~YdAV W p s q u ->excludes_site mark allow p=true ->excludes_site mark allow q=true.
Proof.
intros C Step NE;destruct Step;cbn[excludes_site];intros Q;repeat rewrite andb_true_iff in Q;try solve[tauto|destruct(negb _);tauto].
- destruct(W f)eqn:Ef.
+destruct kind as[[dst[[tag[k h]]|]]|];try(exfalso;apply NE;exists f,args,ls,rt;split;[exact Ef|split;[split;reflexivity|split;[exact H|split;[reflexivity|exact Logic.I]]]]).
destruct(classic(body=h))as[->|Ne];[repeat rewrite andb_true_iff in Q;tauto|].
exfalso;apply NE;exists f,args,ls,rt;split;[exact Ef|split;[split;reflexivity|split;[exact H|split;[reflexivity|exact Ne]]]].
+assert(Af:allow f=true)by(destruct kind as[[dst[[tag[k h]]|]]|];repeat rewrite andb_true_iff in Q;tauto).
exact(YdIM s f args body ls rt C H Ef Af).
- destruct(W f)eqn:Ef.
+destruct(classic(body=q))as[->|Ne];[tauto|].
exfalso;apply NE;exists f,args,ls,rt;split;[exact Ef|split;[split;reflexivity|split;[exact H|split;[reflexivity|exact Ne]]]].
+exact(YdIM s f args body ls rt C H Ef ltac:(tauto)).
Qed.
Theorem YdIO {F} root(start:state 64 F)q u:code start=Yi ->excludes_site mark allow root=true ->reached_av W root start q u ->mark q=false.
Proof.
intros C Root R;assert(Q:excludes_site mark allow q=true).
{ induction R;[exact Root|eapply YdIN;[exact(YJ _ _ C _ _(Y7f _ _ _ _ _ R))|exact H|exact H0|exact IHR]]. }
destruct q;cbn[excludes_site]in Q;apply andb_true_iff in Q as[Q _];apply Bool.negb_true_iff;exact Q.
Qed.
End AvMarkA.
  Section LeafSitesSec.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis Code:code start=Yi.
Hypothesis Root:excludes_site lmark lallow root=true.
Hypothesis Dr:decls_good Ypa root=true.
Hypothesis Dd:decls_good YdG3 root=true.
Hypothesis Gs:Ys9 Ypa start.
Hypothesis Gd:Ys9 YdG3 start.
Hypothesis Es:YMx start.
Hypothesis Fr:YH ev.
Hypothesis ResRaw:forall de dv u dst v,reached_av hw3 root start(panLang.Store de dv)u ->Yj6 de=None ->Y2A ev rec u ->eval u de=Some(ValWord dst) ->eval u dv=Some v ->forall a,YdIC ev a ->misses_words a dst(flatten v).
Hypothesis ResByte:forall de dv u dst,reached_av hw3 root start(StoreByte de dv)u ->Y2A ev rec u ->eval u de=Some(ValWord dst) ->forall a,YdIC ev a ->a<>byte_align dst.
  End LeafSitesSec.
End QpC.
Module QHY.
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
Import QT QN QU Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC QlV Qhh QQ QJ QDT QbA Qao Qw4 Qow Qd2 Qr0 QrI Qus QGW Qo6 QcQ Ql7 Qch QmR Qav QDy QHX QIj QHa QfO QL4.
Import Parameters.
Import alignment.
  Definition YdIP:exp 64:=panLang.Cmp Lower(panLang.Const(n2w 1024))(panLang.Load One(increment(strlit "cm")(n2w 128))).
Definition YdIQ:prog 64:=panLang.Call(Some(None,None))(strlit "frame_open")[Var Local(strlit "cm");Var Local(strlit "kind")].
Example start_child_exn_shape:Yh guestFn_start_child=Dec(strlit "csnap")One(panLang.Const(n2w 0))(Seq YgM(Seq(If YdIP(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip) (Seq panLang.Skip(Seq YdIQ Ynz)))).
Proof. vm_compute;reflexivity. Qed.
Lemma YLj {F} a b(s t:state 64 F)r:evaluate(Seq a b,s)=(r,t) -> (exists r',r=Some r' /\evaluate(a,s)=(Some r',t)) \/exists u,evaluate(a,s)=(None,u) /\evaluate(b,u)=(r,t).
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate;destruct(evaluate(a,s))as[[r'|]u]eqn:A;intros E.
- injection E as<- <-;left;exists r';auto.
- right;exists u;auto.
Qed.
Lemma YdIR {F} g eid x(u t:state 64 F)r:evaluate(If g(Raise eid x)panLang.Skip,u)=(r,t) ->memory t=memory u/\globals t=globals u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];repeat match goal with|-context[match ?y with _=>_ end]=>destruct y end;try(rewrite evaluate_eqn;cbn[evaluate_body]);repeat match goal with|-context[match ?y with _=>_ end]=>destruct y end;intros E;injection E as _<-;split;reflexivity.
Qed.
Import Qm4 Qo6 Ql7 QmR.
Theorem marked_start_child_evm_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:YdA7 Rr fs_ok)root(start s t:state 64 F)x base oev ocont rec0 ev0:code start=Yi ->Yqn root=true ->decls_good Ypa root=true ->Ys9 Ypa start ->YMx start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yh guestFn_start_child)s ->mapped s ->Yxb s base oev ocont rec0 ev0 ->Yeq(w2n rec0)(globals s) -> (forall p w rec,Rr p w ->YZJ p=true ->excludes_site YEi neutral p=true ->check_live false p=true ->Yq8 p ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->Yeq(w2n rec)(globals w) ->Y8Q p w) ->evaluate(Yh guestFn_start_child,s)=(Some(Exception evm_tag x),t) ->Yxb t base oev ocont rec0 ev0/\Yeq(w2n rec0)(globals t).
Proof.
intros C0 Qr Dr Gs Es Sub R0 Map Placed Order ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct start_child_fragments as(Fp&Dp&Xp&Lp&_).
destruct frame_start_fragment as(_&_&_&Xmp).
assert(GlR:forall p w,reached root start p w ->Ys9 Ypa w)by(intros p w P;exact(proj1(YcMW Ypa guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YMx w).
{ intros p w P;destruct Es as(y&Gy&Sy);destruct(Yd9e root start p w _ _ P Gy)as(z&Gz&Sz);exists z;split;[exact Gz|congruence]. }
rewrite start_child_exn_shape in E,R,R0.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ s))as[o u]eqn:B;injection E as -> <-.
set(s0:=set_locals(locals s|+ (strlit "csnap",ValWord(n2w 0)))s)in B.
assert(Rs0:reached root start(Seq YgM(Seq(If YdIP(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip) (Seq panLang.Skip(Seq YdIQ Ynz))))s0)by(eapply reached_child;[exact R|exact(dec_run(strlit "csnap")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
assert(Rp:reached root start YgM s0)by(eapply reached_child;[exact Rs0|apply seq_left_run]).
assert(RrS0:Rr(Seq YgM(Seq(If YdIP(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip) (Seq panLang.Skip(Seq YdIQ Ynz))))s0)by(eapply Cl;[exact R0|exact(dec_run(strlit "csnap")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)|intros;discriminate|intros;discriminate]).
assert(RrP:Rr YgM s0)by(eapply Cl;[exact RrS0|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(P0:Yxb s0 base oev ocont rec0 ev0)by exact(YK8 s s0 _ _ _ _ _ eq_refl eq_refl Placed).
assert(C1:code s0=Yi)by exact C.
assert(Inv:forall u r,evaluate(YgM,s0)=(r,u) ->Yb2a r ->Yxb u base oev ocont rec0 ev0/\Yeq(w2n rec0)(globals u)).
{ intros u1 r A Hr;split;[exact(proj1(YdA4 YgM s0 s0 u1 YgM r base oev ocont rec0 ev0 C1(Y4r root start _ _ C0 Qr Rp)(reached_root _ _)Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0(ResF YgM s0 rec0 RrP Fp Xp Lp YdAC(proj1(proj2 P0))Order)A))|].
exact(Y08 YgM s0 u1(w2n rec0)r C1 Xp Lp YdAC Order A Hr). }
assert(Fin:Yxb u base oev ocont rec0 ev0/\Yeq(w2n rec0)(globals u)).
{ destruct(YLj _ _ _ _ _ B)as[(r' &Er&A)|(u1&A&B2)].
- injection Er as<-;exact(Inv u _ A I).
- destruct(Inv u1 None A I)as(P1&O1).
destruct(YLj _ _ _ _ _ B2)as[(r' &_&G)|(u2&G&B3)].
+destruct(YdIR _ _ _ _ _ _ G)as(Mg&Gg).
split;[exact(YK8 u1 u _ _ _ _ _ Mg Gg P1)|unfold Yeq in*;rewrite Gg;exact O1].
+exfalso;destruct(YdIR _ _ _ _ _ _ G)as(Mg&Gg).
assert(Cu2:code u2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ G),(evaluate_code_invariant _ _ _ _ A);exact C1).
destruct(YLj _ _ _ _ _ B3)as[(r' &_&Sk)|(u3&Sk&B4)].
*rewrite evaluate_eqn in Sk;discriminate Sk.
*rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(YLj _ _ _ _ _ B4)as[(r' &Eq&Op)|(u4&Op&Af)].
-- injection Eq as<-.
exact(Yj1(YdIQ,u2)Cu2 ltac:(vm_compute;reflexivity)_ _ Op x eq_refl).
-- assert(Cu4:code u4=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Op);exact Cu2).
exact(YdAO u4 u x Cu4 Af). }
destruct Fin as(Pu&Ou);split;[refine(YK8 u _ _ _ _ _ _ _ _ Pu);reflexivity|exact Ou].
Qed.
End QHY.
Module Qv0.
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
Import QT QN Qj4 QbL.
Open Scope N_scope.
Import QsC Qag QJ Qaf Qcs QDT QY Qao Qw4 Qow Qd2 Qr0 QGW Qo6 QcQ Ql7 QmR Qav QDy QHX QHa Qaq.
Import Parameters.
Import alignment.
Import LowCells Qcs Qav.
Import list.
Import alist.
Open Scope N_scope.
  Import Quw Qo6 Ql7 QiP QcQ QmR Qav Qd2 QY QHX QDy Qow QGW Qag.
Open Scope N_scope.
  Theorem YdIS {F} root(en s:state 64 F)cap(obs:prog 64->bool)p:forallb(YaF obs YmW)(functions guestAst)=true ->code en=Yi ->excludes_site YEi neutral root=true ->check_live false root=true ->Yq8 root ->Yeq cap(globals en) ->reached root en p s ->obs p=true ->Yeq cap(globals s).
Proof.
intros Tab C Ex Lv Sf Init Path Mark.
assert(Prior:Yd9p root en cap 0).
{ intros st sh tail Visit _;exact(Yd9w root en st cap _ C Ex Lv Sf Init Visit ltac:(cbn[Yd9l];apply bool_decide_spec;reflexivity)). }
assert(Track:(Yq8 p/\Yeq cap(globals s)) \/excludes_site obs YmW p=true).
{ clear Mark;induction Path.
- left;split;[exact Sf|exact Init].
- pose proof(YJ _ _ C _ _ Path)as Cs.
destruct IHPath as[(Safe&Range)|Closed].
+destruct(YbLt _ _ _ _ H Cs Safe)as[Child|Writer].
*left;split;[exact Child|exact(Yd9t root en C Ex Lv cap 0 Prior _ _ _ _ Path Safe Range H(N.le_0_l _))].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(YeP obs YmW Tab _ _ _ _ _ _ Cs Enter(YbLv f In)).
+right;exact(YAN obs YmW Tab _ _ _ _ Cs H Closed). }
destruct Track as[(_&V)|X];[exact V|].
pose proof(YaU _ _ Tab p s p s(YJ _ _ C _ _ Path)X(reached_root _ _));congruence.
Qed.
  Theorem YdIT {F} W(p:prog 64)(st:state 64 F)f args pc ls rt rec:code st=Yi ->(forall g,W g=true ->neutral g=true) ->forallb(YaF(w_call W)YmW)(functions guestAst)=true ->neutral f=true ->YN p f args ->entry_call st f args pc ls rt ->excludes_site YEi neutral p=true ->check_live false p=true ->Yq8 p ->FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->Yeq(w2n rec)(globals st) ->YdAd W pc(set_locals ls(dec_clock st)) -> (forall p' s' g args' q ls' rt',reached_av W pc(set_locals ls(dec_clock st))p' s' ->W g=true ->YN p' g args' ->entry_call s' g args' q ls' rt' ->forall ev c,FLOOKUP(globals s')(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s')(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->Yeq(w2n rec)(globals s') ->YLT rec ev c ->Yft q(set_locals ls'(dec_clock s'))c) ->Y8Q pc(set_locals ls(dec_clock st)).
Proof.
intros C Wn Tab N Here Entry Xc Lc Sf Cc O ResAv Sum.
assert(Ce:code(set_locals ls(dec_clock st))=Yi)by exact C.
assert(Edge:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
apply(YdAe W pc _ Ce Wn ResAv).
intros p' s' g args' q ls' rt' Ap Wg Here' Entry' rec' ev c Ev Cc' Fr B Mc.
pose proof(Y7f W _ _ _ _ Ap)as R'.
destruct(YcML st f args pc ls rt _ s' C N Entry R')as(_&Gc).
rewrite Gc,Cc in Cc';injection Cc' as<-.
assert(Path:reached p st p' s')by exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)Edge)R').
assert(Mark:w_call W p'=true).
{ destruct p';cbn[YN]in Here';try contradiction;destruct Here' as[->_];exact Wg. }
pose proof(YdIS p st s'(w2n rec)(w_call W)p' Tab C Xc Lc Sf O Path Mark)as O'.
exact(Sum p' s' g args' q ls' rt' Ap Wg Here' Entry' ev c Ev(eq_trans Gc Cc)Fr B O' Mc).
Qed.
  Definition YdIU {F} W root(start:state 64 F):=forall p s g args q ls rt,reached_av W root start p s ->W g=true ->YN p g args ->entry_call s g args q ls rt ->forall rec ev c,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->Yeq(w2n rec)(globals s) ->YLT rec ev c ->Yft q(set_locals ls(dec_clock s))c.
Section Points.
Context {F:Type}(W:funname->bool)(root:prog 64)(start:state 64 F).
Hypothesis C0:code start=Yi.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Tab:forallb(YaF(w_call W)YmW)(functions guestAst)=true.
Hypothesis ResA:YdAd W root start.
Hypothesis Sum:YdIU W root start.
  Theorem YdIV p s rec:reached_av W root start p s ->YZJ p=true ->excludes_site YEi neutral p=true ->check_live false p=true ->Yq8 p ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yeq(w2n rec)(globals s) ->Y8Q p s.
Proof.
intros Ap Fn Xs Lv Sf Cc O.
pose proof(YJ _ _ C0 _ _(Y7f _ _ _ _ _ Ap))as Cs.
destruct neutral_frame_globals as(_&Gcc);unfold YZJ in Fn;apply Bool.andb_true_iff in Fn as(_&Kcc).
apply(YdAe W p s Cs Wn(YdAg W root start p s ResA Ap)).
intros p' s' g args' q ls' rt' Ap' Wg Here' Entry' rec' ev c Ev Cc' Fr B Mc.
pose proof(Y7f _ _ _ _ _ Ap')as R'.
assert(Cs':FLOOKUP(globals s')(strlit "cur_cont")=Some(ValWord rec)).
{ rewrite(proj2(Yai(strlit "cur_cont")neutral Gcc p s p' s' Cs Kcc R'));exact Cc. }
rewrite Cs' in Cc';injection Cc' as<-.
assert(Mark:w_call W p'=true)by(destruct p';cbn[YN]in Here';try contradiction;destruct Here' as[->_];exact Wg).
exact(Sum p' s' g args' q ls' rt'(YdAf W root start p s p' s' Ap Ap')Wg Here' Entry' rec ev c Ev Cs' Fr B(YdIS p s s'(w2n rec)(w_call W)p' Tab Cs Xs Lv Sf O R' Mark)Mc).
Qed.
    Theorem YdIW p st f args pc ls rt rec:reached_av W root start p st ->W f=true ->YN p f args ->entry_call st f args pc ls rt ->FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->Yeq(w2n rec)(globals st) ->Y8Q pc(set_locals ls(dec_clock st)).
Proof.
intros Ap Wf Here Entry Cc O.
pose proof(YJ _ _ C0 _ _(Y7f _ _ _ _ _ Ap))as Cs.
pose proof(Wn f Wf)as N.
assert(S:forall rec' ev c,FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec') ->FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev) ->YH ev ->w2n rec'+104<=w2n ev ->YLT rec' ev c ->Yft pc(set_locals ls(dec_clock st))c).
{ intros rec' ev c Cc' Ev Fr B Mc;rewrite Cc in Cc';injection Cc' as<-.
exact(Sum p st f args pc ls rt Ap Wf Here Entry rec ev c Ev Cc Fr B O Mc). }
split.
- intros dst_e val_e u dst v rec' ev R _ _ Ev Cc' Fr B D V a Ma.
destruct(YcML st f args pc ls rt _ u Cs N Entry R)as(Ge&Gc);rewrite Gc in Cc';rewrite Ge in Ev.
exact(proj1(S rec' ev a Cc' Ev Fr B Ma)_ _ _ _ _ R D V).
- intros dst_e val_e u dst rec' ev R Ev Cc' Fr B D a Ma.
destruct(YcML st f args pc ls rt _ u Cs N Entry R)as(Ge&Gc);rewrite Gc in Cc';rewrite Ge in Ev.
exact(proj2(S rec' ev a Cc' Ev Fr B Ma)_ _ _ _ R D).
Qed.
End Points.
End Qv0.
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
Import Qap Qaz QT QN Qqt QgP Qam QaY.
Open Scope N_scope.
Import QU QQ QZ QiF Qc2 Qao Qa3 QAf QFp Qoa QkN QaN QaI Qa6 QaZ QaO Qpl Qsu QmO Qa1 QaA QJ QeR QCe Qk4 Qn2 QsO QaM Qbo Qcx Qaj QcZ QFz Ql3 Qbm Qa5 Qba Qax QeA QcU QfA Qk9 Qak QtG.
Import alignment.
Import Qu7 QGm QGJ Qaf Qac QY Qar Qbu Qcl Qil Qah Qaa QgM Qju QbK Qn2 QG QbJ QJ.
Import SourceSemantics Parameters.
Import QFS Qql Quc QIi QHf QF2 Qae Qca.
Import Qa2 Qc5 Qp2 Qk6 Qcn Qbi Qbj QAs QGd QG9 QdH Qjm Qb0 Qjv QG6 Qag ProtectedGlobal Qau Qa8 Qgm QcN.
Import QJ9 QdD QEV QK8 Qhh QLE Qd7 QnC QLt Qml QAl Qab Qaj QLu Qjy Qfo QFf Qqp Qly QaM Qbo QjS QIL Qb9 Qp6 QHF Qaq QbD QCI QF6 QLg QIc QQP QiH Q4X.
Import QbH Qlo Qav Qoa Qbp Qws Qae8 Q0h QSb QuY.
Import alist.
Import Qus Qp8 Quw Qr0 Qow QJ Qcs Qaa QrI QvR QDT QGW Qag QbA QaeA QCC QHa QlV Qwd Qxl QpC Qv0 QcQ QiP Ql7 QmR Qo6 Qd2.
  Definition YdIX(f:funname):bool:=negb(bool_decide(f=strlit "extend_memory")).
Definition cm_w2(f:funname):bool:=memb f YdGQ.
Example em_mark_table:forallb(fun it=>cm_w2(fst it)||negb(YdIX(fst it))||excludes_site YRC YdIX(fst(snd(snd it))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yso f l:memb f l=true ->In f l.
Proof. induction l as[|g l IH];cbn;[discriminate|intros H;apply orb_true_iff in H as[H|H];[apply bool_decide_spec in H;left;exact H|right;exact(IH H)]]. Qed.
Theorem YdIY {F} root(start e:state 64 F):code start=Yi ->excludes_site YRC YdIX root=true ->reached root start Ydc e ->YdGh e.
Proof.
intros C X R;destruct(YdAa cm_w2 root start _ _ R)as[A|(body&e0&Fc&In)].
- exfalso;pose proof(YdIO YRC YdIX cm_w2 em_mark_table root start _ _ C X A)as M.
assert(Mk:YRC Ydc=true)by reflexivity;congruence.
- destruct Fc as(p&s&f&args&ls&rt&Ap&Wf&Here&Entry& ->).
pose proof(YJ _ _ C _ _(Y7f _ _ _ _ _ Ap))as Cs.
pose proof Entry as(vs&_&L&_);unfold lookup_code in L;rewrite Cs in L.
destruct(FLOOKUP Yi f)as[[ps[b sh]]|]eqn:Fn;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YdGn f ps b sh _ e(Yso f YdGQ Wf)Fn(Cs:code(set_locals ls(dec_clock s))=Yi)In).
Qed.
End SiteEm.
Module Qxd.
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
Import Qbs QQ ProtectedGlobal.
Import Qaq QeU.
Import Quw PlacedSites Qxh QcQ Qa6 RunInvCont SiteEm Qi7 Qav Qws.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition pcomp {F}(ev rec:word 64)(x:state 64 F):=placed_at ev x/\Y2A ev rec x/\Yeq(w2n rec)(globals x).
Definition bnd2(f:funname):bool:=YcP f||bool_decide(f=strlit "extend_memory")||bool_decide(f=strlit "extend_memory_cost2").
Lemma YdIZ {F} site f args(x:state 64 F)p ls rt:YN site f args ->entry_call x f args p ls rt ->child_run site x p(set_locals ls(dec_clock x)).
Proof.
intros Here Enter;destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)].
Qed.
Section CompWriters.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site YRC YdIX root=true.
End CompWriters.
  End Qxd.
Module Qvq.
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
Import Qbs QQ ProtectedGlobal Qcs.
Import Qaq.
Import Quw PlacedSites Qvg Qa6 Qxd RunInvCont Qi7 Qav Qws.
Import QpC SiteEm.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YdIa:=map strlit["alloc";"memcpy";"u256_to_be32";"heap_release";"to_address_masked";"warm_after_charge";"keccak256";"buffer_read";
"stack_swap_positions";"warm_storage_key";"is_warm_storage_key";"charge_state_gas";"htab_set";"st_be64";"st_be32";"u256_div";"u256_sdiv";
"u256_mod";"u256_smod";"u256_addmod";"u256_mulmod";"log_append";"get_transient_storage";"set_transient_storage";"track_ancestor_access";
"calculate_blob_gas_price";"warm_address";"emit_transfer_log";"get_code";"acct_empty";"set_retdata";"credit_state_gas_refund";"acct_copy";
"modify_state_commit";"rlp_encode_bytes";"rlp_encode_word";"rlp_encode_list_header";"compute_contract_address";"compute_create2_contract_address"].
Definition hk(f:funname):bool:=memb f YdIa.
Definition hcell(ev a:word 64):Prop:=YdIC ev a \/a=(ev+n2w 16)%w.
Section HeapWriters.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site YRC YdIX root=true.
Hypothesis HeapRes:forall site f args(x:state 64 F)p ls rt,hk f=true ->YN site f args ->reached root start site x ->pcomp ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->Yft p(set_locals ls(dec_clock x))a.
End HeapWriters.
End Qvq.
Module Qwl.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qcs.
Import QZ Qaq.
Import Quw PlacedSites Qxh QcQ Qa6 Qxd RunInvCont Qi7 Qav Qws.
Import QpC SiteEm Qvq.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition YdIb {F}(x:state 64 F)(ev:word 64):=exists base sp cap fp,Yl x ev 8=panSem.Word base/\Yl x ev 16=panSem.Word sp/\Yl x ev 232=panSem.Word cap/\ w2n sp<=w2n cap/\0<w2n cap<=1024/\scratchStart<=w2n base/\w2n base+32*w2n cap<=w2n ev/\ FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) /\scratchStart<=w2n fp.
Definition pcore {F}(ev rec:word 64)(x:state 64 F):=YF x ev/\Y2A ev rec x/\YdIb x ev.
Definition YdIc:=map strlit["get_account";"get_storage";"ext_code_of";"is_account_alive";"account_deployable";"increment_nonce";
"calculate_delegation_cost";"get_account_optional";"get_storage_original";"set_storage";"move_ether";"account_has_storage"].
Definition hk4(f:funname):bool:=hk f||memb f YdIc.
Definition bnd4(f:funname):bool:=bnd2 f||hk4 f.
Section CoreWriters.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Fr:YH ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site YRC YdIX root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->YN site f args ->reached root start site x ->Yeq(w2n rec)(globals x).
Hypothesis HeapRes4:forall site f args(x:state 64 F)p ls rt,hk4 f=true ->YN site f args ->reached root start site x ->pcore ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->Yft p(set_locals ls(dec_clock x))a.
End CoreWriters.
End Qwl.
Module Qwm.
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
Import Qbc Quw.
Import PlacedSites HandlerFam3 QpC SiteEm.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition ROj(j:nat)(p:prog 64):bool:=arithmetic_read_only(arithmetic_reader j)p.
Lemma reader_entry {F}(i:nat)f(s:state 64 F)args body ls rt:code s=Yi ->entry_call s f args body ls rt ->arithmetic_reader(S i)f=true ->ROj i body=true.
Proof.
intros C(vs&_&L&_)Q;cbn[arithmetic_reader]in Q.
destruct(FLOOKUP Yi f)as[[args0[b rt0]]|]eqn:D in Q;[|discriminate Q].
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exact Q.
Qed.
  End Qwm.
Module Qwb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qaj QbD Qbj Qaq Qac Qaf Qak QfX Qdu QdO QfR Qbc Quw Qmi.
  Definition checked2(SLp:prog 64->bool)(allow:funname->bool):=Ye8(fun q=>RO q||SLp q)(YF0 allow).
Fixpoint effect_function2(SLp:prog 64->bool)(boundary:funname->bool)(fuel:nat)(f:funname):bool:=if boundary f then true else match fuel with O=>false|S n=>match FLOOKUP Yi f with Some(_,(body,_))=>checked2 SLp(effect_function2 SLp boundary n)body|None=>false end end.
Local Opaque arithmetic_reader Yi guestAst evaluate.
Section YdId.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable boundary:funname->bool.
Hypothesis writers:forall site f args,boundary f=true ->YN site f args ->YcR root start P site f args.
Hypothesis M:mapped start.
Variable SLp:prog 64->bool.
Hypothesis SLP:forall p,SLp p=true ->Yej root start P p.
Hypothesis SLnc:forall p(s:state 64 F)q u,SLp p=true ->~child_run p s q u.
Lemma YdIe p:RO p||SLp p=true ->Yej root start(Lift start P)p.
Proof using Type*.
intros Lf x r t At L E Flow;apply orb_true_iff in Lf as[Ro|Sl].
- apply(Y1S start P x t);[exact(YdD _(Yb3 5)p Ro x t r(YJ _ _(proj1 M)_ _ At)E)|exact L].
- pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Px:P x)by(apply(YdAj start P transfer);[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(SLP p Sl x r t At Px E Flow)as Pt.
exists t;split;[exact Pt|];pose proof(YI _ _ _ _ E Mx)as Mt.
split;[rewrite(proj2 Mt),(proj2 M);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]].
Qed.
Lemma inv2 n:forall site f args,YF0(effect_function2 SLp boundary n)f=true ->YN site f args ->YcR root start(Lift start P)site f args.
Proof using Type*.
induction n as[|m IH];intros site f args Allowed Here x b ls rt r t At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx;apply orb_true_iff in Allowed as[Read|Write].
1,3:destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look;apply(Y1S start P x t);[exact(Yb3 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
all:destruct(boundary f)eqn:Bf.
1,3:assert(Px:P x)by(apply(YdAj start P transfer);[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]);pose proof(writers site f args Bf Here x b ls rt r t At Px Enter E Flow)as Pt;exists t;split;[exact Pt|];pose proof(YI _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt;split;[rewrite(proj2 Mt),(proj2 M);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]].
- cbn[effect_function2]in Write;rewrite Bf in Write;discriminate Write.
- cbn[effect_function2]in Write;rewrite Bf in Write.
destruct(FLOOKUP Yi f)as[[params[body sh]]|]eqn:Fn in Write;[|discriminate Write].
pose proof Enter as(vs&_&Lk&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Lk)as ->.
assert(Inside:reached root start body(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact At|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Enter)|exact(bound_run _ _ _ _ _ _ _ _ _ Enter)]. }
refine(YzA root start(Lift start P)(Y1S start P)_ _ YdIe IH body Write _ r t Inside(Y1S start P x _ eq_refl L)E _).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
Lemma YdIf n p:checked2 SLp(effect_function2 SLp boundary n)p=true ->Yej root start(Lift start P)p.
Proof using Type*. intro Check;exact(YzA root start(Lift start P)(Y1S start P)_ _ YdIe(inv2 n)p Check). Qed.
Definition ck2(n:nat)(q:prog 64):=checked2 SLp(effect_function2 SLp boundary n)q=true \/RO q=true.
Lemma YdIg n p(s:state 64 F)q u:checked2 SLp(effect_function2 SLp boundary n)p=true ->RO p=false ->SLp p=false ->child_run p s q u -> ~YdAV(eff_B boundary)p s q u ->reached root start p s ->Lift start P s ->(exists m,ck2 m q) /\Lift start P u.
Proof using Type*.
intros Ck Ro Sl Edge NE At L;pose proof Ck as Ck0.
pose proof(path_mapped _ _ _ _ M At)as Ms.
unfold checked2 in Ck;destruct Edge;cbn[Ye8]in Ck;rewrite Ro,Sl in Ck;cbn[orb]in Ck;repeat rewrite andb_true_iff in Ck.
- split;[exists n;left;exact Ck|exact(Y1S start P _ _ eq_refl L)].
- split;[exists n;left;tauto|exact L].
- split;[exists n;left;tauto|].
lazymatch type of H with evaluate(?a,_)=_=>exact(YdIf n a(proj1 Ck)s None u(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))L H Logic.I)end.
- split;[exists n;left;destruct(negb _);tauto|exact L].
- destruct kind as[[dst[h|]]|];cbv beta iota in Ck;(lazymatch type of Ck with false=true=>discriminate Ck|_=>idtac end);apply andb_true_iff in Ck as(_&Wo).
unfold YF0 in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(YdAn boundary(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact Logic.I]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(YdAn boundary(Some(dst,None))f args s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact Logic.I]. }
destruct n as[|m];cbn[effect_function2]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP Yi f)as[[ps[bd sh]]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs&_&Lk&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(Y1S start P _ _ eq_refl L)].
- destruct(classic(body=q))as[->|N];[split;[exists n;left;tauto|exact(Y1S start P _ _ eq_refl L)]|].
destruct Ck as(Wo&_);unfold YF0 in Wo;apply orb_true_iff in Wo as[Rd|Wr].
{ exfalso;apply NE;apply(YdAo boundary key sh f args q s body ls rt);[unfold eff_B;rewrite Rd;apply orb_true_r|exact H|exact N]. }
destruct(boundary f)eqn:Bf.
{ exfalso;apply NE;apply(YdAo boundary key sh f args q s body ls rt);[unfold eff_B;rewrite Bf;reflexivity|exact H|exact N]. }
destruct n as[|m];cbn[effect_function2]in Wr;rewrite Bf in Wr;cbv beta iota in Wr;[discriminate Wr|].
destruct(FLOOKUP Yi f)as[[ps[bd sh']]|]eqn:Fn in Wr;[|discriminate Wr].
pose proof H as(vs&_&Lk&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Ms)Fn Lk)as ->.
split;[exists m;left;exact Wr|exact(Y1S start P _ _ eq_refl L)].
- split;[exists n;left;tauto|exact(Y1S start P _ _ eq_refl L)].
- split;[exists n;left;exact Ck0|].
pose proof(YfF p(proj1 Ck)_ _ _ H2)as Ord.
destruct H3 as[-> | ->];[|contradiction Ord].
exact(YdIf n p(proj2 Ck)(dec_clock s)None u(reached_child _ _ _ _ _ _ At(while_body_run _ _ _ _ H H0 H1))(Y1S start P _ _ eq_refl L)H2 Logic.I).
- discriminate Ck.
- split;[exists n;left;tauto|].
exact(Y1S start P u _ eq_refl(inv2 n(DecCall key sh f args q)f args(proj1 Ck)(conj eq_refl eq_refl)s body ls rt _ u At L H H0 Logic.I)).
Qed.
Theorem YdId q(x:state 64 F):(exists n,ck2 n root) ->P start ->reached_av(eff_B boundary)root start q x ->Lift start P x/\exists n,ck2 n q.
Proof using Type*.
intros Ck0 Ps R;induction R as[|p s q u R IH Edge NE].
- split;[exact(YdAk start P Ps)|exact Ck0].
- destruct IH as(L&n&Ck).
pose proof(Y7f _ _ _ _ _ R)as At;pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(RO p)eqn:Ro.
+destruct(YdAp root start P transfer boundary writers M p s q u Ro Edge NE C L)as(Rq&Lu);split;[exact Lu|exists n;right;exact Rq].
+destruct Ck as[Ck|Ck];[|congruence].
destruct(SLp p)eqn:Sl;[exfalso;exact(SLnc p s q u Sl Edge)|].
destruct(YdIg n p s q u Ck Ro Sl Edge NE At L)as(Cq&Lu);split;[exact Lu|exact Cq].
Qed.
Corollary effect_sites2_P q(x:state 64 F):(exists n,ck2 n root) ->P start ->reached_av(eff_B boundary)root start q x ->P x.
Proof using Type*.
intros Ck0 Ps R;pose proof(Y7f _ _ _ _ _ R)as At;pose proof(path_mapped _ _ _ _ M At)as Mx.
apply(YdAj start P transfer);[rewrite(proj2 Mx),(proj2 M);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact(proj1(YdId q x Ck0 Ps R))].
Qed.
End YdId.
End Qwb.
Module CoreSites2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb9 Qa2 QbA Qbd Qeo QkW QaP Qao Qaa QZ QaG QlI Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QaC Qdl Qbs QQ ProtectedGlobal Qcs Qae Qad QY.
Import Qds Qhy Qam QmL QmY QdM QZ Qaa Qjh Qff QfX Qak QbD Qaq Qbj Qa9 QaU Qac Qh0 Qft Qaf QeU Qf6 QbK QaF Qn4 Qaz Qap Qbn Qaj Qmn Qej.
Import Qbc Qxh QvZ QgP Qe7 QlM Qnb QmZ Qb9 QbA Qa2 Qk1 Qmr Qty QcQ Qa6 Qc2 Qbm Qxd RunInvCont QvX QfO QqB Qv7 Qwa Qwd Qxl QiH QvK Qws.
Import QpC SiteEm Qvq Qwl Qv0 QiP Ql7 QmR Qo6 Qav Qd2 Qwm PlacedSites Qmi Qr0 HandlerFam3 Quw Qwb Qi7 Qag Qvg.
Import alignment.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition SL(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>true|Assign Global k _=>negb(pkey k) |_=>false end.
Section CoreSites2.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis StoreRes:forall de dv(s:state 64 F)dst v,reached root start(panLang.Store de dv)s ->pcore ev rec s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,hcell ev a ->misses_words a dst(flatten v).
Hypothesis ByteRes:forall de dv(s:state 64 F)dst,reached root start(StoreByte de dv)s ->pcore ev rec s ->eval s de=Some(ValWord dst) ->forall a,hcell ev a ->a<>byte_align dst.
Hypothesis Fr:YH ev.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site YRC YdIX root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->YN site f args ->reached root start site x ->Yeq(w2n rec)(globals x).
Hypothesis HeapRes4:forall site f args(x:state 64 F)p ls rt,hk4 f=true ->YN site f args ->reached root start site x ->pcore ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->Yft p(set_locals ls(dec_clock x))a.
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
Import QT QN QU Qb9 Qa2 QbA Qbd Qeo QkW QaP Qao Qaa QZ QaG QlI Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QaC Qdl Qbs QQ ProtectedGlobal Qcs Qae Qad QY.
Import Qds Qhy Qam QmL QmY QdM QZ Qaa Qjh Qff QfX Qak QbD Qaq Qbj Qa9 QaU Qac Qh0 Qft Qaf QeU Qf6 QbK QaF Qn4 Qaz Qap Qbn Qaj Qmn Qej.
Import Qbc Qxh QvZ QgP Qe7 QlM Qnb QmZ Qb9 QbA Qa2 Qk1 Qmr Qty QcQ Qa6 Qc2 Qbm Qxd RunInvCont QvX QfO QqB Qv7 Qwa Qwd Qxl QiH QvK Qws.
Import QpC SiteEm Qvq Qwl Qv0 QiP Ql7 QmR Qo6 Qav Qd2 Qwm PlacedSites Qmi Qr0 HandlerFam3 Quw Qwb Qi7 Qag Qvg CoreSites2 QvR Qwh Qp8 Qus QrI Qow.
Import alignment.
Import lemmas.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YdIh(ev a:word 64):hcell ev a ->exists j,a=(ev+n2w j)%w/\(j=8 \/j=16 \/j=24 \/j=32 \/j=40 \/j=232).
Proof.
intros[[->|[->|[->|[-> | ->]]]]| ->];[exists 8|exists 24|exists 32|exists 40|exists 232|exists 16];split;try reflexivity;tauto.
Qed.
Lemma YdIi(ev:word 64)j k ws:YH ev ->(j=8 \/j=16 \/j=24 \/j=32 \/j=40 \/j=232) -> (k+8*N.of_nat(length ws)<=8 \/(48<=k/\k+8*N.of_nat(length ws)<=232) \/(240<=k/\k+8*N.of_nat(length ws)<=280)) ->misses_words(ev+n2w j)%w(ev+n2w k)%w ws.
Proof.
intros R J;destruct(YtQ ev R)as(Hi&Lo);change scratchEnd with 2965299200 in Hi.
revert k;induction ws as[|w ws IH];intros k Fit;[exact I|].
cbn[misses_words length]in*;split.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- assert(Step:(ev+n2w k+byte.bytes_in_word)%w=(ev+n2w(k+8))%w).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);rewrite<-WORD_ADD_ASSOC,word_add_n2w;reflexivity. }
rewrite Step;apply IH;lia.
Qed.
Section CoreSites3.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Dr:decls_good Ypa root=true.
Hypothesis Dd:decls_good YdG3 root=true.
Hypothesis Gs:Ys9 Ypa start.
Hypothesis Gd:Ys9 YdG3 start.
Hypothesis Es:YMx start.
Hypothesis Fr:YH ev.
Hypothesis RawRes:forall de dv(s:state 64 F)dst v,reached root start(panLang.Store de dv)s ->Yj6 de=None ->pcore ev rec s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,hcell ev a ->misses_words a dst(flatten v).
Hypothesis ByteRes:forall de dv(s:state 64 F)dst,reached root start(StoreByte de dv)s ->pcore ev rec s ->eval s de=Some(ValWord dst) ->forall a,hcell ev a ->a<>byte_align dst.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site YRC YdIX root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->YN site f args ->reached root start site x ->Yeq(w2n rec)(globals x).
Hypothesis HeapRes4:forall site f args(x:state 64 F)p ls rt,hk4 f=true ->YN site f args ->reached root start site x ->pcore ev rec x ->entry_call x f args p ls rt ->forall a,hcell ev a ->Yft p(set_locals ls(dec_clock x))a.
End CoreSites3.
End CoreSites3.
Module QgF.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QJ QG Qav QaW.
Import words.
Import Qdo Qe8 Qc7 Qbv Qcb Qbg QaW.
Definition Y32(p:prog 64):=match p with|Seq Skip(DecCall k _ f[Const n]_) =>bool_decide(k=strlit "out") &&bool_decide(f=strlit "alloc") &&bool_decide(n=n2w 96) |_=>false end.
Definition Yv3:=outside_names(map strlit["process_message_call";"process_checked_system_transaction";"process_general_purpose_requests";
"process_transaction";"process_unchecked_system_transaction";"process_withdrawals"]).
Example block_output_dominates_messages:forallb(cut_entry Yim Y32 Yv3)(functions guestAst)=true/\ Yfu Yim Y32 Yv3 QG.entry_call=true/\ Yfu Yim Y32 Yv3 Ybe=false/\ YeM Yim QG.entry_call=[Yas] /\ forallb(YaF Y32 Qc7.writer_family)(functions guestAst)=true/\ YD7 YsO=true/\Y32 Ybe=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Parameters.
Import Qci Qai QaXK Qar Qad QQ Qag Qea Qdr Qav Qac QbH QaJ Qbp.
Open Scope N_scope.
Definition Yn6:=outside_names(map strlit["main";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7";
"verify_stateless_new_payload";"run_attempt";"execute_block"]).
Example block_output_name_checked:forallb(Qag.entry_ok(strlit "bo")Yn6)(functions guestAst)=true/\ keeps_key(strlit "bo")Yn6 YsO=true/\ excludes_site Y32 Qc7.writer_family YtK=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YQm f:=bool_decide(f=strlit "memzero") ||bool_decide(f=strlit "trap_with").
Example clear_excludes_message:forallb(YaF Y32 YQm)(functions guestAst)=true/\ excludes_site Y32 YQm Yqv=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdIj {F} mark site(start en:state 64 F)lower: (forallb(cut_entry Yim mark Yv3)(functions guestAst)=true/\ Yfu Yim mark Yv3 QG.entry_call=true/\ Yfu Yim mark Yv3 site=false/\ forallb(YaF mark Qc7.writer_family)(functions guestAst)=true/\ excludes_site mark Qc7.writer_family YtK=true/\ forallb(YaF mark YQm)(functions guestAst)=true/\excludes_site mark YQm Yqv=true/\ mark Yas=false/\mark(Seq Yqv YsO)=false/\mark site=true) ->mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start site en ->lower<=clock en ->exists bo hp,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\ FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n bo+88<=w2n hp<=w2n Yy.
Proof.
intros(Closed&Root&Bad&Writers&Xa&T&Ex&NoInit&NoClear&Mark)M Base Prior Saved Visit Time.
destruct block_output_dominates_messages as(_&_&_&Only&_&Checked&_).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Root Bad Visit)as(q&s&K&At&Path).
pose proof(Yc3 _ _ _ _ _(proj1 M)At K)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
assert(Ms:mapped s)by(exact(path_mapped _ _ _ _ M At)).
assert(A:YZ s).
{ eapply(Yli Yim start s Yas lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(Yay _ _ _ _ Path);lia]. }
destruct A as(bo&fp&sp&Ps&Os).
destruct block_output_name_checked as(Gtable&Gtail&_).
change(reached(Seq YtK(Seq Yqv YsO))s site en)in Path.
change(mark(Seq YtK(Seq Yqv YsO))=false)in NoInit.
destruct(Ya5 _ _ _ _ Path)as[(E&_)|(p&a&Edge&R)];[subst site;congruence|];inversion Edge;subst.
{ pose proof(YaU _ _ Writers _ _ _ _(proj1 Ms)Xa R)as X;congruence. }
destruct(Ya5 _ _ _ _ R)as[(E&_)|(p&t&Edge2&Tail)];[subst site;congruence|];inversion Edge2;subst.
{ pose proof(YaU _ _ T _ _ _ _(YfB _ _ _ _(proj1 Ms)Edge)Ex Tail)as X;congruence. }
match goal with Run:evaluate(YtK,_)=(None,_) |- _=>destruct(allocated_block_frontier _ _ _ _ _ Ms Ps Os Run)as(B&Pa&Oa&Space)end.
match goal with Run:evaluate(Yqv,_)=(None,_) |- _=>pose proof(YcpM _ _ bo(YfB _ _ _ _(proj1 Ms)Edge)B(proj1(proj2(proj2(proj2(proj2(proj2 Os))))))ltac:(pose proof(w2n_lt(Yab bo(n2w 88)));lia)Run)as G end.
pose proof(YfB _ _ _ _(YfB _ _ _ _(proj1 Ms)Edge)Edge2)as Ct.
assert(Floor:Ykf(Ylf(w2n bo+88))t).
{ exists(Yab bo(n2w 88));split;[rewrite G;exact(proj1 Pa)|exact(conj Space(proj1(proj2 Oa)))]. }
destruct(YpP _ _ _ _ _ _ Writers Ct Checked Floor Tail Mark)as(hp&Heap&Lo).
exists bo,hp;split;[|exact(conj Heap Lo)].
rewrite(proj2(Yai _ _ Gtable _ _ _ _ Ct Gtail Tail)),G;exact B.
Qed.
Theorem YdIk {F} (start en:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Ybe en ->lower<=clock en ->exists bo hp,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\ FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n bo+88<=w2n hp<=w2n Yy.
Proof.
apply(YdIj Y32 Ybe start en lower).
destruct block_output_dominates_messages as(A&B&D&_&F0&_&Hit).
destruct clear_excludes_message as(G&H);destruct block_output_name_checked as(_&_&X).
repeat split;assumption||reflexivity.
Qed.
End QgF.
Module QG1.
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
Import QT QN QJ QhQ Qav QcC Qyn Qbb QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
Import QCp Qgv.
Definition YdIl(p:prog 64):=match p with|Dec _ _ _(Dec _ _ _(Seq(Call(Some(_,Some(_,(_,Call _ f[Const n]))))g _)_))=>bool_decide(f=strlit "mpt_fail") &&bool_decide(n=n2w 20) &&bool_decide(g=strlit "rlp_decode_fully") |_=>false end.
Definition YdIm f:=bool_decide(f=strlit "decode_account_from_leaf").
Example checked_decoder_header:forallb(Yrn YdIl YdIm)(functions guestAst)=true/\ forallb(YaF(Yip YdIl(fun _=>false))(fun _=>true))(functions guestAst)=true/\YdIl decoder_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QG1.
Module QHb.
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
Import QT QN Qae Qcr QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ QlY Qav Qpa Qc7 QaS Qaq ProtectedGlobal QaM.
Import extra.
Import Parameters.
Import Qks QlJ Qbp QG Qd1 QdR Qbv Qjb Qan Qfj QY.
Theorem YdIn {F}(start wrapper:state 64 F)base:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ybe wrapper ->Yn wrapper base ->w2n YG<=w2n base/\forall p st,reached Ybe wrapper p st ->Yb6 st Yc1 Yc0 YG.
Proof.
intros M Base Path Hp.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgB(Seq Ynl(Seq YnR(Seq mpt_ssz_start(Seq YD5 YF2)))))entry Ybe wrapper)in Tail.
assert(M0:mapped entry)by exact M.
destruct(Ycaw YgB _ entry wrapper(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yy4 entry a M0 Base Mem)as Aa.
destruct(Ycaw Ynl _ a wrapper(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(Ycaw YnR _ b wrapper(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
assert(Floor:YaK(w2n YG)(globals wrapper)).
{ refine(YnQ YFi c(w2n YG)(proj1 Mc)_ Ybir(proj2(proj2(proj2(proj2 nibble_key_checked))))Marks Pure(YbxI entry a b c M0 Base Mem Sha Sponge)Ybe wrapper T3 eq_refl).
intros q y args Visit Here;pose proof(YaU _ _ Closed _ _ _ _(proj1 Mc)Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex. }
destruct Floor as(q&Q&Low&High);unfold Yn in Hp;rewrite Hp in Q;injection Q as<-.
split;[exact Low|intros p st Visit].
exact(Y94 entry a b c M0 Base Mem Sha Sponge p st(reached_trans _ _ _ _ _ _ T3 Visit)).
Qed.
End QHb.
Module QGn.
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
Import QT QN QJ Qav QcC QDl Qyn QaY QhQ QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
Definition YdIo(p:prog 64):=match p with|Dec k One(Var Global g) (Seq _ _) =>bool_decide(k=strlit "stp") &&bool_decide(g=strlit "keccak_st") |_=>false end.
Definition YdIp f:=bool_decide(f=strlit "keccak256").
Example sponge_entry_checks:forallb(Yrn YdIo YdIp)(functions guestAst)=true/\ forallb(YaF(Yip YdIo(fun _=>false))(fun _=>true))(functions guestAst)=true/\YdIo hash_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque hash_tail.
End QGn.
Module QGD.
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
Import QT QN QJ QhQ Qav QcC Qyn Qbb QaP.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation deploy:=(Yh guestFn_account_deployable).
Local Abbreviation nib:=(Yh guestFn_key_to_nibbles).
Definition YdIq(p:prog 64):=match p with|Dec i One _(Seq(While _(Dec k One _ _)) (Seq(While _ _)_)) =>bool_decide(i=strlit "i") &&bool_decide(k=strlit "b0") |_=>false end.
Definition YdIr f:=bool_decide(f=strlit "key_to_nibbles").
Example deploy_nibble_origin:forallb(Yrn YdIq YdIr)(functions guestAst)=true/\ forallb(YaF(Yip YdIq(fun _=>false))(fun _=>true))(functions guestAst)=true/\YdIq nib=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QGD.
Module Qvj.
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
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qar QvB Qav Qbp Qan QlY QlJ QG QkC Qaq QaJ Qbv.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qag.
Import Parameters.
Import QaJ Qaq Qav Qad.
Import alignment.
Import QtW Qan QlY Qpa Qfj Qcb QgF Qbg QaW Qdo Qc7 QaS Qci Qai QaXK Qar Qad QQ Qag Qea Qdr Qav Qaq Qac QbH QaJ Qbp.
Local Opaque guestAst Yi Ybe.
  Example output_record_floor_checks:forallb(YaF Yim YKO)(functions guestAst)=true/\ forallb(YaF Yim Qc7.writer_family)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YdIs {F} a b(s dest:state 64 F)p:code s=Yi ->Yim(Seq a b)=false ->excludes_site Yim YKO a=true ->Yim p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Off Early Mark Visit;destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 output_record_floor_checks)_ _ _ _ C Early Tail);congruence|eauto].
Qed.
Theorem YdIt {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->Yim p=true ->reached QG.entry_call s p u ->YaK(w2n YG)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya5 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(YdIs YgB _ entry u p C eq_refl eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(YdIs Ynl _ a u p Ca eq_refl eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(YdIs YnR _ b u p Cb eq_refl eq_refl Mark T2)as(c&Sponge&T3).
pose proof(YbxI entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
refine(YnQ YFi c(w2n YG)Cc _ Yim(proj2 output_record_floor_checks)Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaU _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
Theorem YdIu {F} mark site(start en:state 64 F)lower: (forallb(cut_entry Yim mark Yv3)(functions guestAst)=true/\ Yfu Yim mark Yv3 QG.entry_call=true/\ Yfu Yim mark Yv3 site=false/\ forallb(YaF mark Qc7.writer_family)(functions guestAst)=true/\ excludes_site mark Qc7.writer_family YtK=true/\ forallb(YaF mark YQm)(functions guestAst)=true/\excludes_site mark YQm Yqv=true/\ mark Yas=false/\mark(Seq Yqv YsO)=false/\mark site=true) ->mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start site en ->lower<=clock en ->exists bo hp,FLOOKUP(globals en)(strlit "bo")=Some(ValWord bo) /\ FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord hp) /\ w2n YG<=w2n bo/\w2n bo+88<=w2n hp<=w2n Yy.
Proof.
intros(Closed&Root&Bad&Writers&Xa&T&Ex&NoInit&NoClear&Mark)M Base Prior Saved Visit Time.
destruct block_output_dominates_messages as(_&_&_&Only&_&Checked&_).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Root Bad Visit)as(q&s&K&At&Path).
pose proof(Yc3 _ _ _ _ _(proj1 M)At K)as Member.
rewrite Only in Member;destruct Member as[<-|[]].
assert(Ms:mapped s)by(exact(path_mapped _ _ _ _ M At)).
assert(A:YZ s).
{ eapply(Yli Yim start s Yas lower);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|pose proof(Yay _ _ _ _ Path);lia]. }
destruct A as(bo&fp&sp&Ps&Os).
assert(Low:w2n YG<=w2n bo).
{ destruct(YdIt start s Yas M Base eq_refl At)as(h&H&L&_).
rewrite(proj1 Ps)in H;injection H as<-;exact L. }
destruct block_output_name_checked as(Gtable&Gtail&_).
change(reached(Seq YtK(Seq Yqv YsO))s site en)in Path.
change(mark(Seq YtK(Seq Yqv YsO))=false)in NoInit.
destruct(Ya5 _ _ _ _ Path)as[(E&_)|(p&a&Edge&R)];[subst site;congruence|];inversion Edge;subst.
{ pose proof(YaU _ _ Writers _ _ _ _(proj1 Ms)Xa R)as X;congruence. }
destruct(Ya5 _ _ _ _ R)as[(E&_)|(p&t&Edge2&Tail)];[subst site;congruence|];inversion Edge2;subst.
{ pose proof(YaU _ _ T _ _ _ _(YfB _ _ _ _(proj1 Ms)Edge)Ex Tail)as X;congruence. }
match goal with Run:evaluate(YtK,_)=(None,_) |- _=>destruct(allocated_block_frontier _ _ _ _ _ Ms Ps Os Run)as(B&Pa&Oa&Space)end.
match goal with Run:evaluate(Yqv,_)=(None,_) |- _=>pose proof(YcpM _ _ bo(YfB _ _ _ _(proj1 Ms)Edge)B(proj1(proj2(proj2(proj2(proj2(proj2 Os))))))ltac:(pose proof(w2n_lt(Yab bo(n2w 88)));lia)Run)as G end.
pose proof(YfB _ _ _ _(YfB _ _ _ _(proj1 Ms)Edge)Edge2)as Ct.
assert(Floor:Ykf(Ylf(w2n bo+88))t).
{ exists(Yab bo(n2w 88));split;[rewrite G;exact(proj1 Pa)|exact(conj Space(proj1(proj2 Oa)))]. }
destruct(YpP _ _ _ _ _ _ Writers Ct Checked Floor Tail Mark)as(hp&Heap&Lo).
exists bo,hp;split;[|split;[exact Heap|split;[exact Low|exact Lo]]].
rewrite(proj2(Yai _ _ Gtable _ _ _ _ Ct Gtail Tail)),G;exact B.
Qed.
End Qvj.
Module QHy.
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
Import QT QN Qae QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import list.
Import QJ Qag QlY Qav Qpa Qc7 QaS Qaq Qak ProtectedGlobal QaM QaA.
Import extra.
Import Parameters.
Import Qks QlJ Qx6 QG Qak Qd1 QcY Qaf Qjb Qfi Qa7 Qbg QaW Qvj Qdo Qby Qea Qdr Qar Qcb QQ Qbp Qbr.
Local Opaque guestAst.
  Example output_workspace_checks:List.forallb(YaF Yim YHP)(functions guestAst)=true/\ keeps_key YaG Ytq Yas=true/\keeps_key sk_key Ydx Yas=true/\ forallb(cut_entry Yea Yim YOV)(functions guestAst)=true/\ Yfu Yea Yim YOV QG.entry_call=true/\ Yfu Yea Yim YOV Yas=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdIv {F} a b(s u:state 64 F):code s=Yi ->Yim(Seq a b)=false ->excludes_site Yim YHP a=true ->reached(Seq a b)s Yas u ->exists t,evaluate(a,s)=(None,t) /\reached b t Yas u.
Proof.
intros C Off Clean Path;assert(Mark:Yim Yas=true)by reflexivity.
destruct(Ya5 _ _ _ _ Path)as[(Eq&_)|(q&st&Edge&Rest)];[congruence|].
inversion Edge;subst;[pose proof(YaU _ _(proj1 output_workspace_checks)_ _ _ _ C Clean Rest);congruence|eauto].
Qed.
Theorem YdIw {F}(start u:state 64 F)base:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yas u ->Yn u base ->exists buf,w2n buf+64<=w2n base/\forall p st,reached Yas u p st ->FLOOKUP(globals st)YaG=Some(ValWord buf).
Proof.
intros M Base Path Hp.
destruct(Ya5 _ _ _ _ Path)as[(Bad&_)|(q&t&Edge&Tail)];[discriminate Bad|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&Look&Fuel)end.
cbn[extra.OPT_MMAP]in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),entry_declaration in Look.
destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as PC LS RT;subst.
set(entry:=set_locals FEMPTY(dec_clock start)).
change(reached(Seq YgB(Seq Ynl(Seq YnR(Seq mpt_ssz_start(Seq YD5 YF2)))))entry Yas u)in Tail.
assert(M0:mapped entry)by exact M.
destruct(YdIv YgB _ entry u(proj1 M0)eq_refl eq_refl Tail)as(a&Mem&T1).
pose proof(YI _ _ _ _ Mem M0)as Ma;pose proof(Yy4 entry a M0 Base Mem)as Aa.
destruct(YdIv Ynl _ a u(proj1 Ma)eq_refl eq_refl T1)as(b&Sha&T2).
pose proof(YI _ _ _ _ Sha Ma)as Mb.
destruct(YdIv YnR _ b u(proj1 Mb)eq_refl eq_refl T2)as(c&Sponge&T3).
pose proof(YI _ _ _ _ Sponge Mb)as Mc.
destruct(YdIv mpt_ssz_start _ c u(proj1 Mc)eq_refl eq_refl T3)as(d&SSZ&T4).
pose proof(YI _ _ _ _ SSZ Mc)as Md.
destruct(YdIv YD5 _ d u(proj1 Md)eq_refl eq_refl T4)as(e&Mpt&T5).
assert(Arenas:forall ph(x y:state 64 F),arena_check YAd ph=true ->mapped x ->YZ x ->evaluate(ph,x)=(None,y) ->YZ y).
{ intros ph x y Q Map A Run;exact(Yv0 _ YJO ph Q x y None Map A Run Logic.I). }
pose proof(Arenas Ynl a b ltac:(vm_compute;reflexivity)Ma Aa Sha)as Ab.
pose proof(Arenas YnR b c ltac:(vm_compute;reflexivity)Mb Ab Sponge)as Ac.
destruct(Arenas mpt_ssz_start c d ltac:(vm_compute;reflexivity)Mc Ac SSZ)as(hp&fp&sp& (Ptr&_) &_&Hi&_).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Mpt)(proj1 Md))as Ce.
assert(Init:exists buf,FLOOKUP(globals e)YaG=Some(ValWord buf) /\YaK(w2n buf+64)(globals e)).
{ destruct(YbM _ _ _ _ _ Mpt Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Eval&_& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_init")=Some([],(Yh guestFn_mpt_init,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Md)Fn Look)as ->.
exact(YcTR(set_locals ls(dec_clock d))z hp val(proj1 Md)Ptr Hi Eval). }
destruct Init as(buf&Word&Floor).
destruct nibble_key_checked as(Closed&After&_&_&_).
destruct mpt_scratch_checks as(_&_&Ex&Pure&Marks&Writes).
assert(End:Ykf(Ylf(w2n buf+64))u).
{ refine(YnQ YF2 e(w2n buf+64)Ce _ Yim(proj2 output_record_floor_checks)Marks Writes Floor Yas u T5 eq_refl).
intros q y args Visit Here;pose proof(YaU _ _ Ex _ _ _ _ Ce Pure Visit)as No.
destruct q;cbn[YN]in Here;try contradiction;destruct Here as[->_];discriminate No. }
destruct End as(q&Q&Fit);unfold Yn in Hp;rewrite Hp in Q;injection Q as<-.
exists buf;split;[lia|intros p st Visit].
rewrite(proj2(Yai _ _ Closed _ _ _ _(YJ _ _(proj1 M)_ _ Path) (proj1(proj2 output_workspace_checks))Visit)).
rewrite(proj2(Yai _ _ Closed _ _ _ _ Ce After T5));exact Word.
Qed.
Theorem YdIx {F}(start u:state 64 F)base:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yas u ->Yn u base ->exists key,w2n key+64<=w2n base/\forall p st,reached Yas u p st ->FLOOKUP(globals st)sk_key=Some(ValWord key).
Proof.
intros M Base Path Hp;destruct output_workspace_checks as(_&_&Keep&Closed&Init&Bad).
destruct(Yfz _ _ _ Closed _ _ _ _(proj1 M)Init Bad Path)as(q&st&K&Reach&Sub).
pose proof(Yc3 Yea _ _ _ _(proj1 M)Reach K)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcTO start st M Base Reach)as(key&Buf&Floor).
destruct initialized_tail_checked as(_&Checked&_&_&Stable&Table&_).
pose proof(YJ _ _(proj1 M)_ _ Reach)as C.
destruct(YpP Yim _ st u Yas(w2n key+64) (proj2 output_record_floor_checks)C Checked Floor Sub eq_refl)as(hp&Heap&Lo&_).
unfold Yn in Hp;rewrite Hp in Heap;injection Heap as<-.
exists key;split;[exact Lo|intros p s Visit].
rewrite(proj2(Yai _ _ Table _ _ _ _(YJ _ _(proj1 M)_ _ Path)Keep Visit)).
rewrite(proj2(Yai _ _ Table _ _ _ _ C Stable Sub));exact Buf.
Qed.
End QHy.
Module QKL.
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
Import Qab QJ QT QU QQ Qaq.
Open Scope N_scope.
  Section OutFrame.
Context {F:Type}(root:prog 64)(start:state 64 F)(a o:word 64)(w:word_lab 64).
Hypothesis M:mapped start.
Hypothesis Below:w2n a+8<=w2n o.
Hypothesis Fit:w2n o+96<=dimword 64.
Variable allow:funname->list(exp 64)->bool.
Hypothesis Calls:forall p st f args pc ls sh v u,reached root start p st ->YN p f args ->allow f args=true ->Ya st(strlit "out")o ->QJ.entry_call st f args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory st a=w ->memory u a=w.
Definition YdIy:=strlit "out".
Fixpoint out_checked(p:prog 64):bool:=match p with|Skip|panLang.Return _=>true|Assign Local k _=>negb(bool_decide(k=YdIy)) |Seq p q|If _ p q=>out_checked p&&out_checked q|Dec k _ _ b=>negb(bool_decide(k=YdIy)) &&out_checked b|DecCall k _ f args b=>negb(bool_decide(k=YdIy)) &&allow f args&&out_checked b|Call None f args|Call(Some(None,None))f args=>allow f args|Call(Some(Some(Local,k),None))f args=>negb(bool_decide(k=YdIy)) &&allow f args|panLang.Store(Op asm.Add[Var Local k;Const c])_=>bool_decide(k=YdIy) && (w2n c<=?88) |_=>false end.
Lemma YdIz(k:mlstring):negb(bool_decide(k=YdIy))=true ->k<>YdIy.
Proof. intros K E;apply negb_true_iff in K;rewrite(proj2(bool_decide_spec(k=YdIy))E)in K;discriminate K. Qed.
Definition YdJ0(s:state 64 F):=Ya s YdIy o/\memory s a=w.
Ltac triv:=match goal with H:(_,_)=(_,_)|-_=>injection H as<- <- end;split;[cbn[memory empty_locals set_locals set_clock];assumption|intros Hn;first[assumption|discriminate Hn]].
End OutFrame.
End QKL.
Module QaeX.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaP QeX Qbc Qab Qo3.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YdJ1(p:prog 64):=match p with Assign Global _ _=>true|_=>false end.
Lemma YdJ2 {F} root(start:state 64 F)frame p:YdJ1 p=true ->YGP root start(fun s=>holds frame(memory s))p.
Proof.
destruct p;try discriminate 1;destruct v;try discriminate 1;intros _ s t r At E Good Live.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s e);[destruct(is_valid_value _ _ _ _)|];injection E as<- <-;exact Live.
Qed.
Section Effects.
Variable writer:funname->bool.
Fixpoint frame_call(fuel:nat)(f:funname):bool:=writer f||bool_decide(f=strlit "trap_with") ||arithmetic_reader 8 f||match fuel with O=>false|S d=>match FLOOKUP Yi f with|Some(_, (b,_))=>checked_frame_control YdJ1(frame_call d)b|None=>false end end.
Lemma YdJ3 {F} root(start:state 64 F)frame:code start=Yi ->let P:=fun u:state 64 F=>holds frame(memory u)in Yyg root start P writer ->forall depth,Yyg root start P(frame_call depth).
Proof.
intros C P Writers depth;induction depth as[|d IH];intros f vs b ls rt Q L s t v At Run Before.
all:cbn[frame_call]in Q;repeat rewrite Bool.orb_true_iff in Q;destruct Q as[[[W|Trap]|Pure]|Sub].
all:try solve[apply bool_decide_spec in Trap;subst f;unfold lookup_code in L;rewrite YO6 in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];exfalso;exact(YRd s t v Run)].
all:try exact(Writers f vs b ls rt W L s t v At Run Before).
all:try solve[pose proof(Yb3 8 f Pure vs b ls rt L s t _(YJ _ _ C _ _ At)Run)as Eq;injection Eq as Mem _;change(holds frame(memory t));rewrite Mem;exact Before].
- discriminate Sub.
- destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:Look in Sub;[|discriminate Sub].
unfold lookup_code in L;rewrite Look in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YNu root start P C YdJ1(frame_call d)IH(YdJ2 root start frame)body Sub s t _ At Run Logic.I Before).
Qed.
End Effects.
Lemma YdJ4 {F} root(start:state 64 F)frame writer depth body:code start=Yi ->Yyg root start(fun s=>holds frame(memory s))writer ->checked_frame_control YdJ1(frame_call writer depth)body=true ->forall s t rv,reached root start body s ->evaluate(body,s)=(Some(panSem.Return rv),t) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Leaves Q s t rv At Run Live.
exact(YNu root start(fun s=>holds frame(memory s))C YdJ1 _(YdJ3 writer root start frame C Leaves depth) (YdJ2 root start frame)body Q s t _ At Run Logic.I Live).
Qed.
End QaeX.
Module QaeY.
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
Import asm.
Import QPa QG QAr QPO Qoz Qtb QlA QbL QPH QZ.
Definition YdJ5:=strlit "tx_frame_mark".
Definition output_scratch:=panLang.Load One(Op Add[Var Local(strlit "out");panLang.Const(n2w 80)]):exp 64.
Definition YdJ6 k sh e:=match sh with One=>bool_decide(k=YdJ5) &&Yb5u e output_scratch|_=>false end.
Definition tx_guard(e:exp 64):=match e with Cmp NotEqual(Var Local k)(panLang.Const w)=>bool_decide(k=YdJ5) &&bool_decide(w=n2w 0)|_=>false end.
Lemma YdJ7 e:tx_guard e=true ->e=Ya6k YdJ5.
Proof.
unfold tx_guard;repeat match goal with|- context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro H;apply andb_true_iff in H as(A&B);apply bool_decide_spec in A,B;subst;reflexivity.
Qed.
Inductive tx_phase:=unseen|captured|guarded.
Definition capture_phase k sh e:=if YdJ6 k sh e then captured else unseen.
Definition guard_phase phase e:=match phase with captured=>if tx_guard e then guarded else unseen|_=>unseen end.
Definition YdJ8 phase f(args:list(exp 64)):=match args with[Var Local k]=>if bool_decide(f=strlit "scratch_release" /\k=YdJ5)then match phase with guarded=>true|_=>false end else true|_=>true end.
Fixpoint tx_checked phase(p:prog 64):=match p with|Dec k sh e q=>tx_checked(capture_phase k sh e)q|If g a b=>tx_checked(guard_phase phase g)a&&tx_checked unseen b|Seq a b=>tx_checked phase a&&tx_checked unseen b|While _ q=>tx_checked unseen q|DecCall _ _ f args q=>YdJ8 phase f args&&tx_checked unseen q|panLang.Call(Some(_,Some(_,(_,q))))f args=>YdJ8 phase f args&&tx_checked unseen q|panLang.Call _ f args=>YdJ8 phase f args|_=>true end.
Definition YdJ9(d:funname*(list(varname*shape)*(prog 64*shape))):=tx_checked unseen(fst(snd(snd d))).
Example all_tx_releases_guarded:forallb YdJ9(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque guestAst.
Lemma YdJA {F} (s:state 64 F)f args b ls sh:code s=Yi ->QJ.entry_call s f args b ls sh ->tx_checked unseen b=true.
Proof.
intros C(vs&A&L&T);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(q,rt)))in D.
rewrite FLOOKUP_FUPDATE_LIST in D;destruct(ALOOKUP _ _)as[value|]eqn:Found;[|discriminate D].
injection D as ->;apply ALOOKUP_In in Found;apply List.in_rev in Found;pose proof all_tx_releases_guarded as Check.
apply forallb_forall with(x:=(f,(ps,(q,rt))))in Check;[exact Check|exact Found].
Qed.
Local Opaque Yi evaluate.
Definition YdJB {F} phase(s:state 64 F):=match phase with unseen=>True|_=>exists out w,Ya s(strlit "out")out/\Ya s YdJ5 w/\Yl s out 80=panSem.Word w/\(phase=guarded ->w<>n2w 0)end.
Lemma YdJC {F} k sh e(s:state 64 F)v:eval s e=Some v ->sh=shape_of v ->YdJB(capture_phase k sh e)(set_var k v s).
Proof.
intros V Sh;unfold capture_phase;destruct(YdJ6 k sh e)eqn:Q;[|exact I].
destruct sh;try discriminate Q;apply andb_true_iff in Q as(Key&ReadExpr);apply bool_decide_spec in Key;apply Yb5v in ReadExpr;subst k e.
destruct(YfD v(eq_sym Sh))as(w& ->);destruct(YJV _ _ _ _ V)as(out&O&Cell).
exists out,w;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;try assumption;discriminate.
Qed.
Lemma YdJD {F} phase g(s:state 64 F)w:eval s g=Some(ValWord w) ->negb(bool_decide(w=n2w 0))=true ->YdJB phase s ->YdJB(guard_phase phase g)s.
Proof.
destruct phase;try exact(fun _ _ _=>I);intros G On(out&mark&O&M&Cell&_).
unfold guard_phase;destruct(tx_guard g)eqn:Q;[|exact I]. apply YdJ7 in Q;subst g.
exists out,mark;split;[exact O|split;[exact M|split;[exact Cell|intros _ Z;subst mark]]].
cbn[Ya6k eval]in G;rewrite M in G;injection G as<-;discriminate On.
Qed.
Theorem YdJE {F} (start s:state 64 F)p:code start=Yi ->reached QG.entry_call start p s ->exists phase,tx_checked phase p=true/\YdJB phase s.
Proof.
intros C Site;induction Site.
- exists unseen;split;reflexivity.
- destruct IHSite as(phase&Check&Ob);pose proof(YJ _ _ C _ _ Site)as Code;destruct H;cbn[tx_checked]in Check.
+exists(capture_phase x sh e);split;[exact Check|eapply YdJC;eassumption].
+exists phase;apply andb_true_iff in Check;tauto.
+exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
+apply andb_true_iff in Check as(A&B);destruct(negb _)eqn:On.
*exists(guard_phase phase g);split;[exact A|exact(YdJD _ _ _ _ H On Ob)].
*exists unseen;exact(conj B I).
+exists unseen;split;[exact(YdJA s _ _ _ _ _ Code H)|exact I].
+exists unseen;split;[exact(YdJA s _ _ _ _ _ Code H)|exact I].
+exists unseen;split;[exact Check|exact I].
+exists unseen;split;[exact Check|exact I].
+exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
+exists unseen;apply andb_true_iff in Check;split;[tauto|exact I].
Qed.
Theorem YdJF {F} (start s:state 64 F)scratch frame:code start=Yi ->reached QG.entry_call start(Y4A(strlit "scratch_release")(Yb5s Yb5r))s ->pair_words Yb5r s scratch frame ->scratch<>n2w 0/\exists out,Ya s(strlit "out")out/\Yl s out 80=panSem.Word scratch/\Yl s out 88=panSem.Word frame.
Proof.
intros C Site(M&out&O&Fm);destruct(YdJE start s _ C Site)as(phase&Q&Ob).
destruct phase;try discriminate Q;destruct Ob as(p&mark&P&K&Cell&NZ).
unfold Ya in M,O,P,K;change(FLOOKUP(locals s)YdJ5=Some(ValWord scratch))in M;rewrite M in K;injection K as<-.
rewrite O in P;injection P as<-;split;[exact(NZ eq_refl)|exists out;auto].
Qed.
End QaeY.
Module QYw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import QPa QG QPO Qoz Qtb QbL QPH QbV QbP QcC QaW QaeY QbF.
Definition YdJG(p:prog 64):=match p with panLang.Call _ f[Var Local k]=>bool_decide(f=strlit "scratch_release" /\k=YdJ5)|_=>false end.
Definition YdJH mark:=List.hd panLang.Skip(YeM(Yjw mark)QG.entry_call).
Definition YdJI:=YdJH YdJG.
Definition YdJJ:=YdJH(Yjw YdJG).
Definition YdJK:=YdJH(Yjw(Yjw YdJG)).
Definition YdJL:=YdJH(Yjw(Yjw(Yjw YdJG))).
Definition YdJM:=YdJH(Yjw(Yjw(Yjw(Yjw YdJG)))).
Import QhQ QaNb.
Example transaction_restore_ancestry:YqB YdJG YdJI/\YqB(Yjw YdJG)YdJJ/\ YqB(Yjw(Yjw YdJG))YdJK/\ YqB(Yjw(Yjw(Yjw YdJG)))YdJL/\ YqB(Yjw(Yjw(Yjw(Yjw YdJG))))YdJM.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example transaction_restore_shapes:YdJI=Seq(YbfU Yb5r)(YbfV Yb5r) /\ YdJJ=If(Ya6k YdJ5)YdJI panLang.Skip/\ YdJK=Seq YdJJ(panLang.Return(panLang.Const(n2w 0))) /\ YdJL=Dec YdJ5 One QaeY.output_scratch YdJK/\ YdJM=Seq Yba YdJL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi YdJI YdJJ YdJK YdJL YdJM.
Theorem YdJN {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start(YbfU Yb5r)s ->exists before capture mark,reached QG.entry_call start YdJM before/\ evaluate(Yba,before)=(None,capture) /\ eval capture QaeY.output_scratch=Some mark/\s=set_var YdJ5 mark capture.
Proof.
intros C At;destruct transaction_restore_ancestry as(A&B&D&E&G).
destruct(YkS _ _ _ _ _ A C At eq_refl)as(a&Ra&Ea).
destruct(YkS _ _ _ _ _ B C Ra eq_refl)as(b&Rb&Eb).
destruct(YkS _ _ _ _ _ D C Rb eq_refl)as(c&Rc&Ec).
destruct(YkS _ _ _ _ _ E C Rc eq_refl)as(d&Rd&Ed).
destruct(YkS _ _ _ _ _ G C Rd eq_refl)as(g&Rg&Eg).
destruct transaction_restore_shapes as(Pair&Guard&Tail&Capture&Merge).
rewrite Pair in Ea;destruct(seq_child_cases _ _ _ _ _ Ea)as[(_& ->)|(Bad&_)];[|discriminate Bad].
rewrite Guard in Eb;pose proof(YcT9 _ _ _ _ _ _ Eb)as Same;subst a.
rewrite Tail in Ec;destruct(seq_child_cases _ _ _ _ _ Ec)as[(_& ->)|(Bad&_)];[|rewrite Guard in Bad;discriminate Bad].
rewrite Capture in Ed;destruct(YcT8 _ _ _ _ _ _ Ed)as(v&Read& ->).
rewrite Merge in Eg;destruct(seq_child_cases _ _ _ _ _ Eg)as[(Bad&_)|(_&Call)];[rewrite Capture in Bad;discriminate Bad|].
exists g,d,v;auto.
Qed.
End QYw.
Module QA4.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import asm.
Import QPa QPO Qoz Qtb QbL QbV QaW QaeY QYw QdV Qa5 Qav.
Definition YyO(f:mlstring):=negb(existsb(fun k=>bool_decide(f=k))(map strlit["process_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"])).
Definition YJD(p:prog 64):=match p with Seq(panLang.Call _ f[])(Dec key _ _ _)=>bool_decide(f=strlit "incorporate_tx_into_block" /\key=YdJ5)|_=>false end.
Example system_out_excludes_transaction:forallb(YaF YJD YyO)(functions guestAst)=true/\ excludes_site YJD YyO Ybfo=true/\ YJD YdJM=true/\YhS=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]Ybfo.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque YeM guestAst Yi YhS Yd4 YdJM Ybfo.
Definition YdJO(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma YdJP:YdJO YhS=Ybfo.
Proof. exact(f_equal YdJO(proj2(proj2(proj2 system_out_excludes_transaction)))). Qed.
End QA4.
Module QkD.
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
Import QN QT Qaj QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qav QA4 Qa5 Qhf QaM Qbo Qbc Qaj QbD QDJ Qdu Qaq QbA.
Definition Yb4:=before_mark YJD Yd4.
Example receipt_spine_checked:checked_spine YJD YyO Yd4=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdJQ:=map strlit["min";"max";"fee_mul";"u256_sub";"htab_item"].
Definition Y0o f:=existsb(fun k=>bool_decide(f=k))YdJQ.
Example receipt_readers_checked:forallb(arithmetic_reader 6)YdJQ=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdJR {F}:@read_env F Y0o.
Proof.
intros f R;apply(Yb3 6);unfold Y0o in R;apply existsb_exists in R as(k&In&E).
apply bool_decide_spec in E;subst k;pose proof receipt_readers_checked as C;apply forallb_forall with(x:=f)in C;assumption.
Qed.
Definition YUC f:=bool_decide(f=strlit "udiv_small5").
Definition YZE f:=existsb(fun k=>bool_decide(f=k))(map strlit["udiv_small5";"udiv";"udivmod";"trap_with"]).
Definition YdJS(p:prog 64):=match p with Store _ _|StoreByte _ _=>true|_=>false end.
Example division_has_no_guest_stores:forallb(YaF YdJS YZE)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdJT(p:prog 64):=match p with Store _ _=>true|_=>false end.
Definition YL4(p:prog 64):=YdJT p||arithmetic_read_only Y0o p.
Definition receipt_writers:=map strlit["create_ether";"lst_new";"encode_receipt";"lst_push";"clear_account_preserving_balance"].
Definition YdJU f:=existsb(fun k=>bool_decide(f=k))receipt_writers.
Definition receipt_callee f:=Y0o f||(YUC f||YdJU f).
Example receipt_writes_checked:Ye8 YL4 receipt_callee Yb4=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdJV {F}(s t:state 64 F)frame:code s=Yi -> (forall p,List.In p(invariant_sites YL4 Yb4) ->YdJT p=true ->Yej Yb4 s(fun st=>holds frame(memory st))p) -> (forall p f args,List.In p(invariant_sites YL4 Yb4) ->YdJU f=true ->YN p f args ->YcR Yb4 s(fun st=>holds frame(memory st))p f args) ->evaluate(Yb4,s)=(None,t) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Stores Calls Run Initial;set(P:=fun st:state 64 F=>holds frame(memory st)).
assert(Safe:Yej Yb4 s P Yb4).
{ refine(YbQM Yb4 s P _ YL4 receipt_callee Yb4 receipt_writes_checked _ _).
- intros x y Eq;unfold P;rewrite(f_equal fst Eq:memory y=memory x);auto.
- intros p In Leaf u r v At Live E Flow.
unfold YL4 in Leaf;destruct(YdJT p)eqn:Store in Leaf.
+exact(Stores p In Store u r v At Live E Flow).
+change(arithmetic_read_only Y0o p=true)in Leaf.
pose proof(YdD _ YdJR p Leaf u v r(YJ _ _ C _ _ At)E)as Data.
unfold P;rewrite(f_equal fst Data:memory v=memory u);exact Live.
- intros p f args In Allow Here;unfold receipt_callee in Allow;destruct(Y0o f)eqn:R in Allow.
+intros u b ls rt r v At Live(vs&A&L&Tick)E Good.
pose proof(YJ _ _ C _ _ At)as Cu;rewrite Cu in L.
pose proof(YdJR f R vs b ls rt L(set_locals ls(dec_clock u))v r Cu E)as Data.
unfold P;rewrite(f_equal fst Data:memory v=memory u);exact Live.
+destruct(YUC f)eqn:Div in Allow;[|exact(Calls p f args In Allow Here)].
unfold YUC in Div;apply bool_decide_spec in Div;subst f.
intros u b ls rt r v At Live Enter E Good;pose proof(YJ _ _ C _ _ At)as Cu.
pose proof(YeP YdJS YZE division_has_no_guest_stores u _ _ _ _ _ Cu Enter eq_refl)as Ex.
set(entry:=set_locals ls(dec_clock u))in*;apply(holds_local frame(memory entry)(memory v));[|exact Live].
intros addr Owned;refine(YhE b entry addr Cu _(b,entry)(reached_root _ _)(checked_callee u _ _ _ _ _ Cu Enter)r v E).
split;intros;exfalso;match goal with H:reached b entry ?q ?st|- _=>pose proof(YaU _ _ division_has_no_guest_stores b entry q st Cu Ex H)as Bad;discriminate Bad end. }
exact(Safe s None t(reached_root _ _)Initial Run Logic.I).
Qed.
End QkD.
Module Qyy.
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
Import QN QT QQ QaP Qad Qh5 Qeg Qbe Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qhl QaDY.
Definition YdJW:=DecCall(strlit "p")One(strlit "alloc")[Ybj9]Ybj8.
Lemma YdJX {F}:@Ybjb(strlit "l")24 F YdJW.
Proof.
unfold YdJW,Ybj8,Yh;cbn[guestFn_lst_new body].
apply Ybje;[discriminate|].
repeat first[apply Ybjc|lazymatch goal with|- Ybjb _ _(Seq(Store(Op asm.Add[_;Const(n2w ?off)]) ?e) ?q) =>apply(Ybjf(strlit "l")24 e off q);[vm_compute;reflexivity|]end].
Qed.
Theorem YdJY {F} (s t:state 64 F)hp r a:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->w2n a+8<=w2n hp ->evaluate(Yh guestFn_lst_new,s) = (r,t) ->memory t a=memory s a.
Proof.
intros Map Heap Limit Below Run.
change(evaluate(DecCall(strlit "l")One(strlit "alloc") [Const(n2w 24)]YdJW,s) = (r,t))in Run.
destruct(Ybja _ _ _ _ s t r(proj1 Map)Run)as[Keep|(size&ls&val&mid&last&Args&Param&Alloc&Tail&Memory&Keep)].
- exact(Keep a).
- change(Some[ValWord(n2w 24:word 64)] =Some[ValWord size])in Args.
injection Args as<-.
destruct(YdX(set_locals ls(dec_clock s))mid(n2w 24)val(proj1 Map)Param Alloc)as(base&Base&Size&_& -> &_&_).
change(Yn s base)in Base. unfold Yn in Heap,Base.
rewrite Heap in Base. injection Base as<-.
specialize(Size Limit).
change(w2n(n2w 24:word 64))with 24 in Size.
assert(Fit:w2n hp+24<=dimword 64)by(pose proof(w2n_lt(Yab hp(n2w 24)));lia).
rewrite Memory.
set(entry:=set_var(strlit "l") (ValWord hp) (set_locals(locals s)mid))in*.
rewrite(YdJX entry last hp r(YI _(set_locals ls(dec_clock s))_ _ Alloc Map) (YaT _ _ _)Fit Tail a Below).
exact(Keep a).
Qed.
End Qyy.
Module QaeZ.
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
Import QN QT QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu QkD Qe8 Qhl.
Example receipt_heap_track:YD7 Yb4=true.
Proof. vm_compute;reflexivity. Qed.
End QaeZ.
Module QB0.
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
Import QN QT QU Qad QaP.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaDY QS6 Qa6 QZ Qae.
Theorem YdJZ {F}(s t:state 64 F)hp rv:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->let data:=Yab hp(n2w 24)in exists esz cap,Ya s(strlit "esz")esz/\ Ya s(strlit "cap")cap/\ Yn t(Yab data(esz*cap)%w) /\ w2n data+w2n(esz*cap)%w<=w2n(Yab data(esz*cap)%w)<=w2n Yy/\ rv=ValWord hp/\ w2n hp+24<=w2n data<=w2n Yy/\ Yl t hp 0=panSem.Word data/\Yl t hp 8=panSem.Word(n2w 0) /\Yl t hp 16=panSem.Word cap.
Proof.
intros C Heap Limit Run;cbn zeta.
rewrite fresh_list_syntax in Run.
destruct(Ybj7 _ _ _ _ _ _ _ C Run)as(header&bytes&mid&last&Base&Room&High&Mem&Code&G&Arg&Tail& ->).
unfold Yn in Heap;rewrite Heap in Base;injection Base as<-.
change(Some[ValWord(n2w 24:word 64)]=Some[ValWord bytes])in Arg;injection Arg as<-.
specialize(Room Limit);change(w2n(n2w 24:word 64))with 24 in Room.
set(one:=set_var(strlit "l")(ValWord hp)(set_locals(locals s)mid))in*.
destruct(Ybj7 _ _ _ _ one last rv Code Tail)as(data&size&filled&done_&Pointer&Space&Top&_&_&G2&Sizes&Stores& ->).
change(FLOOKUP(globals mid)(strlit "heap_ptr")=Some(ValWord data))in Pointer.
rewrite G,FLOOKUP_UPDATE in Pointer;injection Pointer as<-.
set(data:=Yab hp(n2w 24))in*.
set(two:=set_var(strlit "p")(ValWord data)(set_locals(locals one)filled))in*.
assert(Capacity:exists esz cap,Ya s(strlit "esz")esz/\Ya s(strlit "cap")cap/\size=(esz*cap)%w).
{ cbn[Ybj9 extra.OPT_MMAP eval]in Sizes.
unfold one in Sizes;cbn[set_var set_locals locals]in Sizes;rewrite !FLOOKUP_UPDATE in Sizes.
destruct(FLOOKUP(locals s)(strlit "esz"))as[[[w]| |]|]eqn:E;destruct(FLOOKUP(locals s)(strlit "cap"))as[[[v]| |]|]eqn:K;try discriminate Sizes;exists w,v;split;[exact E|split;[exact K|injection Sizes as<-;reflexivity]]. }
destruct Capacity as(esz&cap&Esz&Cap& ->).
assert(V:Ya two(strlit "l")hp/\Ya two(strlit "p")data/\Ya two(strlit "cap")cap).
{ unfold two,one,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct V as(L&P&K).
change(evaluate(YcNS,two)=(Some(panSem.Return rv),done_))in Stores.
destruct(YaAT two two done_ _ _ _ _ rv eq_refl(YcNT two hp data cap L P K)Stores)as(-> &Globals&W).
exists esz,cap;split;[exact Esz|split;[exact Cap|split]].
- change(FLOOKUP(globals done_)(strlit "heap_ptr")=Some(ValWord(Yab data(esz*cap)%w))).
rewrite Globals;change(FLOOKUP(globals filled)(strlit "heap_ptr")=Some(ValWord(Yab data(esz*cap)%w))).
rewrite G2,FLOOKUP_UPDATE;reflexivity.
- split;[exact(conj(Space High)Top)|split;[reflexivity|split;[auto|]]].
change(Yl done_ hp 0=panSem.Word data/\Yl done_ hp 8=panSem.Word(n2w 0) /\Yl done_ hp 16=panSem.Word cap).
unfold Yl;repeat split;rewrite W,YV0;[reflexivity|vm_compute;reflexivity|repeat constructor|reflexivity|vm_compute;reflexivity|repeat constructor|reflexivity|vm_compute;reflexivity|repeat constructor].
Qed.
Theorem YdJa {F}(s t:state 64 F)hp rv:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->let data:=Yab hp(n2w 24)in exists cap,Ya s(strlit "cap")cap/\ rv=ValWord hp/\ w2n hp+24<=w2n data<=w2n Yy/\ Yl t hp 0=panSem.Word data/\Yl t hp 8=panSem.Word(n2w 0) /\Yl t hp 16=panSem.Word cap.
Proof.
intros C Hp Limit Run.
destruct(YdJZ s t hp rv C Hp Limit Run)as(esz&cap&_&Cap&_&_&R&Size&Fields).
exists cap;exact(conj Cap(conj R(conj Size Fields))).
Qed.
End QB0.
Module QTl.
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
Import QN QT QU QQ QaP Qad Qh5 Qeg Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf Qdo QmM QbF QG Qhl Qgv QZ QaeY Qoz.
Import alignment.
Import Qav Qhf QaM Qdu Qak QkD Qdo Qea Qdr Qhl QcC Qc9 QaeZ.
Definition YdJb:prog 64:=Store(increment(strlit "stable_logs") (n2w 8)) (Var Local(strlit "nl")).
Definition YdJc(p:prog 64) :=match p with Store(Op Add[Var Local k;Const off]) (Var Local n) =>bool_decide(k=strlit "stable_logs") &&bool_decide(n=strlit "nl") &&bool_decide(off=n2w 8) |_=>false end.
Definition YdJd(p:prog 64) :=match p with Seq a b=>YdJc a&&negb(YdJc b) |_=>false end.
Definition YdJe(p:prog 64) :=match p with DecCall k _ f _ q=>bool_decide(k=strlit "stable_logs") &&bool_decide(f=strlit "lst_new") &&YdJd q|_=>false end.
Definition YdJf mark parent:=YAU mark parent Ymt/\ excludes_site(Yip mark parent) (fun _=>true)Yb4=true/\ mark Yb4=false.
Example stable_store_origins:YdJf YdJc YdJd/\ YdJf YdJd YdJe.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdJg {F} mark parent(s u:state 64 F)q:YdJf mark parent ->code s=Yi ->reached Yb4 s q u ->mark q=true ->exists p v,reached Yb4 s p v/\ child_run p v q u/\ parent p=true.
Proof.
intros((D&P) &Root&Off)C At Mark.
destruct(Ygi mark parent Ymt D P Yb4 s u q C Root Off At Mark)as(p&v&Seen&Edge& [Ok|(f&args&ls&rt&Bad&_)]);[eauto|discriminate Bad].
Qed.
Import QB0.
Lemma YdJh {F} (s u:state 64 F) (out:word 64) :mapped s ->Ykf(Ylf(w2n out+96))s ->reached Yb4 s YdJb u ->exists hp data,Ya u(strlit "stable_logs")hp/\ w2n out+96<=w2n hp/\ w2n hp+24<=w2n data<=w2n Yy/\ Yl u hp 0=panSem.Word data.
Proof.
intros M Floor At;destruct stable_store_origins as(First&Second).
destruct(YdJg _ _ _ _ _ First(proj1 M)At eq_refl)as(q&v&Seen&Edge&Q).
destruct q;try discriminate Q.
cbn[YdJd]in Q;apply andb_true_iff in Q as(L&R).
apply negb_true_iff in R.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Eq ->]|[Eq _]];subst;try discriminate R.
destruct(YdJg _ _ _ _ _ Second(proj1 M)Seen ltac:(cbn[YdJd];rewrite R;reflexivity))as(p&x&Prev&Link&B).
destruct p;try discriminate B;cbn[YdJe]in B.
apply andb_true_iff in B as(Names&_);apply andb_true_iff in Names as(K&N).
apply bool_decide_spec in K,N;subst.
assert(Fn:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
pose proof(YJ _ _(proj1 M)_ _ Prev)as C.
inversion Link;subst.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>destruct H as(vs&_&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Lookup)as Bad;discriminate Bad end.
- match goal with H:QJ.entry_call _ _ _ _ _ _|- _=>pose proof H as(vs&_&Lookup&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn Lookup)as BodyEq;subst;assert(Inside:reached Yb4 s(Yh guestFn_lst_new)(set_locals ls(dec_clock x)))by(eapply reached_child;[exact Prev|eapply bound_run;exact H])end.
destruct(YpP _ _ _ _ _ _ factory_excludes_heap_primitives(proj1 M)receipt_heap_track Floor Inside eq_refl)as(hp&Heap&Old&Limit).
destruct(YdJa(set_locals ls(dec_clock x))u hp val C Heap Limit ltac:(assumption))as(cap&_& -> &Room&Ptr&_).
exists hp,(Yab hp(n2w 24));split;[apply YaT|auto].
Qed.
Lemma YdJi {F} (s u:state 64 F) (out:word 64) :mapped s ->Ykf(Ylf(w2n out+96))s ->reached Yb4 s YdJb u ->exists hp,Ya u(strlit "stable_logs")hp/\ w2n out+96<=w2n hp/\ w2n hp<=w2n Yy.
Proof.
intros M Floor At;destruct(YdJh s u out M Floor At)as(hp&data&Ptr&Old&Room&_).
exists hp;split;[exact Ptr|lia].
Qed.
End QTl.
Module QWz.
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
Import QN QT QU QQ QaP Qad Qaa Qh5 Qeg Qdz QaN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM QbF Qhl Qgv QZ QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu Qac QkD Qea Qdr Qhl QTl Qnc.
Definition YdJj(p:prog 64):=match p with|Dec k _ _ _=>bool_decide(k=strlit "stable_lp")|_=>false end.
Definition YdJk(p:prog 64):=match p with|Seq a b=>YdJc a&&YdJj b|_=>false end.
Example stable_data_origins:YdJf YdJj YdJk.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdJl p:YdJc p=true ->p=YdJb.
Proof.
destruct p;try discriminate;unfold YdJc;repeat match goal with| |- context[match ?x with _=>_ end]=>destruct x;try discriminate end.
intro B;repeat rewrite andb_true_iff in B;destruct B as((K&N) &O).
apply bool_decide_spec in K,N,O;subst;reflexivity.
Qed.
Definition YdJm:=panLang.Load One(increment(strlit "stable_logs")(n2w 0)).
Theorem YdJn {F}(s u:state 64 F)(out:word 64)q v:mapped s ->Ykf(Ylf(w2n out+96))s ->reached Yb4 s(Dec(strlit "stable_lp")One YdJm q)u ->eval u YdJm=Some v ->exists data,v=ValWord data/\w2n out+96<=w2n data<=w2n Yy.
Proof.
intros M Floor At V.
destruct(YdJg _ _ _ _ _ stable_data_origins(proj1 M)At eq_refl)as(p&x&Seen&Edge&Q).
destruct p;try discriminate Q;cbn[YdJk]in Q;apply andb_true_iff in Q as(A&B).
apply YdJl in A;subst p1.
destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[Eq Write]];[discriminate Bad|subst p2].
assert(Site:reached Yb4 s YdJb x)by(eapply reached_child;[exact Seen|apply seq_left_run]).
destruct(YdJh s x out M Floor Site)as(hp&data&H&Old&Room&Ptr).
assert(Pos:Ya u(strlit "stable_logs")hp).
{ unfold Ya;rewrite(proj1(Ybm _ _ _ _ Write));exact H. }
pose proof(Ybg _ _ _(n2w 8)H)as Addr.
assert(Cell:Yl u hp 0=panSem.Word data).
{ unfold Yl in*;rewrite(Ys6 x u _(Var Local(strlit "nl"))_(w2n hp+8) (path_mapped _ _ _ _ M Site)Addr ltac:(rewrite Yo by(pose proof(w2n_lt data);lia);lia)Write).
- exact Ptr.
- rewrite Yo by(pose proof(w2n_lt data);lia);lia.
}
exists data;split;[exact(YtB u _ _ _ _ _ Pos Cell V)|lia].
Qed.
End QWz.
Module QUo.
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
Import QN QT QU QQ QaP QaI Qaa Qh5 Qeg Qbe QaN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QmM Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM Qdu Qac Qhl Qam Qdb QaZ QbB Qi6 QfC.
Definition YdJo name:exp 64:=Op asm.Add[Var Local name;Panop Mul[Var Local(strlit "i");Const(n2w 8)]].
Definition YdJp:=Store(YdJo(strlit "stable_lp"))(panLang.Load One(YdJo(strlit "lp"))).
Definition YdJq:prog 64:=Assign Local(strlit "i")(increment(strlit "i")(n2w 1)).
Definition YdJr:=Seq YdJp YdJq.
Definition YdJs:=While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "nl")))YdJr.
Definition YdJt {F}(s:state 64 F)data:=exists i,Ya s(strlit "stable_lp")data/\ Ya s(strlit "i")(n2w i) /\ w2n data+i*8<dimword 64.
Lemma YdJu {F} (s:state 64 F)name data i:Ya s name data ->Ya s(strlit "i")(n2w i) ->eval s(YdJo name)=Some(ValWord(data+n2w(i*8))%w).
Proof.
intros D I;unfold YdJo;cbn[eval extra.OPT_MMAP];rewrite D,I.
change(Some(ValWord(data+((n2w i*n2w 8)+n2w 0))%w)=Some(ValWord(data+n2w(i*8))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
Qed.
Lemma YdJv {F}(s t:state 64 F)data:YdJt s data ->evaluate(YdJp,s)=(None,t) ->YdJt t data.
Proof.
intros(i&D&I&Fit)W;exists i;unfold Ya;rewrite(proj1(Ybm _ _ _ _ W));auto.
Qed.
Lemma YdJw {F}(s t:state 64 F)data:mapped s ->YdJt s data ->evaluate(YdJr,s)=(None,t) ->YdJt t data.
Proof.
intros M(i&D&I&Fit)Run.
destruct(Ya2 _ _ _ _ Run)as(u&Put&Step).
destruct(Yuq _ _ _ _ Put)as(v&V);destruct(Yg4 _ _ _ V)as[w ->].
destruct(YbQ _ _ _ _ _ _(YdJu s _ data i D I)V Put)as(Domain&_).
rewrite(proj2 M)in Domain;apply YCC in Domain as(_&Limit);rewrite Yo in Limit by lia.
destruct(YcZ _ _ _ _ Step)as(v&A& ->).
pose proof(proj1(Ybm _ _ _ _ Put))as Loc.
assert(Iu:Ya u(strlit "i")(n2w i))by(unfold Ya;rewrite Loc;exact I).
rewrite(Ybg _ _ _ _ Iu)in A;injection A as<-.
exists(i+1);split;[apply Yat;[discriminate|unfold Ya;rewrite Loc;exact D]|].
rewrite<-word_add_n2w;split;[apply YaT|].
change(heapEnd)with 33806089704 in Limit;change(dimword 64)with 18446744073709551616;lia.
Qed.
Definition YdJx(p:prog 64):=p=YdJs \/p=YdJr \/p=YdJp \/p=YdJq.
Theorem YdJy {F}(s u:state 64 F)data p:mapped s ->YdJt s data ->reached YdJs s p u ->YdJt u data.
Proof.
intros M Init At.
assert(All:YdJx p/\ YdJt u data).
{ induction At as[|q v p u Prev IH Edge];[split;[left;reflexivity|exact Init]|].
destruct IH as([->|[->|[->| ->]]] &Cursor).
- unfold YdJs in Edge;inversion Edge;subst.
+split;[right;left;reflexivity|exact Cursor].
+split;[left;reflexivity|].
match goal with H:?r=None \/?r=Some panSem.Continue|- _=>destruct H as[->| ->]end.
*eapply(YdJw(dec_clock v));[exact(path_mapped _ _ _ _ M Prev)|exact Cursor|eassumption].
*exfalso;match goal with H:evaluate(YdJr,_)=(Some panSem.Continue,_) |- _=>exact(Ytm YdJr eq_refl _ _ _ H)end.
- unfold YdJr in Edge;inversion Edge;subst.
+split;[right;right;left;reflexivity|exact Cursor].
+split;[right;right;right;reflexivity|eapply YdJv;eassumption].
- inversion Edge.
- inversion Edge. }
exact(proj2 All).
Qed.
End QUo.
Module QOs.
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
Import QN QT QQ QaP Qh5 Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf QmM Qai QG Qhl Qgv QaeY Qoz.
Import alignment.
Import Qhf QaM QbD QDJ Qdu Qaq QkD Qhl QTl Qbv QgF Qgn Qag Qd8 QdR Qde.
Definition YdJz:= [(0,strlit "tx_regular_gas");(8,strlit "tx_state_gas_nat"); (48,strlit "tx_blob_gas_used");(16,strlit "tx_gas_used")].
Definition YdK0(p:prog 64):=match p with|Store(Op asm.Add[Var Global k;Const _])_=>bool_decide(k=strlit "bo") |_=>false end.
Example receipt_counter_sites_checked:filter YdK0(invariant_sites YL4 Yb4) =map(fun entry=>accumulate(fst entry)(snd entry))YdJz.
Proof. vm_compute;reflexivity. Qed.
Theorem YdK1 {F}(start en ret:state 64 F)lower out:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start Ybe en ->lower<=clock ret ->evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),ret) ->exists bo,FLOOKUP(globals ret)(strlit "bo")=Some(ValWord bo) /\w2n bo+88<=w2n out/\w2n out+96<=dimword 64.
Proof.
intros M B Prior Saved Visit Time Run.
pose proof(Ybit _ _ _ Run)as Earlier.
destruct(YdIk start en(lower+1)M B Prior Saved Visit ltac:(lia))as(bo&hp&Name&Heap&Old&Lim).
pose proof(YJ _ _(proj1 M)_ _ Visit)as C.
destruct(Yza en ret _ C Run)as(buf&Ret&Ptr&Bound).
unfold ValWord in Ret;injection Ret as<-;rewrite Heap in Ptr;injection Ptr as<-.
exists bo;split.
- rewrite(Yap _ _(proj1 block_output_name_checked) (Ybe,en)C eq_refl _ _ Run);exact Name.
- split;[exact Old|specialize(Bound Lim);change(w2n hp+96<=2952790016)in Bound;change(dimword 64)with 18446744073709551616;lia].
Qed.
Import QUo.
Definition YdK2 {F}(s:state 64 F)frame:= (forall p,List.In p(invariant_sites YL4 Yb4) ->YdJT p=true ->p<>YdJb ->p<>YdJp ->YdK0 p=false ->Yej Yb4 s(fun st=>holds frame(memory st))p) /\ (forall p f args,List.In p(invariant_sites YL4 Yb4) ->YdJU f=true ->f<>strlit "lst_new" ->YN p f args ->YcR Yb4 s(fun st=>holds frame(memory st))p f args).
End QOs.
Module QHp.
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
Import Qab QJ QT QN QeX QKL Qd8 QDT QbA QaeX QaP Qbv.
Open Scope N_scope.
Local Opaque Yi evaluate Ybe.
  Definition wrapper_call(f:funname)(args:list(exp 64)):bool:= (bool_decide(f=strlit "memzero") &&match args with[Var Local k;Const n]=>bool_decide(k=strlit "out") &&(w2n n=?96)|_=>false end) ||existsb(fun g=>bool_decide(f=strlit g))["account_deployable";"process_create_message";"process_message";"frame_state_gas_used"].
Example wrapper_body_checked:out_checked wrapper_call Y49=true/\ Yqn(Yh guestFn_memzero)=true/\ checked_frame_control YdJ1(frame_call(fun _=>false)0)(Yh guestFn_frame_state_gas_used)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YdK3(f:funname):=List.In f(map strlit["account_deployable";"process_create_message";"process_message"]).
    End QHp.
Module QIy.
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
Import Qab QJ QT Qaf Qf9 Qdz QU QQ Qac Qaa Qaq.
Open Scope N_scope.
Import QKL.
  Inductive top_reached {F}(root:prog 64)(start:state 64 F):prog 64->state 64 F->Prop:= |top_root:top_reached root start root start|top_seq_left p q s:top_reached root start(Seq p q)s ->top_reached root start p s|top_seq_right p q s u:top_reached root start(Seq p q)s ->evaluate(p,s)=(None,u) ->top_reached root start q u|top_branch g p q s w:top_reached root start(If g p q)s ->eval s g=Some(ValWord w) ->top_reached root start(if negb(bool_decide(w=n2w 0))then p else q)s|YdK4 x sh e p s val:top_reached root start(Dec x sh e p)s ->eval s e=Some val ->sh=shape_of val ->top_reached root start p(set_var x val s) |top_cont key sh f args q s body ls rt val u:top_reached root start(DecCall key sh f args q)s ->QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->shape_of val=sh ->shape_of val=rt ->top_reached root start q(set_var key val(set_locals(locals s)u)).
Arguments top_root {F root start}.
Arguments top_seq_left {F root start}.
Arguments top_seq_right {F root start}.
Arguments top_branch {F root start}.
Arguments YdK4 {F root start}.
Arguments top_cont {F root start}.
Lemma YdK5 {F}{root}{start:state 64 F}{p s}:top_reached root start p s ->reached root start p s.
Proof.
induction 1;[apply reached_root|..];(eapply reached_child;[exact IHtop_reached|]);first[apply seq_left_run|apply seq_right_run;eassumption|apply branch_run;eassumption|apply dec_run;eassumption|eapply continuation_run;eassumption].
Qed.
Lemma YdK6 {F} root(start:state 64 F)p s q u:top_reached root start p s ->top_reached p s q u ->top_reached root start q u.
Proof.
intros Head Tail;induction Tail;[exact Head|eapply top_seq_left;exact IHTail|eapply top_seq_right;[exact IHTail|eassumption] |eapply top_branch;[exact IHTail|eassumption]|eapply YdK4;[exact IHTail|eassumption|eassumption]|eapply top_cont;[exact IHTail|eassumption..]].
Qed.
Section TopFrame.
Context {F:Type}(root:prog 64)(start:state 64 F)(a o:word 64)(w:word_lab 64).
Hypothesis M:mapped start.
Hypothesis Below:w2n a+8<=w2n o.
Hypothesis Fit:w2n o+96<=dimword 64.
Variable allow:funname->list(exp 64)->bool.
Hypothesis Calls:forall p st f args pc ls sh v u,top_reached root start p st ->YN p f args ->allow f args=true ->Ya st(strlit "out")o ->QJ.entry_call st f args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory st a=w ->memory u a=w.
Ltac triv:=match goal with H:(_,_)=(_,_)|-_=>injection H as<- <- end;split;[cbn[memory empty_locals set_locals set_clock];assumption|intros Hn;first[assumption|discriminate Hn]].
Lemma YdK7 p:out_checked allow p=true ->forall s t r,top_reached root start p s ->evaluate(p,s)=(r,t) ->YYG r ->YdJ0 a o w s ->memory t a=w/\(r=None ->Ya t YdIy o).
Proof.
induction p;cbn[out_checked];intros Q st t r R E Good(Out&Live);try discriminate Q;pose proof E as E0;pose proof(YJ _ _(proj1 M)_ _(YdK5 R))as C;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- triv.
- apply andb_true_iff in Q as[K B];apply YdIz in K.
destruct(eval st e)as[val|]eqn:V;[|triv];destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|triv].
destruct(evaluate(p,_))as[o' u]eqn:Body;injection E as<- <-.
assert(In:YdJ0 a o w(set_var m val st)).
{ split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact Out]|exact Live]. }
destruct(IHp B _ _ _(YdK4 _ _ _ _ _ _ R V S)Body Good In)as(L&H).
split;[exact L|intros ->;specialize(H eq_refl);unfold Ya in*;cbn[set_locals locals]].
destruct(FLOOKUP(locals st)m);rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
- destruct v;[|discriminate Q];apply YdIz in Q.
destruct(eval st e)as[val|];[|triv];destruct(is_valid_value _ _ _ _);[|triv];injection E as<- <-.
split;[exact Live|intros _;unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence].
- repeat match type of Q with context[match ?x with _=>_ end]=>destruct x;try discriminate Q end.
apply andb_true_iff in Q as[K Cb];apply bool_decide_spec in K;match type of K with ?k=_=>subst k end;apply N.leb_le in Cb.
destruct(eval st(Op asm.Add[Var Local YdIy;Const w0]))as[[[dst]| |]|]eqn:A;try solve[triv].
destruct(eval st e0)as[val|];[|triv].
destruct(mem_stores _ _ _ _)as[mem|];injection E as<- <-;[|split;[exact Live|intros _;exact Out]].
pose proof A as A1;cbn[eval extra.OPT_MMAP]in A1;unfold Ya in Out;rewrite Out in A1;cbn in A1.
injection A1 as Dst;rewrite(proj1 WORD_ADD_0)in Dst.
assert(Low:w2n o<=w2n dst).
{ rewrite<-Dst,<-(n2w_w2n w0),Yo by lia;lia. }
split;[|intros _;exact Out].
rewrite(Ys6 st _ _ e0 dst(w2n o) (path_mapped _ _ _ _ M(YdK5 R))A Low E0 a ltac:(lia));exact Live.
- apply andb_true_iff in Q as[A B];destruct(evaluate(p1,st))as[o1 u]eqn:L.
destruct o1 as[x|].
+injection E as<- <-;exact(IHp1 A _ _ _(top_seq_left _ _ _ R)L Good(conj Out Live)).
+destruct(IHp1 A _ _ _(top_seq_left _ _ _ R)L Logic.I(conj Out Live))as[L1 H1].
exact(IHp2 B _ _ _(top_seq_right _ _ _ _ R L)E Good(conj(H1 eq_refl)L1)).
- apply andb_true_iff in Q as[A B];destruct(eval st e)as[[[ww]| | ]|]eqn:G;try solve[triv].
pose proof(top_branch _ p1 p2 _ _ R G)as BR.
destruct(negb _);[exact(IHp1 A _ _ _ BR E Good(conj Out Live))|exact(IHp2 B _ _ _ BR E Good(conj Out Live))].
- lazymatch type of R with top_reached _ _(Call ?x _ _)_=>destruct x as[[[[kind key]|] [handler|]]|]end;try destruct kind;try discriminate Q.
all:try(apply andb_true_iff in Q as[K Q];apply YdIz in K).
all:destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|triv].
all:destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|triv].
all:destruct(clock st=?0)eqn:Cl;[triv|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
all:assert(Entry:entry_call st m l pc ls sh)by(exists vs;auto).
all:rewrite C in L;destruct(evaluate(pc,_))as[res u]eqn:B.
all:destruct res as[[| | | |v| |]|];try solve[injection E as<- <-;contradiction].
all:pose proof(Calls _ _ _ _ _ _ _ _ _ R(conj eq_refl eq_refl)Q Out Entry B Live)as D.
all:repeat match type of E with context[if ?b then _ else _]=>destruct b end;injection E as<- <-.
all:split;[exact D|intros Hn;try discriminate Hn;unfold Ya in*;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;try destruct(decide _);congruence].
- apply andb_true_iff in Q as[Q B];apply andb_true_iff in Q as[K Af];apply YdIz in K.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V;[|triv].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|triv].
destruct(clock st=?0)eqn:Cl;[triv|apply N.eqb_neq in Cl];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st m0 l pc ls sh)by(exists vs;auto).
rewrite C in L;destruct(evaluate(pc,_))as[res u]eqn:Run.
destruct res as[[| | | |v| |]|];try solve[injection E as<- <-;contradiction].
pose proof(Calls _ _ _ _ _ _ _ _ _ R(conj eq_refl eq_refl)Af Out Entry Run Live)as D.
destruct(_&&_)%bool eqn:Sh;[|triv];apply andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[res z]eqn:Body;injection E as<- <-.
lazymatch type of Body with evaluate(_,?x)=_=>assert(In:YdJ0 a o w x)end.
{ split;[unfold Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact D]. }
destruct(IHp B _ _ _(top_cont _ _ _ _ _ _ _ _ _ _ _ R Entry Run S T)Body Good In)as(L1&H1).
split;[exact L1|intros ->;specialize(H1 eq_refl);unfold Ya in*;cbn[set_locals locals]].
destruct(FLOOKUP(locals st)m);rewrite ?FLOOKUP_UPDATE,?DOMSUB_FLOOKUP_THM;destruct(decide _);congruence.
- destruct(eval st e);[destruct(_<=?_)|];triv.
Qed.
Theorem YdK8 p s t v:out_checked allow p=true ->top_reached root start p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->Ya s YdIy o ->memory s a=w ->memory t a=w.
Proof. intros Q R E Out Live;exact(proj1(YdK7 p Q s t _ R E Logic.I(conj Out Live))). Qed.
End TopFrame.
End QIy.
Module QK1.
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
Import Qab QJ QT QN Qaf QU QQ Qac Qaq QKL Qd8 QdR Qad Qax QaB Qacx QDT QaeX QaP Qak QdF Qbv QG.
Open Scope N_scope.
Local Opaque Yi evaluate Ybe.
Import QHp QIy.
  Lemma YdK9 {F}(en x:state 64 F)(a o:word 64):w2n a+8<=w2n o ->w2n o+96<=dimword 64 ->code x=Yi ->top_reached Ybe en Y49 x -> (forall p st f args pc ls sh v u,YdK3 f ->top_reached Ybe en p st ->YN p f args ->QJ.entry_call st f args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) ->forall p st f args pc ls sh v u,top_reached Y49 x p st ->YN p f args ->wrapper_call f args=true ->Ya st(strlit "out")o ->QJ.entry_call st f args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory st a=memory x a ->memory u a=memory x a.
Proof.
intros Below Fit Cx Body Driver p st f args pc ls sh v u R Here Allow Out Entry Run Live.
pose proof(YJ _ _ Cx _ _(YdK5 R))as Cs.
unfold wrapper_call in Allow;apply orb_true_iff in Allow as[Zero|Helper].
- apply andb_true_iff in Zero as[Z Shape];apply bool_decide_spec in Z;subst f.
repeat match type of Shape with context[match ?x with _=>_ end]=>destruct x;try discriminate Shape end.
apply andb_true_iff in Shape as[K N];apply bool_decide_spec in K;apply N.eqb_eq in N;match type of K with ?k=_=>subst k end.
destruct Entry as(vs&A&L&Tick).
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Out;rewrite Out in A;cbn in A;injection A as<-.
unfold lookup_code in L;rewrite Cs,YYE in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
match type of N with w2n ?c=_=>rewrite<-(n2w_w2n c),N in Run end.
lazymatch type of Run with evaluate(_,?st0)=_=>set(entry:=st0)in Run end.
assert(D:Ya entry(strlit "dst")o)by reflexivity.
assert(Nw:Ya entry(strlit "n")(n2w 96))by reflexivity.
destruct(YdAT entry o 96 a D Nw ltac:(change(128<18446744073709551616);lia)ltac:(lia) (or_introl Below))as[W B].
assert(Ce:code entry=Yi)by exact Cs.
assert(Layout:YcLw(Yh guestFn_memzero)entry a 0).
{ split;[intros e value s0 dst val Rch _;exact(W e value s0 dst val Rch)|intros e value s0 dst Rch _;exact(B e value s0 dst Rch)]. }
rewrite(YcLy _ _ _ _ Ce Layout(Yh guestFn_memzero,entry)(reached_root _ _) (proj1(proj2 wrapper_body_checked))_ _ Run(N.le_0_l _)).
exact Live.
- apply existsb_exists in Helper as(g&In&Eq);apply bool_decide_spec in Eq;subst f.
destruct In as[<-|[<-|[<-|[<-|[]]]]].
1-3:lazymatch type of Here with YN _ ?f _=>rewrite(Driver p st f args pc ls sh v u ltac:(cbn[YdK3 map List.In];tauto) (YdK6 _ _ _ _ _ _ Body R)Here Entry Run);exact Live end.
pose proof Entry as(vs&_&L&_).
assert(Fn:FLOOKUP Yi(strlit "frame_state_gas_used")=Some([(strlit "e",One)],(Yh guestFn_frame_state_gas_used,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ Cs Fn L)as ->.
exact(YdJ4(Yh guestFn_frame_state_gas_used)(set_locals ls(dec_clock st)) (Yja a(memory x a))(fun _=>false)0 _ Cs ltac:(intros f0 vs0 p0 ls0 rt0 Bad;discriminate Bad) (proj2(proj2 wrapper_body_checked))_ _ v(reached_root _ _)Run Live).
Qed.
  Theorem YdKA {F}(en ret:state 64 F)(out a:word 64):mapped en ->evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),ret) ->w2n a+8<=w2n out ->w2n out+96<=dimword 64 -> (forall p st f args pc ls sh v u,YdK3 f ->top_reached Ybe en p st ->YN p f args ->QJ.entry_call st f args pc ls sh ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a) ->memory ret a=memory en a.
Proof.
intros M Run Below Fit Driver.
pose proof(Ybit _ _ _ Run)as Spent.
destruct(Yza en ret _(proj1 M)Run)as(o&V&Hp&_);unfold ValWord in V;injection V as<-.
pose proof Run as Run0.
rewrite(proj1 wrapper_allocation)in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&value&mid&u&Args&Look&Call&Tail&Ret).
change(Some[ValWord(n2w 96:word 64)]=Some vs)in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
pose proof Look as Look0.
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YdX entry mid(n2w 96)value(proj1 M)eq_refl Call)as(p&Heap&_&_& -> &Mem&_).
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord p))in Heap;rewrite Hp in Heap;injection Heap as<-.
set(x:=set_var(strlit "out")(ValWord out)(set_locals(locals en)mid))in Tail.
assert(Body:top_reached Ybe en Y49 x).
{ assert(Root:top_reached Ybe en(DecCall(strlit "out")One(strlit "alloc")[Const(n2w 96)]Y49)en).
{ pose proof(@top_root F Ybe en)as R0;rewrite(proj1 wrapper_allocation)in R0 at 2.
refine(top_seq_right _ _ _ _ R0 _);rewrite evaluate_eqn;reflexivity. }
eapply top_cont;[exact Root|exists[ValWord(n2w 96)];split;[reflexivity|split;[exact Look0|lia]]|exact Call|reflexivity|reflexivity]. }
assert(Outx:Ya x(strlit "out")out)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]).
assert(Mx:mapped x)by exact(path_mapped _ _ _ _ M(YdK5 Body)).
pose proof(YdK9 en x a out Below Fit(proj1 Mx)Body Driver)as Calls.
pose proof(YdK8 Y49 x a out(memory x a)Mx Below Fit wrapper_call Calls Y49 x u _(proj1 wrapper_body_checked)top_root Tail Outx eq_refl)as Kept.
subst ret;unfold YcU;cbn[memory set_locals];rewrite Kept;unfold x;cbn[memory set_var set_locals];rewrite Mem;reflexivity.
Qed.
End QK1.
Module QK9.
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
Import Qab QJ QT QN QU QKL Qd8 Qad QDT QaP Qbv QG.
Open Scope N_scope.
Local Opaque Yi evaluate Ybe.
Import QIy QKL Qae.
Import alignment.
Local Opaque Y49.
  Definition zero_call:=match Y49 with Seq z _=>z|_=>Skip end.
Definition YdKB:=match Y49 with Seq _ d=>d|_=>Skip end.
Definition YdKC:=match YdKB with Dec _ _ _ b=>b|_=>Skip end.
Definition YdKD:=match YdKC with Seq i _=>i|_=>Skip end.
Definition YdKE:=match YdKC with Seq _ r=>r|_=>Skip end.
Definition branch_guard:=match YdKD with If g _ _=>g|_=>Const(n2w 0)end.
Definition YdKF:=match YdKD with If _ d _=>d|_=>Skip end.
Definition YdKG:=match YdKD with If _ _ e=>e|_=>Skip end.
Definition YdKH:=match YdKF with DecCall _ _ _ a _=>a|_=>[]end.
Definition YdKI:=match YdKF with DecCall _ _ _ _ t=>t|_=>Skip end.
Definition YdKJ:=match zero_call with Call k _ _=>k|_=>None end.
Fixpoint dep_ahead(p:prog 64):bool:=match p with|DecCall _ _ f _ b=>bool_decide(f=strlit "account_deployable")||dep_ahead b|Call _ f _=>bool_decide(f=strlit "account_deployable") |Seq a b|If _ a b=>dep_ahead a||dep_ahead b|Dec _ _ _ b=>dep_ahead b|_=>false end.
Local Transparent Y49.
Example wrapper_spine:Y49=Seq zero_call YdKB/\YdKB=Dec(strlit "frame")One(Const(n2w 0))YdKC/\ YdKC=Seq YdKD YdKE/\YdKD=If branch_guard YdKF YdKG/\ YdKF=DecCall(strlit "dep")One(strlit "account_deployable")YdKH YdKI/\ zero_call=Call YdKJ(strlit "memzero")[Var Local(strlit "out");Const(n2w 96)] /\YdKJ=Some(None,None) /\ dep_ahead zero_call=false/\dep_ahead YdKE=false/\dep_ahead YdKG=false/\dep_ahead YdKI=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Y49 zero_call YdKB YdKC YdKD YdKE branch_guard YdKF YdKG YdKH YdKI YdKJ.
Definition YdKK {F}(en s:state 64 F)(out:word 64):=Ya s(strlit "out")out/\(exists hs,Yn s hs/\aligned 3 hs/\w2n out<=w2n hs<=w2n Yy) /\ FLOOKUP(globals s)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\FLOOKUP(globals s)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\ memaddrs s=memaddrs en/\be s=be en/\(forall a,w2n a+8<=w2n out ->memory s a=memory en a).
Lemma Yb3R {F}(en u:state 64 F)out body ls rt val:code en=Yi ->Yn en out ->w2n out<=w2n Yy ->QJ.entry_call en(strlit "alloc")[Const(n2w 96)]body ls rt ->evaluate(body,set_locals ls(dec_clock en))=(Some(panSem.Return val),u) ->YdKK en(set_var(strlit "out")val(set_locals(locals en)u))out.
Proof.
intros C Hp Lim(vs&A&L&Tick)Run.
change(Some[ValWord(n2w 96:word 64)]=Some vs)in A;injection A as<-.
assert(D:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Be.
lazymatch type of Run with evaluate(_,?st)=_=>destruct(YdX st u(n2w 96)val C eq_refl Run)as(p&Heap&Room&Hi& -> &Mem&G)end.
change(FLOOKUP(globals en)(strlit "heap_ptr")=Some(ValWord p))in Heap;unfold Yn in Hp;rewrite Hp in Heap;injection Heap as<-.
unfold YdKK,Ya,Yn;cbn[set_var set_locals locals globals memory memaddrs be].
rewrite G;cbn[set_locals dec_clock set_clock globals]in*.
split;[rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|congruence]|].
split;[exists(Yab out(n2w 96));rewrite FLOOKUP_UPDATE;destruct(decide _);[|congruence];split;[reflexivity|split;[apply aligned_align|]]|].
{ pose proof(Room ltac:(lia))as R;rewrite w2n_n2w,N.mod_small in R by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite !FLOOKUP_UPDATE;destruct(decide _);[discriminate|];destruct(decide _);[discriminate|].
split;[reflexivity|split;[reflexivity|split;[exact Dom|split;[exact Be|intros a _;rewrite Mem;reflexivity]]]].
Qed.
Ltac spine_rw H:=destruct wrapper_spine as(S1&S2&S3&S4&S5&S6&_);first[rewrite S1 in H|rewrite S2 in H|rewrite S3 in H|rewrite S4 in H|rewrite S5 in H|idtac].
End QK9.
Module QJJ.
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
Import QT QN QU Qj4 QbL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC QQ QJ Qaf QDT.
Import QbA Qao Qw4 Qow Qd2 Qr0 QrI Qus QGW Qo6 QcQ Ql7 Qv2 QmR Qav QDy QHX QHa QcV ProtectedGlobal QCC QfO QHY.
Import Parameters.
Import alignment.
Local Opaque YuI YxP YIu YdGL strip_decs ld Y5y YYj.
Lemma YdKL {F} name sh e p(s t:state 64 F)x:evaluate(Dec name sh e p,s)=(Some(Exception evm_tag x),t) ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(Some(Exception evm_tag x),u) /\ t=set_locals(res_var(locals u)(name,FLOOKUP(locals s)name))u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[v|];[|discriminate].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate].
destruct(evaluate(p,_))as[r u]eqn:B;intros[= -> <-];exists v,u;auto.
Qed.
Example finish_tail_quiet:evm_free YeY(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YIu))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma scratch_order_up cap cap' g:cap<=cap' ->Yeq cap g ->Yeq cap' g.
Proof. intros L(fp&sp&F1&S1&O);exists fp,sp;repeat split;try assumption;lia. Qed.
  Import Qm4 Qo6 Ql7 QmR.
Local Lemma direct_decl_frame {F} name sh e p(s t:state 64 F)value:evaluate(Dec name sh e p,s)=(Some(Exception evm_tag value),t) ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(Some(Exception evm_tag value),u) /\ memory t=memory u/\ globals t=globals u.
Proof.
intros E;destruct(YdKL _ _ _ _ _ _ _ E)as(v&u&V&S&Run& ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.
Theorem marked_finish_child_evm_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:YdA7 Rr fs_ok)root(start s t:state 64 F)base oev ocont rec ev x:code start=Yi ->Yqn root=true ->decls_good Ypa root=true ->Ys9 Ypa start ->YMx start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yh guestFn_finish_child)s ->mapped s ->Yxb s base oev ocont rec ev ->Yeq(w2n rec)(globals s) ->rec<>base -> (forall p w rec,Rr p w ->YZJ p=true ->excludes_site YEi neutral p=true ->check_live false p=true ->Yq8 p ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->Yeq(w2n rec)(globals w) ->Y8Q p w) ->evaluate(Yh guestFn_finish_child,s)=(Some(Exception evm_tag x),t) ->exists rec' ev',Yxb t base oev ocont rec' ev' /\Yeq(w2n rec')(globals t).
Proof.
intros C0 Qr Dr Gs Es Sub R0 Map Placed Order NotBase ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp&SLp&SXq&SLq&SXt&SLt).
destruct finish_fragments as(Fp&Dp&Xp&Np&Kr&Kp&Km&Kmm&Fq&Dq&Xq&Nq&Km' &Kmm' &Ft&Dt&Xt&Tail).
assert(GlR:forall p w,reached root start p w ->Ys9 Ypa w)by(intros p w P;exact(proj1(YcMW Ypa guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YMx w).
{ intros p w P;destruct Es as(y&Gy&Sy);pose proof(Yd9e root start p w _ _ P Gy)as Hg;destruct Hg as(z&Gz&Sz);exists z;split;[exact Gz|congruence]. }
pose proof Placed as(Ev&Cc&Chain&O0&O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as H1;destruct H1 as(v1&u1&V1&S1&E1&Dm1&Dg1);clear E.
cbn[eval]in V1;rewrite Cc in V1;injection V1 as<-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as H2;destruct H2 as(v2&u2&V2&S2&E2&Dm2&Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as H3;destruct H3 as(v3&u3&V3&S3&E3&Dm3&Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(YdGM st rec0 0 v3 parent ltac:(hw)V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as H4;destruct H4 as(v4&u4&V4&S4&E4&Dm4&Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(YdGM st rec0 16 v4 kind ltac:(hw)V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as H5;destruct H5 as(v5&u5&V5&S5&E5&Dm5&Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as H6;destruct H6 as(v6&u6&V6&S6&E6&Dm6&Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as H7;destruct H7 as(v7&u7&V7&S7&E7&Dm7&Dg7);clear E6.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as H8;destruct H8 as(v8&u8&V8&S8&E8&Dm8&Dg8);clear E7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as H9;destruct H9 as(v9&u9&V9&S9&E9&Dm9&Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as H10;destruct H10 as(v10&u10&V10&S10&E10&Dm10&Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as H11;destruct H11 as(v11&u11&V11&S11&E11&Dm11&Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1(eq_trans Dm2(eq_trans Dm3(eq_trans Dm4(eq_trans Dm5(eq_trans Dm6(eq_trans Dm7(eq_trans Dm8(eq_trans Dm9(eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1(eq_trans Dg2(eq_trans Dg3(eq_trans Dg4(eq_trans Dg5(eq_trans Dg6(eq_trans Dg7(eq_trans Dg8(eq_trans Dg9(eq_trans Dg10 Dg11))))))))))).
enough(Final:exists pr pa,Yxb u11 base oev ocont pr pa/\Yeq(w2n pr)(globals u11)).
{ destruct Final as(pr&pa&Pl&Rest);exists pr,pa;rewrite Gend.
split;[exact(YK8 _ _ _ _ _ _ _ Mend Gend Pl)|].
exact Rest. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq YuI(Seq Y5y(Seq YYj(Seq YxP(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YIu))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq YuI(Seq Y5y(Seq YYj(Seq YxP(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YIu))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(Cw:code w=Yi)by exact C.
assert(Pw:Yxb w base oev ocont rec0 ev0)by exact(YK8 s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Ow:Yeq(w2n rec0)(globals w))by exact Order.
assert(Wrec:Ya w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:Ya w(strlit "parent")parent)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 ->YLT rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold YLT,YcM6;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(Rpre:reached root start YuI w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr YuI w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(Fin:exists rec' ev',Yxb u11 base oev ocont rec' ev' /\Yeq(w2n rec')(globals u11)).
{ pose proof(YLj _ _ _ _ _ E11)as Sc1;destruct Sc1 as[(r' &Er&A1)|(y1&A1&E12)].
- injection Er as<-.
pose proof(YdA4 YuI w w u11 YuI _ base oev ocont rec0 ev0 Cw(Y4r root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF YuI w rec0 RrPre Fp SXp SLp YdGN(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1&_).
exists rec0,ev0;split;[exact P1|exact(Y08 YuI w u11(w2n rec0)_ Cw ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(intros k In;cbn[YJJ List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)].
- pose proof(YdA4 YuI w w y1 YuI None base oev ocont rec0 ev0 Cw(Y4r root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF YuI w rec0 RrPre Fp SXp SLp YdGN(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1&Keep1).
pose proof(Y08 YuI w y1(w2n rec0)_ Cw ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(intros k In;cbn[YJJ List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)as O1.
assert(Lk:forall key,keeps_local key YuI=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)by(intros key K;exact(YeN key(YuI,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:Ya y1(strlit "rec")rec0)by(unfold Ya;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:Ya y1(strlit "parent")parent)by(unfold Ya;rewrite(Lk _ Kp);exact Wpar).
assert(G0:Yl y1 rec0 0=panSem.Word parent)by(unfold Yl;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:Yl y1 rec0 16=panSem.Word kind)by(unfold Yl;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
pose proof(YLj _ _ _ _ _ E12)as Sc2;destruct Sc2 as[(r' &Er&A2)|(y2&A2&E13)].
{ exfalso;injection Er as<-.
assert(Cy1:code y1=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(Yj1(Y5y,y1)Cy1 ltac:(vm_compute;reflexivity)_ _ A2 x eq_refl). }
pose proof(YLj _ _ _ _ _ E13)as Sc3;destruct Sc3 as[(r' &Er&A3)|(y3&A3&E14)].
{ exfalso;injection Er as<-.
assert(Cy2:code y2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ A2),(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(Yj1(YYj,y2)Cy2 ltac:(vm_compute;reflexivity)_ _ A3 x eq_refl). }
pose proof(YdA5 y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)as Hpop.
destruct Hpop as(prev' &m48' &m56' &P3&Gap' &_&_&_&_&_&_).
pose proof(YcM1 _ _ _ _ A2)as Hy2;destruct Hy2 as(e2&_&Y2).
pose proof(YcM1 _ _ _ _ A3)as Hy3;destruct Hy3 as(e3&_&Y3).
assert(O3:Yeq(w2n prev')(globals y3)).
{ apply(scratch_order_up(w2n rec0));[destruct(YtQ ev0 Rd);lia|].
destruct O1 as(fp&sp&Fo1&So1&Oo);exists fp,sp;rewrite Y3,Y2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);exact(conj Fo1(conj So1 Oo)). }
assert(Ry3:reached root start(Seq YxP(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YIu)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
assert(Rpost:reached root start YxP y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr YxP y3).
{ eapply Cl;[|apply seq_left_run|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
assert(Cy3:code y3=Yi)by exact(YJ _ _ C0 _ _ Ry3).
pose proof(YLj _ _ _ _ _ E14)as Sc4;destruct Sc4 as[(r' &Er&A4)|(y4&A4&E15)].
+injection Er as<-.
pose proof(YdA4 YxP y3 y3 u11 YxP _ base oev ocont prev' parent Cy3(Y4r root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3(ResF YxP y3 prev' RrPost Fq SXq SLq YdGO(proj1(proj2 P3))O3)A4)as Hq;destruct Hq as(P4&_).
exists prev',parent;split;[exact P4|exact(Y08 YxP y3 u11(w2n prev')_ Cy3 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(intros k In;cbn[YJJ List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)O3 A4 I)].
+exfalso.
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YIu))y4)by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
exact(Yj1(_,y4)(YJ _ _ C0 _ _ Ry4)finish_tail_quiet _ _ E15 x eq_refl). }
destruct Fin as(rec' &ev' &Pf&Of).
exists rec',ev';split;[refine(YK8 u11 _ _ _ _ _ _ _ _ Pf);reflexivity|exact Of].
Qed.
End QJJ.
Module QMi.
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
Import QT QN QU Qj4 QbL.
Import list.
Import finite_map alist.
Import Qhh QbL QU QJ.
Open Scope N_scope.
  Definition YdKM:=List.map strlit["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"].
Lemma YdKN:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun k=>(k,One))YdKM,(Yh guestFn_start_child,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YdKO {A B}(R:A->B->Prop)x xs vs:LIST_REL R(x::xs)vs ->exists y ys,vs=y::ys/\R x y/\LIST_REL R xs ys.
Proof. inversion 1;subst;eauto. Qed.
Lemma YdKP {A B}(R:A->B->Prop)vs:LIST_REL R[]vs ->vs=[].
Proof. inversion 1;reflexivity. Qed.
Theorem YdKQ {F}(s:state 64 F)(vs:list(v 64))pc ls rt:code s=Yi ->lookup_code(code s)(strlit "start_child")vs=Some(pc,(ls,rt)) ->pc=Yh guestFn_start_child/\exists a b c d e f g h,vs=[ValWord a;ValWord b;ValWord c;ValWord d;ValWord e;ValWord f;ValWord g;ValWord h] /\ ls=FEMPTY|++ZIP(YdKM,vs).
Proof.
intros C L;unfold lookup_code in L;rewrite C,YdKN in L.
destruct(_&&_)%bool eqn:B in L;[|discriminate L];injection L as<- <- _;split;[reflexivity|].
apply Bool.andb_true_iff in B as(_&B);apply bool_decide_spec in B;cbn[List.map YdKM]in B.
do 8(let y:=fresh "y" in let S:=fresh "S" in let W:=fresh "W" in let B2:=fresh "Bn" in destruct(YdKO _ _ _ _ B)as(y& ? & -> &S&B2);clear B;rename B2 into B;cbn[snd]in S;destruct(YfD y(eq_sym S))as(W& ->)).
rewrite(YdKP _ _ B).
do 8 eexists;split;reflexivity.
Qed.
Theorem YdKR {F}(s:state 64 F)args pc ls rt:code s=Yi ->entry_call s(strlit "start_child")args pc ls rt ->let e:=set_locals ls(dec_clock s)in pc=Yh guestFn_start_child/\exists a b c d x f g h,extra.OPT_MMAP(eval s)args=Some[ValWord a;ValWord b;ValWord c;ValWord d;ValWord x;ValWord f;ValWord g;ValWord h] /\ Ya e(strlit "cm")a/\Ya e(strlit "kind")b/\Ya e(strlit "child_mark")c/\Ya e(strlit "child_mem_mark")d/\ YiW e YfT.
Proof.
intros C(vs&A&L&_)e.
destruct(YdKQ s vs pc ls rt C L)as(Pc&a&b&c&d&x&f&g&h& -> & ->).
split;[exact Pc|exists a,b,c,d,x,f,g,h;split;[exact A|]].
unfold e,Ya,YiW;cbn[set_locals locals YdKM List.map ZIP].
split;[|split;[|split;[|split]]]; [rewrite FLOOKUP_FUPDATE_LIST;cbn;reflexivity..|].
intros k In;cbn[YfT List.map List.In]in In;destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]];eexists;unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;cbn;reflexivity.
Qed.
End QMi.
Module QLv.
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
Import QT Qj4 QbL.
Open Scope N_scope.
Import QsC QJ QDT Qao Qw4 Qow Qr0 Qav QDy QHa Qaq.
Import Parameters.
Import alignment.
Import LowCells Qav.
Import list.
Import alist.
Import Quw Qav.
Open Scope N_scope.
  Definition cm_w(f:funname):bool:=bool_decide(f=strlit "child_message").
Definition YdKS:list funname:=map strlit["op_dispatch"; "run_frames"; "process_message"; "process_create_message"; "child_message"; "generic_create";
"op_create"; "op_create2"; "generic_call"; "op_call"; "op_callcode"; "op_delegatecall"; "op_staticcall";
"process_message_call"; "process_unchecked_system_transaction"; "process_checked_system_transaction";
"process_transaction"; "process_general_purpose_requests"; "execute_block"; "run_attempt"; "attempt_l1";
"attempt_l2"; "attempt_l3"; "attempt_l4"; "attempt_l5"; "attempt_l6"; "attempt_l7";
"verify_stateless_new_payload"; "main"].
Definition YdKT(f:funname):bool:=negb(existsb(fun g=>bool_decide(g=f))YdKS).
Example cm_table:forallb(YaF(w_call cm_w)YdKT)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Section Callee.
Context {F:Type}.
  End Callee.
Ltac cmstep:=let g:=fresh in let a:=fresh in let H:=fresh in let E:=fresh in intros g a H;cbn[YN]in H;first[(destruct H as[E _];subst;vm_compute;reflexivity)|destruct H].
End QLv.
Module Qaea.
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
Import QT QN QU Qj4 QbL.
Open Scope N_scope.
Import QsC QJ Qcs QDT Qao Qw4 Qow Qr0 QDy QHa.
Import Parameters.
Import alignment.
Import LowCells Qcs Qacx.
Import list.
Import alist.
Import Quw QMi.
Open Scope N_scope.
  Definition YdKU(f:funname):bool:=bool_decide(f=strlit "memzero").
Lemma YdKV:FLOOKUP Yi(strlit "memzero")=Some([(strlit "dst",One);(strlit "n",One)],(Yh guestFn_memzero,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YdKW {F}(s:state 64 F)(args:list(exp 64))(a:word 64):=forall d n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord n] ->w2n n+32<dimword 64/\w2n d+w2n n<=dimword 64/\(w2n a+8<=w2n d \/w2n d+w2n n<=w2n a).
Lemma YdKX {F}(s:state 64 F)f args q ls rt a:code s=Yi ->YdKU f=true ->entry_call s f args q ls rt ->YdKW s args a ->Yft q(set_locals ls(dec_clock s))a.
Proof.
intros C Wf(vs&A&L&_)Ok;unfold YdKU in Wf;apply bool_decide_spec in Wf;subst f.
unfold lookup_code in L;rewrite C,YdKV in L.
destruct(_&&_)%bool eqn:B in L;[|discriminate L];injection L as<- <- _.
apply Bool.andb_true_iff in B as(_&B);apply bool_decide_spec in B;cbn[List.map]in B.
destruct(YdKO _ _ _ _ B)as(y0&r0& -> &S0&B0);destruct(YdKO _ _ _ _ B0)as(y1&r1& -> &S1&B1);rewrite(YdKP _ _ B1)in A.
cbn[snd]in S0,S1;destruct(YfD y0(eq_sym S0))as(d& ->);destruct(YfD y1(eq_sym S1))as(n& ->).
destruct(Ok d n A)as(Fit&Room&Sep).
apply(YdAT _ d(w2n n)a);[| |exact Fit|exact Room|exact Sep];unfold Ya;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;[reflexivity|rewrite n2w_w2n;reflexivity].
Qed.
End Qaea.
Module QMd.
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
Import QT QN QU Qj4 QbL.
Open Scope N_scope.
Import QsC QJ Qcs QDT Qao Qw4 Qow Qr0 Qav QDy QHa.
Import Parameters.
Import alignment.
Import LowCells Qcs.
Import list.
Import alist.
Import Quw Qaea Qav Qbp Qkb.
Open Scope N_scope.
  Definition is_store(p:prog 64):bool:=match p with panLang.Store _ _|StoreByte _ _=>true|_=>false end.
Definition YdKY f:=bool_decide(f=strlit "scratch_alloc")||bool_decide(f=strlit "trap_with").
Example alloc_no_stores:forallb(YaF is_store YdKY)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdKZ:prog 64:=DecCall(strlit "m")One(strlit "scratch_alloc")[panLang.Const(n2w 176)] (Seq(panLang.Call(Some(None,None))(strlit "memzero")[Var Local(strlit "m");panLang.Const(n2w 176)])(panLang.Return(Var Local(strlit "m")))).
Lemma YdKa:FLOOKUP Yi(strlit "msg_new_scratch")=Some([],(YdKZ,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YdKb:FLOOKUP Yi(strlit "scratch_alloc")=Some([(strlit "n",One)],(Yh guestFn_scratch_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YdKc {F}(e:state 64 F)fp sp a:code e=Yi ->FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->(w2n a+8<=w2n fp \/w2n sp<=w2n a) ->Yft YdKZ e a.
Proof.
intros C Sp Fp Ord Out.
assert(Gen:forall q u,reached YdKZ e q u ->is_store q=true ->Yft q u a ->True)by auto.
clear Gen.
assert(Main:forall q u,reached YdKZ e q u ->is_store q=true ->exists body en,reached body en q u/\Yft body en a).
{ intros q u R Sq.
destruct(Ya5 _ _ _ _ R)as[(<- & <-)|(q1&u1&E1&R1)];[discriminate Sq|].
unfold YdKZ in E1;inversion E1;subst.
-   match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>rename En into Ent end.
assert(Al:YdKY(strlit "scratch_alloc")=true)by(vm_compute;reflexivity).
pose proof(YeP is_store YdKY alloc_no_stores _ _ _ _ _ _ C Ent Al)as X.
pose proof(YaU is_store YdKY alloc_no_stores q1(set_locals ls(dec_clock e))q u C X R1)as Off.
rewrite Sq in Off;discriminate Off.
-   match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>rename En into Ent end.
match goal with Bv:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename Bv into Bv0 end.
pose proof Ent as(vs&A&L&_);cbn[extra.OPT_MMAP eval]in A;injection A as<-.
unfold lookup_code in L;rewrite C,YdKb in L.
destruct(_&&_)%bool in L;[|discriminate L];injection L as<- <- _.
assert(Cn:code(set_locals(FEMPTY|++ZIP(List.map fst[(strlit "n",One)],[ValWord(n2w 176)]))(dec_clock e))=Yi)by exact C.
destruct(Yzk(n2w 176)_ _ _ Cn ltac:(unfold Ya;cbn[set_locals locals];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)Bv0)as(p&low&Pp&Lp&Lq&Room& -> &_&_).
change(FLOOKUP(globals e)(strlit "scratch_ptr")=Some(ValWord p))in Pp;change(FLOOKUP(globals e)(strlit "frame_mem_ptr")=Some(ValWord low))in Lp.
rewrite Sp in Pp;injection Pp as<-;rewrite Fp in Lp;injection Lp as<-.
specialize(Room Ord).
destruct(Ya5 _ _ _ _ R1)as[(<- & <-)|(q2&u2&E2&R2)];[discriminate Sq|].
inversion E2;subst.
+destruct(Ya5 _ _ _ _ R2)as[(<- & <-)|(q3&u3&E3&R3)];[discriminate Sq|].
inversion E3;subst.
match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>rename En into Em end.
assert(Mw:YdKU(strlit "memzero")=true)by(vm_compute;reflexivity).
eexists _,_;split;[exact R3|refine(YdKX _(strlit "memzero")_ _ _ _ a _ Mw Em _)].
*cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Bv0);exact C.
*intros d n Ae;cbn[extra.OPT_MMAP eval]in Ae;unfold set_var in Ae;cbn[set_locals locals]in Ae;rewrite FLOOKUP_UPDATE in Ae.
destruct(decide _)as[_|Ne];[|contradiction].
injection Ae as<- <-.
change(w2n(n2w 176:word 64))with 176 in*;pose proof(w2n_lt sp).
split;[change(dimword 64)with 18446744073709551616;lia|split;[lia|lia]].
+destruct(Ya5 _ _ _ _ R2)as[(<- & <-)|(q3&u3&E3&R3)];[discriminate Sq|inversion E3]. }
split.
- intros dst_e val_e u dst v R D V.
destruct(Main _ _ R eq_refl)as(body&en&R' &Ws);exact(proj1 Ws _ _ _ _ _ R' D V).
- intros dst_e val_e u dst R D.
destruct(Main _ _ R eq_refl)as(body&en&R' &Ws);exact(proj2 Ws _ _ _ _ R' D).
Qed.
Import QDy Qow.
Import Parameters.
Definition YdKd(f:funname):bool:=bool_decide(f=strlit "msg_new_scratch").
Definition YdKe {F}(s:state 64 F)(a:word 64):=exists fp sp,FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\ w2n fp<=w2n sp/\(w2n a+8<=w2n fp \/w2n sp<=w2n a).
  End QMd.
Module QMF.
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
Import QT QN QU Qj4 QbL.
Open Scope N_scope.
Import QsC QaO Qs0 QJ Qcs QDT Qao Qw4 Qow Qr0 QDy QHa.
Import Parameters.
Import alignment.
Import LowCells Qcs.
Import list.
Import alist.
Import Quw QMd Qbp QrL QaO Qs0 Qp8 Qk9 Qaa.
Open Scope N_scope.
  Definition YdKf(sh:shape):bool:=match sh with One=>true|_=>false end.
Definition YdKg(sh:shape):option N:=match sh with One=>Some 1|Comb l=>if forallb YdKf l then Some(N.of_nat(length l))else None|_=>None end.
Fixpoint tab_find(tab:list(varname*shape))(x:varname):option shape:=match tab with|[]=>None|(y,sh)::r=>if bool_decide(y=x)then Some sh else tab_find r x end.
Definition YdKh(tab:list(varname*shape))(N off:N)(v:exp 64):bool:= (Yd9F v&&(off+8<=?N)) ||match v with Var Local x=>match tab_find tab x with|Some sh=>match YdKg sh with Some n=>(off+8*n<=?N) &&(off+8<=?N)|None=>false end|None=>false end|_=>false end.
Fixpoint slot_only(key:varname)(tab:list(varname*shape))(N:N)(p:prog 64):bool:=match p with|panLang.Store a v=>match Yzx key a with Some off=>YdKh tab N off v|None=>false end|Seq a b|If _ a b=>slot_only key tab N a&&slot_only key tab N b|Dec k sh _ b=>negb(bool_decide(k=key)) &&match tab_find tab k with None=>true|Some sh'=>YdKf sh' &&YdKf sh end&&slot_only key tab N b|Assign Local k _=>negb(bool_decide(key=k)) |panLang.Skip|panLang.Return _|Raise _ _=>true|_=>false end.
Lemma YdKi key tab N p:slot_only key tab N p=true ->framed key p=true/\shape_checked p=true.
Proof.
induction p;cbn[slot_only framed shape_checked];intro H;try discriminate H;try(split;reflexivity).
- apply Bool.andb_true_iff in H as(_&B);exact(IHp B).
- destruct v;[|discriminate H];split;[exact H|reflexivity].
- apply Bool.andb_true_iff in H as(A&B);destruct(IHp1 A),(IHp2 B);rewrite H,H0,H1,H2;split;reflexivity.
- apply Bool.andb_true_iff in H as(A&B);destruct(IHp1 A),(IHp2 B);rewrite H,H0,H1,H2;split;reflexivity.
Qed.
Lemma one_val(v:panSem.v 64):shape_of v=One ->N.of_nat(length(flatten v))=1.
Proof. destruct v;cbn;intro H;try discriminate H;reflexivity. Qed.
Lemma YdKj(v:panSem.v 64)sh n:shape_of v=sh ->YdKg sh=Some n ->N.of_nat(length(flatten v))=n.
Proof.
intros<-;destruct v as[w|vs|nm fl];cbn[shape_of YdKg];intro H;[injection H as<-;reflexivity| |discriminate H].
destruct(forallb _ _)eqn:All;[injection H as<-|discriminate H].
rewrite map_length in*;clear -All;induction vs as[|x vs IH];[reflexivity|].
cbn[map forallb]in All;apply Bool.andb_true_iff in All as(X&R).
change(flatten(panSem.RStruct(x::vs)))with(flatten x++flatten(panSem.RStruct vs)).
rewrite app_length,Nat2N.inj_add,(one_val x)by(destruct(shape_of x);try discriminate X;reflexivity).
cbn[length];rewrite Nat2N.inj_succ,<-IH by exact R;lia.
Qed.
Lemma YdKk(a dst:word 64)ws:w2n dst+8*N.of_nat(length ws)<=dimword 64 -> (w2n a+8<=w2n dst \/w2n dst+8*N.of_nat(length ws)<=w2n a) ->misses_words a dst ws.
Proof.
revert dst;induction ws as[|w ws IH];intros dst Fit Out;[exact Logic.I|].
cbn[misses_words length]in*;rewrite Nat2N.inj_succ in Fit,Out;split.
- intro Eq;subst a;lia.
- destruct ws as[|w' ws'];[exact Logic.I|].
cbn[length]in Fit,Out,IH;rewrite Nat2N.inj_succ in Fit,Out.
assert(Step:w2n(dst+byte.bytes_in_word)%w=w2n dst+8).
{ change(byte.bytes_in_word:word 64)with(n2w 8:word 64);apply Yo;change(dimword 64)with 18446744073709551616 in*;lia. }
apply IH;cbn[length];rewrite ?Nat2N.inj_succ;rewrite Step;lia.
Qed.
Definition YdKl {F}(tab:list(varname*shape))(s:state 64 F):=forall x sh v,tab_find tab x=Some sh ->FLOOKUP(locals s)x=Some v ->shape_of v=sh.
Theorem YdKm {F} key tab N p:slot_only key tab N p=true ->forall(s:state 64 F)base a,Ya s key base ->YdKl tab s ->w2n base+N<=dimword 64 ->(w2n a+8<=w2n base \/w2n base+N<=w2n a) ->Yft p s a.
Proof.
intros Sl s base a K Ts Fit Out.
assert(Inv:forall q u,reached p s q u ->slot_only key tab N q=true/\Ya u key base/\YdKl tab u).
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
destruct(YdKi _ _ _ _ A)as(Fk&Sc).
split;[unfold Ya;rewrite(Ybf key _ Fk _ _ None H Logic.I);exact Ku|].
intros y sh' v' Ty Fy.
pose proof(YbFw y _ Sc _ _ None H Logic.I)as Ss;unfold YKo in Ss;rewrite Fy in Ss.
destruct(FLOOKUP(locals s0)y)as[v0|]eqn:F0;[|discriminate Ss];injection Ss as Ss;rewrite Ss;exact(Tu y sh' v0 Ty F0).
- apply Bool.andb_true_iff in Sq as(A&B);destruct(negb _);auto. }
split.
- intros e v u dst val R D V.
destruct(Inv _ _ R)as(Sq&Ku&Tu);cbn[slot_only]in Sq.
destruct(Yzx key e)as[off|]eqn:Fo;[|discriminate Sq].
rewrite(Yaeh key e off u base Fo Ku)in D;injection D as<-.
unfold YdKh in Sq;apply Bool.orb_true_iff in Sq as[S|S].
+apply Bool.andb_true_iff in S as(Sv&Le);apply N.leb_le in Le.
assert(Fo':w2n(base+n2w off)%w=w2n base+off)by(apply Yo;change(dimword 64)with 18446744073709551616 in*;lia).
destruct(Yd9G u v val Sv V)as(w& ->);apply YdKk;rewrite Fo';unfold ValWord;cbn[flatten length];change(N.of_nat 1)with 1;lia.
+destruct v;try discriminate S;destruct v;try discriminate S.
destruct(tab_find tab m)as[sh|]eqn:Tm;[|discriminate S].
destruct(YdKg sh)as[n|]eqn:Fw;[|discriminate S].
apply Bool.andb_true_iff in S as(L1&L2);apply N.leb_le in L1,L2.
assert(Fo':w2n(base+n2w off)%w=w2n base+off)by(apply Yo;change(dimword 64)with 18446744073709551616 in*;lia).
cbn[eval]in V;pose proof(YdKj val sh n(Tu m sh val Tm V)Fw)as Ln.
apply YdKk;rewrite Fo',Ln;lia.
- intros e v u dst R D;destruct(Inv _ _ R)as(Sq&_);discriminate Sq.
Qed.
  Lemma YdKn(ps:list(varname*shape))(vs:list(panSem.v 64))x v:LIST_REL(fun p a=>snd p=shape_of a)ps vs ->List.In(x,v)(ZIP(List.map fst ps,vs)) ->exists sh,List.In(x,sh)ps/\shape_of v=sh.
Proof.
induction 1 as[|p a ps vs Hp R IH];cbn[ZIP List.map List.In];[intros[]|].
intros[E|In];[injection E as<- <-;exists(snd p);destruct p;cbn in*;split;[left;reflexivity|congruence]|].
destruct(IH In)as(sh&I&S);exists sh;split;[right;exact I|exact S].
Qed.
Lemma YdKo {F}(s:state 64 F)f(vs:list(panSem.v 64))b(ls:fmap varname(panSem.v 64))rt ps b0 rt0:code s=Yi ->FLOOKUP Yi f=Some(ps,(b0,rt0)) ->lookup_code(code s)f vs=Some(b,(ls,rt)) ->forall x(v:panSem.v 64),FLOOKUP ls x=Some v ->exists sh,List.In(x,sh)ps/\shape_of v=sh.
Proof.
intros C T L x v Fx;unfold lookup_code in L;rewrite C,T in L.
destruct(_&&_)%bool eqn:B in L;[|discriminate L];injection L as _<- _.
apply Bool.andb_true_iff in B as(_&B);apply bool_decide_spec in B.
rewrite FLOOKUP_FUPDATE_LIST in Fx;destruct(ALOOKUP _ x)as[w|]eqn:Al in Fx;[injection Fx as<-|discriminate Fx].
apply ALOOKUP_In in Al;apply in_rev in Al;exact(YdKn _ _ _ _ B Al).
Qed.
  Definition YdKp:=match FLOOKUP Yi(strlit "child_message")with Some e=>e|None=>([],(panLang.Skip,One))end.
Definition YdKq:=Eval vm_compute in fst YdKp.
Definition cm_tab:=YdKq++[(strlit "stat",One)].
Definition cm_pm:exp 64:=match Yh guestFn_child_message with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition YdKr:prog 64:=match Yh guestFn_child_message with Dec _ _ _(DecCall _ _ _ _ r)=>r|_=>panLang.Skip end.
Example cm_shape:FLOOKUP Yi(strlit "child_message")=Some(YdKq,(Yh guestFn_child_message,One)) /\ Yh guestFn_child_message=Dec(strlit "pm")One cm_pm(DecCall(strlit "m")One(strlit "msg_new_scratch")[]YdKr) /\ slot_only(strlit "m")cm_tab 176 YdKr=true/\tab_find cm_tab(strlit "m")=None/\tab_find cm_tab(strlit "pm")=None.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdKs x sh sh':tab_find cm_tab x=Some sh ->List.In(x,sh')YdKq ->sh'=sh.
Proof.
intros T I;unfold YdKq in I;cbn[List.In]in I.
repeat(destruct I as[E|I];[injection E as<- <-;vm_compute in T;injection T as<-;reflexivity|]);destruct I.
Qed.
Theorem YdKt {F}(s:state 64 F)args q ls rt a:code s=Yi ->entry_call s(strlit "child_message")args q ls rt ->YdKe s a ->Yft q(set_locals ls(dec_clock s))a.
Proof.
intros C Entry(fp&sp&Fp&Sp&Ord&Out).
destruct cm_shape as(T&Sh&Sl&Nm&Np).
pose proof Entry as(vs&_&L&_).
pose proof(YdKo s _ vs q ls rt _ _ _ C T L)as Shp.
unfold lookup_code in L;rewrite C,T in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as Hq _ _;subst q.
set(e:=set_locals ls(dec_clock s)).
assert(Ce:code e=Yi)by exact C.
change(Yft(Dec(strlit "pm")One cm_pm(DecCall(strlit "m")One(strlit "msg_new_scratch")[]YdKr))e a).
assert(Main:forall q u,reached(Dec(strlit "pm")One cm_pm(DecCall(strlit "m")One(strlit "msg_new_scratch")[]YdKr))e q u ->is_store q=true ->exists body en,reached body en q u/\Yft body en a).
{ intros q u R Sq.
destruct(Ya5 _ _ _ _ R)as[(<- & <-)|(q1&u1&E1&R1)];[discriminate Sq|].
inversion E1;subst.
destruct(Ya5 _ _ _ _ R1)as[(<- & <-)|(q2&u2&E2&R2)];[discriminate Sq|].
inversion E2;subst.
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>rename En into Ent end.
pose proof Ent as(vs' &_&L' &_);unfold lookup_code in L';rewrite(C:code(set_var(strlit "pm")val e)=Yi),YdKa in L'.
destruct(_&&_)%bool in L';[|discriminate L'];injection L' as<- _ _.
eexists _,_;split;[exact R2|].
apply(YdKc _ fp sp a);[exact C|exact Sp|exact Fp|exact Ord|exact Out].
- match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>rename En into Ent end.
match goal with Bv:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>rename Bv into Bv0 end.
pose proof Ent as(vs' &_&L' &_);unfold lookup_code in L';rewrite(C:code(set_var(strlit "pm")val e)=Yi),YdKa in L'.
destruct(_&&_)%bool in L';[|discriminate L'];injection L' as<- <- _.
match type of Bv0 with evaluate(_,?st)=_=>destruct(Yd3c st _ fp sp _ C Sp Fp Ord Bv0)as(m& -> &Lm&Hm&_)end.
eexists _,_;split;[exact R2|].
apply(YdKm(strlit "m")cm_tab 176 YdKr Sl _ m a).
+unfold Ya,set_var;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction].
+intros x sh v Tx Fx;unfold set_var in Fx;cbn[set_locals locals]in Fx;rewrite !FLOOKUP_UPDATE in Fx.
destruct(decide _)as[<-|_];[rewrite Nm in Tx;discriminate Tx|].
destruct(decide _)as[<-|_];[rewrite Np in Tx;discriminate Tx|].
destruct(Shp x v Fx)as(sh' &I&S);rewrite S;exact(YdKs x sh sh' Tx I).
+pose proof(w2n_lt sp);change(dimword 64)with 18446744073709551616 in*;lia.
+lia. }
split.
- intros dst_e val_e u dst v R D V.
destruct(Main _ _ R eq_refl)as(body&en&R' &Ws);exact(proj1 Ws _ _ _ _ _ R' D V).
- intros dst_e val_e u dst R D.
destruct(Main _ _ R eq_refl)as(body&en&R' &Ws);exact(proj2 Ws _ _ _ _ R' D).
Qed.
End QMF.
Module Qj0.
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
Import QT QN QU Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC QQ Qag QJ Qaf Qcs QDT QbA Qao Qw4 Qow Qd2 Qr0 QrI Qus QCr QGW Qo6 QcQ QbK Ql7 Qch QmR Qav QDy QHX QHa QfO QHY Qaq.
Import Parameters.
Import alignment.
Import list.
Import alist.
Import QBF QMi Qk9 Quw QLv QMF Qv0 Qm4 QiP.
  Lemma YdKu {F} W(r0:prog 64)(s0:state 64 F)root start ok:(forall f,ok f=true ->W f=false) ->YdA7(fun p w=>reached r0 s0 p w/\reached_av W root start p w)ok.
Proof.
intros Ok p s q u(R&A)E Dc Cc;split;[exact(reached_child _ _ _ _ _ _ R E)|].
destruct p;try(apply(YdAX W root start _ _ _ _ A E);intros f a H;cbn[YN]in H;destruct H;fail).
- eapply(YdAY W);[exact A|exact E|split;reflexivity|apply Ok;eapply Cc;reflexivity].
- destruct(Dc _ _ _ _ _ eq_refl)as[->|Okf];[exact(YdAZ W root start _ _ _ _ _ _ _ A E)|].
eapply(YdAY W);[exact A|exact E|split;reflexivity|exact(Ok _ Okf)].
Qed.
  Theorem YdKv {F} W root(start:state 64 F)p tr st f args pc ls rt rec:code start=Yi -> (forall g,W g=true ->neutral g=true) ->forallb(YaF(w_call W)YmW)(functions guestAst)=true ->YdAd W root start ->YdIU W root start ->reached_av W root start p st ->W f=false ->neutral f=true ->YN p f args ->YN tr f args ->entry_call st f args pc ls rt ->excludes_site YEi neutral tr=true ->check_live false tr=true ->Yq8 tr ->FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->Yeq(w2n rec)(globals st) ->Y8Q pc(set_locals ls(dec_clock st)).
Proof.
intros C0 Wn Tab ResA Sum Ap Wf N Here Htr Entry Xs Lv Sf Cc O.
pose proof(YJ _ _ C0 _ _(Y7f _ _ _ _ _ Ap))as Cs.
assert(Edge:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
pose proof(YdAY W root start _ _ _ _ _ _ Ap Edge Here Wf)as Ae.
apply(YdIT W tr st f args pc ls rt rec Cs Wn Tab N Htr Entry Xs Lv Sf Cc O(YdAg W root start _ _ ResA Ae)).
intros p' s' g args' q ls' rt' Ap' Wg Here' Entry' ev c Ev Cc' Fr B O' Mc.
exact(Sum p' s' g args' q ls' rt'(YdAf W root start _ _ p' s' Ae Ap')Wg Here' Entry' rec ev c Ev Cc' Fr B O' Mc).
Qed.
  Definition YdKw:list funname:=List.map strlit["child_message";"memzero";"msg_new_scratch";"memcpy";"htab_new";"node_new_hashed";
"node_new_leaf";"node_new_ext";"mpt_new";"acct_new";"lst_new";"node_new_branch";"msg_new";"acct_copy";"htab_new_scratch";"lst_new_scratch"].
Definition in_wn(g:funname):bool:=existsb(fun h=>bool_decide(h=g))YdKw.
Ltac wstep Wl:=let g:=fresh "g" in let a:=fresh "a" in let Wg:=fresh "Wg" in let H:=fresh "H" in let Ne:=fresh "Ne" in intros(g&a& ? & ? &Wg&H&_&_&Ne);cbn[YN]in H;first[contradiction|exact(Ne eq_refl)|(destruct H as[?E _];subst;let Hl:=fresh in pose proof(Wl _ Wg)as Hl;vm_compute in Hl;discriminate Hl)].
  Definition YdKx:list funname:=map strlit["op_dispatch";"op_call";"op_callcode";"op_delegatecall";"op_staticcall";
"op_create";"op_create2";"generic_call";"generic_create"].
Definition Y9Y(f:funname):bool:=existsb(fun g=>bool_decide(g=f))YdKx.
Definition plain_call f args:prog 64:=panLang.Call(Some(None,None))f args.
Definition YS5 f args:bool:=excludes_site YEi neutral(plain_call f args) &&check_live false(plain_call f args).
Definition YdKy(d:option(varkind*varname)):bool:=match d with None=>true|Some(Local,_)=>true|_=>false end.
  Inductive phase:=Off|P1|P2|P3.
Definition cmk:=strlit "child_mark".
Definition cmmk:=strlit "child_mem_mark".
Definition cmv:=strlit "cm".
Definition YdKz(args:list(exp 64)):bool:=match args with[]=>true|_=>false end.
Definition launch_args(args:list(exp 64)):bool:=match args with|[Var Local a;panLang.Const k;Var Local x;Var Local y;_;_;_;_]=>bool_decide(a=cmv) &&negb(bool_decide(k=n2w 0)) &&bool_decide(x=cmk) &&bool_decide(y=cmmk)|_=>false end.
Fixpoint disp_ok(ph:phase)(p:prog 64):bool:=match ph with|P1=>match p with DecCall k One f args q=>bool_decide(k=cmmk) &&bool_decide(f=strlit "frame_mem_mark") &&YdKz args&&YS5 f args&&disp_ok P2 q|_=>false end|P2=>match p with DecCall k One f args q=>bool_decide(k=cmv) &&bool_decide(f=strlit "child_message") &&YS5 f args&&disp_ok P3 q|_=>false end|P3=>match p with Seq(panLang.Call(Some(None,None))f args)(panLang.Return _)=>bool_decide(f=strlit "start_child") &&launch_args args|_=>false end|Off=>match p with|panLang.Skip|Assign Local _ _|Raise _ _|panLang.Return _=>true|panLang.Store _ _=>negb(mark_store p) |Dec _ _ _ b=>disp_ok Off b|Seq a b|If _ a b=>disp_ok Off a&&disp_ok Off b|panLang.Call(Some(d,h))f args=>YdKy d&&negb(bool_decide(f=strlit "start_child")) &&negb(cm_w f) &&(Y9Y f||YS5 f args) &&match h with None=>true|Some(tag,(_,hb))=>bool_decide(tag=evm_tag) &&disp_ok Off hb end|DecCall k sh f args b=>if bool_decide(k=cmk)then(match sh with One=>true|_=>false end) &&bool_decide(f=strlit "scratch_mark") &&YdKz args&&YS5 f args&&disp_ok P1 b else(Y9Y f||YS5 f args) &&negb(cm_w f) &&disp_ok Off b|_=>false end end.
Example disp_table:forallb(fun d=>negb(Y9Y(fst d)) ||disp_ok Off(fst(snd(snd d))))(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example launch_keys:cmmk<>cmk/\cmv<>cmk/\cmv<>cmmk.
Proof. repeat split;intro H;inversion H. Qed.
Lemma YdL0 {F}(s:state 64 F)args b ls rt:code s=Yi ->entry_call s(strlit "child_message")args b ls rt ->b=Yh guestFn_child_message.
Proof.
intros C(vs&_&L&_);unfold lookup_code in L;rewrite C in L.
assert(T:exists ps,FLOOKUP Yi(strlit "child_message")=Some(ps,(Yh guestFn_child_message,One)))by(eexists;vm_compute;reflexivity).
destruct T as(ps&T);rewrite T in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L].
Qed.
Lemma YdL1 {F}(s:state 64 F)f args b ls rt:code s=Yi ->entry_call s f args b ls rt ->Y9Y f=true ->disp_ok Off b=true.
Proof.
intros C(vs&_&L&_)A;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[body r]]|]eqn:T;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
pose proof disp_table as All;rewrite forallb_forall in All.
pose proof(All _(Qr0.guest_table_in f _ T))as Ok;cbn[fst snd]in Ok;rewrite A in Ok;exact Ok.
Qed.
Lemma YdL2 f args:Yq8(plain_call f args).
Proof. intros k In;reflexivity. Qed.
Section Disp.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=Yi.
Hypothesis Qr:Yqn root=true.
Hypothesis Dr:decls_good Ypa root=true.
Hypothesis Gs:Ys9 Ypa start.
Hypothesis Es:YMx start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y9Y g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Tab:forallb(YaF(w_call W)YmW)(functions guestAst)=true.
Hypothesis ResA:YdAd W root start.
Hypothesis MSum:YdIU W root start.
Definition YIx(s:state 64 F):=exists rec ev,Yxb s base oev ocont rec ev/\Yeq(w2n rec)(globals s).
  Definition YdL3(s:state 64 F)(rec c v m:word 64):=Ya s cmk c/\Ya s cmmk v/\Ya s cmv m/\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) /\ FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord v) /\w2n v<=w2n m/\w2n m+176<=w2n c/\w2n c<=w2n rec.
Definition YdL4(e:state 64 F)(m v:word 64):=mapped e/\empty_word e/\scratchStart<=w2n v.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc ls sh ->Yxb s base oev ocont rec ev ->Yeq(w2n rec)(globals s) ->forall c v m,YdL3 s rec c v m ->YdL4(set_locals ls(dec_clock s))m v.
Lemma Y96(s t:state 64 F):memory t=memory s ->globals t=globals s ->YIx s ->YIx t.
Proof.
intros M G(rec&ev&P&O);exists rec,ev;split;[exact(YK8 s t _ _ _ _ _ M G P)|unfold Yeq in*;rewrite G;exact O].
Qed.
Lemma GlR p w:reached root start p w ->Ys9 Ypa w.
Proof. intros P;exact(proj1(YcMW Ypa guest_sizes_good root start p w C0 Dr Gs P)). Qed.
Lemma EsR p w:reached root start p w ->YMx w.
Proof. intros P;destruct Es as(y&Gy&Sy);destruct(Yd9e root start p w _ _ P Gy)as(z&Gz&Sz);exists z;split;[exact Gz|congruence]. Qed.
Lemma YdL5 p(s:state 64 F)f args pc ls rt o u:reached root start p s ->YN p f args ->YS5 f args=true ->entry_call s f args pc ls rt ->YIx s ->Y8Q pc(set_locals ls(dec_clock s)) ->evaluate(pc,set_locals ls(dec_clock s))=(o,u) -> (exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->YIx u.
Proof.
intros At Here Ok Entry(rec&ev&P&O)ResC Run Out.
pose proof(YJ _ _ C0 _ _ At)as Cs.
unfold YS5 in Ok;apply Bool.andb_true_iff in Ok as(Xc&Lc).
assert(N:neutral f=true)by(cbn[excludes_site plain_call]in Xc;apply Bool.andb_true_iff in Xc as(_&Xc);exact Xc).
destruct neutral_frame_globals as(Gev&Gcc).
pose proof(YTP root start s p f args pc ls rt At Here Entry)as Lift.
assert(Rb:reached root start pc(set_locals ls(dec_clock s)))by exact(Lift _ _(reached_root _ _)).
assert(Fn:YZJ pc=true).
{ unfold YZJ;rewrite(YBv(strlit "ev")neutral Gev s f args pc ls rt Cs Entry N);exact(YBv(strlit "cur_cont")neutral Gcc s f args pc ls rt Cs Entry N). }
pose proof Entry as(vs&_&L&_).
pose proof(proj2(YcMT Ypa guest_sizes_good s f vs pc ls rt Cs L))as Dg.
pose proof(YeP mark_store neutral neutral_no_mark_store s f args pc ls rt Cs Entry N)as Xm.
destruct(YdA4 pc(set_locals ls(dec_clock s))_ u pc o base oev ocont rec ev Cs(checked_callee _ _ _ _ _ _ Cs Entry)(reached_root _ _)Fn Dg Xm(GlR _ _ Rb)(EsR _ _ Rb) (YK8 s(set_locals ls(dec_clock s))_ _ _ _ _ eq_refl eq_refl P)ResC Run)as(Pu&_).
exists rec,ev;split;[exact Pu|].
assert(Synth:exists r' u',evaluate(plain_call f args,s)=(r',u') /\Yb2a r' /\globals u'=globals u).
{ destruct Entry as(vs' &A&L' &T);unfold plain_call;rewrite evaluate_eqn;cbn[evaluate_body];rewrite A,L'.
apply N.eqb_neq in T;rewrite T,fix_clock_evaluate,Run.
destruct Out as[(v& -> &Sh)|(v& ->)].
- rewrite Sh,(proj2(bool_decide_spec(rt=rt))eq_refl);cbn;eexists _,_;split;[reflexivity|split;[exact I|reflexivity]].
- cbn;eexists _,_;split;[reflexivity|split;[exact I|reflexivity]]. }
destruct Synth as(r' &u' &Run' &Hr&Gu).
pose proof(Y08(plain_call f args)s u'(w2n rec)r' Cs Xc Lc(YdL2 f args)O Run' Hr)as Ou.
unfold Yeq in*;rewrite<-Gu;exact Ou.
Qed.
Example neutral_cm:forallb(fun g=>cm_w g||YdKT g)YcMK=true/\YdKT(strlit "start_child")=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YdL6 f:neutral f=true ->cm_w f=false ->YdKT f=true.
Proof.
intros N Wc;unfold neutral in N;apply existsb_exists in N as(g&In&E);apply bool_decide_spec in E;subst g.
pose proof(proj1 neutral_cm)as T;rewrite forallb_forall in T;pose proof(T f In)as H;rewrite Wc in H;exact H.
Qed.
  Lemma YdL7(st:state 64 F)args q ls rt c fv rec:code st=Yi ->entry_call st(strlit "child_message")args q ls rt ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord c) ->FLOOKUP(globals st)(strlit "frame_mem_ptr")=Some(ValWord fv) ->w2n fv<=w2n c ->FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec) ->w2n c<=w2n rec ->Y8Q q(set_locals ls(dec_clock st)).
Proof.
intros C Entry Sp Fp Ord Cc Le.
assert(N:neutral(strlit "child_message")=true)by(vm_compute;reflexivity).
assert(Sum:forall a rec' ev',FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec') ->w2n rec'+104<=w2n ev' ->YLT rec' ev' a ->Yft q(set_locals ls(dec_clock st))a).
{ intros a rec' ev' Cc' B Ma;rewrite Cc in Cc';injection Cc' as<-.
apply(YdKt st args q ls rt a C Entry);exists fv,c;split;[exact Fp|split;[exact Sp|split;[exact Ord|right]]].
unfold YLT,YcM6 in Ma;lia. }
split.
- intros dst_e val_e u dst v rec' ev' R _ _ Ev Cc' Fr B D V a Ma.
destruct(YcML st _ args q ls rt _ u C N Entry R)as(_&Gc);rewrite Gc in Cc'.
exact(proj1(Sum a rec' ev' Cc' B Ma)_ _ _ _ _ R D V).
- intros dst_e val_e u dst rec' ev' R Ev Cc' Fr B D a Ma.
destruct(YcML st _ args q ls rt _ u C N Entry R)as(_&Gc);rewrite Gc in Cc'.
exact(proj2(Sum a rec' ev' Cc' B Ma)_ _ _ _ R D).
Qed.
Definition continues {a}(r:option(result a)):=r=None \/(exists v,r=Some(panSem.Return v)) \/(exists v,r=Some(Exception evm_tag v)).
Ltac fis H:=refine(Y96 _ _ _ _ H);reflexivity.
Ltac noc Cn:=let D:=fresh in let v:=fresh in destruct Cn as[D|[(v&D)|(v&D)]];discriminate D.
Ltac noc2 Out:=let D:=fresh in destruct Out as[D|D];[discriminate D|noc D].
Definition phase_ok(ph:phase)(s:state 64 F):Prop:=match ph with|Off=>True|P1=>exists rec c,Ya s cmk c/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord c) /\w2n c<=w2n rec|P2=>exists rec c v,Ya s cmk c/\Ya s cmmk v/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord c) /\FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord v) /\w2n c<=w2n rec|P3=>exists rec c v m,YdL3 s rec c v m end.
Lemma upd_ne(l:fmap varname(v 64))x y val:x<>y ->FLOOKUP(l|+ (x,val))y=FLOOKUP l y.
Proof. intro N;rewrite FLOOKUP_UPDATE;destruct(decide _);[contradiction|reflexivity]. Qed.
Lemma upd_eq(l:fmap varname(v 64))x val:FLOOKUP(l|+ (x,val))x=Some val.
Proof. rewrite FLOOKUP_UPDATE;destruct(decide _);[reflexivity|contradiction]. Qed.
Lemma YdL8 args:launch_args args=true ->exists k a4 a5 a6 a7,k<>n2w 0/\ args=[Var Local cmv;panLang.Const k;Var Local cmk;Var Local cmmk;a4;a5;a6;a7].
Proof.
intro T;destruct args as[|a0[|a1[|a2[|a3[|a4[|a5[|a6[|a7[|a8 r]]]]]]]]];repeat(cbn[launch_args]in T;match type of T with context[match ?x with _=>_ end]=>is_var x;destruct x end);try discriminate T.
apply Bool.andb_true_iff in T as(T&Y);apply Bool.andb_true_iff in T as(T&X);apply Bool.andb_true_iff in T as(A&K).
apply bool_decide_spec in A,X,Y;apply Bool.negb_true_iff in K.
subst;exists w,a4,a5,a6,a7;split;[intro E;subst;rewrite(proj2(bool_decide_spec _)eq_refl)in K;discriminate K|reflexivity].
Qed.
Lemma YdL9 {A B}(f:A->option B)x0 x1 x2 x3 xs y0 y1 y2 y3 ys:extra.OPT_MMAP f(x0::x1::x2::x3::xs)=Some(y0::y1::y2::y3::ys) ->f x0=Some y0/\f x1=Some y1/\f x2=Some y2/\f x3=Some y3.
Proof. cbn[extra.OPT_MMAP];destruct(f x0),(f x1),(f x2),(f x3),(extra.OPT_MMAP f xs);intro H;try discriminate H;injection H as -> -> -> -> ->;auto. Qed.
  Lemma YdLA(st:state 64 F)args o u:reached root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->reached_av W root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->launch_args args=true ->YIx st ->phase_ok P3 st ->evaluate(panLang.Call(Some(None,None))(strlit "start_child")args,st)=(o,u) -> (o=None \/continues o) ->YIx u.
Proof.
intros At Aa La I(rec0&c&v&m&Lf)E Out.
pose proof(YJ _ _ C0 _ _ At)as Cs.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;noc2 Out].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as<- _;noc2 Out].
destruct(clock st=?0)eqn:Ck;[injection E as<- _;noc2 Out|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st(strlit "start_child")args b ls rt)by(exists vs;auto).
destruct(YdKR st args b ls rt Cs Entry)as(-> &a&k' &c' &d&x&f&g&h&A' &Cm&Kd&M48&M56&Sc).
destruct(YdL8 args La)as(k&a4&a5&a6&a7&Nz& ->).
destruct(YdL9 _ _ _ _ _ _ _ _ _ _ _ A')as(E0&E1&E2&E3);cbn[eval]in E0,E1,E2,E3.
destruct Lf as(Hc&Hv&Hm&Cc0&Sp&Fp&L1&L1' &L2).
unfold Ya in Hc,Hv,Hm;rewrite Hm in E0;rewrite Hc in E2;rewrite Hv in E3;injection E0 as<-;injection E1 as<-;injection E2 as<-;injection E3 as<-.
destruct I as(rec&ev&P&O);pose proof P as(Ev&Cc&_);rewrite Cc0 in Cc;injection Cc as<-.
destruct(Sites _ st _ _ ls rt rec0 ev At(conj eq_refl eq_refl)Entry P O c v m(conj Hc(conj Hv(conj Hm(conj Cc0(conj Sp(conj Fp(conj L1(conj L1' L2)))))))))as(Me&Ew&L3).
assert(L4:w2n v<=w2n c)by lia.
pose proof(YTP root start st _ _ _ _ ls rt At(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
destruct(YcMT Ypa guest_sizes_good st _ vs _ ls rt Cs L)as(Gse&Ds).
pose proof(checked_callee _ _ _ _ _ _ Cs Entry)as Qs.
pose proof(EsR _ _ Rb)as Ese.
pose(RrS:=fun q w=>reached(Yh guestFn_start_child)(set_locals ls(dec_clock st))q w/\reached_av W root start q w).
assert(ClS:YdA7 RrS fs_ok)by(apply YdKu;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0S:RrS(Yh guestFn_start_child)(set_locals ls(dec_clock st))).
{ split;[apply reached_root|eapply(YdAY W);[exact Aa|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wsc]]. }
assert(SubS:forall q w,RrS q w ->reached(Yh guestFn_start_child)(set_locals ls(dec_clock st))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFS:forall q w rc,RrS q w ->YZJ q=true ->excludes_site YEi neutral q=true ->check_live false q=true ->Yq8 q ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->Yeq(w2n rc)(globals w) ->Y8Q q w)by(intros zq zw zr ZH;exact(YdIV W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
destruct(evaluate(Yh guestFn_start_child,_))as[o1 v1]eqn:Run.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc2 Out).
- destruct(negb _)eqn:Sh in E;[injection E as<- _;noc2 Out|];injection E as<- <-.
destruct(marked_start_child_R RrS ClS(Yh guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 m k val base oev ocont rec0 ev c v Cs Qs Ds Gse Ese SubS R0S Me Cm Kd Nz Ew Sc M48 M56 L4 L2 L3(YK8 st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Fp Sp L1 L1' Run)as(child&recn&_&Pn&On).
fis(ex_intro(fun r=>exists e,Yxb v1 base oev ocont r e/\Yeq(w2n r)(globals v1))recn(ex_intro _ child(conj Pn On))).
- injection E as<- <-;destruct Out as[D|[D|[(w&D)|(w&D)]]];try discriminate D.
injection D as -> ->.
destruct(marked_start_child_evm_R RrS ClS(Yh guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 w base oev ocont rec0 ev Cs Qs Ds Gse Ese SubS R0S Me(YK8 st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Run)as(Pn&On).
fis(ex_intro(fun r=>exists e,Yxb v1 base oev ocont r e/\Yeq(w2n r)(globals v1))rec0(ex_intro _ ev(conj Pn On))).
Qed.
Lemma YdLB p(s:state 64 F)q u:(forall g a,~YN p g a) ->~YdAV W p s q u.
Proof. intros N(g&a&ls&rt&_&H&_);exact(N g a H). Qed.
Lemma YdLC p(s:state 64 F)q u f l:YN p f l ->W f=false ->~YdAV W p s q u.
Proof.
intros Here Ncm(g&a&ls&rt&Wg&H&_);destruct p;cbn[YN]in Here,H;try contradiction;destruct Here as[->_];destruct H as[<- _];rewrite Ncm in Wg;discriminate Wg.
Qed.
Lemma YdLD k sh f a tl(s:state 64 F)u:~YdAV W(DecCall k sh f a tl)s tl u.
Proof. intros(g&b&ls&rt&_&_&_&_&Ne);exact(Ne eq_refl). Qed.
Lemma YdLE d tag key h f a(s:state 64 F)u:~YdAV W(panLang.Call(Some(d,Some(tag,(key,h))))f a)s h u.
Proof. intros(g&b&ls&rt&_&_&_&_&Ne);exact(Ne eq_refl). Qed.
Ltac dcall_pre E Cn A L Ck Entry:=rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[?vs|]eqn:A;[|injection E as<- _;noc Cn];destruct(lookup_code _ _ _)as[[?b[?ls ?rt]]|]eqn:L;[|injection E as<- _;noc Cn];destruct(clock _=?0)eqn:Ck;[injection E as<- _;noc Cn|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
Theorem YdLF(x:prog 64*state 64 F):forall ph,reached root start(fst x)(snd x) ->reached_av W root start(fst x)(snd x) ->disp_ok ph(fst x)=true ->YIx(snd x) ->phase_ok ph(snd x) ->forall r t,evaluate x=(r,t) ->continues r ->YIx t.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros ph At Aa K I Ph r t E Cn.
pose proof(YJ _ _ C0 _ _ At)as Cs.
assert(Desc:forall ph' q u,child_run p st q u ->~YdAV W p st q u ->disp_ok ph' q=true ->YIx u ->phase_ok ph' u ->forall rr v,evaluate(q,u)=(rr,v) ->continues rr ->YIx v).
{ intros ph' q u Step NE Kq Iu Pu rr v Ev Cv;exact(IH(q,u)(YOf _ _ _ _ Step)ph'(reached_child _ _ _ _ _ _ At Step)(av_child _ _ _ _ _ _ _ Aa Step NE)Kq Iu Pu rr v Ev Cv). }
  assert(Callee:forall f l pc ls rt o u,YN p f l ->entry_call st f l pc ls rt -> (Y9Y f=true \/YS5 f l=true) ->cm_w f=false ->evaluate(pc,set_locals ls(dec_clock st))=(o,u) -> (exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->YIx u).
{ intros f l pc ls rt o u Here Entry Which Ncm Run Out.
assert(Ie:YIx(set_locals ls(dec_clock st)))by fis I.
destruct Which as[Dp|Nc].
- pose proof(YdL1 st f l pc ls rt Cs Entry Dp)as Kb.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
apply(Desc Off _ _ Step(YdLC _ _ _ _ _ _ Here(Wd f Dp))Kb Ie Logic.I o u Run);destruct Out as[(v& -> &_)|(v& ->)];[right;left;exists v;reflexivity|right;right;exists v;reflexivity].
- assert(N:neutral f=true)by(unfold YS5 in Nc;apply Bool.andb_true_iff in Nc as(Xc&_);cbn[excludes_site plain_call]in Xc;apply Bool.andb_true_iff in Xc as(_&Xc);exact Xc).
assert(ResC:Y8Q pc(set_locals ls(dec_clock st))).
{ destruct I as(rec&ev&P&O);pose proof P as(_&Cc&_).
destruct(W f)eqn:Wf.
- exact(YdIW W root start C0 Wn MSum p st f l pc ls rt rec Aa Wf Here Entry Cc O).
- unfold YS5 in Nc;apply Bool.andb_true_iff in Nc as(Xc&Lc).
exact(YdKv W root start p(plain_call f l)st f l pc ls rt rec C0 Wn Tab ResA MSum Aa Wf N Here(conj eq_refl eq_refl)Entry Xc Lc(YdL2 f l)Cc O). }
exact(YdL5 p st f l pc ls rt o u At Here Nc Entry I ResC Run Out). }
destruct ph.
-   destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];cbn[disp_ok]in K;try discriminate K.
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as _<-;exact I.
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[val|]eqn:V;[|injection E as<- _;noc Cn].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- _;noc Cn].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
pose proof(Desc Off _ _(dec_run _ _ _ _ _ _ V S)ltac:(apply YdLB;intros ? ? H;exact H)K ltac:(fis I)Logic.I _ _ B Cn)as Iu.
fis Iu.
+destruct vk;[|discriminate K].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e);[|injection E as<- _;noc Cn];destruct(is_valid_value _ _ _ _);injection E as<- <-;[|noc Cn].
fis I.
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st ea)as[[[dst]| |]|]eqn:D;try(injection E as<- _;noc Cn);destruct(eval st eb)as[val|]eqn:Vv;try(injection E as<- _;noc Cn).
destruct(mem_stores _ _ _ _)as[m|]eqn:Sm;[injection E as _<-|injection E as<- _;noc Cn].
destruct I as(rec&ev&P&O);pose proof P as(Ev&Cc&Chain&_).
destruct(YcM7 st base rec ev(Yd9y st base rec ev Chain))as(B&R).
exists rec,ev;split;[|exact O].
apply(YdA1 st _ base oev ocont rec ev P);[|reflexivity|reflexivity].
intros a Cell;cbn[memory set_memory];refine(YDz a _ _ _ _ _ _ Sm).
destruct(Yd9i ea eb)eqn:G.
*exact(YdA3 st ea eb rec ev dst val a(GlR _ _ At)(EsR _ _ At)G Ev R B D Vv(YdA2 rec ev a B Cell)).
*apply Bool.negb_true_iff in K.
exact(proj1 ResA ea eb st dst val rec ev Aa G K Ev Cc R B D Vv a Cell).
+apply Bool.andb_true_iff in K as(K1&K2).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
*injection E as<- <-;exact(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply YdLB;intros ? ? H;exact H)K1 I Logic.I _ _ L Cn).
*exact(Desc Off _ _(seq_right_run _ _ _ _ L)ltac:(apply YdLB;intros ? ? H;exact H)K2(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply YdLB;intros ? ? H;exact H)K1 I Logic.I _ _ L(or_introl eq_refl))Logic.I _ _ E Cn).
+apply Bool.andb_true_iff in K as(K1&K2).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try(injection E as<- _;noc Cn).
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc Off _ _ Step ltac:(apply YdLB;intros ? ? H;exact H)K1 I Logic.I _ _ E Cn)|exact(Desc Off _ _ Step ltac:(apply YdLB;intros ? ? H;exact H)K2 I Logic.I _ _ E Cn)].
+destruct o as[[d h]|];try discriminate K.
apply Bool.andb_true_iff in K as(K&Kh);apply Bool.andb_true_iff in K as(K&Which);apply Bool.andb_true_iff in K as(K&Ncm);apply Bool.andb_true_iff in K as(Dl&_);apply Bool.negb_true_iff in Ncm.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
assert(Wh:Y9Y f=true \/YS5 f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o1 u]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc Cn).
*destruct(negb _)eqn:Sh in E;[injection E as<- _;noc Cn|].
apply Bool.negb_false_iff in Sh;apply bool_decide_spec in Sh.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl Sh))))as Iu.
destruct d as[[[]xx]|];cbn[YdKy]in Dl;try discriminate Dl.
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
exact(Desc Off _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Sh T V)ltac:(apply YdLE)Khb ltac:(fis Iu)Logic.I _ _ E Cn).
++injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->;cbn in Kh;apply Bool.andb_true_iff in Kh as(Te&_);apply bool_decide_spec in Te;subst label.
rewrite(proj2(bool_decide_spec(evm_tag=evm_tag))eq_refl)in Tag;discriminate Tag.
-- injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->.
refine(Y96 u _ _ _(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
+dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
destruct(bool_decide(x=cmk))eqn:Xc.
*apply bool_decide_spec in Xc;subst x.
apply Bool.andb_true_iff in K as(K&Kq);apply Bool.andb_true_iff in K as(K&Nc);apply Bool.andb_true_iff in K as(K&Na);apply Bool.andb_true_iff in K as(Sh1&Fs);apply bool_decide_spec in Fs;subst f;destruct l;[|discriminate Na];destruct sh;try discriminate Sh1.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc Cn).
-- destruct(_&&_)%bool eqn:Shp;[|injection E as<- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(Yb6n st u _ _ b ls rt val Cs scratch_decl Entry Bb)as(Gu&Sp).
destruct I as(rec&ev&P&O);pose proof P as(_&Cc&_).
destruct O as(fp&sp&Fg&Sg&_&Le);rewrite Sp in Sg;injection Sg as ->.
assert(Ph1:phase_ok P1(set_var cmk(ValWord sp)(set_locals(locals st)u))).
{ exists rec,sp;unfold Ya;cbn[set_var set_locals locals globals];rewrite Gu,upd_eq;auto. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
pose proof(Desc P1 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YdLD)Kq ltac:(fis Iu)Ph1 _ _ Tail Cn)as Iz.
fis Iz.
-- injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->.
refine(Y96 u _ _ _(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
*apply Bool.andb_true_iff in K as(K&Kq);apply Bool.andb_true_iff in K as(Which&Ncm);apply Bool.negb_true_iff in Ncm.
assert(Wh:Y9Y f=true \/YS5 f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc Cn).
-- destruct(_&&_)%bool eqn:Shp;[|injection E as<- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
pose proof(Desc Off _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YdLD)Kq ltac:(fis Iu)Logic.I _ _ Tail Cn)as Iz.
fis Iz.
-- injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->.
refine(Y96 u _ _ _(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(FLOOKUP _ _),(eval st e);try(injection E as<- _;noc Cn);destruct(_&&_)%bool;injection E as _<-;fis I.
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e);[|injection E as<- _;noc Cn];destruct(_<=?_);injection E as _<-;fis I.
-   destruct p;cbn[disp_ok]in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K&Kq);apply Bool.andb_true_iff in K as(K&Nc);apply Bool.andb_true_iff in K as(K&Na);apply Bool.andb_true_iff in K as(Km&Fs);apply bool_decide_spec in Km,Fs;subst m m0;destruct l;[|discriminate Na].
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "frame_mem_mark")[]b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc Cn).
+destruct(_&&_)%bool eqn:Shp;[|injection E as<- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(Yb6n st u _ _ b ls rt val Cs frame_decl Entry Bb)as(Gu&Fp).
destruct Ph as(rec&c&Hc&Cc&Sp&Le).
destruct I as(rec' &ev&P&O);destruct O as(fp&sp&Fg&_);rewrite Fp in Fg;injection Fg as ->.
destruct launch_keys as(K1&_).
assert(Ph2:phase_ok P2(set_var cmmk(ValWord fp)(set_locals(locals st)u))).
{ exists rec,c,fp;unfold Ya in*;cbn[set_var set_locals locals globals];rewrite Gu,upd_eq,(upd_ne _ _ _ _ K1);auto 7. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
pose proof(Desc P2 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YdLD)Kq ltac:(fis Iu)Ph2 _ _ Tail Cn)as Iz.
fis Iz.
+injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->.
refine(Y96 u _ _ _(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
-   destruct p;cbn[disp_ok]in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K&Kq);apply Bool.andb_true_iff in K as(K&Nc);apply Bool.andb_true_iff in K as(Km&Fs);apply bool_decide_spec in Km,Fs;subst m m0.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "child_message")l b ls rt)by(exists vs;auto).
pose proof(YdL0 st l b ls rt Cs Entry)as Hb.
assert(ResCM:Y8Q b(set_locals ls(dec_clock st))).
{ destruct Ph as(rec&c&fv&Hc&Hv&Cc&Sp&Fp&Le).
pose proof I as(rec'' &ev'' &P'' &fp'' &sp'' &Fg&Sg&Ord&_);rewrite Fp in Fg;injection Fg as<-;rewrite Sp in Sg;injection Sg as<-.
exact(YdL7 st l b ls rt c fv rec Cs Entry Sp Fp Ord Cc Le). }
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc Cn).
+destruct(_&&_)%bool eqn:Shp;[|injection E as<- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(YdL5 _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I ResCM Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct Ph as(rec&c&fv&Hc&Hv&Cc&Sp&Fp&Le).
destruct I as(rec' &ev&P&O);destruct O as(fp&sp&Fg&Sg&Ord&_);rewrite Fp in Fg;injection Fg as<-;rewrite Sp in Sg;injection Sg as<-.
subst b.
destruct(YSt(set_locals ls(dec_clock st))u fv c val Cs Sp Fp Ord Bb)as(m& -> &Lv&Lm&Gu).
destruct launch_keys as(K1&K2&K3).
assert(Ph3:phase_ok P3(set_var cmv(ValWord m)(set_locals(locals st)u))).
{ assert(N1:strlit "scratch_ptr"<>strlit "cur_cont")by(intro H;inversion H).
assert(N2:strlit "scratch_ptr"<>strlit "frame_mem_ptr")by(intro H;inversion H).
exists rec,c,fv,m;unfold YdL3,Ya in*;cbn[set_var set_locals locals globals];rewrite Gu;cbn[set_locals dec_clock set_clock globals].
split;[rewrite(upd_ne _ _ _ _ K2);exact Hc|split;[rewrite(upd_ne _ _ _ _ K3);exact Hv|split;[apply upd_eq|split;[rewrite(upd_ne _ _ _ _ N1);exact Cc|split;[apply upd_eq|split;[rewrite(upd_ne _ _ _ _ N2);exact Fp|split;[exact Lv|split;[exact Lm|exact Le]]]]]]]]. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
pose proof(Desc P3 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YdLD)Kq ltac:(fis Iu)Ph3 _ _ Tail Cn)as Iz.
fis Iz.
+injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->.
refine(Y96 u _ _ _(YdL5 _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I ResCM Bb(or_intror(ex_intro _ v eq_refl))));reflexivity.
-   destruct p;cbn[disp_ok]in K;try discriminate K.
destruct p1;try discriminate K;destruct o as[[d h]|];try discriminate K;destruct d;try discriminate K;destruct h;try discriminate K;destruct p2;try discriminate K.
apply Bool.andb_true_iff in K as(Fs&La);apply bool_decide_spec in Fs;subst m.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ st))as Ac.
pose proof(av_child _ _ _ _ _ _ _ Aa(seq_left_run _ _ st)ltac:(apply YdLB;intros ? ? H;exact H))as Aac.
destruct(evaluate(panLang.Call _ _ l,st))as[o1 u1]eqn:Lc;destruct o1 as[res|].
+injection E as<- <-;exact(YdLA st l _ u1 Ac Aac La I Ph Lc(or_intror Cn)).
+pose proof(YdLA st l _ u1 Ac Aac La I Ph Lc(or_introl eq_refl))as Iu.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u1 e);[|injection E as<- _;noc Cn];destruct(_<=?_);injection E as<- <-;[fis Iu|noc Cn].
Qed.
End Disp.
End Qj0.
Module QKa.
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
Import QT QN Qj4 QbL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC QQ Qag QJ Qaf QDT.
Import QbA Qao Qd2 Qr0 QrI Qus QCr QGW Qav QDy QHX QHa QcV ProtectedGlobal QD8 QCC QfO QHY QJJ Qj0 Qaq Ql7 Qv2 Qch QmR Qo6 QcQ Qow Qw4 Qac.
Import Parameters.
Import alignment.
  Definition YdLG:=match Yh guestFn_run_frames with Dec _ _ _(Seq(While _ b)_)=>b|_=>panLang.Skip end.
Definition YdLH:exp 64:=panLang.Cmp NotEqual(Var Local(strlit "go"))(panLang.Const(n2w 0)).
Definition YdLI:=match YdLG with Dec _ _ _(Seq a _)=>a|_=>panLang.Skip end.
Definition rf_fin:=match YdLG with Dec _ _ _(Seq _ b)=>b|_=>panLang.Skip end.
Definition YdLJ:exp 64:=panLang.Cmp Equal(panLang.Load One(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 16)]))(panLang.Const(n2w 0)).
Definition YdLK:prog 64:=panLang.Call(Some(None,None))(strlit "frame_epilogue")[].
Definition YdLL(v:string):prog 64:=panLang.Call(Some(None,None))(strlit "frame_exception")[Var Local(strlit v)].
Definition rf_pop:prog 64:=Dec(strlit "err2")One(panLang.Const(n2w 0)) (panLang.Call(Some(None,Some(evm_tag,(strlit "err2",YdLL "err2"))))(strlit "finish_child")[]).
Definition YdLM:prog 64:=Seq exit_ev(Seq YcMC(Assign Local(strlit "go")(panLang.Const(n2w 0)))).
Example run_frames_shape:Yh guestFn_run_frames=Dec(strlit "go")One(panLang.Const(n2w 1))(Seq(While YdLH YdLG)(panLang.Return(panLang.Const(n2w 0)))) /\ YdLG=Dec(strlit "done")One(panLang.Const(n2w 0))(Seq YdLI rf_fin) /\ rf_fin=If(panLang.Cmp NotEqual(Var Local(strlit "done"))(panLang.Const(n2w 0)))(Seq panLang.Skip(Seq YdLK(If YdLJ YdLM rf_pop)))panLang.Skip.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example rf_checks:disp_ok Off YdLI=true/\YS5(strlit "frame_epilogue")[]=true/\ YS5(strlit "frame_exception")[Var Local(strlit "err2")]=true/\keeps_local(strlit "go")YdLI=true/\ YZJ(YdLL "err2")=true/\decls_good Ypa(YdLL "err2")=true/\excludes_site mark_store neutral(YdLL "err2")=true/\ YZJ YdLK=true/\decls_good Ypa YdLK=true/\excludes_site mark_store neutral YdLK=true/\ excludes_site YEi neutral YdLK=true/\check_live false YdLK=true/\ excludes_site YEi neutral(YdLL "err2")=true/\check_live false(YdLL "err2")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Fixpoint no_bc(p:prog 64):bool:=match p with|panLang.Break|panLang.Continue=>false|Dec _ _ _ b|DecCall _ _ _ _ b=>no_bc b|Seq a b|If _ a b=>no_bc a&&no_bc b|panLang.Call(Some(_,Some(_,(_,b))))_ _=>no_bc b|_=>true end.
Theorem YdLN {F}(x:prog 64*state 64 F):no_bc(fst x)=true ->forall r t,evaluate x=(r,t) ->r<>Some panSem.Break/\r<>Some panSem.Continue.
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros K r t E.
assert(Desc:forall q u,child_run p st q u ->no_bc q=true ->forall rr v,evaluate(q,u)=(rr,v) ->rr<>Some panSem.Break/\rr<>Some panSem.Continue).
{ intros q u Step Kq rr v Ev;exact(IH(q,u)(YOf _ _ _ _ Step)Kq rr v Ev). }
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
Example rf_loop_no_bc:no_bc YdLG=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YdLG YdLI rf_fin.
Lemma cmp_eval {F}(s:state 64 F)c a b v:eval s(panLang.Cmp c a b)=Some v ->exists x y,eval s a=Some(ValWord x) /\eval s b=Some(ValWord y) /\v=ValWord(if word_cmp c x y then n2w 1 else n2w 0).
Proof.
cbn[eval];destruct(eval s a)as[[[x]| |]|],(eval s b)as[[[y]| |]|];try discriminate.
intros E;injection E as<-;exists x,y;auto.
Qed.
Lemma YdLO {F}(s:state 64 F)base rec ev:framed_chain s base rec ev ->Yl s base 16=panSem.Word(n2w 0).
Proof. intros Chain;induction Chain as[ev B R K|rec ev parent prev kind B R P V K Nz Gap Tail IH];[exact K|exact IH]. Qed.
Import Quw QLv Qv0 Qm4 QiP QCC QJJ.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64).
Hypothesis C0:code start=Yi.
Hypothesis Ms:mapped start.
Hypothesis Qr:Yqn root=true.
Hypothesis Dr:decls_good Ypa root=true.
Hypothesis Gs:Ys9 Ypa start.
Hypothesis Es:YMx start.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y9Y g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaF(w_call W)YmW)(functions guestAst)=true.
Hypothesis ResA:YdAd W root start.
Hypothesis MSum:YdIU W root start.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc ls sh ->Yxb s base oev ocont rec ev ->Yeq(w2n rec)(globals s) ->forall c v m,YdL3 s rec c v m ->YdL4(set_locals ls(dec_clock s))m v.
Definition go_key:=strlit "go".
Lemma YdLP(p:prog 64)(s t:state 64 F)r:reached root start p s ->reached_av W root start p s ->excludes_site(w_call cm_w)YdKT p=true ->YZJ p=true ->decls_good Ypa p=true ->excludes_site mark_store neutral p=true ->excludes_site YEi neutral p=true ->check_live false p=true ->Yq8 p ->YIx base oev ocont s ->evaluate(p,s)=(r,t) ->Yb2a r ->YIx base oev ocont t.
Proof.
intros At Aa Xc Fn Dg Xm Xs Lv Ds(rec&ev&P&O)Run Hr.
pose proof(GlR root start C0 Dr Gs _ _ At)as Gl;pose proof(EsR root start Es _ _ At)as Em.
pose proof(YJ _ _ C0 _ _ At)as Cs.
pose proof(YdIV W root start C0 Wn Tab ResA MSum p s rec Aa Fn Xs Lv Ds(proj1(proj2 P))O)as ResP.
pose proof(YdA4 p s s t p r base oev ocont rec ev Cs(Y4r root start p s C0 Qr At)(reached_root _ _)Fn Dg Xm Gl Em P ResP Run)as Hp;destruct Hp as(Pt&_).
exists rec,ev;split;[exact Pt|exact(Y08 p s t(w2n rec)r(YJ _ _ C0 _ _ At)Xs Lv Ds O Run Hr)].
Qed.
Lemma YdLQ f args d h:YdKy d=true ->(forall k,List.In k YJJ ->match h with Some(_,(_,b))=>keeps_key k(fun _=>true)b|None=>true end=true) ->Yq8(panLang.Call(Some(d,h))f args).
Proof.
intros Dl Hb k In;cbn[keeps_key];destruct d as[[[]x]|];cbn in Dl;try discriminate Dl;cbn;destruct h as[[e[x' b]]|];[rewrite(Hb k In);reflexivity|reflexivity|rewrite(Hb k In);reflexivity|reflexivity].
Qed.
Lemma YdLR(y u:state 64 F)rec ev:Yxb y base oev ocont rec ev ->Yl y rec 16=panSem.Word(n2w 0) ->evaluate(YdLM,y)=(None,u) ->FLOOKUP(globals u)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ocont) /\ FLOOKUP(locals u)go_key=Some(ValWord(n2w 0)).
Proof.
intros P K E;unfold YdLM in E.
pose proof(YLj _ _ _ _ _ E)as H;destruct H as[(r' &Er&_)|(z1&A1&E2)];[discriminate Er|].
pose proof(YLj _ _ _ _ _ E2)as H;destruct H as[(r' &Er&_)|(z2&A2&E3)];[discriminate Er|].
pose proof(YcMF y z1 z2 base oev ocont rec ev(Yd9z y base oev ocont rec ev P)K A1 A2)as Hx;destruct Hx as(_&Ev&Cc&_).
rewrite evaluate_eqn in E3;cbn[evaluate_body eval]in E3;destruct(is_valid_value _ _ _ _);[injection E3 as<-|discriminate E3].
cbn[set_kvar set_var set_locals globals locals];split;[exact Ev|split;[exact Cc|]].
unfold go_key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity].
Qed.
Lemma YdLS:FLOOKUP Yi(strlit "finish_child")=Some([],(Yh guestFn_finish_child,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YdLT(y u:state 64 F)rec ev:reached root start rf_pop y ->reached_av W root start rf_pop y ->Yxb y base oev ocont rec ev ->Yeq(w2n rec)(globals y) ->rec<>base ->evaluate(rf_pop,y)=(None,u) ->YIx base oev ocont u.
Proof.
intros R Ra P O NotBase E;destruct rf_checks as(_&_&_&_&Fh&Dh&Xh&_&_&_&_&_&Sh0&Lh).
unfold rf_pop in E,R,Ra.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ y))as[o z]eqn:B;injection E as -> <-.
set(y0:=set_locals(locals y|+ (strlit "err2",ValWord(n2w 0)))y)in B.
assert(R0:reached root start(panLang.Call(Some(None,Some(evm_tag,(strlit "err2",YdLL "err2"))))(strlit "finish_child")[])y0)by(eapply reached_child;[exact R|exact(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S)]).
pose proof(YJ _ _ C0 _ _ R0)as Cy0.
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S))as R0a;specialize(R0a ltac:(wstep Wl)).
rewrite evaluate_eqn in B;cbn[evaluate_body extra.OPT_MMAP]in B.
destruct(lookup_code(code y0)(strlit "finish_child")[])as[[b[ls rt]]|]eqn:L;[|discriminate B].
destruct(clock y0=?0)eqn:Ck;[discriminate B|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in B.
assert(Entry:entry_call y0(strlit "finish_child")[]b ls rt)by(exists[];auto).
assert(Eb:b=Yh guestFn_finish_child).
{ unfold lookup_code in L;rewrite Cy0,YdLS in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
subst b.
pose proof(YTP root start y0 _ _[]_ ls rt R0(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
pose proof(path_mapped _ _ _ _ Ms Rb)as Me.
destruct(YcMT Ypa guest_sizes_good y0 _[]_ ls rt Cy0 L)as(Gf&Df).
pose proof(checked_callee _ _ _ _ _ _ Cy0 Entry)as Qf.
pose proof(EsR root start Es _ _ Rb)as Ef.
assert(Wfc:W(strlit "finish_child")=false)by(destruct(W(strlit "finish_child"))eqn:Wf;[pose proof(Wl _ Wf)as Hl;vm_compute in Hl;discriminate Hl|reflexivity]).
pose(RrF:=fun q w=>reached(Yh guestFn_finish_child)(set_locals ls(dec_clock y0))q w/\reached_av W root start q w).
assert(ClF:YdA7 RrF fs_ok)by(apply YdKu;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0F:RrF(Yh guestFn_finish_child)(set_locals ls(dec_clock y0))).
{ split;[apply reached_root|eapply(YdAY W);[exact R0a|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wfc]]. }
assert(SubF:forall q w,RrF q w ->reached(Yh guestFn_finish_child)(set_locals ls(dec_clock y0))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFF:forall q w rc,RrF q w ->YZJ q=true ->excludes_site YEi neutral q=true ->check_live false q=true ->Yq8 q ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->Yeq(w2n rc)(globals w) ->Y8Q q w)by(intros zq zw zr ZH;exact(YdIV W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
assert(Pe:Yxb(set_locals ls(dec_clock y0))base oev ocont rec ev)by(refine(YK8 y _ _ _ _ _ _ _ _ P);reflexivity).
assert(Oe:Yeq(w2n rec)(globals(set_locals ls(dec_clock y0))))by exact O.
destruct(evaluate(Yh guestFn_finish_child,_))as[o1 z1]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try discriminate B.
- destruct(negb _)in B;[discriminate B|];injection B as<-.
pose proof(marked_finish_child_R RrF ClF _(set_locals ls(dec_clock y0))_ z1 base oev ocont rec ev val Cy0 Qf Df Gf Ef SubF R0F Me Pe NotBase Oe ResFF Bb)as Hf.
destruct Hf as(prev&parent&Pz&Oz&_).
exists prev,parent;split;[refine(YK8 z1 _ _ _ _ _ _ _ _ Pz);reflexivity|exact Oz].
- destruct(bool_decide(tag=evm_tag))eqn:Tag;[apply bool_decide_spec in Tag;subst tag|discriminate B].
destruct(FLOOKUP(eshapes y0)evm_tag)as[shape|]eqn:Shp;[|discriminate B].
destruct(_&&_)%bool eqn:Ok in B;[|discriminate B].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
pose proof(marked_finish_child_evm_R RrF ClF _(set_locals ls(dec_clock y0))_ z1 base oev ocont rec ev exn Cy0 Qf Df Gf Ef SubF R0F Me Pe Oe NotBase ResFF Bb)as Hf.
destruct Hf as(rec' &ev' &Pz&Oz).
assert(Rh:reached root start(YdLL "err2")(set_var(strlit "err2")exn(set_locals(locals y0)z1)))by(eapply reached_child;[exact R0|exact(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V)]).
pose proof(av_child W _ _ _ _ _ _ R0a(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V))as Rha;specialize(Rha ltac:(wstep Wl)).
assert(Ih:YIx base oev ocont(set_var(strlit "err2")exn(set_locals(locals y0)z1))).
{ exists rec',ev';split;[refine(YK8 z1 _ _ _ _ _ _ _ _ Pz);reflexivity|exact Oz]. }
pose proof(YdLP _ _ _ None Rh Rha ltac:(vm_compute;reflexivity)Fh Dh Xh Sh0 Lh(YdLQ _ _ None None eq_refl(fun _ _=>eq_refl))Ih B I)as Iz.
destruct Iz as(r1&e1&Pz1&Oz1);exists r1,e1;split;[refine(YK8 z _ _ _ _ _ _ _ _ Pz1);reflexivity|exact Oz1].
Qed.
Lemma YdLU(s u:state 64 F):reached root start YdLG s ->reached_av W root start YdLG s ->YIx base oev ocont s ->evaluate(YdLG,s)=(None,u) -> (YIx base oev ocont u/\FLOOKUP(locals u)go_key=FLOOKUP(locals s)go_key) \/ (FLOOKUP(globals u)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u)(strlit "cur_cont")=Some(ValWord ocont) /\ FLOOKUP(locals u)go_key=Some(ValWord(n2w 0))).
Proof.
intros R Ra I E;destruct run_frames_shape as(_&Hl&Hf).
destruct rf_checks as(Kd&Ne&Nh&Kgo&Fh&Dh&Xh&Fe&De&Xe&Se&Le&Sh0&Lh).
rewrite Hl in E,R,Ra.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(Seq YdLI rf_fin,_))as[o u1]eqn:B;injection E as -> <-.
set(s1:=set_locals(locals s|+ (strlit "done",ValWord(n2w 0)))s)in B.
assert(R1:reached root start(Seq YdLI rf_fin)s1)by(eapply reached_child;[exact R|exact(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S))as R1a;specialize(R1a ltac:(wstep Wl)).
assert(I1:YIx base oev ocont s1)by(refine(Y96 base oev ocont s _ _ _ I);reflexivity).
assert(Go1:FLOOKUP(locals s1)go_key=FLOOKUP(locals s)go_key)by exact(Yhf s(strlit "done")(ValWord(n2w 0))go_key ltac:(unfold go_key;discriminate)).
pose proof(YLj _ _ _ _ _ B)as H;destruct H as[(r' &Er&_)|(y1&A1&B2)];[discriminate Er|].
assert(Rd:reached root start YdLI s1)by(eapply reached_child;[exact R1|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_left_run _ _ _))as Rda;specialize(Rda ltac:(wstep Wl)).
pose proof(YdLF root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(YdLI,s1)Off Rd Rda Kd I1 Logic.I None y1 A1(or_introl eq_refl))as Iy1.
pose proof(YeN go_key(YdLI,s1)Kgo None y1 A1(or_introl eq_refl))as Gy1.
assert(Rf:reached root start rf_fin y1)by(eapply reached_child;[exact R1|exact(seq_right_run _ _ _ _ A1)]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_right_run _ _ _ _ A1))as Rfa;specialize(Rfa ltac:(wstep Wl)).
assert(Fin:(YIx base oev ocont u1/\FLOOKUP(locals u1)go_key=FLOOKUP(locals y1)go_key) \/ (FLOOKUP(globals u1)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals u1)(strlit "cur_cont")=Some(ValWord ocont) /\ FLOOKUP(locals u1)go_key=Some(ValWord(n2w 0)))).
{ rewrite Hf in B2,Rf,Rfa.
rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2.
destruct(eval y1 _)as[[[w]| | ]|]eqn:G;try discriminate B2.
lazymatch type of Rf with reached _ _(If ?g ?a ?b)_=>pose proof(branch_run g a b _ _ G)as Step end.
destruct(negb _)eqn:Z.
-   pose proof(reached_child _ _ _ _ _ _ Rf Step)as Rb.
pose proof(av_child W _ _ _ _ _ _ Rfa Step)as Rba;specialize(Rba ltac:(wstep Wl)).
pose proof(YLj _ _ _ _ _ B2)as H;destruct H as[(r' &Er&Sk)|(y1' &Sk&B3)].
{ rewrite evaluate_eqn in Sk;discriminate Sk. }
rewrite evaluate_eqn in Sk;cbn[evaluate_body]in Sk;injection Sk as<-.
assert(Rb2:reached root start(Seq YdLK(If YdLJ YdLM rf_pop))y1)by(eapply reached_child;[exact Rb|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]).
assert(Rb2a:reached_av W root start(Seq YdLK(If YdLJ YdLM rf_pop))y1)by(apply(av_child W _ _ _ _ _ _ Rba);[apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
pose proof(YLj _ _ _ _ _ B3)as H;destruct H as[(r' &Er&_)|(y2&A2&B4)];[discriminate Er|].
assert(Re:reached root start YdLK y1)by(eapply reached_child;[exact Rb2|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_left_run _ _ _))as Rea;specialize(Rea ltac:(wstep Wl)).
pose proof(YdLP _ _ _ None Re Rea ltac:(vm_compute;reflexivity)Fe De Xe Se Le(YdLQ _ _ None None eq_refl(fun _ _=>eq_refl))Iy1 A2 Logic.I)as Iy2.
pose proof(YeN go_key(YdLK,y1)eq_refl None y2 A2(or_introl eq_refl))as Gy2.
assert(Rx:reached root start(If YdLJ YdLM rf_pop)y2)by(eapply reached_child;[exact Rb2|exact(seq_right_run _ _ _ _ A2)]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_right_run _ _ _ _ A2))as Rxa;specialize(Rxa ltac:(wstep Wl)).
destruct Iy2 as(rec&ev&P2&O2).
pose proof P2 as(Ev2&Cc2&Ch2&B0&_).
rewrite evaluate_eqn in B4;cbn[evaluate_body]in B4.
destruct(eval y2 YdLJ)as[[[w2]| | ]|]eqn:G2;try discriminate B4.
pose proof(branch_run _ YdLM rf_pop _ _ G2)as Step2.
unfold YdLJ in G2;destruct(cmp_eval _ _ _ _ _ G2)as(k&z0&Lk&Z0&Wv).
cbn[eval]in Z0;injection Z0 as<-.
destruct(YZ0 _ _ _ _(YcME y2 _ _(n2w 16)Cc2)Lk)as(k' &Ek&Kc);injection Ek as<-.
injection Wv as Wv.
destruct(negb(bool_decide(w2=n2w 0)))eqn:Z2.
+right.
assert(K0:Yl y2 rec 16=panSem.Word(n2w 0)).
{ cbn[word_cmp]in Wv;destruct(bool_decide(k=n2w 0))eqn:Cmp.
- apply bool_decide_spec in Cmp;subst k;unfold Yl;rewrite Kc;reflexivity.
- subst w2.
assert(Bt:bool_decide(@eq(word 64)(n2w 0)(n2w 0))=true)by(apply bool_decide_spec;reflexivity).
rewrite Bt in Z2;discriminate Z2. }
exact(YdLR y2 u1 rec ev P2 K0 B4).
+left.
pose proof(reached_child _ _ _ _ _ _ Rx Step2)as Rp.
pose proof(av_child W _ _ _ _ _ _ Rxa Step2)as Rpa;specialize(Rpa ltac:(wstep Wl)).
assert(NB:rec<>base).
{ intros ->;pose proof(YdLO y2 base base ev(Yd9y y2 base base ev Ch2))as K16.
unfold Yl in K16;rewrite Kc in K16;injection K16 as ->.
cbn[word_cmp]in Wv.
assert(Bt:bool_decide(@eq(word 64)(n2w 0)(n2w 0))=true)by(apply bool_decide_spec;reflexivity).
rewrite Bt in Wv;subst w2.
assert(Bt1:bool_decide(@eq(word 64)(n2w 1)(n2w 0))=false)by(apply Bool.not_true_iff_false;intro H;apply bool_decide_spec in H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H).
rewrite Bt1 in Z2;discriminate Z2. }
split;[exact(YdLT y2 u1 rec ev Rp Rpa P2 O2 NB B4)|].
rewrite(YeN go_key(rf_pop,y2)ltac:(vm_compute;reflexivity)None u1 B4(or_introl eq_refl));exact Gy2.
- left;rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;injection B2 as<-;split;[exact Iy1|reflexivity]. }
destruct Fin as[(Iu&Gu)|(Ev&Cc&Gu)].
- left;split;[refine(Y96 base oev ocont u1 _ _ _ Iu);reflexivity|].
cbn[set_locals locals];destruct(FLOOKUP(locals s)(strlit "done"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM]; (destruct(decide _)as[Eq|_];[discriminate Eq|]);rewrite Gu,Gy1;exact Go1.
- right;cbn[set_locals globals locals];split;[exact Ev|split;[exact Cc|]].
destruct(FLOOKUP(locals s)(strlit "done"));[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM]; (destruct(decide _)as[Eq|_];[discriminate Eq|exact Gu]).
Qed.
  End Loop.
End QKa.
Module QKl.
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
Import QT QN QU Qj4 QaA QbL QdF QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC QQ QJ Qaf QDT QCl.
Import QbA Qao Qw4 Qow Qd2 Qr0 QrI Qus QGW Qo6 QcQ Ql7 QmR Qav QDy QHX QHa QdF QcV ProtectedGlobal QaA QCC LowCells.
Import Parameters.
Import alignment.
Local Opaque YuI YxP YIu YdGL strip_decs ld Y5y YYj.
Import Qm4 Qo6 Ql7 QmR QCC.
Local Lemma direct_decl_frame {F} name sh e p(s t:state 64 F)value:evaluate(Dec name sh e p,s)=(Some(panSem.Return value),t) ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(Some(panSem.Return value),u) /\ memory t=memory u/\ globals t=globals u.
Proof.
intros E;destruct(YdGG _ _ _ _ _ _ _ E)as(v&u&V&S&Run& ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.
Theorem marked_finish_child_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:YdA7 Rr fs_ok)(low:word 64->Prop)root(start s t:state 64 F)base oev ocont rec ev ret: (forall a,low a ->w2n a<scratchStart) ->YdAP low root start ->code start=Yi ->Yqn root=true ->decls_good Ypa root=true ->Ys9 Ypa start ->YMx start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yh guestFn_finish_child)s ->mapped s ->Yxb s base oev ocont rec ev ->rec<>base ->Yeq(w2n rec)(globals s) -> (forall p w rec,Rr p w ->YZJ p=true ->excludes_site YEi neutral p=true ->check_live false p=true ->Yq8 p ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->Yeq(w2n rec)(globals w) ->Y8Q p w) ->evaluate(Yh guestFn_finish_child,s)=(Some(panSem.Return ret),t) ->exists prev parent,Yxb t base oev ocont prev parent/\Yeq(w2n prev)(globals t) /\w2n ev+280<=w2n prev/\low_kept low t s.
Proof.
intros LowH ResL C0 Qr Dr Gs Es Sub R0 Map Placed NotBase Order ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp&SLp&SXq&SLq&SXt&SLt).
destruct finish_fragments as(Fp&Dp&Xp&Np&Kr&Kp&Km&Kmm&Fq&Dq&Xq&Nq&Km' &Kmm' &Ft&Dt&Xt&Tail).
assert(GlR:forall p w,reached root start p w ->Ys9 Ypa w)by(intros p w P;exact(proj1(YcMW Ypa guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YMx w).
{ intros p w P;destruct Es as(x&Gx&Sx);pose proof(Yd9e root start p w _ _ P Gx)as Hd1;destruct Hd1 as(y&Gy&Sy);exists y;split;[exact Gy|congruence]. }
pose proof Placed as(Ev&Cc&Chain&O0&O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as Hd2;destruct Hd2 as(v1&u1&V1&S1&E1&Dm1&Dg1);clear E.
cbn[eval]in V1;rewrite Cc in V1;injection V1 as<-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as Hd3;destruct Hd3 as(v2&u2&V2&S2&E2&Dm2&Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as Hd4;destruct Hd4 as(v3&u3&V3&S3&E3&Dm3&Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(YdGM st rec0 0 v3 parent ltac:(hw)V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as Hd5;destruct Hd5 as(v4&u4&V4&S4&E4&Dm4&Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(YdGM st rec0 16 v4 kind ltac:(hw)V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as Hd6;destruct Hd6 as(v5&u5&V5&S5&E5&Dm5&Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as Hd7;destruct Hd7 as(v6&u6&V6&S6&E6&Dm6&Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as Hd8;destruct Hd8 as(v7&u7&V7&S7&E7&Dm7&Dg7);clear E6.
lazymatch type of V7 with eval ?st _=_=>pose proof(YdGM st rec0 48 v7 m48 ltac:(hw)V7 M48)as Eq7 end;subst v7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as Hd9;destruct Hd9 as(v8&u8&V8&S8&E8&Dm8&Dg8);clear E7.
lazymatch type of V8 with eval ?st _=_=>pose proof(YdGM st rec0 56 v8 m56 ltac:(hw)V8 M56)as Eq8 end;subst v8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as Hd10;destruct Hd10 as(v9&u9&V9&S9&E9&Dm9&Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as Hd11;destruct Hd11 as(v10&u10&V10&S10&E10&Dm10&Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as Hd12;destruct Hd12 as(v11&u11&V11&S11&E11&Dm11&Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1(eq_trans Dm2(eq_trans Dm3(eq_trans Dm4(eq_trans Dm5(eq_trans Dm6(eq_trans Dm7(eq_trans Dm8(eq_trans Dm9(eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1(eq_trans Dg2(eq_trans Dg3(eq_trans Dg4(eq_trans Dg5(eq_trans Dg6(eq_trans Dg7(eq_trans Dg8(eq_trans Dg9(eq_trans Dg10 Dg11))))))))))).
enough(Final:exists prev parent,Yxb u11 base oev ocont prev parent/\Yeq(w2n prev)(globals u11) /\w2n ev0+280<=w2n prev/\low_kept low u11 s).
{ destruct Final as(pr&pa&Pl&Ord&Rest);exists pr,pa;rewrite Gend.
split;[exact(YK8 _ _ _ _ _ _ _ Mend Gend Pl)|split;[exact Ord|]].
split;[exact(proj1 Rest)|intros a La;rewrite Mend;exact(proj2 Rest a La)]. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq YuI(Seq Y5y(Seq YYj(Seq YxP(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YIu))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq YuI(Seq Y5y(Seq YYj(Seq YxP(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YIu))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(ZOw:Yeq(w2n rec0)(globals w))by exact Order.
assert(Cw:code w=Yi)by exact C.
assert(Pw:Yxb w base oev ocont rec0 ev0)by exact(YK8 s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Wrec:Ya w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:Ya w(strlit "parent")parent)by(unfold w;hw).
assert(Wcm:Ya w(strlit "child_mark")m48)by(unfold w;hw).
assert(Wcmm:Ya w(strlit "child_mem_mark")m56)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 \/(48<=k/\k<=56) ->YLT rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold YLT,YcM6;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(NRpre:forall(a b:state 64 F)x,evaluate(YuI,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YuI,a)Np _ _ Bad x eq_refl)).
assert(NRev:forall(a b:state 64 F)x,evaluate(Y5y,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(Y5y,a)eq_refl _ _ Bad x eq_refl)).
assert(NRcont:forall(a b:state 64 F)x,evaluate(YYj,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YYj,a)eq_refl _ _ Bad x eq_refl)).
assert(NRpost:forall(a b:state 64 F)x,evaluate(YxP,a)<>(Some(panSem.Return x),b))by(intros a b x Bad;exact(no_return_sound(YxP,a)Nq _ _ Bad x eq_refl)).
  pose proof(YdA YuI _ w _ _ NRpre E11)as Hd13;destruct Hd13 as(y1&A1&E12).
assert(Rpre:reached root start YuI w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr YuI w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
pose proof(YdA4 YuI w w y1 YuI None base oev ocont rec0 ev0 Cw(Y4r root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF YuI w rec0 RrPre Fp SXp SLp YdGN(proj1(proj2 Pw))ZOw)A1)as Hd14;destruct Hd14 as(P1&Keep1).
pose proof(YdAQ low LowH root start w y1 YuI None base oev ocont rec0 ev0 C0 Qr Rpre Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw ResL A1)as Lw1.
assert(Lk:forall key,keeps_local key YuI=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)by(intros key K;exact(YeN key(YuI,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:Ya y1(strlit "rec")rec0)by(unfold Ya;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:Ya y1(strlit "parent")parent)by(unfold Ya;rewrite(Lk _ Kp);exact Wpar).
assert(Hcm:Ya y1(strlit "child_mark")m48)by(unfold Ya;rewrite(Lk _ Km);exact Wcm).
assert(Hcmm:Ya y1(strlit "child_mem_mark")m56)by(unfold Ya;rewrite(Lk _ Kmm);exact Wcmm).
assert(G0:Yl y1 rec0 0=panSem.Word parent)by(unfold Yl;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:Yl y1 rec0 16=panSem.Word kind)by(unfold Yl;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
assert(G48:Yl y1 rec0 48=panSem.Word m48)by(unfold Yl;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact M48).
assert(G56:Yl y1 rec0 56=panSem.Word m56)by(unfold Yl;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact M56).
  pose proof(YdA Y5y _ y1 _ _ NRev E12)as Hd15;destruct Hd15 as(y2&A2&E13).
pose proof(YdA YYj _ y2 _ _ NRcont E13)as Hd16;destruct Hd16 as(y3&A3&E14).
destruct(YdA5 y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)as(prev' &m48' &m56' &P3&Gap' &G48' &G56' &L1' &L2' &L3' &Mem3).
rewrite G48 in G48';injection G48' as<-;rewrite G56 in G56';injection G56' as<-.
assert(Ry3:reached root start(Seq YxP(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YIu)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
pose proof(YcM1 _ _ _ _ A2)as Hd17;destruct Hd17 as(e2&_&Y2);pose proof(YcM1 _ _ _ _ A3)as Hd18;destruct Hd18 as(e3&_&Y3).
assert(Ly3:locals y3=locals y1)by(rewrite Y3,Y2;reflexivity).
assert(ZO3:Yeq(w2n prev')(globals y3)).
{ destruct(Y08 YuI w y1(w2n rec0)None Cw SXp SLp YdGN ZOw A1 I)as(zfp&zsp&ZF1&ZS1&ZLo).
exists zfp,zsp;rewrite Y3,Y2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);split;[exact ZF1|split;[exact ZS1|lia]]. }
assert(RrY3:Rr(Seq YxP(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YIu)))y3).
{ eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
  pose proof(YdA YxP _ y3 _ _ NRpost E14)as Hd19;destruct Hd19 as(y4&A4&E15).
assert(Rpost:reached root start YxP y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr YxP y3)by(eapply Cl;[exact RrY3|apply seq_left_run|intros;discriminate|intros;discriminate]).
pose proof(YdA4 YxP y3 y3 y4 YxP None base oev ocont prev' parent(YJ _ _ C0 _ _ Rpost)(Y4r root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3(ResF YxP y3 prev' RrPost Fq SXq SLq YdGO(proj1(proj2 P3))ZO3)A4)as Hd20;destruct Hd20 as(P4&_).
pose proof(YdAQ low LowH root start y3 y4 YxP None base oev ocont prev' parent C0 Qr Rpost Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3 ResL A4)as Lw4.
assert(Hcm4:Ya y4(strlit "child_mark")m48).
{ unfold Ya;rewrite(YeN _(YxP,y3)Km' None y4 A4(or_introl eq_refl));cbn[snd];rewrite Ly3;exact Hcm. }
assert(Hcmm4:Ya y4(strlit "child_mem_mark")m56).
{ unfold Ya;rewrite(YeN _(YxP,y3)Kmm' None y4 A4(or_introl eq_refl));cbn[snd];rewrite Ly3;exact Hcmm. }
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YIu))y4)by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
pose proof(YJ _ _ C0 _ _ Ry4)as Cy4.
  pose proof E15 as E15'.
pose proof(Yrk _ _ _ _ _ _ E15)as Hd21;destruct Hd21 as(vs1&pc1&ls1&sh1&val1&z1&Ar1&Lr1&Cr1&E16).
pose proof(Yd9E _ _ _ _ _ _ _ _ _ _ _ _ E15' Ar1 Lr1 Cr1)as N1.
cbn[extra.OPT_MMAP eval]in Ar1;unfold Ya in Hcm4;rewrite Hcm4 in Ar1;injection Ar1 as<-.
rewrite Cy4 in Lr1;pose proof(YaCt pc1 ls1 sh1 y4 z1 m48 val1 Lr1 Cr1)as Hd22;destruct Hd22 as(Gz1&Mz1).
remember(set_locals(locals y4)z1)as y5 eqn:Y5.
assert(Ry5:reached root start(Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YIu)y5)by(eapply reached_child;[exact Ry4|exact(seq_right_run _ _ _ _ N1)]).
pose proof(YJ _ _ C0 _ _ Ry5)as Cy5.
  pose proof E16 as E16'.
pose proof(Yrk _ _ _ _ _ _ E16)as Hd23;destruct Hd23 as(vs2&pc2&ls2&sh2&val2&z2&Ar2&Lr2&Cr2&E17).
pose proof(Yd9E _ _ _ _ _ _ _ _ _ _ _ _ E16' Ar2 Lr2 Cr2)as N2.
cbn[extra.OPT_MMAP eval]in Ar2;rewrite Y5 in Ar2;cbn[set_locals locals]in Ar2;unfold Ya in Hcmm4;rewrite Hcmm4 in Ar2;injection Ar2 as<-.
rewrite Cy5 in Lr2;pose proof(YdGK pc2 ls2 sh2 y5 z2 m56 val2 Lr2 Cr2)as Hd24;destruct Hd24 as(Gz2&Mz2).
remember(set_locals(locals y5)z2)as y6 eqn:Y6.
assert(Ry6:reached root start YIu y6)by(eapply reached_child;[exact Ry5|exact(seq_right_run _ _ _ _ N2)]).
assert(RrY6:Rr YIu y6).
{ eapply Cl;[|exact(seq_right_run _ _ _ _ N2)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ N1)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrY3|exact(seq_right_run _ _ _ _ A4)|intros;discriminate|intros;discriminate]. }
assert(ZO6:Yeq(w2n prev')(globals y6)).
{ exists m56,m48;rewrite Y6;cbn[set_locals globals dec_clock set_clock];rewrite Gz2,Y5;cbn[set_locals globals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[|contradiction D;reflexivity];destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[|contradiction D;reflexivity].
split;[reflexivity|split;[reflexivity|lia]]. }
assert(P6:Yxb y6 base oev ocont prev' parent).
{ apply(YdA1 y4 y6 base oev ocont prev' parent P4).
- intros a _;rewrite Y6;cbn[set_locals memory];rewrite Mz2,Y5;cbn[set_locals memory];rewrite Mz1;reflexivity.
- rewrite Y6;cbn[set_locals globals];rewrite Gz2,Y5;cbn[set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|];rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|reflexivity].
- rewrite Y6;cbn[set_locals globals];rewrite Gz2,Y5;cbn[set_locals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|];rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[discriminate Eq|reflexivity]. }
  pose proof(YdA4 YIu y6 y6 _ YIu _ base oev ocont prev' parent(YJ _ _ C0 _ _ Ry6)(Y4r root start _ _ C0 Qr Ry6)(reached_root _ _)Ft Dt Xt(GlR _ _ Ry6)(EsR _ _ Ry6)P6(ResF YIu y6 prev' RrY6 Ft SXt SLt YdGP(proj1(proj2 P6))ZO6)E17)as Hd25;destruct Hd25 as(Pend&_).
pose proof(YdAQ low LowH root start y6 _ YIu _ base oev ocont prev' parent C0 Qr Ry6 Ft Dt Xt(GlR _ _ Ry6)(EsR _ _ Ry6)P6 ResL E17)as Lw6.
rewrite Tail in E17.
pose proof(Yrk _ _ _ _ _ _ E17)as Hd26;destruct Hd26 as(vs3&pc3&ls3&sh3&val3&z3&Ar3&Lr3&Cr3&E18).
pose proof(YJ _ _ C0 _ _ Ry6)as Cy6;rewrite Cy6 in Lr3;cbn[extra.OPT_MMAP eval]in Ar3;injection Ar3 as<-.
assert(Keeps:forall key,key=strlit "scratch_ptr" \/key=strlit "frame_mem_ptr" ->FLOOKUP(globals z3)key=FLOOKUP(globals y6)key).
{ intros key[->| ->];refine(YuO _ 6 _ _ _ _ ls3 sh3 Lr3(set_locals ls3(dec_clock y6))z3 _ Cy6 Cr3);vm_compute;reflexivity. }
rewrite evaluate_eqn in E18;cbn[evaluate_body eval]in E18;destruct(_<=?_)in E18;[injection E18 as _<-|discriminate E18].
exists prev',parent;split;[|split;[|split;[exact Gap'|]]].
- refine(YK8 _ _ _ _ _ _ _ _ _ Pend);reflexivity.
- exists m56,m48;cbn[globals set_locals empty_locals].
rewrite !Keeps by auto;rewrite Y6;cbn[set_locals globals dec_clock set_clock];rewrite Gz2,Y5;cbn[set_locals globals];rewrite !FLOOKUP_UPDATE.
destruct(decide _)as[_|D];[|contradiction D;reflexivity];destruct(decide _)as[Eq|_];[discriminate Eq|].
rewrite Gz1;cbn[set_locals globals dec_clock set_clock];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[|contradiction D;reflexivity].
split;[reflexivity|split;[reflexivity|lia]].
- intros a La;etransitivity;[exact(Lw6 a La)|].
rewrite Y6;cbn[set_locals memory];rewrite Mz2,Y5;cbn[set_locals memory];rewrite Mz1,(Lw4 a La),Mem3,(Lw1 a La),Mw;reflexivity.
Qed.
End QKl.
Module QKm.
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
Import QT QN QU Qj4 QbL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC QQ QJ Qaf QDT.
Import QbA Qao Qw4 Qow Qd2 Qr0 QrI Qus QGW Qo6 QcQ Ql7 Qv2 QmR Qav QDy QHX QHa QcV ProtectedGlobal QCC QfO QHY QJJ LowCells.
Import Parameters.
Import alignment.
Local Opaque YuI YxP YIu YdGL strip_decs ld Y5y YYj.
Import Qm4 Qo6 Ql7 QmR QCC.
Local Lemma direct_decl_frame {F} name sh e p(s t:state 64 F)value:evaluate(Dec name sh e p,s)=(Some(Exception evm_tag value),t) ->exists v u,eval s e=Some v/\sh=shape_of v/\evaluate(p,set_var name v s)=(Some(Exception evm_tag value),u) /\ memory t=memory u/\ globals t=globals u.
Proof.
intros E;destruct(YdKL _ _ _ _ _ _ _ E)as(v&u&V&S&Run& ->).
exists v,u;exact(conj V(conj S(conj Run(conj eq_refl eq_refl)))).
Qed.
Theorem marked_finish_child_evm_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:YdA7 Rr fs_ok)(low:word 64->Prop)root(start s t:state 64 F)base oev ocont rec ev x: (forall a,low a ->w2n a<scratchStart) ->YdAP low root start ->code start=Yi ->Yqn root=true ->decls_good Ypa root=true ->Ys9 Ypa start ->YMx start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yh guestFn_finish_child)s ->mapped s ->Yxb s base oev ocont rec ev ->Yeq(w2n rec)(globals s) ->rec<>base -> (forall p w rec,Rr p w ->YZJ p=true ->excludes_site YEi neutral p=true ->check_live false p=true ->Yq8 p ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->Yeq(w2n rec)(globals w) ->Y8Q p w) ->evaluate(Yh guestFn_finish_child,s)=(Some(Exception evm_tag x),t) ->exists rec' ev',Yxb t base oev ocont rec' ev' /\Yeq(w2n rec')(globals t) /\low_kept low t s.
Proof.
intros LowH ResL C0 Qr Dr Gs Es Sub R0 Map Placed Order NotBase ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct finish_sp as(SXp&SLp&SXq&SLq&SXt&SLt).
destruct finish_fragments as(Fp&Dp&Xp&Np&Kr&Kp&Km&Kmm&Fq&Dq&Xq&Nq&Km' &Kmm' &Ft&Dt&Xt&Tail).
assert(GlR:forall p w,reached root start p w ->Ys9 Ypa w)by(intros p w P;exact(proj1(YcMW Ypa guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YMx w).
{ intros p w P;destruct Es as(y&Gy&Sy);pose proof(Yd9e root start p w _ _ P Gy)as Hg;destruct Hg as(z&Gz&Sz);exists z;split;[exact Gz|congruence]. }
pose proof Placed as(Ev&Cc&Chain&O0&O8).
destruct Chain as[ev' B Rd K0|rec0 ev0 parent prev kind m48 m56 B Rd P0 Q8 K16 Nz M48 M56 L1 L2 L3 Gap TailC];[contradiction|].
rewrite finish_body_shape in E,R,R0.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E)as H1;destruct H1 as(v1&u1&V1&S1&E1&Dm1&Dg1);clear E.
cbn[eval]in V1;rewrite Cc in V1;injection V1 as<-.
assert(V1:eval s(Var Global(strlit "cur_cont"))=Some(ValWord rec0))by exact Cc.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E1)as H2;destruct H2 as(v2&u2&V2&S2&E2&Dm2&Dg2);clear E1.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E2)as H3;destruct H3 as(v3&u3&V3&S3&E3&Dm3&Dg3);clear E2.
lazymatch type of V3 with eval ?st _=_=>pose proof(YdGM st rec0 0 v3 parent ltac:(hw)V3 P0)as Eq3 end;subst v3.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E3)as H4;destruct H4 as(v4&u4&V4&S4&E4&Dm4&Dg4);clear E3.
lazymatch type of V4 with eval ?st _=_=>pose proof(YdGM st rec0 16 v4 kind ltac:(hw)V4 K16)as Eq4 end;subst v4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E4)as H5;destruct H5 as(v5&u5&V5&S5&E5&Dm5&Dg5);clear E4.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E5)as H6;destruct H6 as(v6&u6&V6&S6&E6&Dm6&Dg6);clear E5.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E6)as H7;destruct H7 as(v7&u7&V7&S7&E7&Dm7&Dg7);clear E6.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E7)as H8;destruct H8 as(v8&u8&V8&S8&E8&Dm8&Dg8);clear E7.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E8)as H9;destruct H9 as(v9&u9&V9&S9&E9&Dm9&Dg9);clear E8.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E9)as H10;destruct H10 as(v10&u10&V10&S10&E10&Dm10&Dg10);clear E9.
pose proof(direct_decl_frame _ _ _ _ _ _ _ E10)as H11;destruct H11 as(v11&u11&V11&S11&E11&Dm11&Dg11);clear E10.
assert(Mend:memory t=memory u11)by exact((eq_trans Dm1(eq_trans Dm2(eq_trans Dm3(eq_trans Dm4(eq_trans Dm5(eq_trans Dm6(eq_trans Dm7(eq_trans Dm8(eq_trans Dm9(eq_trans Dm10 Dm11))))))))))).
assert(Gend:globals t=globals u11)by exact((eq_trans Dg1(eq_trans Dg2(eq_trans Dg3(eq_trans Dg4(eq_trans Dg5(eq_trans Dg6(eq_trans Dg7(eq_trans Dg8(eq_trans Dg9(eq_trans Dg10 Dg11))))))))))).
enough(Final:exists pr pa,Yxb u11 base oev ocont pr pa/\Yeq(w2n pr)(globals u11) /\low_kept low u11 s).
{ destruct Final as(pr&pa&Pl&Rest);exists pr,pa;rewrite Gend.
split;[exact(YK8 _ _ _ _ _ _ _ Mend Gend Pl)|].
split;[exact(proj1 Rest)|intros a La;rewrite Mend;exact(proj2 Rest a La)]. }
clear Mend Gend.
lazymatch type of E11 with evaluate(_,?st)=_=>set(w:=st)in E11 end.
assert(Rw:reached root start(Seq YuI(Seq Y5y(Seq YYj(Seq YxP(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YIu))))))w).
{ unfold w;repeat(eapply reached_child;[|apply dec_run;eassumption]);exact R. }
assert(RrW:Rr(Seq YuI(Seq Y5y(Seq YYj(Seq YxP(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YIu))))))w).
{ unfold w;repeat(eapply Cl;[|apply dec_run;eassumption|intros;discriminate|intros;discriminate]);exact R0. }
assert(Cw:code w=Yi)by exact C.
assert(Pw:Yxb w base oev ocont rec0 ev0)by exact(YK8 s w _ _ _ _ _ eq_refl eq_refl Placed).
assert(Ow:Yeq(w2n rec0)(globals w))by exact Order.
assert(Wrec:Ya w(strlit "rec")rec0)by(unfold w;hw).
assert(Wpar:Ya w(strlit "parent")parent)by(unfold w;hw).
assert(Mw:memory w=memory s)by reflexivity.
clearbody w.
assert(Cell:forall k,k<=16 ->YLT rec0 ev0(rec0+n2w k)%w).
{ intros k Kk;unfold YLT,YcM6;rewrite(cell_offset rec0 ev0 k Rd B ltac:(lia));lia. }
assert(Rpre:reached root start YuI w)by(eapply reached_child;[exact Rw|apply seq_left_run]).
assert(RrPre:Rr YuI w)by(eapply Cl;[exact RrW|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(Fin:exists rec' ev',Yxb u11 base oev ocont rec' ev' /\Yeq(w2n rec')(globals u11) /\low_kept low u11 w).
{ pose proof(YLj _ _ _ _ _ E11)as Sc1;destruct Sc1 as[(r' &Er&A1)|(y1&A1&E12)].
- injection Er as<-.
pose proof(YdA4 YuI w w u11 YuI _ base oev ocont rec0 ev0 Cw(Y4r root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF YuI w rec0 RrPre Fp SXp SLp YdGN(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1&_).
pose proof(YdAQ low LowH root start w u11 YuI _ base oev ocont rec0 ev0 C0 Qr Rpre Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw ResL A1)as Lw.
exists rec0,ev0;split;[exact P1|split;[exact(Y08 YuI w u11(w2n rec0)_ Cw ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(intros k In;cbn[YJJ List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)|exact Lw]].
- pose proof(YdA4 YuI w w y1 YuI None base oev ocont rec0 ev0 Cw(Y4r root start _ _ C0 Qr Rpre)(reached_root _ _)Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw(ResF YuI w rec0 RrPre Fp SXp SLp YdGN(proj1(proj2 Pw))Ow)A1)as Hp;destruct Hp as(P1&Keep1).
pose proof(YdAQ low LowH root start w y1 YuI None base oev ocont rec0 ev0 C0 Qr Rpre Fp Dp Xp(GlR _ _ Rpre)(EsR _ _ Rpre)Pw ResL A1)as Lw1.
pose proof(Y08 YuI w y1(w2n rec0)_ Cw ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(intros k In;cbn[YJJ List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)Ow A1 I)as O1.
assert(Lk:forall key,keeps_local key YuI=true ->FLOOKUP(locals y1)key=FLOOKUP(locals w)key)by(intros key K;exact(YeN key(YuI,w)K None y1 A1(or_introl eq_refl))).
assert(Hrec:Ya y1(strlit "rec")rec0)by(unfold Ya;rewrite(Lk _ Kr);exact Wrec).
assert(Hpar:Ya y1(strlit "parent")parent)by(unfold Ya;rewrite(Lk _ Kp);exact Wpar).
assert(G0:Yl y1 rec0 0=panSem.Word parent)by(unfold Yl;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact P0).
assert(G16:Yl y1 rec0 16=panSem.Word kind)by(unfold Yl;rewrite Keep1 by(apply Cell;lia);rewrite Mw;exact K16).
pose proof(YLj _ _ _ _ _ E12)as Sc2;destruct Sc2 as[(r' &Er&A2)|(y2&A2&E13)].
{ exfalso;injection Er as<-.
assert(Cy1:code y1=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(Yj1(Y5y,y1)Cy1 ltac:(vm_compute;reflexivity)_ _ A2 x eq_refl). }
pose proof(YLj _ _ _ _ _ E13)as Sc3;destruct Sc3 as[(r' &Er&A3)|(y3&A3&E14)].
{ exfalso;injection Er as<-.
assert(Cy2:code y2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ A2),(evaluate_code_invariant _ _ _ _ A1);exact Cw).
exact(Yj1(YYj,y2)Cy2 ltac:(vm_compute;reflexivity)_ _ A3 x eq_refl). }
pose proof(YdA5 y1 y2 y3 base oev ocont rec0 ev0 parent kind P1 Hrec Hpar G0 G16 Nz A2 A3)as Hpop.
destruct Hpop as(prev' &m48' &m56' &P3&Gap' &_&_&_&_&_&_).
pose proof(YcM1 _ _ _ _ A2)as Hy2;destruct Hy2 as(e2&_&Y2).
pose proof(YcM1 _ _ _ _ A3)as Hy3;destruct Hy3 as(e3&_&Y3).
assert(O3:Yeq(w2n prev')(globals y3)).
{ apply(scratch_order_up(w2n rec0));[destruct(YtQ ev0 Rd);lia|].
destruct O1 as(fp&sp&Fo1&So1&Oo);exists fp,sp;rewrite Y3,Y2;cbn[set_global set_globals globals];rewrite !FLOOKUP_UPDATE.
repeat(destruct(decide _)as[Eq|_];[discriminate Eq|]);exact(conj Fo1(conj So1 Oo)). }
assert(Ry3:reached root start(Seq YxP(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YIu)))y3).
{ eapply reached_child;[|exact(seq_right_run _ _ _ _ A3)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ A2)].
eapply reached_child;[exact Rw|exact(seq_right_run _ _ _ _ A1)]. }
assert(Rpost:reached root start YxP y3)by(eapply reached_child;[exact Ry3|apply seq_left_run]).
assert(RrPost:Rr YxP y3).
{ eapply Cl;[|apply seq_left_run|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A3)|intros;discriminate|intros;discriminate].
eapply Cl;[|exact(seq_right_run _ _ _ _ A2)|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrW|exact(seq_right_run _ _ _ _ A1)|intros;discriminate|intros;discriminate]. }
assert(Cy3:code y3=Yi)by exact(YJ _ _ C0 _ _ Ry3).
pose proof(YLj _ _ _ _ _ E14)as Sc4;destruct Sc4 as[(r' &Er&A4)|(y4&A4&E15)].
+injection Er as<-.
pose proof(YdA4 YxP y3 y3 u11 YxP _ base oev ocont prev' parent Cy3(Y4r root start _ _ C0 Qr Rpost)(reached_root _ _)Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3(ResF YxP y3 prev' RrPost Fq SXq SLq YdGO(proj1(proj2 P3))O3)A4)as Hq;destruct Hq as(P4&_).
pose proof(YdAQ low LowH root start y3 u11 YxP _ base oev ocont prev' parent C0 Qr Rpost Fq Dq Xq(GlR _ _ Rpost)(EsR _ _ Rpost)P3 ResL A4)as Lw4.
exists prev',parent;split;[exact P4|split;[exact(Y08 YxP y3 u11(w2n prev')_ Cy3 ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)ltac:(intros k In;cbn[YJJ List.map List.In]in In;destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity)O3 A4 I)|]].
intros a La;rewrite(Lw4 a La),Y3,Y2;exact(Lw1 a La).
+exfalso.
assert(Ry4:reached root start(Seq(panLang.Call(Some(None,None))(strlit "scratch_release")[Var Local(strlit "child_mark")]) (Seq(panLang.Call(Some(None,None))(strlit "frame_mem_release")[Var Local(strlit "child_mem_mark")])YIu))y4)by(eapply reached_child;[exact Ry3|exact(seq_right_run _ _ _ _ A4)]).
exact(Yj1(_,y4)(YJ _ _ C0 _ _ Ry4)finish_tail_quiet _ _ E15 x eq_refl). }
destruct Fin as(rec' &ev' &Pf&Of&Lf).
exists rec',ev';split;[refine(YK8 u11 _ _ _ _ _ _ _ _ Pf);reflexivity|split;[exact Of|]].
intros a La;exact(eq_trans(Lf a La)(f_equal(fun m=>m a)Mw)).
Qed.
End QKm.
Module Qaeb.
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
Import QT QN QU Qa1 Qam Qj4 QaA QbL QdF QcG QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC QaO Qs0 QlV Qhh QQ Qag QJ QDT Qzs QCl.
Import QbA Qao Qw4 Qow Qd2 Qr0 QrI Qus QGW Qo6 QcQ QbK Ql7 QmR Qav QDy QHX QGX QIj QHa LowCells Qjv Qar Qp4 Qbu Qk6.
Import Parameters.
Import alignment.
Import Qju Qm4 QGX QHa.
Theorem marked_start_child_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:YdA7 Rr fs_ok)(low:word 64->Prop)root(start s t:state 64 F)msg kind ret base oev ocont rec0 ev0 m48 m56: (forall a,low a ->w2n a<scratchStart) ->YdAP low root start -> (forall q u,reached root start(Seq q Ynz)u ->exists hp fp sp,YaI u hp fp sp/\YbA hp fp sp) ->code start=Yi ->Yqn root=true ->decls_good Ypa root=true ->Ys9 Ypa start ->YMx start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yh guestFn_start_child)s ->mapped s ->Ya s(strlit "cm")msg ->Ya s(strlit "kind")kind ->kind<>n2w 0 ->empty_word s ->YiW s YfT ->Ya s(strlit "child_mark")m48 ->Ya s(strlit "child_mem_mark")m56 ->w2n m56<=w2n m48 ->w2n m48<=w2n rec0 ->scratchStart<=w2n m56 ->Yxb s base oev ocont rec0 ev0 ->Yeq(w2n rec0)(globals s) -> (forall p w rec,Rr p w ->YZJ p=true ->excludes_site YEi neutral p=true ->check_live false p=true ->Yq8 p ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->Yeq(w2n rec)(globals w) ->Y8Q p w) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord m56) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord msg) ->w2n m56<=w2n msg ->w2n msg+176<=w2n m48 ->evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->exists(child rec:word 64),w2n child+280<=w2n rec0/\Yxb t base oev ocont rec child/\Yeq(w2n rec)(globals t) /\low_kept low t s.
Proof.
intros LowH ResL Arena C0 Qr Dr Gs Es Sub R0 Map Cm Kind Nz Ew Sc M48 M56 L1 L2 L3 Placed Order ResF FpS SpS Lmv Lmc E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct start_child_fragments as(Fp&Dp&Xp&Lp&Fa&Da&Xa&La).
destruct frame_start_fragment as(Fs&Ds&Xs&Xmp).
assert(GlR:forall p w,reached root start p w ->Ys9 Ypa w)by(intros p w P;exact(proj1(YcMW Ypa guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YMx w).
{ intros p w P;destruct Es as(x&Gx&Sx);destruct(Yd9e root start p w _ _ P Gx)as(y&Gy&Sy);exists y;split;[exact Gy|congruence]. }
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&endst& [= <-] &Body& ->).
lazymatch type of Body with evaluate(_,?st)=_=>set(s0:=st)in Body end.
destruct(YdA YgM _ s0 endst ret(fun a b x Bad=>YiD YgM eq_refl a b _ Bad)Body)as(u&Prefix&Guard).
assert(Keep_u:forall key,List.In key(strlit "cm"::strlit "kind"::YfT) ->FLOOKUP(locals u)key=FLOOKUP(locals s)key).
{ intros key In;cbn[YfT List.map List.In]in In.
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];match goal with|-context[FLOOKUP(locals u)?key]=>rewrite(Ybf key YgM eq_refl _ _ _ Prefix Logic.I)end;unfold s0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(U:Ya u(strlit "cm")msg/\Ya u(strlit "kind")kind).
{ split;unfold Ya;rewrite Keep_u by(cbn;auto);assumption. }
destruct(YOa _ _ _ _ _ _ _ Guard)as(G&Skip).
assert(Rs0:reached root start(Seq YgM(match Yh guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)by(eapply reached_child;[exact R|apply dec_run;reflexivity]).
assert(Rs0L:reached(Yh guestFn_start_child)s(Seq YgM(match Yh guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)by(eapply reached_child;[apply reached_root|apply dec_run;reflexivity]).
assert(Rp:reached root start YgM s0)by(eapply reached_child;[exact Rs0|apply seq_left_run]).
assert(RrS0:Rr(Seq YgM(match Yh guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end))s0)by(eapply Cl;[exact R0|apply dec_run;reflexivity|intros;discriminate|intros;discriminate]).
assert(RrP:Rr YgM s0)by(eapply Cl;[exact RrS0|apply seq_left_run|intros;discriminate|intros;discriminate]).
rewrite evaluate_eqn in Skip;cbn[evaluate_body]in Skip;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Skip.
destruct(Yrk _ _ _ _ _ _ Skip)as(args&pc&ls&sh&value&opened&A&L&Call&Rest).
pose proof(Yd9E _ _ _ _ _ _ _ _ _ _ _ _ Skip A L Call)as Normal.
assert(Ru:exists q,reached root start(Seq q Ynz)u/\reached(Yh guestFn_start_child)s(Seq q Ynz)u/\Rr(Seq q Ynz)u/\evaluate(q,u)=(None,set_locals(locals u)opened)).
{ refine(ex_intro _ _(conj _(conj _(conj _ Normal)))).
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>exact(seq_right_run g q _ _(YcRI g q _ _ _ eq_refl Guard))end].
eapply reached_child;[exact Rs0|exact(seq_right_run _ _ _ _ Prefix)].
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>exact(seq_right_run g q _ _(YcRI g q _ _ _ eq_refl Guard))end].
eapply reached_child;[exact Rs0L|exact(seq_right_run _ _ _ _ Prefix)].
- eapply Cl;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
eapply Cl;[|lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>exact(seq_right_run g q _ _(YcRI g q _ _ _ eq_refl Guard))end|intros;discriminate|intros;discriminate].
eapply Cl;[exact RrS0|exact(seq_right_run _ _ _ _ Prefix)|intros;discriminate|intros;discriminate]. }
destruct Ru as(qo&Ru&RuL&RuR&Nq).
assert(Rentry:reached root start Ynz(set_locals(locals u)opened))by(eapply reached_child;[exact Ru|exact(seq_right_run _ _ _ _ Nq)]).
assert(RrE:Rr Ynz(set_locals(locals u)opened))by(eapply Cl;[exact RuR|exact(seq_right_run _ _ _ _ Nq)|intros;discriminate|intros;discriminate]).
cbn[eval extra.OPT_MMAP]in A;rewrite(proj1 U),(proj2 U)in A;injection A as<-.
assert(Mu:mapped u)by exact(YI _ _ _ _ Prefix Map).
unfold lookup_code in L;rewrite(proj1 Mu),YaeG in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(frame:=st)in Call end.
  assert(P0:Yxb s0 base oev ocont rec0 ev0)by exact(YK8 s s0 _ _ _ _ _ eq_refl eq_refl Placed).
assert(O0:Yeq(w2n rec0)(globals s0))by(unfold s0;cbn[set_locals globals];exact Order).
assert(C1:code s0=Yi)by(unfold s0;cbn[set_locals code];exact C).
destruct(YdA4 YgM s0 s0 u YgM None base oev ocont rec0 ev0 C1(Y4r root start _ _ C0 Qr Rp)(reached_root _ _)Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0(ResF YgM s0 rec0 RrP Fp Xp Lp YdAC(proj1(proj2 P0))O0)Prefix)as(Pu&_).
pose proof(Y08 YgM s0 u(w2n rec0)None C1 Xp Lp YdAC O0 Prefix I)as Su.
pose proof(YdAQ low LowH root start s0 u YgM None base oev ocont rec0 ev0 C0 Qr Rp Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0 ResL Prefix)as Lpre.
  assert(Om0:Yeq(w2n msg)(globals s0))by(exists m56,msg;unfold s0;cbn[set_var set_locals globals];split;[exact FpS|split;[exact SpS|lia]]).
destruct(Y08 YgM s0 u(w2n msg)None C1 Xp Lp YdAC Om0 Prefix I)as(fp&sp&Fpu&Spu&Om).
assert(Efp:fp=m56).
{ assert(Fk:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals s0)(strlit "frame_mem_ptr"))by exact(Yap(strlit "frame_mem_ptr")YdGE fp_closed(YgM,s0)C1 prelude_keeps_fp _ _ Prefix).
rewrite Fpu in Fk;unfold s0 in Fk;cbn[set_var set_locals globals]in Fk;rewrite FpS in Fk;injection Fk as ->;reflexivity. }
assert(Low:scratchStart<=w2n fp)by(rewrite Efp;exact L3).
assert(Place:w2n msg+176<=w2n fp \/w2n sp<=w2n msg)by(right;lia).
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt m48);lia).
destruct(Yl u msg 120)as[len]eqn:Len;destruct(Yl u msg 40)as[gas]eqn:Gas;destruct(Yl u msg 48)as[bank]eqn:Bank.
destruct Su as(fp' &sp' &Fg&Sg&O');rewrite Fpu in Fg;injection Fg as<-;rewrite Spu in Sg;injection Sg as<-.
assert(K:Ya frame(strlit "kind")kind/\Ya frame(strlit "msg")msg)by(split;unfold Ya;change(FLOOKUP((FEMPTY|+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord kind)) (strlit "kind")=Some(ValWord kind)) ||change(FLOOKUP((FEMPTY|+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord kind)) (strlit "msg")=Some(ValWord msg));rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof Pu as(EvU&_).
pose proof(YHC frame opened ev0 msg fp sp len value(conj(proj1 Mu)(proj2 Mu))EvU(proj2 K)Fpu Spu ltac:(lia)Place Room Len Call)as Fit.
assert(Ewu:empty_word frame).
{ destruct Ew as(w&Gw);exists w.
change(FLOOKUP(globals u)(strlit "evm_empty")=Some(ValWord w)).
rewrite(Yap(strlit "evm_empty")YdAE empty_closed(YgM,s0)C1 prelude_keeps_empty _ _ Prefix);exact Gw. }
destruct(YdGB frame opened base oev ocont rec0 ev0 kind msg fp sp len gas bank value(conj(proj1 Mu)(proj2 Mu)) (YK8 u frame _ _ _ _ _ eq_refl eq_refl Pu)(proj1 K)(proj2 K)Fpu Spu Low(proj1 O')(proj2 O')Place Room Len Fit Gas Bank Ewu Call)as(child&rec& -> &Gap&Below&Record&Evt&Rt&N0&N8&N16&Tail&B0&B8).
destruct(Arena _ _ Ru)as(hp&fpa&spa&Ap&Oa).
assert(Ap':YaI frame hp fpa spa)by exact Ap.
pose proof(YXc frame opened ev0 kind msg hp fpa spa _(conj(proj1 Mu)(proj2 Mu))Ewu Ap' Oa ltac:(destruct Ap as(_&Fa9&Sa9);rewrite Fpu in Fa9;injection Fa9 as<-;rewrite Spu in Sa9;injection Sa9 as<-;exact Place)Room ltac:(unfold Y8;change(memory frame(msg+n2w 120)%w)with(Yl u msg 120);rewrite Len;exact Fit) (proj1 Pu)(ex_intro _ rec0(proj1(proj2 Pu)))(proj1 K)(proj2 K)Call)as Hopen.
destruct Hopen as(_&Lopen&_).
destruct(Ybq9 frame opened _(proj1 Mu)Call)as(_& (rec' &Rc&So)).
rewrite Rt in Rc;injection Rc as<-.
  set(entry:=set_locals(locals u)opened).
assert(Ce:code entry=Yi).
{ change(code opened=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact(proj1 Mu). }
assert(Me:mapped entry)by exact(YI _ _ _ _ Call(conj(proj1 Mu)(proj2 Mu))).
assert(Scal:YiW entry(strlit "csnap"::YfT)).
{ intros k[<-|In].
- pose proof(YbFw(strlit "csnap")YgM eq_refl s0 u None Prefix Logic.I)as Shape.
unfold YKo,s0 in Shape;cbn[set_var set_locals locals]in Shape;rewrite FLOOKUP_UPDATE in Shape.
change(option_map(@shape_of 64)(FLOOKUP(locals u)(strlit "csnap"))=Some One)in Shape.
destruct(FLOOKUP(locals u)(strlit "csnap"))as[[[w]|fs|ty fs]|]eqn:W;try discriminate Shape;exists w;exact W.
- destruct(Sc k In)as(w&W);exists w;unfold Ya;change(FLOOKUP(locals u)k=Some(ValWord w));rewrite Keep_u by(right;right;exact In);exact W. }
destruct(resume_record_marks_R Rr Cl entry endst rec ret RrE Me Rt Scal Rest)as(entry2&final&out&At2r&Me2&Ge2&F48&F56&F0&Upper&Body2&End2).
pose proof(Sub _ _ At2r)as At2.
assert(Far:forall a,YLT rec0 ev0 a \/w2n rec0<=w2n a ->~Qm4.YKi rec a).
{ intros a Where(off&Off& ->).
unfold YLT,YcM6 in Where;rewrite(cell_offset rec child off Record Below ltac:(lia))in Where.
destruct(YcM7 opened base rec0 ev0(Yd9y opened base rec0 ev0 Tail))as(Bt&_).
lia. }
assert(Tail2:marked_chain entry2 base rec0 ev0).
{ apply(YdA0 opened entry2 base rec0 ev0 Tail);intros a Cell;exact(Upper a(Far a(or_introl Cell))). }
assert(BaseFar:forall k,k<=16 ->w2n rec0<=w2n(base+n2w k)%w).
{ intros k Kk;pose proof(Yd9y opened base rec0 ev0 Tail)as Fc.
rewrite(YcMA opened base rec0 ev0 k Fc ltac:(lia));destruct(YcM8 opened base rec0 ev0 Fc)as[<-|Fr];[lia|].
destruct(YcM7 opened base rec0 ev0 Fc);lia. }
assert(P2:Yxb entry2 base oev ocont rec child).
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
- split;unfold Yl;rewrite Upper by(apply Far;right;apply BaseFar;lia);[exact B0|exact B8]. }
destruct frame_start_sp as(XsF&LvF).
destruct(YdA4(Yh guestFn_frame_start)entry2 entry2 final(Yh guestFn_frame_start)_ base oev ocont rec child(proj1 Me2) (Y4r root start _ _ C0 Qr At2)(reached_root _ _)Fs Ds Xs(GlR _ _ At2)(EsR _ _ At2)P2(ResF _ entry2 rec At2r Fs XsF LvF YdGF ltac:(rewrite Ge2;exact Rt)ltac:(rewrite Ge2;exact So))Body2)as(Pf&_).
pose proof(YdAQ low LowH root start entry2 final(Yh guestFn_frame_start)_ base oev ocont rec child C0 Qr At2 Fs Ds Xs(GlR _ _ At2)(EsR _ _ At2)P2 ResL Body2)as Lstart.
assert(RecLow:scratchStart<=w2n rec).
{ pose proof(YH2 frame opened _(conj(proj1 Mu)(proj2 Mu))(ex_intro _ hp(ex_intro _ fpa(ex_intro _ spa(conj Ap' Oa))))Call I)as Ga.
destruct Ga as(h2&f2&s2& (H2&F2&S2) &O2).
destruct So as(f3&s3&F3&S3&O3);rewrite F2 in F3;injection F3 as<-.
unfold YbA in O2;lia. }
pose proof(Y08 Ynz entry endst(w2n rec)_ Ce Xa La YdAD So Rest I)as Send.
injection End2 as Mend Gend.
assert(Lall:low_kept low endst s).
{ intros a Lw;pose proof(LowH a Lw)as Ha.
rewrite Mend,(Lstart a Lw),Upper.
- change(memory opened a=memory s a);rewrite(Lopen a Ha);exact(Lpre a Lw).
- intros(off&Off&Ea);subst a;rewrite(cell_offset rec child off Record Below ltac:(lia))in Ha;lia. }
exists child,rec;split;[lia|split;[|split;[exact Send|exact Lall]]].
exact(YK8 endst(set_locals(res_var(locals endst)(strlit "csnap",FLOOKUP(locals s)(strlit "csnap")))endst)_ _ _ _ _ eq_refl eq_refl(YK8 final endst _ _ _ _ _ Mend Gend Pf)).
Qed.
End Qaeb.
Module Qaec.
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
Import QT QN Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC QlV Qhh QQ QJ QDT.
Import QbA Qao Qw4 Qow Qd2 Qr0 QrI Qus QGW Qo6 QcQ Ql7 Qch QmR Qav QDy QHX QIj QHa QfO QL4 QHY LowCells.
Import Parameters.
Import alignment.
Import Qm4 Qo6 Ql7 QmR.
Theorem marked_start_child_evm_low_R {F}(Rr:prog 64->state 64 F->Prop)(Cl:YdA7 Rr fs_ok)(low:word 64->Prop)root(start s t:state 64 F)x base oev ocont rec0 ev0: (forall a,low a ->w2n a<scratchStart) ->YdAP low root start ->code start=Yi ->Yqn root=true ->decls_good Ypa root=true ->Ys9 Ypa start ->YMx start ->(forall p w,Rr p w ->reached root start p w) ->Rr(Yh guestFn_start_child)s ->mapped s ->Yxb s base oev ocont rec0 ev0 ->Yeq(w2n rec0)(globals s) -> (forall p w rec,Rr p w ->YZJ p=true ->excludes_site YEi neutral p=true ->check_live false p=true ->Yq8 p ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rec) ->Yeq(w2n rec)(globals w) ->Y8Q p w) ->evaluate(Yh guestFn_start_child,s)=(Some(Exception evm_tag x),t) ->Yxb t base oev ocont rec0 ev0/\Yeq(w2n rec0)(globals t) /\low_kept low t s.
Proof.
intros LowH ResL C0 Qr Dr Gs Es Sub R0 Map Placed Order ResF E;pose proof(proj1 Map)as C;pose proof(Sub _ _ R0)as R.
destruct start_child_fragments as(Fp&Dp&Xp&Lp&_).
destruct frame_start_fragment as(_&_&_&Xmp).
assert(GlR:forall p w,reached root start p w ->Ys9 Ypa w)by(intros p w P;exact(proj1(YcMW Ypa guest_sizes_good root start p w C0 Dr Gs P))).
assert(EsR:forall p w,reached root start p w ->YMx w).
{ intros p w P;destruct Es as(y&Gy&Sy);destruct(Yd9e root start p w _ _ P Gy)as(z&Gz&Sz);exists z;split;[exact Gz|congruence]. }
rewrite start_child_exn_shape in E,R,R0.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ s))as[o u]eqn:B;injection E as -> <-.
set(s0:=set_locals(locals s|+ (strlit "csnap",ValWord(n2w 0)))s)in B.
assert(Rs0:reached root start(Seq YgM(Seq(If YdIP(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip) (Seq panLang.Skip(Seq YdIQ Ynz))))s0)by(eapply reached_child;[exact R|exact(dec_run(strlit "csnap")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
assert(Rp:reached root start YgM s0)by(eapply reached_child;[exact Rs0|apply seq_left_run]).
assert(RrS0:Rr(Seq YgM(Seq(If YdIP(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip) (Seq panLang.Skip(Seq YdIQ Ynz))))s0)by(eapply Cl;[exact R0|exact(dec_run(strlit "csnap")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)|intros;discriminate|intros;discriminate]).
assert(RrP:Rr YgM s0)by(eapply Cl;[exact RrS0|apply seq_left_run|intros;discriminate|intros;discriminate]).
assert(P0:Yxb s0 base oev ocont rec0 ev0)by exact(YK8 s s0 _ _ _ _ _ eq_refl eq_refl Placed).
assert(C1:code s0=Yi)by exact C.
assert(Inv:forall u r,evaluate(YgM,s0)=(r,u) ->Yb2a r ->Yxb u base oev ocont rec0 ev0/\Yeq(w2n rec0)(globals u) /\low_kept low u s).
{ intros u1 r A Hr;split;[exact(proj1(YdA4 YgM s0 s0 u1 YgM r base oev ocont rec0 ev0 C1(Y4r root start _ _ C0 Qr Rp)(reached_root _ _)Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0(ResF YgM s0 rec0 RrP Fp Xp Lp YdAC(proj1(proj2 P0))Order)A))|].
split;[exact(Y08 YgM s0 u1(w2n rec0)r C1 Xp Lp YdAC Order A Hr)|].
exact(YdAQ low LowH root start s0 u1 YgM r base oev ocont rec0 ev0 C0 Qr Rp Fp Dp Xmp(GlR _ _ Rp)(EsR _ _ Rp)P0 ResL A). }
assert(Fin:Yxb u base oev ocont rec0 ev0/\Yeq(w2n rec0)(globals u) /\low_kept low u s).
{ destruct(YLj _ _ _ _ _ B)as[(r' &Er&A)|(u1&A&B2)].
- injection Er as<-;exact(Inv u _ A I).
- destruct(Inv u1 None A I)as(P1&O1&Lw1).
destruct(YLj _ _ _ _ _ B2)as[(r' &_&G)|(u2&G&B3)].
+destruct(YdIR _ _ _ _ _ _ G)as(Mg&Gg).
split;[exact(YK8 u1 u _ _ _ _ _ Mg Gg P1)|split;[unfold Yeq in*;rewrite Gg;exact O1|intros a La';rewrite Mg;exact(Lw1 a La')]].
+exfalso;destruct(YdIR _ _ _ _ _ _ G)as(Mg&Gg).
assert(Cu2:code u2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ G),(evaluate_code_invariant _ _ _ _ A);exact C1).
destruct(YLj _ _ _ _ _ B3)as[(r' &_&Sk)|(u3&Sk&B4)].
*rewrite evaluate_eqn in Sk;discriminate Sk.
*rewrite evaluate_eqn in Sk;injection Sk as<-.
destruct(YLj _ _ _ _ _ B4)as[(r' &Eq&Op)|(u4&Op&Af)].
-- injection Eq as<-.
exact(Yj1(YdIQ,u2)Cu2 ltac:(vm_compute;reflexivity)_ _ Op x eq_refl).
-- assert(Cu4:code u4=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Op);exact Cu2).
exact(YdAO u4 u x Cu4 Af). }
destruct Fin as(Pu&Ou&Lu);split;[refine(YK8 u _ _ _ _ _ _ _ _ Pu);reflexivity|split;[exact Ou|exact Lu]].
Qed.
End Qaec.
Module QJK.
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
Import QT QN QU Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qhh Qag QJ Qaf QDT.
Import QY QbA Qao Qw4 Qow Qd2 Qr0 QrI Qus QCr QGW Qo6 QcQ Ql7 QmR Qav QDy QHX QHa QfO Qaq Qj0 LowCells Qaeb Qaec Qar Qcs QMi QBF Qk9 Quw QLv QMF.
Import list.
Import alist.
Import Parameters.
Import alignment.
  Import Qv0 Qm4 QiP Quw QLv Qav.
Section DispLow.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=Yi.
Hypothesis Qr:Yqn root=true.
Hypothesis Dr:decls_good Ypa root=true.
Hypothesis Gs:Ys9 Ypa start.
Hypothesis Es:YMx start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y9Y g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Tab:forallb(YaF(w_call W)YmW)(functions guestAst)=true.
Hypothesis ResA:YdAd W root start.
Hypothesis MSum:YdIU W root start.
Hypothesis ResLA:YdAb W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->YN p g args ->entry_call s g args q ls rt ->forall a,low a ->Yft q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->YN p(strlit "child_message")args ->exists hp fp sp,YaI s hp fp sp/\YbA hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q Ynz)u ->exists hp fp sp,YaI u hp fp sp/\YbA hp fp sp.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc ls sh ->Yxb s base oev ocont rec ev ->Yeq(w2n rec)(globals s) ->forall c v m,YdL3 s rec c v m ->YdL4(set_locals ls(dec_clock s))m v.
Definition dinv:=YIx(F:=F)base oev ocont.
Lemma YdLV p(s:state 64 F)f args pc ls rt o u:reached root start p s ->YN p f args ->YS5 f args=true ->entry_call s f args pc ls rt ->dinv s ->YdAP low pc(set_locals ls(dec_clock s)) ->evaluate(pc,set_locals ls(dec_clock s))=(o,u) ->low_kept low u s.
Proof.
intros At Here Ok Entry(rec&ev&P&O)ResLC Run.
pose proof(YJ _ _ C0 _ _ At)as Cs.
unfold YS5 in Ok;apply Bool.andb_true_iff in Ok as(Xc&Lc).
assert(N:neutral f=true)by(cbn[excludes_site plain_call]in Xc;apply Bool.andb_true_iff in Xc as(_&Xc);exact Xc).
destruct neutral_frame_globals as(Gev&Gcc).
pose proof(YTP root start s p f args pc ls rt At Here Entry)as Lift.
assert(Rb:reached root start pc(set_locals ls(dec_clock s)))by exact(Lift _ _(reached_root _ _)).
assert(Fn:YZJ pc=true).
{ unfold YZJ;rewrite(YBv(strlit "ev")neutral Gev s f args pc ls rt Cs Entry N);exact(YBv(strlit "cur_cont")neutral Gcc s f args pc ls rt Cs Entry N). }
pose proof Entry as(vs&_&L&_).
pose proof(proj2(YcMT Ypa guest_sizes_good s f vs pc ls rt Cs L))as Dg.
pose proof(YeP mark_store neutral neutral_no_mark_store s f args pc ls rt Cs Entry N)as Xm.
exact(YdAQ low LowH pc(set_locals ls(dec_clock s))_ u pc o base oev ocont rec ev Cs(checked_callee _ _ _ _ _ _ Cs Entry)(reached_root _ _)Fn Dg Xm(GlR root start C0 Dr Gs _ _ Rb)(EsR root start Es _ _ Rb) (YK8 s(set_locals ls(dec_clock s))_ _ _ _ _ eq_refl eq_refl P)ResLC Run).
Qed.
Lemma YdLW p(s:state 64 F):reached_av W root start p s ->code s=Yi ->excludes_site(w_call cm_w)YdKT p=true ->YdAP low p s.
Proof.
intros Ap C Xb.
apply(YdAc W low p s(YdAh W low root start _ _ ResLA Ap)).
intros body e'(p' &s' &g&args' &ls' &rt' &Ap' &Wg&Here' &Entry' & ->)a La.
assert(Ncm:cm_w g=false).
{ pose proof(YaU _ _ cm_table _ _ p' s' C Xb(Y7f _ _ _ _ _ Ap'))as Off.
destruct p';cbn[YN]in Here';try contradiction;destruct Here' as[->_];cbn[w_call]in Off;exact Off. }
exact(LSum p' s' g args' body ls' rt'(YdAf W root start _ _ p' s' Ap Ap')Wg Ncm Here' Entry' a La).
Qed.
Lemma YdLX p(s:state 64 F)f args pc ls rt:reached_av W root start p s ->code s=Yi ->YN p f args ->entry_call s f args pc ls rt ->YdKT f=true ->W f=false ->YdAP low pc(set_locals ls(dec_clock s)).
Proof.
intros Aa C Here Entry Al Wf.
assert(Edge:child_run p s pc(set_locals ls(dec_clock s))).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
exact(YdLW _ _(YdAY W root start _ _ _ _ _ _ Aa Edge Here Wf)C(YeP _ _ cm_table _ _ _ _ _ _ C Entry Al)).
Qed.
Lemma YdLY p(s:state 64 F)f args pc ls rt:reached_av W root start p s ->W f=true ->cm_w f=false ->YN p f args ->entry_call s f args pc ls rt ->YdAP low pc(set_locals ls(dec_clock s)).
Proof.
intros Aa Wf Ncm Here Entry.
assert(S:forall a,low a ->Yft pc(set_locals ls(dec_clock s))a)by(intros a La;exact(LSum p s f args pc ls rt Aa Wf Ncm Here Entry a La)).
split.
- intros dst_e val_e u dst v R _ _ D V a La;exact(proj1(S a La)_ _ _ _ _ R D V).
- intros dst_e val_e u dst R D a La;exact(proj2(S a La)_ _ _ _ R D).
Qed.
Lemma YdLZ p(s:state 64 F)f args pc ls rt:reached_av W root start p s ->code s=Yi ->YN p f args ->entry_call s f args pc ls rt ->neutral f=true ->cm_w f=false ->YdAP low pc(set_locals ls(dec_clock s)).
Proof.
intros Aa C Here Entry N Ncm;destruct(W f)eqn:Wf;[exact(YdLY p s f args pc ls rt Aa Wf Ncm Here Entry)|].
exact(YdLX p s f args pc ls rt Aa C Here Entry(YdL6 f N Ncm)Wf).
Qed.
Lemma YdLa(st:state 64 F)args q ls rt c fv:code st=Yi ->entry_call st(strlit "child_message")args q ls rt ->FLOOKUP(globals st)(strlit "scratch_ptr")=Some(ValWord c) ->FLOOKUP(globals st)(strlit "frame_mem_ptr")=Some(ValWord fv) ->w2n fv<=w2n c ->scratchStart<=w2n fv ->YdAP low q(set_locals ls(dec_clock st)).
Proof.
intros C Entry Sp Fp Ord Lo.
assert(Sum:forall a,low a ->Yft q(set_locals ls(dec_clock st))a).
{ intros a La;apply(YdKt st args q ls rt a C Entry);exists fv,c;split;[exact Fp|split;[exact Sp|split;[exact Ord|left]]].
pose proof(LowH8 a La);lia. }
split.
- intros dst_e val_e u dst v R _ _ D V a La;exact(proj1(Sum a La)_ _ _ _ _ R D V).
- intros dst_e val_e u dst R D a La;exact(proj2(Sum a La)_ _ _ _ R D).
Qed.
Lemma YdLb p(st:state 64 F)f l pc ls rt o u:reached root start p st ->reached_av W root start p st ->YN p f l ->entry_call st f l pc ls rt -> (Y9Y f=true \/YS5 f l=true) ->cm_w f=false ->dinv st ->evaluate(pc,set_locals ls(dec_clock st))=(o,u) -> (exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->dinv u.
Proof.
intros At Aa Here Entry Which Ncm I Run Out;pose proof(YJ _ _ C0 _ _ At)as Cs.
assert(Ie:dinv(set_locals ls(dec_clock st)))by(refine(Y96 base oev ocont st _ _ _ I);reflexivity).
destruct Which as[Dp|Nc].
- pose proof(YdL1 st f l pc ls rt Cs Entry Dp)as Kb.
pose proof(YTP root start st p f l pc ls rt At Here Entry)as Lift.
assert(Aav:reached_av W root start pc(set_locals ls(dec_clock st))).
{ apply(av_child _ _ _ _ _ _ _ Aa);[destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]|exact(YdLC W _ _ _ _ _ _ Here(Wd f Dp))]. }
refine(YdLF root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(pc,_)Off(Lift _ _(reached_root _ _))Aav Kb Ie Logic.I o u Run _).
destruct Out as[(v& -> &_)|(v& ->)];[right;left;exists v;reflexivity|right;right;exists v;reflexivity].
- assert(N:neutral f=true)by(unfold YS5 in Nc;apply Bool.andb_true_iff in Nc as(Xc&_);cbn[excludes_site plain_call]in Xc;apply Bool.andb_true_iff in Xc as(_&Xc);exact Xc).
assert(ResC:Y8Q pc(set_locals ls(dec_clock st))).
{ destruct I as(rec&ev&P&O);pose proof P as(_&Cc&_).
destruct(W f)eqn:Wf.
- exact(YdIW W root start C0 Wn MSum p st f l pc ls rt rec Aa Wf Here Entry Cc O).
- unfold YS5 in Nc;apply Bool.andb_true_iff in Nc as(Xc&Lc).
exact(YdKv W root start p(plain_call f l)st f l pc ls rt rec C0 Wn Tab ResA MSum Aa Wf N Here(conj eq_refl eq_refl)Entry Xc Lc(YdL2 f l)Cc O). }
exact(YdL5 root start base oev ocont C0 Dr Gs Es p st f l pc ls rt o u At Here Nc Entry I ResC Run Out).
Qed.
Lemma YdLc(s u t:state 64 F):low_kept low t u ->low_kept low u s ->low_kept low t s.
Proof. intros A B a La;rewrite(A a La);exact(B a La). Qed.
Ltac lsame:=intros ? ?;reflexivity.
Ltac noc Cn:=let D:=fresh in let v:=fresh in destruct Cn as[D|[(v&D)|(v&D)]];discriminate D.
Ltac noc2 Out:=let D:=fresh in destruct Out as[D|D];[discriminate D|noc D].
Ltac dcall_pre E Cn A L Ck Entry:=rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[?vs|]eqn:A;[|injection E as<- _;noc Cn];destruct(lookup_code _ _ _)as[[?b[?ls ?rt]]|]eqn:L;[|injection E as<- _;noc Cn];destruct(clock _=?0)eqn:Ck;[injection E as<- _;noc Cn|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
  Lemma YdLd(st:state 64 F)args o u:reached root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->reached_av W root start(panLang.Call(Some(None,None))(strlit "start_child")args)st ->launch_args args=true ->dinv st ->phase_ok P3 st ->evaluate(panLang.Call(Some(None,None))(strlit "start_child")args,st)=(o,u) -> (o=None \/continues o) ->low_kept low u st.
Proof.
intros At Aa La I(rec0&c&v&m&Lf)E Out.
pose proof(YJ _ _ C0 _ _ At)as Cs.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- _;noc2 Out].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as<- _;noc2 Out].
destruct(clock st=?0)eqn:Ck;[injection E as<- _;noc2 Out|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
assert(Entry:entry_call st(strlit "start_child")args b ls rt)by(exists vs;auto).
destruct(YdKR st args b ls rt Cs Entry)as(-> &a&k' &c' &d&x&f&g&h&A' &Cm&Kd&M48&M56&Sc).
destruct(YdL8 args La)as(k&a4&a5&a6&a7&Nz& ->).
destruct(YdL9 _ _ _ _ _ _ _ _ _ _ _ A')as(E0&E1&E2&E3);cbn[eval]in E0,E1,E2,E3.
destruct Lf as(Hc&Hv&Hm&Cc0&Sp&Fp&L1&L1' &L2).
unfold Ya in Hc,Hv,Hm;rewrite Hm in E0;rewrite Hc in E2;rewrite Hv in E3;injection E0 as<-;injection E1 as<-;injection E2 as<-;injection E3 as<-.
destruct I as(rec&ev&P&O);pose proof P as(Ev&Cc&_);rewrite Cc0 in Cc;injection Cc as<-.
destruct(Sites _ st _ _ ls rt rec0 ev At(conj eq_refl eq_refl)Entry P O c v m(conj Hc(conj Hv(conj Hm(conj Cc0(conj Sp(conj Fp(conj L1(conj L1' L2)))))))))as(Me&Ew&L3).
assert(L4:w2n v<=w2n c)by lia.
pose proof(YTP root start st _ _ _ _ ls rt At(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
destruct(YcMT Ypa guest_sizes_good st _ vs _ ls rt Cs L)as(Gse&Ds).
pose proof(checked_callee _ _ _ _ _ _ Cs Entry)as Qs.
pose proof(EsR root start Es _ _ Rb)as Ese.
pose(RrS:=fun q w=>reached(Yh guestFn_start_child)(set_locals ls(dec_clock st))q w/\reached_av W root start q w).
assert(ClS:YdA7 RrS fs_ok)by(apply YdKu;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0S:RrS(Yh guestFn_start_child)(set_locals ls(dec_clock st))).
{ split;[apply reached_root|eapply(YdAY W);[exact Aa|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wsc]]. }
assert(SubS:forall q w,RrS q w ->reached(Yh guestFn_start_child)(set_locals ls(dec_clock st))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFS:forall q w rc,RrS q w ->YZJ q=true ->excludes_site YEi neutral q=true ->check_live false q=true ->Yq8 q ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->Yeq(w2n rc)(globals w) ->Y8Q q w)by(intros zq zw zr ZH;exact(YdIV W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
pose proof(YdLX _ st _ _ _ ls rt Aa Cs(conj eq_refl eq_refl)Entry(proj2 neutral_cm)Wsc)as ResLC.
assert(ArenaC:forall q w,reached(Yh guestFn_start_child)(set_locals ls(dec_clock st))(Seq q Ynz)w ->exists hp fp sp,YaI w hp fp sp/\YbA hp fp sp)by(intros q w Rw;exact(Arena q w(reached_trans _ _ _ _ _ _ Rb Rw))).
destruct(evaluate(Yh guestFn_start_child,_))as[o1 v1]eqn:Run.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc2 Out).
- destruct(negb _)eqn:Sh in E;[injection E as<- _;noc2 Out|];injection E as<- <-.
destruct(marked_start_child_low_R RrS ClS low(Yh guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 m k val base oev ocont rec0 ev c v LowH ResLC ArenaC Cs Qs Ds Gse Ese SubS R0S Me Cm Kd Nz Ew Sc M48 M56 L4 L2 L3(YK8 st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Fp Sp L1 L1' Run)as(child&recn&_&_&_&Lw).
exact Lw.
- injection E as<- <-;destruct Out as[D|[D|[(w&D)|(w&D)]]];try discriminate D.
injection D as -> ->.
destruct(marked_start_child_evm_low_R RrS ClS low(Yh guestFn_start_child)(set_locals ls(dec_clock st))(set_locals ls(dec_clock st))v1 w base oev ocont rec0 ev LowH ResLC Cs Qs Ds Gse Ese SubS R0S Me(YK8 st(set_locals ls(dec_clock st))_ _ _ _ _ eq_refl eq_refl P)O ResFS Run)as(_&_&Lw).
exact Lw.
Qed.
Theorem YdLe(x:prog 64*state 64 F):forall ph,reached root start(fst x)(snd x) ->reached_av W root start(fst x)(snd x) ->disp_ok ph(fst x)=true ->dinv(snd x) ->phase_ok ph(snd x) ->forall r t,evaluate x=(r,t) ->continues r ->low_kept low t(snd x).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros ph At Aa K I Ph r t E Cn.
pose proof(YJ _ _ C0 _ _ At)as Cs.
assert(DR:forall ph' q u,reached root start q u ->reached_av W root start q u ->disp_ok ph' q=true ->dinv u ->phase_ok ph' u ->forall rr v,evaluate(q,u)=(rr,v) ->continues rr ->dinv v)by(intros ph' q u Rq Raq Kq Iu Pu rr v Ev Cv;exact(YdLF root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(q,u)ph' Rq Raq Kq Iu Pu rr v Ev Cv)).
assert(Desc:forall ph' q u,child_run p st q u ->~YdAV W p st q u ->disp_ok ph' q=true ->dinv u ->phase_ok ph' u ->forall rr v,evaluate(q,u)=(rr,v) ->continues rr ->low_kept low v u).
{ intros ph' q u Step NE Kq Iu Pu rr v Ev Cv;exact(IH(q,u)(YOf _ _ _ _ Step)ph'(reached_child _ _ _ _ _ _ At Step)(av_child _ _ _ _ _ _ _ Aa Step NE)Kq Iu Pu rr v Ev Cv). }
assert(Callee:forall f l pc ls rt o u,YN p f l ->entry_call st f l pc ls rt -> (Y9Y f=true \/YS5 f l=true) ->cm_w f=false ->evaluate(pc,set_locals ls(dec_clock st))=(o,u) -> (exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->low_kept low u st).
{ intros f l pc ls rt o u Here Entry Which Ncm Run Out.
assert(Ie:dinv(set_locals ls(dec_clock st)))by(refine(Y96 base oev ocont st _ _ _ I);reflexivity).
destruct Which as[Dp|Nc].
- pose proof(YdL1 st f l pc ls rt Cs Entry Dp)as Kb.
assert(Step:child_run p st pc(set_locals ls(dec_clock st))).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)]. }
apply(Desc Off _ _ Step(YdLC W _ _ _ _ _ _ Here(Wd f Dp))Kb Ie Logic.I o u Run);destruct Out as[(v& -> &_)|(v& ->)];[right;left;exists v;reflexivity|right;right;exists v;reflexivity].
- assert(N:neutral f=true)by(unfold YS5 in Nc;apply Bool.andb_true_iff in Nc as(Xc&_);cbn[excludes_site plain_call]in Xc;apply Bool.andb_true_iff in Xc as(_&Xc);exact Xc).
exact(YdLV p st f l pc ls rt o u At Here Nc Entry I(YdLZ p st f l pc ls rt Aa Cs Here Entry N Ncm)Run). }
destruct ph.
- destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];cbn[disp_ok]in K;try discriminate K.
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as _<-;lsame.
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[val|]eqn:V;[|injection E as<- _;noc Cn].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|injection E as<- _;noc Cn].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
exact(Desc Off _ _(dec_run _ _ _ _ _ _ V S)ltac:(apply YdLB;intros ? ? H;exact H)K ltac:(refine(Y96 base oev ocont st _ _ _ I);reflexivity)Logic.I _ _ B Cn).
+destruct vk;[|discriminate K].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e);[|injection E as<- _;noc Cn];destruct(is_valid_value _ _ _ _);injection E as<- <-;[lsame|noc Cn].
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st ea)as[[[dst]| |]|]eqn:D;try(injection E as<- _;noc Cn);destruct(eval st eb)as[val|]eqn:Vv;try(injection E as<- _;noc Cn).
destruct(mem_stores _ _ _ _)as[m|]eqn:Sm;[injection E as _<-|injection E as<- _;noc Cn].
destruct I as(rec&ev&P&O);pose proof P as(Ev&Cc&Chain&_).
destruct(YcM7 st base rec ev(Yd9y st base rec ev Chain))as(B&R).
destruct(YtQ ev R)as(_&Lo).
intros a La;cbn[memory set_memory];refine(YDz a _ _ _ _ _ _ Sm).
destruct(Yd9i ea eb)eqn:G.
*assert(Bl:w2n a<w2n ev)by(pose proof(LowH a La);unfold scratchStart in*;lia).
exact(YdA3 st ea eb rec ev dst val a(GlR root start C0 Dr Gs _ _ At)(EsR root start Es _ _ At)G Ev R B D Vv(or_introl Bl)).
*apply Bool.negb_true_iff in K.
exact(proj1 ResLA ea eb st dst val Aa G K D Vv a La).
+apply Bool.andb_true_iff in K as(K1&K2).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[o u]eqn:L;destruct o as[res|].
*injection E as<- <-;exact(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply YdLB;intros ? ? H;exact H)K1 I Logic.I _ _ L Cn).
*pose proof(DR Off _ _(reached_child _ _ _ _ _ _ At(seq_left_run p1 p2 st))(av_child _ _ _ _ _ _ _ Aa(seq_left_run p1 p2 st)ltac:(apply YdLB;intros ? ? H;exact H))K1 I Logic.I _ _ L(or_introl eq_refl))as Iu.
exact(YdLc _ _ _(Desc Off _ _(seq_right_run _ _ _ _ L)ltac:(apply YdLB;intros ? ? H;exact H)K2 Iu Logic.I _ _ E Cn)(Desc Off _ _(seq_left_run p1 p2 st)ltac:(apply YdLB;intros ? ? H;exact H)K1 I Logic.I _ _ L(or_introl eq_refl))).
+apply Bool.andb_true_iff in K as(K1&K2).
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| | ]|]eqn:G;try(injection E as<- _;noc Cn).
pose proof(branch_run _ p1 p2 _ _ G)as Step;destruct(negb _);[exact(Desc Off _ _ Step ltac:(apply YdLB;intros ? ? H;exact H)K1 I Logic.I _ _ E Cn)|exact(Desc Off _ _ Step ltac:(apply YdLB;intros ? ? H;exact H)K2 I Logic.I _ _ E Cn)].
+destruct o as[[d h]|];try discriminate K.
apply Bool.andb_true_iff in K as(K&Kh);apply Bool.andb_true_iff in K as(K&Which);apply Bool.andb_true_iff in K as(K&Ncm);apply Bool.andb_true_iff in K as(Dl&_);apply Bool.negb_true_iff in Ncm.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st f l b ls rt)by(exists vs;auto).
assert(Wh:Y9Y f=true \/YS5 f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o1 u]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc Cn).
*destruct(negb _)eqn:Sh in E;[injection E as<- _;noc Cn|].
apply Bool.negb_false_iff in Sh;apply bool_decide_spec in Sh.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl Sh))))as Lu.
destruct d as[[[]xx]|];cbn[YdKy]in Dl;try discriminate Dl.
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
pose proof(YdLb _ st f l b ls rt _ u At Aa(conj eq_refl eq_refl)Entry Wh Ncm I Bb(or_intror(ex_intro _ exn eq_refl)))as Iu.
exact(YdLc _ _ _(Desc Off _ _(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Sh T V)ltac:(apply YdLE)Khb ltac:(refine(Y96 base oev ocont u _ _ _ Iu);reflexivity)Logic.I _ _ E Cn)Lu).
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
pose proof(YdLb _ st _[]b ls rt _ u At Aa(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(Yb6n st u _ _ b ls rt val Cs scratch_decl Entry Bb)as(Gu&Sp).
destruct I as(rec&ev&P&O);pose proof P as(_&Cc&_).
destruct O as(fp&sp&Fg&Sg&_&Le);rewrite Sp in Sg;injection Sg as ->.
assert(Ph1:phase_ok P1(set_var cmk(ValWord sp)(set_locals(locals st)u))).
{ exists rec,sp;unfold Ya;cbn[set_var set_locals locals globals];rewrite Gu,upd_eq;auto. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
exact(YdLc _ _ _(Desc P1 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YdLD)Kq ltac:(refine(Y96 base oev ocont u _ _ _ Iu);reflexivity)Ph1 _ _ Tail Cn)Lu).
-- injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->;exact(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_intror(ex_intro _ v eq_refl))).
*apply Bool.andb_true_iff in K as(K&Kq);apply Bool.andb_true_iff in K as(Which&Ncm);apply Bool.negb_true_iff in Ncm.
assert(Wh:Y9Y f=true \/YS5 f l=true)by(apply Bool.orb_true_iff in Which;exact Which).
clear Which.
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc Cn).
-- destruct(_&&_)%bool eqn:Shp;[|injection E as<- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(Callee f l b ls rt _ u(conj eq_refl eq_refl)Entry Wh Ncm Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Lu.
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
pose proof(YdLb _ st f l b ls rt _ u At Aa(conj eq_refl eq_refl)Entry Wh Ncm I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
exact(YdLc _ _ _(Desc Off _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YdLD)Kq ltac:(refine(Y96 base oev ocont u _ _ _ Iu);reflexivity)Logic.I _ _ Tail Cn)Lu).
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
pose proof(YdLb _ st _[]b ls rt _ u At Aa(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct(Yb6n st u _ _ b ls rt val Cs frame_decl Entry Bb)as(Gu&Fp).
destruct Ph as(rec&c&Hc&Cc&Sp&Le).
destruct I as(rec' &ev&P&O);destruct O as(fp&sp&Fg&_);rewrite Fp in Fg;injection Fg as ->.
destruct launch_keys as(K1&_).
assert(Ph2:phase_ok P2(set_var cmmk(ValWord fp)(set_locals(locals st)u))).
{ exists rec,c,fp;unfold Ya in*;cbn[set_var set_locals locals globals];rewrite Gu,upd_eq,(upd_ne _ _ _ _ K1);auto 7. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
exact(YdLc _ _ _(Desc P2 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YdLD)Kq ltac:(refine(Y96 base oev ocont u _ _ _ Iu);reflexivity)Ph2 _ _ Tail Cn)Lu).
+injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->;exact(Callee _[]b ls rt _ u(conj eq_refl eq_refl)Entry(or_intror Nc)ltac:(vm_compute;reflexivity)Bb(or_intror(ex_intro _ v eq_refl))).
- destruct p;cbn[disp_ok]in K;try discriminate K;destruct s;try discriminate K.
apply Bool.andb_true_iff in K as(K&Kq);apply Bool.andb_true_iff in K as(K&Nc);apply Bool.andb_true_iff in K as(Km&Fs);apply bool_decide_spec in Km,Fs;subst m m0.
dcall_pre E Cn A L Ck Entry0.
assert(Entry:entry_call st(strlit "child_message")l b ls rt)by(exists vs;auto).
pose proof(YdL0 st l b ls rt Cs Entry)as Hb.
assert(RCM:Y8Q b(set_locals ls(dec_clock st)) /\YdAP low b(set_locals ls(dec_clock st))).
{ destruct Ph as(rec&c&fv&Hc&Hv&Cc&Sp&Fp&Le).
pose proof I as(rec'' &ev'' &P'' &fp'' &sp'' &Fg&Sg&Ord&_);rewrite Fp in Fg;injection Fg as<-;rewrite Sp in Sg;injection Sg as<-.
destruct(ArenaCM _ st l Aa(conj eq_refl eq_refl))as(hp&fp&sp& (_&Fa&_) &Oa).
rewrite Fp in Fa;injection Fa as<-;unfold YbA in Oa.
split;[exact(YdL7 st l b ls rt c fv rec Cs Entry Sp Fp Ord Cc Le)|exact(YdLa st l b ls rt c fv Cs Entry Sp Fp Ord ltac:(lia))]. }
destruct(evaluate(b,_))as[o u]eqn:Bb.
destruct o as[[| | | |val|tag exn|event]|];try(injection E as<- _;noc Cn).
+destruct(_&&_)%bool eqn:Shp;[|injection E as<- _;noc Cn];apply Bool.andb_true_iff in Shp as[S T];apply bool_decide_spec in S,T.
pose proof(YdLV _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I(proj2 RCM)Bb)as Lu.
pose proof(YdL5 root start base oev ocont C0 Dr Gs Es _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I(proj1 RCM)Bb(or_introl(ex_intro _ val(conj eq_refl T))))as Iu.
destruct Ph as(rec&c&fv&Hc&Hv&Cc&Sp&Fp&Le).
destruct I as(rec' &ev&P&O);destruct O as(fp&sp&Fg&Sg&Ord&_);rewrite Fp in Fg;injection Fg as<-;rewrite Sp in Sg;injection Sg as<-.
subst b.
destruct(YSt(set_locals ls(dec_clock st))u fv c val Cs Sp Fp Ord Bb)as(m& -> &Lv&Lm&Gu).
destruct launch_keys as(K1&K2&K3).
assert(Ph3:phase_ok P3(set_var cmv(ValWord m)(set_locals(locals st)u))).
{ assert(N1:strlit "scratch_ptr"<>strlit "cur_cont")by(intro H;inversion H).
assert(N2:strlit "scratch_ptr"<>strlit "frame_mem_ptr")by(intro H;inversion H).
exists rec,c,fv,m;unfold YdL3,Ya in*;cbn[set_var set_locals locals globals];rewrite Gu;cbn[set_locals dec_clock set_clock globals].
split;[rewrite(upd_ne _ _ _ _ K2);exact Hc|split;[rewrite(upd_ne _ _ _ _ K3);exact Hv|split;[apply upd_eq|split;[rewrite(upd_ne _ _ _ _ N1);exact Cc|split;[apply upd_eq|split;[rewrite(upd_ne _ _ _ _ N2);exact Fp|split;[exact Lv|split;[exact Lm|exact Le]]]]]]]]. }
destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
exact(YdLc _ _ _(Desc P3 _ _(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)ltac:(apply YdLD)Kq ltac:(refine(Y96 base oev ocont u _ _ _ Iu);reflexivity)Ph3 _ _ Tail Cn)Lu).
+injection E as<- <-;destruct Cn as[D|[(v&D)|(v&D)]];try discriminate D.
injection D as -> ->;exact(YdLV _ st _ l b ls rt _ u At(conj eq_refl eq_refl)Nc Entry I(proj2 RCM)Bb).
- destruct p;cbn[disp_ok]in K;try discriminate K.
destruct p1;try discriminate K;destruct o as[[d h]|];try discriminate K;destruct d;try discriminate K;destruct h;try discriminate K;destruct p2;try discriminate K.
apply Bool.andb_true_iff in K as(Fs&La);apply bool_decide_spec in Fs;subst m.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
pose proof(reached_child _ _ _ _ _ _ At(seq_left_run _ _ st))as Ac.
pose proof(av_child _ _ _ _ _ _ _ Aa(seq_left_run _ _ st)ltac:(apply YdLB;intros ? ? H;exact H))as Aac.
destruct(evaluate(panLang.Call _ _ l,st))as[o1 u1]eqn:Lc;destruct o1 as[res|].
+injection E as<- <-;exact(YdLd st l _ u1 Ac Aac La I Ph Lc(or_intror Cn)).
+pose proof(YdLd st l _ u1 Ac Aac La I Ph Lc(or_introl eq_refl))as Lu.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u1 e);[|injection E as<- _;noc Cn];destruct(_<=?_);injection E as<- <-;[exact Lu|noc Cn].
Qed.
End DispLow.
End QJK.
Module QJQ.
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
Import QT QN Qj4 QbL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qhh QQ QJ Qaf Qcs QDT.
Import QbA Qao Qd2 Qr0 QrI Qus QCr QGW Qav QDy QHX QHa ProtectedGlobal QD8 QCC QfO QHY Qj0 Qaq Ql7 QmR Qo6 QcQ Qow Qw4 Qac QKa LowCells QKl QKm QJK Qar.
Import Parameters.
Import alignment.
Import Quw QLv Qv0 Qm4 QiP QKl QKm Qav.
Section LoopLow.
Context {F:Type}(root:prog 64)(start:state 64 F)(base oev ocont:word 64)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=Yi.
Hypothesis Ms:mapped start.
Hypothesis Qr:Yqn root=true.
Hypothesis Dr:decls_good Ypa root=true.
Hypothesis Gs:Ys9 Ypa start.
Hypothesis Es:YMx start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y9Y g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaF(w_call W)YmW)(functions guestAst)=true.
Hypothesis ResA:YdAd W root start.
Hypothesis MSum:YdIU W root start.
Hypothesis ResLA:YdAb W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->YN p g args ->entry_call s g args q ls rt ->forall a,low a ->Yft q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->YN p(strlit "child_message")args ->exists hp fp sp,YaI s hp fp sp/\YbA hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q Ynz)u ->exists hp fp sp,YaI u hp fp sp/\YbA hp fp sp.
Hypothesis Sites:forall p s args pc ls sh rec ev,reached root start p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc ls sh ->Yxb s base oev ocont rec ev ->Yeq(w2n rec)(globals s) ->forall c v m,YdL3 s rec c v m ->YdL4(set_locals ls(dec_clock s))m v.
Local Opaque YdLG YdLI rf_fin.
Lemma YdLf(y u:state 64 F)rec ev:reached root start rf_pop y ->reached_av W root start rf_pop y ->Yxb y base oev ocont rec ev ->Yeq(w2n rec)(globals y) ->rec<>base ->evaluate(rf_pop,y)=(None,u) ->low_kept low u y.
Proof.
intros R Ra P O NotBase E;destruct rf_checks as(_&_&_&_&Fh&Dh&Xh&_&_&_&_&_&Sh0&Lh).
unfold rf_pop in E,R,Ra.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(_,set_locals _ y))as[o z]eqn:B;injection E as -> <-.
set(y0:=set_locals(locals y|+ (strlit "err2",ValWord(n2w 0)))y)in B.
assert(R0:reached root start(panLang.Call(Some(None,Some(evm_tag,(strlit "err2",YdLL "err2"))))(strlit "finish_child")[])y0)by(eapply reached_child;[exact R|exact(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S)]).
pose proof(YJ _ _ C0 _ _ R0)as Cy0.
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "err2")One(panLang.Const(n2w 0))_ y(ValWord(n2w 0))eq_refl S))as R0a;specialize(R0a ltac:(wstep Wl)).
rewrite evaluate_eqn in B;cbn[evaluate_body extra.OPT_MMAP]in B.
destruct(lookup_code(code y0)(strlit "finish_child")[])as[[b[ls rt]]|]eqn:L;[|discriminate B].
destruct(clock y0=?0)eqn:Ck;[discriminate B|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in B.
assert(Entry:entry_call y0(strlit "finish_child")[]b ls rt)by(exists[];auto).
assert(Eb:b=Yh guestFn_finish_child).
{ unfold lookup_code in L;rewrite Cy0,YdLS in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
subst b.
pose proof(YTP root start y0 _ _[]_ ls rt R0(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
pose proof(path_mapped _ _ _ _ Ms Rb)as Me.
destruct(YcMT Ypa guest_sizes_good y0 _[]_ ls rt Cy0 L)as(Gf&Df).
pose proof(checked_callee _ _ _ _ _ _ Cy0 Entry)as Qf.
pose proof(EsR root start Es _ _ Rb)as Ef.
assert(Wfc:W(strlit "finish_child")=false)by(destruct(W(strlit "finish_child"))eqn:Wf;[pose proof(Wl _ Wf)as Hl;vm_compute in Hl;discriminate Hl|reflexivity]).
pose(RrF:=fun q w=>reached(Yh guestFn_finish_child)(set_locals ls(dec_clock y0))q w/\reached_av W root start q w).
assert(ClF:YdA7 RrF fs_ok)by(apply YdKu;intros zg ZG;unfold fs_ok in ZG;apply bool_decide_spec in ZG;subst zg;exact Wfs).
assert(R0F:RrF(Yh guestFn_finish_child)(set_locals ls(dec_clock y0))).
{ split;[apply reached_root|eapply(YdAY W);[exact R0a|exact(called_run _ _ _ _ _ _ _ Entry)|split;reflexivity|exact Wfc]]. }
assert(SubF:forall q w,RrF q w ->reached(Yh guestFn_finish_child)(set_locals ls(dec_clock y0))q w)by(intros zq zw ZH;exact(proj1 ZH)).
assert(ResFF:forall q w rc,RrF q w ->YZJ q=true ->excludes_site YEi neutral q=true ->check_live false q=true ->Yq8 q ->FLOOKUP(globals w)(strlit "cur_cont")=Some(ValWord rc) ->Yeq(w2n rc)(globals w) ->Y8Q q w)by(intros zq zw zr ZH;exact(YdIV W root start C0 Wn Tab ResA MSum zq zw zr(proj2 ZH))).
pose proof(YdLX root start low W ResLA LSum _ y0 _[]_ ls rt R0a Cy0(conj eq_refl eq_refl)Entry ltac:(vm_compute;reflexivity)Wfc)as ResLF.
assert(Pe:Yxb(set_locals ls(dec_clock y0))base oev ocont rec ev)by(refine(YK8 y _ _ _ _ _ _ _ _ P);reflexivity).
assert(Oe:Yeq(w2n rec)(globals(set_locals ls(dec_clock y0))))by exact O.
destruct(evaluate(Yh guestFn_finish_child,_))as[o1 z1]eqn:Bb.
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
assert(Rh:reached root start(YdLL "err2")(set_var(strlit "err2")exn(set_locals(locals y0)z1)))by(eapply reached_child;[exact R0|exact(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V)]).
pose proof(av_child W _ _ _ _ _ _ R0a(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Shp T V))as Rha;specialize(Rha ltac:(wstep Wl)).
pose proof(YJ _ _ C0 _ _ Rh)as Ch.
assert(Xch:excludes_site(w_call cm_w)YdKT(YdLL "err2")=true)by(vm_compute;reflexivity).
pose proof(YdLW root start low W ResLA LSum _ _ Rha Ch Xch)as ResLH.
assert(Ih:YIx base oev ocont(set_var(strlit "err2")exn(set_locals(locals y0)z1))).
{ exists rec',ev';split;[refine(YK8 z1 _ _ _ _ _ _ _ _ Pz);reflexivity|exact Oz]. }
pose proof(YdAQ low LowH(YdLL "err2")_ _ z(YdLL "err2")None base oev ocont rec' ev' Ch(Y4r root start _ _ C0 Qr Rh)(reached_root _ _)Fh Dh Xh(GlR root start C0 Dr Gs _ _ Rh)(EsR root start Es _ _ Rh)(YK8 z1(set_var(strlit "err2")exn(set_locals(locals y0)z1))_ _ _ _ _ eq_refl eq_refl Pz)ResLH B)as Lh2.
intros a La;exact(eq_trans(Lh2 a La)(Lz a La)).
Qed.
Lemma YdLg(s u:state 64 F):reached root start YdLG s ->reached_av W root start YdLG s ->YIx base oev ocont s ->evaluate(YdLG,s)=(None,u) ->low_kept low u s.
Proof.
intros R Ra I E;destruct run_frames_shape as(_&Hl&Hf).
destruct rf_checks as(Kd&Ne&Nh&Kgo&Fh&Dh&Xh&Fe&De&Xe&Se&Le&Sh0&Lh).
rewrite Hl in E,R,Ra.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|discriminate E].
destruct(evaluate(Seq YdLI rf_fin,_))as[o u1]eqn:B;injection E as -> <-.
set(s1:=set_locals(locals s|+ (strlit "done",ValWord(n2w 0)))s)in B.
assert(R1:reached root start(Seq YdLI rf_fin)s1)by(eapply reached_child;[exact R|exact(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S)]).
pose proof(av_child W _ _ _ _ _ _ Ra(dec_run(strlit "done")One(panLang.Const(n2w 0))_ s(ValWord(n2w 0))eq_refl S))as R1a;specialize(R1a ltac:(wstep Wl)).
assert(I1:YIx base oev ocont s1)by(refine(Y96 base oev ocont s _ _ _ I);reflexivity).
pose proof(YLj _ _ _ _ _ B)as H;destruct H as[(r' &Er&_)|(y1&A1&B2)];[discriminate Er|].
assert(Rd:reached root start YdLI s1)by(eapply reached_child;[exact R1|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ R1a(seq_left_run _ _ _))as Rda;specialize(Rda ltac:(wstep Wl)).
pose proof(YdLF root start base oev ocont C0 Dr Gs Es W Wn Wd Wfs Wsc Tab ResA MSum Sites(YdLI,s1)Off Rd Rda Kd I1 Logic.I None y1 A1(or_introl eq_refl))as Iy1.
pose proof(YdLe root start base oev ocont low LowH C0 Dr Gs Es LowH8 W Wn Wd Wfs Wsc Tab ResA MSum ResLA LSum ArenaCM Arena Sites(YdLI,s1)Off Rd Rda Kd I1 Logic.I None y1 A1(or_introl eq_refl))as Ly1.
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
pose proof(YLj _ _ _ _ _ B2)as H;destruct H as[(r' &Er&Sk)|(y1' &Sk&B3)].
{ rewrite evaluate_eqn in Sk;discriminate Sk. }
rewrite evaluate_eqn in Sk;cbn[evaluate_body]in Sk;injection Sk as<-.
assert(Rb2:reached root start(Seq YdLK(If YdLJ YdLM rf_pop))y1)by(eapply reached_child;[exact Rb|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity]).
assert(Rb2a:reached_av W root start(Seq YdLK(If YdLJ YdLM rf_pop))y1)by(apply(av_child W _ _ _ _ _ _ Rba);[apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
pose proof(YLj _ _ _ _ _ B3)as H;destruct H as[(r' &Er&_)|(y2&A2&B4)];[discriminate Er|].
assert(Re:reached root start YdLK y1)by(eapply reached_child;[exact Rb2|apply seq_left_run]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_left_run _ _ _))as Rea;specialize(Rea ltac:(wstep Wl)).
pose proof(YJ _ _ C0 _ _ Re)as Ce.
assert(Xce:excludes_site(w_call cm_w)YdKT YdLK=true)by(vm_compute;reflexivity).
pose proof(YdLW root start low W ResLA LSum _ _ Rea Ce Xce)as ResLE.
destruct Iy1 as(rec1&ev1&P1&O1).
pose proof(YdAQ low LowH YdLK y1 y1 y2 YdLK None base oev ocont rec1 ev1 Ce(Y4r root start _ _ C0 Qr Re)(reached_root _ _)Fe De Xe(GlR root start C0 Dr Gs _ _ Re)(EsR root start Es _ _ Re)P1 ResLE A2)as Ly2.
pose proof(YdLP root start base oev ocont C0 Qr Dr Gs Es W Wn Tab ResA MSum _ _ _ None Re Rea Xce Fe De Xe Se Le(YdLQ _ _ None None eq_refl(fun _ _=>eq_refl))(ex_intro _ rec1(ex_intro _ ev1(conj P1 O1)))A2 Logic.I)as Iy2.
assert(Rx:reached root start(If YdLJ YdLM rf_pop)y2)by(eapply reached_child;[exact Rb2|exact(seq_right_run _ _ _ _ A2)]).
pose proof(av_child W _ _ _ _ _ _ Rb2a(seq_right_run _ _ _ _ A2))as Rxa;specialize(Rxa ltac:(wstep Wl)).
destruct Iy2 as(rec&ev&P2&O2).
pose proof P2 as(Ev2&Cc2&Ch2&B0&_).
rewrite evaluate_eqn in B4;cbn[evaluate_body]in B4.
destruct(eval y2 YdLJ)as[[[w2]| | ]|]eqn:G2;try discriminate B4.
pose proof(branch_run _ YdLM rf_pop _ _ G2)as Step2.
unfold YdLJ in G2;destruct(cmp_eval _ _ _ _ _ G2)as(k&z0&Lk&Z0&Wv).
cbn[eval]in Z0;injection Z0 as<-.
destruct(YZ0 _ _ _ _(YcME y2 _ _(n2w 16)Cc2)Lk)as(k' &Ek&Kc);injection Ek as<-.
injection Wv as Wv.
destruct(negb(bool_decide(w2=n2w 0)))eqn:Z2.
+unfold YdLM in B4.
pose proof(YLj _ _ _ _ _ B4)as H;destruct H as[(r' &Er&_)|(z1&X1&B5)];[discriminate Er|].
pose proof(YLj _ _ _ _ _ B5)as H;destruct H as[(r' &Er&_)|(z2&X2&X3)];[discriminate Er|].
destruct(YcM1 _ _ _ _ X1)as(v1&_& ->);destruct(YcM1 _ _ _ _ X2)as(v2&_& ->).
rewrite evaluate_eqn in X3;cbn[evaluate_body eval]in X3;destruct(is_valid_value _ _ _ _);[injection X3 as<-|discriminate X3].
intros a La;exact(Ly2 a La).
+pose proof(reached_child _ _ _ _ _ _ Rx Step2)as Rp.
pose proof(av_child W _ _ _ _ _ _ Rxa Step2)as Rpa;specialize(Rpa ltac:(wstep Wl)).
assert(NB:rec<>base).
{ intros ->;pose proof(YdLO y2 base base ev(Yd9y y2 base base ev Ch2))as K16.
unfold Yl in K16;rewrite Kc in K16;injection K16 as ->.
cbn[word_cmp]in Wv.
assert(Bt:bool_decide(@eq(word 64)(n2w 0)(n2w 0))=true)by(apply bool_decide_spec;reflexivity).
rewrite Bt in Wv;subst w2.
assert(Bt1:bool_decide(@eq(word 64)(n2w 1)(n2w 0))=false)by(apply Bool.not_true_iff_false;intro H;apply bool_decide_spec in H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H).
rewrite Bt1 in Z2;discriminate Z2. }
intros a La;rewrite(YdLf y2 u1 rec ev Rp Rpa P2 O2 NB B4 a La);exact(Ly2 a La).
- rewrite evaluate_eqn in B2;cbn[evaluate_body]in B2;injection B2 as<-;intros a La;reflexivity. }
intros a La;change(memory u1 a=memory s a);rewrite(Fin a La);exact(Ly1 a La).
Qed.
Theorem YdLh(x:prog 64*state 64 F):fst x=While YdLH YdLG ->reached root start(fst x)(snd x) ->reached_av W root start(fst x)(snd x) ->YIx base oev ocont(snd x) ->(exists w,FLOOKUP(locals(snd x))go_key=Some(ValWord w) /\ w<>n2w 0) ->forall t,evaluate x=(None,t) ->low_kept low t(snd x).
Proof.
induction x as[[p st]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros ->R Ra I(w&Gw&Nz)t E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
unfold YdLH at 1 in E;cbn[eval]in E;unfold go_key in Gw;rewrite Gw in E;cbn in E.
assert(Bw:bool_decide(w=n2w 0)=false)by(apply Bool.not_true_iff_false;intro H;apply bool_decide_spec in H;contradiction).
rewrite Bw in E;cbn[negb]in E.
assert(G:eval st YdLH=Some(ValWord(n2w 1))).
{ unfold YdLH;cbn[eval];rewrite Gw;cbn;rewrite Bw;reflexivity. }
destruct(clock st=?0)eqn:C;[discriminate E|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E.
destruct(evaluate(YdLG,dec_clock st))as[o u]eqn:B.
assert(N1:n2w 1<>(n2w 0:word 64))by(intro H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H).
assert(Rb:reached root start YdLG(dec_clock st))by(eapply reached_child;[exact R|exact(while_body_run _ _ _ _ G N1 C)]).
pose proof(av_child W _ _ _ _ _ _ Ra(while_body_run _ _ _ _ G N1 C))as Rba;specialize(Rba ltac:(wstep Wl)).
pose proof(YdLN(YdLG,dec_clock st)rf_loop_no_bc o u B)as(NB&NC).
destruct o as[res|].
- destruct res;try contradiction;discriminate E.
- assert(Iu0:YIx base oev ocont(dec_clock st))by(refine(Y96 base oev ocont st _ _ _ I);reflexivity).
pose proof(YdLg _ u Rb Rba Iu0 B)as Lu.
destruct(YdLU root start base oev ocont C0 Ms Qr Dr Gs Es W Wn Wd Wfs Wsc Wl Tab ResA MSum Sites _ u Rb Rba Iu0 B)as[(Iu&Gu)|(Ev&Cc&Gu)].
+assert(Gu':FLOOKUP(locals u)go_key=Some(ValWord w))by(rewrite Gu;exact Gw).
pose proof(av_child W _ _ _ _ _ _ Ra(while_next_run _ _ _ _ _ _ G N1 C B(or_introl eq_refl)))as Rna;specialize(Rna ltac:(wstep Wl)).
pose proof(IH(While YdLH YdLG,u)(YOf _ _ _ _(while_next_run _ _ _ _ _ _ G N1 C B(or_introl eq_refl)))eq_refl(reached_child _ _ _ _ _ _ R(while_next_run _ _ _ _ _ _ G N1 C B(or_introl eq_refl)))Rna Iu(ex_intro _ w(conj Gu' Nz))t E)as Lt.
intros a La;rewrite(Lt a La);exact(Lu a La).
+rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
unfold YdLH at 1 in E;cbn[eval]in E;unfold go_key in Gu;rewrite Gu in E;cbn in E.
injection E as<-;exact Lu.
Qed.
End LoopLow.
End QJQ.
Module QJe.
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
Import QT QN QU Qj4 QbL QdF QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qhh QQ QJ Qaf Qcs QDT.
Import QbA Qao Qd2 Qr0 QrI Qus QCr QbK Qav QDy QHX QHa QdF QcV ProtectedGlobal QCC QfO QHY Qj0 Qaq QcQ Qow Qw4 Qac QKa LowCells QJK Qar QJQ QCl Qjv Qbu Qp4 QlV.
Import Parameters.
  Definition YdLi:=match Yh guestFn_process_message with Seq _(Seq _(Dec _ _ _(Dec _ _ _(DecCall _ _ _ _ c))))=>c|_=>panLang.Skip end.
Definition YdLj:=match Yh guestFn_process_message with Seq g _=>g|_=>panLang.Skip end.
Definition YdLk:=match YdLi with Seq _(Seq d _)=>d|_=>panLang.Skip end.
Definition YdLl:=match YdLi with Seq _(Seq _(Seq _ r))=>r|_=>panLang.Skip end.
Definition pm_try:=match YdLk with If _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _ t)))_=>t|_=>panLang.Skip end.
Definition YdLm:=match pm_try with panLang.Call(Some(_,Some(_,(_,h))))_ _=>h|_=>panLang.Skip end.
Definition YdLn:=match YdLm with Seq(If _ a _)_=>a|_=>panLang.Skip end.
Definition YdLo:=match YdLm with Seq _ b=>b|_=>panLang.Skip end.
Definition ldl(k:string)(o:N):exp 64:=panLang.Load One(increment(strlit k)(n2w o)).
Definition pcall(f:string)(args:list(exp 64)):prog 64:=panLang.Call(Some(None,None))(strlit f)args.
Example pm_shape:Yh guestFn_process_message=Seq YdLj(Seq panLang.Skip(Dec(strlit "parent")One(Var Global(strlit "ev")) (Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YdLi)))) /\ YdLi=Seq panLang.Skip(Seq YdLk(Seq panLang.Skip YdLl)) /\ YdLk=If(panLang.Cmp Equal(ldl "msg" 128)(panLang.Const(n2w 0)))(DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[] (Dec(strlit "prep_reservoir")One(ldl "msg" 48)(Dec(strlit "perr")One(panLang.Const(n2w 0))pm_try)))panLang.Skip/\ pm_try=panLang.Call(Some(None,Some(evm_tag,(strlit "perr",YdLm))))(strlit "depth0_prepare")[] /\ YdLm=Seq(If(panLang.Cmp Equal(Var Local(strlit "perr"))(panLang.Const(n2w 1)))YdLn panLang.Skip)YdLo/\ YdLo=Seq(pcall "state_restore"[Var Local(strlit "prep_snapshot")])(Seq(panLang.Store(increment(strlit "msg")(n2w 48))(Var Local(strlit "prep_reservoir"))) (Seq(panLang.Store(Op asm.Add[Var Global(strlit "ev");panLang.Const(n2w 200)])(panLang.Const(n2w 0)))(Seq(pcall "refill_frame_state_gas" []) (Seq(pcall "frame_halt"[Var Local(strlit "perr")])(Seq(Assign Global(strlit "ev")(Var Local(strlit "parent"))) (Seq(Assign Global(strlit "cur_cont")(Var Local(strlit "parent_cont")))(panLang.Return(Var Local(strlit "child"))))))))) /\ YdLl=DecCall(strlit "snapshot")One(strlit "state_snapshot")[](Seq(panLang.Store(Op asm.Add[Var Global(strlit "cur_cont");panLang.Const(n2w 24)])(Var Local(strlit "snapshot"))) (Seq(pcall "frame_start" [])(Seq(pcall "run_frames" [])(panLang.Return(Var Local(strlit "child")))))).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example pm_checks:YS5(strlit "state_snapshot")[]=true/\YS5(strlit "depth0_prepare")[]=true/\ YS5(strlit "state_restore")[Var Local(strlit "prep_snapshot")]=true/\YS5(strlit "refill_frame_state_gas")[]=true/\ YS5(strlit "frame_halt")[Var Local(strlit "perr")]=true/\YS5(strlit "frame_start")[]=true/\ no_return YdLj=true/\no_return YdLn=true/\no_return(While YdLH YdLG)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example pm_guard_shape:YdLj=If(panLang.Cmp Lower(panLang.Const(n2w 1024))(ldl "msg" 128))(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip.
Proof. vm_compute;reflexivity. Qed.
Lemma YdLp {F}(s:state 64 F)b r ev:framed_chain s b r ev ->r=b ->marked_chain s b r ev.
Proof.
intros Ch;pose proof(YdLO s b r ev Ch)as K0.
destruct Ch as[ev' B R K|r e pa pr kd B R P V K Nz Gap Tl];intros Eq;[exact(marked_base s b ev' B R K)|].
exfalso;subst r;rewrite K0 in K;injection K as<-;apply Nz;reflexivity.
Qed.
Lemma YdLq {F}(s:state 64 F)b ev:framed_chain s b b ev ->marked_chain s b b ev.
Proof. intros Ch;exact(YdLp s b b ev Ch eq_refl). Qed.
Fixpoint ends_out(p:prog 64):bool:=match p with Seq _ b=>ends_out b|panLang.Return _|Raise _ _=>true|_=>false end.
Lemma YdLr {F} p(s t:state 64 F):ends_out p=true ->evaluate(p,s)<>(None,t).
Proof.
revert s t;induction p;intros s0 t0 K E;cbn[ends_out]in K;try discriminate K.
- destruct(YLj _ _ _ _ _ E)as[(r' &D&_)|(u&_&E2)];[discriminate D|exact(IHp2 _ _ K E2)].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x in E end;discriminate E.
Qed.
Example pm_ends:ends_out YdLn=true/\ends_out YdLo=true.
Proof. vm_compute;split;reflexivity. Qed.
Import Quw QLv Qv0 QiP QJK QJQ Qav.
Section PM.
Context {F:Type}(root:prog 64)(start:state 64 F)(low:word 64->Prop).
Hypothesis LowH:forall a,low a ->w2n a<scratchStart.
Hypothesis C0:code start=Yi.
Hypothesis Ms:mapped start.
Hypothesis Qr:Yqn root=true.
Hypothesis Dr:decls_good Ypa root=true.
Hypothesis Gs:Ys9 Ypa start.
Hypothesis Es:YMx start.
Hypothesis LowH8:forall a,low a ->w2n a+8<=scratchStart.
Variable W:funname->bool.
Hypothesis Wn:forall g,W g=true ->neutral g=true.
Hypothesis Wd:forall g,Y9Y g=true ->W g=false.
Hypothesis Wfs:W(strlit "frame_start")=false.
Hypothesis Wsc:W(strlit "start_child")=false.
Hypothesis Wl:forall g,W g=true ->in_wn g=true.
Hypothesis Tab:forallb(YaF(w_call W)YmW)(functions guestAst)=true.
Hypothesis ResA:YdAd W root start.
Hypothesis MSum:YdIU W root start.
Hypothesis ResLA:YdAb W low root start.
Hypothesis LSum:forall p s g args q ls rt,reached_av W root start p s ->W g=true ->cm_w g=false ->YN p g args ->entry_call s g args q ls rt ->forall a,low a ->Yft q(set_locals ls(dec_clock s))a.
Hypothesis ArenaCM:forall p s args,reached_av W root start p s ->YN p(strlit "child_message")args ->exists hp fp sp,YaI s hp fp sp/\YbA hp fp sp.
Hypothesis Arena:forall q u,reached root start(Seq q Ynz)u ->exists hp fp sp,YaI u hp fp sp/\YbA hp fp sp.
Hypothesis SitesAll:forall base oev ocont p s args pc ls sh rec ev,reached root start p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc ls sh ->Yxb s base oev ocont rec ev ->Yeq(w2n rec)(globals s) ->forall c v m,YdL3 s rec c v m ->YdL4(set_locals ls(dec_clock s))m v.
Lemma YdLs base oev ocont p(y:state 64 F)f args pc ls rt o u:reached_av W root start p y ->YN p f args ->YS5 f args=true ->cm_w f=false ->entry_call y f args pc ls rt ->YIx base oev ocont y ->evaluate(pc,set_locals ls(dec_clock y))=(o,u) -> (exists v,o=Some(panSem.Return v) /\shape_of v=rt) \/(exists v,o=Some(Exception evm_tag v)) ->YIx base oev ocont u/\low_kept low u y.
Proof.
intros Ra Here Ok Ncm Entry I Run Out.
pose proof(Y7f _ _ _ _ _ Ra)as R;pose proof(YJ _ _ C0 _ _ R)as C.
assert(N:neutral f=true)by(unfold YS5 in Ok;apply Bool.andb_true_iff in Ok as(Xc&_);cbn[excludes_site plain_call]in Xc;apply Bool.andb_true_iff in Xc as(_&Xc);exact Xc).
assert(ResC:Y8Q pc(set_locals ls(dec_clock y))).
{ pose proof I as(rec&ev&P&O);pose proof P as(_&Cc&_).
destruct(W f)eqn:Wf.
- exact(YdIW W root start C0 Wn MSum p y f args pc ls rt rec Ra Wf Here Entry Cc O).
- pose proof Ok as Ok';unfold YS5 in Ok';apply Bool.andb_true_iff in Ok' as(Xc&Lc).
exact(YdKv W root start p(plain_call f args)y f args pc ls rt rec C0 Wn Tab ResA MSum Ra Wf N Here(conj eq_refl eq_refl)Entry Xc Lc(YdL2 f args)Cc O). }
split.
- exact(YdL5 root start base oev ocont C0 Dr Gs Es p y f args pc ls rt o u R Here Ok Entry I ResC Run Out).
- exact(YdLV root start base oev ocont low LowH C0 Dr Gs Es p y f args pc ls rt o u R Here Ok Entry I(YdLZ root start low W ResLA LSum p y f args pc ls rt Ra C Here Entry N Ncm)Run).
Qed.
Lemma YdLt(y z:state 64 F)f args vs pc ls sh v:extra.OPT_MMAP(eval y)args=Some vs ->lookup_code(code y)f vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock y))=(Some(panSem.Return v),z) ->evaluate(panLang.Call(Some(None,None))f args,y)=(None,set_locals(locals y)z) ->clock y<>0/\shape_of v=sh.
Proof.
intros A L B N;rewrite evaluate_eqn in N;cbn[evaluate_body]in N;rewrite A,L in N.
destruct(clock y=?0)eqn:Ck;[discriminate N|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate,B in N.
destruct(negb _)eqn:Sh in N;[discriminate N|];apply Bool.negb_false_iff,bool_decide_spec in Sh;exact(conj Ck Sh).
Qed.
Lemma step_call base oev ocont(y t:state 64 F)f args rest v:reached_av W root start(Seq(panLang.Call(Some(None,None))f args)rest)y ->YS5 f args=true ->cm_w f=false ->YIx base oev ocont y ->evaluate(Seq(panLang.Call(Some(None,None))f args)rest,y)=(Some(panSem.Return v),t) ->exists y',YIx base oev ocont y' /\low_kept low y' y/\reached_av W root start rest y' /\evaluate(rest,y')=(Some(panSem.Return v),t).
Proof.
intros R Ok Ncm I E.
pose proof E as E'.
destruct(Yrk _ _ _ _ _ _ E)as(vs&pc&ls&sh&value&u&A&L&Cb&Rest).
pose proof(Yd9E _ _ _ _ _ _ _ _ _ _ _ _ E' A L Cb)as N.
destruct(YdLt y u f args vs pc ls sh value A L Cb N)as(Ck&Sh).
assert(Entry:entry_call y f args pc ls sh)by(exists vs;repeat split;assumption).
assert(Rc:reached_av W root start(panLang.Call(Some(None,None))f args)y)by(eapply(av_child W);[exact R|apply seq_left_run|wstep Wl]).
destruct(YdLs base oev ocont _ y f args pc ls sh _ u Rc(conj eq_refl eq_refl)Ok Ncm Entry I Cb(or_introl(ex_intro _ value(conj eq_refl Sh))))as(Iu&Lu).
exists(set_locals(locals y)u);split;[refine(Y96 base oev ocont u _ _ _ Iu);reflexivity|].
split;[intros a La;exact(Lu a La)|split;[eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ N)|wstep Wl]|exact Rest]].
Qed.
Lemma YdLu base oev ocont(y t:state 64 F)e val rest v:reached_av W root start(Seq(panLang.Store e val)rest)y ->mark_store(panLang.Store e val)=false ->YIx base oev ocont y ->evaluate(Seq(panLang.Store e val)rest,y)=(Some(panSem.Return v),t) ->exists y',YIx base oev ocont y' /\low_kept low y' y/\reached_av W root start rest y' /\evaluate(rest,y')=(Some(panSem.Return v),t).
Proof.
intros R K I E.
destruct(YLj _ _ _ _ _ E)as[(r' &Er&S)|(y' &S&Rest)].
{ exfalso;injection Er as<-;rewrite evaluate_eqn in S;cbn[evaluate_body]in S.
repeat match type of S with context[match ?x with _=>_ end]=>destruct x in S end;discriminate S. }
assert(Rs:reached_av W root start(panLang.Store e val)y)by(eapply(av_child W);[exact R|apply seq_left_run|wstep Wl]).
destruct(YcMG _ _ _ _ S)as(dst&w&m&D&Vv&Sm& ->).
destruct I as(rec&ev&P&O);pose proof P as(Ev&Cc&Chain&_).
destruct(YcM7 y _ rec ev(Yd9y y _ rec ev Chain))as(B&Rr).
destruct(YtQ ev Rr)as(_&Lo).
assert(Miss:forall a,(YLT rec ev a \/low a) ->misses_words a dst(flatten w)).
{ intros a Where;destruct(Yd9i e val)eqn:G.
- destruct Where as[Cell|La].
+exact(YdA3 y e val rec ev dst w a(GlR root start C0 Dr Gs _ _(Y7f _ _ _ _ _ Rs))(EsR root start Es _ _(Y7f _ _ _ _ _ Rs))G Ev Rr B D Vv(YdA2 rec ev a B Cell)).
+assert(Bl:w2n a<w2n ev)by(pose proof(LowH a La);unfold scratchStart in*;lia).
exact(YdA3 y e val rec ev dst w a(GlR root start C0 Dr Gs _ _(Y7f _ _ _ _ _ Rs))(EsR root start Es _ _(Y7f _ _ _ _ _ Rs))G Ev Rr B D Vv(or_introl Bl)).
- destruct Where as[Cell|La].
+exact(proj1 ResA e val y dst w rec ev Rs G K Ev Cc Rr B D Vv a Cell).
+exact(proj1 ResLA e val y dst w Rs G K D Vv a La). }
exists(set_memory m y);split;[exists rec,ev;split;[|exact O]|split;[|split;[eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ S)|wstep Wl]|exact Rest]]].
- apply(YdA1 y _ _ oev ocont rec ev P);[|reflexivity|reflexivity].
intros a Cell;cbn[memory set_memory];exact(YDz a _ _ _ _ _(Miss a(or_introl Cell))Sm).
- intros a La;cbn[memory set_memory];exact(YDz a _ _ _ _ _(Miss a(or_intror La))Sm).
Qed.
Lemma YdLv(y t:state 64 F)k1 e1 k2 e2 e3 r:evaluate(Seq(Assign Global k1 e1)(Seq(Assign Global k2 e2)(panLang.Return e3)),y)=(r,t) ->memory t=memory y.
Proof.
intros E;destruct(YLj _ _ _ _ _ E)as[(r' & -> &A)|(y1&A&E2)].
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;repeat match type of A with context[match ?x with _=>_ end]=>destruct x in A end;injection A as _<-;reflexivity.
- destruct(YcM1 _ _ _ _ A)as(v1&_& ->).
destruct(YLj _ _ _ _ _ E2)as[(r' & -> &A2)|(y2&A2&E3)].
+rewrite evaluate_eqn in A2;cbn[evaluate_body]in A2;repeat match type of A2 with context[match ?x with _=>_ end]=>destruct x in A2 end;injection A2 as _<-;reflexivity.
+destruct(YcM1 _ _ _ _ A2)as(v2&_& ->).
rewrite evaluate_eqn in E3;cbn[evaluate_body]in E3;repeat match type of E3 with context[match ?x with _=>_ end]=>destruct x in E3 end;injection E3 as _<-;reflexivity.
Qed.
Lemma YdLw base oev ocont(y t:state 64 F)x f args q r:reached_av W root start(DecCall x One f args q)y ->YS5 f args=true ->cm_w f=false ->YIx base oev ocont y ->evaluate(DecCall x One f args q,y)=(r,t) -> (r=None \/exists v,r=Some(panSem.Return v)) ->exists y' z,YIx base oev ocont y' /\low_kept low y' y/\reached_av W root start q y' /\evaluate(q,y')=(r,z) /\memory t=memory z/\globals t=globals z.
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
destruct(YdLs base oev ocont _ y f args b ls rt _ u R(conj eq_refl eq_refl)Ok Ncm Entry I Bb(or_introl(ex_intro _ val(conj eq_refl T))))as(Iu&Lu).
exists(set_var x val(set_locals(locals y)u)),z;split;[refine(Y96 base oev ocont u _ _ _ Iu);reflexivity|].
split;[intros a La;exact(Lu a La)|split;[eapply(av_child W);[exact R|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bb S T)|apply YdLD]|]].
split;[exact Tail|split;reflexivity].
Qed.
Lemma YdLx:FLOOKUP Yi(strlit "run_frames")=Some([],(Yh guestFn_run_frames,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma rest_low base oev ocont(y t:state 64 F)v:reached_av W root start YdLl y ->YIx base oev ocont y ->evaluate(YdLl,y)=(Some(panSem.Return v),t) ->low_kept low t y.
Proof.
intros R I E;destruct pm_shape as(_&_&_&_&_&_&Hr);destruct pm_checks as(Ns&_&_&_&_&Nfs&_&_&Nw).
rewrite Hr in E,R.
destruct(YdLw base oev ocont y t _ _ _ _ _ R Ns ltac:(vm_compute;reflexivity)I E(or_intror(ex_intro _ v eq_refl)))as(y1&z&I1&L1&R1&E1&Mt&_).
destruct(YdLu base oev ocont y1 z _ _ _ v R1 eq_refl I1 E1)as(y2&I2&L2&R2&E2).
destruct(step_call base oev ocont y2 z _ _ _ v R2 Nfs ltac:(vm_compute;reflexivity)I2 E2)as(y3&I3&L3&R3&E3).
pose proof E3 as E3'.
destruct(Yrk _ _ _ _ _ _ E3)as(vs&pc&ls&sh&value&u&A&L&Cb&Rest).
pose proof(Yd9E _ _ _ _ _ _ _ _ _ _ _ _ E3' A L Cb)as N.
destruct(YdLt y3 u _ _ vs pc ls sh value A L Cb N)as(Ck&_).
cbn[extra.OPT_MMAP]in A;injection A as<-.
assert(Entry:entry_call y3(strlit "run_frames")[]pc ls sh)by(exists[];repeat split;assumption).
assert(Rc:reached_av W root start(pcall "run_frames"[])y3)by(eapply(av_child W);[exact R3|apply seq_left_run|wstep Wl]).
pose proof(YJ _ _ C0 _ _(Y7f _ _ _ _ _ R3))as Cy3.
assert(Pc:pc=Yh guestFn_run_frames).
{ unfold lookup_code in L;rewrite Cy3,YdLx in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
subst pc.
pose proof(YTP root start y3 _ _[]_ ls sh(Y7f _ _ _ _ _ Rc)(conj eq_refl eq_refl)Entry)as Lift.
pose proof(Lift _ _(reached_root _ _))as Rb.
pose proof(av_child W _ _ _ _ _ _ Rc(called_run _ _ _ _ _ _ _ Entry))as Rba;specialize(Rba ltac:(wstep Wl)).
destruct run_frames_shape as(Hb&_&_).
rewrite Hb in Cb,Rb,Rba.
destruct(YdGG _ _ _ _ _ _ _ Cb)as(g&e1&G&Sg&B1& ->).
cbn[eval]in G;injection G as<-.
assert(Re1:reached_av W root start(Seq(While YdLH YdLG)(panLang.Return(panLang.Const(n2w 0))))(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))by(eapply(av_child W);[exact Rba|exact(dec_run(strlit "go")One(panLang.Const(n2w 1))_(set_locals ls(dec_clock y3))(ValWord(n2w 1))eq_refl Sg)|wstep Wl]).
destruct(YLj _ _ _ _ _ B1)as[(r' &Er&Wr)|(wend&Wr&Ret)].
{ exfalso;injection Er as<-;exact(no_return_sound(While YdLH YdLG,_)Nw _ _ Wr value eq_refl). }
assert(Rw:reached_av W root start(While YdLH YdLG)(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))by(eapply(av_child W);[exact Re1|apply seq_left_run|wstep Wl]).
destruct I3 as(rec&ev&P3&O3).
assert(Ie:YIx base oev ocont(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))by(exists rec,ev;split;[refine(YK8 y3 _ _ _ _ _ _ _ _ P3);reflexivity|exact O3]).
assert(Go:exists w,FLOOKUP(locals(set_var(strlit "go")(ValWord(n2w 1))(set_locals ls(dec_clock y3))))go_key=Some(ValWord w) /\w<>n2w 0).
{ exists(n2w 1);split;[unfold go_key;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|D];[reflexivity|contradiction D;reflexivity]|].
intro H;apply(f_equal(@w2n 64))in H;vm_compute in H;discriminate H. }
pose proof(YdLh root start base oev ocont low LowH C0 Ms Qr Dr Gs Es LowH8 W Wn Wd Wfs Wsc Wl Tab ResA MSum ResLA LSum ArenaCM Arena(SitesAll base oev ocont) (While YdLH YdLG,_)eq_refl(Y7f _ _ _ _ _ Rw)Rw Ie Go wend Wr)as Lw.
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
destruct(negb _);[exfalso;exact(YdLr p y u K E)|rewrite evaluate_eqn in E;injection E as<-;reflexivity].
Qed.
Lemma YdLy(g:exp 64)p(y u:state 64 F)v:no_return p=true ->evaluate(If g p panLang.Skip,y)<>(Some(panSem.Return v),u).
Proof.
intros K E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval y g)as[[[w]| | ]|];try discriminate E.
destruct(negb _);[exact(no_return_sound(p,y)K _ _ E v eq_refl)|rewrite evaluate_eqn in E;discriminate E].
Qed.
Lemma YdLz base oev ocont(y t:state 64 F)v:reached_av W root start YdLm y ->YIx base oev ocont y ->evaluate(YdLm,y)=(Some(panSem.Return v),t) ->low_kept low t y.
Proof.
intros R I E;destruct pm_shape as(_&_&_&_&Hh&Ht&_);destruct pm_checks as(_&_&Nr&Nrf&Nfh&_&_&Np&_).
destruct pm_ends as(Ep&_).
rewrite Hh in E,R.
destruct(YLj _ _ _ _ _ E)as[(r' &Er&A)|(y0&A&E2)].
{ exfalso;injection Er as<-;exact(YdLy _ _ _ _ _ Np A). }
pose proof(if_skip_none _ _ _ _ Ep A)as ->.
assert(Rt:reached_av W root start YdLo y)by(eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ A)|wstep Wl]).
rewrite Ht in E2,Rt.
destruct(step_call base oev ocont y t _ _ _ v Rt Nr ltac:(vm_compute;reflexivity)I E2)as(y1&I1&L1&R1&E3).
destruct(YdLu base oev ocont y1 t _ _ _ v R1 eq_refl I1 E3)as(y2&I2&L2&R2&E4).
destruct(YdLu base oev ocont y2 t _ _ _ v R2 eq_refl I2 E4)as(y3&I3&L3&R3&E5).
destruct(step_call base oev ocont y3 t _ _ _ v R3 Nrf ltac:(vm_compute;reflexivity)I3 E5)as(y4&I4&L4&R4&E6).
destruct(step_call base oev ocont y4 t _ _ _ v R4 Nfh ltac:(vm_compute;reflexivity)I4 E6)as(y5&I5&L5&R5&E7).
pose proof(YdLv _ _ _ _ _ _ _ _ E7)as Mt.
intros a La;rewrite Mt,(L5 a La),(L4 a La),(L3 a La),(L2 a La);exact(L1 a La).
Qed.
Lemma YdM0(x:varname)sh e p(s t:state 64 F)r:evaluate(Dec x sh e p,s)=(r,t) ->r<>Some Error ->exists val u,eval s e=Some val/\sh=shape_of val/\evaluate(p,set_var x val s)=(r,u) /\t=set_locals(res_var(locals u)(x,FLOOKUP(locals s)x))u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[val|];[|intros E;injection E as<- _;intros D;contradiction].
destruct(bool_decide _)eqn:S;[apply bool_decide_spec in S|intros E;injection E as<- _;intros D;contradiction].
destruct(evaluate(p,_))as[o u]eqn:B;intros[= <- <-]_;exists val,u;auto.
Qed.
Definition dlow base oev ocont(r:option(result 64))(u y:state 64 F):= (r=None ->YIx base oev ocont u/\low_kept low u y) /\(forall v,r=Some(panSem.Return v) ->low_kept low u y).
Lemma YdM1 base oev ocont r(u y:state 64 F):r<>None ->(forall v,r<>Some(panSem.Return v)) ->dlow base oev ocont r u y.
Proof. intros A B;split;[intros D;contradiction|intros v D;exfalso;exact(B v D)]. Qed.
Lemma YdM2 base oev ocont(y u:state 64 F)r:reached_av W root start pm_try y ->YIx base oev ocont y ->evaluate(pm_try,y)=(r,u) ->dlow base oev ocont r u y.
Proof.
intros R I E;destruct pm_shape as(_&_&_&Htry&Hh&_);destruct pm_checks as(_&Nd&_);destruct pm_ends as(_&Eh).
assert(Ehand:ends_out YdLm=true)by(rewrite Hh;exact Eh).
rewrite Htry in R,E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|injection E as<- _;apply YdM1;[discriminate|intros v D;discriminate D]].
destruct(clock y=?0)eqn:Ck;[injection E as<- _;apply YdM1;[discriminate|intros v D;discriminate D]|apply N.eqb_neq in Ck].
rewrite fix_clock_evaluate in E.
assert(Entry:entry_call y(strlit "depth0_prepare")[]b ls rt)by(exists[];repeat split;assumption).
destruct(evaluate(b,_))as[o1 z1]eqn:Bb.
destruct o1 as[[| | | |val|tag exn|event]|];try(injection E as<- _;apply YdM1;[discriminate|intros v D;discriminate D]).
- destruct(negb _)eqn:Sh in E;[injection E as<- _;apply YdM1;[discriminate|intros v D;discriminate D]|].
apply Bool.negb_false_iff,bool_decide_spec in Sh;injection E as<- <-.
destruct(YdLs base oev ocont _ y _[]b ls rt _ z1 R(conj eq_refl eq_refl)Nd ltac:(vm_compute;reflexivity)Entry I Bb(or_introl(ex_intro _ val(conj eq_refl Sh))))as(Iz&Lz).
split;[intros _;split;[refine(Y96 base oev ocont z1 _ _ _ Iz);reflexivity|intros a La;exact(Lz a La)]|intros v D;discriminate D].
- destruct(bool_decide(tag=evm_tag))eqn:Tag;[apply bool_decide_spec in Tag;subst tag|injection E as<- _;apply YdM1;[discriminate|intros v D;discriminate D]].
destruct(FLOOKUP(eshapes y)evm_tag)as[shape|]eqn:Sh;[|injection E as<- _;apply YdM1;[discriminate|intros v D;discriminate D]].
destruct(_&&_)%bool eqn:Ok in E;[|injection E as<- _;apply YdM1;[discriminate|intros v D;discriminate D]].
apply Bool.andb_true_iff in Ok as[T V];apply bool_decide_spec in T.
destruct(YdLs base oev ocont _ y _[]b ls rt _ z1 R(conj eq_refl eq_refl)Nd ltac:(vm_compute;reflexivity)Entry I Bb(or_intror(ex_intro _ exn eq_refl)))as(Iz&Lz).
assert(Rh:reached_av W root start YdLm(set_var(strlit "perr")exn(set_locals(locals y)z1)))by(eapply(av_child W);[exact R|exact(handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ Entry Bb Sh T V)|wstep Wl]).
assert(Ih:YIx base oev ocont(set_var(strlit "perr")exn(set_locals(locals y)z1)))by(refine(Y96 base oev ocont z1 _ _ _ Iz);reflexivity).
split;[intros ->;exfalso;exact(YdLr _ _ _ Ehand E)|].
intros v ->;intros a La;rewrite(YdLz base oev ocont _ _ v Rh Ih E a La);exact(Lz a La).
Qed.
Lemma YdM3 base oev ocont(y u:state 64 F)r:reached_av W root start(DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[](Dec(strlit "prep_reservoir")One(ldl "msg" 48)(Dec(strlit "perr")One(panLang.Const(n2w 0))pm_try)))y ->YIx base oev ocont y ->evaluate(DecCall(strlit "prep_snapshot")One(strlit "state_snapshot")[](Dec(strlit "prep_reservoir")One(ldl "msg" 48)(Dec(strlit "perr")One(panLang.Const(n2w 0))pm_try)),y)=(r,u) ->dlow base oev ocont r u y.
Proof.
intros R I E;destruct pm_checks as(Ns&_).
assert(Rok:r=None \/(exists v,r=Some(panSem.Return v)) \/((r<>None) /\forall v,r<>Some(panSem.Return v))).
{ destruct r as[[| | | |v| |]|];try(right;right;split;[discriminate 1|intros v' D;discriminate D]);[right;left;exists v;reflexivity|left;reflexivity]. }
destruct Rok as[Rn|[Rr|(Nn&Nr)]];[| |exact(YdM1 _ _ _ r u y Nn Nr)].
all:assert(Rc:r=None \/exists v,r=Some(panSem.Return v))by(first[left;exact Rn|right;exact Rr]).
all:destruct(YdLw base oev ocont y u _ _ _ _ _ R Ns ltac:(vm_compute;reflexivity)I E Rc)as(y1&z&I1&L1&Rq&Eq&Mu&Gu).
all:assert(NE:r<>Some Error)by(destruct Rc as[->|(v& ->)];discriminate).
all:destruct(YdM0 _ _ _ _ _ _ _ Eq NE)as(v1&z1&V1&S1&Eq1&Ez).
all:destruct(YdM0 _ _ _ _ _ _ _ Eq1 NE)as(v2&z2&V2&S2&Eq2&Ez1).
all:assert(R2:reached_av W root start pm_try(set_var(strlit "perr")v2(set_var(strlit "prep_reservoir")v1 y1)))by(eapply(av_child W);[eapply(av_child W);[exact Rq|exact(dec_run _ _ _ _ _ _ V1 S1)|wstep Wl]|exact(dec_run _ _ _ _ _ _ V2 S2)|wstep Wl]).
all:assert(I2:YIx base oev ocont(set_var(strlit "perr")v2(set_var(strlit "prep_reservoir")v1 y1)))by(refine(Y96 base oev ocont y1 _ _ _ I1);reflexivity).
all:destruct(YdM2 base oev ocont _ _ r R2 I2 Eq2)as(Fn&Fr).
all:split;[intros Dn;destruct(Fn Dn)as(Iz&Lz);split;[refine(Y96 base oev ocont z2 _ _ _ Iz);[rewrite Mu,Ez,Ez1;reflexivity|rewrite Gu,Ez,Ez1;reflexivity]|] |intros v' Dv;pose proof(Fr v' Dv)as Lz].
all:intros a La;rewrite Mu,Ez,Ez1;cbn[memory set_locals];rewrite(Lz a La);exact(L1 a La).
Qed.
Lemma YdM4 base oev ocont(y u:state 64 F)r:reached_av W root start YdLk y ->YIx base oev ocont y ->evaluate(YdLk,y)=(r,u) ->dlow base oev ocont r u y.
Proof.
intros R I E;destruct pm_shape as(_&_&Hd&_).
rewrite Hd in E,R;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval y _)as[[[w]| | ]|]eqn:G;try(injection E as<- _;apply YdM1;[discriminate|intros v D;discriminate D]).
lazymatch type of R with reached_av _ _ _(If ?g ?a ?b)_=>pose proof(branch_run g a b _ _ G)as Step end.
destruct(negb _)eqn:Z.
- pose proof(av_child W _ _ _ _ _ _ R Step)as RS;specialize(RS ltac:(wstep Wl));exact(YdM3 base oev ocont y u r RS I E).
- rewrite evaluate_eqn in E;injection E as<- <-;split;[intros _;split;[exact I|intros a _;reflexivity]|intros v D;discriminate D].
Qed.
Import Qju.
Definition YdM5(s:state 64 F):=mapped s/\exists msg hp fp sp len gas bank oev ocont,Ya s(strlit "msg")msg/\YaI s hp fp sp/\YbA hp fp sp/\ FLOOKUP(globals s)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord ocont) /\ (w2n msg+176<=w2n fp \/w2n sp<=w2n msg) /\w2n msg+176<=dimword 64/\ Yl s msg 120=panSem.Word len/\Yl s msg 40=panSem.Word gas/\Yl s msg 48=panSem.Word bank/\empty_word s.
Theorem pm_low(s t:state 64 F)v:reached_av W root start(Yh guestFn_process_message)s ->YdM5 s ->evaluate(Yh guestFn_process_message,s)=(Some(panSem.Return v),t) ->low_kept low t s.
Proof.
intros R(Map&msg&hp&fp&sp&len&gas&bank&oev&ocont&Hm&Ap&Oa&Ev&Cc&Place&Room&Len&Gas&Bank&Ew)E.
destruct pm_shape as(Hb&Ha&_);destruct pm_checks as(_&_&_&_&_&_&Ng&_).
rewrite Hb in E,R.
destruct(YLj _ _ _ _ _ E)as[(r' &Er&G)|(g1&G&E1)].
{ exfalso;injection Er as<-;exact(no_return_sound(YdLj,s)Ng _ _ G v eq_refl). }
assert(Gg:=G);rewrite pm_guard_shape in G;pose proof(if_skip_none _(Raise evm_tag(panLang.Const(n2w 7)))_ _ eq_refl G)as ->.
assert(R1:reached_av W root start(Seq panLang.Skip(Dec(strlit "parent")One(Var Global(strlit "ev")) (Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YdLi))))s)by(eapply(av_child W);[exact R|exact(seq_right_run _ _ _ _ Gg)|wstep Wl]).
destruct(YLj _ _ _ _ _ E1)as[(r' &Er&Sk)|(g2&Sk&E2)];[rewrite evaluate_eqn in Sk;discriminate Sk|].
rewrite evaluate_eqn in Sk;injection Sk as<-.
assert(R2:reached_av W root start(Dec(strlit "parent")One(Var Global(strlit "ev")) (Dec(strlit "parent_cont")One(Var Global(strlit "cur_cont"))(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YdLi)))s)by(eapply(av_child W);[exact R1|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
destruct(YdM0 _ _ _ _ _ _ _ E2 ltac:(discriminate))as(v1&u1&V1&S1&E3& ->).
destruct(YdM0 _ _ _ _ _ _ _ E3 ltac:(discriminate))as(v2&u2&V2&S2&E4& ->).
set(s3:=set_var(strlit "parent_cont")v2(set_var(strlit "parent")v1 s))in E4.
assert(R3:reached_av W root start(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]YdLi)s3)by(eapply(av_child W);[eapply(av_child W);[exact R2|exact(dec_run _ _ _ _ _ _ V1 S1)|wstep Wl]|exact(dec_run _ _ _ _ _ _ V2 S2)|wstep Wl]).
assert(Hm3:Ya s3(strlit "msg")msg)by(unfold s3;apply YdGH;[apply YdGH;[exact Hm|discriminate]|discriminate]).
assert(Aa:extra.OPT_MMAP(eval s3)[Var Local(strlit "msg");panLang.Const(n2w 0)]=Some[ValWord msg;ValWord(n2w 0)])by(cbn[extra.OPT_MMAP eval];unfold Ya in Hm3;rewrite Hm3;reflexivity).
rewrite evaluate_eqn in E4;cbn[evaluate_body]in E4;rewrite Aa in E4.
pose proof(YJ _ _ C0 _ _(Y7f _ _ _ _ _ R3))as C3.
destruct(lookup_code(code s3)(strlit "frame_open")[ValWord msg;ValWord(n2w 0)])as[[b[ls rt]]|]eqn:L;[|discriminate E4].
destruct(clock s3=?0)eqn:Ck;[discriminate E4|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E4.
assert(Entry:entry_call s3(strlit "frame_open")[Var Local(strlit "msg");panLang.Const(n2w 0)]b ls rt)by(exists[ValWord msg;ValWord(n2w 0)];split;[exact Aa|split;assumption]).
unfold lookup_code in L;rewrite C3,YaeG in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
match type of E4 with context[evaluate(?pb,?st)]=>set(fe:=st)in E4;set(fb:=pb)in E4 end.
destruct(evaluate(fb,fe))as[o1 z1]eqn:Bo.
change(evaluate(Yh guestFn_frame_open,fe)=(o1,z1))in Bo.
destruct o1 as[[| | | |cv| |]|];try discriminate E4.
destruct(_&&_)%bool eqn:Shp in E4;[|discriminate E4];apply Bool.andb_true_iff in Shp as[Sa Sb];apply bool_decide_spec in Sa,Sb.
destruct(evaluate(YdLi,_))as[o z]eqn:Ea;injection E4 as -> <-.
assert(Kf:Ya fe(strlit "kind")(n2w 0) /\Ya fe(strlit "msg")msg).
{ split;unfold Ya,fe;cbn[set_locals locals].
- change(FLOOKUP((FEMPTY|+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord(n2w 0)))(strlit "kind")=Some(ValWord(n2w 0)));rewrite !FLOOKUP_UPDATE;reflexivity.
- change(FLOOKUP((FEMPTY|+ (strlit "msg",ValWord msg)) |+ (strlit "kind",ValWord(n2w 0)))(strlit "msg")=Some(ValWord msg));rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Mf:mapped fe)by exact(path_mapped _ _ _ _ Ms(YTP root start s3 _ _ _ _ _ _(Y7f _ _ _ _ _ R3)(conj eq_refl eq_refl)Entry _ _(reached_root _ _))).
destruct Ap as(Hh&Hf&Hs).
pose proof(YHC fe z1 oev msg fp sp len _ Mf Ev(proj2 Kf)Hf Hs ltac:(unfold YbA in Oa;lia)Place Room Len Bo)as Fit.
destruct(YcMB fe z1 oev ocont msg fp sp len gas bank _ Mf Ev Cc(proj1 Kf)(proj2 Kf)Hf Hs ltac:(unfold YbA in Oa;lia)ltac:(unfold YbA in Oa;lia)ltac:(unfold YbA in Oa;lia)Place Room Len Fit Gas Bank Ew Bo)as(child&rec&Ecv&_&Pz).
pose proof(YXc fe z1 oev(n2w 0)msg hp fp sp _ Mf Ew(conj Hh(conj Hf Hs))Oa Place Room ltac:(unfold Y8;change(memory fe(msg+n2w 120)%w)with(Yl s msg 120);rewrite Len;exact Fit)Ev(ex_intro _ ocont Cc)(proj1 Kf)(proj2 Kf)Bo)as Hop.
destruct Hop as(_&Lop&_).
destruct(Ybq9 fe z1 _(proj1 Mf)Bo)as(_& (rec' &Rc&So)).
pose proof Pz as(Evz&Ccz&Chz&O0z&O8z).
rewrite Ccz in Rc;injection Rc as<-.
set(c0:=set_var(strlit "child")cv(set_locals(locals s3)z1))in Ea.
assert(I0:YIx rec oev ocont c0).
{ exists rec,child;split;[|exact So].
exact(YK8 z1 c0 _ _ _ _ _ eq_refl eq_refl(conj Evz(conj Ccz(conj(YdLq z1 rec child Chz)(conj O0z O8z))))). }
assert(L0:low_kept low c0 s).
{ intros a La;change(memory z1 a=memory s a);exact(Lop a(LowH a La)). }
assert(Rc0:reached_av W root start YdLi c0)by(eapply(av_child W);[exact R3|exact(continuation_run _ _ _ _ _ _ _ _ _ _ _ Entry Bo Sa Sb)|wstep Wl]).
rewrite Ha in Ea,Rc0.
destruct(YLj _ _ _ _ _ Ea)as[(r' &Er&Sk)|(c1&Sk&Ea1)];[rewrite evaluate_eqn in Sk;discriminate Sk|].
rewrite evaluate_eqn in Sk;injection Sk as<-.
assert(Rd:reached_av W root start YdLk c0)by(eapply(av_child W);[eapply(av_child W);[exact Rc0|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]|apply seq_left_run|wstep Wl]).
assert(Lz:low_kept low z c0).
{ destruct(YLj _ _ _ _ _ Ea1)as[(r' &Er&D)|(d&D&Ea2)].
- injection Er as<-;exact(proj2(YdM4 rec oev ocont c0 z _ Rd I0 D)v eq_refl).
- destruct(proj1(YdM4 rec oev ocont c0 d None Rd I0 D)eq_refl)as(Id&Ld).
destruct(YLj _ _ _ _ _ Ea2)as[(r' &Er&Sk)|(d1&Sk&Ea3)];[rewrite evaluate_eqn in Sk;discriminate Sk|].
rewrite evaluate_eqn in Sk;injection Sk as<-.
assert(Rr:reached_av W root start YdLl d)by(eapply(av_child W);[eapply(av_child W);[eapply(av_child W);[exact Rc0|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]|exact(seq_right_run _ _ _ _ D)|wstep Wl]|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|wstep Wl]).
intros a La;rewrite(rest_low rec oev ocont d z v Rr Id Ea3 a La);exact(Ld a La). }
intros a La;cbn[memory set_locals];rewrite(Lz a La);exact(L0 a La).
Qed.
End PM.
End QJe.
Module QKE.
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
Import QT QN Qj4 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qhh QQ QJ Qcs QDT.
Import QbA Qao Qd2 Qr0 QrI Qus Qav QDy QHa ProtectedGlobal QCC Qj0 Qaq QcQ Qow Qw4 LowCells QJK Qar QJe QIy.
Import Parameters.
Import Quw QLv Qv0 QiP Qj0 Qav.
  Lemma YdM6 g:in_wn g=true ->neutral g=true.
Proof.
unfold in_wn;intro H;apply existsb_exists in H as(h&I&E);apply bool_decide_spec in E;subst h.
unfold YdKw in I;cbn[List.map List.In]in I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I.
Qed.
Lemma YdM7 g:Y9Y g=true ->in_wn g=false.
Proof.
unfold Y9Y;intro H;apply existsb_exists in H as(h&I&E);apply bool_decide_spec in E;subst h.
unfold YdKx in I;cbn[List.map List.In]in I;repeat(destruct I as[<-|I];[vm_compute;reflexivity|]);destruct I.
Qed.
Example in_wn_facts:in_wn(strlit "frame_start")=false/\in_wn(strlit "start_child")=false/\ forallb(YaF(w_call in_wn)YmW)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
  Definition YdM8 {F}(pc:prog 64)(e:state 64 F):=YdAd in_wn pc e/\YdIU in_wn pc e.
Definition low_w {F}(pc:prog 64)(e:state 64 F)(a:word 64):=YdAb in_wn(fun x=>x=a)pc e/\ (forall p s g args q ls rt,reached_av in_wn pc e p s ->in_wn g=true ->cm_w g=false ->YN p g args ->entry_call s g args q ls rt ->Yft q(set_locals ls(dec_clock s))a).
  Definition YdM9 {F}(pc:prog 64)(e:state 64 F)(a:word 64):=mapped e/\YMx e/\w2n a+8<=scratchStart/\ YdM8 pc e/\low_w pc e a/\ (forall q u,reached pc e(Seq q Ynz)u ->exists hp fp sp,YaI u hp fp sp/\YbA hp fp sp) /\ (forall p s args,reached_av in_wn pc e p s ->YN p(strlit "child_message")args ->exists hp fp sp,YaI s hp fp sp/\YbA hp fp sp) /\ (forall base oev ocont p s args pc' ls sh rec ev,reached pc e p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc' ls sh ->Yxb s base oev ocont rec ev ->Yeq(w2n rec)(globals s) ->forall c v m,YdL3 s rec c v m ->YdL4(set_locals ls(dec_clock s))m v) /\ YdM5 e.
Lemma YdMA:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Yh guestFn_process_message,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YdMB {F}(st u:state 64 F)args pc ls sh v(a:word 64):code st=Yi ->entry_call st(strlit "process_message")args pc ls sh ->YdM9 pc(set_locals ls(dec_clock st))a ->evaluate(pc,set_locals ls(dec_clock st))=(Some(panSem.Return v),u) ->memory u a=memory st a.
Proof.
intros C Entry(Me&Ee&Low& (Res&MS) & (ResL&LS) &Arena&ArenaCM&Sites&Ready)Run.
destruct in_wn_facts as(Wfs&Wsc&Tab).
pose proof Entry as(vs&_&L&_).
pose proof(YcMT Ypa guest_sizes_good st _ vs pc ls sh C L)as(Gl&Dg).
pose proof(checked_callee st _ args pc ls sh C Entry)as Qc.
assert(Pc:pc=Yh guestFn_process_message).
{ unfold lookup_code in L;rewrite C,YdMA in L;destruct(_&&_)%bool in L;[injection L as<- _ _;reflexivity|discriminate L]. }
subst pc.
assert(LowH:forall x,x=a ->w2n x<scratchStart)by(intros x ->;lia).
assert(LowH8:forall x,x=a ->w2n x+8<=scratchStart)by(intros x ->;exact Low).
exact(pm_low _(set_locals ls(dec_clock st))(fun x=>x=a)LowH C Me Qc Dg Gl Ee LowH8 in_wn YdM6 YdM7 Wfs Wsc(fun g H=>H)Tab Res MS ResL ltac:(intros ? ? ? ? ? ? ? A Wg Nc H En x ->;exact(LS _ _ _ _ _ _ _ A Wg Nc H En))ArenaCM Arena Sites _ u v(av_root _ _ _)Ready Run a eq_refl).
Qed.
  End QKE.
Module QIZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QfR Qgn Qa6 QZ.
Import QnS Qbv QaM QaH QJ Qgb QaP Qhl Qgv.
Import SourceSemantics Parameters.
Import alignment.
Import Qab QaP.
Import ffi.
Import Qgq QaX QxA QjV Qpk QCZ QlA QIy Qaq.
Open Scope N_scope.
  Fixpoint lex(ds:list lexical_edge)(p:prog 64):option(prog 64):=match ds with|[]=>Some p|d::r=>match descend d p with Some q=>lex r q|None=>None end end.
Fixpoint mark_paths(mark:prog 64->bool)(p:prog 64):list(list lexical_edge):= (if mark p then[[]]else[])++match p with|Seq a b=>map(cons seq_first)(mark_paths mark a)++map(cons seq_second)(mark_paths mark b) |If _ a b=>map(cons conditional_yes)(mark_paths mark a)++map(cons conditional_no)(mark_paths mark b) |Dec _ _ _ a=>map(cons declaration_tail)(mark_paths mark a) |DecCall _ _ _ _ a=>map(cons binding_tail)(mark_paths mark a) |_=>[]end.
Lemma YdMC mark ds:forall p q,lex ds p=Some q ->mark q=true ->List.In ds(mark_paths mark p).
Proof.
induction ds as[|d r IH];intros p q L M.
- injection L as E;subst q;destruct p;cbn[mark_paths];rewrite M;left;reflexivity.
- cbn[lex]in L;destruct(descend d p)as[b|]eqn:D;[|discriminate L].
destruct d,p;cbn[descend]in D;try discriminate D;injection D as<-;cbn[mark_paths];apply in_or_app;right;first[apply in_map;exact(IH _ _ L M) |apply in_or_app;left;apply in_map;exact(IH _ _ L M) |apply in_or_app;right;apply in_map;exact(IH _ _ L M)].
Qed.
Section Follow.
Context {F:Type}.
Lemma YdMD ds:forall p(s:state 64 F)q t,follows_route ds p s q t ->lex ds p=Some q.
Proof.
induction ds as[|d r IH];intros p s q t Fo;[destruct Fo as[->_];reflexivity|].
destruct Fo as(b&u&D&_&Rest);cbn[lex];rewrite D;exact(IH _ _ _ _ Rest).
Qed.
Lemma YdME ds:forall p(s:state 64 F)q t d b u,follows_route ds p s q t ->descend d q=Some b ->child_run q t b u ->follows_route(ds++[d])p s b u.
Proof.
induction ds as[|e r IH];intros p s q t d b u Fo D C.
- destruct Fo as[-> ->];exists b,u;split;[exact D|split;[exact C|split;reflexivity]].
- destruct Fo as(c&v&E&Cv&Rest);exists c,v;split;[exact E|split;[exact Cv|exact(IH _ _ _ _ _ _ _ Rest D C)]].
Qed.
Lemma YdMF root(s:state 64 F)p st:top_reached root s p st ->exists ds,follows_route ds root s p st.
Proof.
induction 1 as[|p q s0 _ IH|p q s0 u _ IH E|g p q s0 w _ IH E|x sh e p s0 val _ IH E Sh|key sh f args q s0 body ls rt val u _ IH En Run S1 S2].
- exists[];split;reflexivity.
- destruct IH as(ds&Fo);exists(ds++[seq_first]);exact(YdME _ _ _ _ _ seq_first _ _ Fo eq_refl(seq_left_run _ _ _)).
- destruct IH as(ds&Fo);exists(ds++[seq_second]);exact(YdME _ _ _ _ _ seq_second _ _ Fo eq_refl(seq_right_run _ _ _ _ E)).
- destruct IH as(ds&Fo);pose proof(branch_run g p q s0 w E)as Br.
destruct(negb(bool_decide(w=n2w 0)));[exists(ds++[conditional_yes]);exact(YdME _ _ _ _ _ conditional_yes _ _ Fo eq_refl Br)|exists(ds++[conditional_no]);exact(YdME _ _ _ _ _ conditional_no _ _ Fo eq_refl Br)].
- destruct IH as(ds&Fo);exists(ds++[declaration_tail]);exact(YdME _ _ _ _ _ declaration_tail _ _ Fo eq_refl(dec_run _ _ _ _ _ _ E Sh)).
- destruct IH as(ds&Fo);exists(ds++[binding_tail]);exact(YdME _ _ _ _ _ binding_tail _ _ Fo eq_refl(continuation_run _ _ _ _ _ _ _ _ _ _ _ En Run S1 S2)).
Qed.
Lemma seq_child(a b c:prog 64)(s u:state 64 F):child_run(Seq a b)s c u ->(c=a/\u=s) \/(c=b/\evaluate(a,s)=(None,u)).
Proof. inversion 1;subst;auto. Qed.
Lemma YdMG g(a b c:prog 64)(s u:state 64 F):child_run(If g a b)s c u ->exists w,eval s g=Some(ValWord w) /\c=(if negb(bool_decide(w=n2w 0))then a else b) /\u=s.
Proof. inversion 1;subst;eauto. Qed.
End Follow.
Definition YdMH(p:prog 64):bool:=match p with|panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "process_create_message")|_=>false end.
Example create_paths:mark_paths YdMH Ybe=[YbSQ].
Proof. vm_compute;reflexivity. Qed.
Example route_parts:create_branch<>YLb/\If YM3 create_branch YLb<>Yk0.
Proof. split;vm_compute;discriminate. Qed.
Theorem YdMI {F}(en st:state 64 F)msg ptr p args:code en=Yi ->Ya en(strlit "msg")msg ->YpJ en msg ->Yl en msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->top_reached Ybe en p st ->YN p(strlit "process_create_message")args ->False.
Proof.
intros C Msg Region Cell Low R Here.
destruct(YdMF _ _ _ _ R)as(ds&Fo).
assert(Mk:YdMH p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[YdMH];apply bool_decide_spec;reflexivity. }
pose proof(YdMC _ _ _ _(YdMD _ _ _ _ _ Fo)Mk)as In.
rewrite create_paths in In;destruct In as[<-|[]].
change(follows_route(Ypn++[seq_first;conditional_yes;binding_tail;seq_second])YhK en p st)in Fo.
destruct(YHl _ _ _ _ _ _ Fo)as(b&u&Pre&Rest).
destruct(YRW en u b msg ptr C Msg Region Cell Pre)as(-> &Mu&Cu&_).
destruct Rest as(b1&u1&D1&C1&b2&u2&D2&C2&_).
rewrite(proj2 YrY)in D1,C1;cbn[descend]in D1;injection D1 as<-.
destruct(seq_child _ _ _ _ _ C1)as[[_ ->]|[E _]];[|exact(proj2 route_parts E)].
cbn[descend]in D2;injection D2 as<-.
destruct(YdMG _ _ _ _ _ _ C2)as(w&G&Br&_).
enough(w=n2w 0)by(subst w;exact(proj1 route_parts Br)).
change(eval u(Cmp Equal Y1Z(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval u Y1Z)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YJV u _ 24 v V)as(m&Ptr&Read);unfold Ya in Ptr,Mu;rewrite Mu in Ptr;injection Ptr as<-;rewrite Cu in Read;injection Read as<-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
End QIZ.
Module QDW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qaq QaH QG.
Import asm.
Import panLang.
Import Qaf QU QhQ Qdc QaM QaX QZ Qa3 Qax Qa6 Qgq Qar Qad QhT QpZ Qaa Qbb QQ Qbv QbL.
Import Parameters.
Import lemmas.
Import Qpk QjV QxA Qul Qd2 Qag QIZ QIy Qaq.
Open Scope N_scope.
  Definition YdMJ:=call_closure 5000[] [strlit "alloc"].
Definition YdMK f:=existsb(fun g=>bool_decide(g=f))YdMJ.
Definition YdML key:=List.forallb(Qag.entry_ok key YdMK)(functions guestAst)=true.
Example alloc_keys:YdML(strlit "evm_empty") /\YdML(strlit "ev") /\YdML(strlit "cur_cont") /\YdMK(strlit "alloc")=true.
Proof. unfold YdML;vm_compute;repeat split;reflexivity. Qed.
Lemma YBi {F} key(Ok:YdML key)(s t:state 64 F)q hp fp sp:code s=Yi ->YaI s hp fp sp ->YbA hp fp sp ->follows_route Ypn YhK s q t ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C P O H;rewrite YbSc in H.
destruct H as(p&a& [= <-] &Skip&b&v& [= <-] &Alloc&c&z& [= <-] &Clear&f&last& [= <-] &Decl&Q&T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbSb in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);injection Args as<-;unfold lookup_code in L;rewrite C,Yez in L;destruct(_&&_)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(?pb,?sb)=(Some(panSem.Return _),_) |- _=>pose proof(Yap key YdMK Ok(pb,sb)C(YBv key YdMK Ok _ _ _ _ _ _ C Enter(proj2(proj2(proj2 alloc_keys))))_ _ Body)as KA;destruct Enter as(vs&A&L&_);injection A as<-;rewrite C in L;destruct(YAC _ _ _ _(dec_clock s)_ hp fp sp _ C P O L Body)as(-> &Room&New&Order&Mem)end.
change(w2n hp+96<=w2n(Yab hp(n2w 96)))in Room.
unfold YbSa in Clear;inversion Clear;subst.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7)C).
lazymatch goal with E:evaluate(YbSY,?st)=(None,?u) |- _=>assert(AtOut:eval st(loc "out")=Some(ValWord hp))by(unfold loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);pose proof(YQr st u(loc "out")(Const(n2w 96))hp 96 Cu AtOut eq_refl ltac:(vm_compute;reflexivity)ltac:(pose proof(w2n_lt(Yab hp(n2w 96)));lia)E)as(Loc&Glob&Clean)end.
unfold YbSZ in Decl;inversion Decl;subst;cbn[set_var set_locals globals];rewrite Glob;exact KA.
Qed.
Definition YdMM(p:prog 64):bool:=match p with panLang.Call _ g _|DecCall _ _ g _ _=>bool_decide(g=strlit "process_message")|_=>false end.
Example ordinary_paths:mark_paths YdMM Ybe=[Y0Q].
Proof. vm_compute;reflexivity. Qed.
Lemma YdMN:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Yh guestFn_process_message,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem YdMO {F}(en st:state 64 F)m ptr hp fp sp p args pc ls sh:code en=Yi ->Ya en(strlit "msg")m ->YaI en hp fp sp ->YbA hp fp sp ->w2n m+176<=w2n hp ->Yl en m 24=panSem.Word ptr ->top_reached Ybe en p st ->YN p(strlit "process_message")args ->QJ.entry_call st(strlit "process_message")args pc ls sh ->let e:=set_locals ls(dec_clock st)in pc=Yh guestFn_process_message/\Ya e(strlit "msg")m/\ YaI e(Yab hp(n2w 96))fp sp/\YbA(Yab hp(n2w 96))fp sp/\ (forall a,w2n a+8<=w2n hp ->memory e a=memory en a) /\ (forall key,YdML key ->FLOOKUP(globals e)key=FLOOKUP(globals en)key).
Proof.
intros C Msg P O Fit Cell R Here Entry e.
pose proof(YJ _ _ C _ _(YdK5 R))as Cs.
destruct(YdMF _ _ _ _ R)as(ds&Fo).
assert(Mk:YdMM p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[YdMM];apply bool_decide_spec;reflexivity. }
pose proof(YdMC _ _ _ _(YdMD _ _ _ _ _ Fo)Mk)as In.
rewrite ordinary_paths in In;destruct In as[<-|[]].
change(follows_route(Ypn++[seq_first;conditional_no])YhK en p st)in Fo.
destruct(YHl _ _ _ _ _ _ Fo)as(b&u&Pre&Rest).
assert(Region:YpJ en m)by(exists hp,fp,sp;auto).
destruct(YRW en u b m ptr C Msg Region Cell Pre)as(-> &Mu&Cu&_).
destruct(YMP en u YdR hp fp sp C P O Pre)as(Pu&Ou&_&Keep).
pose proof(fun key Ok=>YBi key Ok en u YdR hp fp sp C P O Pre)as Gk.
destruct Rest as(b1&u1&D1&C1&b2&u2&D2&C2& <- & <-).
rewrite(proj2 YrY)in D1,C1;cbn[descend]in D1;injection D1 as<-.
destruct(seq_child _ _ _ _ _ C1)as[[_ ->]|[E _]];[|exfalso;exact(proj2 route_parts E)].
cbn[descend]in D2;injection D2 as<-.
destruct(YdMG _ _ _ _ _ _ C2)as(w&_&_& ->).
cbn[YLb YN]in Here;destruct Here as[_<-].
pose proof Entry as(vs&Args&L&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Mu;rewrite Mu in Args;injection Args as<-.
unfold lookup_code in L;rewrite Cs,YdMN in L;destruct(_&&_)%bool in L;[|discriminate L];injection L as Pc Ls _;subst pc ls.
split;[reflexivity|split].
- unfold e,Ya;cbn[locals set_locals].
rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- split;[exact Pu|split;[exact Ou|split]];[intros a Lo;exact(Keep a Lo)|intros key Ok;exact(Gk key Ok)].
Qed.
Import QJe Qus QbK QZ Qac.
Import Parameters.
  Definition YdMP {F}(en:state 64 F)(m:word 64):=exists len gas bank oev ocont,FLOOKUP(globals en)(strlit "ev")=Some(ValWord oev) /\FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord ocont) /\empty_word en/\ Yl en m 120=panSem.Word len/\Yl en m 40=panSem.Word gas/\Yl en m 48=panSem.Word bank.
Theorem YdMQ {F}(en st:state 64 F)m ptr p args pc ls sh:mapped en ->Ya en(strlit "msg")m ->YpJ en m ->Yl en m 24=panSem.Word ptr ->YdMP en m ->top_reached Ybe en p st ->YN p(strlit "process_message")args ->QJ.entry_call st(strlit "process_message")args pc ls sh ->pc=Yh guestFn_process_message/\YdM5(set_locals ls(dec_clock st)) /\YMx(set_locals ls(dec_clock st)).
Proof.
intros M Msg(hp&fp&sp&P&O&Fit)Cell(len&gas&bank&oev&ocont&Ev&Cc& (w&Em) &Len&Gas&Bank)R Here Entry.
destruct(YdMO en st m ptr hp fp sp p args pc ls sh(proj1 M)Msg P O Fit Cell R Here Entry)as(Pc&Me&Pe&Oe&Keep&Gk).
destruct alloc_keys as(Ke&Kv&Kc&_).
pose proof(w2n_lt hp)as Hl.
assert(Field:forall k,k<=168 ->Yl(set_locals ls(dec_clock st))m k=Yl en m k).
{ intros k Kb;unfold Yl;apply Keep;rewrite Yo by lia;lia. }
pose proof(path_mapped _ _ _ _ M(YdK5 R))as Ms.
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
End QDW.
Module QKC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Import panLang.
Import QQ QT QJ.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Import ProtectedGlobal.
Import QaM QvB QlJ QG QkC QY QiP QBV Qtb QzD QfT.
Import Qaf FrameIterationWork Qa4.
Import QBy Qai Qci Qhh Qav QIy QQ Qar.
Import Parameters.
Open Scope N_scope.
  Definition YdMR(p:prog 64):bool:=match p with Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "frame_open")|_=>false end.
Definition YdMS(p:prog 64):bool:=match p with|Seq q(Seq panLang.Skip(Seq panLang.Skip(DecCall k _ f[]_)))=>bool_decide(k=strlit "snapshot") &&bool_decide(f=strlit "state_snapshot") &&negb(YdMR(Seq q panLang.Skip))|_=>false end.
Example open_tables:forallb(YaF YdMR YmW)(functions guestAst)=true/\ forallb(YaF YdMR YjX)(functions guestAst)=true/\excludes_site YdMR YjX YgB=true/\ forallb(YaF YdMS(fun _=>true))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdMT q:YdMS(Seq q Ynz)=negb(YdMR(Seq q Ynz)).
Proof.
unfold YdMS,Ynz,YaxP.
replace(bool_decide(strlit "snapshot"=strlit "snapshot"))with true by(symmetry;apply bool_decide_spec;reflexivity).
replace(bool_decide(strlit "state_snapshot"=strlit "state_snapshot"))with true by(symmetry;apply bool_decide_spec;reflexivity).
destruct q;reflexivity.
Qed.
Theorem YdMU {F}(start e:state 64 F)pc L:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start L ->YA QG.entry_call start L ->reached QG.entry_call start pc e ->excludes_site YdMS(fun _=>true)pc=true ->forall q u,reached pc e(Seq q Ynz)u ->L<=clock u ->exists hp fp sp,YaI u hp fp sp/\YbA hp fp sp.
Proof.
intros M B U P Root X q u Path Low.
destruct open_tables as(T1&T2&T3&T4).
pose proof(YJ _ _(proj1 M)_ _ Root)as Ce.
pose proof(YaU YdMS(fun _=>true)T4 pc e _ _ Ce X Path)as Off.
rewrite YdMT in Off;apply Bool.negb_false_iff in Off.
exact(Yli YdMR start u(Seq q Ynz)L T1 T2 eq_refl eq_refl T3 ltac:(intro tag;destruct tag;reflexivity)ltac:(intros tag tail;destruct tag;vm_compute;reflexivity)M B U P Off(reached_trans _ _ _ _ _ _ Root Path)Low).
Qed.
Example process_open_excluded:excludes_site YdMS(fun _=>true)(Yh guestFn_process_message)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdMV {F}(e u:state 64 F)pc q:code e=Yi ->excludes_site YdMS(fun _=>true)pc=true ->reached pc e(Seq q Ynz)u ->exists kind args,q=panLang.Call kind(strlit "frame_open")args.
Proof.
intros Ce X Path;destruct open_tables as(_&_&_&T4).
pose proof(YaU YdMS(fun _=>true)T4 pc e _ _ Ce X Path)as Off.
rewrite YdMT in Off;apply Bool.negb_false_iff in Off.
destruct q;try discriminate Off;cbn[YdMR]in Off;apply bool_decide_spec in Off;subst;eauto.
Qed.
End QKC.
Module QBC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import QQ QT QJ.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Import ProtectedGlobal.
Import QaM QvB QlJ QG QcT QkC QY QiP QBV Qtb QzD QfT.
Import FrameIterationWork Qa4.
Import QBy Qai Qci Qav QIy Qaq QQ Qar.
Import Parameters.
Open Scope N_scope.
  Definition YdMW(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "child_message")|_=>false end.
Example cm_call_tables:forallb(YaF YdMW YmW)(functions guestAst)=true/\ forallb(YaF YdMW YjX)(functions guestAst)=true/\excludes_site YdMW YjX YgB=true/\ YdMW QG.entry_call=false/\YdMW(Seq YgB YoO)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdMX {F}(start e:state 64 F)pc L p s args:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start L ->YA QG.entry_call start L ->reached QG.entry_call start pc e ->reached pc e p s ->YN p(strlit "child_message")args ->L<=clock s ->exists hp fp sp,YaI s hp fp sp/\YbA hp fp sp.
Proof.
intros M B U P Root Path Here Low.
destruct cm_call_tables as(T1&T2&T3&T4&T5).
assert(Obs:YdMW p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[YdMW];apply bool_decide_spec;reflexivity. }
exact(Yli YdMW start s p L T1 T2 T4 T5 T3 ltac:(intro tag;destruct tag;vm_compute;reflexivity)ltac:(intros tag tail;destruct tag;reflexivity)M B U P Obs(reached_trans _ _ _ _ _ _ Root Path)Low).
Qed.
End QBC.
Module QKy.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QJ Qgv.
Open Scope N_scope.
Local Opaque evaluate.
  Local Ltac resume_entry H:=destruct H as(vs&Args&Lookup&Nonzero);rewrite Args,Lookup, (proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
Lemma YdMY {F} x p(s:state 64 F)q u:x=TimeOut \/x=Error ->child_run p s q u ->fst(evaluate(q,u))=Some x ->fst(evaluate(p,s))=Some x.
Proof.
intros X Edge T;destruct X as[->| ->];(destruct Edge;rewrite(evaluate_eqn _);cbn[evaluate_body];try rewrite fix_clock_evaluate; [rewrite H,(proj2(bool_decide_spec _)H0);change(set_var x val s)with(set_locals(locals s|+ (x,val))s)in T;destruct(evaluate(p,set_locals(locals s|+ (x,val))s));exact T|destruct(evaluate(p,s))as[[res|]next];cbn[fst]in T|-*;[exact T|discriminate T] |rewrite H;exact T|rewrite H;cbn[ValWord];destruct(negb _);exact T|resume_entry H;destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];cbn[fst]in T;[|discriminate T];injection T as ->;destruct kind as[[[[k name]|]handler]|];reflexivity|resume_entry H;destruct(evaluate(body,set_locals ls(dec_clock s)))as[[res|]next];cbn[fst]in T;[|discriminate T];injection T as ->;reflexivity|rewrite H;cbn[ValWord];assert(Nonzero:bool_decide(w=n2w 0)=false); [destruct(bool_decide _)eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]|];rewrite Nonzero,(proj2(N.eqb_neq _ _)H1);cbn[negb];destruct(evaluate(p,dec_clock s))as[[res|]next];cbn[fst]in T;[|discriminate T];injection T as ->;reflexivity|rewrite H;cbn[ValWord];assert(Nonzero:bool_decide(w=n2w 0)=false); [destruct(bool_decide _)eqn:Zero;[apply bool_decide_spec in Zero;contradiction|reflexivity]|];rewrite Nonzero,(proj2(N.eqb_neq _ _)H1);cbn[negb];rewrite H2;destruct H3 as[->| ->];exact T|resume_entry H;rewrite H0;rewrite(proj2(bool_decide_spec _)eq_refl),H1;rewrite(proj2(bool_decide_spec _)H2),H3;exact T|resume_entry H;rewrite H0;rewrite(proj2(bool_decide_spec _)H1),(proj2(bool_decide_spec _)H2);destruct(evaluate(q,_))eqn:E;cbn[fst]in T|-*;exact T]).
Qed.
Theorem YdMZ {F} x root(start:state 64 F)p s:x=TimeOut \/x=Error ->reached root start p s ->fst(evaluate(p,s))=Some x ->fst(evaluate(root,start))=Some x.
Proof. intros X;induction 1;intro T;[exact T|exact(IHreached(YdMY _ _ _ _ _ X H0 T))]. Qed.
  Theorem YdMa {F} root(start t:state 64 F)v p s kind f args:evaluate(root,start)=(Some(Return v),t) ->reached root start(Seq(panLang.Call kind f args)p)s ->clock t<clock s.
Proof.
intros Run R.
assert(Abort:forall x,x=TimeOut \/x=Error ->fst(evaluate(Seq(panLang.Call kind f args)p,s))<>Some x).
{ intros x X Tc;pose proof(YdMZ _ _ _ _ _ X R Tc)as Root;rewrite Run in Root;cbn[fst]in Root;destruct X as[->| ->];discriminate Root. }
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
pose proof(Yxf _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ E)))as Le.
rewrite Run in Le;change(clock t<=clock s-1)in Le;lia.
Qed.
Import Qaq.
  Theorem YdMb {F} root(start t:state 64 F)v p s f args:evaluate(root,start)=(Some(Return v),t) ->reached root start p s ->YN p f args ->clock t<clock s.
Proof.
intros Run R Here.
assert(Abort:forall x,x=TimeOut \/x=Error ->fst(evaluate(p,s))<>Some x).
{ intros x X Tc;pose proof(YdMZ _ _ _ _ _ X R Tc)as Root;rewrite Run in Root;cbn[fst]in Root;destruct X as[->| ->];discriminate Root. }
destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->].
- destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args;reflexivity. }
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:Look.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look;reflexivity. }
destruct(N.eq_dec(clock s)0)as[Z|Nz].
+exfalso;refine(Abort TimeOut(or_introl eq_refl)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look,Z;reflexivity.
+assert(E:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(Yxf _ _ _ _(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ E)))as Le.
rewrite Run in Le;change(clock t<=clock s-1)in Le;lia.
- destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:Args.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args;reflexivity. }
destruct(lookup_code(code s)f vs)as[[body[ls rt]]|]eqn:Look.
2:{ exfalso;refine(Abort Error(or_intror eq_refl)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look;reflexivity. }
destruct(N.eq_dec(clock s)0)as[Z|Nz].
+exfalso;refine(Abort TimeOut(or_introl eq_refl)_);rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look,Z;reflexivity.
+assert(E:QJ.entry_call s f args body ls rt)by(exists vs;auto).
pose proof(Yxf _ _ _ _(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ E)))as Le.
rewrite Run in Le;change(clock t<=clock s-1)in Le;lia.
Qed.
End QKy.
Module QKU.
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
Import Qhx Qc7 QaP Qeg Qbb Qbv Qgv Qaq QJ Qab Qoz QhQ QG QIy QK9 QKL.
Import QT QN QU Qa1 Qam Qax Qj4 QaA QbL Qet QdF QfD QcG QZ Qbd. Import Quw QLv QBC QKy.
Open Scope N_scope. Local Opaque evaluate Yi. Import Qwv. Import QsC QaO. Import Qs0 Qa2 Qhh QQ Qca Qm8 Qc5 Qd5 Qag Qck Qaj. Import QJ Qaf Qcs QDT Qzs. Import QY QbA Qao Qd2 Qr0 QrI Qus QCr QGW QbK Qav QDy QHX QGX QIj QgM QHa Qcl QyH QdF QcV ProtectedGlobal QD8 QaA QCC QfO QHY QJJ Qj0 Qaq Qvw Ql7 Qv2 Qch QmR Qo6 QcQ Qow Qw4 Qac QKa LowCells QKl QKm QJK Qar QJQ QCl Qjv Qbu Qp4 QlV QJe QIy Qbv.
Import QKE.
Import Parameters.
Open Scope N_scope.
  Definition YdMc {F}(pc:prog 64)(e:state 64 F)(a:word 64):=YdM8 pc e/\low_w pc e a/\ (forall base oev ocont p s args pc' ls sh rec ev,reached pc e p s ->YN p(strlit "start_child")args ->entry_call s(strlit "start_child")args pc' ls sh ->Yxb s base oev ocont rec ev ->Yeq(w2n rec)(globals s) ->forall c v m,YdL3 s rec c v m ->YdL4(set_locals ls(dec_clock s))m v).
Lemma YdMd {F}(en st:state 64 F)p f args pc ls sh:top_reached Ybe en p st ->YN p f args ->QJ.entry_call st f args pc ls sh ->reached Ybe en pc(set_locals ls(dec_clock st)).
Proof.
intros R Here Entry;eapply reached_child;[exact(YdK5 R)|];destruct p;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];first[exact(called_run _ _ _ _ _ _ _ Entry)|exact(bound_run _ _ _ _ _ _ _ _ _ Entry)].
Qed.
  End QKU.
Module QNb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import panLang.
Import QQ QT QJ.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Import ProtectedGlobal.
Import QaM QvB QlJ QG QcT QkC QY QiP QBV Qtb QzD QfT.
Import FrameIterationWork Qa4.
Import QBy Qai Qci Qav QIy Qaq QQ Qar.
Import Parameters.
Open Scope N_scope.
  Definition start_call(p:prog 64):bool:=match p with|panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "start_child")|_=>false end.
Example start_call_tables:forallb(YaF start_call YmW)(functions guestAst)=true/\ forallb(YaF start_call YjX)(functions guestAst)=true/\excludes_site start_call YjX YgB=true/\ start_call QG.entry_call=false/\start_call(Seq YgB YoO)=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdMe {F}(start e:state 64 F)pc L p s args:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start L ->YA QG.entry_call start L ->reached QG.entry_call start pc e ->reached pc e p s ->YN p(strlit "start_child")args ->L<=clock s ->exists hp fp sp,YaI s hp fp sp/\YbA hp fp sp.
Proof.
intros M B U P Root Path Here Low.
destruct start_call_tables as(T1&T2&T3&T4&T5).
assert(Obs:start_call p=true).
{ destruct p;cbn[YN]in Here;try contradiction;destruct Here as[->_];cbn[start_call];apply bool_decide_spec;reflexivity. }
exact(Yli start_call start s p L T1 T2 T4 T5 T3 ltac:(intro tag;destruct tag;vm_compute;reflexivity)ltac:(intros tag tail;destruct tag;reflexivity)M B U P Obs(reached_trans _ _ _ _ _ _ Root Path)Low).
Qed.
End QNb.
Module QLh.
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
Import Qhx Qag Qc7 QaP QQ Qeg Qbb Qbv Qac Qai Qgv Qaq QJ Qab Qoz QhQ QY QG QIy QK9 QKL.
Import QT QN QU Qa1 Qam Qax Qj4 QaA QbL Qet QdF QfD QcG QZ Qbd. Import Quw QLv.
Open Scope N_scope. Local Opaque evaluate Yi. Import Qwv. Import QsC QaO. Import Qs0 Qa2 Qhh QQ Qca Qm8 Qc5 Qd5 Qag Qck Qaj. Import QJ Qaf Qcs QDT Qzs. Import QY QbA Qao Qd2 Qr0 QrI Qus QCr QGW QbK Qav QDy QHX QGX QIj QgM QHa Qcl QyH QdF QcV ProtectedGlobal QD8 QaA QCC QfO QHY QJJ Qj0 Qaq Qvw Ql7 Qv2 Qch QmR Qo6 QcQ Qow Qw4 Qac QKa LowCells QKl QKm QJK Qar QJQ QCl Qjv Qbu Qp4 QlV QJe QIy Qbv.
Import QKE.
Import Parameters.
Import QjV.
Import QKU QDW QKy QNb Qag.
Open Scope N_scope.
  Definition YdMf(f:funname):bool:=negb(bool_decide(f=strlit "evm_init")) &&negb(bool_decide(f=strlit "main")).
Example empty_kept:List.forallb(Qag.entry_ok(strlit "evm_empty")YdMf)(functions guestAst)=true/\ Qag.keeps_key(strlit "evm_empty")YdMf(Yh guestFn_process_message)=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition YdMg {F}(pc:prog 64)(e:state 64 F)(a:word 64):=YdM8 pc e/\low_w pc e a.
Lemma YdMh {F}(start en ret:state 64 F)out lower mw ptr p st args pc ls sh cell:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start Ybe en ->lower<=clock ret ->evaluate(Ybe,en)=(Some(panSem.Return(ValWord out)),ret) ->Ya en(strlit "msg")mw ->YpJ en mw ->Yl en mw 24=panSem.Word ptr ->YdMP en mw ->top_reached Ybe en p st ->YN p(strlit "process_message")args ->QJ.entry_call st(strlit "process_message")args pc ls sh ->YdMg pc(set_locals ls(dec_clock st))cell ->YdMc pc(set_locals ls(dec_clock st))cell.
Proof.
intros M B Prior Saved Enter Time Run Msg Region Cell Fields R Here Entry(Rm&Rl).
pose proof(path_mapped _ _ _ _ M Enter)as Me.
split;[exact Rm|split;[exact Rl|]].
intros base oev ocont p' s args' pc' ls' sh' rec ev Path Here' Entry' Placed Order c v m La.
destruct(YdMQ en st mw ptr p args pc ls sh Me Msg Region Cell Fields R Here Entry)as(Pc&Ready&_).
destruct Ready as(Map&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Ew).
assert(Ce:code(set_locals ls(dec_clock st))=Yi)by exact(proj1 Map).
pose proof(reached_trans _ _ _ _ _ _(YdMd en st p _ args pc ls sh R Here Entry)Path)as Rw.
split;[exact(path_mapped _ _ _ _ Map Path)|split].
- destruct Ew as(w&Gw);exists w.
destruct empty_kept as(Ek&Kp).
rewrite<-Pc in Kp.
pose proof(proj2(Yai(strlit "evm_empty")YdMf Ek pc _ p' s Ce Kp Path))as G.
change(FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord w));rewrite G;exact Gw.
- pose proof(YdMb _ _ _ _ _ _ _ _ Run Rw Here')as Strict.
destruct(YdMe start(set_locals ls(dec_clock st))pc(lower+1)p' s args' M B Prior Saved(reached_trans _ _ _ _ _ _ Enter(YdMd en st p _ args pc ls sh R Here Entry))Path Here' ltac:(lia))as(hp&fp&sp& (_&Fp&_) &Ord).
destruct La as(_&_&_&_&_&Fv&_);rewrite Fp in Fv;injection Fv as ->.
unfold YbA in Ord;lia.
Qed.
End QLh.
Module Qaed.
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
Import QT Qj4 QbL.
Open Scope N_scope.
Import QsC QJ QDT Qao Qw4 Qow Qr0 QDy QHa.
Import Parameters.
Import alignment.
Import LowCells.
Import list.
Import alist.
Import Quw.
Open Scope N_scope.
  Section Layer.
Context {F:Type}(W0 W:funname->bool).
End Layer.
End Qaed.
Module Qaee.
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
Import Qhx Qc7 QaP Qeg Qbb Qgv QJ Qab Qoz QhQ QIy QK9 QKL.
Import QT QN QU Qa1 Qam Qax Qj4 QaA QbL Qet QdF QfD QcG QZ Qbd. Open Scope N_scope. Local Opaque evaluate Yi. Import Qwv. Import QsC QaO. Import Qs0 Qa2 Qhh QQ Qca Qm8 Qc5 Qd5 Qag Qck Qaj. Import QJ Qaf Qcs QDT Qzs. Import QY QbA Qao Qd2 Qr0 QrI Qus QCr QGW QbK Qav QDy QHX QGX QIj QgM QHa Qcl QyH QdF QcV ProtectedGlobal QD8 QaA QCC QfO QHY QJJ Qj0 Qaq Qvw Ql7 Qv2 Qch QmR Qo6 QcQ Qow Qw4 Qac QKa LowCells QKl QKm QJK Qar QJQ QCl Qjv Qbu Qp4 QlV QJe QIy Qbv.
Import Parameters.
Import QKy Quw Qaea QMd QLv.
Open Scope N_scope.
  Definition w2(f:funname):bool:=YdKU f||YdKd f.
  End Qaee.
Module Q6v.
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
Import QT QU QaN QN Qbb Qt7 Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Import Qcs Qrl QJ Qbp.
Import QaCm.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem YdMi {F} d p:copy_block d p ->forall(s:state 64 F)dst x size addr,Ya s(strlit "dst")dst ->Ya s(strlit "i")(n2w x) ->x+d<=size ->w2n dst+size<=dimword 64 -> (w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->YNj addr p s.
Proof.
induction 1;intros s dst x size addr D X Bound Fit Beyond.
- apply Y2C;[exact Logic.I|intros q t Step;inversion Step].
- pose proof(YaXN s dst x k D X)as A.
assert(Inside:w2n dst<=w2n(dst+n2w(x+k))%w<w2n dst+size)by(rewrite Yo by lia;lia).
apply Y8V.
+apply Y2C;[|destruct byte;intros q t Step;inversion Step].
destruct byte;cbn[copy_store Ybek].
*intros v V;rewrite A in V;injection V as<-;intro Eq;apply(f_equal w2n)in Eq;unfold byte_align in Eq;rewrite w2n_align in Eq;change(w2n addr=w2n(dst+n2w(x+k))%w/8*8)in Eq;lia.
*intros v val V Read;rewrite A in V;injection V as<-.
cbn[eval]in Read;destruct(eval s src)as[[[from]|fs|ty fs]|];try discriminate Read.
unfold mem_load in Read;cbn[mem_load_f]in Read;destruct(classical_dec _)in Read;try discriminate Read.
destruct(is_wf_shape(structs s)One)in Read;try discriminate Read;injection Read as<-.
split;[intro Eq;apply(f_equal w2n)in Eq;lia|exact Logic.I].
+intros u Put;assert(L:locals u=locals s).
{ destruct byte;[exact(proj1(YF4 _ _ _ _ _ _ _ A Inside Put))|exact(proj1(Ybm _ _ _ _ Put))]. }
apply(IHcopy_block u dst x size addr);try assumption;unfold Ya;rewrite L;assumption.
Qed.
Definition YdMj {F} dst size addr p:= @copy_prefix F dst size p/\ forall s:state 64 F,Y7w s dst size ->YNj addr p s.
Lemma YdMk {F} dst size addr full d p:copy_block d p ->store_body p=true ->counter_effect(strlit "i")p=Some d ->counter_effect(strlit "dst")p=Some 0 ->counter_effect(strlit "n")p=Some 0 ->0<d ->(full=false ->d=1) ->size+d<dimword 64 ->w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) -> @YdMj F dst size addr(While(chunk_guard(strlit "i")(strlit "n")d full)p).
Proof.
intros Shape Ordinary Step Out Len Pos Unit Fits Room Beyond;split.
{ split;[apply YaXS,Ordinary|exact(YaXQ dst size full d p Shape Ordinary Step Out Len Pos Unit Fits Room)]. }
intros s(x&Bound&Cur&D);remember(size-x)as rem;revert x Heqrem s Bound Cur D.
induction rem as[rem IH]using(well_founded_induction N.lt_wf_0);intros x ->s Bound Cur D q t At.
destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(a&u&Edge&More)];[exact Logic.I|].
pose proof(Y1b s _ _ d full x size Cur Bound Fits Unit)as Guard.
assert(Go:forall w,eval s(chunk_guard(strlit "i")(strlit "n")d full)=Some(ValWord w) ->w<>n2w 0 ->x+d<=size).
{ intros w E NZ;rewrite Guard in E;destruct(N.leb_spec(x+d)size);[assumption|injection E as<-;contradiction]. }
inversion Edge;subst.
- eapply(YdMi d _ Shape(dec_clock s)dst x size addr D(proj1 Cur));try eassumption;eapply Go;eassumption.
- match goal with B:evaluate(p,dec_clock s)=(?r,?mid),A:?r=None \/ ?r=Some Continue|- _=>assert(Done:evaluate(p,dec_clock s)=(None,mid))by(destruct A as[->| ->];[exact B|pose proof(Ya3c p(dec_clock s)Ordinary)as Bad;rewrite B in Bad;contradiction])end.
assert(Next:x+d<=size)by(eapply Go;eassumption).
destruct Cur as(I&Narg).
pose proof(Yp0 _ _ _ Step(dec_clock s)_ I)as NI;rewrite Done in NI;cbn[Yvx]in NI;rewrite word_add_n2w in NI.
pose proof(Yp0 _ _ _ Out(dec_clock s)_ D)as ND;rewrite Done in ND;cbn[Yvx]in ND;rewrite(proj1 WORD_ADD_0)in ND.
pose proof(Yp0 _ _ _ Len(dec_clock s)_ Narg)as NN;rewrite Done in NN;cbn[Yvx]in NN;rewrite(proj1 WORD_ADD_0)in NN.
exact(IH(size-(x+d))ltac:(lia) (x+d)eq_refl u Next(conj NI NN)ND _ _ More).
Qed.
Lemma YdMl {F} dst size addr p q:@YdMj F dst size addr p -> @YdMj F dst size addr q -> @YdMj F dst size addr(Seq p q).
Proof.
intros(P&L)(Q&R);split;[exact(YaXT _ _ _ _ P Q)|].
intros s Cur;apply Y8V;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))].
Qed.
Lemma YdMm {F} dst size addr g p:@YdMj F dst size addr p -> @YdMj F dst size addr(If g p Skip).
Proof.
intros(P&S);split;[exact(YaXU _ _ _ _ P)|].
intros s Cur;apply Ybem;[exact(S s Cur)|apply Y2C;[exact Logic.I|intros q t E;inversion E]].
Qed.
Lemma YdMn {F} dst size addr p q:@YdMj F dst size addr p -> (forall s:state 64 F,Y7w s dst size ->YNj addr q s) ->forall s:state 64 F,Y7w s dst size ->YNj addr(Seq p q)s.
Proof. intros(P&L)R s Cur;apply Y8V;[exact(L s Cur)|intros u E;exact(R u(proj1(proj2 P s u Cur E)))]. Qed.
Theorem YdMo {F}(s:state 64 F)dst size addr:Ya s(strlit "dst")dst ->Ya s(strlit "n")(n2w size) ->size+32<dimword 64 ->w2n dst+size<=dimword 64 ->(w2n addr+8<=w2n dst \/w2n dst+size<=w2n addr) ->Yft(Yh guestFn_memcpy)s addr.
Proof.
intros D Nw Fits Room Beyond.
apply Ybel;intros q t At;destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(p&u&Edge&More)];[exact Logic.I|].
lazymatch type of Edge with child_run ?body _ _ _=>change body with(Y6F(strlit "i")(strlit "n")YCz)in Edge end.
unfold Y6F in Edge;inversion Edge;subst.
match goal with H:eval s(Const _)=Some _|- _=>injection H as<- end.
set(en:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
assert(C:Y7w en dst size)by(exists 0;split;[lia|];unfold cursor,en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
lazymatch type of More with reached ?cmd en _ _=>enough(Safe:forall st:state 64 F,Y7w st dst size ->YNj addr cmd st)by exact(Safe en C q t More)end.
apply(YdMn dst size addr).
2:{ apply YdMn;[|apply YdMn;[|intros st _;apply Y2C;[exact Logic.I|intros q0 t0 E;inversion E]]].
all:first[apply(YdMk dst size addr true 8)|apply(YdMk dst size addr false 1)]; [cbv beta iota zeta delta[byte_block word_block wide_block last_byte YCz Y6u guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate||reflexivity|lia|exact Room|exact Beyond]. }
apply YdMm,YdMl.
all:first[apply(YdMk dst size addr true 32)|apply(YdMk dst size addr true 8)]; [cbv beta iota zeta delta[byte_block word_block wide_block last_byte YCz Y6u guestFn_memcpy body];check_copy_block|reflexivity|reflexivity|reflexivity|reflexivity|lia|discriminate|lia|exact Room|exact Beyond].
Qed.
End Q6v.
Module Qut.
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
Import Qhx Qc7 QaP Qeg Qbb Qgv QJ Qab Qoz QhQ QG QIy QK9 Qcs QKL.
Import QT QN QU Qa1 Qam Qax Qj4 QaA QbL Qet QdF QfD QcG QZ Qbd. Open Scope N_scope. Local Opaque evaluate Yi. Import Qwv. Import QsC QaO. Import Qs0 Qa2 Qhh QQ Qca Qm8 Qc5 Qd5 Qag Qck Qaj. Import QJ Qaf Qcs QDT Qzs. Import QY QbA Qao Qd2 Qr0 QrI Qus QCr QGW QbK Qav QDy QHX QGX QIj QgM QHa Qcl QyH QdF QcV ProtectedGlobal QD8 QaA QCC QfO QHY QJJ Qj0 Qaq Qvw Ql7 Qv2 Qch QmR Qo6 QcQ Qow Qw4 Qac QKa LowCells QKl QKm QJK Qar QJQ QCl Qjv Qbu Qp4 QlV QJe QIy Qbv.
Import Parameters.
Import QKy Quw QLv Qaee Q6v QMi QbL.
Import list.
Import alist.
Open Scope N_scope.
  Definition YdMp(f:funname):bool:=bool_decide(f=strlit "memcpy").
Lemma YdMq:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)).
Proof. vm_compute;reflexivity. Qed.
Definition YdMr {F}(s:state 64 F)(args:list(exp 64))(a:word 64):=forall d src n,extra.OPT_MMAP(eval s)args=Some[ValWord d;ValWord src;ValWord n] ->w2n n+32<dimword 64/\w2n d+w2n n<=dimword 64/\(w2n a+8<=w2n d \/w2n d+w2n n<=w2n a).
Lemma YdMs {F}(s:state 64 F)args q ls rt a:code s=Yi ->entry_call s(strlit "memcpy")args q ls rt ->YdMr s args a ->Yft q(set_locals ls(dec_clock s))a.
Proof.
intros C(vs&A&L&_)Ok.
unfold lookup_code in L;rewrite C,YdMq in L.
destruct(_&&_)%bool eqn:B in L;[|discriminate L];injection L as<- <- _.
apply Bool.andb_true_iff in B as(_&B);apply bool_decide_spec in B;cbn[List.map]in B.
destruct(YdKO _ _ _ _ B)as(y0&r0& -> &S0&B0);destruct(YdKO _ _ _ _ B0)as(y1&r1& -> &S1&B1).
destruct(YdKO _ _ _ _ B1)as(y2&r2& -> &S2&B2);rewrite(YdKP _ _ B2)in A.
cbn[snd]in S0,S1,S2;destruct(YfD y0(eq_sym S0))as(d& ->);destruct(YfD y1(eq_sym S1))as(sr& ->);destruct(YfD y2(eq_sym S2))as(n& ->).
destruct(Ok d sr n A)as(Fit&Room&Sep).
apply(YdMo _ d(w2n n)a);[| |exact Fit|exact Room|exact Sep];unfold Ya;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;cbn;[reflexivity|rewrite n2w_w2n;reflexivity].
Qed.
Definition w3(f:funname):bool:=w2 f||YdMp f.
  End Qut.
Module Qwp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qaa Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qcs.
Import Qaa Qaq.
Import QcQ Qa6 RunInvCont Qws.
Import QpC SiteEm Qvq Qwl QiP Qav PlacedSites Qr0 HandlerFam3 Quw Qi7 CoreSites2 QvR Qp8 Qus QrI Qow CoreSites3 Qbb QvZ QaU.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YdMt(ev rec a:word 64):YH ev ->w2n rec+104<=w2n ev ->hcell ev a ->w2n rec+8<=w2n a.
Proof.
intros Fr B Ha;destruct(YdIh ev a Ha)as(j& -> &J);pose proof(off_le ev Fr j ltac:(lia))as L.
destruct(YtQ ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma two_word_entry {F}(x:state 64 F)f args p ls rt b(pv v:panSem.v 64):code x=Yi ->FLOOKUP Yi f=Some([(strlit "p",One);(strlit "v",One)],(b,One)) ->entry_call x f args p ls rt ->extra.OPT_MMAP(eval x)args=Some[pv;v] ->p=b/\FLOOKUP ls(strlit "p")=Some pv.
Proof.
intros C D(vs&A' &L&_)A;rewrite A in A';injection A' as<-.
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
split;[reflexivity|cbn[ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.
  Section CoreSites5.
Context {F:Type}(root:prog 64)(start:state 64 F)(ev rec:word 64).
Hypothesis M:mapped start.
Hypothesis Dr:decls_good Ypa root=true.
Hypothesis Dd:decls_good YdG3 root=true.
Hypothesis Gs:Ys9 Ypa start.
Hypothesis Gd:Ys9 YdG3 start.
Hypothesis Es:YMx start.
Hypothesis Fr:YH ev.
Hypothesis RawRes:forall de dv(s:state 64 F)dst v,reached root start(panLang.Store de dv)s ->Yj6 de=None ->pcore ev rec s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->forall a,hcell ev a ->misses_words a dst(flatten v).
Hypothesis ByteRes:forall de dv(s:state 64 F)dst,reached root start(StoreByte de dv)s ->pcore ev rec s ->eval s de=Some(ValWord dst) ->forall a,hcell ev a ->a<>byte_align dst.
Hypothesis Brec:w2n rec+104<=w2n ev.
Hypothesis X:excludes_site YRC YdIX root=true.
Hypothesis SO:forall site f args(x:state 64 F),bnd4 f=true ->YN site f args ->reached root start site x ->Yeq(w2n rec)(globals x).
Hypothesis HeapKeep:forall site f args(x:state 64 F)p ls rt o z,hk4 f=true ->YN site f args ->reached root start site x ->pcore ev rec x ->entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,z) ->Yah o ->forall a,hcell ev a ->memory z a=memory x a.
End CoreSites5.
End Qwp.
Module Qv3.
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
Import Qa6 RunInvCont.
Import QpC SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw Qi7 CoreSites2 Qow CoreSites3 Qbb Qad Qax Qbw.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Theorem YdMu {F}(x z:state 64 F)args b ls rt(nv:word 64)v:code x=Yi ->entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] -> (exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart) ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p/\w2n p+w2n nv<=scratchStart.
Proof.
intros C(vs&A' &L&_)A(hp&Hp&Hle)E;rewrite A in A';injection A' as<-.
rewrite C in L;destruct(Yeb _ _ _ _ _ _ _ _ Yez L)as(m&Eq&Arg& ->).
injection Eq as<-.
assert(Ce:code(set_locals ls(dec_clock x))=Yi)by exact C.
destruct(YdX(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p&Hp' &Room&Upper& -> &_&_).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as<-.
exists hp;split;[reflexivity|].
change(w2n Yy)with 2952790016 in*;change scratchStart with 2952790016 in*;specialize(Room Hle);lia.
Qed.
  End Qv3.
Module SiteTracker.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qb9 Qa2 QbA Qbd Qeo QkW QaP Qao Qaa QZ QaG QlI Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QaC Qdl Qbs QQ ProtectedGlobal Qcs Qae QY.
Import Qds Qhy Qam QmL QmY QdM QZ Qaa Qjh Qff QfX Qak QbD Qaq Qbj Qa9 Qac Qh0 Qft Qaf QeU Qf6 QbK QaF Qn4 Qaz Qap Qbn Qaj Qmn Qej.
Import Qbc Qxh QgP Qe7 QlM Qnb QmZ Qb9 QbA Qa2 Qk1 Qmr Qty QcQ Qa6 Qc2 Qbm Qxd RunInvCont QqB Qv7 Qwa Qwd Qxl QiH QvK Qws.
Import QpC SiteEm Qvq Qwl Qv0 QiP Ql7 QmR Qo6 Qav Qd2 Qwm PlacedSites Qmi Qr0 HandlerFam3 Quw Qwb Qi7 Qag Qvg CoreSites2 QvR Qwh Qp8 Qus QrI Qow CoreSites3 Qhm Qbb QgS QvZ QvX QfO QaU Qwp Qad Qar Qax Qbw Qv3 QcV QbH Qut.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Inductive lchild {F}:prog 64 ->state 64 F ->prog 64 ->state 64 F ->Prop:= |l_dec x sh e p s val:eval s e=Some val ->sh=shape_of val ->lchild(Dec x sh e p)s p(set_var x val s) |l_seql p q s:lchild(Seq p q)s p s|l_seqr p q s u:evaluate(p,s)=(None,u) ->lchild(Seq p q)s q u|l_branch g p q s w:eval s g=Some(ValWord w) ->lchild(If g p q)s(if negb(bool_decide(w=n2w 0))then p else q)s|l_wbody g p s w:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->lchild(While g p)s p(dec_clock s) |l_wnext g p s w r u:eval s g=Some(ValWord w) ->w<>n2w 0 ->clock s<>0 ->evaluate(p,dec_clock s)=(r,u) ->(r=None \/r=Some Continue) ->lchild(While g p)s(While g p)u|l_handler dst tag key h f args s body ls rt exn u sh:entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(Exception tag exn),u) ->FLOOKUP(eshapes s)tag=Some sh ->shape_of exn=sh ->is_valid_value s Local key exn=true ->lchild(panLang.Call(Some(dst,Some(tag,(key,h))))f args)s h(set_var key exn(set_locals(locals s)u)) |l_cont key sh f args q s body ls rt val u:entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),u) ->shape_of val=sh ->shape_of val=rt ->lchild(DecCall key sh f args q)s q(set_var key val(set_locals(locals s)u)).
Lemma Ytz {F} p(s:state 64 F)q u:lchild p s q u ->child_run p s q u.
Proof. destruct 1;econstructor;eassumption. Qed.
Lemma YdMv {F} p(s:state 64 F)q u:child_run p s q u ->lchild p s q u \/exists f args ls rt,YN p f args/\entry_call s f args q ls rt/\u=set_locals ls(dec_clock s).
Proof.
destruct 1;try(left;econstructor;eassumption).
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
- right;exists f,args,ls,rt;split;[split;reflexivity|split;[exact H|reflexivity]].
Qed.
Inductive lreach {F}(root:prog 64)(start:state 64 F):prog 64 ->state 64 F ->Prop:= |lr0:lreach root start root start|lrs p s q u:lreach root start p s ->lchild p s q u ->lreach root start q u.
Lemma Yaa {F} root(start:state 64 F)q u:lreach root start q u ->reached root start q u.
Proof. induction 1 as[|p s q u R IH L];[apply reached_root|exact(reached_child _ _ _ _ _ _ IH(Ytz _ _ _ _ L))]. Qed.
  Theorem YPj {F} root(start:state 64 F)q u:reached root start q u ->lreach root start q u \/exists p s f args b ls rt,reached root start p s/\YN p f args/\entry_call s f args b ls rt/\ lreach b(set_locals ls(dec_clock s))q u.
Proof.
induction 1 as[|p s q u R IH Edge].
- left;apply lr0.
- destruct(YdMv p s q u Edge)as[L|(f&args&ls&rt&Here&En& ->)].
+destruct IH as[A|(p0&s0&f&args&b&ls&rt&R0&H0&E0&A)];[left;exact(lrs _ _ _ _ _ _ A L)|].
right;exists p0,s0,f,args,b,ls,rt;repeat split;try assumption;exact(lrs _ _ _ _ _ _ A L).
+right;exists p,s,f,args,q,ls,rt;repeat split;try assumption;apply lr0.
Qed.
Lemma Ydb {F} root(start:state 64 F)q u:code start=Yi ->lreach root start q u ->code u=Yi.
Proof. intros C R;exact(YJ _ _ C _ _(Yaa _ _ _ _ R)). Qed.
  Definition kl(pr:varname->bool)(env:list(varname*varname)):=filter(fun e=>pr(fst e)&&pr(snd e))env.
Definition neqv(y:varname)(k:varname):bool:=negb(bool_decide(k=y)).
Definition pmem(x n:varname)(env:list(varname*varname)):bool:=existsb(fun e=>bool_decide(fst e=x)&&bool_decide(snd e=n))env.
Definition YdMw(env:list(varname*varname))(f:funname)(args:list(exp 64)):bool:=if bool_decide(f=strlit "memcpy")then match args with[Var Local x;_;Var Local n]=>pmem x n env|_=>true end else true.
Definition envdc(y:varname)(f:funname)(args:list(exp 64))(env:list(varname*varname)):=let e':=kl(neqv y)env in if bool_decide(f=strlit "alloc")then match args with[Var Local n]=>if bool_decide(n=y)then e' else(y,n)::e' |_=>e' end else e'.
Fixpoint ab(env:list(varname*varname))(p:prog 64):bool:=match p with|Seq a b=>ab env a&&ab(kl(fun k=>keeps_local k a)env)b|If _ a b=>ab env a&&ab env b|While _ b=>ab(kl(fun k=>keeps_local k b)env)b|Dec y _ _ b=>ab(kl(neqv y)env)b|DecCall y _ f args b=>YdMw env f args&&ab(envdc y f args env)b|panLang.Call o f args=>YdMw env f args&&match o with Some(_,Some(_,(key,h)))=>ab(kl(neqv key)env)h|_=>true end|_=>true end.
Section Tracker.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma Ys1 y k:neqv y k=true ->y<>k.
Proof. unfold neqv;intros H E;subst;rewrite(proj2(bool_decide_spec _)eq_refl)in H;discriminate H. Qed.
End Tracker.
End SiteTracker.
Module QeL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QZ Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaq.
Import RunInvCont.
Import QpC SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 CoreSites3 Qbb QvZ QcV SiteTracker Qam Qe7 Qbc Qi7 Qak QuY Qj4 Qc2 Qbm Qow Qa6.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma lreach_first {F} p(s:state 64 F)q u:lreach p s q u ->(q=p/\u=s) \/exists r w,lchild p s r w/\lreach r w q u.
Proof.
induction 1 as[|p0 s0 q u R IH L];[left;auto|].
destruct IH as[(-> & ->)|(r&w&L0&R0)];right;[exists q,u;split;[exact L|apply lr0]|exists r,w;split;[exact L0|exact(lrs _ _ _ _ _ _ R0 L)]].
Qed.
Lemma Yl9 {F} k sh f args tl(s:state 64 F)q u:lreach(DecCall k sh f args tl)s q u -> (q=DecCall k sh f args tl/\u=s) \/exists body ls rt val z,entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\shape_of val=sh/\lreach tl(set_var k val(set_locals(locals s)z))q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
inversion L;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;[reflexivity|eassumption]]].
Qed.
Lemma lreach_seq {F} a b(s:state 64 F)q u:lreach(Seq a b)s q u -> (q=Seq a b/\u=s) \/lreach a s q u \/exists w,evaluate(a,s)=(None,w) /\lreach b w q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
inversion L;subst;[left;exact R'|right;exists w;split;assumption].
Qed.
Lemma YdMx {F} g a b(s:state 64 F)q u:lreach(If g a b)s q u -> (q=If g a b/\u=s) \/exists w,eval s g=Some(ValWord w) /\lreach(if negb(bool_decide(w=n2w 0))then a else b)s q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
inversion L;subst;exists w0;split;assumption.
Qed.
Lemma lreach_plain {F} o f args(s:state 64 F)q u:lreach(panLang.Call(Some(o,None))f args)s q u ->q=panLang.Call(Some(o,None))f args.
Proof. intro R;destruct(lreach_first _ _ _ _ R)as[(E&_)|(r&w&L&_)];[exact E|inversion L]. Qed.
Lemma YFz {F} o f args(s:state 64 F)q u:lreach(panLang.Call(Some(o,None))f args)s q u ->q=panLang.Call(Some(o,None))f args/\u=s.
Proof. intro R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&_)];[exact E|inversion L]. Qed.
Lemma YJp {F} p(s:state 64 F)q u:(forall r w,~lchild p s r w) ->lreach p s q u ->q=p.
Proof. intros N R;destruct(lreach_first _ _ _ _ R)as[(E&_)|(r&w&L&_)];[exact E|destruct(N r w L)]. Qed.
  Lemma YAm {F}(s z:state 64 F)f args body ls rt r:arithmetic_reader 5 f=true ->code s=Yi ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->memory z=memory s/\globals z=globals s.
Proof.
intros Rd C(vs&_&L&_)E;rewrite C in L.
pose proof(Yb3 5 f Rd vs body ls rt L(set_locals ls(dec_clock s))z r C E)as MG.
exact(conj(f_equal fst MG)(f_equal snd MG)).
Qed.
Lemma YdMy {F}(s z:state 64 F)(ev sp:word 64)body ls rt v:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 16=panSem.Word sp ->entry_call s(strlit "stack_pop")[]body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->globals z=globals s/\(forall a,a<>(ev+n2w 16)%w ->memory z a=memory s a) /\Yl z ev 16=panSem.Word(sp-n2w 1)%w.
Proof.
intros M Fr Ev S En E.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(_vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)D Look)as ->.
assert(Me:mapped(set_locals ls(dec_clock s)))by exact M.
assert(Read:eval(set_locals ls(dec_clock s))(Ybb(strlit "ev")16)=Some(ValWord sp)).
{ apply(Ye4 _ ev 16 sp Ev);[apply(Ycn _ ev 16 Me Fr);[lia|reflexivity]|exact S]. }
destruct(YFQ(set_locals ls(dec_clock s))z ev sp v Ev Read E)as(G&S16&Rest);exact(conj G(conj Rest S16)).
Qed.
Lemma Ykq {F}(s z:state 64 F)k v x:x<>k ->FLOOKUP(locals(set_var k v(set_locals(locals s)z)))x=FLOOKUP(locals s)x.
Proof. intro N;rewrite Yhf by(intro E;exact(N(eq_sym E)));reflexivity. Qed.
Lemma YqC {F}(s z:state 64 F)k v:FLOOKUP(locals(set_var k v(set_locals(locals s)z)))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]. Qed.
Lemma Yoy {F}(s:state 64 F)f args body ls rt params b0 r0 vs:code s=Yi ->FLOOKUP Yi f=Some(params,(b0,r0)) ->entry_call s f args body ls rt ->extra.OPT_MMAP(eval s)args=Some vs ->body=b0/\ls=FEMPTY|++ZIP(List.map fst params,vs).
Proof.
intros C D(vs' &A&L&_)A';rewrite A' in A;injection A as<-.
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L;intros;subst;auto|discriminate L].
Qed.
Lemma YdMz {F} g x e(s t:state 64 F):evaluate(If g(Raise x e)panLang.Skip,s)=(None,t) ->t=s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s g)as[[[w]| |]|];try(intro E;injection E as E _;discriminate E).
destruct(negb _);rewrite evaluate_eqn;cbn[evaluate_body];[|intro E;injection E;intros;subst;reflexivity].
destruct(FLOOKUP _ _),(eval s e);try(intro E;injection E as E _;discriminate E);destruct(_&&_)%bool;intro E;injection E as E _;discriminate E.
Qed.
Ltac notsite Here:=cbn[YN]in Here;first[(let Hf:=fresh in destruct Here as[Hf _];discriminate Hf)|exact(False_ind _ Here)].
Section RdcWalk.
Context {F:Type}(e:state 64 F)(ev mem cur cap:word 64).
Definition Wst(g:fmap mlstring(panSem.v 64))(s:state 64 F):=code s=Yi/\mapped s/\globals s=g/\ Yl s ev 24=panSem.Word mem/\Yl s ev 32=panSem.Word cur/\Yl s ev 40=panSem.Word cap.
Lemma W_reader g(s:state 64 F)f args b ls rt k v z:Wst g s ->arithmetic_reader 5 f=true ->entry_call s f args b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Wst g(set_var k v(set_locals(locals s)z)) /\memory z=memory s.
Proof.
intros(C&M&G&C24&C32&C40)Rd En E;destruct(YAm s z f args b ls rt _ Rd C En E)as(Mz&Gz).
split;[|exact Mz].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E);exact C|].
split;[exact(YI _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
split;[cbn[globals set_var set_locals];rewrite Gz;exact G|].
unfold Yl;cbn[memory set_var set_locals];rewrite Mz;repeat split;assumption.
Qed.
Lemma W_pop g(s:state 64 F)b ls rt k v z sp0:Wst g s ->YH ev ->FLOOKUP g(strlit "ev")=Some(ValWord ev) ->Yl s ev 16=panSem.Word sp0 ->entry_call s(strlit "stack_pop")[]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Wst g(set_var k v(set_locals(locals s)z)) /\Yl(set_var k v(set_locals(locals s)z))ev 16=panSem.Word(sp0-n2w 1)%w/\ memory z(ev+n2w 64)%w=memory s(ev+n2w 64)%w.
Proof.
intros(C&M&G&C24&C32&C40)Fr Ev S16 En E.
destruct(YdMy s z ev sp0 b ls rt v M Fr ltac:(rewrite G;exact Ev)S16 En E)as(Gz&Rest&N16).
pose proof(off_ne ev Fr)as NO.
split;[|split;[exact N16|apply Rest;apply NO;lia]].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E);exact C|].
split;[exact(YI _ _ _ _ E(M:mapped(set_locals ls(dec_clock s))))|].
split;[cbn[globals set_var set_locals];rewrite Gz;exact G|].
unfold Yl in*;cbn[memory set_var set_locals];rewrite !Rest by(apply NO;lia);repeat split;assumption.
Qed.
End RdcWalk.
Lemma mmap3 {A B}(f:A->option B)x0 x1 x2 y0 y1 y2:extra.OPT_MMAP f[x0;x1;x2]=Some[y0;y1;y2] ->f x0=Some y0/\f x1=Some y1/\f x2=Some y2.
Proof. cbn[extra.OPT_MMAP];destruct(f x0),(f x1),(f x2);intro H;try discriminate H;injection H as -> -> ->;auto. Qed.
Lemma YdN0 {F} p(s:state 64 F):match p with Raise _ _|panLang.Skip|panLang.Return _=>True|_=>False end ->forall r w,~lchild p s r w.
Proof. intros H r w L;destruct L;contradiction. Qed.
  End QeL.
Module Qaef.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import QaM.
Import Parameters.
Import QeL QJ.
    Definition YdN1(f:funname):bool:=bool_decide(f=strlit "_node_rlp_finish").
Definition YdN2(p:prog 64):bool:=match p with panLang.Call _ f _|DecCall _ _ f _ _=>YdN1 f|_=>false end.
    End Qaef.
Module Qaeg.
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
Import QT QN QU QaO QfI QQ QMN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QNk QDF.
Lemma YdN3 {F} key limit test body:framed key body=true -> @YcrK F key limit body -> @YcrK F key limit(While test body).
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
all:assert(Ku:Ya u key base)by(unfold Ya;rewrite(Ybf _ _ Fr _ _ _ H Logic.I);exact K);rewrite(IH(clock u)ltac:(lia)u eq_refl t base r(YI _ _ _ _ H M)Ku Room E a Low);exact Mem.
Qed.
Definition YdN4:=strlit "out".
Definition YdN5(p:prog 64):=match p with|Call(Some(None,None))f(Var Local k::_)=>bool_decide(k=YdN4) && (bool_decide(f=strlit "ec_double") ||bool_decide(f=strlit "ec_add_affine")) |_=>false end.
Lemma YdN6 {F}:@YcrT F(strlit "ec_add_affine").
Proof.
intros base vs body ls sh L;set(wide:=Comb[One;One;One;One]).
assert(D:FLOOKUP Yi(strlit "ec_add_affine")=Some([(pt,One);(strlit "ax",wide);(strlit "ay",wide)],(Yh guestFn_ec_add_affine,One)))by(vm_compute;reflexivity).
destruct(YcrV _ _ _ _ D _ _ _ _ L)as(-> & ->);split;[|apply Ycrc].
destruct vs as[|v[|w rest]];cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma YdN7 {F} p:YdN5 p=true ->@YcrK F YdN4 95 p.
Proof.
destruct p;cbn[YdN5];try discriminate.
destruct o as[[[dest|][handler|]]|];try discriminate.
destruct l as[|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as(K&Ok);apply bool_decide_spec in K;subst;apply YcrU.
apply Bool.orb_true_iff in Ok as[D|A];[apply bool_decide_spec in D;subst;apply YcrX;reflexivity|apply bool_decide_spec in A;subst;apply YdN6].
Qed.
Definition YdN8 p:=YdN5 p||arithmetic_body(arithmetic_function 4)p.
Lemma YdN9 {F} p:YdN8 p=true ->@YcrK F YdN4 95 p.
Proof.
intro H;apply Bool.orb_true_iff in H as[A|B];[apply YdN7,A|].
intros s t base r M K Room E a Low;exact(f_equal(fun x=>fst x a) (YTH _(@YtZ F 4)_ B _ _ _(proj1 M)E)).
Qed.
Fixpoint first_while(p:prog 64):option(prog 64):=match p with|While _ _=>Some p|Seq h t|If _ h t=>match first_while h with Some loop=>Some loop|None=>first_while t end|Dec _ _ _ t|DecCall _ _ _ _ t=>first_while t|_=>None end.
Definition YdNA:=match first_while(Yh guestFn_ec_mul2)with Some p=>p|None=>Skip end.
Theorem YdNB {F}:@YcrK F YdN4 95 YdNA.
Proof.
apply YdN3;[vm_compute;reflexivity|].
apply(YcrL YdN4 95 YdN8(arithmetic_function 4) (@YdN9 F) (@YtZ F 4)).
vm_compute;reflexivity.
Qed.
End Qaeg.
Module Qaeh.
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
Import QT QN QfI QEy QMN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QNk QDF Qaeg.
Definition YdNC f:=YcrW f|| (bool_decide(f=strlit "ec_add_affine") || (bool_decide(f=strlit "ec_to_affine") ||bool_decide(f=strlit "ec_set_infinity"))).
Theorem YdND {F} f:YdNC f=true ->@YcrT F f.
Proof.
intro H;apply Bool.orb_true_iff in H as[S|H];[apply YcrX,S|].
apply Bool.orb_true_iff in H as[A|H];[apply bool_decide_spec in A;subst;apply YdN6|].
apply Bool.orb_true_iff in H as[A|I].
- apply bool_decide_spec in A;subst;intros base vs b ls sh L.
assert(D:FLOOKUP Yi(strlit "ec_to_affine")=Some([(pt,One)],(Yh guestFn_ec_to_affine,One)))by(vm_compute;reflexivity).
destruct(YcrV _ _ _ _ D _ _ _ _ L)as(-> & ->);split;[|apply Ycrd].
destruct vs;cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
- apply bool_decide_spec in I;subst;intros base vs b ls sh L.
assert(D:FLOOKUP Yi(strlit "ec_set_infinity")=Some([(pt,One)],(Yh guestFn_ec_set_infinity,One)))by(vm_compute;reflexivity).
destruct(YcrV _ _ _ _ D _ _ _ _ L)as(-> & ->);split.
+destruct vs;cbn[list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
+intros s t ptr r M K Room E a Low;eapply(Yc1f _ _ _ _ _(or_introl eq_refl));eassumption||lia.
Qed.
Definition YdNE key(p:prog 64):=match p with|Call(Some(None,None))f(Var Local k::_)=>bool_decide(k=key) &&YdNC f|_=>false end.
Lemma YdNF {F} key p:YdNE key p=true ->@YcrK F key 95 p.
Proof.
destruct p;cbn[YdNE];try discriminate.
destruct o as[[[dest|][handler|]]|];try discriminate.
destruct l as[|x rest];try discriminate;destruct x;try discriminate;destruct v;try discriminate.
intros H;apply andb_true_iff in H as(K&Ok);apply bool_decide_spec in K;subst;apply YcrU,YdND,Ok.
Qed.
Definition YdNG key depth p:=YdNE key p||arithmetic_body(arithmetic_function depth)p.
Lemma YdNH {F} key depth p:YdNG key depth p=true ->@YcrK F key 95 p.
Proof.
intro H;apply Bool.orb_true_iff in H as[A|B];[apply YdNF,A|].
intros s t base r M K Room E a Low;exact(f_equal(fun x=>fst x a) (YTH _(@YtZ F depth)_ B _ _ _(proj1 M)E)).
Qed.
Theorem YdNI {F}:@YcrK F(strlit "out")95(Yh guestFn_secp256k1_decompress_r).
Proof.
apply(YcrL _ 95(YdNG(strlit "out")7) (arithmetic_function 7) (@YdNH F _ 7) (@YtZ F 7)).
vm_compute;reflexivity.
Qed.
End Qaeh.
Module Qx8.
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
Import QN QT.
Open Scope N_scope.
Import QaM Qak QJ.
Local Opaque evaluate Yi.
Import Q4U Qaj.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL Qsi QfI.
Fixpoint arithmetic_prefix(mark:prog 64->bool) (p:prog 64):bool:=if mark p then true else match p with|Seq a b=>arithmetic_body(arithmetic_function 4)a&&arithmetic_prefix mark b|Dec _ _ _ b=>arithmetic_prefix mark b|DecCall _ _ f _ b=>arithmetic_function 4 f&&arithmetic_prefix mark b|_=>false end.
Lemma Y9u {F} mark target(u:state 64 F)p s:caller_path mark target u p s ->arithmetic_prefix mark p=true ->code s=Yi ->Yx u=Yx s.
Proof.
induction 1;intros Check C;[reflexivity| | |].
- cbn[arithmetic_prefix]in Check;rewrite H in Check;exact(IHcaller_path Check C).
- cbn[arithmetic_prefix]in Check;rewrite H in Check;apply andb_true_iff in Check as(A&B).
exact(eq_trans(IHcaller_path B(eq_trans(evaluate_code_invariant _ _ _ _ H0)C)) (YTH _(@YtZ F 4)_ A _ _ _ C H0)).
- cbn[arithmetic_prefix]in Check;rewrite H in Check;apply andb_true_iff in Check as(A&B).
destruct H0 as(vs&Args&L&Clock);rewrite C in L.
exact(eq_trans(IHcaller_path B(eq_trans(evaluate_code_invariant _ _ _ _ H1)C)) (YtZ 4 _ A _ _ _ _ L(set_locals ls(dec_clock s))mid _ C H1)).
Qed.
Definition sender_body:=match Yuf with Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _ q)))=>q|_=>Skip end.
Definition YEf:=DecCall(strlit "sender")One(strlit "alloc") [Const(n2w 24)]sender_body.
Example sender_path:prefix_target(Yfv "sender")[tx_key]Yuf=Some YEf.
Proof. reflexivity. Qed.
Example chain_id_prefix_read_only:arithmetic_prefix(Yfv "sender")Yuf=true.
Proof. vm_compute;reflexivity. Qed.
End Qx8.
Module Qaei.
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
Import QT QN QU QaO QfI QQ QMN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qaeh QaM QJ.
Fixpoint lower_prefix(mark:prog 64->bool)key depth(p:prog 64):=if mark p then true else match p with|Dec k _ _ t=>negb(bool_decide(key=k)) &&lower_prefix mark key depth t|Seq h t=>framed key h&&lower_check key(YdNG key depth) (arithmetic_function depth)h&&lower_prefix mark key depth t|DecCall k _ f _ t=>negb(bool_decide(key=k)) &&arithmetic_function depth f&&lower_prefix mark key depth t|_=>false end.
Theorem YdNJ {F} mark key depth q(u:state 64 F)p s:caller_path mark q u p s ->lower_prefix mark key depth p=true ->forall base,mapped s ->Ya s key base ->w2n base+95<dimword 64 ->forall cell,w2n cell<w2n base ->memory u cell=memory s cell.
Proof.
induction 1;intros Check base M K Room cell Low;[reflexivity| | |];cbn[lower_prefix]in Check;rewrite H in Check;apply andb_true_iff in Check as(Front&Rest).
- assert(Ne:key<>k)by(intro Eq;assert(Q:bool_decide(key=k)=true)by(apply bool_decide_spec;exact Eq);rewrite Q in Front;discriminate).
assert(Ku:Ya(set_var k v s)key base)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact K).
exact(IHcaller_path Rest base M Ku Room cell Low).
- apply andb_true_iff in Front as(Fr&Run).
pose proof(YcrL key 95 _ _(@YdNH F key depth) (@YtZ F depth)_ Run s mid base None M K Room H0 cell Low)as Mem.
assert(Ku:Ya mid key base)by(unfold Ya;rewrite(Ybf _ _ Fr _ _ _ H0 Logic.I);exact K).
rewrite(IHcaller_path Rest base(YI _ _ _ _ H0 M)Ku Room cell Low);exact Mem.
- apply andb_true_iff in Front as(Fresh&Pure).
assert(Ne:key<>k)by(intro Eq;assert(Q:bool_decide(key=k)=true)by(apply bool_decide_spec;exact Eq);rewrite Q in Fresh;discriminate).
destruct H0 as(vs&Args&L&_);rewrite(proj1 M)in L.
pose proof(YtZ depth _ Pure _ _ _ _ L(set_locals ls(dec_clock s))mid _(proj1 M)H1)as Data.
assert(Ku:Ya(set_var k v(set_locals(locals s)mid))key base)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact K).
rewrite(IHcaller_path Rest base(YI _ _ _ _ H1 M)Ku Room cell Low);exact(f_equal(fun x=>fst x cell)Data).
Qed.
End Qaei.
Module Qaej.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qad QT QaM QaD Qak QaY QaA QU Qax QfL Qr5 QaP Qbb.
Local Opaque evaluate Yi.
Import QFo Qeb QI9.
Lemma YdNK {F} (s t:state 64 F)key size tail hp ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->key<>strlit "mark" ->size<dimword 64 ->evaluate(YbJC key size tail,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F),evaluate(tail,u)=(Some(panSem.Return ret),last) /\ code u=Yi/\Ya u(strlit "mark")hp/\Ya u key hp/\ memory u=memory s/\globals u=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w size))) /\ w2n hp+size<=w2n(Yab hp(n2w size)) /\w2n(Yab hp(n2w size))<=w2n Yy/\ (forall k,k<>key ->k<>strlit "mark" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\ globals t=globals last/\memory t=memory last/\memaddrs u=memaddrs s.
Proof.
intros C Hp Hi Ne Fit E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(v0&p0&ls0&sh0&mark&z0&t0&_&L0&Mark&E0& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOv L0)as ->.
destruct(Yml(set_locals ls0(dec_clock s))z0(Var Global(strlit "heap_ptr"))hp mark Hp Mark)as(-> & ->).
lazymatch type of E0 with evaluate(_,?a)=_=>set(m:=a)in*end.
destruct(Ybc _ _ _ _ _ _ _ _ E0)as(vs&p1&ls1&sh1&tmp&z1&t1& [= <-] &L1&Allocate&E1& ->).
unfold lookup_code in L1;rewrite(C:code m=Yi),Yez in L1;destruct(_&&_)%bool in L1;[injection L1 as<- <- <-|discriminate L1].
lazymatch type of Allocate with evaluate(_,?a)=_=>set(alloc:=a)in*end.
assert(Bytes:Ya alloc(strlit "n")(n2w size))by(unfold alloc,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdX alloc z1 _ tmp C Bytes Allocate)as(base&At&Room&Lim& -> &Mem&Gl).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in At;rewrite Hp in At;injection At as<-.
specialize(Room Hi);rewrite w2n_n2w,N.mod_small in Room by exact Fit.
lazymatch type of E1 with evaluate(_,?st)=_=>exists st,t1 end;split;[exact E1|split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Allocate)C)|]].
unfold Ya,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);try congruence.
assert(Domain:memaddrs z1=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Allocate)).
do 8(split;[first[reflexivity|assumption|intros k N1 N2;rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence]|]);split;[reflexivity|exact Domain].
Qed.
Lemma YdNL {F} (s t:state 64 F)key size tail hp ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->key<>strlit "mark" ->size<dimword 64 ->evaluate(YbJC key size tail,s)=(Some(panSem.Return ret),t) ->exists(u last:state 64 F),evaluate(tail,u)=(Some(panSem.Return ret),last) /\ code u=Yi/\Ya u(strlit "mark")hp/\Ya u key hp/\ memory u=memory s/\globals u=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w size))) /\ w2n hp+size<=w2n(Yab hp(n2w size)) /\w2n(Yab hp(n2w size))<=w2n Yy/\ (forall k,k<>key ->k<>strlit "mark" ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) /\ globals t=globals last/\memory t=memory last.
Proof.
intros C Hp Hi Ne Fit Run.
destruct(YdNK s t key size tail hp ret C Hp Hi Ne Fit Run)as(u&last&E&Cu&Mark&Buffer&Mem&G&Room&Top&Local&Gt&Mt&_).
exists u,last;repeat first[assumption|split].
Qed.
Lemma YdNM {F} (s t:state 64 F)hp:code s=Yi ->Ya s(strlit "mark")hp ->evaluate(YbJN,s)=(None,t) ->FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp) /\memory t=memory s.
Proof.
intros C Mark E;destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&z&Args&L&B&_& ->).
cbn[extra.OPT_MMAP eval local_arg]in Args;rewrite Mark in Args;injection Args as<-.
unfold lookup_code in L;rewrite C,Yafu in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?a)=_=>set(entry:=a)in*end.
assert(A:Ya entry(strlit "m")hp)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YbEs entry z hp rv A B)as(G&W);split;[change(globals(set_locals(locals s)z))with(globals z);rewrite G,FLOOKUP_UPDATE;reflexivity|exact W].
Qed.
Definition YdNN:=match YbJH with DecCall _ _ _ _(DecCall _ _ _ _(Seq _ after))=>after|_=>Skip end.
Theorem YdNO {F} (s t:state 64 F)hp ret:code s=Yi ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->evaluate(YbJE,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord hp).
Proof.
intros C Hp Hi E;destruct(YdNL s t(strlit "h")32 YbJH hp ret C Hp Hi ltac:(discriminate)eq_refl E)as(u&last&Tail&Cu&Mark&_&_&_&_&_&_&G&_).
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&recid&mid&finish&Args&Look&Sign&T1& ->).
lazymatch type of T1 with evaluate(_,?a)=_=>set(u1:=a)in*end.
destruct(Ybc _ _ _ _ _ _ _ _ T1)as(vs2&pc2&ls2&sh2&ok&mid2&fin2&Args2&Look2&Secp&T2& ->).
lazymatch type of T2 with evaluate(_,?a)=_=>set(u2:=a)in*end.
destruct(YaE YbJN YdNN u2 fin2 ret eq_refl T2)as(v&Release&End).
assert(C1:code u1=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Sign)Cu).
assert(C2:code u2=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Secp)C1).
assert(M2:Ya u2(strlit "mark")hp)by(unfold u2,u1,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Mark).
destruct(YdNM u2 v hp C2 M2 Release)as(Restored&_).
pose proof(Qa2.YbN(strlit "heap_ptr")_(@Qa2.YbK F _ 1)YdNN eq_refl v fin2 _(eq_trans(evaluate_code_invariant _ _ _ _ Release)C2)End)as Effect.
rewrite G;exact(eq_trans Effect Restored).
Qed.
End Qaej.
Module Qo7.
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
Import QT QN QU QaO QfI QQ QMN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaM QJ Qhm QrL Qdz Qaa Qbb.
Definition YQP:=strlit "out".
Definition YdNP(p:prog 64):=match p with|Store addr _=>match Yzx YQP addr with Some d=>d<=?31|None=>false end|_=>false end.
Lemma YdNQ {F} p:YdNP p=true ->@YcrK F YQP 31 p.
Proof.
destruct p;try discriminate;cbn[YdNP].
destruct(Yzx YQP e)as[off|]eqn:A;[|discriminate].
intros Le s t base r M Ptr Fit E cell Low;apply N.leb_le in Le.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Yaeh _ _ _ _ _ A Ptr)in E.
destruct(eval s e0);[|injection E as<- <-;reflexivity].
cbn[ValWord]in E;rewrite(proj2 M)in E;destruct(mem_stores _ _ _ _)as[m|]eqn:W;[|injection E as<- <-;reflexivity].
injection E as<- <-;assert(B:w2n base<=w2n(base+n2w off)%w)by(rewrite Yo by lia;lia).
exact(stores_above _ _ _ _ _ B W cell Low).
Qed.
Definition YdNR p:=YdNP p||arithmetic_body(arithmetic_function 2)p.
Lemma YdNS {F} p:YdNR p=true ->@YcrK F YQP 31 p.
Proof.
intro H;apply Bool.orb_true_iff in H as[A|B];[apply YdNQ,A|].
intros s t base r M K Room E a Low;exact(f_equal(fun x=>fst x a) (YTH _(@YtZ F 2)_ B _ _ _(proj1 M)E)).
Qed.
Definition YdNT:=Yh guestFn_u256_to_be32.
Definition YdNU:=match YdNT with Seq p _=>p|_=>Skip end.
Definition YdNV:=match YdNT with Seq _ p=>p|_=>Skip end.
Lemma YdNW {F}:@YcrK F YQP 31 YdNU.
Proof.
apply(YcrL _ 31 YdNR(arithmetic_function 2) (@YdNS F) (@YtZ F 2)).
vm_compute;reflexivity.
Qed.
Lemma YdNX {F} (s t:state 64 F)base off value tail ret:off<=24 ->code s=Yi ->Ya s YQP base ->w2n base+32<=dimword 64 ->evaluate(Seq(Call(Some(None,None))(strlit "st_be64")[Yaf1 YQP off;value])tail,s)=(Some(panSem.Return ret),t) ->exists u,code u=Yi/\Ya u YQP base/\ YQc s u(w2n base)32/\evaluate(tail,u)=(Some(panSem.Return ret),t).
Proof.
intros Bound C P Fit E.
assert(D:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
pose proof(Yaf2 s YQP off base P)as Ptr.
assert(Loc:w2n(base+n2w off)%w=w2n base+off)by(apply Yo;lia).
destruct(Yaf7 _ _ _ _ _ _ _ _ _ _ _ D C Ptr ltac:(intros st z rv Cst Arg H;apply(st_be64_writes st z(base+n2w off)%w rv(w2n base)32);assumption|| (rewrite Loc;lia))E)as(u&L&Cu&W&Run).
exists u;split;[exact Cu|split;[unfold Ya;rewrite L;exact P|auto]].
Qed.
Lemma YdNY {F} (s t:state 64 F)base ret:code s=Yi ->Ya s YQP base ->w2n base+32<=dimword 64 ->evaluate(YdNV,s)=(Some(panSem.Return ret),t) ->YQc s t(w2n base)32.
Proof.
intros C P Fit E.
Ltac limb off:=match goal with H:evaluate(_,?st)=_,Code:code ?st=Yi,K:Ya ?st YQP ?base|- _=>let u:=fresh "u" in let Cu:=fresh "Code" in let Pu:=fresh "Ptr" in let W:=fresh "Write" in let T:=fresh "Tail" in destruct(YdNX st _ base off _ _ _ ltac:(lia)Code K ltac:(assumption)H)as(u&Cu&Pu&W&T);clear H;eapply Yaf8;[exact W|]end.
limb 0;limb 8;limb 16;limb 24;eapply Yaf4;eassumption.
Qed.
Theorem YdNZ {F} (s t:state 64 F)base ret:mapped s ->Ya s YQP base ->w2n base+32<=dimword 64 ->evaluate(YdNT,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n base ->memory t cell=memory s cell.
Proof.
intros M Ptr Fit E cell Low;change(evaluate(Seq YdNU YdNV,s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YdNU,s))as[o u]eqn:H.
pose proof(YdNW s u base o M Ptr ltac:(lia)H cell ltac:(lia))as Fast.
destruct o;[injection E as _<-;exact Fast|].
assert(Pu:Ya u YQP base)by(unfold Ya;rewrite(Ybf YQP YdNU eq_refl _ _ _ H Logic.I);exact Ptr).
destruct(YdNY _ _ _ _(eq_trans(evaluate_code_invariant _ _ _ _ H)(proj1 M))Pu Fit E)as(_&Rest).
rewrite(Rest cell(or_introl Low));exact Fast.
Qed.
End Qo7.
Module Qq1.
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
Import Qbs ProtectedGlobal.
Import Qaa.
Import Qa6 RunInvCont.
Import QpC SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw Qi7 CoreSites2 Qow CoreSites3 Qhm Qbb Qo7 Qgb Qam QaI QaN Qbe Qab Qax QaB QcV QmO.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YdNa {F} k args q(s t:state 64 F)v:code s=Yi ->evaluate(Seq(panLang.Call(Some(Some(Local,k),None))(strlit "bswap64")args)q,s)=(Some(panSem.Return v),t) ->exists u x,memory u=memory s/\globals u=globals s/\code u=Yi/\FLOOKUP(locals u)k=Some(ValWord x) /\ (forall j,j<>k ->FLOOKUP(locals u)j=FLOOKUP(locals s)j) /\evaluate(q,u)=(Some(panSem.Return v),t).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(panLang.Call(Some(Some(Local,k),None))(strlit "bswap64")args,s))as[[r|]u]eqn:Cl in E.
- exfalso;injection E as -> ->.
rewrite evaluate_eqn in Cl;cbn[evaluate_body]in Cl.
destruct(extra.OPT_MMAP _ _);[|discriminate Cl];destruct(lookup_code _ _ _)as[[pc[ls sh]]|];[|discriminate Cl].
destruct(clock s=?0);[discriminate Cl|];rewrite fix_clock_evaluate in Cl.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try discriminate Cl.
destruct(negb _);[discriminate Cl|];destruct(is_valid_value _ _ _ _);discriminate Cl.
- destruct(Yql _ _ _ _ _ Cl)as(vs&pc&ls&sh&val&z&A&L&Run& ->).
assert(Fn:FLOOKUP Yi(strlit "bswap64")=Some([(strlit "x",One)],(Yh guestFn_bswap64,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(Yaf6 _ _ _ Run)as(x& ->).
pose proof(Yaf5(set_locals ls(dec_clock s))_ _ C Run)as Frame.
exists(set_var k(ValWord x)(set_locals(locals s)z)),x.
split;[cbn[memory set_var set_locals];exact(f_equal(@memory 64 F)Frame)|].
split;[cbn[globals set_var set_locals];exact(f_equal(@globals 64 F)Frame)|].
split;[cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Run);exact C|].
split;[apply YaT|].
split;[intros j N;rewrite Yhf by(intro E0;exact(N(eq_sym E0)));reflexivity|exact E].
Qed.
Lemma YdNb {F}(s t:state 64 F)w q base off x ret:off<=24 ->w2n base+32<=dimword 64 ->Ya s YQP base ->Ya s w x ->evaluate(Seq(panLang.Store(Yaf1 YQP off)(Var Local w))q,s)=(Some(panSem.Return ret),t) ->exists u,YQc s u(w2n base)32/\locals u=locals s/\code u=code s/\evaluate(q,u)=(Some(panSem.Return ret),t).
Proof.
intros Bd Fit P W E.
destruct(YcV _ _ _ _ _ _ E)as(u&Write&Tail).
pose proof(Yaf2 s YQP off base P)as Ptr.
assert(Loc:w2n(base+n2w off)%w=w2n base+off)by(apply Yo;lia).
destruct(YbQ s u _ _ _ x Ptr(W:eval s(Var Local w)=Some(ValWord x))Write)as(_&_&Other).
destruct(Ybm _ _ _ _ Write)as(Lu&Gu).
exists u;split;[|split;[exact Lu|split;[exact(evaluate_code_invariant _ _ _ _ Write)|exact Tail]]].
split;[exact Gu|intros a A;apply Other;intro Eq;subst a;rewrite Loc in A;lia].
Qed.
Lemma YdNc {F} k sh f args tl(s t:state 64 F):QmO.ends_in_return tl=true ->evaluate(DecCall k sh f args tl,s)<>(None,t).
Proof.
intros Q E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]z];[destruct res|];try discriminate E.
destruct(_&&_)%bool;[|discriminate E].
destruct(evaluate(tl,_))as[[o|]z']eqn:T;[discriminate E|exact(YapX tl Q _ _ T)].
Qed.
Definition YdNd:prog 64:=match YdNU with If _ p _=>p|_=>panLang.Skip end.
Lemma YdNe {F}(s u:state 64 F)b n:memory u=memory s ->globals u=globals s ->YQc s u b n.
Proof. intros M G;split;[exact G|intros a _;rewrite M;reflexivity]. Qed.
Lemma YdNf {F}(s t:state 64 F)base ret:code s=Yi ->Ya s YQP base ->w2n base+32<=dimword 64 ->evaluate(YdNd,s)=(Some(panSem.Return ret),t) ->YQc s t(w2n base)32.
Proof.
intros C P Fit E;cbv[YdNd YdNU YdNT Yh guestFn_u256_to_be32 body]in E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(vs&b&ls&sh&rv&z&u0&_&L&Call&Run& ->).
assert(Fn:FLOOKUP Yi(strlit "bswap64")=Some([(strlit "x",One)],(Yh guestFn_bswap64,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(Yaf6 _ _ _ Call)as(x& ->).
pose proof(Yaf5(set_locals ls(dec_clock s))_ _ C Call)as Frame.
lazymatch type of Run with evaluate(_,?st)=_=>set(st0:=st)in Run end.
assert(P0:Ya st0 YQP base)by(unfold st0;apply Yat;[discriminate|exact P]).
assert(W0:Ya st0(strlit "w")x)by apply YaT.
assert(C0:code st0=Yi)by(unfold st0;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ Call);exact C).
assert(Ws:YQc s st0(w2n base)32)by(apply YdNe;[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@globals 64 F)Frame)]).
clearbody st0.
destruct(YdNb st0 _ _ _ base 0 x ret ltac:(lia)Fit P0 W0 Run)as(u1&W1&L1&C1&R1).
rewrite C0 in C1.
destruct(YdNa _ _ _ u1 _ _ C1 R1)as(u2&x2&M2&G2&C2&H2&K2&R2).
assert(P2:Ya u2 YQP base)by(unfold Ya;rewrite K2 by discriminate;unfold Ya in P0;rewrite L1;exact P0).
destruct(YdNb u2 _ _ _ base 8 x2 ret ltac:(lia)Fit P2 H2 R2)as(u3&W3&L3&C3&R3).
rewrite C2 in C3.
destruct(YdNa _ _ _ u3 _ _ C3 R3)as(u4&x4&M4&G4&C4&H4&K4&R4).
assert(P4:Ya u4 YQP base)by(unfold Ya;rewrite K4 by discriminate;rewrite L3;exact P2).
destruct(YdNb u4 _ _ _ base 16 x4 ret ltac:(lia)Fit P4 H4 R4)as(u5&W5&L5&C5&R5).
rewrite C4 in C5.
destruct(YdNa _ _ _ u5 _ _ C5 R5)as(u6&x6&M6&G6&C6&H6&K6&R6).
assert(P6:Ya u6 YQP base)by(unfold Ya;rewrite K6 by discriminate;rewrite L5;exact P4).
destruct(YdNb u6 _ _ _ base 24 x6 ret ltac:(lia)Fit P6 H6 R6)as(u7&W7&L7&C7&R7).
pose proof(Yaf4 _ _ _ _(w2n base)32 R7)as W8.
assert(Wt:YQc s u0(w2n base)32).
{ eapply Yaf8;[exact Ws|eapply Yaf8;[exact W1|eapply Yaf8;[exact(YdNe _ _ _ _ M2 G2)|eapply Yaf8;[exact W3|eapply Yaf8;[exact(YdNe _ _ _ _ M4 G4)|eapply Yaf8;[exact W5|eapply Yaf8;[exact(YdNe _ _ _ _ M6 G6)|eapply Yaf8;[exact W7|exact W8]]]]]]]]. }
destruct Wt as(Gt&Mt);split;[unfold YcU;cbn[globals set_locals];exact Gt|intros a A;unfold YcU;cbn[memory set_locals];exact(Mt a A)].
Qed.
Theorem YdNg {F}(s t:state 64 F)base ret:code s=Yi ->Ya s YQP base ->w2n base+32<=dimword 64 ->evaluate(YdNT,s)=(Some(panSem.Return ret),t) ->YQc s t(w2n base)32.
Proof.
intros C P Fit E;change(evaluate(Seq YdNU YdNV,s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YdNU,s))as[o u]eqn:H.
pose proof H as H0;cbv[YdNU YdNT Yh guestFn_u256_to_be32 body]in H0.
rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0.
lazymatch type of H0 with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]in H0 end;try(injection H0 as<- <-;discriminate E).
destruct(negb _)in H0.
- change(evaluate(YdNd,s)=(o,u))in H0.
destruct o as[r|];[injection E as -> ->;exact(YdNf s t base ret C P Fit H0)|].
exfalso;cbv[YdNd YdNU YdNT Yh guestFn_u256_to_be32 body]in H0;refine(YdNc _ _ _ _ _ _ _ _ H0);reflexivity.
- rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0;injection H0 as<- <-.
exact(YdNY s t base ret C P Fit E).
Qed.
    End Qq1.
Module QrD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaq.
Import Qa2 RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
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
Lemma lreach_dec {F} x sh e p(s:state 64 F)q u:lreach(Dec x sh e p)s q u -> (q=Dec x sh e p/\u=s) \/exists v,eval s e=Some v/\lreach p(set_var x v s)q u.
Proof.
intro R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
inversion L;subst;exists val;split;assumption.
Qed.
  Lemma dc_gkeep {F} key d f args body ls rt r(z s:state 64 F)k v:code s=Yi ->entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(r,z) ->preserves_key key d f=true ->FLOOKUP(globals(set_var k v(set_locals(locals s)z)))key=FLOOKUP(globals s)key/\code(set_var k v(set_locals(locals s)z))=Yi.
Proof.
intros C(vs&_&L&_)E P;rewrite C in L;cbn[globals code set_var set_locals].
split;[exact(YbK key d f P vs body ls rt L(set_locals ls(dec_clock s))z r C E)|rewrite(evaluate_code_invariant _ _ _ _ E);exact C].
Qed.
Lemma YdNh {F} key d c(s w:state 64 F)r:code s=Yi ->evaluate(c,s)=(r,w) ->call_global_check key(preserves_key key d)c=true ->FLOOKUP(globals w)key=FLOOKUP(globals s)key/\code w=Yi.
Proof.
intros C E P;split;[exact(YbN key _(YbK key d)c P s w r C E)|rewrite(evaluate_code_invariant _ _ _ _ E);exact C].
Qed.
Lemma YdNi {F}(w:state 64 F)v va o kv:FLOOKUP(globals w)(strlit "evm_key_buf")=Some v ->extra.OPT_MMAP(eval(set_var(strlit "key")v w))[Var Local kv;Var Local(strlit "key")]=Some[va;ValWord o] ->FLOOKUP(globals w)(strlit "evm_key_buf")=Some(ValWord o).
Proof.
intros G A;cbn[extra.OPT_MMAP]in A.
destruct(eval _(Var Local kv));[|discriminate A].
assert(Lk:eval(set_var(strlit "key")v w)(Var Local(strlit "key"))=Some v).
{ cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]. }
rewrite Lk in A;injection A as _ ->;exact G.
Qed.
Ltac kb_tail R Here:=apply(nocall_reach(strlit "u256_to_be32"))in R;[exact(False_ind _(nocall_site _ _ _ R Here))|vm_compute;reflexivity].
Ltac kb_dc R Here G C:=let b:=fresh "b" in let ls:=fresh "ls" in let rt:=fresh "rt" in let v:=fresh "v" in let z:=fresh "z" in let En:=fresh "En" in let E:=fresh "E" in let R':=fresh "R" in destruct(Yl9 _ _ _ _ _ _ _ _ R)as[(-> &_)|(b&ls&rt&v&z&En&E&_&R')];[notsite Here|];let P:=fresh "P" in lazymatch type of R' with lreach _(set_var ?k _ _)_ _=>pose proof(dc_gkeep(strlit "evm_key_buf")8 _ _ _ _ _ _ _ _ k v C En E)as P end;specialize(P ltac:(vm_compute;reflexivity));destruct P as[G' C'];rewrite G in G';clear G C;rename G' into G,C' into C;clear R;rename R' into R.
Ltac kb_call R Here G C:=let w:=fresh "w" in let E:=fresh "E" in let Rl:=fresh "Rl" in let R':=fresh "R" in destruct(lreach_seq _ _ _ _ _ R)as[(-> &_)|[Rl|(w&E&R')]];[notsite Here|apply lreach_plain in Rl;rewrite Rl in Here;notsite Here|];let P:=fresh "P" in pose proof(YdNh(strlit "evm_key_buf")8 _ _ _ _ C E)as P;specialize(P ltac:(vm_compute;reflexivity));destruct P as[G' C'];rewrite G in G';clear G C;rename G' into G,C' into C;clear R;rename R' into R.
Ltac kb_finish R Here G:=let v:=fresh "v" in let Ev:=fresh "Ev" in let R2:=fresh "R" in let Rl:=fresh "Rl" in let w:=fresh "w" in destruct(lreach_dec _ _ _ _ _ _ _ R)as[(-> &_)|(v&Ev&R2)];[notsite Here|];destruct(lreach_seq _ _ _ _ _ R2)as[(-> &_)|[Rl|(w&_&R3)]];[notsite Here| |kb_tail R3 Here];apply YFz in Rl;destruct Rl as(-> & ->);cbn[YN]in Here;destruct Here as[_<-];cbn[eval]in Ev;intros va o A;pose proof(YdNi _ _ va o _ Ev A)as K;rewrite G in K;injection K as ->;reflexivity.
  Definition YGL:=[guestFn_op_sload;guestFn_op_sstore;guestFn_op_tload;guestFn_op_tstore].
Theorem YdNj {F} fn(e u:state 64 F)q args kb:List.In fn YGL ->code e=Yi ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->lreach(Yh fn)e q u ->YN q(strlit "u256_to_be32")args ->forall va o,extra.OPT_MMAP(eval u)args=Some[va;ValWord o] ->o=kb.
Proof.
intros In C G R Here;unfold YGL in In;cbn[List.In]in In;unfold Yh in R.
destruct In as[<-|[<-|[<-|[<-|[]]]]];cbn[guestFn_op_sload guestFn_op_sstore guestFn_op_tload guestFn_op_tstore body]in R.
- kb_dc R Here G C;kb_finish R Here G.
- kb_call R Here G C;kb_dc R Here G C;kb_dc R Here G C;kb_finish R Here G.
- kb_dc R Here G C;kb_call R Here G C;kb_finish R Here G.
- kb_call R Here G C;kb_dc R Here G C;kb_dc R Here G C;kb_call R Here G C;kb_finish R Here G.
Qed.
  End QrD.
Module Qku.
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
Import SiteEm QiP PlacedSites Qmi Qr0 HandlerFam3 Quw CoreSites2 QcV SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Definition cb_ok {F}(env:list(varname*N))(s:state 64 F):=forall x c,In(x,c)env ->exists p,FLOOKUP(locals s)x=Some(ValWord p) /\w2n p+c<=scratchStart.
Definition ck(pr:varname->bool)(env:list(varname*N)):=filter(fun e=>pr(fst e))env.
Definition cmem(x:varname)(m:N)(env:list(varname*N)):bool:=existsb(fun e=>bool_decide(fst e=x)&&N.leb m(snd e))env.
Definition YdNk(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=if bool_decide(f=strlit "u256_to_be32")then match args with[_;Var Local x]=>cmem x 32 env|_=>false end else true.
Definition cbdc(y:varname)(f:funname)(args:list(exp 64))(env:list(varname*N)):=let e':=ck(neqv y)env in if bool_decide(f=strlit "alloc")then match args with[Const w]=>(y,w2n w)::e' |_=>e' end else e'.
Fixpoint cb(env:list(varname*N))(p:prog 64):bool:=match p with|Seq a b=>cb env a&&cb(ck(fun k=>keeps_local k a)env)b|If _ a b=>cb env a&&cb env b|While _ b=>cb(ck(fun k=>keeps_local k b)env)b|Dec y _ _ b=>cb(ck(neqv y)env)b|DecCall y _ f args b=>YdNk env f args&&cb(cbdc y f args env)b|panLang.Call o f args=>YdNk env f args&&match o with Some(_,Some(_,(key,h)))=>cb(ck(neqv key)env)h|_=>true end|_=>true end.
Lemma ck_sub pr env x c:In(x,c)(ck pr env) ->In(x,c)env/\pr x=true.
Proof. unfold ck;intro H;apply filter_In in H as(I&P);cbn in P;tauto. Qed.
Lemma YdNl pr env:ck pr(ck pr env)=ck pr env.
Proof. unfold ck;induction env as[|e0 env IH];cbn;[reflexivity|];destruct(pr(fst e0))eqn:H;cbn;[rewrite H,IH|];reflexivity||exact IH. Qed.
Lemma YdNm {F}(s u:state 64 F)env pr:cb_ok env s ->(forall k,pr k=true ->FLOOKUP(locals u)k=FLOOKUP(locals s)k) ->cb_ok(ck pr env)u.
Proof. intros O K x c I;destruct(ck_sub pr env x c I)as(I' &Px);rewrite(K x Px);exact(O x c I'). Qed.
Section CTracker.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
  End CTracker.
  End Qku.
Module Qaek.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QJ QT QN Qad Qax Qbw.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YdNn {F}(x z:state 64 F)args b ls rt(nv:word 64)v(floor:N):code x=Yi ->entry_call x(strlit "alloc")args b ls rt ->extra.OPT_MMAP(eval x)args=Some[ValWord nv] -> (exists hp,FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp) /\floor<=w2n hp<=scratchStart) ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->exists p,v=ValWord p/\floor<=w2n p/\w2n p+w2n nv<=scratchStart.
Proof.
intros C(vs&A' &L&_)A(hp&Hp&Low&Hle)E;rewrite A in A';injection A' as<-.
rewrite C in L;destruct(Yeb _ _ _ _ _ _ _ _ Yez L)as(m&Eq&Arg& ->).
injection Eq as<-.
assert(Ce:code(set_locals ls(dec_clock x))=Yi)by exact C.
destruct(YdX(set_locals ls(dec_clock x))z nv v Ce Arg E)as(p&Hp' &Room&Upper& -> &_&_).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord p))in Hp';rewrite Hp in Hp';injection Hp' as<-.
exists hp;split;[reflexivity|split;[exact Low|]].
change(w2n Yy)with 2952790016 in*;change scratchStart with 2952790016 in*;specialize(Room Hle);lia.
Qed.
End Qaek.
Module QwC.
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
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QcV SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD Qo7 Qbb QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Lemma YdNo {F} g args(s w:state 64 F):evaluate(panLang.Call(Some(None,None))g args,s)<>(Some Continue,w).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _);[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|];[|discriminate E].
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try discriminate E;destruct(negb _);discriminate E.
Qed.
Lemma YdNp {F} t sh f g args(s u:state 64 F)r iv:t<>strlit "i" ->keeps_local(strlit "i")(panLang.Call(Some(None,None))g args)=true ->FLOOKUP(locals s)(strlit "i")=Some(ValWord iv) ->evaluate(DecCall t sh f[] (Seq(panLang.Call(Some(None,None))g args)(Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)]))),s)=(r,u) -> (r=None \/r=Some Continue) ->FLOOKUP(locals u)(strlit "i")=Some(ValWord(iv+n2w 1)%w).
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
{ injection T as<- _;destruct R as[R|R];[discriminate R|injection R as ->;exfalso;exact(YdNo _ _ _ _ Tc)]. }
pose proof(YeN(strlit "i")(_,_)Kc None w Tc(or_introl eq_refl))as Lw;cbn[snd]in Lw.
rewrite Yhf in Lw by(intro Q;exact(Nt Q));cbn[locals set_locals]in Lw;rewrite Li in Lw.
rewrite evaluate_eqn in T;cbn[evaluate_body eval extra.OPT_MMAP]in T;rewrite Lw in T.
cbn in T;destruct(is_valid_value _ _ _ _)in T;[injection T as<- Hz|injection T as<- _;destruct R as[R|R];discriminate R].
assert(Lz:FLOOKUP(locals z')(strlit "i")=Some(ValWord(iv+n2w 1)%w)).
{ rewrite<-Hz;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[|contradiction N0;reflexivity].
rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(FLOOKUP(locals s)t);cbn[set_locals locals];[rewrite FLOOKUP_UPDATE|rewrite DOMSUB_FLOOKUP_THM]; (destruct(decide _)as[Q|_];[exfalso;exact(Nt Q)|exact Lz]).
Qed.
  Lemma YdNq {F} root(e:state 64 F)p s q u:lreach root e p s ->lreach p s q u -> (q=p/\u=s) \/exists r w,lchild p s r w/\lreach root e r w/\lreach r w q u.
Proof.
intros Rt R;destruct(lreach_first _ _ _ _ R)as[E|(r&w&L&R')];[left;exact E|right].
exists r,w;split;[exact L|split;[exact(lrs _ _ _ _ _ _ Rt L)|exact R']].
Qed.
Lemma YdNr {F} root(e:state 64 F)k sh f args tl s q u:lreach root e(DecCall k sh f args tl)s ->lreach(DecCall k sh f args tl)s q u -> (q=DecCall k sh f args tl/\u=s) \/exists body ls rt val z,entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ lreach root e tl(set_var k val(set_locals(locals s)z)) /\lreach tl(set_var k val(set_locals(locals s)z))q u.
Proof.
intros Rt R;destruct(YdNq _ _ _ _ _ _ Rt R)as[E|(r&w&L&Rt' &R')];[left;exact E|right].
inversion L;subst;do 5 eexists;split;[eassumption|split;[eassumption|split;eassumption]].
Qed.
Lemma rl_seq {F} root(e:state 64 F)a b s q u:lreach root e(Seq a b)s ->lreach(Seq a b)s q u -> (q=Seq a b/\u=s) \/lreach a s q u \/exists w,evaluate(a,s)=(None,w) /\lreach root e b w/\lreach b w q u.
Proof.
intros Rt R;destruct(YdNq _ _ _ _ _ _ Rt R)as[E|(r&w&L&Rt' &R')];[left;exact E|right].
inversion L;subst;[left;exact R'|right;exists w;split;[assumption|split;assumption]].
Qed.
Lemma rl_dec {F} root(e:state 64 F)x sh ex p s q u:lreach root e(Dec x sh ex p)s ->lreach(Dec x sh ex p)s q u -> (q=Dec x sh ex p/\u=s) \/exists v,eval s ex=Some v/\lreach root e p(set_var x v s) /\lreach p(set_var x v s)q u.
Proof.
intros Rt R;destruct(YdNq _ _ _ _ _ _ Rt R)as[E|(r&w&L&Rt' &R')];[left;exact E|right].
inversion L;subst;exists val;split;[assumption|split;assumption].
Qed.
  Lemma YdNs {F} g p(s:state 64 F)(Inv:state 64 F->Prop)q u:Inv s -> (forall x y r w,Inv x ->eval x g=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(p,dec_clock x)=(r,y) ->(r=None \/r=Some Continue) ->Inv y) ->lreach(While g p)s q u ->(q=While g p/\Inv u) \/exists x w,Inv x/\eval x g=Some(ValWord w) /\w<>n2w 0/\lreach p(dec_clock x)q u.
Proof.
intros I0 Step R;induction R as[|p0 s0 q u R IH L];[left;split;[reflexivity|exact I0]|].
destruct IH as[(-> &I1)|(x&w&Ix&G&Nz&Rp)].
- inversion L;subst;[right;exists s0,w;split;[exact I1|split;[assumption|split;[assumption|apply lr0]]]|left;split;[reflexivity|eapply Step;eassumption]].
- right;exists x,w;split;[exact Ix|split;[exact G|split;[exact Nz|exact(lrs _ _ _ _ _ _ Rp L)]]].
Qed.
Lemma wmul32(a:word 64):w2n a<=4 ->w2n(a*n2w 32)%w=w2n a*32.
Proof. intro H;unfold word_mul;rewrite w2n_n2w;change(w2n(n2w 32:word 64))with 32;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia. Qed.
Lemma YaJM {F}(s:state 64 F)k(iv:word 64):FLOOKUP(locals s)k=Some(ValWord iv) ->eval s(Panop Mul[Var Local k;Const(n2w 32)])=Some(ValWord(iv*n2w 32)%w).
Proof.
intro L;cbn[eval extra.OPT_MMAP];rewrite L.
reflexivity.
Qed.
Lemma YdNt {F}(s:state 64 F)(nt:word 64):FLOOKUP(locals s)(strlit "ntopics")=Some(ValWord nt) ->extra.OPT_MMAP(eval s)[Op asm.Add[Panop Mul[Var Local(strlit "ntopics");Const(n2w 32)];Const(n2w 8)]]=Some[ValWord(nt*n2w 32+n2w 8)%w].
Proof.
intro L;cbn[extra.OPT_MMAP eval];rewrite L;cbn.
rewrite(proj1 WORD_ADD_0);reflexivity.
Qed.
Lemma less_self {F}(s:state 64 F)a b(w x:word 64):FLOOKUP(locals s)a=Some(ValWord w) ->FLOOKUP(locals s)b=Some(ValWord x) ->eval s(Cmp asm.Less(Var Local a)(Var Local b))=Some(ValWord(if asm.word_cmp asm.Less w x then n2w 1 else n2w 0)).
Proof. intros La Lb;cbn[eval];rewrite La,Lb;reflexivity. Qed.
Lemma YdNu {F}(x:state 64 F)(iv nt w:word 64):FLOOKUP(locals x)(strlit "i")=Some(ValWord iv) ->FLOOKUP(locals x)(strlit "ntopics")=Some(ValWord nt) ->eval x(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "ntopics")))=Some(ValWord w) ->w<>n2w 0 ->w2n iv<=w2n nt ->w2n iv<w2n nt.
Proof.
intros Li Ln G Nz Le;rewrite(less_self x _ _ iv nt Li Ln)in G;injection G as G.
assert(Ne:w2n iv<>w2n nt).
{ intro Q;apply w2n_11 in Q;subst iv;cbn[asm.word_cmp]in G.
destruct(word_lt nt nt)eqn:Q;[exact(WORD_LESS_REFL nt Q)|exact(Nz(eq_sym G))]. }
lia.
Qed.
Ltac lg_dc R Rt Here Ln:=let b:=fresh "b" in let ls:=fresh "ls" in let rt:=fresh "rt" in let v:=fresh "v" in let z:=fresh "z" in let En:=fresh "En" in let E:=fresh "E" in let R':=fresh "R" in let Rt':=fresh "Rt" in let Ln':=fresh "Ln" in destruct(YdNr _ _ _ _ _ _ _ _ _ _ Rt R)as[(-> &_)|(b&ls&rt&v&z&En&E&Rt' &R')];[notsite Here|];lazymatch type of R' with lreach _ ?s1 _ _=>assert(Ln':FLOOKUP(locals s1)(strlit "ntopics")=FLOOKUP(locals s1)(strlit "ntopics"))by reflexivity end;rewrite Ykq in Ln' at 2 by discriminate;rewrite Ln in Ln';clear R Rt Ln En E;rename R' into R,Rt' into Rt,Ln' into Ln.
Ltac lg_seq R Rt Here Ln:=let w:=fresh "w" in let E:=fresh "E" in let Rl:=fresh "Rl" in let R':=fresh "R" in let Rt':=fresh "Rt" in let Ln':=fresh "Ln" in destruct(rl_seq _ _ _ _ _ _ _ Rt R)as[(-> &_)|[Rl|(w&E&Rt' &R')]];[notsite Here|kb_tail Rl Here|];lazymatch type of E with evaluate(?a,?s0)=_=>pose proof(YeN(strlit "ntopics")(a,s0)ltac:(vm_compute;reflexivity)None w E(or_introl eq_refl))as Ln' end;cbn[snd]in Ln';rewrite Ln in Ln';clear R Rt Ln E;rename R' into R,Rt' into Rt,Ln' into Ln.
  Import Qaek.
Theorem YdNv {F}(e u:state 64 F)q args nt(floor:N):code e=Yi ->FLOOKUP(locals e)(strlit "ntopics")=Some(ValWord nt) ->w2n nt<=4 -> (forall y sh args tl(s:state 64 F),lreach(Yh guestFn_op_log)e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\floor<=w2n hp<=scratchStart) ->lreach(Yh guestFn_op_log)e q u ->YN q(strlit "u256_to_be32")args ->forall va o,extra.OPT_MMAP(eval u)args=Some[va;ValWord o] ->floor<=w2n o/\w2n o+32<=scratchStart.
Proof.
intros C Ln Nt HA R Here.
pose proof(lr0(Yh guestFn_op_log)e)as Rt.
unfold Yh in R,Rt,HA;cbn[guestFn_op_log body]in R,Rt,HA.
lg_dc R Rt Here Ln;lg_dc R Rt Here Ln;lg_seq R Rt Here Ln.
lg_dc R Rt Here Ln;lg_dc R Rt Here Ln;lg_dc R Rt Here Ln;lg_dc R Rt Here Ln.
lg_seq R Rt Here Ln;lg_seq R Rt Here Ln.
  pose proof(Ydb _ _ _ _ C Rt)as Cs;pose proof(HA _ _ _ _ _ Rt)as Heap.
destruct(YdNr _ _ _ _ _ _ _ _ _ _ Rt R)as[(-> &_)|(ba&lsa&rta&va0&za&Ena&Ea&Rt2&R2)];[notsite Here|].
destruct(YdNn _ za _ ba lsa rta(nt*n2w 32+n2w 8)%w va0 floor Cs Ena(YdNt _ nt Ln)Heap Ea)as(tp& -> &Low&Bd).
rewrite wadd in Bd by(rewrite wmul32 by exact Nt;change(w2n(n2w 8:word 64))with 8;change(dimword 64)with 18446744073709551616;lia).
rewrite wmul32 in Bd by exact Nt;change(w2n(n2w 8:word 64))with 8 in Bd.
set(s2:=set_var(strlit "topics")_ _)in Rt2,R2.
assert(Lt2:FLOOKUP(locals s2)(strlit "topics")=Some(ValWord tp))by exact(YqC _ _ _ _).
assert(Ln2:FLOOKUP(locals s2)(strlit "ntopics")=Some(ValWord nt))by(unfold s2;rewrite Ykq by discriminate;exact Ln).
clearbody s2;clear R Rt Heap Ena Ea.
  destruct(rl_dec _ _ _ _ _ _ _ _ _ Rt2 R2)as[(-> &_)|(vz&Ev0&Rt3&R3)];[notsite Here|].
cbn[eval]in Ev0;injection Ev0 as<-.
destruct(rl_seq _ _ _ _ _ _ _ Rt3 R3)as[(-> &_)|[Rw|(w4&_&_&R4)]];[notsite Here| |kb_tail R4 Here].
clear Rt2 R2 Rt3 R3.
set(Inv:=fun x:state 64 F=>FLOOKUP(locals x)(strlit "topics")=Some(ValWord tp) /\FLOOKUP(locals x)(strlit "ntopics")=Some(ValWord nt) /\ exists iv,FLOOKUP(locals x)(strlit "i")=Some(ValWord iv) /\w2n iv<=w2n nt).
assert(I0:Inv(set_var(strlit "i")(ValWord(n2w 0))s2)).
{ split;[rewrite Yhf by discriminate;exact Lt2|split;[rewrite Yhf by discriminate;exact Ln2|]].
exists(n2w 0);split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|].
change(w2n(n2w 0:word 64))with 0;lia. }
assert(Step:forall x y r w,Inv x ->eval x(Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "ntopics")))=Some(ValWord w) ->w<>n2w 0 ->clock x<>0 ->evaluate(DecCall(strlit "t")(Comb[One;One;One;One])(strlit "stack_pop")[] (Seq(panLang.Call(Some(None,None))(strlit "u256_to_be32")[Var Local(strlit "t");Op asm.Add[Var Local(strlit "topics");Panop Mul[Var Local(strlit "i");Const(n2w 32)]]]) (Assign Local(strlit "i")(Op asm.Add[Var Local(strlit "i");Const(n2w 1)]))),dec_clock x)=(r,y) ->(r=None \/r=Some Continue) ->Inv y).
{ intros xq yq rq wq(Lt&Ln' &iv&Li&Le)G Nz _ Ev Rr.
pose proof(YdNu xq iv nt wq Li Ln' G Nz Le)as Lt'.
assert(NE:YcLs rq)by(destruct Rr as[-> | ->];[left|right;right];reflexivity).
lazymatch type of Ev with evaluate(?pb,_)=_=>split;[rewrite(YeN(strlit "topics")(pb,dec_clock xq)ltac:(vm_compute;reflexivity)rq yq Ev NE);exact Lt|];split;[rewrite(YeN(strlit "ntopics")(pb,dec_clock xq)ltac:(vm_compute;reflexivity)rq yq Ev NE);exact Ln'|]end.
exists(iv+n2w 1)%w;split.
- refine(YdNp _ _ _ _ _(dec_clock xq)yq rq iv _ _ Li Ev Rr);[discriminate|vm_compute;reflexivity].
- rewrite wadd by(change(w2n(n2w 1:word 64))with 1;change(dimword 64)with 18446744073709551616;lia).
change(w2n(n2w 1:word 64))with 1;lia. }
destruct(YdNs _ _ _ Inv _ _ I0 Step Rw)as[(-> &_)|(xq&wq& (Lt&Ln' &iv&Li&Le) &G&Nz&Rp)];[notsite Here|].
pose proof(YdNu xq iv nt wq Li Ln' G Nz Le)as Lt'.
destruct(Yl9 _ _ _ _ _ _ _ _ Rp)as[(-> &_)|(bq&lsq&rtq&vq&zq&Enq&Eq&_&R1)];[notsite Here|].
destruct(lreach_seq _ _ _ _ _ R1)as[(-> &_)|[Rl|(wq2&_&Rq2)]];[notsite Here| |apply YJp in Rq2;[rewrite Rq2 in Here;notsite Here|intros rl0 wl0 Ll0;inversion Ll0]].
apply YFz in Rl;destruct Rl as(-> & ->);cbn[YN]in Here;destruct Here as[_<-].
intros va o A.
set(s1:=set_var _ _ _)in A.
assert(Lt1:FLOOKUP(locals s1)(strlit "topics")=Some(ValWord tp))by(unfold s1;rewrite Ykq by discriminate;exact Lt).
assert(Li1:FLOOKUP(locals s1)(strlit "i")=Some(ValWord iv))by(unfold s1;rewrite Ykq by discriminate;exact Li).
cbn[extra.OPT_MMAP]in A;destruct(eval s1(Var Local(strlit "t")));[|discriminate A].
destruct(eval s1(Op asm.Add _))as[ov|]eqn:Ao;[|discriminate A];injection A as _ ->.
destruct(YJH _ _ _ _ Ao)as(a1&b1' &A1&B1&Ed);injection Ed as ->.
cbn[eval]in A1;rewrite Lt1 in A1;injection A1 as<-.
rewrite(YaJM s1 _ iv Li1)in B1;injection B1 as<-.
change scratchStart with 2952790016 in*.
rewrite wadd by(rewrite wmul32 by lia;change(dimword 64)with 18446744073709551616;lia).
rewrite wmul32 by lia;lia.
Qed.
  End QwC.
Module QrB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaq.
Import Qa2 RunInvCont.
Import SiteEm QiP PlacedSites Qmi Qr0 HandlerFam3 Quw CoreSites2 QcV SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD Qku QwC QaP Qo7 Qbb Qv3 QpC CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma YdNw {F} key d p(s:state 64 F)q u:code s=Yi ->call_global_check key(preserves_key key d)p=true ->lchild p s q u ->call_global_check key(preserves_key key d)q=true/\FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intros C A L;destruct L;cbn[call_global_check]in A;repeat rewrite andb_true_iff in A.
- split;[exact A|reflexivity].
- split;[tauto|reflexivity].
- split;[tauto|exact(YbN key _(YbK key d)p(proj1 A)s u None C H)].
- split;[destruct(negb _);tauto|reflexivity].
- split;[exact A|reflexivity].
- split;[cbn[call_global_check];exact A|exact(YbN key _(YbK key d)p A(dec_clock s)u r C H2)].
- destruct dst as[[[|]nm]|];cbn[call_global_check]in A;try discriminate A;apply andb_true_iff in A as[Pf Ah]; (split;[exact Ah|]);destruct H as(vs&_&Lk&_);rewrite C in Lk;cbn[globals set_var set_locals];exact(YbK key d f Pf vs body ls rt Lk(set_locals ls(dec_clock s))u _ C H0).
- destruct A as[Pf Aq];split;[exact Aq|];destruct H as(vs&_&Lk&_);rewrite C in Lk;cbn[globals set_var set_locals].
exact(YbK key d f Pf vs body ls rt Lk(set_locals ls(dec_clock s))u _ C H0).
Qed.
Lemma YdNx {F} key d root(e:state 64 F)q u:code e=Yi ->call_global_check key(preserves_key key d)root=true ->lreach root e q u ->FLOOKUP(globals u)key=FLOOKUP(globals e)key.
Proof.
intros C A R;enough(H:call_global_check key(preserves_key key d)q=true/\FLOOKUP(globals u)key=FLOOKUP(globals e)key)by exact(proj2 H).
induction R as[|p s q u R IH L];[split;[exact A|reflexivity]|].
destruct IH as[Ap Gs];destruct(YdNw key d p s q u(Ydb _ _ _ _ C R)Ap L)as[Aq Gu];split;[exact Aq|rewrite Gu;exact Gs].
Qed.
  Section PTracker.
Variable tgt:funname.
Variable pos:nat.
Definition YdNy(env:list(varname*N))(f:funname)(args:list(exp 64)):bool:=if bool_decide(f=tgt)then match nth_error args pos with Some(Var Local x)=>cmem x 32 env|_=>false end else true.
Fixpoint pb(env:list(varname*N))(p:prog 64):bool:=match p with|Seq a b=>pb env a&&pb(ck(fun k=>keeps_local k a)env)b|If _ a b=>pb env a&&pb env b|While _ b=>pb(ck(fun k=>keeps_local k b)env)b|Dec y _ _ b=>pb(ck(neqv y)env)b|DecCall y _ f args b=>YdNy env f args&&pb(cbdc y f args env)b|panLang.Call o f args=>YdNy env f args&&match o with Some(_,Some(_,(key,h)))=>pb(ck(neqv key)env)h|_=>true end|_=>true end.
Context {F:Type}(b:prog 64)(e:state 64 F).
Hypothesis C:code e=Yi.
Hypothesis HA:forall y sh args tl(s:state 64 F),lreach b e(DecCall y sh(strlit "alloc")args tl)s ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=scratchStart.
Lemma YdNz env p(s:state 64 F)q u:lreach b e p s ->pb env p=true ->cb_ok env s ->lchild p s q u ->exists env',pb env' q=true/\cb_ok env' u.
Proof.
intros At A O L;pose proof(Ydb b e p s C At)as Cs.
destruct L;cbn[pb]in A;repeat rewrite andb_true_iff in A.
- exists(ck(neqv x)env);split;[exact A|apply(YdNm s _ env _ O);intros k K;apply Yhf;exact(Ys1 x k K)].
- exists env;split;[tauto|exact O].
- exists(ck(fun k=>keeps_local k p)env);split;[tauto|apply(YdNm s u env _ O)].
intros k K;exact(YeN k(p,s)K None u H(or_introl eq_refl)).
- exists env;split;[destruct(negb _);tauto|exact O].
- exists(ck(fun k=>keeps_local k p)env);split;[exact A|apply(YdNm s _ env _ O);intros k K;reflexivity].
- exists(ck(fun k=>keeps_local k p)env);split;[cbn[pb];rewrite YdNl;exact A|].
apply(YdNm s u env _ O);intros k K.
rewrite(YeN k(p,dec_clock s)K r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity));reflexivity.
- destruct A as(_&A);exists(ck(neqv key)env);split;[exact A|apply(YdNm s _ env _ O)].
intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity.
- destruct A as(_&A);exists(cbdc key f args env);split;[exact A|].
assert(Keep:cb_ok(ck(neqv key)env)(set_var key val(set_locals(locals s)u))).
{ apply(YdNm s _ env _ O);intros k K;rewrite Yhf by exact(Ys1 key k K);reflexivity. }
destruct(bool_decide(f=strlit "alloc"))eqn:Fa;[|unfold cbdc;rewrite Fa;exact Keep].
apply bool_decide_spec in Fa;subst f;unfold cbdc;rewrite(proj2(bool_decide_spec _)eq_refl).
destruct args as[|a0[|a1 rest]];try exact Keep;destruct a0;try exact Keep.
assert(Ar':extra.OPT_MMAP(eval s)[Const w]=Some[ValWord w])by reflexivity.
destruct(YdMu s u _ body ls rt w val Cs H Ar'(HA key sh _ q s At)H0)as(pp& -> &Bd).
intros x0 c0[Eq|I].
+injection Eq as<- <-;exists pp;split;[cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N0];[reflexivity|contradiction N0;reflexivity]|exact Bd].
+exact(Keep x0 c0 I).
Qed.
Theorem YdO0 env q(u:state 64 F):pb env b=true ->cb_ok env e ->lreach b e q u ->exists env',pb env' q=true/\cb_ok env' u.
Proof.
intros A O R;induction R as[|p s q u R IH L];[exists env;split;assumption|].
destruct IH as(env' &A' &O');exact(YdNz env' p s q u R A' O' L).
Qed.
Corollary YdO1 q(u:state 64 F)args:pb[]b=true ->lreach b e q u ->YN q tgt args ->forall vs o,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs pos=Some(ValWord o) ->w2n o+32<=scratchStart.
Proof.
intros A R Here vs o Ev Nv;destruct(YdO0[]q u A(fun x c I=>match I with end)R)as(env&Aq&O).
assert(S:YdNy env tgt args=true).
{ destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[pb]in Aq;apply andb_true_iff in Aq;tauto. }
unfold YdNy in S;rewrite(proj2(bool_decide_spec _)eq_refl)in S.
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
    End QrB.
Module Qey.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QbA Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaq.
Import RunInvCont.
Import SiteEm QiP PlacedSites Qr0 HandlerFam3 Quw CoreSites2 QcV SiteTracker Qi7 QuY Qj4 Qow Qa6 QeL QrD QwC QaP Qo7 Qbb QpC CoreSites3 Qut QbA.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
  Lemma seq_none {F} p q(s w:state 64 F):evaluate(Seq p q,s)=(None,w) ->exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(None,w).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[r|]m]eqn:P;[injection E as E _;discriminate E|exists m;split;[reflexivity|exact E]].
Qed.
Lemma YEQ {F} k ex(s w:state 64 F):evaluate(Assign Local k ex,s)=(None,w) ->exists v,eval s ex=Some v/\w=set_var k v s.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s ex)as[v|];[|discriminate E].
destruct(is_valid_value _ _ _ _);[|discriminate E];injection E as<-;exists v;split;reflexivity.
Qed.
Lemma YdO2 {F} g p(s w:state 64 F):evaluate(If g p panLang.Skip,s)=(None,w) ->exists gv,eval s g=Some(ValWord gv) /\((gv<>n2w 0/\evaluate(p,s)=(None,w)) \/(gv=n2w 0/\w=s)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[gv]| |]|];try discriminate E;exists gv;split;[reflexivity|].
destruct(bool_decide(gv=n2w 0))eqn:Bd;cbn[negb]in E.
- right;apply bool_decide_spec in Bd;split;[exact Bd|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<-;reflexivity].
- left;split;[intro Z;rewrite(proj2(bool_decide_spec _)Z)in Bd;discriminate Bd|exact E].
Qed.
Lemma cmp_eval {F}(s:state 64 F)c x y(a b:word 64):FLOOKUP(locals s)x=Some(ValWord a) ->FLOOKUP(locals s)y=Some(ValWord b) ->eval s(Cmp c(Var Local x)(Var Local y))=Some(ValWord(if asm.word_cmp c a b then n2w 1 else n2w 0)).
Proof. intros La Lb;cbn[eval];rewrite La,Lb;reflexivity. Qed.
Lemma YdO3(c:asm.cmp)(a b g:word 64):(if asm.word_cmp c a b then n2w 1 else n2w 0)=g ->g<>n2w 0 ->asm.word_cmp c a b=true.
Proof. destruct(asm.word_cmp c a b);[reflexivity|intros<- N;contradiction N;reflexivity]. Qed.
Lemma YdO4(c:asm.cmp)(a b g:word 64):(if asm.word_cmp c a b then n2w 1 else n2w 0)=g ->g=n2w 0 ->asm.word_cmp c a b=false.
Proof. destruct(asm.word_cmp c a b);[intros<- Z;vm_compute in Z;discriminate Z|reflexivity]. Qed.
Lemma Yua {F}(s:state 64 F)k v x:k<>x ->FLOOKUP(locals(set_var k v s))x=FLOOKUP(locals s)x.
Proof. intro N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);[contradiction|reflexivity]. Qed.
Lemma YoU {F}(s:state 64 F)k v:FLOOKUP(locals(set_var k v s))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity]. Qed.
Lemma op_word {F}(s:state 64 F)op es v:eval s(Op op es)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];destruct(extra.OPT_MMAP _ _);[|discriminate];destruct(EVERY _ _);[|discriminate].
destruct(wordLang.word_op _ _)as[w|];[|discriminate];intro E;injection E as<-;exists w;reflexivity.
Qed.
Lemma YdO5 {F}(u z:state 64 F)args p ls rt o a:code u=Yi ->entry_call u(strlit "memcpy")args p ls rt ->YdMr u args a ->evaluate(p,set_locals ls(dec_clock u))=(o,z) ->memory z a=memory u a.
Proof.
intros Cu En Av Run.
exact(YhE p(set_locals ls(dec_clock u))a Cu(YdMs u args p ls rt a Cu En Av)(p,set_locals ls(dec_clock u))(reached_root _ _)(QbA.checked_callee _ _ _ _ _ _ Cu En)o z Run).
Qed.
    Fixpoint nobind(k:varname)(p:prog 64):bool:=match p with|Dec x _ _ b|DecCall x _ _ _ b=>negb(bool_decide(k=x)) &&nobind k b|While _ b=>nobind k b|Seq a b|If _ a b=>nobind k a&&nobind k b|panLang.Call(Some(_,Some(_,(_,h))))_ _=>nobind k h|_=>true end.
Lemma YdO6 {F} k p(s:state 64 F)q u:keeps_local k p&&nobind k p=true ->lchild p s q u ->keeps_local k q&&nobind k q=true/\FLOOKUP(locals u)k=FLOOKUP(locals s)k.
Proof.
intros A L;destruct L;cbn[keeps_local nobind]in A;repeat rewrite andb_true_iff in A.
- split;[apply andb_true_iff;tauto|apply Yhf;intro Q;subst;destruct A as(_&N&_);rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N].
- split;[apply andb_true_iff;tauto|reflexivity].
- split;[apply andb_true_iff;tauto|exact(YeN k(p,s)(proj1(proj1 A))None u H(or_introl eq_refl))].
- split;[destruct(negb _);apply andb_true_iff;tauto|reflexivity].
- split;[apply andb_true_iff;tauto|reflexivity].
- split;[cbn[keeps_local nobind];apply andb_true_iff;tauto|].
exact(YeN k(p,dec_clock s)(proj1 A)r u H2 ltac:(destruct H3 as[-> | ->];[left|right;right];reflexivity)).
- destruct dst as[[[|]nm]|];cbn[keeps_local nobind]in A;repeat rewrite andb_true_iff in A; (split;[apply andb_true_iff;tauto|]);rewrite Yhf;try reflexivity;intro Q;subst;decompose[and]A;match goal with H:negb(bool_decide(@eq _ ?x0 ?x0))=true|- _=>rewrite bool_decide_eq_true_2 in H by reflexivity;discriminate H end.
- split;[apply andb_true_iff;tauto|].
rewrite Yhf;[reflexivity|intro Q;subst;destruct A as(_&N&_);rewrite bool_decide_eq_true_2 in N by reflexivity;discriminate N].
Qed.
Lemma Yjq {F} k root(e:state 64 F)q u:keeps_local k root&&nobind k root=true ->lreach root e q u ->FLOOKUP(locals u)k=FLOOKUP(locals e)k.
Proof.
intros A R;enough(H:keeps_local k q&&nobind k q=true/\FLOOKUP(locals u)k=FLOOKUP(locals e)k)by exact(proj2 H).
induction R as[|p s q u R IH L];[split;[exact A|reflexivity]|].
destruct IH as[Ap Gs];destruct(YdO6 k p s q u Ap L)as[Aq Gu];split;[exact Aq|rewrite Gu;exact Gs].
Qed.
  Fixpoint allcalls(f:funname)(p:prog 64):list(list(exp 64)):=match p with|Dec _ _ _ b|While _ b=>allcalls f b|Seq a b|If _ a b=>allcalls f a++allcalls f b|DecCall _ _ g args b=>(if bool_decide(g=f)then[args]else[])++allcalls f b|panLang.Call k g args=>(if bool_decide(g=f)then[args]else[])++match k with Some(_,Some(_,(_,h)))=>allcalls f h|_=>[]end|_=>[]end.
Lemma YdO7 {F} f p(s:state 64 F)q u:lchild p s q u ->forall x,In x(allcalls f q) ->In x(allcalls f p).
Proof.
destruct 1;intros y I;cbn[allcalls];rewrite ?in_app_iff;auto.
destruct(negb _);auto.
Qed.
Lemma Yf2 {F} f root(e:state 64 F)q u args:lreach root e q u ->YN q f args ->In args(allcalls f root).
Proof.
intros R Here;enough(H:forall x,In x(allcalls f q) ->In x(allcalls f root)).
{ apply H;destruct q;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[allcalls];rewrite bool_decide_eq_true_2 by reflexivity;apply in_or_app;left;left;reflexivity. }
clear Here;induction R as[|p s q u R IH L];[auto|intros x I;exact(IH x(YdO7 f p s q u L x I))].
Qed.
Lemma mmap_nth {A B}(f:A->option B)xs ys k x:extra.OPT_MMAP f xs=Some ys ->nth_error xs k=Some x ->exists y,nth_error ys k=Some y/\f x=Some y.
Proof.
revert ys k;induction xs as[|x0 xs IH];intros ys k M N;[destruct k;discriminate N|].
cbn[extra.OPT_MMAP]in M;destruct(f x0)as[y0|]eqn:E0;[|discriminate M].
destruct(extra.OPT_MMAP f xs)as[ys'|]eqn:M';[|discriminate M];cbn in M;injection M as<-.
destruct k as[|k];cbn in N|-*;[injection N as<-;exists y0;auto|exact(IH ys' k eq_refl N)].
Qed.
  Lemma YdO8 {F} f root(e u:state 64 F)q args k ex vs y:lreach root e q u ->YN q f args ->map(fun a=>nth_error a k)(allcalls f root)=[Some ex] ->extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs k=Some y ->eval u ex=Some y.
Proof.
intros R Here M Av Nv;pose proof(Yf2 f root e q u args R Here)as I.
apply in_map with(f:=fun a=>nth_error a k)in I;rewrite M in I;destruct I as[Nk|[]].
destruct(mmap_nth _ _ _ k ex Av(eq_sym Nk))as(y' &Ny&Ey);rewrite Nv in Ny;injection Ny as<-;exact Ey.
Qed.
  End Qey.
Module Qael.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QlK Qph QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import QaM.
Import Parameters.
Import Qaef QcC QaW Qav QG Qa8P Qph QlK Qi7.
  Definition k_dec:=match YhA with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition YdO9:=match k_dec with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition YdOA:=match YdO9 with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition scan_seq:=match YdOA with Dec _ _ _ q=>q|_=>panLang.Skip end.
Definition scan_part:=match scan_seq with Seq a _=>a|_=>panLang.Skip end.
Definition pop_tail:=match YVp with Seq _ b=>b|_=>panLang.Skip end.
Lemma YdOB:scan_seq=Seq scan_part YXM. Proof. reflexivity. Qed.
Lemma YdOC:YdOA=Dec(strlit "found")One(panLang.Const(n2w 0))scan_seq. Proof. reflexivity. Qed.
Lemma YdOD:YdO9=Dec(strlit "child")One(panLang.Const(n2w 0))YdOA. Proof. reflexivity. Qed.
Definition mP(p:prog 64):bool:=match p with Seq a _=>YdN2 a|_=>false end.
Definition mW(p:prog 64):bool:=match p with If _ _ b=>mP b|_=>false end.
Definition mS(p:prog 64):bool:=match p with Seq _ b=>mW b|_=>false end.
Definition isDec(n:string)(m:prog 64->bool)(p:prog 64):bool:=match p with Dec k _ _ b=>bool_decide(k=strlit n) &&m b|_=>false end.
Definition mF:=isDec "found" mS.
Definition mCh:=isDec "child" mF.
Definition mK:=isDec "k" mCh.
Definition Ywp(m pm:prog 64->bool):Prop:=forallb(Yrn m(fun _=>false))(functions guestAst)=true/\ forallb(YaF(Yip m pm)(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip m pm)(fun _=>true)QG.entry_call=true/\m QG.entry_call=false.
Lemma YdOE {F} m pm(start s:state 64 F)q:Ywp m pm ->code start=Yi ->reached QG.entry_call start q s ->m q=true ->exists p x,reached QG.entry_call start p x/\child_run p x q s/\pm p=true.
Proof.
intros(Dc&Pa&Ex&Rm)C At M.
destruct(Ygi m pm(fun _=>false)Dc Pa QG.entry_call start s q C Ex Rm At M)as(p&x&Rp&Ed& [Ok|(f&args&ls&rt&Bad&_)]);[exists p,x;auto|discriminate Bad].
Qed.
Lemma pin {F} m(start x:state 64 F)p t:code start=Yi ->YeM m QG.entry_call=[t] ->reached QG.entry_call start p x ->m p=true ->p=t.
Proof. intros C G R M;pose proof(Yc3 m QG.entry_call start x p C R M)as I;rewrite G in I;destruct I as[<-|[]];reflexivity. Qed.
  End Qael.
Module Qaem.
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
Import QT QN Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alist.
Import QJ Qgb QmP QmT QbQ QoB QlK QaF1 QaFw QnU.
Definition YdOF:=Yb0v Yb0u(YbrA YhA YaE1 YbGC)guestFn__node_rlp_fill.
Definition YdOG:=Eval vm_compute in match YdOF with Some n=>n|None=>0 end.
Lemma YdOH:YdOF=Some YdOG.
Proof. vm_compute;reflexivity. Qed.
Lemma YdOI {F} root(start:state 64 F):YbGG root start ->YbY root start(Yh guestFn__node_rlp_fill)YdOG.
Proof.
intro Size;refine(YVZ root start _ _(Yb10 root start)_ _ _ YdOH).
cbn[Yh guestFn__node_rlp_fill body reached_loops];repeat split;try exact I.
intros e P;injection P as<-;exact(YbGH root start Size).
Qed.
Definition YdOJ:=fold_left YRi Yb0z(Yb0u|+ (strlit "_mpt_insert_node",Ybvk) |+ (strlit "_mpt_delete_node_body",YbrB) |+ (strlit "_node_rlp_fill",YdOG)).
Definition YdOK:=Eval vm_compute in match YaN YdOJ(strlit "mpt_root")with Some n=>n|None=>0 end.
End Qaem.
Module Qaen.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY Qe4 QjK.
Import HostMemory.
Import FrameIterationWork.
Import Ql4 Qva Qqm QaFx Qaem.
Definition YdOL:=YbsJ Ybvl YdOK Yasp.
Definition YdOM:=Eval vm_compute in match YdOL with Some n=>n|None=>0 end.
End Qaen.
Module Qaeo.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmJ QT QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY Qe4 QyM.
Import HostMemory.
Import FrameIterationWork.
Import Ql4 Qk8 Qyw Qva QaFJ QaFK QyR Qqm Qaen.
Section MappedInverseCertificate.
Variable rollback:prog 64->state 64 HostMemory->Prop.
Hypothesis priced:forall root start,rollback root start ->YbY root start(Yh guestFn_htab_truncate)(8+Yaa9(2^64)).
Local Opaque Ybqv Ybt7 YdOM Ybt8 YbsJ Y9g Ybqy Ybt5.
End MappedInverseCertificate.
End Qaeo.
Module Qaep.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QlK QJ QiN Qp3 QnQ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QlK Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Lemma YdON {F} (s t:state 64 F):child_run(While Yix YhA)s(While Yix YhA)t ->Yb0q Yix s/\clock s<>0/\evaluate(YhA,dec_clock s)=(None,t).
Proof.
intro Edge;inversion Edge;subst;try discriminate.
destruct H6 as[->| ->].
- split;[eexists;split;eassumption|auto].
- exfalso;eapply(Yb1j YhA eq_refl F);eassumption.
Qed.
End Qaep.
Module Qaeq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import Qa7e.
Import alist.
Local Opaque Yi.
Import QaM Qve QrC.
Fixpoint has_walk_tail(p:prog 64):bool:=YbHK p||match p with|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>has_walk_tail b|Seq a b|If _ a b=>has_walk_tail a||has_walk_tail b|_=>false end.
Fixpoint walk_spine(p:prog 64):bool:=match p with|Dec _ _ _ b=>walk_spine b|DecCall _ _ _ _ b=>(negb(YbHK p) ||negb(has_walk_tail b)) &&walk_spine b|Seq a b=>negb(has_walk_tail a) && ((negb(YbHK p) ||negb(has_walk_tail b)) &&walk_spine b) |If _ a b=>negb(has_walk_tail a||has_walk_tail b) |While _ b|Call(Some(_,Some(_,(_,b))))_ _=>negb(has_walk_tail b) |_=>true end.
Definition checked_spine_entry(d:funname*(list(varname*shape)*(prog 64*shape))):=let p:=fst(snd(snd d))in(negb(has_walk_tail p) ||bool_decide(fst d=strlit "_node_rlp_fill")) &&walk_spine p.
Example guest_walk_spines:forallb checked_spine_entry(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Transparent Yi.
Lemma all_spines f ps b rt:FLOOKUP Yi f=Some(ps,(b,rt)) -> (negb(has_walk_tail b)||bool_decide(f=strlit "_node_rlp_fill")) &&walk_spine b=true.
Proof.
change(FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))f=Some(ps,(b,rt)) ->(negb(has_walk_tail b)||bool_decide(f=strlit "_node_rlp_fill")) &&walk_spine b=true).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;pose proof guest_walk_spines as T.
rewrite forallb_forall in T;exact(T _ L).
Qed.
Lemma YdOO {F} (u:state 64 F)p s:caller_path YbHK YDT u p s ->has_walk_tail p=true.
Proof.
induction 1;[reflexivity| | |];cbn[has_walk_tail];rewrite H;cbn;try assumption.
all:apply Bool.orb_true_iff;right;assumption.
Qed.
Definition YdOP {F} (post:state 64 F->Prop)p s:=forall u,caller_path YbHK YDT u p s ->post u.
Lemma clean_buffer_post {F} (post:state 64 F->Prop)p s:has_walk_tail p=false ->YdOP post p s.
Proof. intros Missing u P;pose proof(YdOO u p s P);congruence. Qed.
Lemma YdOQ p:has_walk_tail p=false ->walk_spine p=true.
Proof.
induction p;cbn[has_walk_tail walk_spine];try reflexivity;repeat match goal with|-context[match ?o with _=>_ end]=>destruct o as[o|] ||destruct o end;intros H;repeat rewrite Bool.orb_false_iff in H;intuition;repeat match goal with H:?x=false|-context[?x]=>rewrite H end;cbn;auto.
Qed.
End Qaeq.
Module Qaer.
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
Import Qa7e QG.
Import alist.
Import Qaf.
Local Opaque Yi.
Import QaM Qve QrC Qaeq Qa6Q QnU Qar.
Local Opaque Yi.
Section Transfers.
Context {F:Type} (post:state 64 F->Prop) (start:state 64 F).
Hypothesis finish:forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->YdOP post(Yh guestFn__node_rlp_fill)st.
Definition spine_fact p s:=walk_spine p=true/\YdOP post p s.
Lemma off_spine p s:has_walk_tail p=false ->spine_fact p s.
Proof. intro H;exact(conj(YdOQ p H)(clean_buffer_post post p s H)). Qed.
Lemma enter_spine s f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->reached QG.entry_call start b(set_locals ls(dec_clock s)) ->spine_fact b(set_locals ls(dec_clock s)).
Proof.
intros C(vs&_&L&_)R;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L];destruct(proj1(andb_true_iff _ _)(all_spines _ _ _ _ D))as[Name Sp].
split;[exact Sp|destruct(has_walk_tail p)eqn:Has;[|exact(clean_buffer_post post _ _ Has)]].
cbn in Name;apply bool_decide_spec in Name;subst f;rewrite Yb24 in D;injection D as _<- _;apply finish,R.
Qed.
Theorem every_spine_post p s:code start=Yi ->reached QG.entry_call start p s ->spine_fact p s.
Proof.
intros C R;induction R.
- apply off_spine;reflexivity.
- destruct IHR as[Sp Post];pose proof(YJ _ _ C _ _ R)as Code;destruct H;cbn[walk_spine]in Sp.
+split;[exact Sp|intros dest Path;apply(Post dest);eapply after_dec;[reflexivity|exact H|exact H0|exact Path]].
+apply andb_true_iff in Sp as[No _];apply off_spine,Bool.negb_true_iff,No.
+apply andb_true_iff in Sp as[_ Rest];apply andb_true_iff in Rest as[Safe S].
destruct(YbHK(Seq p q))eqn:Mark.
*cbn in Safe;apply off_spine,Bool.negb_true_iff,Safe.
*split;[exact S|intros dest Path;apply(Post dest);eapply after_seq;eassumption].
+apply Bool.negb_true_iff in Sp;apply Bool.orb_false_iff in Sp as[A B];destruct(negb _);apply off_spine;assumption.
+eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply called_run;eassumption]].
+eapply enter_spine;[exact Code|exact H|eapply reached_child;[exact R|eapply bound_run;eassumption]].
+apply off_spine,Bool.negb_true_iff,Sp.
+apply off_spine;cbn[has_walk_tail YbHK];apply Bool.negb_true_iff,Sp.
+apply off_spine,Bool.negb_true_iff,Sp.
+apply andb_true_iff in Sp as[Safe S];destruct(YbHK(DecCall key sh f args q))eqn:Marked.
*cbn in Safe;apply off_spine,Bool.negb_true_iff,Safe.
*split;[exact S|intros dest Path;apply(Post dest);eapply after_bind;eassumption].
Qed.
Theorem YdOR s:code start=Yi ->reached QG.entry_call start YDT s ->post s.
Proof. intros C Site;exact(proj2(every_spine_post _ _ C Site)s(at_mark YbHK YDT s eq_refl)). Qed.
End Transfers.
Import Qac.
Theorem YdOS {F} (start s:state 64 F):mapped start -> (forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->YZ st) ->reached QG.entry_call start YDT s ->YZ s/\exists q,Ykl s q[q].
Proof.
intros M Sites Visit;eapply(YdOR(fun st=>YZ st/\exists q,Ykl st q[q])start);[|exact(proj1 M)|exact Visit].
intros st R dest Path;destruct(YbHL st dest(path_mapped _ _ _ _ M R) (Sites _ R)Path)as(A&q&node&Stack&_);split;[exact A|exists q;exact Stack].
Qed.
End Qaer.
Module Qaes.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import Qa7e.
Import alist.
Local Opaque Yi.
Import QaM QrC.
Definition YdOT(p:prog 64):=match p with|While _(Dec k _ _ _)=>bool_decide(k=strlit "nd")|_=>false end.
Definition YdOU p child(below:list(prog 64)):=if YdOT child then p::below else below.
Fixpoint walk_parents(p:prog 64):list(prog 64):=match p with|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b|Call(Some(_,Some(_,(_,b))))_ _=>YdOU p b(walk_parents b) |Seq a b|If _ a b=>YdOU p a(walk_parents a)++YdOU p b(walk_parents b) |_=>[]end.
Definition YdOV(d:funname*(list(varname*shape)*(prog 64*shape))):=walk_parents(fst(snd(snd d))).
Definition YdOW(d:funname*(list(varname*shape)*(prog 64*shape))):=negb(YdOT(fst(snd(snd d)))).
Example guest_walk_parents:flat_map YdOV(functions guestAst)=[YDT].
Proof. vm_compute;reflexivity. Qed.
Example walk_is_never_function_body:forallb YdOW(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YdOX p:=forall q,In q(walk_parents p) ->q=YDT.
Local Transparent Yi.
Lemma YdOY f ps b rt:FLOOKUP Yi f=Some(ps,(b,rt)) ->YdOX b/\YdOT b=false.
Proof.
change Yi with(FUPDATE_LIST FEMPTY(functions guestAst)).
rewrite FLOOKUP_FUPDATE_LIST;destruct(ALOOKUP _ _)as[v|]eqn:L;[|discriminate].
intros[= ->];apply ALOOKUP_In in L;apply List.in_rev in L;split.
- intros q InQ;assert(Found:In q(flat_map YdOV(functions guestAst)))by(apply in_flat_map;exists(f,(ps,(b,rt)));split;assumption).
rewrite guest_walk_parents in Found;destruct Found as[Eq|[]];symmetry;exact Eq.
- pose proof walk_is_never_function_body as OK;rewrite forallb_forall in OK;apply Bool.negb_true_iff;exact(OK _ L).
Qed.
Local Opaque Yi.
Definition edge_facts(p:prog 64) (children:list(prog 64)):=forall q,In q children ->q=YDT.
Lemma YdOZ p b:edge_facts p(YdOU p b(walk_parents b)) ->YdOX b/\(YdOT b=true ->p=YDT).
Proof.
unfold edge_facts,YdOU;destruct(YdOT b);intros H;split;try discriminate; [intros q K;apply H;right;exact K|intros;apply H;left;reflexivity|exact H].
Qed.
Lemma YdOa p a b:edge_facts p(YdOU p a(walk_parents a)++YdOU p b(walk_parents b)) -> (YdOX a/\(YdOT a=true ->p=YDT)) /\ (YdOX b/\(YdOT b=true ->p=YDT)).
Proof. intro H;split;apply YdOZ;intros q K;apply H;apply in_or_app;auto. Qed.
End Qaes.
Module Qaet.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QlK QJ QiN QnQ.
Local Opaque evaluate.
Import Ast.
Import Qa7e QG.
Import alist.
Import Qaf.
Local Opaque Yi.
Import QaM.
Import Qaes Qaer Qaep QnU Qa8P QrC Qar.
Lemma YdOb {F} (s:state 64 F)name args b ls rt:code s=Yi ->QJ.entry_call s name args b ls rt ->YdOX b/\YdOT b=false.
Proof.
intros C(vs&Args&L&_);unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi name)as[[ps[p sh]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate];eapply YdOY;exact D.
Qed.
Lemma YdOc {F} (s t:state 64 F)p q:code s=Yi ->YdOX p ->child_run p s q t ->YdOX q/\(YdOT q=true ->p=YDT \/p=q).
Proof.
intros C P Edge;destruct Edge.
- destruct(YdOZ _ _ P);auto.
- destruct(YdOa _ _ _ P)as[[V Parent]_];auto.
- destruct(YdOa _ _ _ P)as[_[V Parent]];auto.
- destruct(YdOa _ _ _ P)as[[V1 Parent1] [V2 Parent2]];destruct(negb _);auto.
- destruct(YdOb _ _ _ _ _ _ C H)as[V N];split;[exact V|congruence].
- destruct(YdOb _ _ _ _ _ _ C H)as[V N];split;[exact V|congruence].
- destruct(YdOZ _ _ P);auto.
- auto.
- destruct(YdOZ _ _ P);auto.
- destruct(YdOZ _ _ P);auto.
Qed.
Lemma YdOd {F} (start s:state 64 F)p:code start=Yi ->reached QG.entry_call start p s ->YdOX p.
Proof.
intros C Site;induction Site;[intros q[]|].
exact(proj1(YdOc _ _ _ _(YJ _ _ C _ _ Site)IHSite H)).
Qed.
Import Qac Qo4.
Definition YdOe {F} (s:state 64 F):=YZ s/\exists sp frames,Ykl s sp frames.
Definition YdOf {F} (start:state 64 F):=forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->YZ st.
Lemma YdOg {F} (start s u:state 64 F)p:mapped start ->YdOf start ->p<>While Yix YhA ->reached QG.entry_call start p s ->child_run p s(While Yix YhA)u ->YdOe u.
Proof.
intros Map Install Different Site Edge;pose proof(proj1 Map)as C.
destruct(YdOc _ _ _ _(YJ _ _ C _ _ Site) (YdOd _ _ _ C Site)Edge)as[_ Parent];destruct(Parent eq_refl)as[->|Eq];[|contradiction].
assert(Eq:u=s)by(inversion Edge;reflexivity).
subst u;destruct(YdOS start s Map Install Site)as(A&q&Stack);split;[exact A|exists q,[q];exact Stack].
Qed.
Lemma YdOh {F} root(start s t:state 64 F)sp frames:reached root start(While Yix YhA)s ->mapped s ->YZ s ->Ykl s sp frames ->Yb0q Yix s ->clock s<>0 ->YbIa root start ->evaluate(YhA,dec_clock s)=(None,t) ->exists next after,Ykl t next after/\YbGE sp next frames after.
Proof.
intros Here Map Arena Stack(w&G&On)Clock Protect Run;destruct frames as[|q rest].
- destruct Stack as(_&_&Top&_).
change(FLOOKUP(locals s)(strlit "top")=Some(ValWord(n2w 0)))in Top.
cbn[Yix YvE eval]in G;rewrite Top in G.
change(Some(ValWord(n2w 0))=Some(ValWord w))in G;injection G as<-;contradiction.
- assert(Body:reached root start YhA(dec_clock s))by(eapply reached_child;[exact Here|eapply while_body_run;eassumption]).
exact(YbIc root start(dec_clock s)t sp q rest Body(proj1 Map)Arena Stack Protect Run).
Qed.
Theorem YdOi {F} (start s:state 64 F):mapped start ->YdOf start ->YbIa QG.entry_call start ->reached QG.entry_call start(While Yix YhA)s ->YdOe s.
Proof.
intros M Init Protect Site;remember(While Yix YhA)as walk eqn:Target in Site.
induction Site as[|p s prog u Prev IH Edge];[discriminate|].
destruct(classical_dec(p=While Yix YhA))as[Same|Other];subst prog.
2:{ exact(YdOg start s u p M Init Other Prev Edge). }
subst p;destruct(YdON s u Edge)as(On&Clock&Run).
destruct(IH eq_refl)as(A&sp&frames&Stack).
pose proof(path_mapped _ _ _ _ M Prev)as Map.
destruct(YdOh _ _ _ _ _ _ Prev Map A Stack On Clock Protect Run)as(next&after&New&_).
split;[exact(YbHF(dec_clock s)u None Map A Run Logic.I)|exists next,after;exact New].
Qed.
Theorem YdOj {F} (start:state 64 F):mapped start ->YdOf start ->YbIa QG.entry_call start ->YbGG QG.entry_call start.
Proof.
intros M Init Protect;split.
- intros s Visit _;exact(proj2(YdOi start s M Init Protect Visit)).
- intros s t sp frames Visit Map Stack On Clock Run _.
exact(YdOh _ _ _ _ _ _ Visit Map(proj1(YdOi start s M Init Protect Visit))Stack On Clock Protect Run).
Qed.
End Qaet.
Module Qaeu.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmJ QT QQ QJ QuK.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qi2 QbY Qe4.
Import HostMemory.
Import FrameIterationWork.
Import QU Qva Qqm QnU Qa8P Qa8M Qa8x Qa90 Qac Qa8L.
Definition YdOk {F} root(start:state 64 F):=forall u sp fr rest,reached root start YXM u ->Ykl u sp(fr::rest) ->forall t,evaluate(YyJ,u)=(None,t) ->exists node,Ya u(strlit "nd")node/\ (YbIU u fr node \/YbKW u fr node \/YbKd u fr node).
Theorem YdOl {F} root(start:state 64 F):mapped start ->YdOk root start ->YbIa root start.
Proof.
intros M Sites u sp fr rest At P t Call.
destruct(Sites _ _ _ _ At P _ Call)as(node&Nd& [Leaf|[Ext|Branch]]); [apply(YbIV u t sp fr rest node)|apply(YbKX u t sp fr rest node)|apply(YbKe u t sp fr rest node)];try assumption;exact(path_mapped _ _ _ _ M At).
Qed.
End Qaeu.
Module Qaev.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QlK QJ QiN.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import QgE.
Import asm.
Import QaM.
Import Parameters.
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
Import Qan QaIk.
Import Qael QaTT QaT8 QaSw QaTR QaTM QaTB QQc QaSn Qcr QiN Qa7s Qr9 QnU Qar QgE Qf8 Qa8K Qzz QcV QQ.
Import Qa2 ProtectedGlobal Qo4 Qaep.
Import QaW QG QlK QJ.
  Definition loop_inv {F}(s:state 64 F)h live kinds:=mapped s/\YZ s/\ Yb6 s Yc1 Yc0 YG/\ exists sp frames hp,Ykl s sp frames/\Ydq s h hp live kinds/\indexed_node_data s h live kinds/\ Y5K s frames hp live kinds.
Definition YRg:prog 64:=While Yix YhA.
Definition YdOm:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "top");panLang.Const(n2w 8)]).
Definition k_read:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "nd");panLang.Const(n2w 0)]).
Lemma YdOn:YhA=Dec(strlit "nd")One YdOm k_dec. Proof. reflexivity. Qed.
Lemma k_eq2:k_dec=Dec(strlit "k")One k_read YdO9. Proof. reflexivity. Qed.
Lemma YdOo:scan_part=Yrf. Proof. reflexivity. Qed.
Definition mR:=isDec "nd" mK.
Definition mL(p:prog 64):bool:=match p with While _ b=>mR b|_=>false end.
Local Example back_checks2:Ywp mW mS/\Ywp mS mF/\Ywp mF mCh/\Ywp mCh mK/\Ywp mK mR/\Ywp mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:YeM mS QG.entry_call=[scan_seq] /\YeM mF QG.entry_call=[YdOA] /\ YeM mCh QG.entry_call=[YdO9] /\YeM mK QG.entry_call=[k_dec] /\ YeM mR QG.entry_call=[YhA] /\YeM mL QG.entry_call=[YRg].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F)vnd vk:=set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).
Theorem chain_finish_data {F}(w u:state 64 F)h live kinds vnd vk:loop_inv w h live kinds ->eval(dec_clock w)YdOm=Some vnd ->eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk ->evaluate(Yrf,pre_scan(dec_clock w)vnd vk)=(None,u) ->forall sp fr rest,Ykl u sp(fr::rest) ->exists node,Ya u(strlit "nd")node/\YJT u fr node.
Proof.
intros(M&Ar&Lay&sp0&frames0&hp&Pk&Pool&Typed&Frames)En Ek Scan sp fr rest Pu.
destruct frames0 as[|fr0 rest0].
{ exfalso;pose proof Pk as(_&_&Top&_);cbn[YzZ]in Top.
pose proof Pu as(_&_&Tu&Lu);cbn[YzZ]in Tu;destruct Lu as(_&Nz&_).
assert(Keep:FLOOKUP(locals u)Ybw=FLOOKUP(locals(pre_scan(dec_clock w)vnd vk))Ybw)by exact(YeN Ybw(Yrf,_)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl)).
unfold Ya in Top,Tu;rewrite Tu in Keep;unfold pre_scan,Ybw in Keep;cbn[set_var set_locals locals]in Keep.
rewrite !FLOOKUP_UPDATE in Keep;cbn in Keep;change(FLOOKUP(locals w)(strlit "top")=Some(ValWord(n2w 0)))in Top;rewrite Top in Keep.
injection Keep as Eq;exact(Nz Eq). }
destruct Frames as((LowFr&Room&n&i&Inn&Bi&Ncell&Cur&Data) &Wait).
pose proof Pool as(_&_&_&Hp&_&_&_&_&_&_&_&_&Graph&_).
pose proof Pk as(G&Low&Top&Links);cbn[YzZ]in Top.
assert(Top0:Ya(dec_clock w)Ybw fr0)by exact Top.
pose proof(YvL _ _ fr0 8 n vnd Top0 Ncell En)as ->.
pose proof(proj1(Graph n Inn))as Tg;destruct(memory w n)as[tag]eqn:N;change(tag=YmN(kinds n))in Tg;subst tag.
assert(Ndw:Ya(set_var(strlit "nd")(ValWord n)(dec_clock w))(strlit "nd")n)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Kv:vk=ValWord(YmN(kinds n)))by(apply(YvL _ _ n 0 _ _ Ndw);[rewrite(proj1 WORD_ADD_0);exact N|exact Ek]).
subst vk;set(en:=pre_scan(dec_clock w)(ValWord n)(ValWord(YmN(kinds n))))in Scan.
assert(K:Ya en Ybw fr0/\Ya en(strlit "nd")n/\Ya en(strlit "k")(YmN(kinds n)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,pre_scan,Ybw,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Me:mapped en)by exact M.
assert(Pack:Ykl en sp0(fr0::rest0))by(exact(conj G(conj Low(conj T Links)))).
destruct Ar as(hp' &fp&sp' & (H' &Fp&Sp') &Ord).
rewrite Hp in H';injection H' as<-;rewrite G in Sp';injection Sp' as<-.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(scan_indexed_frame en u h hp sp0 live kinds fr0 rest0 n i Me Pack Pool Typed Al Cap Inn Nd Kind Zero Ncell Cur Bi Data Scan)as(Du&_).
destruct(scan_indexed_pool en u h hp sp0 live kinds fr0 rest0 Me Pack Pool Typed Al Cap Scan)as(Su&Pu' &Tu&_).
destruct(YcfI en u hp fp sp0 fr0 rest0 live kinds Me(conj Hp(conj Fp G))Ord Pack Lay Wait Scan)as(Au&Lu&_&_).
pose proof Pu as(_&_&Tf&_);pose proof Su as(_&_&Tf0&_);cbn[YzZ]in Tf,Tf0.
assert(fr=fr0)as ->by(unfold Ya in Tf,Tf0;rewrite Tf in Tf0;injection Tf0 as ->;reflexivity).
assert(Mu:mapped u)by exact(YI _ _ _ _ Scan Me).
exists n;split.
- unfold Ya;rewrite(YeN(strlit "nd")(Yrf,en)ltac:(vm_compute;reflexivity)None u Scan(or_introl eq_refl));exact Nd.
- exact(resume_indexed_frame u h hp fp sp0 fr0 n live kinds Mu Au Ord Pu' Tu Inn Lu Du).
Qed.
  Local Example walk_sponge:call_global_check(strlit "keccak_st")(preserves_key(strlit "keccak_st")8)YhA=true/\ call_global_check(strlit "keccak_pad")(preserves_key(strlit "keccak_pad")8)YhA=true.
Proof. vm_compute;split;reflexivity. Qed.
  Theorem loop_inv_step {F}(w u:state 64 F)h live kinds:loop_inv w h live kinds ->child_run YRg w YRg u ->loop_inv u h live kinds.
Proof.
intros(M&Ar&Lay&sp&frames&hp&Pk&Pool&Typed&Frames)Edge.
destruct(YdON w u Edge)as(_&_&Run).
assert(Md:mapped(dec_clock w))by exact M.
destruct frames as[|fr rest].
{ exfalso;destruct(YdON w u Edge)as((g&Eg&Ng) &_&_);pose proof Pk as(_&_&Top&_);cbn[YzZ]in Top.
unfold Yix,YvE in Eg;cbn[eval]in Eg;unfold Ya,Ybw in Top;rewrite Top in Eg.
vm_compute in Eg;injection Eg as<-;apply Ng;reflexivity. }
destruct(indexed_encoding_row(dec_clock w)u h hp h sp fr rest live kinds Md Ar Pk Pool Typed Frames(N.le_refl _)Lay Run)as(frames' &ptr&next&Pk' &Pool' &Typed' &Frames' &_).
destruct walk_sponge as(Cs&Cp).
split;[exact(YI _ _ _ _ Run Md)|split;[exact(YbHF(dec_clock w)u None Md Ar Run Logic.I)|]].
split;[unfold Yb6 in*;rewrite(YbN _ _(YbK(strlit "keccak_st")8)YhA Cs(dec_clock w)u _(proj1 Md)Run), (YbN _ _(YbK(strlit "keccak_pad")8)YhA Cp(dec_clock w)u _(proj1 Md)Run);exact Lay|].
exists ptr,frames',next;exact(conj Pk'(conj Pool'(conj Typed' Frames'))).
Qed.
  End Qaev.
Module Qaew.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import Qq9.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QrC QaSR QG QaSi QaT0 Qzz.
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
Import QN QT Qbb QaIk QaSj Qq9 QJ QaSi.
Import Parameters.
Import QaT1 Qzz Qaev Qael QcC QaW QrC Qq9 QaT0 QlG QJ QG QeL.
  Definition FB:=Yh guestFn__node_rlp_fill.
Definition fr_dec:=match FB with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Definition st0:=match YbHJ with Seq a _=>a|_=>panLang.Skip end.
Definition rb1:=match YbHJ with Seq _ b=>b|_=>panLang.Skip end.
Definition st8:=match rb1 with Seq a _=>a|_=>panLang.Skip end.
Definition rb2:=match rb1 with Seq _ b=>b|_=>panLang.Skip end.
Definition st16:=match rb2 with Seq a _=>a|_=>panLang.Skip end.
Definition rb3:=match rb2 with Seq _ b=>b|_=>panLang.Skip end.
Definition beg:=match rb3 with Seq a _=>a|_=>panLang.Skip end.
Definition YdK4:=match rb3 with Seq _ b=>b|_=>panLang.Skip end.
Definition tail2:=match YDT with Seq _ b=>b|_=>panLang.Skip end.
Lemma fb_eq:FB=DecCall(strlit "mark")One(strlit "scratch_mark")[]fr_dec. Proof. reflexivity. Qed.
Lemma YdOp:fr_dec=DecCall(strlit "fr")One(strlit "scratch_alloc")[panLang.Const(n2w 48)]YbHJ. Proof. reflexivity. Qed.
Lemma rb_eq:YbHJ=Seq st0 rb1. Proof. reflexivity. Qed.
Lemma rb1_eq:rb1=Seq st8 rb2. Proof. reflexivity. Qed.
Lemma rb2_eq:rb2=Seq st16 rb3. Proof. reflexivity. Qed.
Lemma rb3_eq:rb3=Seq beg YdK4. Proof. reflexivity. Qed.
Lemma top_eq:YdK4=Dec(strlit "top")One(Var Local(strlit "fr"))YDT. Proof. reflexivity. Qed.
Lemma lt_eq:YDT=Seq YRg tail2. Proof. reflexivity. Qed.
Lemma YdOq:YbHA=Seq st0(Seq st8(Seq st16 beg)). Proof. reflexivity. Qed.
Lemma YdOr:fill_encoding_loop=YRg. Proof. reflexivity. Qed.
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
Local Example first_checks:Ywp gLT gTop/\Ywp gTop gR3/\Ywp gR3 gR2/\Ywp gR2 gR1/\Ywp gR1 gR0/\ Ywp gR0 gFr/\Ywp gFr gMk/\forallb(Yrn mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:YeM gLT QG.entry_call=[YDT] /\YeM gTop QG.entry_call=[YdK4] /\ YeM gR3 QG.entry_call=[rb3] /\YeM gR2 QG.entry_call=[rb2] /\YeM gR1 QG.entry_call=[rb1] /\ YeM gR0 QG.entry_call=[YbHJ] /\YeM gFr QG.entry_call=[fr_dec] /\YeM gMk QG.entry_call=[FB] /\ YeM sBad QG.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YdOs {F}(s:state 64 F)f args ls rt:code s=Yi ->QJ.entry_call s f args YRg ls rt ->False.
Proof.
intros C En;destruct first_checks as(_&_&_&_&_&_&_&DcL).
pose proof(Yb31 mL(fun _=>false)DcL s f args YRg ls rt C En eq_refl)as Bad;discriminate Bad.
Qed.
  Lemma YdOt {F}(start s u:state 64 F)p:code start=Yi ->p<>YRg ->reached QG.entry_call start p s ->child_run p s YRg u ->p=YDT/\u=s.
Proof.
intros C Other Rp Edge;destruct first_checks as(_&_&_&_&_&_&_&DcL);destruct first_sites as(S1&_&_&_&_&_&_&_&SB).
inversion Edge;subst.
all:try solve[exfalso;pose proof(Yc3 sBad _ _ _ _ C Rp ltac:(vm_compute;reflexivity))as I;rewrite SB in I;exact I].
all:try solve[exfalso;match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(Yb31 mL(fun _=>false)DcL _ _ _ _ _ _(YJ _ _ C _ _ Rp)En ltac:(vm_compute;reflexivity))as Bad;discriminate Bad end].
all:try solve[exfalso;apply Other;assumption].
all:try solve[split;[exact(pin _ _ _ _ _ C S1 Rp ltac:(vm_compute;reflexivity))|reflexivity]].
all:try solve[exfalso;match goal with H:(if ?c then _ else _)=YRg|- _=>destruct c;subst end;pose proof(Yc3 sBad _ _ _ _ C Rp ltac:(cbn[sBad];apply Bool.orb_true_iff;first[left;vm_compute;reflexivity|right;vm_compute;reflexivity]))as I;rewrite SB in I;exact I].
all:try solve[exfalso;apply Other;reflexivity].
all:exfalso;match goal with Rx:reached _ _ _ ?x,En:QJ.entry_call ?x _ _ _ _ _|- _=>exact(YdOs _ _ _ _ _(Qaf.YJ _ _ C _ _ Rx)En)end.
Qed.
  End Qaew.
Module Qaex.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QlK QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QlK Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal QnU.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QrC QQ QaSR Qar QG Qr9 QaSi QaT0 Qzz Qan.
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
Import QN QT QU QQ Qbb QaIk QaSj Qcr Qar QnU Qa8P Qr9 QJ Qa8L QaSi Qan.
Import Parameters.
Import QaT1 Qzz QcC QaW QrC QaT0 QlG QJ QG QeL QaTW Qa7s Qael Qaev Qaew.
Local Example first_checks:Ywp gLT gTop/\Ywp gTop gR3/\Ywp gR3 gR2/\Ywp gR2 gR1/\Ywp gR1 gR0/\ Ywp gR0 gFr/\Ywp gFr gMk/\forallb(Yrn mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:YeM gLT QG.entry_call=[YDT] /\YeM gTop QG.entry_call=[YdK4] /\ YeM gR3 QG.entry_call=[rb3] /\YeM gR2 QG.entry_call=[rb2] /\YeM gR1 QG.entry_call=[rb1] /\ YeM gR0 QG.entry_call=[YbHJ] /\YeM gFr QG.entry_call=[fr_dec] /\YeM gMk QG.entry_call=[FB] /\ YeM sBad QG.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:Ywp mW mS/\Ywp mS mF/\Ywp mF mCh/\Ywp mCh mK/\Ywp mK mR/\Ywp mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:YeM mS QG.entry_call=[scan_seq] /\YeM mF QG.entry_call=[YdOA] /\ YeM mCh QG.entry_call=[YdO9] /\YeM mK QG.entry_call=[k_dec] /\ YeM mR QG.entry_call=[YhA] /\YeM mL QG.entry_call=[YRg].
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition pre_scan{F}(s:state 64 F)vnd vk:=set_var(strlit "found")(ValWord(n2w 0))(set_var(strlit "child")(ValWord(n2w 0))(set_var(strlit "k")vk(set_var(strlit "nd")vnd s))).
  Definition typed_fill_entry {F}(e:state 64 F):=exists h node,mapped e/\YZ e/\Ya e(strlit "node")node/\ typed_encoding_root e h node/\Yb6 e Yc1 Yc0 YG.
Definition YdOu {F}(e:state 64 F):=forall u sp fr rest,reached FB e YXM u ->Ykl u sp(fr::rest) ->forall t,evaluate(YyJ,u)=(None,t) ->exists node,Ya u(strlit "nd")node/\YJT u fr node.
  Theorem YdOv {F}(start u:state 64 F):code start=Yi ->reached QG.entry_call start YXM u ->exists w vnd vk,reached QG.entry_call start YRg w/\eval(dec_clock w)YdOm=Some vnd/\ eval(set_var(strlit "nd")vnd(dec_clock w))k_read=Some vk/\evaluate(Yrf,pre_scan(dec_clock w)vnd vk)=(None,u) /\ (forall r(st:state 64 F),reached r st YRg w ->reached r st YXM u).
Proof.
intros C R;destruct back_checks2 as(B3&B4&B5&B6&B7&B8);destruct site_checks2 as(S3&S4&S5&S6&S7&S8).
destruct(YdOE _ _ start _ _ B3 C R ltac:(vm_compute;reflexivity))as(p3&x3&R3&E3&M3).
pose proof(pin _ _ _ _ _ C S3 R3 M3)as ->;pose proof E3 as E3c;rewrite YdOB in E3;inversion E3 as[| |? ? ? ? Scan| | | | | | |];subst.
destruct(YdOE _ _ start _ _ B4 C R3 ltac:(vm_compute;reflexivity))as(p4&x4&R4&E4&M4).
pose proof(pin _ _ _ _ _ C S4 R4 M4)as ->;pose proof E4 as E4c;rewrite YdOC in E4;inversion E4 as[? ? ? ? ? v4 Ev4 _| | | | | | | | |];subst.
destruct(YdOE _ _ start _ _ B5 C R4 ltac:(vm_compute;reflexivity))as(p5&x5&R5&E5&M5).
pose proof(pin _ _ _ _ _ C S5 R5 M5)as ->;pose proof E5 as E5c;rewrite YdOD in E5;inversion E5 as[? ? ? ? ? v5 Ev5 _| | | | | | | | |];subst.
destruct(YdOE _ _ start _ _ B6 C R5 ltac:(vm_compute;reflexivity))as(p6&x6&R6&E6&M6).
pose proof(pin _ _ _ _ _ C S6 R6 M6)as ->;pose proof E6 as E6c;rewrite k_eq2 in E6;inversion E6 as[? ? ? ? ? vk Ek _| | | | | | | | |];subst.
destruct(YdOE _ _ start _ _ B7 C R6 ltac:(vm_compute;reflexivity))as(p7&x7&R7&E7&M7).
pose proof(pin _ _ _ _ _ C S7 R7 M7)as ->;pose proof E7 as E7c;rewrite YdOn in E7;inversion E7 as[? ? ? ? ? vnd Enw _| | | | | | | | |];subst.
destruct(YdOE _ _ start _ _ B8 C R7 ltac:(vm_compute;reflexivity))as(p8&x8&R8&E8&M8).
pose proof(pin _ _ _ _ _ C S8 R8 M8)as ->;pose proof E8 as E8c;unfold YRg in E8;inversion E8;subst.
cbn[eval]in Ev4,Ev5;injection Ev4 as<-;injection Ev5 as<-.
exists x8,vnd,vk;split;[exact R8|split;[exact Enw|split;[exact Ek|split;[rewrite<-YdOo;exact Scan|]]]].
intros r st Rw.
eapply reached_child;[|exact E3c].
eapply reached_child;[|exact E4c].
eapply reached_child;[|exact E5c].
eapply reached_child;[|exact E6c].
eapply reached_child;[|exact E7c].
eapply reached_child;[exact Rw|exact E8c].
Qed.
      Definition YdOw {F}(start:state 64 F):=forall e,reached QG.entry_call start FB e ->mapped e/\YZ e/\Yb6 e Yc1 Yc0 YG.
Definition typed_root_entry {F}(e:state 64 F):=exists h node,Ya e(strlit "node")node/\typed_encoding_root e h node.
End Qaex.
Module Qaey.
Import Base Classical.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaf Qey QT QN QJ Qaq SiteTracker QG.
Definition YdOx f(d:funname*(list(varname*shape)*(prog 64*shape))) :=match allcalls f(fst(snd(snd d)))with[]=>[]|_=>[fst d]end.
Definition guest_callers f:=flat_map(YdOx f)(functions guestAst).
Lemma YdOy fs g ps b rt f args:FLOOKUP(FUPDATE_LIST FEMPTY fs)g=Some(ps,(b,rt)) ->In args(allcalls f b) ->In g(flat_map(YdOx f)fs).
Proof.
intros D Site;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V.
apply in_flat_map;exists(g,(ps,(b,rt)));split;[exact V|].
unfold YdOx;cbn[fst snd];destruct(allcalls f b);[contradiction|now left].
Qed.
Local Opaque guestAst.
Theorem YdOz {F} root(start caller:state 64 F)q f args g params body result:code start=Yi ->allcalls f root=[] ->guest_callers f=[g] ->FLOOKUP Yi g=Some(params,(body,result)) ->reached root start q caller ->YN q f args ->exists site before xs ls,reached root start site before/\YN site g xs/\ QJ.entry_call before g xs body ls result/\lreach body(set_locals ls(dec_clock before))q caller.
Proof.
intros C Init Only Decl At Here.
destruct(YPj _ _ _ _ At)as[Local|(p&s&name&xs&b&ls&rt&Path&Call&Enter&Local)].
{ pose proof(Yf2 _ _ _ _ _ _ Local Here)as I;now rewrite Init in I. }
pose proof Enter as(vs&_&L&_);unfold lookup_code in L;rewrite(YJ _ _ C _ _ Path)in L.
destruct(FLOOKUP Yi name)as[[ps[pc sh]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate].
assert(DF:FLOOKUP(FUPDATE_LIST FEMPTY(functions guestAst))name=Some(ps,(pc,sh)))by exact D.
pose proof(YdOy(functions guestAst)_ _ _ _ _ _ DF(Yf2 _ _ _ _ _ _ Local Here))as Member.
change(In name(guest_callers f))in Member;rewrite Only in Member;destruct Member as[Eq|[]];subst name;rewrite Decl in D;injection D as<- <- <-.
exists p,s,xs,ls;auto.
Qed.
Example reflected_fill_callers:guest_callers(strlit "_node_rlp_fill")=[strlit "node_rlp"] /\ guest_callers(strlit "node_rlp")=[strlit "node_hash"] /\ guest_callers(strlit "node_hash")=[strlit "mpt_root"].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Abbreviation rlp_name:=(strlit "node_rlp").
Local Abbreviation hash_name:=(strlit "node_hash").
Local Abbreviation YdP0:=(strlit "mpt_root").
Local Abbreviation fill_name:=(strlit "_node_rlp_fill").
Example wrapper_decls:FLOOKUP Yi rlp_name=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])) /\ FLOOKUP Yi hash_name=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)) /\ FLOOKUP Yi YdP0=Some([(strlit "m",One);(strlit "out",One)],(Yh guestFn_mpt_root,One)).
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YdP1 {F}(start caller:state 64 F)q args:code start=Yi ->reached QG.entry_call start q caller ->YN q fill_name args ->exists root_entry hash_site hash_caller YdP2 hash_locals YdP3 rlp_caller rlp_args rlp_locals,reached QG.entry_call start(Yh guestFn_mpt_root)root_entry/\ lreach(Yh guestFn_mpt_root)root_entry hash_site hash_caller/\ YN hash_site hash_name YdP2/\ QJ.entry_call hash_caller hash_name YdP2(Yh guestFn_node_hash)hash_locals One/\ lreach(Yh guestFn_node_hash)(set_locals hash_locals(dec_clock hash_caller))YdP3 rlp_caller/\ YN YdP3 rlp_name rlp_args/\ QJ.entry_call rlp_caller rlp_name rlp_args(Yh guestFn_node_rlp)rlp_locals(Comb[One;One]) /\ lreach(Yh guestFn_node_rlp)(set_locals rlp_locals(dec_clock rlp_caller))q caller.
Proof.
intros C At Here;destruct reflected_fill_callers as(R&H&T);destruct wrapper_decls as(DR&DH&DT).
destruct(YdOz QG.entry_call start caller q fill_name args _ _ _ _ C eq_refl R DR At Here)as(r&v&ra&rl&AR&CR&ER&LR).
destruct(YdOz QG.entry_call start v r rlp_name ra _ _ _ _ C eq_refl H DH AR CR)as(h&u&ha&hl&AH&CH&EH&LH).
destruct(YdOz QG.entry_call start u h hash_name ha _ _ _ _ C eq_refl T DT AH CH)as(p&z&xs&ls&AP&CP&EP&LP).
exists(set_locals ls(dec_clock z)),h,u,ha,hl,r,v,ra,rl.
split;[|auto 8].
refine(reached_child _ _ _ _ _ _ AP _).
destruct p;cbn[YN]in CP;try contradiction;destruct CP as[-> ->];first[eapply called_run;exact EP|eapply bound_run;exact EP].
Qed.
End Qaey.
Module Qaez.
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
Import QaW2 QaTJ QN QT QU Qtw Qbk Qbw.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YdP4 {F}(s:state 64 F)e:eval s(Cmp Equal e(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->exists w,eval s e=Some(ValWord w) /\w<>n2w 0.
Proof.
cbn[eval];destruct(eval s e)as[[[w]| |]|];try discriminate;intros Test.
exists w;split;[reflexivity|intros ->;discriminate Test].
Qed.
Lemma YdP5 {F}(s:state 64 F)e:eval s(Cmp NotEqual e(panLang.Const(n2w 0)))=Some(ValWord(n2w 0)) ->eval s e=Some(ValWord(n2w 0)).
Proof.
cbn[eval];destruct(eval s e)as[[[w]| |]|];try discriminate;cbn[ValWord word_cmp].
destruct(bool_decide(w=n2w 0))eqn:Z;[apply bool_decide_spec in Z;now subst|discriminate].
Qed.
Theorem YdP6 {F}(s t:state 64 F)child ret:Ya s(strlit "child")child ->ret<>ValWord(n2w 0) ->evaluate(Yh guestFn__node_needs_rlp,s)=(Some(panSem.Return ret),t) ->child<>n2w 0/\memaddrs s child/\memory s child<>panSem.Word(n2w 0) /\ memaddrs s(child+n2w 8)%w/\memory s(child+n2w 8)%w=panSem.Word(n2w 0).
Proof.
intros Child Non Run.
destruct(YclE _ _ _ _ _ Non Run)as(G1&Rest).
destruct(YclE _ _ _ _ _ Non Rest)as(G2&Last).
destruct(YclE _ _ _ _ _ Non Last)as(G3&_).
destruct(YdP4 _ _ G1)as(c&Read&C);change(Ya s(strlit "child")c)in Read.
unfold Ya in Read;rewrite Child in Read;injection Read as<-.
destruct(YdP4 _ _ G2)as(tag&Read&NZ).
destruct(Yb5l _ _ _ Read)as(a&Addr&Dom&Value).
change(eval s(increment(strlit "child")(n2w 0))=Some(ValWord a))in Addr.
rewrite(Ybg s _ _(n2w 0)Child),(proj1 WORD_ADD_0)in Addr;injection Addr as<-.
destruct(Yb5l _ _ _(YdP5 _ _ G3))as(b&B&Bd&Cell).
change(eval s(increment(strlit "child")(n2w 8))=Some(ValWord b))in B.
rewrite(Ybg s _ _(n2w 8)Child)in B;injection B as<-.
split;[exact C|split;[exact Dom|split;[rewrite Value;congruence|auto]]].
Qed.
Theorem YdP7 {F}(s t:state 64 F)child found:code s=Yi ->Ya s(strlit "child")child ->evaluate(YcfM,s)=(None,t) ->Ya t(strlit "found")found ->found<>n2w 0 ->child<>n2w 0/\memaddrs s child/\memory s child<>panSem.Word(n2w 0) /\ memaddrs s(child+n2w 8)%w/\memory s(child+n2w 8)%w=panSem.Word(n2w 0).
Proof.
intros C Ch Run Fd Non.
destruct(Ydi s t(Some(strlit "found"))_ _ Run)as(pc&ls&sh&ret&u& (vs&A&L&_) &Body&_&Loc).
cbn[extra.OPT_MMAP eval]in A;rewrite Ch in A;injection A as<-.
rewrite C in L;assert(D:FLOOKUP Yi(strlit "_node_needs_rlp")=Some([(strlit "child",One)],(Yh guestFn__node_needs_rlp,One)))by(vm_compute;reflexivity).
destruct(Yeb _ _ _ _ _ _ _ _ D L)as(m& [= <-] &Arg& ->).
unfold Ya in Fd;rewrite Loc in Fd;cbn[YE8]in Fd;rewrite FLOOKUP_UPDATE in Fd;injection Fd as ->.
apply(YdP6(set_locals ls(dec_clock s))u child(ValWord found));[exact Arg|intro Eq;apply Non;now injection Eq|exact Body].
Qed.
End Qaez.
Module Qaf0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qey QT QN QJ Qaq SiteTracker QrD QeL Qoa Q1e Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma YdP8 {F} g early tail(s u:state 64 F)q f args:lreach(Seq(If g early panLang.Skip)tail)s q u ->YN q f args ->ends_in_return early=true ->allcalls f(If g early panLang.Skip)=[] ->eval s g=Some(ValWord(n2w 0)) /\lreach tail s q u.
Proof.
intros At Here Stops Empty;destruct(lreach_seq _ _ _ _ _ At)as[(-> &_)|[Inside|(v&Guard&Rest)]].
- contradiction.
- pose proof(Yf2 _ _ _ _ _ _ Inside Here)as I;now rewrite Empty in I.
- rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate Guard.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Guard.
+apply bool_decide_spec in Z;subst w;rewrite evaluate_eqn in Guard;injection Guard as<-;auto.
+exfalso;exact(YbIs early Stops s v Guard).
Qed.
Local Lemma YdP9 {F} k sh name xs tail(s u:state 64 F)q args:lreach(DecCall k sh name xs tail)s q u ->YN q name args ->allcalls name tail=[] ->u=s/\args=xs.
Proof.
intros At Here Empty;destruct(Yl9 _ _ _ _ _ _ _ _ At)as[(-> & ->)|(b&ls&rt&val&z&_&_&_&Inside)].
- destruct Here as[_ ->];auto.
- pose proof(Yf2 _ _ _ _ _ _ Inside Here)as I;now rewrite Empty in I.
Qed.
Theorem YdPA {F}(en caller:state 64 F)q args:lreach(Yh guestFn_mpt_root)en q caller ->YN q(strlit "node_hash")args ->exists v,eval en(panLang.Load One(increment(strlit "m")(n2w 0)))=Some v/\ caller=set_var(strlit "root")v en/\args=[Var Local(strlit "root")] /\v<>ValWord(n2w 0).
Proof.
intros At Here;cbn[Yh guestFn_mpt_root body]in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(-> &_)|(v&R&Tail)];[contradiction|].
destruct(YdP8 _ _ _ _ _ _ _ _ Tail Here eq_refl eq_refl)as(G&ToHash).
destruct(YdP9 _ _ _ _ _ _ _ _ _ ToHash Here eq_refl)as(S&A).
exists v;split;[exact R|split;[exact S|split;[exact A|]]].
intro Eq;subst v;cbn[eval set_var set_locals locals]in G;rewrite FLOOKUP_UPDATE in G;discriminate G.
Qed.
Import Qaez.
Theorem YdPB {F}(en caller:state 64 F)q args:lreach(Yh guestFn_node_hash)en q caller ->YN q(strlit "node_rlp")args ->eval en(panLang.Load One(increment(strlit "node")(n2w 24)))=Some(ValWord(n2w 0)) /\ caller=set_var(strlit "cached")(ValWord(n2w 0))en/\args=[Var Local(strlit "node")].
Proof.
intros At Here;cbn[Yh guestFn_node_hash body]in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(-> &_)|(v&R&Tail)];[contradiction|].
destruct(YdP8 _ _ _ _ _ _ _ _ Tail Here eq_refl eq_refl)as(G&ToRlp).
pose proof(YdP5 _ _ G)as Zero.
cbn[eval set_var set_locals locals]in Zero;rewrite FLOOKUP_UPDATE in Zero;injection Zero as ->.
destruct(YdP9 _ _ _ _ _ _ _ _ _ ToRlp Here eq_refl)as(S&A).
auto.
Qed.
Import QrZ.
Local Lemma YdPC {F} g args(s t:state 64 F):code s=Yi ->evaluate(If g(Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip,s)=(None,t) ->eval s g=Some(ValWord(n2w 0)).
Proof.
intros C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|]eqn:G;try discriminate E.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in E.
- apply bool_decide_spec in Z;now subst.
- exfalso;exact(Y8o s t args None C E Logic.I).
Qed.
Theorem YdPD {F}(en caller:state 64 F)q args:code en=Yi ->lreach(Yh guestFn_node_rlp)en q caller ->YN q(strlit "_node_rlp_fill")args ->eval en(panLang.Load One(increment(strlit "node")(n2w 8)))=Some(ValWord(n2w 0)) /\ (exists tag,eval(set_var(strlit "cached")(ValWord(n2w 0))en)(panLang.Load One(increment(strlit "node")(n2w 0)))=Some(ValWord tag) /\ tag<>n2w 0) /\ caller=set_var(strlit "cached")(ValWord(n2w 0))en/\args=[Var Local(strlit "node")].
Proof.
intros C At Here;cbn[Yh guestFn_node_rlp body]in At.
destruct(lreach_dec _ _ _ _ _ _ _ At)as[(-> &_)|(v&R&Tail)];[contradiction|].
destruct(YdP8 _ _ _ _ _ _ _ _ Tail Here eq_refl eq_refl)as(G&ToCheck).
pose proof(YdP5 _ _ G)as Zero.
cbn[eval set_var set_locals locals]in Zero;rewrite FLOOKUP_UPDATE in Zero;injection Zero as ->.
destruct(lreach_seq _ _ _ _ _ ToCheck)as[(-> &_)|[Inside|(w&Guard&Rest)]];[contradiction| |].
{ pose proof(Yf2 _ _ _ _ _ _ Inside Here)as I;exact(False_rect _ I). }
pose proof(YdP4 _ _(YdPC _ _(set_var(strlit "cached")(ValWord(n2w 0))en)w C Guard))as Tag.
pose proof(YID _ _(set_var(strlit "cached")(ValWord(n2w 0))en)_ C Guard)as ->.
destruct(lreach_seq _ _ _ _ _ Rest)as[(-> &_)|[Inside|(w&_&End)]];[contradiction| |].
- destruct(lreach_first _ _ _ _ Inside)as[(-> & ->)|(b&u&Edge&_)];[|inversion Edge].
destruct Here as[_ ->];auto.
- pose proof(Yf2 _ _ _ _ _ _ End Here)as I;exact(False_rect _ I).
Qed.
End Qaf0.
Module Qaf1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaey Qaf0 QJ Qaq QcC Qav QG QT QN Qaf SiteTracker QU QeL Qdb Qi7 Qtw Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition fill_marker(p:prog 64):bool:=match p with DecCall _ One f[] (DecCall _ One g _ _) =>bool_decide(f=strlit "scratch_mark") &&bool_decide(g=strlit "scratch_alloc") |_=>false end.
Local Definition fill_name(f:funname):bool:=bool_decide(f=strlit "_node_rlp_fill").
Local Example origin_checks:forallb(Yrn fill_marker fill_name)(functions guestAst)=true/\ forallb(YaF(Yip fill_marker(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip fill_marker(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Lemma node_entry {F}(s:state 64 F)f body ls sh key node:code s=Yi ->FLOOKUP Yi f=Some([(strlit "node",One)],(body,sh)) ->QJ.entry_call s f[Var Local key]body ls sh ->Ya s key node ->Ya(set_locals ls(dec_clock s))(strlit "node")node.
Proof.
intros C Decl En Key;destruct(Yoy _ _ _ _ _ _ _ _ _[ValWord node]C Decl En ltac:(cbn[extra.OPT_MMAP eval];now rewrite Key))as(_& ->);reflexivity.
Qed.
Theorem YdPE {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)en ->exists root h node,reached QG.entry_call start(Yh guestFn_mpt_root)root/\ Ya root(strlit "m")h/\memaddrs root h/\memory root h=panSem.Word node/\ node<>n2w 0/\Ya en(strlit "node")node/\Yj en=Yj root/\ memaddrs en node/\ memory en node<>panSem.Word(n2w 0) /\ memaddrs en(node+n2w 8)%w/\memory en(node+n2w 8)%w=panSem.Word(n2w 0) /\ memaddrs en(node+n2w 24)%w/\memory en(node+n2w 24)%w=panSem.Word(n2w 0).
Proof.
intros C At;destruct origin_checks as(D&P&X).
destruct(Ygi fill_marker(fun _=>false)fill_name D P _ start en _ C X eq_refl At eq_refl)as(q&caller&Path&_& [Bad|(f&args&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
unfold fill_name in Name;apply bool_decide_spec in Name;subst f.
destruct(YdP1 start caller q args C Path Here)as(root&hsite&hc&hargs&hls&rsite&rc&rargs&rls&Root&HPath&HSite&HEnter&RPath&RSite&REnter&FPath).
destruct(YdPA _ _ _ _ HPath HSite)as(rv&Read& -> & -> &Nonzero).
destruct(Yg4 _ _ _ Read)as(node& ->).
destruct(Yb5l _ _ _ Read)as(addr&E&Mem&Value).
destruct(YJH _ _ _ _ E)as(h&z&H&Z&A);cbn[eval]in Z;injection Z as<-.
injection A as ->;rewrite(proj1 WORD_ADD_0)in Mem,Value.
pose proof(YJ _ _ C _ _ Root)as Code.
assert(Key:Ya(set_var(strlit "root")(ValWord node)root)(strlit "root")node)by reflexivity.
lazymatch type of HEnter with QJ.entry_call ?st _ _ _ _ _=>pose proof(node_entry st _ _ _ _ _ _ Code(proj1(proj2 wrapper_decls))HEnter Key)as HashNode end.
destruct(YdPB _ _ _ _ RPath RSite)as(Digest& -> & ->).
destruct(Yb5l _ _ _ Digest)as(address&A24&D24&V24).
lazymatch type of HashNode with Ya ?st _ _=>change(eval st(increment(strlit "node")(n2w 24))=Some(ValWord address))in A24;rewrite(Ybg st _ _(n2w 24)HashNode)in A24 end.
injection A24 as<-.
lazymatch type of FPath with lreach _ ?en0 _ _=>assert(RlpNode:Ya en0(strlit "node")node)end.
{ eapply node_entry;[exact Code|exact(proj1 wrapper_decls)|exact REnter|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact HashNode. }
lazymatch type of FPath with lreach _ ?st _ _=>destruct(YdPD st _ _ _ Code FPath Here)as(Miss& (tag&Tag&NZ) & -> & ->)end.
destruct(Yb5l _ _ _ Miss)as(a&Ea&Da&Va).
destruct(Yb5l _ _ _ Tag)as(b&Eb&Db&Vb).
lazymatch type of RlpNode with Ya ?st _ _=>change(eval st(increment(strlit "node")(n2w 8))=Some(ValWord a))in Ea;rewrite(Ybg st _ _(n2w 8)RlpNode)in Ea;assert(TNode:Ya(set_var(strlit "cached")(ValWord(n2w 0))st)(strlit "node")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact RlpNode)end.
lazymatch type of TNode with Ya ?st _ _=>change(eval st(increment(strlit "node")(n2w 0))=Some(ValWord b))in Eb;rewrite(Ybg st _ _(n2w 0)TNode),(proj1 WORD_ADD_0)in Eb end.
injection Ea as<-;injection Eb as<-.
assert(Fn:FLOOKUP Yi(strlit "_node_rlp_fill")=Some([(strlit "node",One)],(Yh guestFn__node_rlp_fill,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Look&_);unfold lookup_code in Look.
lazymatch type of Look with context[code ?st]=>change(code st)with(code root)in Look end.
rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as _ Eq|discriminate].
subst sh.
exists root,h,node;refine(conj Root(conj H(conj Mem(conj Value(conj _(conj _(conj eq_refl(conj Db(conj _(conj Da(conj Va(conj D24 V24)))))))))))).
- intros ->;apply Nonzero;reflexivity.
- eapply node_entry;[exact Code|exact Fn|exact Enter|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact RlpNode.
- intros Z;apply NZ.
assert(Eq:panSem.Word tag=panSem.Word(n2w 0))by exact(eq_trans(eq_sym Vb)Z).
now injection Eq.
Qed.
Theorem YdPF {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)en ->exists root h node,reached QG.entry_call start(Yh guestFn_mpt_root)root/\ Ya root(strlit "m")h/\memaddrs root h/\memory root h=panSem.Word node/\ node<>n2w 0/\Ya en(strlit "node")node/\Yj en=Yj root/\ memaddrs en node/\ memory en node<>panSem.Word(n2w 0) /\ memaddrs en(node+n2w 8)%w/\memory en(node+n2w 8)%w=panSem.Word(n2w 0).
Proof.
intros C At;destruct(YdPE start en C At)as(root&h&n&R&H&D&Read&NZ&N&Frame&T&Non&DC&Miss&_).
exists root,h,n;exact(conj R(conj H(conj D(conj Read(conj NZ(conj N(conj Frame(conj T(conj Non(conj DC Miss)))))))))).
Qed.
Theorem YdPG {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)en ->exists root h node,reached QG.entry_call start(Yh guestFn_mpt_root)root/\ Ya root(strlit "m")h/\memaddrs root h/\memory root h=panSem.Word node/\ node<>n2w 0/\Ya en(strlit "node")node/\Yj en=Yj root.
Proof.
intros C At;destruct(YdPF start en C At)as(root&h&node&Visit&Handle&D&Read&NZ&Nd&Frame&_).
exists root,h,node;exact(conj Visit(conj Handle(conj D(conj Read(conj NZ(conj Nd Frame)))))).
Qed.
Import QaTY QaTW.
Corollary fill_origin_layout {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)en ->exists root h node,reached QG.entry_call start(Yh guestFn_mpt_root)root/\ Ya root(strlit "m")h/\memaddrs root h/\memory root h=panSem.Word node/\node<>n2w 0/\ Ya en(strlit "node")node/\Yj en=Yj root/\ (typed_root_handle root h ->typed_encoding_root en h node).
Proof.
intros C At;destruct(YdPG start en C At)as(root&h&node&Visit&Handle&Domain&Cell&Live&Local&Frame).
exists root,h,node;split;[exact Visit|split;[exact Handle|split;[exact Domain|split;[exact Cell|split;[exact Live|split;[exact Local|split;[exact Frame|]]]]]]].
intros(hp&rootnode&nodes&kinds&Pool&Data&Read&Child).
rewrite Cell in Read;injection Read as<-;destruct Child as[Z|In];[contradiction|].
change(typed_encoding_root(Yj en)h node);rewrite Frame.
exists hp,nodes,kinds;exact(conj Pool(conj Data In)).
Qed.
Example reflected_root_owners:guest_callers(strlit "mpt_root")=[strlit "build_mpt_indexed";strlit "compute_state_root"].
Proof. vm_compute;reflexivity. Qed.
Theorem YdPH {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)en ->exists rlp,reached QG.entry_call start(Yh guestFn_node_rlp)rlp/\Yj en=Yj rlp.
Proof.
intros C At;destruct origin_checks as(D&P&X).
destruct(Ygi fill_marker(fun _=>false)fill_name D P _ start en _ C X eq_refl At eq_refl)as(q&u&Path&_& [Bad|(f&args&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct(YdOz QG.entry_call start u q(strlit "_node_rlp_fill")args _ _ _ _ C eq_refl(proj1 reflected_fill_callers)(proj1 wrapper_decls)Path Here)as(p&s&xs&bindings&Earlier&Call&Act&Local).
set(rlp:=set_locals bindings(dec_clock s))in*.
assert(Visit:reached QG.entry_call start(Yh guestFn_node_rlp)rlp).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
destruct(YdPD rlp _ _ _(YJ _ _ C _ _ Visit)Local Here)as(_&_& -> &_).
exists rlp;exact(conj Visit eq_refl).
Qed.
End Qaf1.
Module Qaf2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaey Qaf1 QcC Qaf Qaq QG SiteTracker QJ Qav QN QT Qey.
Open Scope N_scope.
Local Definition root_shape(p:prog 64):bool:=match p with Dec k One _(Seq(If _ _ panLang.Skip) (DecCall _ One f _ _))=>bool_decide(k=strlit "root") &&bool_decide(f=strlit "node_hash") |_=>false end.
Local Definition YdP0(f:funname):bool:=bool_decide(f=strlit "mpt_root").
Local Example origin_checks:forallb(Yrn root_shape YdP0)(functions guestAst)=true/\ forallb(YaF(Yip root_shape(fun _=>false))(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip root_shape(fun _=>false))(fun _=>true)QG.entry_call=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Definition arg k:=Var Local(strlit k):exp 64.
Local Example root_args:allcalls(strlit "mpt_root")(Yh guestFn_build_mpt_indexed)=[[arg "m";arg "out"]] /\ allcalls(strlit "mpt_root")(Yh guestFn_compute_state_root)=[[arg "mpt";arg "root"];[arg "state_mpt";arg "out"]].
Proof. vm_compute;auto. Qed.
Local Example declarations:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)) /\ FLOOKUP Yi(strlit "compute_state_root")=Some([(strlit "out",One)],(Yh guestFn_compute_state_root,One)).
Proof. vm_compute;auto. Qed.
Local Transparent Yi.
Local Opaque guestAst.
Theorem YdPI {F}(start root:state 64 F):code start=Yi ->reached QG.entry_call start(Yh guestFn_mpt_root)root ->exists body en site caller args ls,reached QG.entry_call start body en/\lreach body en site caller/\YN site(strlit "mpt_root")args/\ QJ.entry_call caller(strlit "mpt_root")args(Yh guestFn_mpt_root)ls One/\root=set_locals ls(dec_clock caller) /\ ((body=Yh guestFn_build_mpt_indexed/\args=[arg "m";arg "out"]) \/ (body=Yh guestFn_compute_state_root/\(args=[arg "mpt";arg "root"] \/args=[arg "state_mpt";arg "out"]))).
Proof.
intros C At;destruct origin_checks as(D&P&X).
destruct(Ygi root_shape(fun _=>false)YdP0 D P _ start root _ C X eq_refl At eq_refl)as(q&u&Path&_& [Bad|(f&args&ls&sh&Name&Here&Enter& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
pose proof Enter as(vs&_&L&_);unfold lookup_code in L;rewrite(YJ _ _ C _ _ Path),(proj2(proj2 wrapper_decls))in L.
destruct(_&&_)%bool in L;[injection L as _<-|discriminate].
destruct(YPj _ _ _ _ Path)as[Local|(p&s&name&xs&body&bindings&rt&Earlier&Call&Act&Local)].
{ exact(False_rect _(Yf2 _ _ _ _ _ _ Local Here)). }
pose proof Act as(av&_&Look&_);unfold lookup_code in Look;rewrite(YJ _ _ C _ _ Earlier)in Look.
destruct(FLOOKUP Yi name)as[[params[pc r]]|]eqn:Decl;[|discriminate].
destruct(_&&_)%bool in Look;[injection Look as<- _<-|discriminate].
assert(Visited:reached QG.entry_call start pc(set_locals bindings(dec_clock s))).
{ refine(reached_child _ _ _ _ _ _ Earlier _);destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];first[eapply called_run;exact Act|eapply bound_run;exact Act]. }
pose proof(Yf2 _ _ _ _ _ _ Local Here)as A.
pose proof Decl as DF;unfold Yi in DF.
pose proof(YdOy(functions guestAst)name params pc r(strlit "mpt_root")args DF A)as M.
change(In name(guest_callers(strlit "mpt_root")))in M;rewrite reflected_root_owners in M.
exists pc,(set_locals bindings(dec_clock s)),q,u,args,ls;refine(conj Visited(conj Local(conj Here(conj Enter(conj eq_refl _))))).
destruct declarations as(B&S);destruct root_args as(BA&SA).
destruct M as[<-|[<-|[]]].
- rewrite B in Decl;assert(T:pc=Yh guestFn_build_mpt_indexed)by congruence;subst pc;change(In args(allcalls(strlit "mpt_root")(Yh guestFn_build_mpt_indexed)))in A;rewrite BA in A;destruct A as[<-|[]];auto.
- rewrite S in Decl;assert(T:pc=Yh guestFn_compute_state_root)by congruence;subst pc;change(In args(allcalls(strlit "mpt_root")(Yh guestFn_compute_state_root)))in A;rewrite SA in A;destruct A as[<-|[<-|[]]];auto.
Qed.
End Qaf2.
Module Qaf3.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qaq SiteTracker QJ QN QT Qey QrD QeL QaKr QaKp.
Local Definition index_root_tail:=match YcI4 with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma YdPJ {F} k sh name xs tail(s u:state 64 F)q args:lreach(DecCall k sh name xs tail)s q u ->YN q(strlit "mpt_root")args ->name<>strlit "mpt_root" ->exists v,lchild(DecCall k sh name xs tail)s tail v/\lreach tail v q u.
Proof.
intros R Here Diff;destruct(lreach_first _ _ _ _ R)as[(-> &_)|(t&v&E&Rest)].
- destruct Here as[X _];congruence.
- inversion E;subst;eexists;split;[exact E|exact Rest].
Qed.
Theorem YdPK {F}(en caller:state 64 F)q args:lreach(Yh guestFn_build_mpt_indexed)en q caller ->YN q(strlit "mpt_root")args ->exists marked init,lchild(Yh guestFn_build_mpt_indexed)en YcI3 marked/\ lchild YcI3 marked YcI4 init/\ let head:=set_var(strlit "i")(ValWord(n2w 0))init in reached(Yh guestFn_build_mpt_indexed)en Ytk head/\ evaluate(Ytk,head)=(None,caller) /\ reached(Yh guestFn_build_mpt_indexed)en index_root_tail caller.
Proof.
intros R Here;destruct(YdPJ _ _ _ _ _ _ _ _ _ R Here ltac:(discriminate))as(m&Mark&R1).
destruct(YdPJ _ _ _ _ _ _ _ _ _ R1 Here ltac:(discriminate))as(init&New&R2).
destruct(lreach_dec _ _ _ _ _ _ _ R2)as[(-> &_)|(v&Read&R3)];[contradiction|].
injection Read as<-.
destruct(lreach_seq _ _ _ _ _ R3)as[(-> &_)|[InLoop|(post&Run&R4)]];[contradiction| |].
{ exact(False_rect _(Yf2 _ _ _ _ _ _ InLoop Here)). }
destruct(lreach_seq _ _ _ _ _ R4)as[(-> &_)|[InCall|(end_&_&Suffix)]];[contradiction| |].
2:{ exact(False_rect _(Yf2 _ _ _ _ _ _ Suffix Here)). }
destruct(lreach_first _ _ _ _ InCall)as[(_& ->)|(p&s&E&_)];[|inversion E].
exists m,init;split;[exact Mark|split;[exact New|]].
set(head:=set_var(strlit "i")(ValWord(n2w 0))init).
assert(I:reached(Yh guestFn_build_mpt_indexed)en YcI4 init)by exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _) (Ytz _ _ _ _ Mark)) (Ytz _ _ _ _ New)).
assert(P:reached(Yh guestFn_build_mpt_indexed)en(Seq Ytk index_root_tail)head).
{ eapply reached_child;[exact I|apply dec_run;reflexivity]. }
split;[exact(reached_child _ _ _ _ _ _ P(seq_left_run _ _ _))|].
split;[exact Run|exact(reached_child _ _ _ _ _ _ P(seq_right_run _ _ _ _ Run))].
Qed.
End Qaf3.
Module Qaf4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Qaf3 QaRw QaUf QhW QhO QaTZ QaTY QaOp QUt QcH QaKp Qeb QuI QfL Qak QG QJ QeL Qaf QY Qaq SiteTracker QU QT QN Qah Qaw Qai QQ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma binding_values {F} k sh name xs tail(s t:state 64 F):lchild(DecCall k sh name xs tail)s tail t ->exists b ls rt val z,QJ.entry_call s name xs b ls rt/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\t=set_var k val(set_locals(locals s)z).
Proof. intro E;inversion E;subst;do 5 eexists;split;[eassumption|split;[eassumption|reflexivity]]. Qed.
Theorem indexed_root_caller_handle input ctxt s0 k entry site caller args hdr mark arr n lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_build_mpt_indexed)entry ->lreach(Yh guestFn_build_mpt_indexed)entry site caller ->YN site(strlit "mpt_root")args ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Y5I entry mark arr n ->(0<n ->Yya start hdr arr) ->w2n hdr<=w2n mark ->w2n mark<=w2n Yy ->YcB entry hdr ->lower<=clock caller ->Ya caller(strlit "m")mark/\typed_root_handle caller mark.
Proof.
intros D start At Lex Here Prior Saved Call Order Low Fit Tab Cut.
pose proof Call as(Hp&_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(YJ _ _(proj1 M)_ _ At)as C.
destruct(YdPK entry caller site args Lex Here)as(en&init&Mark&New&Head&Loop&Tail).
assert(Init:reached QG.entry_call start YcI4 init).
{ exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(Ytz _ _ _ _ Mark)) (Ytz _ _ _ _ New)). }
destruct(binding_values _ _ _ _ _ _ _ Mark)as(pc&ls&rt&val&z& (vs&A&Look&Tick) &Run& ->).
pose proof(Yak _ _ _ _ _ _ _ _ _ C YOv Look)as ->.
destruct(Yml(set_locals ls(dec_clock entry))z(Var Global(strlit "heap_ptr"))mark val Hp Run)as(-> & ->).
destruct(binding_values _ _ _ _ _ _ _ New)as(b&ps&sh&v&fin&Enter&Build& ->).
assert(Fn:FLOOKUP Yi(strlit "mpt_new")=Some([(strlit "root_node",One);(strlit "secured",One)],(Yh guestFn_mpt_new,One)))by(vm_compute;reflexivity).
lazymatch type of Enter with QJ.entry_call ?st ?name ?xs ?body ?ls ?rt=>destruct(Yoy st name xs body ls rt _ _ _[ValWord(n2w 0);ValWord(n2w 0)]C Fn Enter eq_refl)as(-> & ->)end.
lazymatch type of Build with evaluate(_,?st)=_=>set(inside:=st)in*end.
assert(R:Ya inside(strlit "root_node")(n2w 0))by reflexivity.
assert(S:Ya inside(strlit "secured")(n2w 0))by reflexivity.
destruct(YcFq inside fin mark _ _ v C Hp Fit R S Build)as((-> &Room&Cap&G&Mem) &_).
lazymatch type of Init with reached _ _ _ ?st=>set(u:=st)in*end.
set(head:=set_var(strlit "i")(ValWord(n2w 0))u)in*.
destruct(YcI6 start u M(Yac _ _ _ D)Init)as(h&Key&Owned).
assert(H:Ya u(strlit "m")mark)by reflexivity;unfold Ya in Key;rewrite H in Key;injection Key as<-.
assert(Tu:YcB u hdr).
{ apply(Yqh entry u hdr hdr Tab(N.le_refl _)).
- change(FLOOKUP(globals fin)(strlit "bs")=FLOOKUP(globals entry)(strlit "bs"));rewrite G,FLOOKUP_UPDATE;reflexivity.
- exact(proj1(evaluate_invariants _ _ _ _ Build)).
- intros a _ Small;apply Mem;left;lia. }
assert(Inv:YcWa head hdr mark).
{ split;[exact(YcKA u mark Owned)|split;[exact Tu|unfold head,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact H]]. }
pose proof(reached_trans _ _ _ _ _ _ At Head)as Actual.
destruct(YccZ input ctxt s0 k head caller hdr mark lower D Prior Saved Low Actual Inv Loop Cut)as(Graph&_&Handle).
split;[exact Handle|apply(join_indexed_root_fields caller mark Graph)].
apply(validated_descriptor_builder input ctxt s0 k hdr lower D Prior Saved entry mark arr n At Call Order mark head caller Hp Low Owned Inv Head);try assumption.
- intros key[<-|[<-|[]]];unfold head,u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros a Small;change(memory fin a=memory entry a);apply Mem;left;lia.
Qed.
End Qaf4.
Module Qaf5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QhW QhO Qad QcH QG SiteTracker QJ QT QN QU Qab Qaey QeL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Lemma root_handle_argument {F}(s:state 64 F)key dst ls h:code s=Yi ->QJ.entry_call s(strlit "mpt_root")[Var Local key;Var Local dst](Yh guestFn_mpt_root)ls One ->Ya(set_locals ls(dec_clock s))(strlit "m")h ->Ya s key h.
Proof.
intros C Enter H;pose proof Enter as(vs&A&_).
cbn[extra.OPT_MMAP eval]in A.
destruct(FLOOKUP(locals s)key)as[v|]eqn:V;[|discriminate A].
destruct(FLOOKUP(locals s)dst)as[out|]eqn:O;[|discriminate A];injection A as<-.
destruct(Yoy s _ _ _ _ _ _ _ _[v;out]C(proj2(proj2 wrapper_decls))Enter ltac:(cbn[extra.OPT_MMAP eval];rewrite V,O;reflexivity))as(_& ->).
unfold Ya in H;cbn[set_locals locals list.ZIP list.MAP List.map]in H;rewrite FLOOKUP_FUPDATE_LIST in H.
injection H as ->;exact V.
Qed.
Definition YdPL {F}(start entry:state 64 F):=exists hdr mark arr n,Y5I entry mark arr n/\(0<n ->Yya start hdr arr) /\ w2n hdr<=w2n mark/\ w2n mark<=w2n Yy/\ YcB entry hdr.
End Qaf5.
Module Qaf6.
Import Base Classical.
Import words.
Import panSem.
Import Ast.
Import Parameters.
Import Qaf1 QaOS QaS Qci Qai Qan Qcr QQ QG QT QJ Qac Qab Qar.
Open Scope N_scope.
Theorem YdPM {F}(start e:state 64 F):mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start 0 ->YA QG.entry_call start 0 ->reached QG.entry_call start(Yh guestFn__node_rlp_fill)e ->mapped e/\YZ e/\YaK(w2n YG)(globals e) /\ Yb6 e Yc1 Yc0 YG.
Proof.
intros M B Prior Saved At;destruct(YdPH start e(proj1 M)At)as(rlp&Visit&Eq).
destruct(YcW5 start rlp(Yh guestFn_node_rlp)M B eq_refl Visit)as(Alloc&Layout).
split;[exact(path_mapped _ _ _ _ M At)|split].
- exact(Ymi start e(Yh guestFn__node_rlp_fill)0 M B Prior Saved eq_refl At(N.le_0_l _)).
- change(YaK(w2n YG)(globals(Yj e)) /\ Yb6(Yj e)Yc1 Yc0 YG).
rewrite Eq;exact(conj Alloc Layout).
Qed.
End Qaf6.
Module Qaf7.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaIk.
Import Qzz.
Import alignment.
Import Parameters.
Import QaP Qzz QaSw QaWR.
  Lemma YdPN {F}(s:state 64 F)fr node hp live kinds:holds(Ylb kinds live)(memory s) ->live node ->YKV s fr node hp live kinds ->memory s node<>panSem.Word(n2w 0).
Proof.
intros Graph In Saved Z;pose proof(proj1(Graph node In))as T;rewrite Z in T;unfold YKV in Saved.
destruct(kinds node);[contradiction| | |];apply(f_equal w2n)in T;vm_compute in T;discriminate T.
Qed.
End Qaf7.
Module Qaf8.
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
Import QN QT QU QQ Qbb Qaa QbB QaZ Qad QaIk QaO QlK QnU Qzz Qae QaB QrW Qa8K.
Import Parameters.
Import QnU Qa7s Qzz QrW QaM.
Import alignment.
Import QkC.
Import ProtectedGlobal.
Import QaSk QAn QdL QaTP QaTK QrW QnU QaTN QcW Qi6 QaB QXv QaTJ QlK Qa7s QaM QqZ QaP Qa8K Qlv Qzz Qae.
Import finite_map alist.
Import QN QT QU QJ Qad QaZ QaP Qaa Qnj QaB QaO Qlv Qgb QaX QAn QQ QbL QaT.
Import SourceSemantics.
Import QqZ QnU QaSk Qzz QaP Qae.
Import panSem.
Import asm.
Import QaTJ QN QT QU Qzz Qae QqZ QaTN QaTP QaTK Qaez QaWR.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YdPO {F}(t:state 64 F)(live:word 64->Prop)(m:word 64->word_lab 64):=forall found,Ya t(strlit "found")found ->found<>n2w 0 ->exists c,Ya t(strlit "child")c/\live c/\m c<>panSem.Word(n2w 0).
Lemma YdPP {F}(s t:state 64 F)n i:code s=Yi ->Ya s(strlit "nd")n ->Ya s(strlit "i")(n2w i) ->evaluate(child_step,s)=(None,t) ->forall found,Ya t(strlit "found")found ->found<>n2w 0 ->memory s(YkX(memory s)n i)<>panSem.Word(n2w 0).
Proof.
intros C Nd Idx Run f Fd Non.
destruct(Ya2 _ _ _ _ Run)as(x&Select&Rest);destruct(Ya2 _ _ _ _ Rest)as(y&Inc&Call).
destruct(YcZ _ _ _ _ Select)as(v&Read& ->);pose proof(YcfT s n i v Nd Idx Read)as ->.
destruct(YcZ _ _ _ _ Inc)as(w&ReadI& ->).
lazymatch type of Call with evaluate(_,?entry)=_=>set(en:=entry)in Call end.
assert(Ch:Ya en(strlit "child")(YkX(memory s)n i))by(unfold en,Ya;cbn[set_var locals];try rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YdP7 en t _ f C Ch Call Fd Non)as(_&_&Tag&_);exact Tag.
Qed.
Theorem YdPQ {F}(s t:state 64 F)live kinds n i m:code s=Yi ->holds(Ylb kinds live)(memory s) ->live n ->kinds n=branch_block ->Ya s(strlit "nd")n ->Ya s(strlit "i")(n2w i) ->i<=16 ->memory s=m ->YdPO s live m ->evaluate(While YaDp child_step,s)=(None,t) -> (exists j,i<=j<=16/\Ya t(strlit "i")(n2w j)) /\YdPO t live m/\memory t=m.
Proof.
remember(clock s)as fuel eqn:Fuel;revert s t i Fuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s t i Fuel C Graph In K Nd Idx Bound Mm Sel E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YaDp)as[[[w]| | ]|]eqn:G;try discriminate E.
destruct(negb(bool_decide(w=n2w 0)))eqn:Active;[|injection E as<-;split;[exists i;split;[lia|exact Idx]|exact(conj Sel Mm)]].
assert(Nz:w<>n2w 0)by(intros ->;discriminate Active).
destruct(YaDq s w G Nz)as(j&J&Small);unfold Ya in J,Idx;rewrite Idx in J;injection J as<-.
assert(Lt:i<16).
{ change(YeQ(n2w i)<YeQ(n2w 16))in Small;unfold YeQ in Small.
change(INT_MIN 64)with 9223372036854775808 in Small;change(dimword 64)with 18446744073709551616 in Small.
rewrite !w2n_n2w in Small;change(dimword 64)with 18446744073709551616 in Small;rewrite !N.mod_small in Small by lia;lia. }
destruct(clock s=?0)eqn:Empty;[discriminate|apply N.eqb_neq in Empty];rewrite fix_clock_evaluate in E.
destruct(evaluate(child_step,dec_clock s))as[[r|]mid]eqn:Step.
{ pose proof(Ytm child_step eq_refl _ _ _ Step)as Ordinary;destruct r;contradiction||discriminate E. }
destruct(YcfU(dec_clock s)mid live kinds n i C Graph In K Nd Idx Lt Step)as(Next&Ch&When).
pose proof(YdPP(dec_clock s)mid n i C Nd Idx Step)as TagW.
pose proof(YbH5 child_step(dec_clock s)mid None eq_refl C Step)as Mem.
assert(Gm:holds(Ylb kinds live)(memory mid))by(rewrite Mem;exact Graph).
assert(Nm:Ya mid(strlit "nd")n)by(unfold Ya;rewrite(Ybf(strlit "nd")child_step eq_refl _ _ _ Step Logic.I);exact Nd).
assert(Mmid:memory mid=m)by(rewrite Mem;exact Mm).
assert(Sm:YdPO mid live m).
{ intros f Fd Non;eexists;split;[exact Ch|split;[exact(When f Fd Non)|rewrite<-Mm;exact(TagW f Fd Non)]]. }
pose proof(evaluate_clock _ _ _ _ Step)as B;cbn[clock dec_clock set_clock]in B.
destruct(IH(clock mid)ltac:(lia)mid t(i+1)eq_refl(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)Gm In K Nm Next ltac:(lia)Mmid Sm E)as((j&Bounds&Final) &Good&Mt);split;[exists j;split;[lia|exact Final]|exact(conj Good Mt)].
Qed.
Theorem YdPR {F}(s t:state 64 F)n fr i live kinds:code s=Yi ->holds(Ylb kinds live)(memory s) ->live n ->kinds n=branch_block ->Ya s(strlit "nd")n ->Ya s(strlit "top")fr ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->(forall c,live c ->c<>(fr+n2w 16)%w) ->evaluate(YcfX,s)=(None,t) -> (exists j,i<=j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\YdPO t live(memory t).
Proof.
intros C Graph In K Nd Top Zero Cur B Away Run.
destruct(YdW _ _ _ _ _ _ Run)as(v&u&Read&Body& ->);pose proof(YvL s _ fr 16 _ v Top Cur Read)as ->.
destruct(Ya2 _ _ _ _ Body)as(mid&Loop&Store).
lazymatch type of Loop with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Ne:Ya en(strlit "nd")n)by(unfold en,Ya;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Nd).
assert(Ie:Ya en(strlit "i")(n2w i))by(unfold en,Ya;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Init:YdPO en live(memory s)).
{ intros f Fd Non;unfold en,Ya in Fd;cbn[set_var locals]in Fd;try rewrite FLOOKUP_UPDATE in Fd;rewrite Zero in Fd;injection Fd as E;congruence. }
destruct(YdPQ en mid live kinds n i(memory s)C Graph In K Ne Ie B eq_refl Init Loop)as((j&Bounds&Idx) &Sel&Mm).
assert(Tm:Ya mid(strlit "top")fr).
{ unfold Ya;rewrite(Ybf(strlit "top")(While YaDp child_step)eq_refl _ _ _ Loop Logic.I);unfold en;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;exact Top. }
destruct(Qlv.header_store mid u _ fr 16(Var Local(strlit "i"))(n2w j)Tm Idx Store)as(L&_&W).
split;[exists j;split;[exact Bounds|change(memory u(fr+n2w 16)%w=Word(n2w j));rewrite W;destruct(decide _);congruence]|].
intros f Fd Non;assert(Fm:Ya mid(strlit "found")f).
{ unfold Ya in Fd;rewrite Yb16 in Fd by discriminate;rewrite L in Fd;exact Fd. }
destruct(Sel f Fm Non)as(c&Ch&Good&Tag);exists c;split;[apply Ycy;[discriminate|unfold Ya;rewrite L;exact Ch]|split;[exact Good|]].
change(memory u c<>Word(n2w 0));rewrite W;destruct(decide _)as[E|_];[exfalso;exact(Away c Good E)|rewrite Mm;exact Tag].
Qed.
Theorem YdPS {F}(s t:state 64 F)n fr i live kinds:code s=Yi ->holds(Ylb kinds live)(memory s) ->live n ->kinds n=extension_block ->Ya s(strlit "nd")n ->Ya s(strlit "top")fr ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->(n+n2w 48)%w<>(fr+n2w 16)%w ->evaluate(YcfP,s)=(None,t) -> (exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\YdPO t live(memory t).
Proof.
intros C Graph In K Nd Top Zero Cur B Away Run;destruct(Yq9 _ _ _ _ Run)as[(w&Guard&NZ&Take)| ->].
2:{split;[exists i;auto|intros found Fd Non;unfold Ya in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(Ya2 _ _ _ _ Take)as(x&Store&Tail);destruct(Ya2 _ _ _ _ Tail)as(y&Assign&Call).
destruct(Qlv.header_store s x(strlit "top")fr 16(panLang.Const(n2w 1))(n2w 1)Top eq_refl Store)as(Lx&_&Mx).
assert(Nx:Ya x(strlit "nd")n)by(unfold Ya;rewrite Lx;exact Nd).
destruct(memory s(n+n2w 48)%w)as[c]eqn:Cell.
assert(Cx:memory x(n+n2w 48)%w=Word c)by(rewrite Mx;destruct(decide _);congruence).
destruct(YcZ _ _ _ _ Assign)as(v&Read& ->);pose proof(YvL x _ n 48 c v Nx Cx Read)as ->.
pose proof(proj2(Graph n In))as Edge;unfold YDK in Edge;rewrite K,Cell in Edge.
lazymatch type of Call with evaluate(_,?st)=_=>set(en:=st)in Call end.
assert(Ch:Ya en(strlit "child")c)by(unfold en,Ya;cbn[set_var locals];try rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ce:code en=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Store)C)).
destruct(YcfO en t live c Ce Ch Edge Call)as(CT&Live).
pose proof(YbH5 YcfM en t None eq_refl Ce Call)as Mt.
split;[exists 1;split;[lia|]|intros f Fd Non;exists c;split;[exact CT|split;[exact(Live f Fd Non)|]]].
- rewrite Mt;change(memory x(fr+n2w 16)%w=Word(n2w 1));rewrite Mx;destruct(decide _);congruence.
- rewrite Mt;destruct(YdP7 en t c f Ce Ch Call Fd Non)as(_&_&Tag&_);exact Tag.
Qed.
Theorem YdPT {F}(s t:state 64 F)hp live kinds n fr sp rest i:mapped s ->Yn s hp ->Yjr(w2n hp)live kinds ->holds(Ylb kinds live)(memory s) ->Ykl s sp(fr::rest) ->w2n hp<=w2n Yy ->live n ->Ya s(strlit "nd")n ->Ya s(strlit "k")(YmN(kinds n)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->evaluate(Yrf,s)=(None,t) -> (exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\YdPO t live(memory t).
Proof.
intros M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run.
pose proof Stack as(_&Low&Top&Base&_&_&Tail).
pose proof(YbGA _ _ _ Tail)as End;pose proof(w2n_lt hp).
assert(Fr16:w2n(fr+n2w 16)%w=w2n fr+16)by(apply Yo;unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia).
assert(Away:forall a,w2n a+8<=w2n hp ->a<>(fr+n2w 16)%w).
{ intros a Fit Eq;apply(f_equal w2n)in Eq;rewrite Fr16 in Eq;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
assert(Idle:t=s ->(exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\YdPO t live(memory t)).
{ intros ->;split;[exists i;auto|intros f Fd Non;unfold Ya in Fd,Zero;rewrite Zero in Fd;injection Fd as Eq;exfalso;apply Non;symmetry;exact Eq]. }
destruct(kinds n)eqn:K;cbn[YmN]in Tag.
all:change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))YcfP YbH9,s)=(None,t))in Run.
all:rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
3:{ change(evaluate(YcfP,s)=(None,t))in Run.
apply(YdPS s t n fr i live kinds(proj1 M)Graph In K Nd Top Zero Cur B);[|exact Run].
pose proof(proj1 Blocks n In)as Fit;rewrite K in Fit;cbn[YcY]in Fit.
apply Away;rewrite Yo by(change(dimword 64)with 18446744073709551616 in*;lia);lia. }
all:change(evaluate(YbH9,s)=(None,t))in Run;cbv[YbH9 Yrf YhA first_loop Yh guestFn__node_rlp_fill body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run.
1,2:change(evaluate(panLang.Skip,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;apply Idle;reflexivity.
destruct(YdPR s t n fr i live kinds(proj1 M)Graph In K Nd Top Zero Cur B ltac:(intros c Lc;apply Away;pose proof(proj1 Blocks c Lc);pose proof(YkJ(kinds c));lia)Run)as((j&Bounds&Cell) &Sel).
split;[exists j;split;[lia|exact Cell]|exact Sel].
Qed.
End Qaf8.
Module Qaf9.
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
Import QN QT QU QQ Qbb Qaa Qan QaZ Qad QaIk QaSw QaT7 QlK QnU Qzz Qcr Qae Qr9 QrW Qa8O.
Import Parameters.
Import QaT7 QaSw QnU Qa7s Qzz Qcr QrW QaM.
Import alignment.
Import QaDP Qa8O QkC QaT7.
Import QaSt Qa2 ProtectedGlobal.
Import QaSo QaSk QaKx QAn QdL QaTK QrW QnU QlK Qa7s QaM QqZ QaP QaSu QaSw Qr9 Qzz Qae Qcr Qa8L.
Import finite_map alist.
Import QN QT QU QJ Qad QaZ Qcr QaP QeZ Qaa Qnj Qgb QaX QAn Qan QQ QbL QaT.
Import SourceSemantics.
Import QeZ.
Import QqZ QnU QaSX QaDN QaA QaSt QaDP QaSk QaSo Qzz QaP Qr9 Qcr Qa8L Qae.
Import panSem.
Import asm.
Import Qr9 Qae Qcr QqZ QaTK QaT7 QaSX QaSu QaSw QaWR QaWQ Qbb Qan Qzz QaP QT Qh5 Qad QN Qa6 QU QaM QJ QaZ Qaa QQ QcG.
Import Parameters SourceSemantics.
Import Qa2 ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QaA QtJ QbY Qbb Qrl Qa7s QnU QrW QaDN QaDP Qhz Qa8O QlK QN QT QU QbL QJ Qad QaZ QQ Qan Qaa Qnj Qgb QaX QAn QqZ QaSo QaSk Qzz QaP Qr9 QaSX QeZ Qcr Qa8L Qae.
Import Base.
Import Qzz QaP QT QN QU QaSo Qae QaKx QaSt QaVN Qaf8.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition witness_edges {F}(s:state 64 F)live kinds:=forall n,live n ->match kinds n with|hashed_block=>True|extension_block=>theWord(memory s(n+n2w 48)%w)<>n|branch_block=>forall i,i<16 ->YkX(memory s)n i<>n|leaf_block=>True end.
Definition YdPU {F}(s:state 64 F)(ws hp:word 64)lo hi live kinds:=Yn s hp/\w2n YG<=lo/\lo<=hi/\hi<=w2n ws/\aligned 3 ws/\w2n ws+40<=w2n hp/\ Yj7 s hp lo hi kinds live/\YDM 0(w2n ws+40)kinds live/\ holds(indexed_cache_nodes live)(memory s) /\witness_edges s live kinds.
  Theorem YdPV {F}(s t:state 64 F)ws hp next lo hi live kinds:YdPU s ws hp lo hi live kinds ->w2n hp<=w2n next ->Yn t next -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YdPU t ws next lo hi live kinds.
Proof.
intros(H&L1&L2&L3&Al&Room& (Blocks&Graph&Slices) &Sep&Cache&Edges)Grow Next Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=YcY(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite Yo by lia;lia. }
assert(G:forall a,Y2V kinds live a ->memory t a=memory s a).
{ intros a(n&In&Edge);pose proof(proj1 Blocks n In);destruct(YcIS(kinds n)n a ltac:(lia)Edge);apply Old;lia. }
split;[exact Next|split;[exact L1|split;[exact L2|split;[exact L3|split;[exact Al|split;[lia|]]]]]].
split;[split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split]|split;[exact Sep|split]].
- exact(holds_local(Ylb kinds live) (memory s) (memory t)G Graph).
- apply(holds_local(YLx lo hi kinds live)(memory s)(memory t));[|exact Slices];intros a Cell;destruct(Ycen _ _ _ Cell)as(n&off&I& -> &Fit&_);exact(Field n off I Fit).
- apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact Cache];intros a(n&I& ->);apply Field;[assumption|pose proof(YkJ(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
+intros i B;unfold YkX;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
      Lemma YdPW {F}(s:state 64 F)hp live kinds node a value:Yn s hp ->Yjr(w2n hp)live kinds ->holds(Ylb kinds live)(memory s) ->live node ->w2n hp<=w2n Yy ->Yb6 s Yc1 Yc0 YG ->w2n Yy<=w2n a ->YbiD s node(Yja a value).
Proof.
intros Heap Blocks Graph In Fit(St&Pad&Al&Ap&Rs&Rp)Region.
assert(Above:w2n YG<=w2n a)by(change(2701132496<=w2n a);change(2952790016<=w2n a)in Region;lia).
assert(Away:forall n,live n ->forall off,off<=24 ->a<>(n+n2w off)%w).
{ intros n Member off Small Eq;destruct Blocks as(Bounds&_);specialize(Bounds n Member).
assert(Room:w2n n+32<=w2n hp)by(destruct(kinds n);cbn in Bounds;lia).
subst a;rewrite Yo in Region by(pose proof(w2n_lt hp);lia);lia. }
split;[|split;[intro Eq;apply(Away node In 8 ltac:(lia));symmetry;exact Eq|split;[intro Eq;apply(Away node In 16 ltac:(lia));symmetry;exact Eq|split]]].
- intros b P;unfold Yn in Heap;rewrite Heap in P;injection P as<-;intros x Eq;change(x=a)in Eq;subst x;right;exact Region.
- intros _ st pad S P;rewrite St in S;injection S as<-;rewrite Pad in P;injection P as<-.
split;intros x Eq Over;change(x=a)in Eq;subst x;unfold YnO in Over;lia.
- intros child C(Nz&_);intro Eq;apply(Away child(YceT s live kinds node child Graph In Nz C)24 ltac:(lia));symmetry;exact Eq.
Qed.
Theorem YdPX {F}(s t:state 64 F)hp live kinds node q:mapped s ->Ya s(strlit "top")q ->Ya s(strlit "nd")node ->Yn s hp ->Yjr(w2n hp)live kinds ->holds(Ylb kinds live)(memory s) ->live node ->w2n hp<=w2n Yy ->Yb6 s Yc1 Yc0 YG ->YJT s q node ->evaluate(YyJ,s)=(None,t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros M Top Nd Heap Blocks Graph InN Fit Scratch Data E a Region.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&A&L&Run&_& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Top,Nd in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "_node_rlp_finish")=Some([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Fr:Ya en(strlit "fr")q)by(unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(N:Ya en(strlit "node")node)by reflexivity.
assert(P:YbiD en node(Yja a(memory s a))).
{ exact(YdPW en hp live kinds node a(memory s a)Heap Blocks Graph InN Fit Scratch Region). }
exact(YbiE en mid node q(Yja a(memory s a))rv M Fr N Data P eq_refl Run).
Qed.
Theorem YdPY {F}(s t:state 64 F)hp next live kinds node q fr:mapped s ->Ya s(strlit "top")q ->Ya s(strlit "nd")node ->Yn s hp ->Yjr(w2n hp)live kinds ->holds(Ylb kinds live)(memory s) ->live node ->w2n hp<=w2n Yy ->w2n hp<=w2n next ->w2n Yy<=w2n fr ->w2n fr+48<=dimword 64 ->Yb6 s Yc1 Yc0 YG ->YJT s q node ->Ycex s fr hp live kinds ->evaluate(YyJ,s)=(None,t) ->Ycex t fr next live kinds.
Proof.
intros M Top Nd Hp Blocks Graph In Cap Grow Low Room Lay Data Susp Run;pose proof Susp as(Saved&Safe).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(Ycey s t fr hp next live kinds Susp Grow Dom Be).
intros a[Fields|[Pos ->]].
- apply(YdPX s t hp live kinds node q M Top Nd Hp Blocks Graph In Cap Lay Data Run).
destruct Fields as[<-|[<-|[<-|[]]]];rewrite Yo by lia;lia.
- destruct(Safe Pos)as(Above&Disj);apply(Ycew s t hp live kinds q node _ M Hp Blocks Graph In Above);try assumption.
destruct Saved as(buf&len&f&Buf&Len&_&_&Size&_).
unfold YbiN in Pos;unfold YbiM;rewrite Buf;rewrite Len in Pos;exact(Size Pos).
Qed.
Theorem YdPZ {F}(s t:state 64 F)(frames:list word64)hp next live kinds n q:mapped s ->Ya s(strlit "top")q ->Ya s(strlit "nd")n ->Yn s hp ->Yjr(w2n hp)live kinds ->holds(Ylb kinds live)(memory s) ->live n ->w2n hp<=w2n Yy ->w2n hp<=w2n next ->Yb6 s Yc1 Yc0 YG ->YJT s q n ->evaluate(YyJ,s)=(None,t) ->(forall fr,List.In fr frames ->Y21 s fr hp live kinds) ->forall fr,List.In fr frames ->Y21 t fr next live kinds.
Proof.
intros M Top Nd Hp Blocks Graph In Cap Grow Lay Data Run Old fr Member;specialize(Old fr Member).
pose proof Old as(Low&Room&_);apply(YcfB s t fr hp next live kinds Old).
- intros off O;apply(YdPX s t hp live kinds n q M Top Nd Hp Blocks Graph In Cap Lay Data Run).
rewrite Yo by lia;lia.
- intros Susp;exact(YdPY s t hp next live kinds n q fr M Top Nd Hp Blocks Graph In Cap Grow Low Room Lay Data Susp Run).
Qed.
  Theorem YdPa {F}(s t:state 64 F)ws hp lo hi sp live kinds fr rest:mapped s ->Ykl s sp(fr::rest) ->YdPU s ws hp lo hi live kinds ->w2n hp<=w2n Yy ->evaluate(Yrf,s)=(None,t) ->Ykl t sp(fr::rest) /\YdPU t ws hp lo hi live kinds/\forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Cap Run;pose proof Pool as(Hp&_).
pose proof Stack as(Sp&Low&Top&Base&NZ&Parent&Tail).
pose proof(YbGA _ _ _ Tail)as Room.
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(YbH7 s t fr _(proj1 M)Top);assumption).
assert(Ht:Yn t hp)by(unfold Yn;rewrite(YbN(strlit "heap_ptr")_(YbK _ 4)Yrf(scan_preserves_pointer(strlit "heap_ptr")ltac:(cbn;auto))s t None(proj1 M)Run);exact Hp).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;rewrite Yo in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
exact(conj(YbIY s t sp fr rest(proj1 M)Stack Run)(conj(YdPV s t ws hp hp lo hi live kinds Pool(N.le_refl _)Ht Old)W)).
Qed.
Theorem witness_scan_frame {F}(s t:state 64 F)ws hp lo hi sp live kinds fr rest node i:mapped s ->Ykl s sp(fr::rest) ->YdPU s ws hp lo hi live kinds ->w2n hp<=w2n Yy ->live node ->Ya s(strlit "nd")node ->Ya s(strlit "k")(YmN(kinds node)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->YKV s fr node hp live kinds ->evaluate(Yrf,s)=(None,t) ->YKV t fr node hp live kinds/\(exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\ YdPO t live(memory t) /\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Cap In Nd Tag Zero Ncell Cur B Saved Run.
pose proof Pool as(Hp&_&_&_&_&_& (Blocks&Graph&_) &_).
destruct(YdPT s t hp live kinds node fr sp rest i M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run)as(J&Sel).
destruct(YdPa s t ws hp lo hi sp live kinds fr rest M Stack Pool Cap Run)as(_&_&W).
pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbGA _ _ _ Tail)as End.
assert(Room:w2n fr+48<=dimword 64)by(unfold scratchEnd in End;change(w2n fr+48<=18446744073709551616);lia).
assert(Field:forall off,off<=40 ->off<>16 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w).
{ intros off R Ne;apply W;intro E;apply(f_equal w2n)in E;rewrite !Yo in E by lia;lia. }
split;[|split;[exact J|split;[exact Sel|rewrite Field by lia;exact Ncell]]].
unfold YKV in*;destruct(kinds node)eqn:K;[contradiction| | |rewrite Field by lia;exact Saved].
- cbn[YmN]in Tag;change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))YcfP YbH9,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(YbH9,s)=(None,t))in Run.
cbv[YbH9 Yrf YhA first_loop Yh guestFn__node_rlp_fill body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;exact Saved.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(Ycey s t fr hp hp live kinds Saved(N.le_refl _)Dom Be).
intros a[Fields|[Pos ->]];[destruct Fields as[<-|[<-|[<-|[]]]];apply Field;lia|].
destruct Saved as((buf&len&f&Buf&Len&_&_&Size&_) &_).
unfold YbiM;unfold YbiN in Pos;rewrite Buf;rewrite Len in Pos;specialize(Size Pos).
apply W;intro E;apply(f_equal w2n)in E;rewrite Yo in E by lia;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;cbn[theWord]in E,Size;lia.
Qed.
      End Qaf9.
Module QafA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QlK QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qao Qbb QlK Qa6 Qgb.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Local Lemma normal_sequence {F} a b(s u t:state 64 F):evaluate(a,s)=(None,u) ->evaluate(b,u)=(None,t) ->evaluate(Seq a b,s)=(None,t).
Proof. intros H B;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H;exact B. Qed.
Import QJ QrC QaSR QG QaSi QaT0 Qzz.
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
Import QN QT Qbb QaIk QaSj QJ QaSi.
Import Parameters.
Import QaT1 Qzz QcC QaW QrC QaT0 QlG QJ QG QeL Qael Qaev Qaew Qaex.
Local Example first_checks:Ywp gLT gTop/\Ywp gTop gR3/\Ywp gR3 gR2/\Ywp gR2 gR1/\Ywp gR1 gR0/\ Ywp gR0 gFr/\Ywp gFr gMk/\forallb(Yrn mL(fun _=>false))(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example first_sites:YeM gLT QG.entry_call=[YDT] /\YeM gTop QG.entry_call=[YdK4] /\ YeM gR3 QG.entry_call=[rb3] /\YeM gR2 QG.entry_call=[rb2] /\YeM gR1 QG.entry_call=[rb1] /\ YeM gR0 QG.entry_call=[YbHJ] /\YeM gFr QG.entry_call=[fr_dec] /\YeM gMk QG.entry_call=[FB] /\ YeM sBad QG.entry_call=[].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example back_checks2:Ywp mW mS/\Ywp mS mF/\Ywp mF mCh/\Ywp mCh mK/\Ywp mK mR/\Ywp mR mL.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example site_checks2:YeM mS QG.entry_call=[scan_seq] /\YeM mF QG.entry_call=[YdOA] /\ YeM mCh QG.entry_call=[YdO9] /\YeM mK QG.entry_call=[k_dec] /\ YeM mR QG.entry_call=[YhA] /\YeM mL QG.entry_call=[YRg].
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
Import QN QT Qbb QaIk QlK Qzz.
Import Parameters.
Import Qzz QaM.
Import alignment.
Import QkC.
Import ProtectedGlobal.
Import QAn QdL QlK QaM QaP Qzz.
Import finite_map alist.
Import QG QN QT QJ QaP Qnj Qgb QaX QAn QcC QaW QbL QaT.
Import SourceSemantics.
Import Qzz QaP.
Import panSem.
Import asm.
Import QaWR Qzz QaP QT Qh5 QN Qa6 QaM QJ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbL QbY Qbb Qrl Qhz QlK Qzz QaP.
Import Base.
Import Qzz QaP QaW QN QT QlK QJ.
Import panProps.
Import QaM.
Import Qao Qbb QlK Qa6 Qgb.
Import ProtectedGlobal.
Import QaSR.
Import QaSj QaSi QaT1 Qzz QcC QaW QrC QaT0 QlG QG QeL Qael QJ Qaev Qaew Qaex.
Local Opaque evaluate Yi.
Import Qab.
          End QafA.
Module QEI.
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
Import QN QT QU QQ Qbb Qaa Qan QaZ Qad QaIk QaSw Qzz Qcr Qar Qae Qr9.
Import Parameters.
Import QaSw Qar Qzz Qcr QaM.
Import alignment.
Import QaDO Qar QkC.
Import QaDS ProtectedGlobal.
Import QaT2 QaDI QaSo Qgh QaSk QaKx QAn QdL QaM QqZ QaP QaSw Qr9 Qzz Qae Qcr Qa8L.
Import finite_map alist.
Import QN QT QU QJ Qad QaZ Qcr QaP Qaa Qnj Qar Qgb QaX QAn Qan QQ QbL QaT.
Import SourceSemantics.
Import QqZ QaDO QaT2 QaSk Qgh QaSo Qzz QaP Qr9 QaDI Qcr Qa8L Qae.
Import panSem.
Import asm.
Import Qr9 QaDO Qae Qar Qcr QqZ Qup QaSw Qaf7 QaWR Qbb Qan Qgh Qzz QaP QT Qh5 Qad QN Qa6 QU QaM QJ QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbY Qbb Qrl Qup QaDO Qhz QN QT QU QbL QJ Qad QaZ QQ Qan Qaa Qnj Qar Qgb QaX QAn QqZ QaSo QaDI QaSk Qgh Qzz QaP Qr9 Qcr Qa8L Qae.
Import Base.
Import Qgh Qzz QaP QT QN QU QaSo Qae QaDS QaKx QaT2.
Import alignment.
Import Parameters SourceSemantics.
Import Qaf9 QaKF QaCl QaSk QaSl QaSm Qgh QqZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Definition YdPb(ptr len:word64):N:=(w2n ptr+w2n len+7)/8*8.
Definition YdPc(hp:word64)kinds(live:word64->Prop)(ptr len:word64):Prop:=w2n len<=heapEnd/\ ((n2w 0<+len)%w=true ->ordinaryDomain(byte_align ptr) /\w2n YG<=w2n(byte_align ptr) /\YdPb ptr len<=w2n hp/\ forall n,live n ->YdPb ptr len<=w2n n \/w2n n+YcY(kinds n)<=w2n(byte_align ptr)).
Definition YdPd(hp:word64)(kinds:word64->trie_block_kind)(live:word64->Prop):heap_assertion.
Proof.
refine {|cells:=Ycds kinds live;holds:=fun m=>forall n off,live n ->YTy(kinds n)=Some off ->ordinaryDomain(n+n2w off)%w/\ordinaryDomain(n+n2w(off+8))%w/\YdPc hp kinds live(theWord(m(n+n2w off)%w))(theWord(m(n+n2w(off+8))%w))|}.
intros m m' W H n off In Eq;destruct(H n off In Eq)as(A&B&V);split;[exact A|split;[exact B|]].
rewrite(W(n+n2w off)%w),(W(n+n2w(off+8))%w);[exact V|exists n,off;auto|exists n,off;auto].
Defined.
Lemma YdPe(p:word64):w2n(byte_align p)=w2n p/8*8.
Proof. unfold byte_align;rewrite w2n_align;reflexivity. Qed.
Lemma YdPf(len:word64):(n2w 0<+len)%w=true ->1<=w2n len.
Proof.
intros Pos;destruct(N.eq_dec(w2n len)0)as[Z|NZ];[|lia].
assert(E:len=n2w 0)by(rewrite<-(n2w_w2n len)at 1;now rewrite Z);subst len;discriminate Pos.
Qed.
  Lemma YdPg(ptr len:word64):(n2w 0<+len)%w=true ->w2n(byte_align ptr)+8<=YdPb ptr len.
Proof.
intros Pos;pose proof(YdPf len Pos)as L;rewrite YdPe;unfold YdPb.
assert(D:(w2n ptr+8)/8=w2n ptr/8+1)by(rewrite<-(N.div_add(w2n ptr)1 8)by discriminate;reflexivity).
assert(M:(w2n ptr+8)/8<=(w2n ptr+w2n len+7)/8)by(apply N.div_le_mono;[discriminate|lia]).
nia.
Qed.
Lemma YdPh(ptr len:word64)(w:N):w2n ptr+w2n len<=w ->w mod 8=0 ->YdPb ptr len<=w.
Proof.
intros B Al;unfold YdPb.
assert(K:w=w/8*8)by(pose proof(N.div_mod w 8 ltac:(discriminate));lia).
assert(Le:(w2n ptr+w2n len+7)/8<=(w+7)/8)by(apply N.div_le_mono;[discriminate|lia]).
assert(E:(w+7)/8=w/8)by(rewrite K at 1;rewrite(N.div_add_l(w/8)8 7)by discriminate;change(7/8)with 0;lia).
lia.
Qed.
Lemma YdPi hp hp' kinds live m:w2n hp<=w2n hp' ->holds(YdPd hp kinds live)m ->holds(YdPd hp' kinds live)m.
Proof.
intros G H n off In Eq;destruct(H n off In Eq)as(A&B&L&V);split;[exact A|split;[exact B|split;[exact L|]]].
intros Pos;destruct(V Pos)as(D&Sp&E&Dj);split;[exact D|split;[exact Sp|split;[lia|exact Dj]]].
Qed.
  Lemma YdPj {F}(s:state 64 F)hp live kinds n:mapped s ->Yjr(w2n hp)live kinds ->holds(Ylb kinds live)(memory s) ->holds(YdPd hp kinds live)(memory s) ->live n ->kinds n=leaf_block ->YbId s hp n.
Proof.
intros M(Room&_)Graph Values In K;specialize(Room n In);rewrite K in Room;cbn[YcY]in Room.
destruct(Graph n In)as(Tag&_);rewrite K in Tag;specialize(Values n 48 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(n+n2w 48)%w/\ordinaryDomain(n+n2w 56)%w/\YdPc hp kinds live(theWord(memory s(n+n2w 48)%w))(theWord(memory s(n+n2w 56)%w)))in Values.
destruct(memory s(n+n2w 48)%w)as[ptr]eqn:P;destruct(memory s(n+n2w 56)%w)as[len]eqn:L.
destruct Values as(Pd&Ld&Bound&First);change(w2n len<=heapEnd)in Bound.
destruct(YbKg s ptr len)as(f&Byte);[intro Pos;rewrite(proj2 M);exact(proj1(First Pos))|].
exists ptr,len,f;split;[destruct(memory s n);change(theWord(Word w)=n2w 1)in Tag;cbn[theWord]in Tag;congruence|].
split;[exact Room|split;[exact P|split;[exact L|split;[rewrite(proj2 M);exact Pd|split;[rewrite(proj2 M);exact Ld|split;[exact Byte|split;[|exact Bound]]]]]]].
intro Pos;cbn[theWord]in First;destruct(First Pos)as(_&_&E&_);pose proof(YdPg ptr len Pos);lia.
Qed.
Theorem YdPk {F}(s:state 64 F)hp kinds live node:mapped s ->w2n hp<=w2n Yy ->(forall n,live n ->w2n YG+16<=w2n n) ->Yjr(w2n hp)live kinds ->holds(Ylb kinds live)(memory s) ->holds(YdPd hp kinds live)(memory s) ->holds(indexed_cache_nodes live)(memory s) ->live node ->kinds node=branch_block ->(forall i,i<16 ->YkX(memory s)node i<>node) ->Yb6 s Yc1 Yc0 YG ->YbKh s node hp Yc1 Yc0.
Proof.
intros M Cap High(Fit&Apart)Graph Values Cache In K NotSelf(_&_&As&Ap&S&P).
destruct(Graph node In)as(Tag&Edges);rewrite K in Tag,Edges;cbn[YDK]in Edges.
assert(TagW:memory s node=Word(n2w 3))by(destruct(memory s node)as[w];change(w=n2w 3)in Tag;rewrite Tag;reflexivity).
specialize(Values node 160 In ltac:(rewrite K;reflexivity)).
change(ordinaryDomain(node+n2w 160)%w/\ordinaryDomain(node+n2w 168)%w/\YdPc hp kinds live(theWord(memory s(node+n2w 160)%w))(theWord(memory s(node+n2w 168)%w)))in Values.
destruct Values as(_&_&Length&Value).
assert(Geo:forall c,live c ->32<=YcY(kinds c) /\w2n c+YcY(kinds c)<=w2n hp/\w2n YG+16<=w2n c)by(intros c H;auto using YkJ).
destruct(Geo node In)as(_&Size&Above);rewrite K in Size;cbn[YcY]in Size.
pose proof(Cache node In)as(Al&_).
apply(YcDl s(fun c=>live c/\c<>node)node hp _ _ M).
split;[change sourceBase with 2701131776;change(w2n YG)with 2701132496 in Above;lia|split;[exact Al|split;[exact Size|split;[exact Cap|split;[exact As|split;[exact Ap|split;[unfold after_workspace;lia|split;[exact TagW|split;[exact Length|]]]]]]]]].
split.
- intros Pos;destruct(Value Pos)as(Dom&Spg&End&Disj);pose proof(YdPg(theWord(memory s(node+n2w 160)%w))_ Pos)as First.
split;[rewrite(proj2 M);exact Dom|split;[lia|split;[unfold after_workspace;lia|]]].
destruct(Disj node In)as[E|E];[left;lia|right;rewrite K in E;cbn[YcY]in E;exact E].
- split;[intros i I Non;destruct(Edges i I)as[Zero|Member];[contradiction|split;[exact Member|apply NotSelf;exact I]]|].
split.
+intros c(Ic&Ne);destruct(Geo c Ic)as(Min&FitC&Hi);destruct(Cache c Ic)as(_&Dom&Len).
split;[lia|split;[unfold after_workspace;lia|split;[destruct(Apart c node Ic In Ne)as[X|X];[left;lia|right;rewrite K in X;exact X]|split;[exact Dom|split;[exact Len|]]]]].
intros Pos;destruct(Value Pos)as(_&_&_&Disj);pose proof(YdPg(theWord(memory s(node+n2w 160)%w))_ Pos)as First.
destruct(Disj c Ic)as[E|E];[left;lia|right;lia].
+intros c d(Ic&_) (Id&_);destruct(decide(c=d))as[Eq|Ne];[left;exact Eq|right;destruct(Geo c Ic), (Geo d Id);destruct(Apart c d Ic Id Ne);unfold Ybef;lia].
Qed.
  Definition YLJ {F}(s:state 64 F)(hp:word64)live kinds:=Yn s hp/\Yjr(w2n hp)live kinds/\holds(Ylb kinds live)(memory s) /\ (forall n,live n ->w2n YG+16<=w2n n) /\holds(YdPd hp kinds live)(memory s) /\ holds(indexed_cache_nodes live)(memory s) /\witness_edges s live kinds.
Theorem YdPl {F}(s:state 64 F)hp live kinds node:mapped s ->YLJ s hp live kinds ->w2n hp<=w2n Yy ->live node ->memory s node<>panSem.Word(n2w 0) ->Yb6 s Yc1 Yc0 YG ->Y5b s node hp.
Proof.
intros M(H&Blocks&Graph&High&V&Cache&Edges)Cap In NonHash Layout.
pose proof(Edges node In)as Ed;destruct(kinds node)eqn:K.
- exfalso;apply NonHash;pose proof(proj1(Graph node In))as Tag;rewrite K in Tag.
destruct(memory s node)as[w];change(w=n2w 0)in Tag;now subst.
- left;exact(YdPj s hp live kinds node M Blocks Graph V In K).
- right;exists Yc1,Yc0;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|left]].
rename Ed into E;destruct(memory s(node+n2w 48)%w)as[c]eqn:Child;change(c<>node)in E.
destruct(decide(c=n2w 0))as[->|Non].
+pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[YcY]in Size.
pose proof(High node In);pose proof(proj1(Cache node In))as Al;pose proof(proj1(Graph node In))as T;rewrite K in T.
apply(Ycek s node hp M ltac:(lia)Al Size Cap);[destruct(memory s node)as[w];change(w=n2w 2)in T;rewrite T;reflexivity|exact Child].
+exact(indexed_extension_input s YG hp kinds live node c M(N.le_refl _)Cap High Blocks Graph Cache In K Child Non E Layout).
- right;exists Yc1,Yc0;split;[exact(proj1 Layout)|split;[exact(proj1(proj2 Layout))|right;split]].
+pose proof(proj1 Blocks node In)as Size;rewrite K in Size;cbn[YcY]in Size;lia.
+exact(YdPk s hp kinds live node M Cap High Blocks Graph V Cache In K Ed Layout).
Qed.
Theorem YdPm {F}(s t:state 64 F)hp next live kinds:YLJ s hp live kinds ->w2n hp<=w2n next ->Yn t next -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YLJ t next live kinds.
Proof.
intros(H&Blocks&Graph&High&Values&Cache&Edges)Grow Next Old;pose proof(w2n_lt hp)as Limit.
assert(Field:forall n off,live n ->off+8<=YcY(kinds n) ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off I Fit;pose proof(proj1 Blocks n I);apply Old;rewrite Yo by lia;lia. }
assert(G:forall a,Y2V kinds live a ->memory t a=memory s a).
{ intros a(n&In&Edge);pose proof(proj1 Blocks n In);destruct(YcIS(kinds n)n a ltac:(lia)Edge);apply Old;lia. }
split;[exact Next|split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split;[|split;[exact High|split;[|split]]]]].
- exact(holds_local(Ylb kinds live) (memory s) (memory t)G Graph).
- apply(YdPi hp next kinds live _ Grow);apply(holds_local(YdPd hp kinds live)(memory s)(memory t));[|exact Values].
intros a Cell;destruct(Ycen _ _ _ Cell)as(n&off&I& -> &Fit&_);exact(Field n off I Fit).
- apply(holds_local(indexed_cache_nodes live)(memory s)(memory t));[|exact Cache];intros a(n&I& ->);apply Field;[assumption|pose proof(YkJ(kinds n));lia].
- intros n I;pose proof(Edges n I)as E;destruct(kinds n)eqn:K;try exact E.
+rewrite G;[exact E|exists n;split;[exact I|right;rewrite K;reflexivity]].
+intros i B;unfold YkX;rewrite G;[exact(E i B)|exists n;split;[exact I|right;rewrite K;exists i;auto]].
Qed.
  Theorem YdPn {F}(s t:state 64 F)hp live kinds fr node:mapped s ->YLJ s hp live kinds ->w2n hp<=w2n Yy ->live node ->Yb6 s Yc1 Yc0 YG ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YJT s fr node ->evaluate(YyJ,s)=(None,t) ->exists next,w2n hp<=w2n next<=w2n Yy/\YLJ t next live kinds.
Proof.
intros M(H&Blocks&Graph&High&Values&Cache&Edges)Cap In Layout Top Nd Data Run.
assert(Nodes:forall n,live n ->w2n YG<=w2n n)by(intros n I;pose proof(High n I);lia).
destruct(YbiV YyJ s t hp None ltac:(vm_compute;reflexivity)M H Cap Run Logic.I)as(next&Next&Growth).
assert(Field:forall n off,live n ->off+8<=YcY(kinds n) ->(node<>n \/(off<>8/\off<>16)) ->off<>24 ->memory t(n+n2w off)%w=memory s(n+n2w off)%w).
{ intros n off Nn Fit O O24;exact(Ycf8 s t hp live kinds fr node n off M H Blocks Graph Nodes In Nn Fit O O24 Layout Top Nd Data Run). }
assert(Frame:forall a,Y2V kinds live a ->memory t a=memory s a).
{ intros a(n&Nn& [->|E]).
- pose proof(Field n 0 Nn ltac:(pose proof(YkJ(kinds n));lia)ltac:(right;lia)ltac:(lia))as W;rewrite(proj1 WORD_ADD_0)in W;exact W.
- destruct(kinds n)eqn:K in E;try contradiction.
+subst a;exact(Field n 48 Nn ltac:(rewrite K;cbn[YcY];lia)ltac:(right;lia)ltac:(lia)).
+destruct E as(i&I& ->);exact(Field n(32+i*8)Nn ltac:(rewrite K;cbn[YcY];lia)ltac:(right;lia)ltac:(lia)). }
exists next;split;[exact Growth|].
split;[exact Next|split;[split;[intros n I;pose proof(proj1 Blocks n I);lia|exact(proj2 Blocks)]|split;[|split;[exact High|split;[|split]]]]].
- exact(holds_local(Ylb kinds live) (memory s) (memory t)Frame Graph).
- apply(YdPi hp next kinds live _(proj1 Growth));apply(holds_local(YdPd hp kinds live)(memory s)(memory t));[|exact Values].
intros a Cell;destruct(Ycen _ _ _ Cell)as(n&off&Nn& -> &Fit&K).
apply Field;[exact Nn|exact Fit| |];destruct K as[[_ L]|[_ L]];intuition lia.
- intros n Nn;destruct(Cache n Nn)as(Al&Dom&Old);split;[exact Al|split;[exact Dom|]].
destruct(decide(n=node))as[->|Ne].
+destruct(Ybi4 s t fr node M Top Nd Data Run)as(buf&bytes&_&Room&_&Len&_).
rewrite Len;change(w2n(n2w bytes:word64)<=heapEnd);change(w2n Yy)with 2952790016 in Room;rewrite w2n_n2w,N.mod_small;[change heapEnd with 33806089704;lia|change(dimword 64)with 18446744073709551616;lia].
+pose proof(YkJ(kinds n))as Size.
rewrite(Field n 16 Nn ltac:(lia) (or_introl(not_eq_sym Ne))ltac:(lia));exact Old.
- intros n Nn;pose proof(Edges n Nn)as E;destruct(kinds n)eqn:K;try exact E.
+rewrite Frame;[exact E|exists n;split;[exact Nn|right;rewrite K;reflexivity]].
+intros i I;unfold YkX;rewrite Frame;[exact(E i I)|exists n;split;[exact Nn|right;rewrite K;exists i;auto]].
Qed.
  Theorem YdPo {F}(s:state 64 F)(hp fp sp:word 64)fr node live kinds:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->YLJ s hp live kinds ->live node ->Yb6 s Yc1 Yc0 YG ->YKV s fr node hp live kinds ->YJT s fr node.
Proof.
intros M Ap Ord Pool In Layout Saved.
pose proof Pool as(_&_&Graph&_).
pose proof(YdPN s fr node hp live kinds Graph In Saved)as NonHash.
pose proof(YdPl s hp live kinds node M Pool(proj1(proj2 Ord))In NonHash Layout)as Input.
pose proof(proj1(Graph node In))as Tag;unfold YKV in Saved.
destruct(kinds node)eqn:K;[contradiction|left;exact Saved| |].
all:apply YbiJ;exists hp,fp,sp;split;[exact Ap|split;[exact Ord|right]];destruct Input as[(v&len&f&TL&_)|(st&pad&St&Pad& [Ext|(_&Br)])].
all:try solve[rewrite TL in Tag;discriminate].
all:exists st,pad;split;[exact St|split;[exact Pad|]].
- left;exact(conj Ext(proj1 Saved)).
- pose proof(proj1 Br)as TB;rewrite TB in Tag;discriminate.
- destruct Ext as(c&tag&len&TE&_);rewrite TE in Tag;discriminate.
- right;exact(conj Br Saved).
Qed.
End QEI.
Module QafB.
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
Import QN QT QU QQ Qbb Qaa QbB Qan QaZ Qad QaIk QaO QaT8 QaSw QaT7 QlK QnU Qzz Qcr Qar Qae Qr9 QaB QrW Qa8K QgE Qa8P Qa8O.
Import Parameters.
Import QaTB QaTL QaT8 QaT7 QaSw QnU Qar Qph Qa7s Qzz Qcr Qt4 QrW QaM QgE.
Import alignment.
Import QaDP Qa8O Qtt QaTE QaTA QaT8 Qar QaTD Qkb QaSY QkC QaT7 QgE.
Import QaSt QaDS Qa2 ProtectedGlobal.
Import QWl QAn QdL Qph QaTK QrW QnU QaB QlK Qa7s QaM QaP Qa8K QaSu QaSw Qr9 Qzz Qae Qcr Qa8L.
Import finite_map alist.
Import QN QT QU QJ Qad QaZ Qcr QaP Qaa Qnj Qar QgE QaB QaO Qgb QaX QAn Qan QQ QbL QaT.
Import SourceSemantics.
Import QnU Qa8P QaSY QaSt QaDP QWl Qzz QaP Qr9 Qcr Qa8L Qae.
Import panSem.
Import asm.
Import Qr9 Qae Qar Qcr QaTK QaT7 QaSY QaSu QaSw QaWR Qbb Qan Qzz QaP QT Qh5 Qad QN Qa6 QU QaM QJ QaB QbB QaZ Qaa QQ.
Import Parameters SourceSemantics.
Import Qa2 ProtectedGlobal.
Import Q75 QWJ Qa6 Qgn QfR QtJ QbY Qbb Qrl Qa8K Qa8P Qa7s QnU QrW QaDP Qkb Qhz Qtt Qa8O Qph QlK QN QT QU QbL QJ Qad QaZ QQ Qan Qaa Qnj Qar QgE QaB QaO Qgb QaX QAn Qzz QaP Qr9 Qcr Qa8L Qae QWl.
Import Base.
Import Qzz QaP QT QN QU Qae QaDS QaSt Qaf8.
Import alignment.
Import Parameters SourceSemantics.
Import Qaf8 Qaf9.
Open Scope N_scope.
Import QEI.
Local Opaque evaluate Yi.
  Theorem YdPp {F}(s t:state 64 F)hp sp live kinds fr rest:mapped s ->Ykl s sp(fr::rest) ->YLJ s hp live kinds ->w2n hp<=w2n Yy ->evaluate(Yrf,s)=(None,t) ->Ykl t sp(fr::rest) /\YLJ t hp live kinds/\forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Stack Pool Cap Run;pose proof Pool as(Hp&_).
pose proof Stack as(Sp&Low&Top&Base&NZ&Parent&Tail).
pose proof(YbGA _ _ _ Tail)as Room.
assert(W:forall a,a<>(fr+n2w 16)%w ->memory t a=memory s a)by(intros;apply(YbH7 s t fr _(proj1 M)Top);assumption).
assert(Ht:Yn t hp)by(unfold Yn;rewrite(YbN(strlit "heap_ptr")_(YbK _ 4)Yrf(scan_preserves_pointer(strlit "heap_ptr")ltac:(cbn;auto))s t None(proj1 M)Run);exact Hp).
assert(Old:forall a,w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a B;apply W;intros ->;rewrite Yo in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
exact(conj(YbIY s t sp fr rest(proj1 M)Stack Run)(conj(YdPm s t hp hp live kinds Pool(N.le_refl _)Ht Old)W)).
Qed.
Theorem YdPq {F}(s t:state 64 F)hp sp live kinds fr rest node i:mapped s ->Ykl s sp(fr::rest) ->YLJ s hp live kinds ->w2n hp<=w2n Yy ->live node ->Ya s(strlit "nd")node ->Ya s(strlit "k")(YmN(kinds node)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->YKV s fr node hp live kinds ->evaluate(Yrf,s)=(None,t) ->YKV t fr node hp live kinds/\(exists j,j<=16/\memory t(fr+n2w 16)%w=Word(n2w j)) /\ YdPO t live(memory t) /\memory t(fr+n2w 8)%w=Word node.
Proof.
intros M Stack Pool Cap In Nd Tag Zero Ncell Cur B Saved Run.
pose proof Pool as(Hp&Blocks&Graph&_).
destruct(YdPT s t hp live kinds node fr sp rest i M Hp Blocks Graph Stack Cap In Nd Tag Zero Cur B Run)as(J&Sel).
destruct(YdPp s t hp sp live kinds fr rest M Stack Pool Cap Run)as(_&_&W).
pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbGA _ _ _ Tail)as End.
assert(Room:w2n fr+48<=dimword 64)by(unfold scratchEnd in End;change(w2n fr+48<=18446744073709551616);lia).
assert(Field:forall off,off<=40 ->off<>16 ->memory t(fr+n2w off)%w=memory s(fr+n2w off)%w).
{ intros off R Ne;apply W;intro E;apply(f_equal w2n)in E;rewrite !Yo in E by lia;lia. }
split;[|split;[exact J|split;[exact Sel|rewrite Field by lia;exact Ncell]]].
unfold YKV in*;destruct(kinds node)eqn:K;[contradiction| | |rewrite Field by lia;exact Saved].
- cbn[YmN]in Tag;change(evaluate(If(Cmp asm.Equal(Var Local(strlit "k"))(panLang.Const(n2w 2)))YcfP YbH9,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(YbH9,s)=(None,t))in Run.
cbv[YbH9 Yrf YhA first_loop Yh guestFn__node_rlp_fill body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite Tag in Run;change(evaluate(panLang.Skip,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;injection Run as<-;exact Saved.
- destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(Ycey s t fr hp hp live kinds Saved(N.le_refl _)Dom Be).
intros a[Fields|[Pos ->]];[destruct Fields as[<-|[<-|[<-|[]]]];apply Field;lia|].
destruct Saved as((buf&len&f&Buf&Len&_&_&Size&_) &_).
unfold YbiM;unfold YbiN in Pos;rewrite Buf;rewrite Len in Pos;specialize(Size Pos).
apply W;intro E;apply(f_equal w2n)in E;rewrite Yo in E by lia;change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;cbn[theWord]in E,Size;lia.
Qed.
  Theorem YdPr {F}(s t:state 64 F)hp fp sp live kinds frames node:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ykl s sp frames ->YLJ s hp live kinds ->live node ->memory s node<>panSem.Word(n2w 0) ->Yb6 s Yc1 Yc0 YG ->Ya s(strlit "child")node ->(forall fr,List.In fr frames ->Y21 s fr hp live kinds) ->evaluate(YKR,s)=(None,t) -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~YwV live kinds a ->memory t a=memory s a) /\ exists q next,Ykl t q(q::frames) /\w2n hp<=w2n next<=w2n Yy/\ YLJ t next live kinds/\Y5K t(q::frames)next live kinds.
Proof.
intros M Ap Ord Stack Pool In NonHash Lay Ch Wait Run.
pose proof Pool as(Hp0&Blocks&Graph&Floor&_).
pose proof Ord as(_&Cap&Lo&Order&Upper&Alh&_);pose proof Ap as(Hp&Fp&Sp).
pose proof(YdPl s hp live kinds node M Pool Cap In NonHash Lay)as Input.
pose proof(proj1(Graph node In))as Tag;destruct(memory s node)as[k]eqn:Mem;change(k=YmN(kinds node))in Tag;subst k.
destruct(YcfL s t hp fp sp frames node live kinds M Ap Ord Stack Ch Input Blocks In Mem ltac:(pose proof(Floor node In);pose proof(proj1 Blocks node In);lia)Run)as(heap&H&Data&Cur).
destruct(YcfK s t hp fp sp frames node M Ap Ord Stack Ch Input Run)as(Packed&Nd&_).
pose proof Stack as(_&_&Top&Links).
destruct(YbGJ s t sp fp hp node frames(proj1 M)Sp Fp ltac:(unfold scratchStart in Lo;lia)Top Links Ch Hp Cap Lo Run)as(q&_&_&_&_&_&Old).
destruct(YbiV YKR s t hp None ltac:(vm_compute;reflexivity)M Hp Cap Run Logic.I)as(next&Next&Grow).
pose proof H as H';unfold Yn in H';rewrite H' in Next;injection Next as E;subst next.
pose proof(YdPm s t hp heap live kinds Pool(proj1 Grow)H(fun a B=>Old a(or_introl B)))as Pt.
split;[intros a _ B _;exact(Old a(or_introl B))|].
exists(YqL(n2w 48)sp),heap;split;[exact Packed|split;[exact Grow|split;[exact Pt|]]].
pose proof Packed as(_&Lower&_&_&_&_&Tail);pose proof(YbGA _ _ _ Tail)as End.
split.
- split;[exact Lower|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,0;repeat first[assumption|split|lia]]].
- intros p Member;destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
apply(YcfH s t p hp heap live kinds(Wait p Member)(proj1 Grow)Dom Be).
intros a[Older|Above];apply Old;[left;exact Older|right;pose proof(YceV _ _ _(proj2(proj2(proj2 Stack)))p Member);lia].
Qed.
  Theorem YdPs {F}(s t:state 64 F)hp live kinds node sp fr rest:mapped s ->Ykl s sp(fr::rest) ->Ya s(strlit "nd")node ->YLJ s hp live kinds ->w2n hp<=w2n Yy ->live node ->Yb6 s Yc1 Yc0 YG ->YJT s fr node ->(forall p,List.In p rest ->Y21 s p hp live kinds) ->evaluate(YVp,s)=(None,t) -> (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~YwV live kinds a ->memory t a=memory s a) /\ exists next,w2n hp<=w2n next<=w2n Yy/\YLJ t next live kinds/\Ykl t sp rest/\ forall p,List.In p rest ->Y21 t p next live kinds.
Proof.
intros M Packed Nd Pool Cap In Lay Data Rest Run.
pose proof Pool as(Hp&Blocks&Graph&_).
pose proof Packed as(_&Low&Top&Links);change(Ya s(strlit "top")fr)in Top.
assert(W:forall mid,evaluate(YyJ,s)=(None,mid) ->forall a,List.In a(fr::rest) ->memory mid a=memory s a).
{ intros mid E a I;apply(YdPX s mid hp live kinds node fr M Top Nd Hp Blocks Graph In Cap Lay Data E).
pose proof(YceV _ _ _ Links a I);change(2952790016<=w2n sp)in Low;change(2952790016<=w2n a);lia. }
destruct(YbIS s t sp fr rest(proj1 M)Packed W Run)as(Stack&_).
destruct(Ya2 _ _ _ _ Run)as(mid&Fin&Pop);change(evaluate(YyJ,s)=(None,mid))in Fin.
destruct(YdPn s mid hp live kinds fr node M Pool Cap In Lay Top Nd Data Fin)as(next&Grow&P).
destruct(YcZ _ _ _ _ Pop)as(v&_& ->).
split;[intros a A B C;exact(Ycew s mid hp live kinds fr node a M Hp Blocks Graph In A B C Lay Top Nd Data Fin)|].
exists next;split;[exact Grow|split;[exact P|split;[exact Stack|]]].
exact(YdPZ s mid rest hp next live kinds node fr M Top Nd Hp Blocks Graph In Cap(proj1 Grow)Lay Data Fin Rest).
Qed.
Theorem YdPt {F}(s u t:state 64 F)hp fp sp fr rest live kinds node i:mapped s ->YaI s hp fp sp ->YbA hp fp sp ->Ykl s sp(fr::rest) ->YLJ s hp live kinds ->live node ->Yb6 s Yc1 Yc0 YG ->Ya s(strlit "nd")node ->Ya s(strlit "k")(YmN(kinds node)) ->Ya s(strlit "found")(n2w 0) ->memory s(fr+n2w 8)%w=Word node ->memory s(fr+n2w 16)%w=Word(n2w i) ->i<=16 ->YKV s fr node hp live kinds ->(forall p,List.In p rest ->Y21 s p hp live kinds) ->evaluate(Yrf,s)=(None,u) ->evaluate(If Yb73 YKR YVp,u)=(None,t) ->exists frames ptr next,Ykl t ptr frames/\YLJ t next live kinds/\Y5K t frames next live kinds/\ w2n hp<=w2n next/\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~YwV live kinds a ->memory t a=memory s a).
Proof.
intros M Ap Ord Stack Pool In Lay Nd Tag Zero Ncell Cur Bound Data Wait Scan Choice.
pose proof Ord as(_&Cap&_&_&_&Al&_).
destruct(YcfI s u hp fp sp fr rest live kinds M Ap Ord Stack Lay Wait Scan)as(Au&Lu&Wu&_).
destruct(YdPp s u hp sp live kinds fr rest M Stack Pool Cap Scan)as(Su&Pu&ScanWords).
assert(Old:forall a,w2n a+8<=w2n hp ->memory u a=memory s a).
{ pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbGA _ _ _ Tail)as Room.
intros a B;apply ScanWords;intros ->;rewrite Yo in B by(unfold scratchEnd in Room;change(dimword 64)with 18446744073709551616;lia).
change(w2n hp<=2952790016)in Cap;change(2952790016<=w2n sp)in Low;lia. }
destruct(YdPq s u hp sp live kinds fr rest node i M Stack Pool Cap In Nd Tag Zero Ncell Cur Bound Data Scan)as(Du& (j&Bj&J) &Sel&Nu).
pose proof(YI _ _ _ _ Scan M)as Mu.
assert(Ndu:Ya u(strlit "nd")node)by(unfold Ya;rewrite(Ybf(strlit "nd")Yrf eq_refl _ _ _ Scan Logic.I);exact Nd).
destruct(YbG6 s u Yrf _ _ eq_refl Zero Scan)as(found&Fd).
change(evaluate(If(Cmp asm.NotEqual(Var Local(strlit "found"))(panLang.Const(n2w 0)))YKR YVp,u)=(None,t))in Choice.
rewrite evaluate_eqn in Choice;cbn[evaluate_body eval]in Choice;rewrite Fd in Choice.
destruct(decide(found=n2w 0))as[->|NZ].
- change(evaluate(YVp,u)=(None,t))in Choice.
pose proof(YdPo u hp fp sp fr node live kinds Mu Au Ord Pu In Lu Du)as Fin.
destruct(YdPs u t hp live kinds node sp fr rest Mu Su Ndu Pu Cap In Lu Fin Wu Choice)as(Saved&next&Grow&P&S&W).
exists rest,sp,next;split;[exact S|split;[exact P|split;[exact(YcfF t rest next live kinds W)|split;[exact(proj1 Grow)|intros a A B C;rewrite(Saved a A B C);exact(Old a B)]]]].
- assert(Test:bool_decide(found=n2w 0)=false)by(destruct(bool_decide(found=n2w 0))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
assert(Compare:asm.word_cmp asm.NotEqual found(n2w 0)=true)by(change(negb(bool_decide(found=n2w 0))=true);rewrite Test;reflexivity).
cbn[ValWord]in Choice;rewrite Compare in Choice;change(evaluate(YKR,u)=(None,t))in Choice.
destruct(Sel found Fd NZ)as(c&Ch&Live&TagC).
pose proof(YcfR s u(kinds node)found Tag Zero Scan Fd NZ)as Kind.
assert(Parent:Y21 u fr hp live kinds).
{ pose proof Stack as(_&Low&_&Base&_&_&Tail);pose proof(YbGA _ _ _ Tail)as End.
split;[change(2952790016<=w2n fr);change(2952790016<=w2n sp)in Low;lia|split;[unfold scratchEnd in End;change(dimword 64)with 18446744073709551616;lia|exists node,j;repeat first[assumption|split]]]. }
destruct(YdPr u t hp fp sp live kinds(fr::rest)c Mu Au Ord Su Pu Live TagC Lu Ch ltac:(intros p[<-|I];[exact Parent|exact(Wu p I)])Choice)as(Saved&q&next&S&Grow&P&Frames).
exists(q::fr::rest),q,next;split;[exact S|split;[exact P|split;[exact Frames|split;[exact(proj1 Grow)|intros a A B C;rewrite(Saved a A B C);exact(Old a B)]]]].
Qed.
  Theorem YdPu {F}(s t:state 64 F)hp sp fr rest live kinds:mapped s ->YZ s ->Ykl s sp(fr::rest) ->YLJ s hp live kinds ->Y5K s(fr::rest)hp live kinds ->Yb6 s Yc1 Yc0 YG ->evaluate(YhA,s)=(None,t) ->exists frames ptr next,Ykl t ptr frames/\YLJ t next live kinds/\Y5K t frames next live kinds/\ w2n hp<=w2n next/\ (forall a,w2n YG<=w2n a ->w2n a+8<=w2n hp ->~YwV live kinds a ->memory t a=memory s a).
Proof.
intros M(heap&fp&ptr& (H&Fp&Sp) &Ord)Stack Pool((LowFr&Room&node&i&In&Bound&Ncell&Cur&Data) &Wait)Lay Run.
pose proof Pool as(Hp&_&Graph&_);unfold Yn in Hp;rewrite Hp in H;injection H as<-.
pose proof Stack as(G&Low&Top&Links);rewrite G in Sp;injection Sp as<-.
destruct(YdW _ _ _ _ _ _ Run)as(nd&a&Read&A& ->).
pose proof(YvL s _ fr 8 node nd Top Ncell Read)as ->.
destruct(YdW _ _ _ _ _ _ A)as(k&b&ReadK&B& ->).
pose proof(proj1(Graph node In))as Tg;destruct(memory s node)as[tag]eqn:N;change(tag=YmN(kinds node))in Tg;subst tag.
lazymatch type of ReadK with eval ?u _=_=>assert(Ndu:Ya u(strlit "nd")node)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);assert(Kv:k=ValWord(YmN(kinds node)))by(apply(YvL u _ node 0 _ _ Ndu);[rewrite(proj1 WORD_ADD_0);exact N|exact ReadK])end.
subst k;destruct(YdW _ _ _ _ _ _ B)as(c&d& [= <-] &D& ->);destruct(YdW _ _ _ _ _ _ D)as(f&last& [= <-] &E& ->).
destruct(Ya2 _ _ _ _ E)as(mid&Scan&Choice);lazymatch type of Scan with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(K:Ya en Ybw fr/\Ya en(strlit "nd")node/\Ya en(strlit "k")(YmN(kinds node)) /\Ya en(strlit "found")(n2w 0)).
{ unfold en,Ybw,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct K as(T&Nd&Kind&Zero).
assert(Pack:Ykl en sp(fr::rest))by(exact(conj G(conj Low(conj T Links)))).
destruct(YdPt en mid last hp fp sp fr rest live kinds node i M(conj Hp(conj Fp G))Ord Pack Pool In Lay Nd Kind Zero Ncell Cur Bound Data Wait Scan Choice)as(frames&nextptr&next&Final&P&Walk).
exists frames,nextptr,next;split;[repeat(apply YbIb;[discriminate|]);exact Final|].
exact(conj P Walk).
Qed.
Theorem YdPv {F}(s t:state 64 F)hp sp fr rest live kinds:mapped s ->YZ s ->Ykl s sp(fr::rest) ->YLJ s hp live kinds ->Y5K s(fr::rest)hp live kinds ->Yb6 s Yc1 Yc0 YG ->evaluate(YhA,s)=(None,t) ->exists frames ptr next,Ykl t ptr frames/\YLJ t next live kinds/\Y5K t frames next live kinds.
Proof.
intros. pose proof(YdPu s t hp sp fr rest live kinds)as Hfr.
repeat match type of Hfr with ?A ->_=>let HA:=fresh in assert(HA:A)by assumption;specialize(Hfr HA);clear HA end.
destruct Hfr as(frames&ptr&next&Stack&Pool&Walk&_);exists frames,ptr,next;auto.
Qed.
End QafB.
